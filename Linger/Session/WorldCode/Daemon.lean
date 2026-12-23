module

public import Os.WorldCode
import Os.CoreCode.Write
public import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreCode.Outbox
import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode.Wire
public import Terminal.CoreCode.Replay
public import Linger.Session.CoreCode.Process -- shake: keep (the compiler unfolds `process.Gate` publicly)
import Linger.Os.CoreCode.Env
import Linger.Os.CoreCode.Answer
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Client
import Linger.Session.CoreCode.Names

public section

/-! # Linger.Session.Shell.Daemon — the poll loop around a session machine

The session machine the daemon runs (`Session.Machine`), linger's (`Linger.Session.impl`) as the
Lean API serves it, owns protocol and session decisions, and the daemon reads it through its fields
alone. This file schedules fd readiness, executes effects, and drains accepted streams. Each client
owns one outbox, which the daemon keeps through linger's outbox alone, `Linger.Session.outbox`, the
outbox `outbox_exact` states: the bytes it committed to write, then the messages and repaints it
holds, in order, a repaint advancing by at most one new frame per flush. A client that falls
behind is never cut: at the end of each pump the daemon marks every outbox with the session's
terminal, and one that owes more than `outbufCap` drops the output it holds after its first mark,
a restart taking its place, which it writes, once the session passes no string, as what its client
missed of the history and a repaint of the terminal as it then stands. No reply or notice, how the
session ended among them, is dropped. The child's separate input buffer drops new input at
`ptyInCap`, and the session counts each frame it drops for the connection that typed it, whose next
`info` answer tells the count (`drops_counted`).

Each connection's reads pass through its framer (`Framer`), linger's codec's decoder, which holds
the messages a read completes until the session steps them, and which the daemon keeps through
linger's framing alone, `Linger.Session.framer`, the framing `framing_exact` states. The daemon
reads from a connection only while its framer holds nothing, and each round steps one release of
it: the input it holds up to its first request, and that request, so that a round does the work of
at most one request a connection, however many a read carried, and its poll does not wait while a
framer holds one. The releases give the session every message the connection's bytes decode, in
order, each stepped once the effects of the one before have run, so that every request is
answered, one reply each (`Session.Bounds`); a framer holds at most a fifth of one read's bytes in
messages, and one more (`framing_exact`); and the daemon neither reads nor releases a connection's
messages while the replies and notices its outbox holds pass `outbufCap` (`Outbox.reads`), so that
a client that writes many requests without reading its replies waits for its own replies, and is
never cut for it.

The round that raises the session's ending, its program's end or a stop signal, reads each open
connection once more, at most 64 KiB, without waiting, and gives the session, ahead of the
ending's events, the `info` requests its framer then holds ahead of any other message, which the
session answers before it ends: the fences `send` writes after what it types, so that a send whose
frames the session stepped hears so (`framing_exact`). A client that keeps writing gets that one
read more, a fence behind input or any other request the session did not step goes unanswered,
and a kill, which ends the session as the effect that stops its program feeds back, not in a
round, answers no fence a framer still holds.

Active and retired client transports share `maxClients`. Logical close reports
`.closed` immediately; accepted bytes may drain until the connection's fixed
deadline. Final shutdown also has a finite drain grace period.

The session ends when its program does, or when a stop signal stops the daemon. The daemon hears
both through its signal pipe (`signalPipe`): a child's end, whether or not a background job still
holds the terminal, after which it asks without blocking whether the program ended and reports how,
leaving it unreaped until the rest of its terminal session has ended (`programEnd`), and SIGHUP,
SIGINT, SIGQUIT or SIGTERM, which it reports as the session's event
(`Event.signal`); the terminal's end of file ends nothing by itself. Every ending ends the
session's processes first, with each signal of `Session.Stop.ending` in turn, to the program's whole
process group and the rest of its terminal session (`Effect.stopProgram`), before any client hears
how the session ended or the end record says so: a kill stops the program so, and the session then
ends as it does when its program ends by itself, whose ending ends so what of the group and the
session outlives it; a stop signal stops the program the same way, and the session then ends
saved, with an end record that says which signal stopped it (`Effect.record`). Between events it
sleeps until the session's next tick (the machine's `wake`), so an idle session costs no wakeup
once its boot, which counts as unsaved work, is saved, at its first tick, after the first save
that came before its program started (`serve`).

`Linger/Session/Proofs/Buf.lean` proves the input buffer's cap and removal of written prefixes, and
`Linger/Session/Proofs/Outbox.lean` the outbox's. `packages/terminal/Terminal/Proofs/Replay.lean`
proves the cursor's exact stream,
progress and storage bound. Runtime scheduling and short-write handling are
`IO`, so source gates tie these proved operations to their actual consumers.

Checkpoint effects are wired to checkpoint hooks from `Linger.Session.Shell.Resume`:
the daemon knows *when*, that module knows *what*. Every write to the disk a running session asks,
a checkpoint's save or removal, the name's end record and its final screen's save or removal, runs
on a thread of its own, one of its kind at a time, and a later request replaces any that waits, so
a slow disk holds up no answer and no output (`Offloop`, `collectSave`). So do a new session's
first writes, before the session listens, which hold up only the start they are part of
(`beginFence`), and an upgrade's checkpoint and handoff (`upgradeTo`). The name's end record is
written whenever what the daemon sees of the output changes (`publish`), so a summary reads the
record instead of waking the daemon. Where what comes next needs a write on disk, the daemon waits
for it at a fence, as the session's process decides (`late_disk_told`): it tells how the program
ended once the final screen is on disk, replaces its image once the checkpoint and the handoff
are, and gives the name up once every write is over; a fence that waited the process's
`diskWaitMs` in vain tells the ending all the same, saying so in the daemon's log, refuses the
upgrade, removing its handoff once that lands, or holds the name, answering every request, until
the last write is over (`await`, `release`).
-/

namespace Linger.Session.Shell.Daemon

open Os.Shell
open Linger.Session (Event Effect Outcome maxClients)
open Linger.Session.Buf (Buf)
open Terminal
open Terminal.Replay (Plan)

/-- One write attempt for a `Linger.Session.Buf` queue, skipping the `sent` bytes the
flush loop already got out. The result is `write`'s (`Os.Write.Result`): the bytes written,
none when nothing is owed past `sent`; that the descriptor is full; or that the peer is gone;
other errors throw.
The queue's `pending` (`Buf.writeFrom`) is the byte view of the debt, so what reaches
`write(2)` here is the debt and nothing else: `Buf.bufSize_eq_owedLen` shows the queue retains no
more, and `Buf.bufAdvance_writeFrom` gives what the loop leaves after advancing.

`sent` is the flush loop's **transient** cursor, not stored state: a `Buf` holds
exactly the bytes still owed, and the loop calls the queue's `advance` (`Buf.bufAdvance`) once
when it stops. Passing the cursor here rather than re-slicing per iteration keeps a flush
to a single copy.

This wraps `Os.Shell.write`, so it is not a new syscall. It cannot read a `Buf`'s
representation — `bytes` is `private`, and this calls the one API window, the queue's `pending`.
`scripts/gates.sh`'s greps still gate the session shell against declaring parallel byte
buffers of its own, the half privacy cannot see. -/
private def writeBuf (fd : UInt32) (b : Buf) (sent : Nat) : IO Os.Write.Result :=
  write fd (Session.queue.pending b) (USize.ofNat sent)

/-- One write attempt of the bytes a client's outbox committed (`Outbox.pending`), skipping the
`sent` bytes the flush loop already got out, as `writeBuf` writes a queue's: the loop advances the
outbox once when it stops (`Outbox.advance`). -/
private def writeBox (fd : UInt32) (b : Outbox.Box) (sent : Nat) : IO Os.Write.Result :=
  write fd (Session.outbox.pending b) (USize.ofNat sent)

/-- The cap of a client's outbox (`outbox_exact`): one that owes more at the end of a pump drops the
output it holds after its first mark and repaints its client, and the daemon reads no request of a
client while the replies and notices its outbox holds pass it. -/
def outbufCap : Nat := 4194304

/-- Retry admission without spinning on a readable listener under resource pressure. -/
def acceptRetryMs : Nat := 1000

/-- How often a daemon whose off-loop write runs, a checkpoint's, the end record's or the final
screen's, looks whether it has ended. A write usually ends within milliseconds; its end matters
only to start the write that waited for it, to retry a failed save, or to let a release that holds
the name give it up, so the daemon need not hear it at once. -/
def saveCheckMs : Nat := 50

/-- A stopped-reading *child* cannot grow the daemon either: past this many
unwritten bytes the newest whole `.input` frame is dropped, as a tty drops input
when its own buffer fills (`IMAXBEL`). One frame is one read of the keyboard, so
no UTF-8 sequence or escape is split. -/
def ptyInCap : Nat := outbufCap

/-- Writes of one kind that the daemon does off its loop (`Session.Offloop`): at most one runs, on
a thread of its own, and a later one replaces any that waits for it (`Session.Offloop.ask`). So a
slow disk holds up no answer and no output, and writes are coalesced and never queue. -/
abbrev Offloop : Type := Linger.Session.Offloop (Task (Except IO.Error Unit)) (IO Unit)

/-- Run `write` on its own thread now, or after the running write in place of any that waits. -/
def Offloop.ask (w : Offloop) (write : IO Unit) : IO Offloop := do
  match Linger.Session.process.ask w write with
  | (w, none) =>
    return w
  | (w, some write) =>
    return { w with running := some (← IO.asTask write Task.Priority.dedicated) }

/-- How the running write ended, once it has, or after waiting for it with `block`; the write
that waited for it then starts. `none` while it runs, or when none does. -/
def Offloop.collect (w : Offloop) (block : Bool := false) :
    IO (Offloop × Option (Except IO.Error Unit)) := do
  let some task := w.running | return (w, none)
  unless block || (← IO.hasFinished task) do
    return (w, none)
  let ended ← IO.wait task
  match Linger.Session.process.done w with
  | (w, some write) =>
    return ({ w with running := some (← IO.asTask write Task.Priority.dedicated) }, some ended)
  | (w, none) =>
    return (w, some ended)

/-- One accepted client transport: its socket, its framer and the output still owed to it. -/
structure Conn where
  /-- The accepted socket, nonblocking; its number is the client's id in the session. -/
  fd : UInt32
  /-- The connection's framer, which the daemon keeps through linger's framing (`framer`): the
  part of a frame its reads hold and the messages they completed that the session has not stepped,
  which a release gives it a round at a time, and the session's ending the fences ahead of the
  rest. A connection that closes drops what its framer holds, as it drops the bytes its socket holds
  unread. -/
  framer : Linger.Session.Framer := Session.framer.start
  /-- What the daemon owes the client, which it keeps through linger's outbox (`outbox`): the
  bytes it committed to write, then the messages and repaints it holds, in order. It starts owing
  nothing, its client shown no output, and is sealed: every state it reaches is one that
  `outbox_exact` states, whose output stays within `outbufCap` and the output of one pump. -/
  box : Outbox.Box := Session.outbox.owing .empty false
  /-- Logical removal has already been reported. Finish accepted bytes before
  this deadline; repeating a close never extends it. -/
  closeBy : Option Nat := none
  deriving Inhabited

/-- Whether the session already treats this client as closed: `.closed` has been
reported, and the transport only drains owed output until `closeBy`. -/
def Conn.closing (c : Conn) : Bool := c.closeBy.isSome

/-- Whether output is still owed: bytes the client's outbox committed, or anything it holds but a
mark (`Outbox.busy`). -/
def Conn.pending (c : Conn) : Bool := Session.outbox.busy c.box

/-- Whether the daemon reads the client's messages: while the replies and notices its outbox holds
come to at most `outbufCap` (`Outbox.reads`). -/
def Conn.reads (c : Conn) : Bool := Session.outbox.reads outbufCap c.box

/-- A fence's gate as a daemon holds it while it waits, the session's process's `Gate`, with the
kinds it waits on whose end it has not heard. -/
structure Waiting where
  /-- The gate. -/
  gate : Linger.Session.Disk.Gate
  /-- The kinds it waits on whose end it has not heard. -/
  unheard : List Linger.Session.Disk.Kind

/-- The poll rounds of a daemon that failed in a row, since the last that did not
(`Rt.afterRound`). -/
structure Streak where
  /-- When the first of them failed, on the monotonic clock. -/
  since : Nat
  /-- How long, in milliseconds, the loop napped after the last of them (`Failures.nap`). -/
  napped : Nat
  /-- How many of them failed. -/
  count : Nat
  /-- Whether the log told one of them, so that it tells when the loop runs again. -/
  told : Bool

/-- The daemon's world around the session machine `M`: its state, the session's descriptors and
child, every owned client transport, and the checkpoint hooks. -/
structure Rt (M : Session.Machine Terminal.Vt.Vt Plan) where
  /-- The session machine's state; `pump` replaces it with the driver's result. -/
  st : M.State
  /-- The paints of the session's newest history rows, which `pump` follows, each replay fills and
  each replay's steps take (`Replay.nextWith`). -/
  paint : Replay.Cache := Replay.Cache.empty
  /-- The nonblocking listening socket at the session's path. -/
  listenFd : UInt32
  /-- The nonblocking pty master of the session's terminal. -/
  ptyFd : UInt32
  /-- The session's program, the child on the pty, or the program of a session the daemon took
  over (`programFd`). -/
  childPid : UInt32
  /-- The pidfd of the session's program when it is not the daemon's child, as a daemon that took
  the session over from one that hands nothing over holds it (`Shell.Takeover`): the program's new
  parent reaps it once it ends, so its pid may then be another process's, and the daemon hears its
  end, and signals it, through this descriptor alone, which every image of the daemon keeps
  (`Handoff.World.programFd`). `none` for the daemon's child. -/
  programFd : Option Os.Shell.Pidfd := none
  /-- Owned transports, open or draining after a close, in admission order; never more
  than `maxClients`. -/
  conns : List Conn := []
  /-- The sockets of the transports that are open, one record that every copy of the runtime
  shares: the daemon closes a transport's socket only while the record holds it (`Rt.closeConn`).
  A copy an earlier step left, which `run`'s cleanup reads when a later step throws, may still list
  a transport another copy closed since, whose number the kernel may have given another descriptor
  of the process meanwhile, and may lack one admitted since (`Rt.admit`); the record says what is
  open. -/
  owned : IO.Ref (List UInt32)
  /-- Admission is suspended until this deadline. Keep the failure latched
  until an accept succeeds so continuing pressure produces one diagnostic. -/
  acceptAfter : Option Nat := none
  /-- The pty-input backlog. Starts empty and is sealed: every state it can
  reach is `Buf.ReachableIn ptyInCap`, so `reachableIn_bound` bounds it for the
  daemon's whole life — not per call. -/
  ptyIn : Buf := Session.queue.empty
  /-- Whether we have already logged that `ptyIn` hit the cap, so the log
  records the *transition* into backpressure rather than one line per dropped
  chunk (which would be the same unbounded-growth defect, in the log file). -/
  ptyInFull : Bool := false
  /-- Whether the pty can still be read. Its end of file is not the session's end: a program
  can exit while its background jobs hold the terminal, and a program can close its terminal and
  keep running. Only the program's own exit ends the session. -/
  ptyOpen : Bool := true
  /-- The read end of the daemon's signal pipe (`signalPipe`), which carries a 0 when a child of
  the daemon ends and the number of each stop signal the daemon hears, or `none` when it could not
  be made: every poll round then asks whether the program has ended, and a stop signal has its
  default action. -/
  signals : Option UInt32 := none
  /-- The write end of the signal pipe, which a daemon that upgrades keeps open for the image
  that replaces it, with the read end, and which a daemon keeps open, with the read end, until its
  process exits: the handlers write to it whenever a signal comes (`run`). -/
  signalWrite : Option UInt32 := none
  /-- The descriptors that hold the session's locks, which a daemon that upgrades keeps open for
  the image that replaces it, so the name stays this session's across the exec. -/
  locks : List UInt32 := []
  /-- The descriptor that holds the session's daemon lock (`Paths.daemonLockPath`), or `none` when
  the daemon could not take it. The daemon takes it once it listens and lets it go before it stops,
  so that it holds it only while it listens, and a process of any runtime directory that shares
  the state directory that finds it held finds a listener, which tells the daemon from a process
  that holds the name's locks only for a while (`Paths.holderAt`). A daemon that upgrades keeps it
  open for the image that replaces it, among its locks. -/
  daemonLock : Option UInt32 := none
  /-- The datagram socket at the path the program's `NOTIFY_SOCKET` names, which the daemon reads
  the program's notifications from, or `none` when it could not be made. An upgrade does not
  hand it over: the new image binds its own at the same path. -/
  notifyFd : Option UInt32 := none
  /-- The upgrades connections asked for, in order, each with the path of the binary it names
  (`Effect.upgrade`). The daemon carries the first out after the round once no connection's framer
  holds a message, which the handoff would not carry, and refuses the others; while it waits it
  reads from no connection and admits none (`upgradeAsked`). -/
  upgrades : List (Nat × List UInt8) := []
  /-- The write of an upgrade's handoff while it runs, off the loop, which gives the path it wrote
  (`Paths.handoffPath`). -/
  handoff : Option (Task (Except IO.Error String)) := none
  /-- How the last write of a handoff ended: the path of the handoff it wrote, which the daemon
  removes unless its image is replaced, or why it failed; `none` once the handoff is removed. -/
  handedOff : Option (Except String String) := none
  /-- The replace fence of an upgrade it refused because its writes did not all land in time,
  while one of them is in flight: it removes the handoff once that lands (`Disk.undoes`), and bars
  every upgrade until the last of them is over (`Process.bars`). -/
  replacing : Option Waiting := none
  /-- How the program ended, once a wait has said. The program stays unreaped until `serve` has
  ended the rest of its terminal session, so its pid stays its own until then. -/
  ending : Option Outcome := none
  /-- Without a signal pipe, how long the next poll waits for the program's end while its
  terminal is closed. The end usually follows at once, so the wait starts at 10 ms; it
  doubles each round up to a second, so a program that runs on without its terminal wakes the
  daemon once a second. -/
  reapWaitMs : Nat := 10
  /-- Set once the machine emits `.exit`; the poll loop then stops and `drainConns` runs. -/
  exiting : Bool := false
  /-- checkpoint hooks from `Linger.Session.Shell.Resume` -/
  saveCkpt : M.State → IO Unit
  /-- Delete the session's checkpoint; a failure is reported, not fatal. -/
  dropCkpt : IO Unit
  /-- Checkpoint saves, off the loop. -/
  saves : Offloop := {}
  /-- Replace the name's end record, as `RecordFile.save` does; nothing in a suite that serves
  without one. -/
  saveRecord : Linger.Session.Record → IO Unit := fun _ => pure ()
  /-- Leave the session's terminal as the name's final screen, as `RecordFile.saveFinal` does;
  nothing in a suite that serves without one. -/
  saveFinal : M.State → IO Unit := fun _ => pure ()
  /-- Remove the name's final screen, as `RecordFile.restoreFinal none` does; nothing in a suite
  that serves without one. -/
  dropFinal : IO Unit := pure ()
  /-- Refresh the times of the files the daemon keeps where a cleaner may clean, its sockets and
  its locks, as `refreshFiles` does; nothing in a suite that serves without them. -/
  refreshFiles : IO Unit := pure ()
  /-- When the daemon last refreshed its files' times, by the monotonic clock, or `none` before its
  first poll round, which refreshes them, as a new image's first round does after an upgrade
  (`Session.process.refreshDue`). -/
  refreshedAt : Option Nat := none
  /-- Writes of the name's final screen and its removals, off the loop. -/
  finals : Offloop := {}
  /-- Whether the session asked for its end record (`Effect.record`), which then runs off the loop
  (`records`): a loop that ends before it did saves a last checkpoint instead (`run`). -/
  recorded : Bool := false
  /-- The kinds of the off-loop writes the session asked for since the release last took them,
  each once: while a release holds the name, the writes of each round wait at a gate of their own
  (`release`). -/
  asked : List Linger.Session.Disk.Kind := []
  /-- The kinds whose last off-loop write failed, each once, which a fence hears as failed once no
  write of the kind is in flight (`Waiting.look`). -/
  failing : List Linger.Session.Disk.Kind := []
  /-- Writes of what the daemon saw to the name's end record, off the loop. -/
  records : Offloop := {}
  /-- What the daemon last asked the record to say it saw. -/
  published : Option Linger.Session.Seen := none
  /-- What the daemon last published of the ask it saw (`Record.askStart`): `none` for none, else
  `some` its start, itself `none` for an ask with no start. An image begins as if an ask with no
  start stood, so that an ask it finds standing, which began before it, has no start; a failed
  write leaves it, so that the write that follows dates the ask as the failed one did. -/
  ask : Option (Option Nat) := some none
  /-- Whether the last record write failed, so the log records the failure once rather than
  once per event. -/
  recordFailed : Bool := false
  /-- The end record the session asked to leave (`Effect.record`), which `serve` writes before it
  gives the name up; a daemon that ends before the session asks for one leaves the record as it
  last wrote it, which says that the session runs, and its last checkpoint (`run`). -/
  final : Option Linger.Session.Record := none
  /-- The first error the round at hand met that it has no answer for, if it met one: the round
  goes on with what it read, and the loop then naps and tells it (`Rt.afterRound`). -/
  roundFailure : Option String := none
  /-- The rounds that failed in a row, while the last round failed. -/
  streak : Option Streak := none
  /-- When the log last told a failed round, on the monotonic clock, `none` before it told any
  (`Failures.tells`): whether its failures persist or come and go, it tells one at most each
  `failedLogMs`. -/
  failTold : Option Nat := none
  /-- How many rounds failed since the log last told one, which its next line says. -/
  failUntold : Nat := 0

variable {M : Session.Machine Terminal.Vt.Vt Plan}

/-- Writes a diagnostic line to the daemon's log, its standard error: a write failure must not turn
recovery into session loss, so it raises none. The takeover's daemon reports through it too. -/
def report (message : String) : IO Unit := do
  try
    IO.eprintln message
  catch _ =>
    pure ()

/-- The runtime once its round met `what`, an error it has no answer for: the round goes on with
what it read, and the loop naps and tells the round's first such error after it
(`Rt.afterRound`). -/
def Rt.fails (rt : Rt M) (what : String) : Rt M :=
  { rt with roundFailure := rt.roundFailure <|> some what }

/-- A count of failed rounds, as a log line says it. -/
private def roundsText (n : Nat) : String :=
  if n == 1 then "1 failed round" else s!"{n} failed rounds"

/-- What the loop does after a round, of the error the round met (`roundFailure`), if any
(`failures_survived`). A round that failed is one more of the rounds that failed in a row, after
which the loop naps as the session's process says (`Failures.nap`), twice as long as after the
round before when that one failed too, up to its cap, and the log tells it as the process says
(`Failures.tells`), the first and then a line at most each `failedLogMs`, saying how many failed
since the line before; the loop gives the session up only as the process says
(`Failures.givesUp`), which never does, so that the program runs on, at worst pausing while its
output goes unread. A round that did not fail ends the rounds that failed before it, and when the
log told one of them, it says that the loop runs again. -/
def Rt.afterRound (rt : Rt M) : IO (Rt M) := do
  let P := Linger.Session.process
  let some err := rt.roundFailure |
    do
      if let some streak := rt.streak then
        if streak.told then
          report s!"linger: the session's loop runs again after {roundsText streak.count}"
      return { rt with streak := none }
  let now ← monotonicMs
  let since := (rt.streak.map (·.since)).getD now
  if Linger.Session.Failures.givesUp P since now then
    throw (IO.userError s!"the session's loop failed for {now - since} ms: {err}")
  let untold := rt.failUntold + 1
  let tell := Linger.Session.Failures.tells P rt.failTold now
  if tell then
    let more := if untold == 1 then "" else s!" ({untold} failed since the line before)"
    report s!"linger: a round of the session's loop failed, and it tries again{more}: {err}"
  let napped := Linger.Session.Failures.nap P (rt.streak.map (·.napped))
  discard <| nap (now + napped) napped
  let streak : Streak :=
    { since, napped, count := (rt.streak.map (·.count)).getD 0 + 1,
      told := tell || rt.streak.any (·.told) }
  return { rt with
      roundFailure := none, streak := some streak,
      failTold := if tell then some now else rt.failTold, failUntold := if tell then 0 else untold }

/-- The owned transport whose socket is `fd`, if any. -/
def Rt.conn? (rt : Rt M) (fd : UInt32) : Option Conn := rt.conns.find? (·.fd == fd)

/-- Replace the transport on `c`'s fd with `c`; an fd that is not owned leaves `rt` as is. -/
def Rt.setConn (rt : Rt M) (c : Conn) : Rt M :=
  { rt with conns := rt.conns.map (fun c' => if c'.fd == c.fd then c else c') }

/-- Close `fd` and forget its transport, closing it only while the runtime's record of its open
transports holds it (`owned`), so that a copy of the runtime that still lists a transport another
copy closed closes nothing: the number may be another descriptor's by now. -/
def Rt.closeConn (rt : Rt M) (fd : UInt32) : IO (Rt M) := do
  if ← rt.owned.modifyGet fun fds => (fds.contains fd, fds.erase fd) then
    close fd
  return { rt with conns := rt.conns.filter (·.fd != fd) }

/-- Own the transport `c`, as an accept does: its socket joins the runtime's record of its open
transports (`owned`), which every copy of the runtime shares, so that whichever copy a cleanup
reads, the socket closes once. -/
def Rt.admit (rt : Rt M) (c : Conn) : IO (Rt M) := do
  rt.owned.modify (· ++ [c.fd])
  return { rt with conns := rt.conns ++ [c] }

/-- Wait for the running write and the one waiting for it, and give how each ended: no other can
start meanwhile. A write the disk holds up longer than a second says so once, naming `what`, and
is then waited for however long the disk takes: one of the waits with no deadline. -/
def Offloop.finish (w : Offloop) (what : String) : IO (List (Except IO.Error Unit)) := do
  let mut w := w
  let mut ended : List (Except IO.Error Unit) := []
  let mut told := false
  for _ in [0:2] do
    let some task := w.running | break
    unless told do
      let tellAt := (← monotonicMs) + 1000
      repeat
        if ← IO.hasFinished task then
          break
        unless ← nap tellAt 10 do
          report s!"linger: waiting for {what} to reach the disk"
          told := true
          break
    let (next, result) ← w.collect true
    w := next
    ended := ended ++ result.toList
  return ended

/-- `kinds` with `k`, which it then holds once. -/
private def withKind (kinds : List Linger.Session.Disk.Kind) (k : Linger.Session.Disk.Kind) :
    List Linger.Session.Disk.Kind := if kinds.contains k then kinds else kinds ++ [k]

/-- The runtime once a write of kind `k` ended as `ended`: the kind's last write failed when it
failed, and landed when it landed (`failing`); a write that has not ended changes nothing. -/
private def Rt.heard (rt : Rt M) (k : Linger.Session.Disk.Kind) :
    Option (Except IO.Error Unit) → Rt M
  | some (.ok ()) => { rt with failing := rt.failing.erase k }
  | some (.error _) => { rt with failing := withKind rt.failing k }
  | none => rt

/-- A save of the session's checkpoint (`saveCkpt`), whose failure says what failed. -/
private def Rt.saveWrite (rt : Rt M) (st : M.State) : IO Unit := do
  try
    rt.saveCkpt st
  catch err =>
    throw (IO.userError s!"checkpoint save failed: {err}")

/-- The removal of the session's checkpoint (`dropCkpt`), whose failure says what failed. -/
private def Rt.dropWrite (rt : Rt M) : IO Unit := do
  try
    rt.dropCkpt
  catch err =>
    throw (IO.userError s!"checkpoint delete failed: {err}")

/-- A save of the name's final screen (`saveFinal`), whose failure says what failed. -/
private def Rt.finalWrite (rt : Rt M) (st : M.State) : IO Unit := do
  try
    rt.saveFinal st
  catch err =>
    throw (IO.userError s!"saving the final screen failed: {err}")

/-- The removal of the name's final screen (`dropFinal`), whose failure says what failed. -/
private def Rt.dropFinalWrite (rt : Rt M) : IO Unit := do
  try
    rt.dropFinal
  catch err =>
    throw (IO.userError s!"removing the final screen failed: {err}")

/-- The end of the running write of the checkpoint, a save or its removal, once it has ended, or
after waiting for it when `block`: a failure is reported, and fed back to a session that has not
ended as `.checkpointFailed`, so it retries at its next cadence, and the write that waited runs
next. An ended session saves nothing more, and only it removes its checkpoint. -/
def collectSave (rt : Rt M) (block : Bool := false) : IO (Rt M × List Event) := do
  let (saves, ended) ← rt.saves.collect block
  let rt := ({ rt with saves } : Rt M).heard .checkpoint ended
  if let some (.error err) := ended then
    report s!"linger: {err}"
    return (rt, if rt.recorded then [] else [.checkpointFailed])
  return (rt, [])

/-- Wait for the running write of the checkpoint and the one waiting for it, however the loop
ended, before giving the name up: what a session leaves must be on disk while it still holds the
name. Failures are reported and not retried. -/
def finishSaves (rt : Rt M) : IO (Rt M) := do
  for ended in ← rt.saves.finish "the session's checkpoint" do
    if let .error err := ended then
      report s!"linger: {err}"
  return { rt with saves := {} }

/-- Ask the name's end record to say what the daemon now sees of the output, when that changed
since it last asked: output arriving, output going stale and someone looking each change it once,
so a burst of output asks at most twice. An ask is dated as `Record.askStart` says, a new one at
`now`, the round's time, which the daemon reads of the clock every process on the host reads, so
that a client tells only of an ask that began after it attached (`before_attach_untold`, over the
world claim `Clock.Shared`). The write runs off the loop (`records`). -/
def publish (rt : Rt M) (now : Nat) : IO (Rt M) := do
  let status := M.status rt.st
  let ask := Linger.Session.Record.askStart rt.ask status.asks now
  let seen := { status with askedAt := ask.join }
  if rt.published == some seen then
    return { rt with ask }
  let records ← rt.records.ask (rt.saveRecord (.running (some seen)))
  return { rt with
      records, published := some seen, ask }

/-- The end of the running record write, once it has ended, or after waiting for it when
`block`. A failed write is reported once until one succeeds; the record may then say less than
the daemon saw, so the next event asks again. -/
def collectRecord (rt : Rt M) (block : Bool := false) : IO (Rt M) := do
  let (records, ended) ← rt.records.collect block
  let rt := rt.heard .record ended
  match ended with
  | some (.error err) =>
    unless rt.recordFailed do
      report s!"linger: writing the session's record failed: {err}"
    return { rt with
        records, published := none, recordFailed := true }
  | some (.ok ()) =>
    return { rt with
        records, recordFailed := false }
  | none =>
    return { rt with records }

/-- The end of the running write of the name's final screen, a save or its removal, once it has
ended, or after waiting for it when `block`: a failure is reported, and the write that waited runs
next. -/
def collectFinal (rt : Rt M) (block : Bool := false) : IO (Rt M) := do
  let (finals, ended) ← rt.finals.collect block
  if let some (.error err) := ended then
    report s!"linger: {err}"
  return ({ rt with finals } : Rt M).heard .final ended

/-- The end of the running write of an upgrade's handoff, once it has ended, or after waiting for
it when `block`: the path of the handoff it wrote, or why it failed (`handedOff`). -/
private def collectHandoff (rt : Rt M) (block : Bool := false) : IO (Rt M) := do
  let some task := rt.handoff | return rt
  unless block || (← IO.hasFinished task) do
    return rt
  let ended ← IO.wait task
  let rt : Rt M :=
    { rt with
      handoff := none, handedOff := some (ended.mapError toString) }
  return rt.heard .handoff (some (ended.map fun _ => ()))

/-- Remove the handoff this image wrote, if one is on disk, as an upgrade that does not replace the
image leaves none. -/
private def dropHandoff (rt : Rt M) : IO (Rt M) := do
  if let some (.ok path) := rt.handedOff then
    try
      IO.FS.removeFile path
    catch _ =>
      pure ()
  return { rt with handedOff := none }

/-- Whether a write of kind `k` is in flight: one runs, which a write waiting for it follows. -/
private def Rt.inFlight (rt : Rt M) : Linger.Session.Disk.Kind → Bool
  | .checkpoint => rt.saves.running.isSome
  | .record => rt.records.running.isSome
  | .final => rt.finals.running.isSome
  | .handoff => rt.handoff.isSome

/-- The kinds of the writes in flight, each once. -/
private def Rt.busy (rt : Rt M) : List Linger.Session.Disk.Kind :=
  Linger.Session.Disk.kinds.filter rt.inFlight

/-- The gate fence `f` opens at `since`, waiting on the writes in flight of the kinds `waits`, as
the session's process opens one (`gateOf`): it has heard nothing. -/
private def Waiting.start (f : Linger.Session.Disk.Fence) (waits : List Linger.Session.Disk.Kind)
    (since : Nat) : Waiting :=
  { gate := Linger.Session.process.gateOf f waits since, unheard := waits }

/-- What gate `w` hears of its writes, and what it asks, in order, as the session's process hears
(`hear`): that the last write of each kind it waits on landed or failed, once no write of the kind
is in flight, each kind once. -/
private def Waiting.ends (rt : Rt M) (w : Waiting) : Waiting × List Linger.Session.Disk.Act :=
  Id.run do
    let mut gate := w.gate
    let mut acts : List Linger.Session.Disk.Act := []
    let mut unheard : List Linger.Session.Disk.Kind := []
    for k in w.unheard do
      if rt.inFlight k then
        unheard := unheard ++ [k]
      else
        let (next, asked) :=
          Linger.Session.process.hear gate (if rt.failing.contains k then .fails k else .lands k)
        gate := next
        acts := acts ++ asked
    return ({ gate, unheard }, acts)

/-- What gate `w` hears at `now`, and what it asks, in order: the ends of its writes
(`Waiting.ends`), and then the clock. -/
private def Waiting.look (rt : Rt M) (w : Waiting) (now : Nat) :
    Waiting × List Linger.Session.Disk.Act :=
  let (w, acts) := w.ends rt
  let (gate, asked) := Linger.Session.process.hear w.gate (.tick now)
  ({ w with gate }, acts ++ asked)

/-- Collect, without waiting, the end of the running write of each kind of `kinds`, as its
collector does (`collectSave`, `collectRecord`, `collectFinal`, `collectHandoff`), with the events
a failed save feeds back. -/
private def collectKinds (rt : Rt M) (kinds : List Linger.Session.Disk.Kind) :
    IO (Rt M × List Event) := do
  let mut rt := rt
  let mut events : List Event := []
  for k in kinds do
    match k with
    | .checkpoint =>
      let (next, failed) ← collectSave rt
      rt := next
      events := events ++ failed
    | .record =>
      rt ← collectRecord rt
    | .final =>
      rt ← collectFinal rt
    | .handoff =>
      rt ← collectHandoff rt
  return (rt, events)

/-- Wait at fence `f` for the writes in flight of the kinds `waits`, stepping no event, until the
fence decides as the session's process decides (`late_disk_told`): within the process's
`diskWaitMs` once every write landed, and without them at its end, or at once when one failed. It
looks every 10 ms, collecting the end of each write as its collector does. The runtime, the gate
the fence leaves, what it asked, in order, and the events a failed save fed back. -/
private def await (rt : Rt M) (f : Linger.Session.Disk.Fence)
    (waits : List Linger.Session.Disk.Kind) :
    IO (Rt M × Waiting × List Linger.Session.Disk.Act × List Event) := do
  let since ← monotonicMs
  let deadline := since + Linger.Session.process.diskWaitMs
  let mut rt := rt
  let mut w := Waiting.start f waits since
  let mut acts : List Linger.Session.Disk.Act := []
  let mut events : List Event := []
  repeat
    let (next, failed) ← collectKinds rt w.unheard
    rt := next
    events := events ++ failed
    let (heard, asked) := w.look rt (← monotonicMs)
    w := heard
    acts := acts ++ asked
    if acts.any (·.next?.isSome) then
      break
    -- the clock it hears next is at most 10 ms on, and once its deadline has passed it decides
    discard <| nap deadline 10
  return (rt, w, acts, events)

/-- What the replace fence of an upgrade the daemon refused late does with the ends of its writes
it hears now (`Waiting.ends`), having decided: it removes the handoff once that lands
(`Disk.undoes`), and goes once it has heard the last of them end, after which it bars no upgrade
(`Process.bars`). -/
private def lookReplacing (rt : Rt M) : IO (Rt M) := do
  let some w := rt.replacing | return rt
  let (w, acts) := w.ends rt
  let mut rt := rt
  for act in acts do
    if act == .undo .handoff then
      rt ← dropHandoff rt
  return { rt with replacing := if w.unheard.isEmpty then none else some w }

/-- Retired transports still own buffers and a snapshot. Their deadline
releases that ownership even while the rest of the session stays alive. -/
private def expireConns (rt : Rt M) (now : Nat) : IO (Rt M) := do
  let mut rt := rt
  for c in rt.conns do
    if c.closeBy.any (now ≥ ·) then
      rt ← rt.closeConn c.fd
  return rt

/-- Try to flush one connection's outbox; `none` = peer gone. Once the outbox wrote all it
committed, it commits its next frame (`Outbox.fill`), a restart's with the session's terminal at
`at?`, none while the events at hand run or the session passes a string (`Rt.standing`), and a
repaint's steps with the history's paints `paint`.

The write offset is a **local** `Nat`, and the outbox's `advance` is called once when the
write loop stops. Each attempt's outcome is decided as `Os.Write.next` says, and the two reactions
to stopping are the reason this is not shared with `flushPty`: here a gone peer means the caller
must close the fd and feed `.closed` back into the machine, while a full socket waits for the
POLLOUT that resumes it. A write that fails for any other reason loses the peer the same way,
reported: a client's broken transport costs that client alone, never the session. -/
def flushConn (paint : Replay.Cache) (at? : Option Terminal.Vt.Vt) (c : Conn) : IO (Option Conn) :=
  do
  let mut c := c
  -- the bytes of the frames this call committed
  let mut fresh := 0
  while true do
    if (Session.outbox.pending c.box).isEmpty then
      -- At most one frame past `outputChunk` bytes of new frames a call, so a writable repaint
      -- cannot monopolize the poll loop. A repaint's empty step or end commits nothing to write,
      -- and the outbox commits the next frame: each removes an item it holds or steps a repaint,
      -- whose steps end.
      if fresh ≥ Linger.Session.outputChunk then
        break
      match Session.outbox.fill at? (Replay.nextWith paint Linger.Session.outputChunk) c.box with
      | none =>
        break
      | some box =>
        c := { c with box }
        fresh := fresh + (Session.outbox.pending box).size
      continue
    let mut wrote := 0
    let owed := (Session.outbox.pending c.box).size
    while wrote < owed do
      let written ←
        try
          writeBox c.fd c.box wrote
        catch err =>
          report s!"linger: writing to a client failed; dropping it: {err}"
          pure .gone
      match Os.Write.next owed wrote written with
      | .write to =>
        wrote := to
      | .done =>
        wrote := owed
      | .await =>
        break
      | .gone =>
        return none
    c := { c with box := Session.outbox.advance c.box wrote }
    if wrote < owed then
      break
  return some c

/-- The same bookkeeping for the child's input queue, with the *other* reaction:
a full pty and a gone child both stop the loop, because a dead child surfaces as `.childExited`
when a poll round asks whether the program ended, which it does when the signal pipe carried a
byte, every round without a pipe, and in the round its terminal closes, and there is nothing to
disconnect. Sharing the loop would invite "fixing" that asymmetry, which would either drop the pty
queue on a transient or leave a dead client's frames queued. -/
private def flushPty (rt : Rt M) : IO (Rt M) := do
  let mut rt := rt
  let mut wrote := 0
  let owed := Session.queue.owed rt.ptyIn
  while wrote < owed do
    let written ←
      try
        writeBuf rt.ptyFd rt.ptyIn wrote
      catch err =>
        -- the round fails, and what it did not write waits for the next round's write
        rt := rt.fails s!"writing to the program's terminal failed: {err}"
        pure .full
    match Os.Write.next owed wrote written with
    | .write to =>
      wrote := to
    | .done =>
      wrote := owed
    | .await | .gone =>
      break -- the child is not reading, or is gone; POLLOUT or the program's end handles it
  -- `serve` flushes every round, also while the child is not reading, and
  -- the queue's `advance` copies the bytes it keeps: skip it when nothing was written.
  if wrote == 0 then
    return { rt with ptyInFull := rt.ptyInFull && owed != 0 }
  let q := Session.queue.advance rt.ptyIn wrote
  -- clear the backpressure latch exactly when the queue drains, so the log
  -- records the transition once (the robust suite's countFull check asserts it)
  return { rt with
      ptyIn := q, ptyInFull := rt.ptyInFull && Session.queue.owed q != 0 }

/-- Queue bytes for the child, bounded (`Buf.reachableIn_bound`), and whether they were dropped,
as the queue refused them (`Buf.Queue.offer`). Past `ptyInCap` unwritten bytes the newest frame is
dropped and the transition is logged once — the daemon cannot make the child read faster, and
holding the input unboundedly only trades a wedged child for a wedged daemon. Not the
client-disconnect reaction `outbufCap` uses, because the flooder is usually the human's own paste
into a program that stopped reading: a `.typePty`'s drop is fed back to the session, which counts
it for the connection that typed it, whose next `info` answer tells it, and the terminal
mediator's own query replies, a `.writePty`, are dropped the same way. -/
def queuePty (rt : Rt M) (bytes : List UInt8) : IO (Rt M × Bool) := do
  let pending := Session.queue.owed rt.ptyIn
  let (q, dropped) := Session.queue.offer ptyInCap rt.ptyIn (ByteArray.mk bytes.toArray)
  if dropped then
    if !rt.ptyInFull then
      report
          s!"linger: pty input buffer full ({pending} B, cap {ptyInCap}); \
        the child is not reading — dropping input until it does"
    return ({ rt with ptyInFull := true }, true)
  return ({ rt with ptyIn := q }, false)

/-- The session's program as the daemon reaches it: its pid, and, of a program that is not the
daemon's child, the pidfd the daemon took it over by (`Rt.programFd`). -/
structure Program where
  /-- The program's pid. -/
  pid : UInt32
  /-- The pidfd of a program that is not the daemon's child, which says when it has ended and
  reaches it alone, whatever process its pid names once its new parent has reaped it; `none` for
  the daemon's child. -/
  taken : Option Os.Shell.Pidfd := none

/-- The session's program as the runtime reaches it. -/
def Rt.program (rt : Rt M) : Program := { pid := rt.childPid, taken := rt.programFd }

/-- Whether the program's pid is still its own, and so its process group's and its terminal
session's id and no one else's: always, of the daemon's child, which stays unreaped until the
session's other processes have ended, and of a program the daemon took over, while its pidfd says
that its new parent has not reaped it (`Os.Shell.Pidfd.alive`). A pidfd that cannot say answers
no. -/
private def Program.unreaped (program : Program) : IO Bool := do
  match program.taken with
  | none =>
    return true
  | some pidfd =>
    try
      pidfd.alive
    catch _ =>
      return false

/-- How the program ended, if it has: its exit code or signal, or `unknown` when it is no longer
ours to wait for, as a program the daemon took over never is, whose pidfd says that it ended and
nothing of how. The daemon's child stays unreaped, so its zombie keeps its pid, which is its
session's id, until `serve` has ended the session's other processes (`signalSession`). -/
private def programEnd (program : Program) : IO (Option Outcome) := do
  if let some pidfd := program.taken then
    return if ← pidfd.ended then some .unknown else none
  match ← peekNohang program.pid with
  | .running =>
    return none
  | .exited code =>
    return some (.exited code)
  | .signaled signal =>
    return some (.signaled signal)
  | .unreapable =>
    return some .unknown

/-- Whether `done` holds within `ms` milliseconds, asked every `step`. -/
private def within (ms step : Nat) (done : IO Bool) : IO Bool := do
  let deadline := (← monotonicMs) + ms
  repeat
    if ← done then
      return true
    unless ← nap deadline step do
      break
  done

/-- Send one signal of `Session.Stop.ending`: to the program alone, through its pidfd when the
daemon took it over, or to the program's process group at once (`Os.Shell.signalGroup`) and to
every other process of its terminal session (`signalSession`), by the program's pid, only while
that is still its own (`Program.unreaped`). A signal that cannot be sent is reported, and the stop
goes on. -/
private def deliver (program : Program) (send : Linger.Session.Stop.Send) : IO Unit := do
  let pid := program.pid
  match send.target with
  | .program =>
    try
      match program.taken with
      | some pidfd =>
        discard <| pidfd.signal send.signal
      | none =>
        kill pid send.signal
    catch err =>
      report s!"linger: signalling the program failed: {err}"
  | .group =>
    if ← program.unreaped then
      try
        discard <| signalGroup pid send.signal
      catch err =>
        report s!"linger: signalling the program's process group failed: {err}"
      try
        discard <| signalSession pid send.signal
      catch err =>
        report s!"linger: signalling the program's terminal session failed: {err}"

/-- End the program's process group and the rest of its terminal session, with each signal of
`Session.Stop.ending` in turn, SIGHUP to them all and SIGKILL to whatever outlives the grace, until
`programEnded` holds and no other process of the session runs. Run while the daemon's child is
unreaped, so its pid is still its group's and its session's id and no one else's. A program the
daemon took over is reaped by its new parent once it ends, when its pid may become another
process's, so its stop ends once it has ended: what of its group and terminal session outlives it
is left running. A process that left the session with `setsid` is not reached. Each look at the
session lists every process on the host, so it looks every 50 ms. -/
private def endAll (program : Program) (programEnded : IO Bool) : IO Unit := do
  let gone : IO Bool := do
    if program.taken.isSome then
      programEnded
    else
      return (← programEnded) && (← signalSession program.pid 0) == 0
  for send in Linger.Session.process.ending do
    if ← gone then
      return
    deliver program send
    if ← within send.wait 50 gone then
      return

/-- How the program ended, ending it first if it still runs, with the rest of its group and its
terminal session (`endAll`), and `unknown` if it has not ended once the last wait is over. A stop
that cannot even look whether the program ended is reported and answers `unknown`. The daemon's
child stays unreaped (`programEnd`). -/
private def stopChild (program : Program) : IO Outcome := do
  let ending ← IO.mkRef (none : Option Outcome)
  let ended : IO Bool := do
    if (← ending.get).isNone then
      ending.set (← programEnd program)
    return (← ending.get).isSome
  try
    endAll program ended
  catch err =>
    report s!"linger: stopping the program failed: {err}"
  return (← ending.get).getD .unknown

/-- End every other process of the program's process group and terminal session once the
program has ended (`endAll`). -/
private def endSession (program : Program) : IO Unit := endAll program (pure true)

/-- How the program ended, once it and every other process of its group and its terminal session
have ended, before anyone hears how the session ended or its end record says so: the program is
ended first, with the rest (`stopChild`), unless a wait already said how it ended, and what of the
group and the session outlives it is ended then, as it is after the program's own end
(`endSession`). A stop that cannot end them is reported, and answers how the program ended as far
as it saw. The daemon's child stays unreaped (`programEnd`). -/
private def stopProgram (rt : Rt M) : IO Outcome := do
  let outcome ←
    match rt.ending with
    | some outcome =>
      pure outcome
    | none =>
      stopChild rt.program
  try
    endSession rt.program
  catch err =>
    report s!"linger: ending the session's processes failed: {err}"
  return outcome

/-- Execute one effect against the world. Its result type admits only the
feedback that the total driver has proved will terminate. Session state is
read-only here; the driver supplies the state after the current event. Each failure it can meet
is answered as its effect's reply says: a client whose transport fails is gone (`flushConn`), a
resize or a delete that fails changes nothing, and a stop whose signals fail answers how the
program ended as far as it saw (`stopProgram`). -/
private def perform (st : M.State) (rt : Rt M) : (eff : Effect Plan) → IO (Rt M × Driver.Reply eff)
  | .send id m => do
    match rt.conn? (UInt32.ofNat id) with
    | none =>
      return (rt, false)
    | some c =>
      if c.closing then
        return (rt, false)
      -- the outbox takes every message (`outbox_exact`): a client that falls behind is never cut
      let some box := Session.outbox.send outbufCap c.box m | return (← rt.closeConn c.fd, true)
      match ← flushConn rt.paint none { c with box } with
      | none =>
        return (← rt.closeConn c.fd, true)
      | some c =>
        return (rt.setConn c, false)
  | .replay id plan => do
    match rt.conn? (UInt32.ofNat id) with
    | none =>
      return (rt, false)
    | some c =>
      if c.closing then
        return (rt, false)
      let paint := rt.paint
      let rt := { rt with paint := Replay.Cache.empty }
      let paint := paint.fill (M.screen st)
      let rt := { rt with paint }
      -- the repaint takes the place of what a restart drops, and its client is shown output
      match ← flushConn paint none { c with box := Session.outbox.repaint c.box plan } with
      | none =>
        return (← rt.closeConn c.fd, true)
      | some c =>
        return (rt.setConn c, false)
  -- a client that follows the session's terminal at its size is restarted as that size changes,
  -- after the output it was sent; a flush writes the restart once the round ends (`pump`)
  | .restart id since => do
    match rt.conn? (UInt32.ofNat id) with
    | none =>
      return (rt, ())
    | some c =>
      if c.closing then
        return (rt, ())
      return (rt.setConn { c with box := Session.outbox.restart c.box since }, ())
  | .close id => do
    let fd := UInt32.ofNat id
    match rt.conn? fd with
    | none =>
      return (rt, false)
    | some c =>
      if c.closing then
        return (rt, false)
      -- a connection that closes drops what its framer holds, as its socket's unread bytes
      if c.pending then
        let deadline := (← monotonicMs) + Linger.Session.process.drainTimeoutMs
        return (rt.setConn
              { c with
                closeBy := some deadline, framer := Session.framer.start },
            true)
      return (← rt.closeConn fd, true)
  | .writePty bytes => do
    return ((← queuePty rt bytes).1, ())
  | .typePty _ bytes => do
    queuePty rt bytes
  | .resizePty cols rows => do
    try
      winsizeSet rt.ptyFd cols rows
    catch err =>
      report s!"linger: pty resize failed: {err}"
    return (rt, ())
  -- the session's processes end before anyone hears how it ended, whichever ending asks
  | .stopProgram => do
    let outcome ← stopProgram rt
    return ({ rt with ending := some outcome }, outcome)
  -- a write waits on the disk, which answers and output must never wait on: each runs on a thread
  -- of its own, one of its kind at a time, and a request that finds one running replaces any that
  -- waits for it; `collectSave` feeds a failed save back to the session later
  | .checkpoint => do
    let saves ← rt.saves.ask (rt.saveWrite st)
    return ({ rt with
          saves, asked := withKind rt.asked .checkpoint },
        false)
  -- the delete runs after a save in flight, in place of one waiting for it, so that no save puts
  -- the checkpoint back after it
  | .dropCheckpoint => do
    let saves ← rt.saves.ask rt.dropWrite
    return ({ rt with
          saves, asked := withKind rt.asked .checkpoint },
        ())
  -- the final screen reaches the disk before anyone hears how the program ended, so a capture
  -- that follows what it heard finds it: the daemon waits for it at the tell fence, stepping no
  -- event, and once that decides without it, as when the disk holds it up or it fails, tells how
  -- the program ended all the same and says so in its log (`late_disk_told`)
  | .finalScreen => do
    let finals ← rt.finals.ask (rt.finalWrite st)
    let (rt, _, acts, _) ←
      await
          { rt with
            finals, asked := withKind rt.asked .final }
          .tell [.final]
    if acts.contains (.next .tellUnsaved) then
      report "linger: the session's final screen is not on disk; telling how it ended all the same"
    return (rt, ())
  -- a kill of an ended session discards its final screen, after a write of it in flight
  | .dropFinalScreen => do
    let finals ← rt.finals.ask rt.dropFinalWrite
    return ({ rt with
          finals, asked := withKind rt.asked .final },
        ())
  -- the end record is written once the session's processes have ended, as every ending ends them
  -- first (`.stopProgram`), after a write of the record in flight and in place of one waiting for
  -- it; the release waits for it (`release`)
  | .record r => do
    let records ← rt.records.ask (rt.saveRecord r)
    return ({ rt with
          records, final := some r, recorded := true, asked := withKind rt.asked .record },
        ())
  | .exit => do
    return (rt, ())
  -- the image is replaced after the round, once every effect of it has run (`upgradeAsked`)
  | .upgrade id exe => do
    return ({ rt with upgrades := rt.upgrades ++ [(id, exe)] }, ())

/-- An effect's failure, as its reply says it: its client gone, its transport closed if the daemon
still owns it; its checkpoint unsaved; its program's ending unknown. -/
private def failed (rt : Rt M) : (eff : Effect Plan) → BaseIO (Rt M × Driver.Reply eff)
  | .send id _ | .replay id _ | .close id => do
    let fd := UInt32.ofNat id
    match ← (rt.closeConn fd).toBaseIO with
    | .ok rt =>
      return (rt, true)
    | .error _ =>
      return ({ rt with conns := rt.conns.filter (·.fd != fd) }, true)
  | .checkpoint => do
    return (rt, true)
  -- input whose write raised may not have reached the queue: it counts as dropped
  | .typePty .. => do
    return (rt, true)
  | .stopProgram => do
    return ({ rt with ending := some .unknown }, .unknown)
  | .writePty _ | .resizePty .. | .restart .. | .dropCheckpoint | .finalScreen | .dropFinalScreen |
    .record _ | .exit | .upgrade .. => do
    return (rt, ())

/-- The executor the driver runs, which answers every effect and raises nothing
(`Driver.Responds`): `perform`, whose own answers cover each failure it can meet, and for an
error it raises all the same, a report and the effect's failure (`failed`). -/
private def executeEffect (st : M.State) (rt : Rt M) (eff : Effect Plan) :
    BaseIO (Rt M × Driver.Reply eff) :=
  (perform st rt eff).catchExceptions fun err => do
    discard <| (report s!"linger: an effect failed: {err}").toBaseIO
    failed rt eff

/-- Execute an isolated effect, using the driver's typed feedback policy. -/
def runEffect (rt : Rt M) (eff : Effect Plan) : BaseIO (Rt M × List Event) := do
  let (next, reply) ← executeEffect rt.st rt eff
  return ({ next with exiting := rt.exiting || eff == .exit }, Driver.feedback eff reply)

/-- Feed events through the machine until quiescent or exited. Events queued
behind exit must not checkpoint a session whose recovery state was deleted.
Effect feedback precedes the next queued event, in effect order: a close, or a client whose
transport failed, removes its client before the rest of what its framer released this round is
stepped, and its framer, with what it holds, is gone with its transport. Nothing it runs raises,
since its executor answers every effect. At the end of the events, every connection's outbox
marks the session's terminal as they left it, under `outbufCap` (`Outbox.mark`): one that then
owes more drops the output it holds after its first mark, a restart taking its place, which a
flush writes once the session passes no string (`Rt.standing`). -/
def pump (rt : Rt M) (evs : List Event) : BaseIO (Rt M) := do
  let ⟨st, world, exiting⟩ ←
    Session.drive.run M.step executeEffect { st := rt.st, world := rt, exiting := rt.exiting } evs
  let paint := world.paint
  let world := { world with paint := Replay.Cache.empty }
  let marked (c : Conn) : Conn :=
    { c with box := Session.outbox.mark outbufCap c.box (M.screen st) }
  let world := { world with conns := world.conns.map marked }
  return { world with
      st, exiting, paint := paint.follow (M.screen st) }

/-- The session's terminal as a restart's repaint shows it: as it stands, once the session's
scanner passes no string (`Output.passes`), so that the output after the repaint begins outside
every string; none while it passes one, and the restart waits for the string's end. -/
def Rt.standing (rt : Rt M) : Option Terminal.Vt.Vt :=
  if Linger.Session.Output.passes (M.scan rt.st) then none else some (M.screen rt.st)

/-- A round's events, after what the daemon reads of the world when a connection the session machine
does not show as attached (`peers`) sent a message, as a request is: the clocks, whether the session's
program is its login shell, its terminal's foreground as the operating system reports it
(`Os.Shell.foreground`, whose report the world claim `Pty.Foreground` is about), and whether its
terminal echoes what is typed (`Os.Shell.echoOf`, whose report the world claim `Pty.Echo` is about),
as one `observed` event ahead of the round's, which `info` then reports. An attached client's keys
read nothing. -/
def observing (rt : Rt M) (login : Bool) (events : List Event) : IO (List Event) := do
  let asks :=
    events.any fun
      | .msg id _ => !(((M.peers rt.st).find? (·.id == id)).any (·.attached))
      | _ => false
  if !asks then
    return events
  let reported ←
    try
      foreground rt.ptyFd
    catch _ =>
      pure none
  let echo ←
    try
      echoOf rt.ptyFd
    catch _ =>
      pure none
  let observation : Linger.Session.Observation :=
    { nowMs := ← monotonicMs, wallS := (← realtimeS).toNat, login,
      foreground := reported.map fun (pid, argv, dir) => { pid := pid.toNat, argv, dir }, echo }
  return .observed observation :: events

/-- poll(2) skips a negative descriptor: the pty's slot holds this one after the terminal
closes, so the closed terminal cannot wake every poll. -/
private def closedFd : UInt32 := 0xFFFFFFFF

/-- How many reads of the terminal the program's last output may take once it has ended. -/
private def finalReads : Nat := 16

/-- What a round whose poll of `size` descriptors failed finds ready: the signal pipe's slot when
it watches the pipe (`watchEnd`), and the slot of the pidfd of a program the daemon took over when
it watches that (`watchTaken`), which the round then reads without waiting, so that a stop and the
program's end are heard all the same; nothing else, so that it reads no connection and admits
none, and the program's output waits in its terminal. -/
private def unpolled (size : Nat) (watchEnd watchTaken : Bool) : Array UInt32 :=
  ((Array.replicate size 0).set! 2 (if watchEnd then POLLIN else 0)).set! 4
    (if watchTaken then POLLIN else 0)

/-- Refresh the times of the files the daemon keeps where a cleaner may clean when the session's
process says they are due (`Session.process.refreshDue`): in the daemon's first poll round, which a
new image's is after an upgrade, and then once `Session.process.refreshMs` has passed since the
last, so that no cleaner of `/tmp` or XDG_RUNTIME_DIR takes them while it lives
(`files_outlast_cleaners`). A failure is reported, and the next refresh is due as though this one
had been made. -/
private def refreshRound (rt : Rt M) (now : Nat) : IO (Rt M) := do
  unless Linger.Session.process.refreshDue rt.refreshedAt now do
    return rt
  try
    rt.refreshFiles
  catch err =>
    report s!"linger: refreshing the times of the session's files failed: {err}"
  return { rt with refreshedAt := some now }

/-- One poll round: gather events from fd readiness. It first refreshes the times of the files the
daemon keeps where a cleaner may clean once they are due (`refreshRound`), and then sleeps until an
event or its first deadline (`Session.pollTimeout`): the session's next tick, a retired transport's
drain, admission's retry, the next refresh, and without a signal pipe a timer that asks whether the
program has ended; while a connection's framer holds a message it does not sleep. The caller may
bound the wait with `limitMs`, as a release that holds the name does (`release`) and a suite that
drives the round by hand does. A connection is read only while its framer holds nothing, and each
gives one release of its framer a round (`framing_exact`); while an upgrade waits for the framers,
no connection is read and none is admitted (`upgradeAsked`). The program's end is asked after as
the session's process decides (`Session.asksOf`): when the signal pipe carried a byte, every round
without one, in the round that reads the end of the program's terminal, which a program that alone
held it closes as it ends, and, of a program the daemon took over, which is not its child, when its
pidfd polls readable; and a stop signal the pipe carried is the session's event, before the
program's end when it came first, as the session's process reads the pipe and ends the round
(`Session.process.stopOf`, `endOfRound`). The round that raises the session's ending reads each
open connection once more, at most 64 KiB, without waiting, since its socket is nonblocking, and
gives the session, ahead of the ending's events, the fences its framer then holds ahead of any
other message, which the session answers before it ends (`framing_exact`): a client that keeps
writing gets one read more, and a fence behind input or any other request the session did
not step goes unanswered. -/
def pollRound (rt : Rt M) (limitMs : Option Nat := none) : IO (Rt M × List Event) := do
  let now ← monotonicMs
  let rt ← refreshRound rt now
  let rt ← expireConns rt now
  -- a write that has ended feeds back first, and the one that waited for it starts
  let (rt, saved) ← collectSave rt
  let rt ← collectRecord rt
  let rt ← collectFinal rt
  let rt ← collectHandoff rt
  let rt ← lookReplacing rt
  -- an upgrade that waits for the framers reads from no connection and admits none
  let waiting := !rt.upgrades.isEmpty
  let mut deadlines : List Nat := (M.wake rt.st).toList
  if !rt.busy.isEmpty then
    deadlines := (now + saveCheckMs) :: deadlines
  if let some limit := limitMs then
    deadlines := (now + limit) :: deadlines
  -- once the terminal has closed, the program's end usually follows at once
  if rt.signals.isNone && rt.ending.isNone then
    deadlines := (now + if rt.ptyOpen then 1000 else rt.reapWaitMs) :: deadlines
  for c in rt.conns do
    if let some deadline := c.closeBy then
      deadlines := deadline :: deadlines
  if let some retryAt := rt.acceptAfter then
    if now < retryAt then
      deadlines := retryAt :: deadlines
  -- a framer that holds a message releases one each round, which does not wait, while the daemon
  -- reads its connection
  if rt.conns.any fun c => Session.framer.holds c.framer && c.reads then
    deadlines := now :: deadlines
  deadlines := (rt.refreshedAt.getD now + Linger.Session.process.refreshMs) :: deadlines
  let timeout := Linger.Session.process.pollTimeout now deadlines
  let accepting := rt.conns.length < maxClients && rt.acceptAfter.all (now ≥ ·) && !waiting
  -- snapshot: only these conns are in the poll set; accepts during
  -- this round join the NEXT one (revs stays index-aligned)
  let polled := rt.conns
  let watchEnd := rt.ending.isNone && rt.signals.isSome
  -- a program the daemon took over is not its child, whose end no signal tells: its pidfd does
  let watchTaken := rt.ending.isNone && rt.programFd.isSome
  let mut fds : Array UInt32 :=
    #[rt.listenFd, if rt.ptyOpen then rt.ptyFd else closedFd,
      if watchEnd then rt.signals.getD closedFd else closedFd, rt.notifyFd.getD closedFd,
      if watchTaken then (rt.programFd.map (·.fd)).getD closedFd else closedFd]
  let mut evts : Array UInt32 :=
    #[(if accepting then POLLIN else 0),
      POLLIN ||| (if Session.queue.owed rt.ptyIn != 0 then POLLOUT else 0), POLLIN, POLLIN, POLLIN]
  for c in polled do
    fds := fds.push c.fd
    evts :=
      evts.push
        ((if c.closing || Session.framer.holds c.framer || waiting || !c.reads then 0
          else POLLIN) |||
          (if c.pending then POLLOUT else 0))
  let mut rt := rt
  -- a poll that fails finds nothing ready but what the round reads without waiting, the signal
  -- pipe and the program's pidfd, so that the daemon hears its stop and the program's end
  let mut revs := unpolled fds.size watchEnd watchTaken
  try
    revs ← poll fds evts timeout
  catch err =>
    rt := rt.fails s!"its poll failed: {err}"
  let mut events : List Event := saved
  -- listen fd
  if revs[0]! &&& POLLIN != 0 then
    -- The same cap covers every owned transport, including logical closes
    -- whose accepted stream is still draining. Connections beyond it wait in
    -- the kernel backlog until a slot is released.
    for _ in List.range (maxClients - rt.conns.length) do
      try
        let a ← accept rt.listenFd
        if a < 0 then
          break
        let fd := a.toUInt64.toUInt32
        try
          setNonblock fd
        catch err =>
          close fd
          throw err
        rt ← rt.admit { fd }
        rt := { rt with acceptAfter := none }
        events := events ++ [.connected fd.toNat]
      catch err =>
        if rt.acceptAfter.isNone then
          report s!"linger: client admission paused; retrying: {err}"
        rt := { rt with acceptAfter := some ((← monotonicMs) + acceptRetryMs) }
        break
  -- pty
  let ptyRev := revs[1]!
  if ptyRev &&& POLLOUT != 0 then
    rt ← flushPty rt
  -- whether this round read the terminal's end, which the end of a program that alone held it
  -- makes it read
  let mut closed := false
  if rt.ptyOpen && ptyRev &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
    try
      match ← read rt.ptyFd (USize.ofNat Linger.Session.outputChunk) with
      | some bs =>
        if bs.size > 0 then
          events := events ++ [.ptyOut bs.toList]
      | none =>
        -- the terminal closed; the session lasts until its program ends, which this round asks
        -- after
        rt := { rt with ptyOpen := false }
        closed := true
    catch err =>
      -- the terminal stays open, and the next round reads it again
      rt := rt.fails s!"reading the program's terminal failed: {err}"
  -- the program's notifications, each one datagram of at most `Notify.cap` bytes, of which the
  -- kernel discards the rest, at most `Notify.perRound` a round; the rest wait for the next round
  if revs[3]! &&& POLLIN != 0 then
    if let some fd := rt.notifyFd then
      try
        for _ in List.range Linger.Session.Notify.perRound do
          match ← read fd (USize.ofNat Linger.Session.Notify.cap) with
          | some bs =>
            if bs.isEmpty then
              break
            events := events ++ [.notified bs.toList]
          | none =>
            -- an empty notification tells nothing
            pure ()
      catch err =>
        report s!"linger: reading the program's notifications failed: {err}"
  -- clients (the polled snapshot only)
  let mut idx := 5
  for c in polled do
    let r := revs[idx]!
    idx := idx + 1
    -- the conn may have been dropped by an earlier iteration's close
    if (rt.conn? c.fd).isNone then
      continue
    if r &&& POLLOUT != 0 then
      match ← flushConn rt.paint rt.standing ((rt.conn? c.fd).getD c) with
      | none =>
        rt ← rt.closeConn c.fd
        if !c.closing then
          events := events ++ [.closed c.fd.toNat]
      | some c' =>
        if c'.closing && !c'.pending then
          rt ← rt.closeConn c'.fd
        else
          rt := rt.setConn c'
    let some current := rt.conn? c.fd | continue
    if current.closing then
      if r &&& (POLLHUP ||| POLLERR) != 0 then
        rt ← rt.closeConn c.fd
      continue
    -- A framer reads only once it holds nothing, and not while an upgrade waits. A cancelled
    -- request may reset a socket with an unread reply: retire that peer through the same
    -- transition as EOF.
    if
        r &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 && !Session.framer.holds current.framer &&
          !waiting then
      let received ←
        try
          read c.fd 65536
        catch _ =>
          pure none
      match received with
      | some bs =>
        if bs.size > 0 then
          rt := rt.setConn { current with framer := Session.framer.take current.framer bs.toList }
      | none =>
        rt ← rt.closeConn c.fd
        events := events ++ [.closed c.fd.toNat]
    -- one release a round: the input before the framer's first request, and that request, while
    -- the daemon reads the connection, whose replies and notices its outbox holds come to at most
    -- `outbufCap`
    if let some current := (rt.conn? c.fd).filter (·.reads) then
      let (framer, released) := Session.framer.release current.framer c.fd.toNat
      rt := rt.setConn { current with framer }
      events := events ++ released
  -- the program's end, whatever still holds its terminal, and the daemon's stop: the pipe
  -- carries each kind that came since the last read once, in the order the kinds came, a 0 for a
  -- child's end and a stop signal's number (`Os.Shell.signalRead`, `Os.Signal.Piped`). The end is
  -- asked after as the session's process decides of what the round told it (`Session.asksOf`):
  -- every round with no pipe, and with one, when the pipe polled readable, when this round read
  -- the terminal's end and, of a program the daemon took over, when its pidfd polled readable. The
  -- bytes are read first, so a signal after this read wakes the next round.
  let mut heard : List UInt8 := []
  let carried := watchEnd && revs[2]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0
  if carried then
    if let .ok bytes← (signalRead (rt.signals.getD closedFd)).toBaseIO then
      heard := bytes.toList
  let taken := watchTaken && revs[4]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0
  let asked := Linger.Session.process.asks { piped := rt.signals.isSome, carried, closed, taken }
  let mut ended : List Event := []
  if rt.ending.isNone && asked then
    match ← (programEnd rt.program).toBaseIO with
    | .error err =>
      -- the program runs on, as far as the daemon knows, and a later round asks again
      rt := rt.fails s!"asking whether the program ended failed: {err}"
    | .ok none =>
      if !rt.ptyOpen then
        rt := { rt with reapWaitMs := min 1000 (2 * rt.reapWaitMs) }
    | .ok (some outcome) =>
      rt := { rt with ending := some outcome }
      -- the output it left in the terminal comes first, within a bounded number of reads; a
      -- failed read ends them, and the ending is reported all the same
      if rt.ptyOpen then
        try
          for _ in List.range finalReads do
            match ← read rt.ptyFd (USize.ofNat Linger.Session.outputChunk) with
            | some bs =>
              if bs.isEmpty then
                break
              ended := ended ++ [.ptyOut bs.toList]
            | none =>
              rt := { rt with ptyOpen := false }
              break
        catch err =>
          report s!"linger: reading the program's last output failed: {err}"
      ended := ended ++ [.childExited outcome]
  -- the ending answers each open connection's fences first: those its framer holds ahead of any
  -- other message once it took one more read, which does not wait, of what its socket holds; and a
  -- stop that came before every child's end ends the session even if the program ended too
  let stop := Linger.Session.process.stopOf heard
  let (fenced, told) := Linger.Session.process.endOfRound stop ended
  if fenced then
    for c in rt.conns do
      if !c.closing then
        let received ←
          try
            read c.fd 65536
          catch _ =>
            pure none
        let (framer, fences) :=
          Session.framer.fences c.framer c.fd.toNat [(received.getD ByteArray.empty).toList]
        rt := rt.setConn { c with framer }
        events := events ++ fences
  events := events ++ told
  return (rt, events)

/-- Stop admitting work and drain accepted bytes, with a finite grace period.
Every poll freezes its fd list; no session events execute after `.exit`. -/
def drainConns (rt : Rt M) : IO (Rt M) := do
  let mut rt := rt
  let deadline := (← monotonicMs) + Linger.Session.process.drainTimeoutMs
  while !rt.conns.isEmpty do
    let now ← monotonicMs
    rt ← expireConns rt now
    if rt.conns.isEmpty then
      break
    if now ≥ deadline then
      break
    let polled := rt.conns
    let fds := (polled.map (·.fd)).toArray
    let revs ← poll fds (Array.replicate fds.size POLLOUT) (Int32.ofNat (min 100 (deadline - now)))
    for (c, i) in polled.zipIdx do
      if revs[i]! &&& (POLLOUT ||| POLLHUP ||| POLLERR) != 0 then
        match ← flushConn rt.paint rt.standing c with
        | some c =>
          if c.pending then
            rt := rt.setConn c
          else
            rt ← rt.closeConn c.fd
        | none =>
          rt ← rt.closeConn c.fd
  for c in rt.conns do
    rt ← rt.closeConn c.fd
  return rt

/-- The line a starting daemon logs the first time it finds a lock held: it waits for its locks
up to the process's `claimWaitMs`, the hang bound (`patient`), since an offline reader holds both
only while it loads and prints a checkpoint, which a loaded host slows. `connectUpsert` waits for
this daemon's socket or report at most `socketWaitCapMs` before it takes the request's ticket,
which this daemon takes at its commit point, once it holds its locks and has read its checkpoint,
or as it first reports. -/
def claimWaitLine (name : String) : String :=
  s!"linger: session '{name}' is busy; waiting up to {Linger.Session.process.claimWaitMs} ms for \
    its locks"

/-- The line a daemon logs when it could not take its daemon lock (`Paths.takeDaemonLock`): it
serves without it, and a process of another runtime directory that shares the state directory
then waits for the name's locks as for a reader's, up to its deadline, before it tells that the
session is live. -/
def daemonLockLine (name : String) : String :=
  s!"linger: session '{name}' could not take its daemon lock; another runtime directory's \
    commands wait for its locks before they tell it is live"

/-- The line a command says of the session `name` when the daemon that answers for it says that
its session ended: that daemon holds the name only until its last writes are over
(`Session.Disk.Next.hold`), so nothing starts under it meanwhile. -/
def endingLine (name : String) : String :=
  s!"session '{name}' has ended; its daemon holds the name until its last writes are over"

/-- The line `start` says of the saved session `name` that holds the name, from the bytes of its
end record, `record`, which the daemon reads holding the name's locks: when the record says that
the program exited, that it ended, and how, which an attach at a terminal shows and then discards;
when it says that a signal from outside linger ended the program, or that linger could not see how
it ended (`Outcome.interrupts`), that it is saved, and how the program ended, and when it says no
end, that it is saved, either of which an attach resumes; each time, that `kill` discards it. -/
def savedLine (name : String) (record : Option (List UInt8)) : String :=
  match record.bind Linger.Session.Record.decode with
  | some (.ended outcome) =>
    let how := (Linger.Session.Shell.Client.Ending.outcome outcome).describe
    if outcome.interrupts then
      s!"session '{name}' is saved ({how}); attach to resume it, or kill it to discard it"
    else
      s!"session '{name}' ended ({how}); attach to see it, which discards it, or kill it to \
        discard it"
  | _ => s!"session '{name}' is saved; attach to resume it, or kill it to discard it"

/-- Retry a held startup claim while the daemon waits for its holder (`Paths.holderAt`), the
session with ID `id`: never while a daemon that answers on the session's socket at `sockPath` says
what it is, live or ended, which `heard` hears, since such a daemon owns the name for its lifetime,
nor while one holds its daemon lock at `daemonPath` in another runtime directory, which no socket
here answers for; and for any other holder until `deadline`, a daemon that tells nothing among
them, its connection lost or silent, as a hung one does, each ask of a daemon's `info` waiting no
longer than the deadline (`Inventory.lookFor`), and read as the process reads a look
(`Process.heard`). Report the first wait. -/
private def claimRetry (id name sockPath daemonPath : String) (deadline : Nat)
    (reported : IO.Ref Bool) (heard : Start.Heard → IO Unit) : IO Bool := do
  let holder : Linger.Session.Claim.Holder ←
    match ← Paths.holderAt sockPath daemonPath with
    | .daemon =>
      match Linger.Session.process.heard (← Inventory.lookFor id deadline) with
      | none =>
        pure .transient
      | some .nobody =>
        pure .daemon
      | some told =>
        heard told
        pure .daemon
    | .transient =>
      pure .transient
  match Linger.Session.names.onLock (some holder) ((← monotonicMs) ≥ deadline) with
  | .wait =>
    unless ← reported.get do
      reported.set true
      report (claimWaitLine name)
    nap deadline 10
  | _ =>
    return false

/-- How a daemon keeps its name's end record: `Linger.Session.Shell.Record`, or nothing in a suite
that serves without one. -/
structure RecordFile (M : Session.Machine Terminal.Vt.Vt Plan) where
  /-- The record's bytes, or `none` when there is no record. -/
  load : IO (Option (List UInt8))
  /-- Replace the record. -/
  save : Linger.Session.Record → IO Unit
  /-- Replace the record unless the check it is given says no right before the replacement's
  commit, which then throws and leaves the record as it was. -/
  saveIf : IO Bool → Linger.Session.Record → IO Unit
  /-- Put back the bytes `load` gave, or remove the record when it gave none. -/
  restore : Option (List UInt8) → IO Unit
  /-- The bytes of the name's final screen, or `none` when there is none. -/
  loadFinal : IO (Option ByteArray)
  /-- Leave the session's terminal as the name's final screen. -/
  saveFinal : M.State → IO Unit
  /-- Put back what `loadFinal` gave, or remove the final screen when it gave none. -/
  restoreFinal : Option ByteArray → IO Unit
  /-- Remove the final screen unless the check it is given says no right before the removal, which
  then throws and leaves it as it was. -/
  dropFinalIf : IO Bool → IO Unit

/-- Answer connection `id` that its request is refused, saying `why`, through the session's
driver, so a connection that is gone is the session's event as for any reply. -/
private def refuse (rt : Rt M) (id : Nat) (why : String) : IO (Rt M) := do
  let (rt, events) ← runEffect rt (.send id (.err why.toUTF8.toList))
  pump rt events

/-- The bytes the binary at `exe`, run with `args` and no input, printed, which the process's
readers read (`Upgrade.readFormats`, `Upgrade.readTakes`), when it ended with status 0 and its
output ended within the process's `probeMs`, the hang bound (`patient`), since a loaded host slows
a probe's answer and never changes it, or why it gave no answer: it cannot be run, it printed more
than an answer holds (`Upgrade.answerCap`), it did not answer in time, or it failed. The binary
runs in a session and process group of its own, and the daemon reaps it only once it has answered,
so that its pid stays its group's id: its answer ends when it has ended and its group has closed its
output, which a child it left in the background holds open as long as it runs. The daemon reads that
output a read at a time of what the cap leaves room for and a byte more (`Upgrade.room`), and holds
no more of it than the cap (`Upgrade.gather_size`). As soon as a probe's output passes the cap, or
once `probeMs` has passed and it has not answered, the probe is killed with its group, SIGKILL, and
reaped within `probeMs` more (`within`), so that the daemon's loop never waits for a probe longer: a
process that left the probe's group is not reached, and the probe's output is read until that
process closes it or it passes the cap, which the daemon no longer waits for. -/
private def probe (exe : String) (args : Array String) : IO (Except String ByteArray) := do
  let child ←
    try
      IO.Process.spawn
          { cmd := exe, args, stdin := .null, stdout := .piped, stderr := .null, setsid := true }
    catch err =>
      return .error s!"cannot be run: {err}"
  -- its output until it ends, or `none` once it passes the cap (`Upgrade.gather_eq_some`)
  let printed ←
    IO.asTask
        (do
          let mut held := ByteArray.empty
          repeat
            let chunk ← child.stdout.read (Linger.Session.process.room held).toUSize
            if chunk.isEmpty then
              break
            let some more := Linger.Session.process.gather held chunk | return none
            held := more
          return some held)
        Task.Priority.dedicated
  let deadline := (← monotonicMs) + Linger.Session.process.probeMs
  let mut ended := Reaped.running
  let mut answered := false
  let mut passed := false
  repeat
    ended ← peekNohang child.pid
    if ← IO.hasFinished printed then
      passed := (← IO.wait printed) matches .ok none
      answered := !passed && ended != .running
    if answered || passed then
      break
    unless ← nap deadline 10 do
      break
  unless answered do
    -- its group, whose id its unreaped leader keeps, ends with it
    discard <| (signalGroup child.pid 9).toBaseIO
    discard <|
        within Linger.Session.process.probeMs 10 do
          return (← reapNohang child.pid) != .running
    if passed then
      return .error s!"printed more than {Linger.Session.process.answerCap} bytes"
    return .error s!"did not answer within {Linger.Session.process.probeMs} ms"
  discard <| reapNohang child.pid
  let answer :=
    match ← IO.wait printed with
    | .ok (some bytes) => bytes
    | _ => ByteArray.empty
  match ended with
  | .exited 0 =>
    return .ok answer
  | .exited code =>
    return .error s!"answered with status {code}"
  | .signaled signal =>
    return .error s!"answered with status {128 + signal.toNat}"
  | _ =>
    return .error "ended with no status"

/-- Why the binary an upgrade names does not get the session, asked whether it takes the handoff
written for it: its answer `asked`, which the daemon read as `taken`, was no, was neither yes nor
no, or was none. -/
private def untaken (asked : Except String ByteArray) (taken : Option Bool) : String :=
  match asked, taken with
  | .error why, _ => s!"{why} when asked whether it takes the session's handoff"
  | .ok _, some false => "does not take the session's handoff"
  | .ok _, _ => "answers neither yes nor no whether it takes the session's handoff"

/-- Every byte the daemon still owes connection `c`, in order and framed as it would send them:
each frame its outbox commits in turn, a repaint's steps with the history's paints `paint` and a
restart's with the session's terminal `v`, until it holds nothing but marks. An upgrade hands the
session over only while its terminal is quiet (`upgradeBlocked`), which leaves no string under way
that a restart would wait for. -/
private def owedOf (paint : Replay.Cache) (v : Terminal.Vt.Vt) (c : Conn) : IO (List UInt8) := do
  let mut chunks : Array (List UInt8) := #[]
  let mut box := c.box
  repeat
    chunks := chunks.push (Session.outbox.pending box).toList
    box := Session.outbox.advance box (Session.outbox.pending box).size
    match Session.outbox.fill (some v) (Replay.nextWith paint Linger.Session.outputChunk) box with
    | none =>
      break
    | some next =>
      box := next
  return chunks.toList.flatten

/-- Why the daemon cannot hand its session over now, if it cannot: the session is ending, its
program's terminal has closed, the program is partway through a control sequence or a
character, which the handoff's terminal codec would forget (`Vt.quiet`), a connection's framer
holds a message the session has not stepped, which the handoff does not carry and `upgradeAsked`
waits for while the daemon reads that connection, or the daemon holds input a person typed, part of
a frame a connection sent or bytes it still owes the program, which the handoff would record
(`input_unrecorded`). -/
private def upgradeBlocked (rt : Rt M) : Option String :=
  if rt.exiting || rt.ending.isSome then some "the session is ending"
  else
    if !rt.ptyOpen then some "the program's terminal has closed"
    else
      if !(M.screen rt.st).quiet then
        some "the program is partway through a control sequence; try again"
      else
        if rt.conns.any (Session.framer.holds ·.framer) then
          some "a connection's requests are still being answered; try again"
        else
          if Session.queue.owed rt.ptyIn != 0 || rt.conns.any (!·.framer.decoder.buf.isEmpty) then
            some "the program has input on its way; try again"
          else none

/-- Replace this daemon's image with the binary at `exe`, which carries the session over, for
connection `asker`, as `Effect.upgrade` asks. The binary must name the handoff format this one
writes when run as `__handoff-formats` (`Upgrade.readFormats`, `Upgrade.proceeds`), and no upgrade
the daemon refused may still have a write in flight (`Process.bars`). The daemon then saves its
checkpoint, which a new image that still cannot take the handoff leaves to resume, and writes the
handoff `Handoff.save` gives, which refuses a session the handoff would lose part of, at a path it
derives within the write, so that a directory linger refuses keeps its image as a full disk does,
each off its loop, and waits for them, and for every other write in flight, which the exec would
cut, at the replace fence, stepping no event, as the session's process decides
(`late_disk_told`): when one fails, or they do not all land within the process's `diskWaitMs`, it
keeps its image, removing the handoff once it lands (`Disk.undoes`), and refuses every upgrade
until the last of them is over (`replacing`). Once they all landed in time it asks the binary, run
as `__handoff-takes handoff`, whether it takes the handoff, which the binary judges by its own load
(`Upgrade.takes`): the very bytes it would resume from, since the daemon steps nothing before the
exec. On any answer but yes within `probeMs` it removes the handoff and keeps its image
(`Upgrade.proceeds`); on a yes it execs the binary as `__upgraded id handoff pid`, keeping its
listener, its pty, its signal pipe, its locks and every connection open (`Os.Shell.execImage`). It
closes nothing first. It returns only when it does not replace its image, with why, once the
session stepped what the fence's collectors fed back, a failed save's, and the daemon carries on
from the state it kept. -/
private def upgradeTo (id : String) (login : Bool) (rt : Rt M) (asker : Nat) (exe : List UInt8) :
    IO (Rt M × String) := do
  let some exe :=
    String.fromUTF8? (ByteArray.mk exe.toArray) | return (rt, "the binary's path is not text")
  unless exe.startsWith "/" do
    return (rt, s!"the binary's path {exe} is not absolute")
  if let some why := upgradeBlocked rt then
    return (rt, why)
  if rt.replacing.any (Linger.Session.process.bars ·.gate) then
    return (rt, "the writes of an earlier upgrade are still on their way to the disk; try again")
  let (some sigRead, some sigWrite) :=
    (rt.signals,
      rt.signalWrite) | return (rt, "the daemon hears its program's end on a timer, and cannot hand that over")
  let formats ←
    match ← probe exe #["__handoff-formats"] with
    | .error why =>
      return (rt, s!"{exe} {why}, so the session keeps running")
    | .ok answer =>
      match Linger.Session.process.readFormats answer with
      | some formats =>
        pure formats
      | none =>
        return (rt, s!"{exe} names no handoff format, so the session keeps running")
  -- the first refusal, which spares the saves and the handoff: the process's decision on the
  -- formats alone, as though the binary took the handoff, which refuses what the decision on both
  -- answers would
  unless Linger.Session.process.proceeds (some formats) (some true) do
    let why :=
      s!"{exe} reads handoff formats {formats}, not format {Linger.Session.Handoff.version}, so \
        the session keeps running"
    return (rt, why)
  let mut conns : List Linger.Session.Handoff.Conn := []
  for c in rt.conns do
    conns :=
      conns ++
        [{ fd := c.fd.toNat, owed := ← owedOf rt.paint (M.screen rt.st) c, closeBy := c.closeBy }]
  let world : Linger.Session.Handoff.World :=
    { listenFd := rt.listenFd.toNat, ptyFd := rt.ptyFd.toNat, childPid := rt.childPid.toNat,
      programFd := rt.programFd.map (·.fd.toNat), signals := (sigRead.toNat, sigWrite.toNat),
      locks := (rt.locks ++ rt.daemonLock.toList).map (·.toNat), conns,
      ptyIn := (Session.queue.pending rt.ptyIn).toList, login, asker }
  -- the handoff of a session it loses nothing of, which the new image loads as the very state
  -- saved (`upgrade_continues`)
  let handoff ←
    match M.save rt.st world with
    | some handoff =>
      pure handoff
    | none =>
      return (rt, "the handoff would lose part of the session, so the session keeps running")
  let saves ← rt.saves.ask (rt.saveWrite rt.st)
  let write ←
    IO.asTask
        (do
          let path ← Paths.handoffPath id
          Os.Shell.writeFile Linger.Os.Env.fileMode path (ByteArray.mk handoff.toArray)
          pure path)
        Task.Priority.dedicated
  let rt :=
    { rt with
      saves, handoff := some write, handedOff := none }
  let waits := rt.busy
  let (rt, w, acts, fedBack) ← await rt .replace waits
  let mut rt := rt
  for act in acts do
    if act == .undo .handoff then
      rt ← dropHandoff rt
  let kept (rt : Rt M) (why : String) : IO (Rt M × String) := do
    return (← pump rt fedBack, s!"{why}, so the session keeps running")
  unless acts.contains (.next .proceed) do
    let failed := waits.filter fun k => !w.unheard.contains k && rt.failing.contains k
    let what : Linger.Session.Disk.Kind → String := fun
      | .checkpoint => "saving the session's checkpoint"
      | .record => "writing the session's record"
      | .final => "writing the session's final screen"
      | .handoff => "writing the handoff"
    let why :=
      match rt.handedOff, failed.head? with
      | some (.error err), _ => s!"writing the handoff failed: {err}"
      | _, some k => s!"{what k} failed"
      | _, none =>
        s!"its writes did not reach the disk within {Linger.Session.process.diskWaitMs / 1000} s"
    return (← kept { rt with replacing := if w.unheard.isEmpty then none else some w } why)
  let some (.ok path) := rt.handedOff | return (← kept rt "the handoff's path is not known")
  let asked ← probe exe #["__handoff-takes", path]
  let taken := asked.toOption.bind Linger.Session.process.readTakes
  unless Linger.Session.process.proceeds (some formats) taken do
    return (← kept (← dropHandoff rt) s!"{exe} {untaken asked taken}")
  -- the exec keeps every descriptor the handoff names (`upgrade_continues`)
  let keep := ((Linger.Session.process.kept world).map UInt32.ofNat).toArray
  try
    execImage exe ((← Paths.childArgs) ++ ["__upgraded", id, path, toString rt.childPid]).toArray
        keep
    return (← kept (← dropHandoff rt) s!"{exe} returned from its exec")
  catch err =>
    return (← kept (← dropHandoff rt) s!"{exe} could not replace the daemon: {err}")

/-- Carry out the first upgrade the rounds asked for, and refuse the others; the daemon carries on
when it does not replace its image, and the connection that asked hears why. The handoff carries
no message a framer holds, so while a connection's framer holds one the upgrade waits, without
refusing, and the rounds go on releasing them: they read from no connection and admit none, so the
wait ends once the framers have released what they held, at most a read's messages each
(`framing_exact`). The rounds release nothing of a connection whose client has yet to read the
replies and notices its outbox holds past `outbufCap` (`Outbox.reads`), and the upgrade waits for
no such framer: it is refused (`upgradeBlocked`), so that a client that does not read holds up
neither the upgrade nor, with it, the reads of every other connection. A session that ends
meanwhile refuses the upgrade. -/
private def upgradeAsked (id : String) (login : Bool) (rt : Rt M) : IO (Rt M) := do
  let (asker, exe) :: others := rt.upgrades | return rt
  let mut rt := { rt with upgrades := [(asker, exe)] }
  for (other, _) in others do
    rt ← refuse rt other "another upgrade is under way"
  if !rt.exiting && rt.conns.any fun c => Session.framer.holds c.framer && c.reads then
    return rt
  rt := { rt with upgrades := [] }
  let (rt', why) ← upgradeTo id login rt asker exe
  report s!"linger: session '{← Names.said id}' did not upgrade: {why}"
  refuse rt' asker why

/-- Give the name up only once the session's last writes are over (`late_disk_told`): the release's
fence waits for the writes in flight, stepping no event, up to the process's `diskWaitMs`, and once
they all landed in time the daemon gives the name up. When one did not, or failed, the daemon says
so in its log and holds the name until every write is over, stepping every event, as a round does:
its ended session answers every request as it does once it ended (`ended_answers`), and the writes
a round asks, which only remove what the session left, wait at a release gate of their own. It
gives the name up once each gate has, writing nothing more to the end record, and admitting no
upgrade, which an ended session refuses. -/
private def release (id : String) (login : Bool) (rt : Rt M) (latest : IO.Ref (Rt M)) : IO (Rt M) :=
  do
  let (rt, first, acts, _) ← await { rt with asked := [] } .release rt.busy
  latest.set rt
  if acts.contains .release then
    return rt
  report s!"linger: session '{← Names.said id}' holds its name until its last writes are over"
  let mut rt := rt
  let mut gates := [first]
  while !gates.isEmpty do
    -- a gate hears its writes end after the round, so the round sleeps no longer than a look
    -- whether a write ended does
    let (polled, events) ← pollRound rt (some saveCheckMs)
    latest.set polled
    let now ← monotonicMs
    let events ← observing polled login events
    -- the ended session steps every event, none of which ends it again
    let stepped ← pump { polled with exiting := false } (events ++ [.tick now])
    rt :=
      { stepped with
        exiting := true, asked := [] }
    let asked := if stepped.asked.isEmpty then [] else [Waiting.start .release stepped.asked now]
    let mut held : List Waiting := []
    for w in gates ++ asked do
      let (w, heard) := w.look rt now
      unless heard.contains .release do
        held := held ++ [w]
    gates := held
    latest.set rt
    rt ← rt.afterRound
  return rt

/-- Serve the session from `latest` until it ends, then end it: what `serve` does once its program
runs, and what an upgraded image does once it has taken the handoff. Each round polls, feeds the
round's events and a tick through the session, carries out an upgrade the round asked for, writes
to the program, and asks the name's end record to say what the daemon sees; a round that fails
goes on with what it read, and the loop naps after it and tells it (`Rt.afterRound`), never giving
the session up for it. Once the session
exits it drains the connections, and gives the name up only once the session's last writes are
over (`release`); however the loop ends, it closes every connection still open, as the runtime's
record of them says (`owned`), saves a last checkpoint unless the session asked for its end
record, leaving that record as the loop last wrote it, stops the program if it still runs, ends
what of the program's process group and terminal session outlives it, waits for every write still
in flight, removing the handoff of an upgrade it refused late
once that lands, reaps the program, unless it took the program over, whose new parent reaps it,
and closes the pty. The signal pipe stays open until the process exits: its handlers write to it
whenever a signal comes, as the system's stop may once the session has ended, and the number of a
pipe it closed may be another descriptor's by then. First it logs what the host keeps from it
(`Os.Shell.lacks`), once an image. -/
def run (id : String) (login : Bool) (latest : IO.Ref (Rt M)) : IO Unit := do
  try
    for lack in ← Os.Shell.lacks do
      report s!"linger: {lack.line}"
    let mut rt ← latest.get
    setNonblock rt.ptyFd
    -- what the record says this daemon sees, before it first sleeps: a summary then reads it
    -- instead of waking the daemon to ask
    rt ← publish rt (← monotonicMs)
    latest.set rt
    while !rt.exiting do
      let (rt', events) ← pollRound rt
      latest.set rt'
      let now ← monotonicMs
      let events ← observing rt' login events
      rt ← pump rt' (events ++ [.tick now])
      rt ←
        try
          upgradeAsked id login rt
        catch err =>
          -- the upgrade is over, and the round fails
          pure (({ rt with upgrades := [] } : Rt M).fails s!"an upgrade failed: {err}")
      rt ← flushPty rt
      if !rt.exiting then
        rt ← publish rt now
      latest.set rt
      rt ← rt.afterRound
    rt ← drainConns rt
    latest.set rt
    -- the name is given up only once the session's last writes are over, and the connections a
    -- release that held it answered meanwhile drain as the others did
    rt ← release id login rt latest
    rt ← drainConns rt
    latest.set rt
  -- the copy of the runtime the loop last kept, when an error it has no answer for ends it, may
  -- still list a connection the loop closed since, and lack one it admitted: the cleanup closes
  -- those the record holds. A loop that ends before its session asked for its end record, as only
  -- such an error ends it, leaves the session to resume: a last checkpoint of the session as it
  -- stands, and the end record as the loop last wrote it, which says that the session runs and
  -- never that it ended, so that nobody is told of an end nobody asked for
  finally
    let mut rt ← latest.get
    for fd in ← rt.owned.modifyGet fun fds => (fds, []) do
      close fd
    unless rt.recorded do
      report "linger: the session's loop ended before its session did; saving it to resume"
      let saves ← rt.saves.ask (rt.saveWrite rt.st)
      rt := { rt with saves }
    discard <| stopProgram rt
    -- what the loop left in flight reaches the disk while the name is still this session's, as a
    -- release waited for every write (`release`)
    rt ← finishSaves rt
    for ended in ← rt.records.finish "the session's record" do
      if let .error err := ended then
        report s!"linger: writing the session's record failed: {err}"
    for ended in ← rt.finals.finish "the session's final screen" do
      if let .error err := ended then
        report s!"linger: {err}"
    rt ← collectHandoff rt (block := true)
    rt ← lookReplacing rt
    -- the program is reaped last: until then its zombie keeps its pid, which is its group's and
    -- its session's id, so ending their other processes reached no one else; a program the
    -- daemon took over is its new parent's to reap
    if rt.programFd.isNone then
      discard <| reapNohang rt.childPid
    close rt.ptyFd

/-- The request of the command that began this daemon, as `start`, `resume` and an attach do: the
command waits a bounded time for the answer, and when that wait runs out it races this daemon for
the request's ticket; when this daemon took it first, the command waits on while it lives, a
bounded time more, after which it says that it cannot tell whether the program started, and an
answer this daemon tells then is one nothing reads. -/
structure Request where
  /-- Take the ticket, once: `true` when this daemon holds it, `false` when the command took it
  first and so answered that nothing starts. -/
  take : IO Bool
  /-- Tell the command what this daemon did, holding the ticket: it takes the ticket first if
  nobody has, and tells nothing when the command took it. -/
  tell : Start.Report → IO Unit
  /-- `tell` at once, though this daemon holds the name on, as one whose start's first writes did
  not reach the disk in time holds it until they are over: a command whose daemon `tell` waits
  for, until it lets the name go, hears it then. -/
  tellNow : Start.Report → IO Unit := tell
  /-- Hear what this daemon's claim of the name's locks heard of the daemon that holds them as it
  gave the claim up, a live or an ended one (`claimRetry`). -/
  heard : Start.Heard → IO Unit := fun _ => pure ()

/-- What a daemon may start from, as its command decided from the name's checkpoint
(`Linger.App.Recovery.decide`): the saved terminal, directory and record fields to resume, `none` for a
new session, or, when it may do neither, the status its command answers and the line it says. -/
abbrev Recovered : Type :=
  Except (UInt8 × String) (Option (Terminal.Vt.Vt × String × List (String × String)))

/-- The spec's name for the operating system's report of a program that could not start: one given
more words and environment than an exec takes was found and could not be run. -/
private def failureOf : SpawnFailure → Linger.Session.Spawn.Failure
  | .directory why => .directory why
  | .notFound why => .notFound why
  | .notRunnable why => .notRunnable why
  | .tooBig why => .notRunnable why

/-- What the operating system resets of a program's start, as linger's request says it. -/
private def resetOf (reset : Linger.Session.Spawn.Reset) : SpawnReset :=
  { dispositions := reset.dispositions, mask := reset.mask, descriptors := reset.descriptors,
    hugePages := reset.hugePages }

/-- Why a program could not start, for a person. -/
private def failureText (failure : Linger.Session.Spawn.Failure) (prog cwd : String) : String :=
  match failure with
  | .directory why => s!"cannot enter the directory {cwd}: {why}"
  | .notFound _ => s!"{prog}: not found"
  | .notRunnable why => s!"{prog}: cannot be run: {why}"

/-- The session's notification socket, bound afresh at `path`, the path its program's
`NOTIFY_SOCKET` names: a file left there, which only a daemon of the session leaves, goes first.
`none`, reported, when it cannot be bound; the program's notifications then go unread. -/
private def bindNotify (path : String) : IO (Option UInt32) := do
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()
  try
    return some (← dgramBind path)
  catch err =>
    report s!"linger: the program's notifications go unread: {err}"
    return none

/-- Refresh the times of the files the daemon of the session `id` keeps where a cleaner may clean,
as the session's process lists them (`Session.process.refreshed`) in its namespace's directories
(`Paths.dirs`), each to now (`Os.Shell.setTimes`); a file that is gone stays gone. -/
private def refreshFiles (id : String) : IO Unit := do
  let dirs ← Paths.dirs
  for path in Linger.Session.process.refreshed dirs.sockets dirs.state id do
    discard <| Os.Shell.setTimes path none

/-- Close the session's notification socket and remove its file, as the session ends. -/
private def unbindNotify (path : String) (fd : Option UInt32) : IO Unit := do
  if let some fd := fd then
    close fd
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()

/-- The locks an image this one replaced handed over, split into the name's two locks and its daemon
lock, the one whose descriptor holds the file the session's daemon lock path names
(`Paths.Listed.daemonLockPath`, `Os.Shell.namesHeld`), which an older image did not hold, and this
one then takes (`Paths.Listed.takeDaemonLock`), as it holds the name's locks. Its exec already
happened, so whatever befalls that take the image serves on: a daemon lock it cannot take, held by
another process or not to be had at its path, it serves without, saying so, as an older linger's
daemon serves. -/
private def handedLocks (n : Paths.Listed) (handed : List UInt32) :
    IO (List UInt32 × Option UInt32) := do
  let path ← n.daemonLockPath
  let mut locks := []
  let mut daemonLock := none
  for fd in handed do
    let held ←
      try
        namesHeld fd path
      catch _ =>
        pure false
    if held && daemonLock.isNone then
      daemonLock := some fd
    else
      locks := locks ++ [fd]
  if daemonLock.isNone then
    daemonLock ←
      try
        n.takeDaemonLock
      catch err =>
        report s!"linger: taking the daemon lock {path} failed: {err}"
        pure none
    if daemonLock.isNone then
      report (daemonLockLine (← Names.said n.name))
  return (locks, daemonLock)

/-- Take over the session of the machine `M` the image this one replaced handed over at `path`, as
`__upgraded` asks, and serve it as `serve` does: the session's whole state, and the listener, the
pty, the signal pipe, the locks and every connection, open at the numbers the handoff names
(`Handoff.load`), with what the old image still owed the program and each connection. The
handoff is read and removed, and the connection that asked hears `done`. Each connection's outbox
owes its debt whole, its client shown output when the session holds it attached, and no
connection is cut, whatever it owes: the first pump's end marks it, as every pump's end does.
Once the handoff loads, a failure before the daemon serves the listener closes it
(`Os.Shell.holdThen`).

The exec already happened, and the image holds the session's program, which ends once the last
descriptor of its terminal's master closes, so nothing the image looks at again ends the session:
it derives the session's paths from the ID as the image it replaced spelled them, once the ID is a
key, with no second look at their directories (`Paths.handed`), which one changed since would
refuse, and serves without what it cannot have, its notification socket or its daemon lock, saying
so (`bindNotify`, `handedLocks`).

A handoff this image does not load, one that does not decode, which a probe that named its format
makes unlikely but cannot exclude, or one that decodes to a session no daemon hands over, leaves
no half-session: the image stops the session's program `pid`, which `__upgraded` names, and the
rest of its terminal session, as a kill does, and keeps the session to resume: the checkpoint the
replaced image saved just before its exec stays, for the first attach to resume, and the name's
end record stays as the replaced image last wrote it, which says that the session runs, never that
it ended, since nobody ended it. Its socket's file and its notification socket go, and every
descriptor the handoff named closes as the process ends. -/
def adopt (M : Session.Machine Terminal.Vt.Vt Plan) (id path : String) (pid : UInt32)
    (saveCkpt : M.State → IO Unit) (dropCkpt : IO Unit) (record : RecordFile M) : IO Unit := do
  ignoreSighup
  let n ← Paths.handed id
  let sockPath ← n.socketPath
  let notifyPath ← n.notifyPath
  let bytes ←
    try
      pure (some (← IO.FS.readBinFile path))
    catch err =>
      report s!"linger: reading the handoff failed: {err}"
      pure none
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()
  let some (st, w) := bytes.bind (M.load ·.toList) |
    do
      report
          s!"linger: session '{← Names.said id}': the handoff from the image this one replaced does not \
            load; stopping its program, and keeping the session to resume from its checkpoint"
      discard <| stopChild { pid }
      try
        endSession { pid }
      catch err =>
        report s!"linger: ending the session's processes failed: {err}"
      discard <| reapNohang pid
      try
        IO.FS.removeFile sockPath
      catch _ =>
        pure ()
      unbindNotify notifyPath none
  -- a live session has left no final screen, so one under its ID is an earlier session's, which
  -- an older linger that began this one did not remove
  try
    record.restoreFinal none
  catch err =>
    report s!"linger: removing an earlier session's final screen failed: {err}"
  let listenFd := UInt32.ofNat w.listenFd
  let (notifyFd, latest) ←
    holdThen listenFd do
        let notifyFd ← bindNotify notifyPath
        let sigRead := UInt32.ofNat w.signals.1
        let sigWrite := UInt32.ofNat w.signals.2
        -- the handed pipe, or, when its ends cannot be taken over, a pipe of this image's own,
        -- whose handlers hear the signals the exec held, which the failed adoption left blocked,
        -- and whose first byte, a 0, has the loop ask at once whether the program ended: a child's
        -- end that the replaced image's handlers wrote to the handed pipe is lost with it, as is
        -- one that a program the upgrade ran between the two images heard, as a shell does
        let signals ←
          try
            adoptSignalPipe sigRead sigWrite
            pure (some (sigRead, sigWrite))
          catch err =>
            match ← signalPipe.toBaseIO with
            | .ok (pipeRead, pipeWrite) =>
              report
                  s!"linger: the signal pipe the image this one replaced handed over could not be \
                taken over, so this image hears signals on a pipe of its own: {err}"
              discard <| (write pipeWrite (ByteArray.mk #[0]) 0).toBaseIO
              pure (some (pipeRead, pipeWrite))
            | .error made =>
              report
                  s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
                daemon at once: {err}; {made}"
              pure none
        let shown (fd : Nat) : Bool := (M.peers st).any fun p => p.id == fd && p.attached
        let conns : List Conn :=
          w.conns.map fun c =>
            { fd := UInt32.ofNat c.fd, closeBy := c.closeBy,
              box := Session.outbox.owing (ByteArray.mk c.owed.toArray) (shown c.fd) }
        -- the handed locks hold the name, so its daemon lock is this image's to keep, or, from an
        -- image that held none, to take
        let (locks, daemonLock) ← handedLocks n (w.locks.map UInt32.ofNat)
        let rt : Rt M :=
          { st, listenFd, ptyFd := UInt32.ofNat w.ptyFd, childPid := UInt32.ofNat w.childPid,
            programFd :=
              w.programFd.map fun fd => { pid := UInt32.ofNat w.childPid, fd := UInt32.ofNat fd },
            conns,
            ptyIn :=
              (Session.queue.offer ptyInCap Session.queue.empty (ByteArray.mk w.ptyIn.toArray)).1,
            owned := ← IO.mkRef (conns.map (·.fd)), signals := signals.map (·.1),
            signalWrite := signals.map (·.2), locks, daemonLock, notifyFd, saveCkpt, dropCkpt,
            saveRecord := record.save, saveFinal := record.saveFinal,
            dropFinal := record.restoreFinal none, refreshFiles := refreshFiles id }
        let (rt, answered) ← runEffect rt (.send w.asker .done)
        let latest ← IO.mkRef (← pump rt answered)
        return (notifyFd, latest)
  try
    run id w.login latest
  finally
    if let some fd := (← latest.get).daemonLock then
      close fd
    close listenFd
    unbindNotify notifyPath notifyFd
    try
      IO.FS.removeFile sockPath
    catch _ =>
      pure ()
    for fd in (← latest.get).locks do
      close fd

/-- What a daemon took of a session it takes over from one that hands nothing over
(`Shell.Takeover`), each a descriptor of this process of an open file the replaced daemon held,
which the replaced daemon's end leaves open, and what it took before that end so that it serves
the session with nothing yet to read (`Session.Takeover.Step.ready`). -/
structure Taken where
  /-- The socket that listens at the session's path. -/
  listenFd : UInt32
  /-- The master of the program's terminal. -/
  ptyFd : UInt32
  /-- The pidfd of the session's program, which is not this daemon's child. -/
  program : Os.Shell.Pidfd
  /-- The descriptors that hold the name's two locks. -/
  locks : List UInt32
  /-- The descriptor that holds the name's daemon lock, which the daemon took as it listened on
  the socket it took, before the replaced daemon ended. -/
  daemonLock : UInt32
  /-- The path of the session's socket, which the daemon removes as it stops listening. -/
  sockPath : String

/-- Serve, as `run` does, the session of the machine `M` a daemon took over from one that hands
nothing over (`Shell.Takeover`): its program, which is not this daemon's child, on the terminal,
at the socket and under the locks `taken` holds, the daemon lock among them, the session booted
from `vt0`, the replaced daemon's last checkpoint or a blank screen, with the record fields
`fields` and the `info` fields `metadata` the replaced daemon's answer gave (`Machine.boot`),
`login` when that answer said the program is the session's login shell. The terminal takes
`vt0`'s size when it has another, which the program hears as SIGWINCH. A live session leaves no
final screen, so one under its ID is an earlier session's, which goes. The daemon binds no
notification socket, which the program's environment names none of, and hears the program's end
on its pidfd (`pollRound`). It reads nothing anew before it serves: the takeover read all it needs
before the replaced daemon ended, so the first thing it does is the `try` whose cleanup closes what
it took, as an upgraded image closes what it was handed (`adopt`), once the session ends. -/
def serveTaken (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (taken : Taken)
    (vt0 : Terminal.Vt.Vt) (fields metadata : List (String × String)) (login : Bool)
    (saveCkpt : M.State → IO Unit) (dropCkpt : IO Unit) (record : RecordFile M) : IO Unit := do
  try
    setNonblock taken.listenFd
    try
      record.restoreFinal none
    catch err =>
      report s!"linger: removing an earlier session's final screen failed: {err}"
    let cols := UInt32.ofNat (Terminal.Vt.clampDim vt0.colCount)
    let rows := UInt32.ofNat (Terminal.Vt.clampDim vt0.rowCount)
    try
      if (← winsizeGet taken.ptyFd) != (cols, rows) then
        winsizeSet taken.ptyFd cols rows
    catch err =>
      report s!"linger: setting the terminal's size failed: {err}"
    let signals ←
      match ← signalPipe.toBaseIO with
      | .ok fds =>
        pure (some fds)
      | .error err =>
        report
            s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
              daemon at once: {err}"
        pure none
    let latest ←
      IO.mkRef
          ({ st := M.boot vt0 fields metadata, listenFd := taken.listenFd, ptyFd := taken.ptyFd,
             childPid := taken.program.pid, programFd := some taken.program, owned := ← IO.mkRef [],
             signals := signals.map (·.1), signalWrite := signals.map (·.2), locks := taken.locks,
             daemonLock := some taken.daemonLock, saveCkpt, dropCkpt, saveRecord := record.save,
             saveFinal := record.saveFinal, dropFinal := record.restoreFinal none,
             refreshFiles := refreshFiles id } :
            Rt M)
    run id login latest
  finally
    close taken.daemonLock
    close taken.listenFd
    discard <| (IO.FS.removeFile taken.sockPath).toBaseIO
    for fd in taken.locks do
      close fd

/-- The environment's entries of the command that began this daemon, which that command handed it
on descriptor 3 (`Start.handEnvironment`), as the word `__handed` before the daemon's own words says
it did: each entry, byte for byte, in its order. The daemon reads them wait by wait, each at most
`handedWaitMs` (`Os.Shell.awaitHanded`), as `Start.handedStep` steps, and then closes descriptor 3:
it holds at most `handedCap` bytes, so it waits at most `handedCap + 1` times, and gives up at a
wait that passes with nothing read, as a command stopped mid-handoff leaves it. Bytes that are no
such environment throw, as bytes cut short by a command that ended before it had handed them all,
and so does a read it gave up. -/
def handedEnvironment : IO (List (List UInt8)) := do
  let mut held := ByteArray.empty
  let mut whole := none
  repeat
    match
      Linger.Session.process.handedStep held
        (← awaitHanded Linger.Session.process.handedWaitMs) with
    | .holds bytes =>
      held := bytes
    | .ends bytes =>
      whole := some bytes
      break
    | .refuses =>
      break
  close 3
  match whole.bind Linger.Session.process.takeEnvironment with
  | some entries =>
    return entries
  | none =>
    throw (IO.userError "descriptor 3 holds no environment a command handed this daemon")

/-- A start's first writes, `writes`, each of the kind it names and given the check its commit
asks, run in order on a thread of their own while the daemon waits for them at the begin fence
(`Disk.Fence.begin`), as the session's process hears them (`gateOf`, `hear`): each one's end, once,
then the clock, every 10 ms, until the fence decides, at most the process's `diskWaitMs` after it
began. Each write asks, right before its commit, the rename or the unlink that makes it, whether
the fence gave it up, which it did from the round its deadline passed, before it hears that
round's clock, or as it heard a write fail: one it gave up leaves the disk as it was, as one that
failed does, and no write after one that failed or was given up begins. The kinds that landed,
once the fence decided that every write landed in time; else `none`, once it told `decided` why,
at once, the write that failed in time and its error, or `none` when its deadline passed first,
put back each write that landed as it heard it land, as `undo` does, and heard the last of them
end, waiting for their thread with no deadline, so that the name goes only then
(`Disk.releases`). -/
private def beginFence (writes : List (Linger.Session.Disk.Kind × (IO Bool → IO Unit)))
    (decided : Option (Linger.Session.Disk.Kind × IO.Error) → IO Unit)
    (undo : Linger.Session.Disk.Kind → IO Unit) : IO (Option (List Linger.Session.Disk.Kind)) := do
  let since ← monotonicMs
  let deadline := since + Linger.Session.process.diskWaitMs
  let gaveUp ← IO.mkRef false
  let ended ← IO.mkRef (#[] : Array (Linger.Session.Disk.Kind × Except IO.Error Unit))
  let commit : IO Bool := do
    return !(← gaveUp.get)
  let writer ←
    IO.asTask
        (do
          for (k, write) in writes do
            let failed := (← ended.get).any fun (_, result) => result matches .error _
            let result ←
              if failed || (← gaveUp.get) then
                pure (.error (IO.userError "the begin fence gave it up"))
              else
                (write commit).toBaseIO
            ended.modify (·.push (k, result)))
        Task.Priority.dedicated
  let mut gate := Linger.Session.process.gateOf .begin (writes.map (·.1)) since
  let mut heard := 0
  let mut landed : List Linger.Session.Disk.Kind := []
  let mut decision : Option Bool := none
  repeat
    let over ← ended.get
    let now ← monotonicMs
    if decision.isNone && now ≥ deadline then
      gaveUp.set true
    let mut ops : List (Linger.Session.Disk.Op × Option (Linger.Session.Disk.Kind × IO.Error)) := []
    for (k, result) in over.toList.drop heard do
      match result with
      | .ok () =>
        ops := ops ++ [(.lands k, none)]
      | .error err =>
        ops := ops ++ [(.fails k, some (k, err))]
    if decision.isNone then
      ops := ops ++ [(.tick now, none)]
    heard := over.size
    for (op, failed) in ops do
      let (next, asked) := Linger.Session.process.hear gate op
      gate := next
      if let .lands k := op then
        landed := landed ++ [k]
      for act in asked do
        match act with
        | .next .proceed =>
          decision := some true
        | .next _ =>
          decision := some false
          gaveUp.set true
          decided failed
        | .undo k =>
          undo k
        | .release =>
          return none
    if decision == some true then
      return some landed
    if decision == some false then
      if heard == writes.length then
        return none
      discard <| IO.wait writer
    else
      discard <| nap deadline 10
  return none

/-- Run a session of the machine `M`, holding both ownership locks from before recovery through
final cleanup. First it closes each descriptor the command that started it left open across exec
(`Os.Shell.closeInherited`), which an image an upgrade started does not (`adopt`). `handed` is the
environment of the command that began it, as that command handed it (`handedEnvironment`), and for a
daemon begun otherwise its own, as its exec gave it (`Os.Shell.environ`): its program starts with
exactly the environment `Start.programEnv` makes of it, each entry byte for byte, whatever the shell
that started the daemon changed of the daemon's own environment, and the daemon reads `handed`'s
`SHELL` and `HOME` as linger reads a variable that names a path (`Start.varOf`): SHELL when its
session runs no program it was given, and HOME when a resumed one's directory is gone. One whose
bytes are not UTF-8, or a HOME unset or empty where the session would run in it (`Env.resumeIn`),
starts nothing, and the daemon tells why on the line the command that began it says before it begins
a daemon, answering `notDone`, and never reads it as unset or as another text. Loading under the
locks prevents a second runtime namespace from reading or overwriting a checkpoint that another
daemon is still using. The claim waits out an offline reader, and a daemon that tells nothing, but
not one that answers for the name, which `start` hears (`claimRetry`); a daemon that answers on the
name's socket while this one holds the locks is read as one ask of its `info` tells, within the
claim's wait, and one that tells nothing then owns the name as far as this daemon can tell, which
says so. The name's end record says the program runs before it starts and how it ended before the
locks are released. A session is saved before anything tells that it runs (`Process.begins`): a new
one by its first save, of its boot, `saveFirst`, which creates its checkpoint and never replaces one
(`start_keeps_saved`), on disk before the daemon listens and its program starts, and a resumed one
by the checkpoint it loaded, whose later saves are `saveCkpt`'s. Its first writes, the previous
final screen's removal, the record that says its program runs and a new session's first save, wait
at the begin fence (`beginFence`): one that fails in time starts nothing, which its command hears as
linger's own failure; writes that do not all land within the fence's wait start nothing, which its
command hears at once as a time limit that ran out, 124 (`Process.unsaved`), while the daemon holds
the name until they are over, putting back each that lands. A session that does not start, for that
or because its program cannot, leaves no checkpoint of its own and the record and final screen as
they were. The daemon tells the command that began it what it did, through its request, `start` or,
for an attach, `asks`: that its program runs, `started`; for `start`, that a live or saved session
holds the name, `running` or `saved`, with the line `savedLine` says of the end record it reads
holding the locks, and for `resume`, that a live one does, `running`; for either, that one that
ended holds it, its daemon until its last writes are over (`endingLine`), `failed` with `notDone`;
that no session holds the name, `missing`; or else that nothing started, `failed`, with the status
that command answers. `missing` and `failed` carry the whole line the command says, which names the
session and says that it did not start, or, a saved one, resume, and why, but for a refusal it would
say before it began a daemon, which is that refusal's line, for one that ended, which is
`endingLine`, and for a refusal of `recover`, which is the line `recover` gives.

Without `start`, as `attach` asks, the daemon resumes the saved session, or starts a new one when
none is saved: `recover true` says which, and a checkpoint that does not decode starts nothing and
stays as it is; it tells the attach what it did through `asks`, and, of a daemon that answers for
the name, nothing, taking the ticket, as the attach finds that daemon. A session it starts new holds
the name of `client`, the client whose request began the daemon, as its starter (`Start.started`); a
resumed one keeps the fields it saved. With `start`, it takes the name only when no live, ended or
saved session holds it, never resumes one, decided before the program's start by the result of one
that goes, since a session that holds the name keeps it whatever the start would do
(`Start.result`), a look at the name's checkpoint that fails otherwise than ENOENT reading as one
that found it (`Process.saved`), runs the program in `cwd` or not at all, and tells `start` what it
did. With `resume` as well, it runs only a saved session's program again, an ended one included, as
`recover false` decides, and starts nothing for a live session or one whose daemon still holds its
name as it ends, a name no session holds (`Start.resumeOf`) or a checkpoint that does not decode.
Whichever command began it, it takes that command's ticket before the session is visible, and
starts nothing when the command took it first (`Start.proceeds`). -/
def serve (M : Session.Machine Terminal.Vt.Vt Plan) (id name : String) (cwd : String)
    (argv : List String) (saveFirst : IO Bool → M.State → IO Unit) (saveCkpt : M.State → IO Unit)
    (dropCkpt : IO Unit) (recover : Bool → IO Recovered) (record : RecordFile M) (client : String)
    (start : Option Request := none) (resume : Bool := false)
    (asks : Request := { take := pure true, tell := fun _ => pure () })
    (handed : Option (List (List UInt8)) := none) : IO Unit := do
  closeInherited
  let entries := handed.getD ((← environ).toList.map (·.data.toList))
  let pathVar (name : String) := (Linger.Session.process.varOf entries name).value name
  let deadline := (← monotonicMs) + Linger.Session.process.claimWaitMs
  let reported ← IO.mkRef false
  let retry :=
    claimRetry id name (← Paths.socketPath id) (← Paths.daemonLockPath id) deadline reported
      (start.getD asks).heard
  Paths.withSessionLockHeld id retry fun locks => do
      ignoreSighup
      let tell (r : Start.Report) : IO Unit := (start.getD asks).tell r
      let didNot (resumes : Bool) (why : String) : String :=
        s!"session '{name}' did not {if resumes then "resume" else "start"}: {why}"
      unless ← Names.reclaim name id do
        -- holding the ID, the name must still lead to it, its entry placed again where a prune
        -- took it while no process held the ID (`Names.reclaim`): a rename onto the name since
        -- the command resolved it gave the name to another session, which this one never takes
        let why := s!"the name '{name}' now leads to another session"
        tell (.failed Linger.Os.Answer.notDone.code.toUInt8 (didNot resume why).toUTF8.toList)
        if start.isNone then
          throw (IO.userError why)
        return
      -- a daemon that answers on the socket though this one holds the name's locks, as one that
      -- keeps them elsewhere would, is read as one ask of its `info` tells, within the claim's
      -- wait, as the process reads a look: one that tells nothing, its connection lost or silent,
      -- owns the name as far as this daemon can tell, which says so
      let sockPath ← Paths.socketPath id
      let some heard := Linger.Session.process.heard (← Inventory.lookFor id deadline) |
        do
          let why := s!"session is owned by another process ({sockPath})"
          tell (.failed Linger.Os.Answer.failed.code.toUInt8 (didNot resume why).toUTF8.toList)
          if start.isNone then
            throw (IO.userError why)
          return
      -- of a start, a look at the checkpoint that fails otherwise than ENOENT tells nothing of a
      -- saved session: it reads as one that found the checkpoint, whose read, holding the name's
      -- locks, refuses as every command refuses it, so that the start starts nothing
      -- (`start_keeps_saved`)
      if let some req := start then
        let saved :=
          (Linger.Session.process.saved (← Os.Shell.lookFound (← Paths.ckptPath id))).getD true
        if resume then
          match Linger.Session.process.resumes heard saved with
          | .running =>
            req.tell .running
            return
          | .ending =>
            req.tell (.failed Linger.Os.Answer.notDone.code.toUInt8 (endingLine name).toUTF8.toList)
            return
          | .missing =>
            -- its log says what its command says, so that no daemon leaves its log empty
            let why := s!"no session '{name}'"
            report s!"linger: {why}"
            req.tell (.missing why.toUTF8.toList)
            return
          | .resume =>
            pure ()
        else
          if let .held plan := Linger.Session.process.result heard saved none then
            match plan with
            | .saved =>
              -- the saved session's line, read holding the name's locks: a checkpoint that does
              -- not decode is refused as every command refuses it, and of one that does the end
              -- record says whether its program ended
              match ← recover false with
              | .error (status, why) =>
                req.tell (.failed status why.toUTF8.toList)
              | .ok _ =>
                let line := savedLine name (← record.load.toBaseIO).toOption.join
                req.tell (.saved line.toUTF8.toList)
            | .ending =>
              req.tell
                  (.failed Linger.Os.Answer.notDone.code.toUInt8 (endingLine name).toUTF8.toList)
            | _ =>
              req.tell .running
            return
      -- the daemon that answers holds the session, which the attach that began this one finds
      if heard != .nobody then
        discard <| asks.take
        return
      -- a start loads no checkpoint; anything else resumes the saved session or, when a new one
      -- may start, starts one when none is saved, and starts nothing over a checkpoint that does
      -- not decode, which stays as it is; a refusal's `why` is the line its command says: no
      -- session's, which names the name, or the refusal of a checkpoint that does not decode, and
      -- its log says it too, for an attach and for no session
      let recovered ←
        if start.isSome && !resume then
          pure (.ok none)
        else
          recover !resume
      if let .error (status, why) := recovered then
        let missing := status == Linger.Os.Answer.notFound.code.toUInt8
        tell (if missing then .missing why.toUTF8.toList else .failed status why.toUTF8.toList)
        if start.isNone || missing then
          report s!"linger: {why}"
        return
      let saved := recovered.toOption.join
      let resumes := saved.isSome
      -- a session that does not start for a variable it reads says why as its command says it
      -- before it begins a daemon, answering `notDone`, and an attach's daemon says `logged` in its
      -- log, a line that names the session
      let refuse (why logged : String) : IO Unit := do
        tell (.failed Linger.Os.Answer.notDone.code.toUInt8 why.toUTF8.toList)
        if start.isNone then
          report s!"linger: {logged}"
      -- A new session runs in `cwd` or not at all. A resume runs in its saved directory, or in
      -- the home when that is gone, HOME as its command had it, else the account's
      -- (`Env.homeDir`, `Env.resumeIn`), and then says so in the log and, through
      -- `Start.metadata`, in the info field saved_dir.
      let mut cwd := cwd
      if let some (_, dir, _) := saved then
        -- HOME only where the resume would run in it
        let present ← System.FilePath.isDir dir
        let home : Except String (Option String) := if present then .ok none else pathVar "HOME"
        match home with
        | .error why =>
          refuse why (didNot resumes why)
          return
        | .ok home =>
          let home := Linger.Os.Env.homeDir home (some (← Paths.entryHome))
          match Linger.Os.Env.resumeIn name home dir present with
          | .ok run =>
            cwd := run
            if run != dir then
              report s!"linger: session '{name}' resumes in {run}: its directory {dir} is gone"
          | .error why =>
            refuse why why
            return
      let restore := saved.map (fun (vt, _, fields) => (vt, fields))
      -- SHELL only where the session would run it, given no program
      let mut shell : Option String := none
      if argv.isEmpty then
        match pathVar "SHELL" with
        | .error why =>
          refuse why (didNot resumes why)
          return
        | .ok value =>
          shell := value
      -- The socket lock excludes another cooperating listener, even if connect
      -- failed for a reason other than a stale socket. Only a holder deletes a lock file.
      try
        IO.FS.removeFile sockPath
      catch _ =>
        pure ()
      -- The commit point, before the session is visible: the daemon takes the ticket of the
      -- request that began it, `start`'s, `resume`'s or an attach's, and when the command that
      -- asked took it first, having stopped waiting, this daemon starts nothing and tells
      -- nothing, as that command answered.
      unless Linger.Session.process.runs (← (start.getD asks).take) do
        return
      let (prog, args) := Linger.Session.process.programOf (Linger.Os.Env.shellOf shell) argv
      -- Preserve the checkpoint's terminal state and dimensions. Clamp only at
      -- the syscall boundary; resizing the restored VT would reset its margins.
      let vt0 := M.bootVt (restore.map (·.1))
      let created ← realtimeS
      -- a resumed session keeps the fields it saved; a new one starts with its starter's name
      let fields :=
        match restore with
        | some (_, saved) => saved
        | none => Linger.Session.process.started client
      let metadata (pid : String) :=
        Linger.Session.process.metadata name pid (toString created)
          (String.intercalate " " (prog :: args.toList)) cwd (saved.map fun (_, dir, _) => dir)
      -- The name is this session's from here on: should the daemon end without saying how
      -- its program ended, a reader that holds the name hears that the ending is unknown,
      -- never the previous session's, and no capture shows the previous session's final
      -- screen, which goes first, so that no record names this session beside it. These first
      -- writes, the final screen's removal, the record that says the program runs and a new
      -- session's first save, wait at the begin fence (`beginFence`): one that fails in time
      -- starts nothing, which its command hears as linger's own failure once every write that
      -- landed is put back; writes that do not all land within the fence's wait start nothing,
      -- which its command hears at once as a time limit that ran out (`Process.unsaved`), while
      -- this daemon holds the name until they are over, putting back each that lands. A session
      -- that does not start once they landed removes its first save and puts the previous record
      -- and final screen back. A final screen that cannot be read, or put back, is reported and
      -- changes no start's answer.
      let previous ← record.load
      let previousFinal ←
        try
          record.loadFinal
        catch err =>
          report
              s!"linger: the final screen cannot be read, so a start that fails cannot put \
            it back: {err}"
          pure none
      let putFinalBack : IO Unit := do
        try
          record.restoreFinal previousFinal
        catch err =>
          report s!"linger: putting the final screen back failed: {err}"
      let putBack : IO Unit := do
        try
          if restore.isNone then
            dropCkpt
        finally
          try
            record.restore previous
          finally
            putFinalBack
      -- what the fence puts back of each first write that landed, saying what it could not
      let undo : Linger.Session.Disk.Kind → IO Unit
        | .final => putFinalBack
        | .record => do
          try
            record.restore previous
          catch err =>
            report s!"linger: putting the session's record back failed: {err}"
        | .checkpoint => do
          try
            dropCkpt
          catch err =>
            report s!"linger: removing the session's first save failed: {err}"
        | .handoff => pure ()
      -- why the start's first writes start nothing, as the process answers each: the write
      -- that failed in time, told once the fence put back each that landed, or none when they
      -- did not all land within the fence's wait, told at once, since this daemon then holds
      -- the name until they are over, which may be long after
      let decided (failed : Option (Linger.Session.Disk.Kind × IO.Error)) : IO Unit := do
        let waited := Linger.Session.process.diskWaitMs / 1000
        let why :=
          match failed with
          | some (.checkpoint, err) => s!"its first checkpoint could not be saved: {err}"
          | some (_, err) => toString err
          | none => s!"its first writes did not reach the disk within {waited} s"
        let told : Start.Report :=
          .failed (Linger.Session.process.unsaved failed.isNone).code.toUInt8
            (didNot resumes why).toUTF8.toList
        if failed.isNone then
          try
            (start.getD asks).tellNow told
          catch err =>
            report s!"linger: telling that the start's first writes are late failed: {err}"
        else
          tell told
        if start.isNone then
          report s!"linger: {didNot resumes why}"
      -- A session is saved before anything tells that it runs: a resumed one by the checkpoint
      -- it loaded, a new one by its first save, of its boot, before its program starts, whole
      -- and durably (`Disk.Durable`), which the begin fence heard land; one that no save holds
      -- starts nothing.
      let some landed ←
        beginFence
            ([(.final, record.dropFinalIf), (.record, (record.saveIf · (.running none)))] ++
              if restore.isSome then []
              else [(.checkpoint, (saveFirst · (M.boot vt0 fields (metadata ""))))])
            decided undo | return
      unless Linger.Session.process.begins (restore.isSome || landed.contains .checkpoint) do
        let why := "no save holds it"
        tell
            (.failed (Linger.Session.process.unsaved false).code.toUInt8
              (didNot resumes why).toUTF8.toList)
        if start.isNone then
          report s!"linger: {didNot resumes why}"
        putBack
        return
      let started ← IO.mkRef false
      -- from here until its program runs, a session that does not start leaves nothing behind
      try
        let (listenFd, daemonLock, notifyPath, notifyFd) ←
          listenThen sockPath do
              -- a failure here closes the listener (`listenThen`), which, left open, would take the
              -- connection by which this daemon's caller asks whether a live daemon holds the name,
              -- and so answer that one does
              let daemonLock ← Paths.takeDaemonLock id
              if daemonLock.isNone then
                report (daemonLockLine name)
              let notifyPath ← Paths.notifyPath id
              return (daemonLock, notifyPath, ← bindNotify notifyPath)
        try
          setNonblock listenFd
          -- before the program starts, so its end always reaches the pipe; without one, every
          -- poll round asks whether the program has ended, and a stop signal has its default
          -- action
          let signals ←
            match ← signalPipe.toBaseIO with
            | .ok fds =>
              pure (some fds)
            | .error err =>
              report
                  s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
                    daemon at once: {err}"
              pure none
          let spawned ←
            trySpawnPty (UInt32.ofNat (Terminal.Vt.clampDim vt0.colCount))
                (UInt32.ofNat (Terminal.Vt.clampDim vt0.rowCount)) cwd prog args
                (resetOf Linger.Session.process.reset)
                (some
                  ((Linger.Session.process.programEnv id notifyPath entries).toArray.map
                    List.toByteArray))
          if let .error reported := spawned then
            let failure := failureOf reported
            let why := didNot resumes (failureText failure prog cwd)
            tell (.failed (Linger.Session.process.failureStatus failure) why.toUTF8.toList)
            if start.isNone then
              -- `serveDaemon` writes it to the log after `linger: `, as `main` writes every error,
              -- before it reports
              throw (IO.userError why)
            return
          let .ok (pid, ptyFd) := spawned | return
          started.set true
          tell .started
          let st := M.boot vt0 fields (metadata (toString pid))
          -- The cleanup reads the runtime as each round left it, the program's ending included,
          -- whatever fails after that round.
          let latest ←
            IO.mkRef
                ({ st, listenFd, ptyFd, childPid := pid, owned := ← IO.mkRef [],
                   signals := signals.map (·.1), signalWrite := signals.map (·.2), locks,
                   daemonLock, notifyFd, saveCkpt, dropCkpt, saveRecord := record.save,
                   saveFinal := record.saveFinal, dropFinal := record.restoreFinal none,
                   refreshFiles := refreshFiles id } :
                  Rt M)
          run id argv.isEmpty latest
        finally
          if let some fd := daemonLock then
            close fd
          close listenFd
          unbindNotify notifyPath notifyFd
          discard <| (IO.FS.removeFile sockPath).toBaseIO
      finally
        unless ← started.get do
          putBack

end Linger.Session.Shell.Daemon
