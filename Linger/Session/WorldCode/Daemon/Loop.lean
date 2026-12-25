module

public import Os.WorldCode
import Os.CoreCode.Write
public import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreCode.Outbox
import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Wire
public import Terminal.CoreCode.Replay
public import Linger.Session.CoreCode.Process -- shake: keep (the compiler unfolds `process.Gate` publicly)
import Linger.Session.WorldCode.Daemon.Writers

public section

/-! # Linger.Session.Shell.Daemon.Loop — the poll loop around a session machine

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
once its boot, which counts as unsaved work, is saved, at its first tick, the session's first save
(`serve`).

`Linger/Session/Proofs/Buf.lean` proves the input buffer's cap and removal of written prefixes, and
`Linger/Session/Proofs/Outbox.lean` the outbox's. `packages/terminal/Terminal/Proofs/Replay.lean`
proves the cursor's exact stream,
progress and storage bound. Runtime scheduling and short-write handling are
`IO`, so source gates tie these proved operations to their actual consumers.

Checkpoint effects are wired to checkpoint hooks from `Linger.Session.Shell.Resume`: the daemon
knows *when*, that module knows *what*. No file system and no other process holds up the loop
(`loop_off_disk`): every write to the disk a running session asks, a checkpoint's save or removal,
the name's end record and its final screen's save or removal, an upgrade's handoff and its removal,
and each refresh of its files' times, runs on the disk's writer (`Writers`), one of its kind at a
time, and a later request replaces any that waits, so a slow disk holds up no answer and no output
(`Offloop`, `collectSave`), but the placement of the final screen an ending is told after, which
runs on the placements'; each line of its log goes to the log's writer, which tells the lines it
drops (`log_lines_told`), each look at its program's foreground to the look's, and an upgrade's
probes to the probe's. A new session's first writes, before the session listens, flush nothing and
run on a thread of their own, which holds up only the start they are part of (`beginFence`). The
name's end record is written whenever what the daemon sees of the output changes (`publish`), so a
summary reads the record instead of waking the daemon. Where what comes next needs a write on disk,
the daemon waits at a fence for the writes in flight it waits for, as the session's process decides
(`late_disk_told`, `Process.fenceWaits`): it tells how the program ended once the final screen is in
place, flushed to no device (`flushes_follow`, `Process.fenceFlushes`), the placement a call of its
own that runs on a thread no save runs on, behind no flush (`Process.finalCall`,
`placement_apart`), replaces its image once every write, its log's lines among them, is on disk,
and gives the name up once every write but its log's is over, the flushed save of that final
screen among them, which it asks as that fence begins, after the ending was told (`Rt.askDue`); a
fence that waited the process's `diskWaitMs` in vain tells the ending all the same, saying so in the
daemon's log, refuses the upgrade, removing its handoff once that lands, or holds the name,
answering every request, until the last write is over (`await`, `release`).
-/

namespace Linger.Session.Shell.Daemon

open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP close setNonblock read poll write winsizeSet accept
  kill signalGroup signalSession signalRead peekNohang reapNohang echoOf monotonicMs realtimeS nap
  execImage)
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
screen's, looks whether it has ended. A write usually ends within milliseconds; its end starts
the write that waited for it, tells the session how a save went, which retries a failed one and
tells its attached clients, and lets a release that holds the name give it up, none of which needs
it at once; the round that hears it steps it without waiting (`pollRound`). -/
def saveCheckMs : Nat := 50

/-- A stopped-reading *child* cannot grow the daemon either: past this many
unwritten bytes the newest whole `.input` frame is dropped, as a tty drops input
when its own buffer fills (`IMAXBEL`). One frame is one read of the keyboard, so
no UTF-8 sequence or escape is split. -/
def ptyInCap : Nat := outbufCap

/-- Writes of one kind that the daemon does off its loop (`Session.Offloop`), each with the call
it is, which names its writer (`Process.callOn`): at most one runs, on that writer
(`Writers.call`), and a later one replaces any that waits for it (`Session.Offloop.ask`). So a
slow disk holds up no answer and no output, and writes are coalesced and never queue. -/
abbrev Offloop : Type :=
  Linger.Session.Offloop (Task (Except IO.Error Unit)) (Linger.Session.Loop.Call × IO Unit)

/-- Hand `write`, the call `c`, to its writer now (`Writers.call`), or after the running write in
place of any that waits. -/
def Offloop.ask (w : Offloop) (c : Linger.Session.Loop.Call) (write : IO Unit) : IO Offloop := do
  match Linger.Session.process.ask w (c, write) with
  | (w, none) =>
    return w
  | (w, some (c, write)) =>
    return { w with running := some (← Writers.call c write) }

/-- How the running write ended, once it has, or after waiting for it with `block`; the write that
waited for it then goes to its writer, as the call it is. `none` while it runs, or when none
does. -/
def Offloop.collect (w : Offloop) (block : Bool := false) :
    IO (Offloop × Option (Except IO.Error Unit)) := do
  let some task := w.running | return (w, none)
  unless block || (← IO.hasFinished task) do
    return (w, none)
  let ended ← IO.wait task
  match Linger.Session.process.done w with
  | (w, some (c, write)) =>
    return ({ w with running := some (← Writers.call c write) }, some ended)
  | (w, none) =>
    return (w, some ended)

/-- A write of the session's checkpoint the daemon asked for, as it tells the session of it: when
it was asked, by the monotonic clock in milliseconds and by the real-time clock in seconds since the
epoch, whether it saves the checkpoint or removes it, and whether the session heard that it is late
(`lateSave`). -/
structure SaveAsk where
  /-- When it was asked, by the monotonic clock, in milliseconds. -/
  mono : Nat
  /-- When it was asked, by the real-time clock, in seconds since the epoch: the moment whose state
  a save holds. -/
  wall : Nat
  /-- Whether it saves the checkpoint, rather than removing it. -/
  saves : Bool
  /-- Whether the session heard that it is late. -/
  late : Bool := false

/-- A write of the session's checkpoint asked now, a save or, with `saves` false, a removal. -/
def SaveAsk.now (saves : Bool) : IO SaveAsk := do
  return { mono := ← monotonicMs, wall := (← realtimeS).toNat, saves }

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
  /-- The removal of an upgrade's handoff while it runs, off the loop (`dropHandoff`). -/
  dropping : Option (Task (Except IO.Error Unit)) := none
  /-- The words that come first in the command line of the image an upgrade execs, which the
  daemon reads as it builds its runtime (`Paths.childArgs`). -/
  childArgs : List String := []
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
  /-- checkpoint hooks from `Linger.Session.Shell.Resume`: the save of a state, asked at the
  second since the epoch it is given, which the checkpoint holds as when its daemon asked for it
  (`Checkpoint.Ckpt.asked`) -/
  saveCkpt : M.State → Nat → IO Unit
  /-- Delete the session's checkpoint; a failure is reported, not fatal. -/
  dropCkpt : IO Unit
  /-- Checkpoint saves, off the loop. -/
  saves : Offloop := {}
  /-- The asks of the running write of the checkpoint and of the one waiting for it, in step with
  `saves` (`Rt.askSave`, `collectSave`). -/
  saveAsks : Option SaveAsk × Option SaveAsk := (none, none)
  /-- Whether a save the session asked for raised before its writer took it, which the next
  collection tells the session as a save that failed (`collectSave`). -/
  saveRaised : Bool := false
  /-- Replace the name's end record, as `RecordFile.save` does; nothing in a suite that serves
  without one. -/
  saveRecord : Linger.Session.Record → IO Unit := fun _ => pure ()
  /-- Leave the session's terminal as the name's final screen, flushed to the device or not as
  its flag says, as `RecordFile.saveFinal` does; nothing in a suite that serves without one. -/
  saveFinal : Bool → M.State → IO Unit := fun _ _ => pure ()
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
  /-- The refresh of those files' times while it runs, off the loop (`refreshRound`). -/
  refreshing : Option (Task (Except IO.Error Unit)) := none
  /-- Writes of the name's final screen and its removals, off the loop. -/
  finals : Offloop := {}
  /-- The state an ending placed as the name's final screen before it was told, until the release
  asks its flushed save (`Rt.askDue`). -/
  finalDue : Option M.State := none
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
  /-- Whether the log's writer held lines it had yet to write when the daemon last looked
  (`Writers.logBusy`): a write of the log in flight, which an upgrade's exec waits for
  (`Disk.waitsFor`). -/
  logInFlight : Bool := false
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

/-- A save of the session's checkpoint (`saveCkpt`), asked at `wall`, the second since the epoch
that the checkpoint holds as when its daemon asked for it, whose failure says what failed. -/
private def Rt.saveWrite (rt : Rt M) (st : M.State) (wall : Nat) : IO Unit := do
  try
    rt.saveCkpt st wall
  catch err =>
    throw (IO.userError s!"checkpoint save failed: {err}")

/-- The removal of the session's checkpoint (`dropCkpt`), whose failure says what failed. -/
private def Rt.dropWrite (rt : Rt M) : IO Unit := do
  try
    rt.dropCkpt
  catch err =>
    throw (IO.userError s!"checkpoint delete failed: {err}")

/-- Hand `write`, a write of the session's checkpoint asked as `ask` says, to its writer, as
`saves` does (`Offloop.ask`): now, when none runs, or after the running one in place of any that
waits, its ask kept beside it in step (`saveAsks`). -/
def Rt.askSave (rt : Rt M) (write : IO Unit) (ask : SaveAsk) : IO (Rt M) := do
  let saves ← rt.saves.ask (.write .checkpoint) write
  return { rt with
      saves,
      saveAsks := if rt.saves.running.isSome then (rt.saveAsks.1, some ask) else (some ask, none) }

/-- A save of the name's final screen (`saveFinal`), flushed to the device when `flush`, whose
failure says what failed. -/
private def Rt.finalWrite (rt : Rt M) (flush : Bool) (st : M.State) : IO Unit := do
  try
    rt.saveFinal flush st
  catch err =>
    throw (IO.userError s!"saving the final screen failed: {err}")

/-- The removal of the name's final screen (`dropFinal`), whose failure says what failed. -/
private def Rt.dropFinalWrite (rt : Rt M) : IO Unit := do
  try
    rt.dropFinal
  catch err =>
    throw (IO.userError s!"removing the final screen failed: {err}")

/-- Hand a save of the name's final screen to its writer (`finals`), after a write of it in flight
and in place of one waiting for it, flushed to the device as the session's process says a save that
fence `f` waits for is (`Process.fenceFlushes`, `flushes_follow`), and as the call the process says
it is (`Process.finalCall`, `placement_apart`): the one telling an ending waits for flushes nothing
and is a placement, which runs on a thread no save runs on, behind no flush, and the one giving the
name up waits for is durable, a write of the disk's. -/
private def Rt.askFinal (rt : Rt M) (f : Linger.Session.Disk.Fence) (st : M.State) : IO (Rt M) := do
  let finals ←
    rt.finals.ask (Linger.Session.process.finalCall f)
        (rt.finalWrite (Linger.Session.process.fenceFlushes f .final) st)
  return { rt with finals }

/-- Ask the flushed save of the final screen an ending placed before it was told (`finalDue`),
once, as the fence that flushes it begins, the release (`flushes_follow`): after the ending was
told and its connections drained, so that the telling waits for no flush whichever thread makes
the call, the loop itself among them where the disk's writer could not start (`loop_off_disk`). -/
def Rt.askDue (rt : Rt M) : IO (Rt M) := do
  let some st := rt.finalDue | return rt
  return { (← rt.askFinal .release st) with finalDue := none }

/-- The end of the running write of the checkpoint, a save or its removal, once it has ended, or
after waiting for it when `block`: a failure is reported, and fed back to a session that has not
ended as `.checkpointFailed`, so it retries at its next cadence and tells that it failed; a save
that landed is fed back to it as `.checkpointSaved`, with when it was asked, so it tells when the
state its checkpoint holds was; and the write that waited runs next. A save that raised before
its writer took it (`saveRaised`), which was asked after the running write, is fed back after it
as `.checkpointFailed`. An ended session saves nothing more, and is told nothing of its saves;
only it removes its checkpoint. -/
def collectSave (rt : Rt M) (block : Bool := false) : IO (Rt M × List Event) := do
  let (saves, ended) ← rt.saves.collect block
  let ask := rt.saveAsks.1
  let raised := if rt.saveRaised && !rt.recorded then [Event.checkpointFailed] else []
  let rt :=
    ({ rt with
            saves, saveAsks := if ended.isSome then (rt.saveAsks.2, none) else rt.saveAsks,
            saveRaised := false } :
          Rt M).heard
      .checkpoint ended
  match ended with
  | some (.error err) =>
    report s!"linger: {err}"
    return (rt, (if rt.recorded then [] else [.checkpointFailed]) ++ raised)
  | some (.ok ()) =>
    match ask with
    | some ask =>
      return (rt, (if ask.saves && !rt.recorded then [.checkpointSaved ask.wall] else []) ++ raised)
    | none =>
      return (rt, raised)
  | none =>
    return (rt, raised)

/-- The session told that the save of its checkpoint that runs is late (`.checkpointLate`), once
the process's `diskWaitMs` passed since it was asked and it has not ended, once for each save; and
nothing once the session asked for its end record, as `collectSave` then tells it nothing. -/
def lateSave (rt : Rt M) (now : Nat) : Rt M × List Event :=
  match rt.saveAsks.1 with
  | some ask =>
    if
        ask.saves && !ask.late && !rt.recorded &&
          decide (now ≥ ask.mono + Linger.Session.process.diskWaitMs) then
      ({ rt with saveAsks := (some { ask with late := true }, rt.saveAsks.2) }, [.checkpointLate])
    else (rt, [])
  | none => (rt, [])

/-- Wait for the running write of the checkpoint and the one waiting for it, however the loop
ended, before giving the name up: what a session leaves must be on disk while it still holds the
name. Failures are reported and not retried. -/
def finishSaves (rt : Rt M) : IO (Rt M) := do
  for ended in ← rt.saves.finish "the session's checkpoint" do
    if let .error err := ended then
      report s!"linger: {err}"
  return { rt with
      saves := {}, saveAsks := (none, none) }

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
  let records ← rt.records.ask (.write .record) (rt.saveRecord (.running (some seen)))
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
it when `block`: the path of the handoff it wrote, or why it failed (`handedOff`); and the end of
the removal of one (`dropping`). -/
private def collectHandoff (rt : Rt M) (block : Bool := false) : IO (Rt M) := do
  let mut rt := rt
  if let some task := rt.dropping then
    if block || (← IO.hasFinished task) then
      discard <| IO.wait task
      rt := { rt with dropping := none }
  let some task := rt.handoff | return rt
  unless block || (← IO.hasFinished task) do
    return rt
  let ended ← IO.wait task
  rt :=
    { rt with
      handoff := none, handedOff := some (ended.mapError toString) }
  return rt.heard .handoff (some (ended.map fun _ => ()))

/-- Remove the handoff this image wrote, if one is on disk, as an upgrade that does not replace the
image leaves none, on the disk's writer, after any removal in flight (`Writers.remove`). -/
private def dropHandoff (rt : Rt M) : IO (Rt M) := do
  let some (.ok path) := rt.handedOff | return { rt with handedOff := none }
  return { rt with
      handedOff := none, dropping := some (← Writers.remove path) }

/-- Whether a write of kind `k` is in flight: one runs, which a write waiting for it follows, and of
the log, its writer held lines when the daemon last looked (`logInFlight`). -/
private def Rt.inFlight (rt : Rt M) : Linger.Session.Disk.Kind → Bool
  | .checkpoint => rt.saves.running.isSome
  | .record => rt.records.running.isSome
  | .final => rt.finals.running.isSome
  | .handoff => rt.handoff.isSome || rt.dropping.isSome
  | .log => rt.logInFlight

/-- The kinds of the writes in flight, each once. -/
private def Rt.busy (rt : Rt M) : List Linger.Session.Disk.Kind :=
  Linger.Session.Disk.kinds.filter rt.inFlight

/-- The kinds of the writes in flight that fence `f` waits for, as the session's process says
(`Process.fenceWaits`), each once. -/
private def Rt.busyFor (rt : Rt M) (f : Linger.Session.Disk.Fence) :
    List Linger.Session.Disk.Kind := rt.busy.filter (Linger.Session.process.fenceWaits f)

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
a save's end feeds back, and of the log, whether its writer still holds lines (`Writers.logBusy`).
-/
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
    | .log =>
      rt := { rt with logInFlight := ← Writers.logBusy }
  return (rt, events)

/-- Wait at fence `f` for the writes in flight of the kinds `waits`, stepping no event, until the
fence decides as the session's process decides (`late_disk_told`): within the process's
`diskWaitMs` once every write landed, and without them at its end, or at once when one failed. It
looks every 10 ms, collecting the end of each write as its collector does. The runtime, the gate
the fence leaves, what it asked, in order, and the events a save's end fed back. -/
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
session lists every process on the host, so it looks every 50 ms. The look before each signal and
the looks of SIGHUP's wait only ask whether a process of the session still runs, since a second
SIGHUP can mean something else to a program, such as a reload; the looks of the wait of a SIGKILL
to the group send SIGKILL again, which reaches a process started after a listing, as one forked
while the signal went out. -/
private def endAll (program : Program) (programEnded : IO Bool) : IO Unit := do
  let gone (signal : UInt32) : IO Bool := do
    if program.taken.isSome then
      programEnded
    else
      return (← programEnded) && (← signalSession program.pid signal) == 0
  for send in Linger.Session.process.ending do
    if ← gone 0 then
      return
    deliver program send
    let look : UInt32 := if send.target == .group && send.signal == 9 then 9 else 0
    if ← within send.wait 50 (gone look) then
      return

/-- How the program ended, ending it first if it still runs, with the rest of its group and its
terminal session, in one pass of `Session.Stop.ending` whose looks wait for them all (`endAll`),
and `unknown` if it has not ended once the last wait is over. A stop that cannot even look whether
the program ended is reported and answers `unknown`. The daemon's child stays unreaped
(`programEnd`). -/
def stopChild (program : Program) : IO Outcome := do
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
have ended, before anyone hears how the session ended or its end record says so: when a wait
already said how the program ended, what of its group and its session outlives it is ended
(`endSession`); else the program is ended with the rest, in one pass of `Session.Stop.ending`
(`stopChild`), whose waits are those the bound on a kill's path counts once
(`kill_told_within`). A stop that cannot end them is reported, and answers how the program ended
as far as it saw. The daemon's child stays unreaped (`programEnd`). -/
private def stopProgram (rt : Rt M) : IO Outcome := do
  match rt.ending with
  | some outcome =>
    try
      endSession rt.program
    catch err =>
      report s!"linger: ending the session's processes failed: {err}"
    return outcome
  | none =>
    stopChild rt.program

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
  -- a write waits on the disk, which answers and output must never wait on: each runs on the
  -- disk's writer, one of its kind at a time, and a request that finds one running replaces any
  -- that waits for it; `collectSave` feeds how a save ended back to the session later, dated as
  -- the checkpoint is, by when it was asked
  | .checkpoint => do
    let ask ← SaveAsk.now true
    let rt ← rt.askSave (rt.saveWrite st ask.wall) ask
    return ({ rt with asked := withKind rt.asked .checkpoint }, ())
  -- the delete runs after a save in flight, in place of one waiting for it, so that no save puts
  -- the checkpoint back after it
  | .dropCheckpoint => do
    let rt ← rt.askSave rt.dropWrite (← SaveAsk.now false)
    return ({ rt with asked := withKind rt.asked .checkpoint }, ())
  -- the final screen is in place before anyone hears how the program ended, so a capture that
  -- follows what it heard finds it: the daemon waits for it at the tell fence, stepping no event,
  -- and for no flush, of it or of any save under way, as the session's process says of that fence
  -- (`flushes_follow`, `placement_apart`): it flushes nothing and runs on the placements' thread,
  -- where no save runs, so that a device slow to flush holds up no telling of the ending; once the
  -- fence decides without it, as when the file system holds it up or it fails, the daemon tells how
  -- the program ended all the same and says so in its log (`late_disk_told`). Its flushed save is
  -- due from then (`finalDue`) and asked as the release begins, once the ending was told and its
  -- connections drained (`Rt.askDue`, `release`), so that the telling waits for none of it,
  -- whichever thread makes the call, and the release waits for it
  | .finalScreen => do
    let rt ← rt.askFinal .tell st
    let rt := { rt with asked := withKind rt.asked .final }
    let (rt, _, acts, _) ← await rt .tell (rt.busyFor .tell)
    if acts.contains (.next .tellUnsaved) then
      report "linger: the session's final screen is not on disk; telling how it ended all the same"
    return ({ rt with finalDue := some st }, ())
  -- a kill of an ended session discards its final screen, after a write of it in flight, and a
  -- flushed save of it still due is due no more
  | .dropFinalScreen => do
    let finals ← rt.finals.ask (.write .final) rt.dropFinalWrite
    return ({ rt with
          finals, finalDue := none, asked := withKind rt.asked .final },
        ())
  -- the end record is written once the session's processes have ended, as every ending ends them
  -- first (`.stopProgram`), after a write of the record in flight and in place of one waiting for
  -- it; the release waits for it (`release`)
  | .record r => do
    let records ← rt.records.ask (.write .record) (rt.saveRecord r)
    return ({ rt with
          records, final := some r, recorded := true, asked := withKind rt.asked .record },
        ())
  | .exit => do
    return (rt, ())
  -- the image is replaced after the round, once every effect of it has run (`upgradeAsked`)
  | .upgrade id exe => do
    return ({ rt with upgrades := rt.upgrades ++ [(id, exe)] }, ())

/-- An effect's failure, as its reply says it: its client gone, its transport closed if the daemon
still owns it; its checkpoint unsaved, which the next collection tells the session
(`saveRaised`); its program's ending unknown. -/
private def failed (rt : Rt M) : (eff : Effect Plan) → BaseIO (Rt M × Driver.Reply eff)
  | .send id _ | .replay id _ | .close id => do
    let fd := UInt32.ofNat id
    match ← (rt.closeConn fd).toBaseIO with
    | .ok rt =>
      return (rt, true)
    | .error _ =>
      return ({ rt with conns := rt.conns.filter (·.fd != fd) }, true)
  | .checkpoint => do
    return ({ rt with saveRaised := true }, ())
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
(`Os.Shell.foreground`, whose report the world claim `Pty.Foreground` is about), which the look's
writer reads, the loop waiting `Loop.lookMs` at most for it (`Writers.look`), and whether its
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
  let reported ← Writers.look rt.ptyFd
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
(`files_outlast_cleaners`). The refresh runs on the disk's writer (`Writers.call`), and the loop
never waits for it: a later round hears its end and reports a failure, and while one runs, it is
the refresh that comes due. The next refresh is due as though this one had been made. -/
private def refreshRound (rt : Rt M) (now : Nat) : IO (Rt M) := do
  let mut rt := rt
  if let some task := rt.refreshing then
    if ← IO.hasFinished task then
      if let .error err← IO.wait task then
        report s!"linger: refreshing the times of the session's files failed: {err}"
      rt := { rt with refreshing := none }
  unless Linger.Session.process.refreshDue rt.refreshedAt now do
    return rt
  if rt.refreshing.isSome then
    return { rt with refreshedAt := some now }
  let refreshing ← Writers.call .refresh rt.refreshFiles
  return { rt with
      refreshing := some refreshing, refreshedAt := some now }

/-- One poll round: gather events from fd readiness. It first tries again to start the writers'
threads that could not start, once the try is due (`Writers.restart`), refreshes the times of the
files the daemon keeps where a cleaner may clean once they are due (`refreshRound`), and then
sleeps until an event or its first deadline (`Session.pollTimeout`): the session's next tick, the
next try to start those threads, a retired transport's drain, admission's retry, the next
refresh, and without a signal pipe a timer that asks whether the program has ended; while a
connection's framer holds a message, or the round holds events it collected before it polls, what
it heard of the session's saves (`collectSave`, `lateSave`), it does not sleep. The caller may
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
  let restartAt ← Writers.restart now
  let rt ← refreshRound rt now
  let rt ← expireConns rt now
  -- a write that has ended feeds back first, and the one that waited for it starts; then a save
  -- that runs past its deadline is told late
  let (rt, saved) ← collectSave rt
  let (rt, late) := lateSave rt now
  -- the events the round holds before it polls, which come first and which its poll does not wait
  -- for; the round's other collections give none
  let held := saved ++ late
  let rt ← collectRecord rt
  let rt ← collectFinal rt
  let rt ← collectHandoff rt
  let rt ← lookReplacing rt
  -- an upgrade that waits for the framers reads from no connection and admits none
  let waiting := !rt.upgrades.isEmpty
  let mut deadlines : List Nat := (M.wake rt.st).toList
  if rt.busy.any (· != .log) then
    deadlines := (now + saveCheckMs) :: deadlines
  if let some limit := limitMs then
    deadlines := (now + limit) :: deadlines
  if let some due := restartAt then
    deadlines := due :: deadlines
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
  -- the round steps the events it holds without waiting: a quiet session's poll would hold them,
  -- and what they tell the session's clients, until some other event or the next refresh
  if !held.isEmpty then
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
  let mut events : List Event := held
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

/-- Answer connection `id` that its request is refused, saying `why`, through the session's
driver, so a connection that is gone is the session's event as for any reply. -/
private def refuse (rt : Rt M) (id : Nat) (why : String) : IO (Rt M) := do
  let (rt, events) ← runEffect rt (.send id (.err why.toUTF8.toList))
  pump rt events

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

/-- Why the daemon refuses an upgrade to the binary at `exe` whose path is not absolute, which it
says at once, before any look at the disk. -/
def notAbsolute (exe : String) : String := s!"the binary's path {exe} is not absolute"

/-- Replace this daemon's image with the binary at `exe`, which carries the session over, for
connection `asker`, as `Effect.upgrade` asks. The binary must name the handoff format this one
writes when run as `__handoff-formats` (`Upgrade.readFormats`, `Upgrade.proceeds`), and no upgrade
the daemon refused may still have a write in flight (`Process.bars`). The daemon then saves its
checkpoint, which a new image that still cannot take the handoff leaves to resume, and writes the
handoff `Handoff.save` gives of the session as it is once that save landed, which it tells
(`.checkpointSaved`), since the image is replaced only once every write landed, each attached
client owed what that tells it of the session's saves (`saves_shown`), and which refuses a session
the handoff would lose part of, at a path it derives within the write, so that a directory linger refuses keeps its image as a full disk does,
each on the disk's writer, and waits for them, and for every other write in flight, which the exec
would cut, the lines its log's writer holds among them (`Disk.waitsFor`), at the replace fence,
stepping no event, as the session's process decides (`late_disk_told`); from the fence's start to
the exec it offers its log no line, so that the image it replaces loses none (`log_lines_told`).
When one fails, or they do not all land within the process's `diskWaitMs`, it keeps its image,
removing the handoff once it lands (`Disk.undoes`), and refuses every upgrade until the last of
them is over (`replacing`). Once they all landed in time it asks the binary, run as
`__handoff-takes handoff`, whether it takes the handoff, which the binary judges by its own load
(`Upgrade.takes`): the very bytes it would resume from, since the daemon steps nothing before the
exec. Each probe runs on the probe's writer, which the daemon waits for no longer than the probe's
answer and its kill take (`Writers.probe`). On any answer but yes it removes the handoff and keeps
its image (`Upgrade.proceeds`); on a yes it execs the binary as `__upgraded id handoff pid`,
keeping its listener, its pty, its signal pipe, its locks and every connection open
(`Os.Shell.execImage`). It closes nothing first. It returns only when it does not replace its
image, with why, once the session stepped what the fence's collectors fed back, a save's end,
and the daemon carries on from the state it kept. -/
private def upgradeTo (id : String) (login : Bool) (rt : Rt M) (asker : Nat) (exe : List UInt8) :
    IO (Rt M × String) := do
  let some exe :=
    String.fromUTF8? (ByteArray.mk exe.toArray) | return (rt, "the binary's path is not text")
  unless exe.startsWith "/" do
    return (rt, notAbsolute exe)
  if let some why := upgradeBlocked rt then
    return (rt, why)
  if rt.replacing.any (Linger.Session.process.bars ·.gate) then
    return (rt, "the writes of an earlier upgrade are still on their way to the disk; try again")
  let (some sigRead, some sigWrite) :=
    (rt.signals,
      rt.signalWrite) | return (rt, "the daemon hears its program's end on a timer, and cannot hand that over")
  let formats ←
    match ← Writers.probe exe #["__handoff-formats"] with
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
  -- the handoff of a session it loses nothing of, which the new image loads as the very state
  -- saved (`upgrade_continues`): the session as it is once the save asked here landed, since the
  -- image is replaced only once every write landed, and so the new image tells it; and what that
  -- landing tells each attached client of the session's saves, where it changes them
  -- (`saves_shown`), which this image, stepping nothing before the exec, leaves the new one to owe
  -- the client after what it owes it already
  let ask ← SaveAsk.now true
  let (landed, effs) := M.step rt.st (.checkpointSaved ask.wall)
  -- each effect of the landing a message to a connection, as linger's are (`impl_landing_sends`),
  -- which the new image owes it; any other, which no handoff carries, refuses the upgrade
  let some told :=
    if h : effs.all Linger.Session.Driver.isSend then some (Linger.Session.Driver.toldWithin effs h)
    else
      none | return (rt, "the save's landing asks for what a handoff cannot carry, so the session keeps running")
  let mut conns : List Linger.Session.Handoff.Conn := []
  for c in rt.conns do
    let tells :=
      told.flatMap fun (to, m) => if to == c.fd.toNat then Linger.Session.wire.encode m else []
    conns :=
      conns ++
        [{ fd := c.fd.toNat, owed := (← owedOf rt.paint (M.screen rt.st) c) ++ tells,
           closeBy := c.closeBy }]
  let world : Linger.Session.Handoff.World :=
    { listenFd := rt.listenFd.toNat, ptyFd := rt.ptyFd.toNat, childPid := rt.childPid.toNat,
      programFd := rt.programFd.map (·.fd.toNat), signals := (sigRead.toNat, sigWrite.toNat),
      locks := (rt.locks ++ rt.daemonLock.toList).map (·.toNat), conns,
      ptyIn := (Session.queue.pending rt.ptyIn).toList, login, asker }
  let handoff ←
    match M.save landed world with
    | some handoff =>
      pure handoff
    | none =>
      return (rt, "the handoff would lose part of the session, so the session keeps running")
  let rt ← rt.askSave (rt.saveWrite rt.st ask.wall) ask
  let write ← Writers.handoff id (ByteArray.mk handoff.toArray)
  let rt :=
    { rt with
      handoff := some write, handedOff := none }
  -- the lines of the log are among the writes the exec waits for, and from here to the exec the
  -- daemon offers it none, so that the image it replaces loses none of them
  let rt := { rt with logInFlight := ← Writers.logBusy }
  let waits := rt.busyFor .replace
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
      | .log => "writing the session's log"
    let why :=
      match rt.handedOff, failed.head? with
      | some (.error err), _ => s!"writing the handoff failed: {err}"
      | _, some k => s!"{what k} failed"
      | _, none =>
        s!"its writes did not reach the disk within {Linger.Session.process.diskWaitMs / 1000} s"
    return (← kept { rt with replacing := if w.unheard.isEmpty then none else some w } why)
  let some (.ok path) := rt.handedOff | return (← kept rt "the handoff's path is not known")
  let asked ← Writers.probe exe #["__handoff-takes", path]
  let taken := asked.toOption.bind Linger.Session.process.readTakes
  unless Linger.Session.process.proceeds (some formats) taken do
    return (← kept (← dropHandoff rt) s!"{exe} {untaken asked taken}")
  -- the exec keeps every descriptor the handoff names (`upgrade_continues`)
  let keep := ((Linger.Session.process.kept world).map UInt32.ofNat).toArray
  try
    execImage exe (rt.childArgs ++ ["__upgraded", id, path, toString rt.childPid]).toArray keep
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
  reportNamed id "linger: session '" s!"' did not upgrade: {why}"
  refuse rt' asker why

/-- Give the name up only once the session's last writes are over (`late_disk_told`): the release's
fence asks the flushed save of the final screen its ending placed (`Rt.askDue`), waits for it and
for the writes in flight, stepping no event, up to the process's `diskWaitMs`, and once they all
landed in time the daemon gives the name up. When one did not, or failed, the daemon says
so in its log and holds the name until every write is over, stepping every event, as a round does:
its ended session answers every request as it does once it ended (`ended_answers`), and the writes
a round asks, which only remove what the session left, wait at a release gate of their own. It
gives the name up once each gate has, writing nothing more to the end record, and admitting no
upgrade, which an ended session refuses. -/
private def release (id : String) (login : Bool) (rt : Rt M) (latest : IO.Ref (Rt M)) : IO (Rt M) :=
  do
  -- the flushed save of the final screen the ending placed, which this fence waits for with the
  -- writes in flight; the runtime the loop keeps holds it from here, so that nothing asks it again
  let rt ← rt.askDue
  latest.set rt
  let (rt, first, acts, _) ← await { rt with asked := [] } .release (rt.busyFor .release)
  latest.set rt
  if acts.contains .release then
    return rt
  reportNamed id "linger: session '" "' holds its name until its last writes are over"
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
pipe it closed may be another descriptor's by then. From its start, the lines of its log go to the
log's writer (`Writers.beginLoop`). -/
def run (id : String) (login : Bool) (latest : IO.Ref (Rt M)) : IO Unit := do
  try
    Writers.beginLoop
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
      let ask ← SaveAsk.now true
      rt ← rt.askSave (rt.saveWrite rt.st ask.wall) ask
    discard <| stopProgram rt
    -- what the loop left in flight reaches the disk while the name is still this session's, as a
    -- release waited for every write (`release`)
    rt ← finishSaves rt
    for ended in ← rt.records.finish "the session's record" do
      if let .error err := ended then
        report s!"linger: writing the session's record failed: {err}"
    -- a loop an error ended before its release asked the flushed save of a final screen its
    -- ending placed asks it here
    rt ← rt.askDue
    for ended in ← rt.finals.finish "the session's final screen" do
      if let .error err := ended then
        report s!"linger: {err}"
    rt ← collectHandoff rt (block := true)
    rt ← lookReplacing rt
    -- the removal the replace fence asked of a handoff that landed late
    rt ← collectHandoff rt (block := true)
    -- the program is reaped last: until then its zombie keeps its pid, which is its group's and
    -- its session's id, so ending their other processes reached no one else; a program the
    -- daemon took over is its new parent's to reap
    if rt.programFd.isNone then
      discard <| reapNohang rt.childPid
    close rt.ptyFd

end Linger.Session.Shell.Daemon
