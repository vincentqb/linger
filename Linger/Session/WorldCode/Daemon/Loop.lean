module

import Os.WorldCode
import Os.CoreCode.Write
public import Linger.Session.CoreCode.Outbox
import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Wire
public import Terminal.CoreCode.Replay
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Offer
public import Linger.Session.CoreSpec.Offer
public import Linger.Session.WorldCode.Daemon.Hold
import Linger.Session.WorldCode.Daemon.Writers

public section

/-! # Linger.Session.Shell.Daemon.Loop — the poll loop around a session machine

The loop of a session's worker (`Linger/Session/CoreSpec/Hold.lean`), which serves the session while
its holder keeps the program (`Daemon/Hold.lean`). The session machine it runs (`Session.Machine`),
linger's (`Linger.Session.impl`) as the Lean API serves it, owns protocol and session decisions, and
the worker reads it through its fields alone. This file schedules fd readiness, executes effects,
and drains accepted streams.

What the program writes and tells, a stop its holder hears and the program's end come from the
holder, as items; what the program is given and asked goes to it. Each round the worker says all it
did in one word, the events the session stepped among it, before any client sees any of it
(`settle`), and it may end at any instant: the holder starts another from the last round it said.
From time to time it gives the holder the session packed, in place of the notes that led to it
(`rebase`). An upgrade execs the binary it names in the worker's place, which goes on as any worker
does, with every connection (`upgradeTo`): it writes no file, and waits, serving on, only for the
writes then under way (`Rt.replacing`).

Each client owns one outbox, which the daemon keeps through linger's outbox alone,
`Linger.Session.outbox`, the outbox `outbox_exact` states: the bytes it committed to write, then the
messages and repaints it holds, in order, a repaint advancing by at most one new frame per flush. A
client that falls behind is never cut: at the end of each round, once each client was written what
its socket takes, the daemon marks every outbox with the session's terminal and the time (`settle`).
One that then owes more than `outbufCap`, or more than its client takes to be drawn anew with some
of it a second old (`Outbox.limits`), drops the output it holds after its first mark, a restart
taking its place, which it writes, once the session passes no string, as what its client missed of
the history and a repaint of the terminal as it then stands. So a client that is owed more than it
takes to be drawn anew is owed nothing a second old, or a repaint (`shown_in_time`), and one that
stops for less than a second is written all it is owed. No reply or notice, how the session ended
among them, is dropped. The worker gives the program only its terminal's answers and focus events,
never what a client says (`program_hears_exactly`): it counts what the program was given of them and
has yet to read, and drops those past `ptyInCap` (`queuePty`).

Each connection's reads pass through its framer (`Framer`), linger's codec's decoder, which holds
the messages a read completes until the session steps them, and which the daemon keeps through
linger's framing alone, `Linger.Session.framer`, the framing `framing_exact` states. The daemon
reads from a connection only while its framer holds nothing, and each round steps one release of
it, at most one message, so that a round does the work of at most one request a connection, however
many a read carried, and its poll does not wait while a framer holds one. The releases give the
session every message the connection's bytes decode, in order, each stepped once the effects of the
one before have run, so that every request is answered, one reply each (`Session.Bounds`); a framer
holds at most a fifth of one read's bytes in messages, and one more (`framing_exact`); and the
daemon neither reads nor releases a connection's messages while the replies and notices its outbox
holds pass `outbufCap` (`Outbox.reads`), so that a client that writes many requests without reading
its replies waits for its own replies, and is never cut for it.

The round that raises the session's ending, its program's end or a stop signal, reads each open
connection once more, at most 64 KiB, without waiting, and gives the session, ahead of the
ending's events, the `info` requests its framer then holds ahead of any other message, which the
session answers before it ends: the fences a client writes after its frames, so that one whose
frames the session stepped hears so (`framing_exact`). A client that keeps writing gets that one
read more, and a fence behind a resize or any other request the session did not step goes
unanswered.

Active and retired client transports share the places a daemon has (`Process.admits`), of which
those that only look keep half at most: at a round's end the daemon lets go of the others
(`Process.lets`, `letGo`), so that whoever types, sends, captures or kills finds a place. Logical
close reports `.closed` immediately; accepted bytes may drain until the connection's fixed deadline,
as those of a session that ended do (`drain`).

The session ends when its program does, or when a stop signal stops the daemon. The holder hears
both, a child's end and SIGHUP, SIGINT, SIGQUIT or SIGTERM, and tells them as the session's events;
a stop signal that reaches the worker is the session's event too (`signalPipe`, `Event.signal`). The
daemon ends no program by itself (`stops_exactly`). A kill asks the program's process group to end
(`Effect.stopProgram`), the first with SIGHUP and a later one with SIGKILL, and the session serves
on until the program has ended, however long that takes it, and then ends as it does when its
program ends by itself. A stop signal hangs the program up (`Effect.hangUp`) and ends the session at
once, saved, with an end record that says which signal stopped it (`Effect.record`); the daemon then
holds the name until the program has ended (`release`). What a program leaves running as it ends
runs on, as it does when any terminal closes. Between events the worker sleeps until the session's
next tick (the machine's `wake`), so an idle session costs no wakeup once its boot, which counts as
unsaved work, is saved, at its first tick, the session's first save (`serve`).

`Linger/Session/Proofs/Outbox.lean` proves the outbox's cap and order.
`packages/terminal/Terminal/Proofs/Replay.lean` proves the cursor's exact stream, progress and
storage bound. Runtime scheduling and short-write handling are `IO`, which the delivery suite
observes.

Checkpoint effects are wired to checkpoint hooks from `Linger.Session.Shell.Resume`: the daemon
knows *when*, that module knows *what*. No file system and no other process holds up the loop
(`loop_off_disk`): every write to the disk a running session asks, a checkpoint's save or removal,
the name's end record and its final screen's save or removal, and each refresh of its files' times,
runs on the disk's writer (`Writers`), one of its kind at a time, and a later request replaces any
that waits, so a slow disk holds up no answer and no output (`Offloop`, `collectSave`); each line of
its log goes to the log's writer, which tells the lines it drops (`log_lines_told`), each look at
its program's foreground to the look's, and an upgrade's probe to the probe's. The name's end record
is written whenever what the daemon sees of the output changes (`publish`), so a summary reads the
record instead of waking the daemon. It tells how the program ended at once, waiting for no write,
since it answers of the ended session from memory for as long as it holds the name. Where what comes
next needs a write on disk, the daemon waits at a fence for the writes in flight that fence waits
for, and goes on once none of them is, as the last of them says and no clock does
(`last_write_decides`, `Process.fenceDecides`, `Rt.stands`). It gives the name up once every write
but its log's is over, the save of the final screen among them, flushed to the device
(`flushes_follow`, `Process.fenceFlushes`), which it asks as that fence begins, after the ending was
told (`Rt.askDue`, `release`), and once its program has ended, which outlives a session that a
signal to the daemon ended; it serves its ended session meanwhile. It replaces its image once none
of its writes is in flight and its log holds every line it offered (`Rt.replacing`), serving on
until then. -/

namespace Linger.Session.Shell.Daemon

open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close read poll write writeAll winsizeSet
  signalRead echoOf monotonicMs realtimeS execImage)
open Linger.Session (Event Effect)
open Terminal
open Terminal.Replay (Plan)

/-- One write attempt of the bytes a client's outbox committed (`Outbox.pending`), skipping the
`sent` bytes the flush loop already got out, its transient cursor and no stored state: the loop
advances the outbox once when it stops (`Outbox.advance`), one copy a flush. The result is `write`'s
(`Os.Write.Result`): the bytes written, none when nothing is owed past `sent`; that the descriptor
is full; or that the peer is gone; other errors throw. -/
private def writeBox (fd : UInt32) (b : Outbox.Box) (sent : Nat) : IO Os.Write.Result :=
  write fd (Session.outbox.pending b) (USize.ofNat sent)

/-- The most a client's outbox owes as a round ends, however new it is (`Outbox.limits`): one that
owes more drops the output it holds after its first mark and repaints its client, as one that owes
more than a redraw takes does once some of it is a second old; and the daemon reads no request of a
client while the replies and notices its outbox holds pass it. -/
def outbufCap : Nat := Session.Outbox.limits.cap

/-- A program that stops reading cannot grow the daemon either: past this many bytes it was given
of its terminal's answers and focus events and has yet to read, the newest of them is dropped whole,
as a tty drops input when its own buffer fills (`IMAXBEL`), so that no escape is split. -/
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

/-- What a save of the session's checkpoint holds beside the session's state, as the daemon asks for
it. -/
structure Save where
  /-- When the daemon asked for it, in seconds since the epoch. -/
  wall : Nat
  /-- What runs in the session: the line of its command, and the directory of its program, `""` where
  the daemon knows none. -/
  ran : Linger.Session.Offer.Ran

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
  `outbox_exact` states, whose output stays within `outbufCap` and the output of one round. -/
  box : Outbox.Box := Session.outbox.owing .empty false
  /-- Logical removal has already been reported. Finish accepted bytes before
  this deadline; repeating a close never extends it. -/
  closeBy : Option Nat := none
  deriving Inhabited

/-- Whether the session already treats this client as closed: `.closed` has been
reported, and the transport only drains owed output until `closeBy`. -/
def Conn.closing (c : Conn) : Bool := c.closeBy.isSome

/-- Whether output is still owed: bytes the client's outbox committed, or anything it holds but a
mark (`Outbox.busy`), which a connection that closed waits to be written, until `closeBy`. -/
def Conn.pending (c : Conn) : Bool := Session.outbox.busy c.box

/-- Whether a write gets the client's outbox somewhere, with the session's terminal at `at?`
(`Rt.standing`): it has bytes committed, or a fill commits a frame (`Outbox.ready`). The daemon asks
whether the client's socket takes bytes, and flushes its outbox, only then: an outbox that owes only
a restart that waits for the end of a string the program is within is pending and not ready, so that
a socket that takes bytes wakes no round that has nothing to write it. -/
def Conn.ready (at? : Option Terminal.Vt.Vt) (c : Conn) : Bool := Session.outbox.ready at? c.box

/-- Whether the daemon reads the client's messages: while the replies and notices its outbox holds
come to at most `outbufCap` (`Outbox.reads`). -/
def Conn.reads (c : Conn) : Bool := Session.outbox.reads outbufCap c.box

/-- The worker's world around the session machine `M`: its state, the session's descriptors, its
holder's channel with what the round at hand has yet to say on it, every owned client transport, and
the checkpoint hooks. -/
structure Rt (M : Session.Machine Terminal.Vt.Vt Plan) where
  /-- The session machine's state; `pump` replaces it with the driver's result. -/
  st : M.State
  /-- The paints of the session's newest history rows, which `pump` follows, each replay fills and
  each replay's steps take (`Replay.nextWith`). -/
  paint : Replay.Cache := Replay.Cache.empty
  /-- What the worker was told it holds of the session, which it packs its session with for the next
  one: its descriptors, and whether its program is its login shell. No connection is in it. -/
  world : Linger.Session.Handoff.World
  /-- The nonblocking listening socket at the session's path. -/
  listenFd : UInt32
  /-- The master of the session's terminal, whose size the worker sets and whose foreground and echo
  it looks at. Its holder reads and writes it. -/
  ptyFd : UInt32
  /-- The worker's end of its holder's channel. -/
  chan : UInt32
  /-- The part of a word of its holder's that the channel gave. -/
  part : ByteArray := .empty
  /-- What its holder read that no round has taken. -/
  items : Hold.Waiting := .none
  /-- How many workers in a row ended as each stepped the first item that waited alone, as this one
  began (`Hold.Start.deaths`). -/
  deaths : Nat := 0
  /-- How many items waited as this worker began (`Hold.Start.waiting`). -/
  waited : Nat := 0
  /-- How many items it took since. -/
  taken : Nat := 0
  /-- How many bytes the program was given and has yet to read, as far as its holder told: never
  fewer than its holder holds, so that what is within `ptyInCap` here is there. -/
  owed : Nat := 0
  /-- What the worker did that it has yet to say (`settle`), but for its note. -/
  round : Hold.Round := {}
  /-- The events the session stepped that the worker has yet to say, while it notes them: up to the
  session's ending. -/
  stepped : Array Event := #[]
  /-- Whether it has said a round. -/
  said : Bool := false
  /-- Whether its holder asked it for a round (`Hold.nudge`) that it has yet to say (`settle`). -/
  nudged : Bool := false
  /-- How many bytes of notes its holder keeps, and how many of the base they follow. -/
  noted : Nat × Nat := (0, 0)
  /-- The session as it was packed while that runs, off the loop, and how many rounds the worker
  said since with a note, and their bytes. -/
  packing : Option (Task (Option ByteArray) × Nat × Nat) := none
  /-- Whether its holder said that it tells nothing more (`Hold.Told.mark`). -/
  marked : Bool := false
  /-- Whether its holder is gone, so that the session ends with this worker, saved. -/
  lost : Bool := false
  /-- Whether the session's program has ended. -/
  ended : Bool := false
  /-- Owned transports, open or draining after a close, in admission order; never more
  than `maxClients` (`Process.admits`). -/
  conns : List Conn := []
  /-- When the worker last let a `wait` go (`letGo`), for which `release` holds the name. -/
  letAt : Option Nat := none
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
  /-- Whether the log told that the program was given more than it reads, so that it records the
  *transition* rather than one line per dropped chunk (which would be the same unbounded-growth
  defect, in the log file). -/
  ptyInFull : Bool := false
  /-- The connections whose transports failed since the last round, which the next one tells the
  session. -/
  failed : List Nat := []
  /-- The read end of the worker's own signal pipe (`signalPipe`), which carries the number of each
  stop signal the worker hears, or `none` when it could not be made: a stop signal then has its
  default action, and its holder starts another worker. -/
  signals : Option UInt32 := none
  /-- The write end of the signal pipe, which a worker that upgrades keeps open for the image that
  replaces it, with the read end, and which a worker keeps open until its process exits: the
  handlers write to it whenever a signal comes. -/
  signalWrite : Option UInt32 := none
  /-- What the signal pipe of the image this one replaced still held, which its first round hears as
  what its own carries. -/
  stops : List UInt8 := []
  /-- The upgrades connections asked for, in order, each with the path of the binary it names
  (`Effect.upgrade`). The worker carries the first out after a round, once its probe answered, once
  no connection's framer holds a message, which its packed session would not carry, and once its log
  has no line to write; and refuses the others. -/
  upgrades : List (Nat × List UInt8) := []
  /-- The probe of the first one's binary, while it runs or once it has answered. -/
  probing : Option (Task (Except IO.Error (Except String ByteArray))) := none
  /-- The words that come first in the command line of the image an upgrade execs, which the worker
  reads as it builds its runtime (`Paths.childArgs`). -/
  childArgs : List String := []
  /-- The path of the binary the worker runs, as it told its holder (`Hold.Said.here`). -/
  exe : String := ""
  /-- Set once the machine emits `.exit`; the poll loop then stops and gives the name up once its
  program has ended and the session's last writes are over (`release`). -/
  exiting : Bool := false
  /-- The line this session's resume has yet to offer a person at its shell's prompt
  (`Offer.next`). -/
  offer : Option Linger.Session.Offer.Due := none
  /-- What the daemon knows of what runs in the session, as its last look that could tell found it, but
  for what the runtime says as it saves, whether the resume's line has yet to be offered (`offer`)
  and whether the program ended by itself (`final`). -/
  seen : Linger.Session.Offer.Seen := {}
  /-- The directory of the session's program, as the last look that could read it found it. -/
  dir : String := ""
  /-- When the session's program last wrote, by the monotonic clock, or the daemon began. -/
  wroteAt : Nat := 0
  /-- When the daemon last asked a look at what runs. -/
  lookedAt : Nat := 0
  /-- What the save last asked holds of what runs. -/
  ran : Option Linger.Session.Offer.Ran := none
  /-- Look at what runs in the session, of what the daemon knew of it: what it knows then, or none
  when the system does not tell, and the directory of the session's program, `""` when it cannot be
  read, as `Resume.look` does; none in a suite that serves without one. -/
  look : Option (Linger.Session.Offer.Seen → IO (Option Linger.Session.Offer.Seen × String)) := none
  /-- That look while it runs, off the loop (`lookRound`). -/
  looking : Option (Task (Except IO.Error (Option Linger.Session.Offer.Seen × String))) := none
  /-- checkpoint hooks from `Linger.Session.Shell.Resume`: the save of a state, with what it holds
  beside it, when its daemon asked for it (`Checkpoint.Ckpt.asked`) and what runs (`Offer.Holds`) -/
  saveCkpt : M.State → Save → IO Unit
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
  /-- The state whose terminal an ending asked to leave as the name's final screen
  (`Effect.finalScreen`), until the release asks its save (`Rt.askDue`). -/
  finalDue : Option M.State := none
  /-- Whether the session asked for its end record (`Effect.record`), which then runs off the loop
  (`records`): a loop that ends before it did saves a last checkpoint instead (`run`). -/
  recorded : Bool := false
  /-- The kinds whose last off-loop write that is over failed, each once (`Rt.stands`). -/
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
  /-- The end record the session asked to leave (`Effect.record`). -/
  final : Option Linger.Session.Record := none
  /-- The rounds that failed. -/
  rounds : Rounds := {}

variable {M : Session.Machine Terminal.Vt.Vt Plan}

/-- The runtime once its round met `what`, an error it has no answer for: the round goes on with
what it read, and the loop naps and tells the round's first such error after it (`Rounds.after`). -/
def Rt.fails (rt : Rt M) (what : String) : Rt M := { rt with rounds := rt.rounds.fails what }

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
start meanwhile. A write the disk holds up longer than a second says so once, naming `what`, and is
then waited for however long the disk takes. -/
def Offloop.finish (w : Offloop) (what : String) : IO (List (Except IO.Error Unit)) := do
  let mut w := w
  let mut ended : List (Except IO.Error Unit) := []
  let mut told := false
  for _ in [0:2] do
    let some task := w.running | break
    unless told do
      unless ← within 1000 10 (IO.hasFinished task) do
        report s!"linger: waiting for {what} to reach the disk"
        told := true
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
private def Rt.saveWrite (rt : Rt M) (st : M.State) (asked : Save) : IO Unit := do
  try
    rt.saveCkpt st asked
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

/-- What a save of the state `st` holds of what runs in the session, as far as the daemon knows. -/
private def Rt.running (rt : Rt M) (st : M.State) : Linger.Session.Offer.Ran :=
  let over :=
    match rt.final with
    | some (.ended outcome) => !outcome.interrupts
    | _ => false
  (Session.offer.holds (M.screen st)
      { rt.seen with
        due := rt.offer.isSome, over },
    rt.dir)

/-- Ask a save of the session's checkpoint at the state `st`, with what runs as far as the daemon
knows, which the next look compares what it finds with (`lookRound`). -/
def Rt.saveAt (rt : Rt M) (st : M.State) : IO (Rt M) := do
  let ask ← SaveAsk.now true
  let ran := rt.running st
  let rt ← rt.askSave (rt.saveWrite st { wall := ask.wall, ran }) ask
  return { rt with ran := some ran }

/-- Ask a save of the session's checkpoint as it is now. -/
def Rt.saveNow (rt : Rt M) : IO (Rt M) := rt.saveAt rt.st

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

/-- Ask the save of the final screen an ending leaves (`finalDue`), once, as the release begins,
which waits for it: after a write of the final screen in flight and in place of one waiting for it,
flushed to the device as the session's process says of a save the release waits for
(`Process.fenceFlushes`, `flushes_follow`). The ending was told and its connections drained by
then, so that the telling waits for no write whichever thread makes the call, the loop itself among
them where the disk's writer could not start (`loop_off_disk`). -/
def Rt.askDue (rt : Rt M) : IO (Rt M) := do
  let some st := rt.finalDue | return rt
  let finals ←
    rt.finals.ask (.write .final)
        (rt.finalWrite (Linger.Session.process.fenceFlushes .release .final) st)
  return { rt with
      finals, finalDue := none }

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

/-- When the save of the session's checkpoint that runs is told late, the process's `lateMs` after it
was asked: none for one told already, and none once the session asked for its end record, as
`collectSave` then tells it nothing. -/
private def Rt.saveLateAt (rt : Rt M) : Option Nat :=
  (rt.saveAsks.1.filter fun ask => ask.saves && !ask.late && !rt.recorded).map
    (·.mono + Linger.Session.process.lateMs)

/-- The session told that the save of its checkpoint that runs is late (`.checkpointLate`), once it
is (`Rt.saveLateAt`) and it has not ended, once for each save, which decides nothing. -/
def lateSave (rt : Rt M) (now : Nat) : Rt M × List Event :=
  if rt.saveLateAt.any (now ≥ ·) then
    let told := rt.saveAsks.1.map ({ · with late := true })
    ({ rt with saveAsks := (told, rt.saveAsks.2) }, [.checkpointLate])
  else (rt, [])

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
so a burst of output asks at most twice. Once the session asked for the record of its ending, that
one stays. An ask is dated as `Record.askStart` says, a new one at
`now`, the round's time, which the daemon reads of the clock every process on the host reads, so
that a client tells only of an ask that began after it attached (`before_attach_untold`, over the
world claim `Clock.Shared`). The write runs off the loop (`records`). -/
def publish (rt : Rt M) (now : Nat) : IO (Rt M) := do
  if rt.recorded then
    return rt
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

/-- Whether a write of kind `k` is in flight: one runs, which a write waiting for it follows. The
lines of its log are their writer's (`Writers.logBusy`). -/
private def Rt.inFlight (rt : Rt M) : Linger.Session.Disk.Kind → Bool
  | .checkpoint => rt.saves.running.isSome
  | .record => rt.records.running.isSome
  | .final => rt.finals.running.isSome
  | .log => false

/-- How the last write of kind `k` the daemon asked stands (`Disk.Stands`): in flight, or over, and
then failed or landed. -/
private def Rt.stands (rt : Rt M) (k : Linger.Session.Disk.Kind) : Linger.Session.Disk.Stands :=
  if rt.inFlight k then .running else if rt.failing.contains k then .failed else .landed

/-- Collect, without waiting, the end of the running write of each kind, as its collector does
(`collectSave`, `collectRecord`, `collectFinal`), with the events a save's end feeds back: from then
on `Rt.stands` says how each stands now. -/
private def collectAll (rt : Rt M) : IO (Rt M × List Event) := do
  let (rt, events) ← collectSave rt
  return (← collectFinal (← collectRecord rt), events)

/-- Try to flush one connection's outbox at `now`; `none` = its transport is broken. Once the outbox
wrote all it committed, it commits its next frame (`Outbox.fill`), a restart's with the session's
terminal at `at?`, none while the session passes a string (`Rt.standing`), and a repaint's steps
with the history's paints `paint`.

The write offset is a **local** `Nat`, and the outbox's `advance` is called once when the write loop
stops. Each attempt's outcome is decided as `Os.Write.next` says: a gone peer is owed nothing more,
and its connection stays, since what it sent before it went is still to be read, as the last keys of
a client that left as it typed them are, and closes at the end of that (`pollRound`), while a full
socket waits for the POLLOUT that resumes it. A write that fails for any other reason means the
caller must close the fd and feed `.closed` back into the machine, reported: a client's broken
transport costs that client alone, never the session. -/
def flushConn (paint : Replay.Cache) (now : Nat) (at? : Option Terminal.Vt.Vt) (c : Conn) :
    IO (Option Conn) := do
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
      match
        Session.outbox.fill now at? (Replay.nextWith paint Linger.Session.outputChunk) c.box with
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
          return none
      match Os.Write.next owed wrote written with
      | .write to =>
        wrote := to
      | .done =>
        wrote := owed
      | .await =>
        break
      | .gone =>
        return some { c with box := Session.outbox.owing .empty false }
    c := { c with box := Session.outbox.advance c.box wrote }
    if wrote < owed then
      break
  return some c

/-- Give the program `bytes`, an answer of its terminal's or a focus event (`.writePty`), with the
round at hand, unless it would then have more than `ptyInCap` to read, as linger's queue says of
what its holder's owes (`Queue.admits`): they are then dropped whole, as a tty drops input, and the
transition is logged once — the daemon cannot make the program read faster, and holding what it
is given unboundedly only trades a wedged program for a wedged daemon. What is typed never comes
here: it waits on its line of the holder's keyboard. -/
def queuePty (rt : Rt M) (bytes : List UInt8) : IO (Rt M) := do
  let more := bytes.toByteArray
  if Session.queue.admits ptyInCap rt.owed more.size then
    let round := { rt.round with input := rt.round.input ++ more }
    return { rt with
        round, owed := rt.owed + more.size }
  if !rt.ptyInFull then
    report
        s!"linger: pty input buffer full ({rt.owed} B, cap {ptyInCap}); \
      the child is not reading — dropping its terminal's answers until it does"
  return { rt with ptyInFull := true }

/-- Ask the holder for `ask`, with the round at hand. -/
private def Rt.asks (rt : Rt M) (ask : Hold.Ask) : Rt M :=
  { rt with round := { rt.round with asks := rt.round.asks ++ [ask] } }

/-- Execute one effect against the world. Its result type admits only the feedback that the total
driver has proved will terminate. Session state is read-only here; the driver supplies the state
after the current event. Nothing an effect does here shows outside the daemon before its holder has
the round it is of (`settle`): what a client is sent joins its outbox, a connection that closes only
stops being served, and what the program is given or asked joins the round. The terminal's size,
which a new worker sets again, and the writes to the disk, which it asks again, are made at once. -/
private def perform (st : M.State) (rt : Rt M) : (eff : Effect Plan) → IO (Rt M × Driver.Reply eff)
  | .send id m => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, false)
    if c.closing then
      return (rt, false)
    -- the outbox takes every message (`outbox_exact`): a client that falls behind is never cut
    let some box := Session.outbox.send outbufCap c.box m | return (← rt.closeConn c.fd, true)
    return (rt.setConn { c with box }, false)
  | .replay id plan => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, false)
    if c.closing then
      return (rt, false)
    let paint := rt.paint
    let rt := { rt with paint := Replay.Cache.empty }
    let rt := { rt with paint := paint.fill (M.screen st) }
    -- the repaint takes the place of what a restart drops, and its client is shown output
    return (rt.setConn { c with box := Session.outbox.repaint c.box plan }, false)
  -- a client that follows the session's terminal at its size is restarted as that size changes,
  -- after the output it was sent; a flush writes the restart once the round ends (`settle`)
  | .restart id since => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, ())
    if c.closing then
      return (rt, ())
    return (rt.setConn { c with box := Session.outbox.restart c.box since }, ())
  | .close id => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, false)
    if c.closing then
      return (rt, false)
    -- a connection that closes drops what its framer holds, as its socket's unread bytes
    let deadline := (← monotonicMs) + Linger.Session.process.drainTimeoutMs
    return (rt.setConn
          { c with
            closeBy := some deadline, framer := Session.framer.start },
        true)
  | .writePty bytes => do
    return (← queuePty rt bytes, ())
  | .resizePty cols rows => do
    try
      winsizeSet rt.ptyFd cols rows
    catch err =>
      report s!"linger: pty resize failed: {err}"
    return (rt, ())
  -- a kill asks and waits for nothing, so the session serves on while the program ends; one that
  -- has ended hears nothing
  | .stopProgram => do
    return (rt.asks .stop, ())
  | .hangUp => do
    return (rt.asks .hangUp, ())
  -- a write waits on the disk, which answers and output must never wait on: each runs on the
  -- disk's writer, one of its kind at a time, and a request that finds one running replaces any
  -- that waits for it; `collectSave` feeds how a save ended back to the session later, dated as
  -- the checkpoint is, by when it was asked
  | .checkpoint => do
    return (← rt.saveAt st, ())
  -- the delete runs after a save in flight, in place of one waiting for it, so that no save puts
  -- the checkpoint back after it
  | .dropCheckpoint => do
    return (← rt.askSave rt.dropWrite (← SaveAsk.now false), ())
  -- the ending is told before its final screen is saved, so that no disk holds up the telling: a
  -- capture that follows what it heard is answered by this daemon, which holds the name, from
  -- memory (`ended_answers`), and by the file once the daemon has given the name up. Its save is
  -- due from now (`finalDue`) and asked as the release begins, once the ending was told and its
  -- connections drained (`Rt.askDue`, `release`), so that the telling waits for none of it,
  -- whichever thread makes the call, and the release waits for it
  | .finalScreen => do
    return ({ rt with finalDue := some st }, ())
  -- a kill of an ended session discards its final screen, after a write of it in flight, and a
  -- save of it still due is due no more; its holder keeps that for a worker that follows, which
  -- else would leave the session saved again
  | .dropFinalScreen => do
    let finals ← rt.finals.ask (.write .final) rt.dropFinalWrite
    return ({ rt with
          finals, finalDue := none, round := { rt.round with discards := true } },
        ())
  -- the end record is written after a write of the record in flight and in place of one waiting
  -- for it; the release waits for it (`release`)
  | .record r => do
    let records ← rt.records.ask (.write .record) (rt.saveRecord r)
    return ({ rt with
          records, final := some r, recorded := true },
        ())
  | .exit => do
    return (rt, ())
  -- the image is replaced after the round, once every effect of it has run (`upgradeAsked`)
  | .upgrade id exe => do
    return ({ rt with upgrades := rt.upgrades ++ [(id, exe)] }, ())

/-- An effect's failure, as its reply says it: its client gone, its transport closed if the daemon
still owns it; its checkpoint unsaved, which the next collection tells the session
(`saveRaised`). -/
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
  | .stopProgram | .writePty _ | .resizePty .. | .restart .. | .hangUp | .dropCheckpoint |
    .finalScreen | .dropFinalScreen | .record _ | .exit | .upgrade .. => do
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

/-- The session machine's transition, which also keeps each event it steps: what a round's note
holds, the events its effects' replies fed back among them. -/
private def noting (s : M.State × Array Event) (e : Event) :
    (M.State × Array Event) × List (Effect Plan) :=
  let (st, effects) := M.step s.1 e
  ((st, s.2.push e), effects)

/-- Feed events through the machine until quiescent or exited. Events queued behind exit must not
checkpoint a session whose recovery state was deleted. Effect feedback precedes the next queued
event, in effect order: a close removes its client before the rest of what its framer released this
round is stepped. Nothing it runs raises, since its executor answers every effect. The events it
stepped are what the round has yet to say (`settle`), up to the session's ending: a worker that ends
after that leaves the next one the session as it ended, and what it answered since changed nothing.
Every caller settles after it, which marks what each client is owed of them. -/
def pump (rt : Rt M) (evs : List Event) : BaseIO (Rt M) := do
  let notes := !rt.recorded
  let exiting := rt.exiting
  let begun := (rt.st, rt.stepped)
  -- the driver alone holds the session's state while it steps it, so that it changes it in place:
  -- the runtime its effects change holds another meanwhile, which none of them reads (`perform`)
  let world :=
    { rt with
      st := M.boot (Terminal.Vt.Vt.init 1 1) [] [], stepped := #[] }
  let ⟨(st, stepped), world, exiting⟩ ←
    Session.drive.run noting (fun s => executeEffect s.1) { st := begun, world, exiting } evs
  let paint := world.paint
  let world := { world with paint := Replay.Cache.empty }
  return { world with
      st, exiting, stepped := if notes then stepped else #[], paint := paint.follow (M.screen st) }

/-- The session's terminal as a restart's repaint shows it: as it stands, once the session's
scanner passes no string (`Output.passes`), so that the output after the repaint begins outside
every string; none while it passes one, and the restart waits for the string's end. -/
def Rt.standing (rt : Rt M) : Option Terminal.Vt.Vt :=
  if Linger.Session.Output.passes (M.scan rt.st) then none else some (M.screen rt.st)

/-- A round's events, after what the daemon reads of the world when a connection the session machine
does not show as attached (`peers`) sent a message, as a request is: the clocks, whether the
session's program is its login shell, its terminal's foreground as the operating system reports it
(`Os.Shell.foreground`, whose report the world claim `Pty.Foreground` is about), which the look's
writer reads, the loop waiting `Loop.lookMs` at most for it (`Writers.look`), and whether its
terminal echoes what is typed (`Os.Shell.echoOf`, whose report the world claim `Pty.Echo` is about),
as one `observed` event ahead of the round's, which `info` then reports. An attached client's keys
read nothing. -/
def observing (rt : Rt M) (events : List Event) : IO (List Event) := do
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
    { nowMs := ← monotonicMs, wallS := (← realtimeS).toNat, login := rt.world.login,
      foreground := reported.map fun (pid, argv, dir) => { pid := pid.toNat, argv, dir }, echo }
  return .observed observation :: events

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

/-- Look at what runs in the session when a look is due (`Offers.looks`), and ask a save when the
look that ended found anything that the save last asked does not hold (`Offers.saves`), so that no
save is far behind it (`command_known`), a worker's first among them. The look runs on the look's
writer (`Writers.call`), and the loop never waits for it: a later round hears its end, and none is
asked meanwhile, nor while an upgrade waits, which a look would hold up. What it cannot tell stays
as the last one told it. A session that ended runs nothing, and is saved as its ending asked. With
it, when the next look is due, if the round is to wake for it. -/
private def lookRound (rt : Rt M) (now : Nat) : IO (Rt M × Option Nat) := do
  let some look := rt.look | return (rt, none)
  if rt.recorded then
    return (rt, none)
  let mut rt := rt
  if let some task := rt.looking then
    unless ← IO.hasFinished task do
      return (rt, none)
    rt := { rt with looking := none }
    if let .ok (seen, dir)← IO.wait task then
      rt :=
        { rt with
          seen := seen.getD rt.seen, dir := if dir.isEmpty then rt.dir else dir }
    if Session.offer.saves rt.ran (rt.running rt.st) then
      rt ← rt.saveNow
  unless rt.upgrades.isEmpty do
    return (rt, none)
  let some due := Session.offer.looks rt.wroteAt rt.lookedAt | return (rt, none)
  if now < due then
    return (rt, some due)
  let wrote := (M.record rt.st).lookup "outseq" != some "0"
  let looking ← Writers.call .look (look { rt.seen with wrote })
  return ({ rt with
        looking := some looking, lookedAt := now },
      none)

/-- Say `word` to the holder, whole, waiting for it to take what its socket has no room for: it
waits on nothing of this worker's. A holder that is gone takes none, and the session ends with this
worker (`Rt.lost`). -/
def Rt.say (rt : Rt M) (word : Hold.Said) : IO (Rt M) := do
  if rt.lost then
    return rt
  let chunks := Session.talk.say word
  let small := decide ((chunks.map (·.size)).sum ≤ 65536)
  try
    for chunk in if small then [chunks.foldl (· ++ ·) .empty] else chunks do
      writeAll rt.chan chunk
    return rt
  catch _ =>
    return { rt with lost := true }

/-- What the worker keeps of a word its holder told: an item waits for a round, and a start, which
says again what no round took, comes before the items it says. The word that the program read
nothing more is how its holder asks it for a round (`Hold.nudge`): it changes nothing of what the
program has yet to read, and the round at hand says a round, whatever it did (`settle`). -/
def Rt.hears (rt : Rt M) : Hold.Told → Rt M
  | .start s =>
    { rt with
      items := .none, owed := s.owed, deaths := s.deaths, waited := s.waiting, taken := 0 }
  | .item note => { rt with items := rt.items.push note }
  | .took bytes =>
    let owed := rt.owed - bytes
    { rt with
      owed, ptyInFull := rt.ptyInFull && owed != 0, nudged := rt.nudged || bytes == 0 }
  | .mark => { rt with marked := true }

/-- Read what the holder's channel holds, waiting when it holds nothing. A channel that closed, or
that says what is no word, is that of a holder that is gone. -/
private def Rt.listen (rt : Rt M) : IO (Rt M) := do
  let gone := { rt with lost := true }
  let .ok (some bytes) ← (read rt.chan 65536).toBaseIO | return gone
  let part := rt.part
  let rt := { rt with part := .empty }
  let some (words, part) := Session.talk.told (part ++ bytes) | return gone
  return words.foldl Rt.hears { rt with part }

/-- Whether an item that waited as the worker began is the next it takes: a round steps each of
those alone, and hears no client meanwhile (`pollRound`), so that one that ends the worker is
known. -/
private def Rt.alone (rt : Rt M) : Bool := decide (rt.taken < rt.waited)

/-- Take from what the holder told as many items as the round takes (`Worker.takes`), and give the
events the session steps for them, in the order it read them (`Worker.steps`). The worker says before
it steps one that waited as it began that it does so alone, and one that ended several workers in a
row, each as it stepped it alone, is passed over when it is output or a notification, as the log then
says. -/
private def Rt.takeItems (rt : Rt M) : IO (Rt M × List Event) := do
  -- it looks at the one it steps alone and at no other, so that many that wait cost no round more
  let ahead := if rt.alone then rt.items.first 1 else rt.items.toList
  let n := Session.worker.takes rt.waited rt.taken (ahead.map (·.size))
  if n = 0 then
    return (rt, [])
  let some events :=
    (ahead.take n).mapM
      Session.eventNotes.events | throw (IO.userError "its holder told an item this image does not read")
  let events := events.flatten
  let steps := events.flatMap (Session.worker.steps rt.deaths rt.taken)
  let rt ←
    if rt.alone then
      do
        -- only the item it starts with is ever passed over
        if rt.taken == 0 && Session.eventNotes.note steps != Session.eventNotes.note events then
          report
              s!"linger: passing over {(ahead.headD .empty).size} bytes of what the program wrote, \
                at which {rt.deaths} workers in a row ended"
        rt.say .alone
    else
      pure rt
  let ended :=
    events.any fun
      | .childExited _ | .stopped _ => true
      | _ => false
  return ({ rt with
        items := rt.items.drop n, taken := rt.taken + n, ended := rt.ended || ended,
        round := { rt.round with took := rt.round.took + n } },
      steps)

/-- Whether an upgrade waits for nothing but the connections' framers: its probe has answered, and
the image may end, as the session's process says (`Process.fenceDecides`, `Disk.Fence.exit`), its
log holding every line its loop offered and no write of its session's in flight, nor a refresh of
its files' times or a look at what runs, which reads the files an agent keeps: the exec ends each
thread of this image before it goes, and one that waits on a disk ends only once the disk answers. -/
private def Rt.replacing (rt : Rt M) : IO Bool := do
  let some probe := rt.probing | return false
  let busy ← Writers.logBusy
  let stands : Linger.Session.Disk.Kind → Linger.Session.Disk.Stands := fun
    | .log => if busy then .running else .landed
    | k => rt.stands k
  return !rt.upgrades.isEmpty && (← IO.hasFinished probe) && rt.refreshing.isNone &&
      rt.looking.isNone &&
      (Linger.Session.process.fenceDecides .exit stands).isSome

/-- One poll round: gather events from fd readiness. It first tries again to start the writers'
threads that could not start, once the try is due (`Writers.restart`), refreshes the times of the
files the daemon keeps where a cleaner may clean once they are due (`refreshRound`), looks at what
runs in the session once that is (`lookRound`), and then sleeps until an event or its first deadline
(`Session.pollTimeout`): the session's next tick, when a save that runs is late, the next try to
start those threads, a retired transport's drain, admission's retry, the next look and the next
refresh. The end of a write, a look or a probe that runs off the loop is an event
(`Writers.bell`), which the next round collects before it sleeps. While a connection's framer holds
a message, an item waits, an upgrade waits for no write (`Rt.replacing`), or the round holds events
it collected before it polls, a transport that failed and what it heard of the session's saves
(`collectSave`, `lateSave`), it does not sleep. The caller may bound the wait with `limitMs`, as a
release that holds the name (`release`) and a suite that drives the round by hand do. A connection
is read only while its framer holds nothing, and each gives one release of its framer a round
(`framing_exact`); while an upgrade waits for the framers, no connection is read and none is
admitted (`upgradeAsked`). A connection's socket is asked whether it takes bytes only where a write
gets its outbox somewhere (`Conn.ready`). A client that hung up is owed nothing more: what its
outbox holds is dropped where it keeps the round from what the client sent before it went
(`Conn.reads`), since every poll reports the hang-up, which the round would answer with nothing.

What the program writes and tells, a stop its holder hears and the program's end come from the
holder, as items, in the order it read them (`Rt.takeItems`), and while one that waited as the
worker began is next, no connection is read and none is admitted either (`Rt.alone`); a stop the
worker itself hears is the session's event as well (`Session.process.stopOf`, `endOfRound`). The
round that raises the session's ending reads each open connection once more, at most 64 KiB, without
waiting, since its socket is nonblocking, and gives the session, ahead of the ending's events, the
fences its framer then holds ahead of any other message, which the session answers before it ends
(`framing_exact`): a client that keeps writing gets one read more, and a fence behind a resize or
any other request the session did not step goes unanswered. -/
def pollRound (rt : Rt M) (limitMs : Option Nat := none) : IO (Rt M × List Event) := do
  let P := Linger.Session.process
  let now ← monotonicMs
  let restartAt ← Writers.restart now
  let rt ← refreshRound rt now
  let (rt, lookAt) ← lookRound rt now
  -- a write that has ended feeds back first, and the one that waited for it starts; then a save
  -- that runs past its deadline is told late
  let (rt, saved) ← collectSave rt
  let (rt, late) := lateSave rt now
  -- the events the round holds before it polls, which come first and which its poll does not wait
  -- for; the round's other collections give none
  let held := rt.failed.map Event.closed ++ saved ++ late
  let rt ← collectFinal (← collectRecord { rt with failed := [] })
  -- an upgrade that waits for the framers reads from no connection and admits none, and so does a
  -- round that steps one item alone
  let replacing ← rt.replacing
  let waiting := rt.alone || replacing
  let mut deadlines : List Nat := (M.wake rt.st).toList ++ rt.saveLateAt.toList ++ lookAt.toList
  if let some limit := limitMs then
    deadlines := (now + limit) :: deadlines
  if let some due := restartAt then
    deadlines := due :: deadlines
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
  -- and what they tell the session's clients, until some other event or the next refresh; and it
  -- takes up at once an upgrade that waited for a write whose end, no event, it just collected, and
  -- hears a stop the last image did not
  if !held.isEmpty || rt.items.size != 0 || replacing || !rt.stops.isEmpty then
    deadlines := now :: deadlines
  deadlines := (rt.refreshedAt.getD now + P.refreshMs) :: deadlines
  let accepting := P.admits rt.conns.length != 0 && rt.acceptAfter.all (now ≥ ·) && !waiting
  -- snapshot: only these conns are in the poll set; accepts during
  -- this round join the NEXT one (revs stays index-aligned)
  let polled := rt.conns
  -- a socket is asked whether it takes bytes only where a write gets its outbox somewhere: a
  -- restart that waits for the end of a string the program is within asks nothing, which the round
  -- that steps the string's end writes (`settle`)
  let standing := rt.standing
  let mut fds : Array UInt32 := #[rt.listenFd, rt.chan, rt.signals.getD closedFd, ← Writers.bell]
  let mut evts : Array UInt32 := #[(if accepting then POLLIN else 0), POLLIN, POLLIN, POLLIN]
  for c in polled do
    fds := fds.push c.fd
    evts :=
      evts.push
        ((if c.closing || Session.framer.holds c.framer || waiting || !c.reads then 0
          else POLLIN) |||
          (if c.ready standing then POLLOUT else 0))
  let mut rt := rt
  -- a poll that fails finds nothing ready but the signal pipe, which the round reads without
  -- waiting, so that the daemon hears its stop
  let mut revs := (Array.replicate fds.size 0).set! 2 (if rt.signals.isSome then POLLIN else 0)
  try
    revs ← poll fds evts (P.pollTimeout now deadlines)
  catch err =>
    rt := rt.fails s!"its poll failed: {err}"
  let ready : UInt32 := POLLIN ||| POLLHUP ||| POLLERR
  let mut events : List Event := held
  -- listen fd
  if revs[0]! &&& POLLIN != 0 then
    -- The same cap covers every owned transport, including logical closes
    -- whose accepted stream is still draining. Connections beyond it wait in
    -- the kernel backlog until a slot is released.
    for _ in List.range (P.admits rt.conns.length) do
      try
        let some fd ← takeConn rt.listenFd | break
        rt ← rt.admit { fd }
        rt := { rt with acceptAfter := none }
        events := events ++ [.connected fd.toNat]
      catch err =>
        if rt.acceptAfter.isNone then
          report s!"linger: client admission paused; retrying: {err}"
        rt := { rt with acceptAfter := some ((← monotonicMs) + acceptRetryMs) }
        break
  -- the holder: the program's output and notifications, a stop and the program's end
  if revs[1]! &&& ready != 0 then
    rt ← rt.listen
  let (rt', items) ← rt.takeItems
  rt := rt'
  let (output, ended) := items.span fun e => (e.ends true).isNone
  events := events ++ output
  -- a call the loop handed off ended, which the next round collects before it sleeps
  if revs[3]! &&& ready != 0 then
    Writers.hear
  -- clients (the polled snapshot only), whose outboxes the round's end writes (`settle`)
  let mut idx := 4
  for c in polled do
    let r := revs[idx]!
    idx := idx + 1
    let some current := rt.conn? c.fd | continue
    if current.closing then
      if r &&& (POLLHUP ||| POLLERR) != 0 then
        rt ← rt.closeConn c.fd
      continue
    -- a client that hung up is owed nothing more, as a write to it would find (`flushConn`): what
    -- its outbox holds no longer keeps the round from what it sent before it went, and a hang-up,
    -- which every poll reports, wakes no round that does nothing about it
    let hungUp := r &&& (POLLHUP ||| POLLERR) != 0 && !current.reads
    let current :=
      if hungUp then { current with box := Session.outbox.owing .empty false } else current
    if hungUp then
      rt := rt.setConn current
    -- A framer reads only once it holds nothing, and not while an upgrade waits. A cancelled
    -- request may reset a socket with an unread reply: retire that peer through the same
    -- transition as EOF.
    if r &&& ready != 0 && !Session.framer.holds current.framer && !waiting then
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
    -- one release a round, at most one message, while the daemon reads the connection, whose
    -- replies and notices its outbox holds come to at most `outbufCap`
    if let some current := (rt.conn? c.fd).filter (·.reads) then
      let (framer, released) := Session.framer.release current.framer c.fd.toNat
      rt := rt.setConn { current with framer }
      events := events ++ released
  -- the worker's own stop
  let mut heard := rt.stops
  rt := { rt with stops := [] }
  if rt.signals.isSome && revs[2]! &&& ready != 0 then
    if let .ok bytes← (signalRead (rt.signals.getD closedFd)).toBaseIO then
      heard := heard ++ bytes.toList
  -- the ending answers each open connection's fences first: those its framer holds ahead of any
  -- other message once it took one more read, which does not wait, of what its socket holds
  let (fenced, told) := P.endOfRound (P.stopOf heard) ended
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
  return (rt, events ++ told)

/-- How many bytes of notes the holder keeps before the worker packs the session anew, of the size
of the base they follow: 256 KiB, and half the base, so that what packing costs stays near what the
program writes, but 1 MiB at most, so that a new worker has little to step again. -/
def notedCap (base : Nat) : Nat := min 1048576 (max 262144 (base / 2))

/-- The end of a round: the worker says to its holder all it did, in one word, and only then does
anyone outside see any of it: each client's outbox is written, and a connection that closed closes
once it is owed nothing or its time to read what it is owed is over (`Conn.closeBy`), so that the
round that lets the last one go is the last one a drain waits for (`drain`). A worker that ends
before that word leaves the session as its last round did, and what it had taken is told to the next
one. A client whose transport failed is the next round's event. A round in which it did nothing it
says only as its first, and when its holder asked for one (`Hold.nudge`), which it answers at once,
whatever it does with its clients and whether or not its session has ended. Each outbox then marks
the session's terminal as the round left it, and when (`Outbox.mark`), so that a client is judged by
what its socket did not take, in a round that only writes as well: one that is behind
(`Outbox.limits`) drops the output it holds after its first mark, a restart taking its place, which
a later round writes once the session passes no string (`Rt.standing`). -/
def settle (rt : Rt M) : IO (Rt M) := do
  let note := if rt.stepped.isEmpty then .empty else Session.eventNotes.note rt.stepped.toList
  let round := { rt.round with note }
  let asked := rt.nudged
  let mut rt :=
    { rt with
      round := {}, stepped := #[], nudged := false }
  if !rt.said || round != {} || asked then
    rt ← rt.say (.round round)
    unless note.isEmpty do
      rt :=
        { rt with
          noted := (rt.noted.1 + note.size, rt.noted.2),
          packing :=
            rt.packing.map fun (task, rounds, bytes) => (task, rounds + 1, bytes + note.size) }
    rt := { rt with said := true }
  if rt.lost then
    return rt
  let now ← monotonicMs
  let standing := rt.standing
  for c in rt.conns do
    if c.ready standing then
      match ← flushConn rt.paint now standing c with
      | none =>
        rt ← rt.closeConn c.fd
        if !c.closing then
          rt := { rt with failed := rt.failed ++ [c.fd.toNat] }
      | some c =>
        rt := rt.setConn c
    if let some c := rt.conn? c.fd then
      if c.closing && (!c.pending || c.closeBy.any (now ≥ ·)) then
        rt ← rt.closeConn c.fd
  let screen := M.screen rt.st
  let marked (c : Conn) : Conn :=
    { c with box := Session.outbox.mark Session.Outbox.limits now c.box screen }
  rt := { rt with conns := rt.conns.map marked }
  return rt

/-- Give the holder a new base once its notes outgrow the last (`notedCap`): the session as it is
now, packed on a thread of its own, since a long history takes a while, and said in place of the
notes that led to it once it is ready. An ended session is packed no more: a worker that takes it up
steps its notes up to its ending. -/
def rebase (rt : Rt M) : IO (Rt M) := do
  if rt.recorded || rt.lost then
    return rt
  match rt.packing with
  | some (task, rounds, bytes) =>
    unless ← IO.hasFinished task do
      return rt
    let rt := { rt with packing := none }
    let some packed := task.get | return rt
    return { (← rt.say (.base rounds packed)) with noted := (bytes, packed.size) }
  | none =>
    if rt.noted.1 < notedCap rt.noted.2 then
      return rt
    let pack : IO (Option ByteArray) := IO.lazyPure fun _ => M.pack rt.st rt.world
    let task ←
      match ← (Os.Shell.dedicated "the session's packing" pack).toBaseIO with
      | .ok task =>
        pure (task.map (·.toOption.join))
      | .error _ =>
        -- no thread can start: the loop packs it itself
        pure (Task.pure (← pack))
    return { rt with packing := some (task, 0, 0) }

/-- Answer connection `id` that its request is refused, saying `why`, through the session's
driver, so a connection that is gone is the session's event as for any reply. -/
private def refuse (rt : Rt M) (id : Nat) (why : String) : IO (Rt M) := do
  let (rt, events) ← runEffect rt (.send id (.err why.toUTF8.toList))
  pump rt events

/-- Every byte the daemon still owes connection `c`, in order and framed as it would send them at
`now`: each frame its outbox commits in turn, a repaint's steps with the history's paints `paint`
and a restart's with the terminal it repaints, `at?` (`Rt.standing`), until it holds nothing but
marks; none while it holds a restart that waits for the end of a string the program is within, which
no bytes stand for yet. -/
private def owedOf (paint : Replay.Cache) (now : Nat) (at? : Option Terminal.Vt.Vt) (c : Conn) :
    IO (Option (List UInt8)) := do
  let mut chunks : Array (List UInt8) := #[]
  let mut box := c.box
  repeat
    chunks := chunks.push (Session.outbox.pending box).toList
    box := Session.outbox.advance box (Session.outbox.pending box).size
    match Session.outbox.fill now at? (Replay.nextWith paint Linger.Session.outputChunk) box with
    | none =>
      break
    | some next =>
      box := next
  return if Session.outbox.busy box then none else some chunks.toList.flatten

/-- Why the worker cannot hand its session over now, if it cannot: the session is ending, or a
connection's framer holds a message the session has not stepped, or part of one, which the packed
session does not carry; `upgradeAsked` waits for the messages while the daemon reads that
connection. What the program has begun to write keeps none: the packed session holds the part of a
sequence or a character read so far (`upgrade_continues`); nor does what the program has yet to read
or a kill it has yet to heed, which the holder keeps. -/
private def upgradeBlocked (rt : Rt M) : Option String :=
  if rt.exiting || rt.ended then some "the session is ending"
  else
    if rt.conns.any (Session.framer.holds ·.framer) then
      some "a connection's requests are still being answered; try again"
    else
      if rt.conns.any (!·.framer.decoder.buf.isEmpty) then
        some "a connection's request is on its way; try again"
      else none

/-- Why the daemon refuses an upgrade to the binary at `exe` whose path is not absolute, which it
says at once, before any look at the disk. -/
def notAbsolute (exe : String) : String := s!"the binary's path {exe} is not absolute"

/-- Replace this worker's image with the binary at `exe`, which goes on with the session, for
connection `asker`, as `Effect.upgrade` asks, of what the binary answered when run as
`__handoff-formats` (`answered`), which must name the format this one packs its session in
(`Upgrade.readFormats`, `Upgrade.proceeds`). The worker packs the session as its last round left it,
with every connection and all it owes each, and says it to its holder as the new base; hears what
its holder told before that, up to the mark; and execs the binary as a worker that holds them,
keeping its channel, its listener, the terminal, its signal pipe, the locks and every connection
open (`Os.Shell.execImage`). The new image takes the session up from its holder as any worker does,
and its connections with it. One that ends before its first round costs those connections alone: the
holder then starts another worker, of the binary that ran before. It returns only when it does not
replace its image, with why, and the worker carries on from the state it kept, hearing again what no
round took. -/
private def upgradeTo (id : String) (rt : Rt M) (asker : Nat) (exe : String)
    (answered : Except String ByteArray) : IO (Rt M × String) := do
  if let some why := upgradeBlocked rt then
    return (rt, why)
  let formats ←
    match answered with
    | .error why =>
      return (rt, s!"{exe} {why}, so the session keeps running")
    | .ok answer =>
      match Linger.Session.process.readFormats answer with
      | some formats =>
        pure formats
      | none =>
        return (rt, s!"{exe} names no handoff format, so the session keeps running")
  unless Linger.Session.process.proceeds (some formats) do
    let why :=
      s!"{exe} reads handoff formats {formats}, not format {Linger.Session.Handoff.version}, so \
        the session keeps running"
    return (rt, why)
  let mut conns : List Linger.Session.Handoff.Conn := []
  let now ← monotonicMs
  for c in rt.conns do
    let some owed :=
      ←
        owedOf rt.paint now rt.standing
            c | return (rt, "a client's repaint waits for the program to end a string; try again")
    conns := conns ++ [{ fd := c.fd.toNat, owed, closeBy := c.closeBy }]
  let signals :=
    match rt.signals, rt.signalWrite with
    | some sigRead, some sigWrite => (sigRead.toNat, sigWrite.toNat)
    | _, _ => (0, 0)
  let world : Linger.Session.Handoff.World :=
    { rt.world with
      signals, conns, asker }
  let some packed := M.pack rt.st world | return (rt, "the session is ending")
  let mut rt ← (← rt.say (.base 0 packed)).say .pause
  rt :=
    { rt with
      marked := false, packing := none, noted := (0, packed.size) }
  while !rt.marked && !rt.lost do
    rt ← rt.listen
  if rt.lost then
    return (rt, "the session is ending")
  -- the exec keeps every descriptor the packed session names (`upgrade_continues`)
  let keep := ((Linger.Session.process.kept world).map UInt32.ofNat).toArray.push rt.chan
  let why ←
    try
      execImage exe (rt.childArgs ++ Session.talk.begins id rt.chan.toNat true).toArray keep
      pure "returned from its exec"
    catch err =>
      pure s!"could not replace the daemon: {err}"
  rt ← rt.say (.here rt.exe)
  -- what no round took is told again, after the start, and the holder hears of a worker that is
  -- here only that it served once it says a round
  return ({ rt with
        items := .none, said := false },
      s!"{exe} {why}, so the session keeps running")

/-- Carry out the first upgrade the rounds asked for, and refuse the others; the worker carries on
when it does not replace its image, and the connection that asked hears why. It probes the binary
off the loop, which goes on meanwhile, and takes the upgrade up in the round that finds the probe
over and nothing in flight to a disk, the log's lines among it, which the exec would lose
(`Rt.replacing`). The packed session carries no
message a framer holds, so while a connection's framer holds one the upgrade waits, without
refusing, and the rounds go on releasing them: they read from no connection and admit none, so the
wait ends once the framers have released what they held, at most a read's messages each
(`framing_exact`). The rounds release nothing of a connection whose client has yet to read the
replies and notices its outbox holds past `outbufCap` (`Outbox.reads`), and the upgrade waits for no
such framer: it is refused (`upgradeBlocked`), so that a client that does not read holds up neither
the upgrade nor, with it, the reads of every other connection. A session that ends meanwhile refuses
the upgrade. -/
private def upgradeAsked (id : String) (rt : Rt M) : IO (Rt M) := do
  let (asker, exe) :: others := rt.upgrades | return rt
  let mut rt := { rt with upgrades := [(asker, exe)] }
  for (other, _) in others do
    rt ← refuse rt other "another upgrade is under way"
  -- the packed session is the one its last round left (`upgradeTo`), so what those answers stepped
  -- is said first
  unless others.isEmpty do
    rt ← settle rt
  let refused (rt : Rt M) (why : String) : IO (Rt M) := do
    reportNamed id "linger: session '" s!"' did not upgrade: {why}"
    settle
        (←
          refuse
              { rt with
                upgrades := [], probing := none }
              asker why)
  let some exe :=
    String.fromUTF8? exe.toByteArray | return (← refused rt "the binary's path is not text")
  unless exe.startsWith "/" do
    return (← refused rt (notAbsolute exe))
  if rt.exiting || rt.ended then
    return (← refused rt "the session is ending")
  let some probe :=
    rt.probing | return { rt with probing := some (← Writers.probe exe #["__handoff-formats"]) }
  unless ← rt.replacing do
    return (← settle rt)
  if rt.conns.any fun c => Session.framer.holds c.framer && c.reads then
    return (← settle rt)
  let answered :=
    match probe.get with
    | .ok answered => answered
    | .error err => .error s!"cannot be run: {err}"
  let (rt', why) ← upgradeTo id rt asker exe answered
  refused rt' why

/-- How long a `wait` whose connection ended while its session runs on leaves the name before it
looks at it again. -/
def waitAgainMs : Nat := 1000

/-- What the daemon answers a connection that watches a session which as many clients as it keeps
watch already (`letGo`). -/
def crowded : String := s!"{Linger.Session.maxClients / 2} clients already watch this session"

/-- Let go of the connections that only look past those a daemon keeps (`Process.lets`), as the
round that stepped them ends: its `settle` writes each once what its socket takes and closes it, so
that its place is free at once, whatever its client reads. One that watches is refused with the
reason, in place of the output it had yet to be sent, since it would come back for that; a `wait`
hears nothing and looks again (`waitAgainMs`). A session that is ending lets none go: each hears how
it ended. -/
private def letGo (now : Nat) (rt : Rt M) : IO (Rt M) := do
  let peers := M.peers rt.st
  let gone := Linger.Session.process.lets peers
  if rt.exiting || gone.isEmpty then
    return rt
  let watches (id : Nat) : Bool := peers.any fun peer => peer.id == id && peer.attached
  let refused (box : Outbox.Box) : Outbox.Box :=
    let box := Session.outbox.owing (Session.outbox.pending box) true
    (Session.outbox.send outbufCap box (.err crowded.toUTF8.toList)).getD box
  let closing (c : Conn) : Conn :=
    let id := c.fd.toNat
    if !gone.contains id then c
    else
      { c with
        box := if watches id then refused c.box else c.box
        framer := Session.framer.start, closeBy := some now }
  pump
      { rt with
        conns := rt.conns.map closing, letAt := if gone.all watches then rt.letAt else some now }
      (gone.map Event.closed)

/-- One round of a session that ended, whose poll sleeps `limitMs` at most, and with none until an
event: the daemon polls, and the ended session steps every event, as a round of the loop does
(`run`), none of which ends it again, so that it answers every request as it did once it ended
(`ended_answers`), until the name is free. It writes nothing of what it sees to the end record,
which tells the ending, and carries out no upgrade, which an ended session refuses. At the round's
end the daemon hears each write that is over (`collectAll`), so that what waits for them decides as
they stand then. -/
private def endedRound (limitMs : Option Nat) (rt : Rt M) : IO (Rt M) := do
  let (rt, events) ← pollRound rt limitMs
  let now ← monotonicMs
  let events ← observing rt events
  let stepped ← settle (← letGo now (← pump { rt with exiting := false } (events ++ [.tick now])))
  let (rt, _) ← collectAll { stepped with exiting := true }
  return { rt with rounds := ← rt.rounds.after }

/-- Let every connection of a session that ended go, the session hearing each closed, and serve the
session on until each has read what it was owed: one owed nothing closes at once, and one owed
output closes once it read it, or `drainTimeoutMs` from now, as a close leaves it (`perform`), since
a client that reads nothing would otherwise hold its name for good. Whoever connects meanwhile is
answered (`endedRound`), and not waited for. -/
def drain (rt : Rt M) : IO (Rt M) := do
  let mut rt := rt
  for c in rt.conns do
    rt := (← runEffect rt (.close c.fd.toNat)).1
  let gone := (M.peers rt.st).map fun peer => Event.closed peer.id
  rt ← settle (← pump { rt with exiting := false } gone)
  rt := { rt with exiting := true }
  let deadline := (← monotonicMs) + Linger.Session.process.drainTimeoutMs
  while !rt.lost && rt.conns.any (·.closeBy.any (· ≤ deadline)) do
    rt ← endedRound none rt
  return rt

/-- The runtime as a round that read `events` by `now` begins to step them: when the program last
wrote (`wroteAt`), and the line the session's resume has yet to offer, withdrawn when someone's
command ran at the first prompt and ended within the round (`Offer.still`). -/
private def Rt.passing (rt : Rt M) (events : List Event) (now : Nat) : Rt M :=
  let wrote : List UInt8 :=
    events.flatMap fun
      | .ptyOut bytes => bytes
      | _ => []
  { rt with
    wroteAt := if wrote.isEmpty then rt.wroteAt else now,
    offer := rt.offer.bind (Linger.Session.Offer.still (M.screen rt.st) wrote) }

/-- Offer the line the session's resume has yet to offer, as a round ends, or withdraw it
(`Offer.next`): the client it goes to is sent it after what the round showed (`Wire.Msg.offer`), and
types it unless its person typed first (`Offer.typed`). -/
private def offering (rt : Rt M) : IO (Rt M) := do
  let some due := rt.offer | return rt
  if rt.exiting then
    return rt
  let (offered, offer) := Session.offer.next (M.screen rt.st) (M.peers rt.st) due
  let rt := { rt with offer }
  let some (id, bytes) := offered | return rt
  let (rt, events) ← runEffect rt (.send id (.offer bytes))
  pump rt events

/-- What the log says of a session that ended and still holds its name, after its name: that its
program has yet to end, when `running`, or else that its last writes are not over. -/
def heldLine (running : Bool) : String :=
  if running then "' holds its name until its program has ended"
  else "' holds its name until its last writes are over"

/-- Give the name of a session that ended up only once its program has ended and its last writes are
over, serving the session until then, however long either takes. A program outlives its session
only when a signal to the daemon ended it (`Effect.hangUp`): it may save its work for as long as
that takes, nothing else starts under its name meanwhile, and a kill can still end it by force. Once
the connections its ending told read it (`drain`), the daemon asks the save of the final screen the
ending leaves (`Rt.askDue`), and the writes are over once the release's fence decides, as the writes
it waits for stand and no clock says (`Process.fenceDecides`, `last_write_decides`), so that no
write lands on the files of the name's next session. A write that failed holds nothing up, since no
later one would make it good. A write a round asks meanwhile, as a kill's removal of what the
session left, is waited for as well, and so are the connections answered meanwhile. A `wait` the
session let go of shortly before it ended (`letGo`) is waited for too, twice `waitAgainMs`, so that
it hears how the session ended before a later one of its name could answer it. Once it has held
the name for `lateMs` it says so in its log, once, and what it waits for, which decides nothing;
else it sleeps until an event, as the end of a write is one (`Writers.bell`). -/
private def release (id : String) (rt : Rt M) : IO (Rt M) := do
  let written (rt : Rt M) : Bool := (Linger.Session.process.fenceDecides .release rt.stands).isSome
  let mut rt ← (← drain rt).askDue
  let heldTo := (rt.letAt.map (· + 2 * waitAgainMs)).getD 0
  let over (rt : Rt M) (now : Nat) : Bool := rt.lost || rt.ended && written rt && now ≥ heldTo
  let mut now ← monotonicMs
  let lateAt := now + Linger.Session.process.lateMs
  let mut told := false
  while !over rt now do
    while !over rt now do
      if !told && now ≥ lateAt then
        reportNamed id "linger: session '" (heldLine !rt.ended)
        told := true
      let dues := (if told then [] else [lateAt]) ++ [heldTo].filter (now < ·)
      rt ← endedRound (dues.min?.map (· - now)) rt
      now ← monotonicMs
    rt ← drain rt
  return rt

/-- Serve the session of `rt` until it is over: what a worker does once it took the session up. Each
round polls, feeds the round's events and a tick through the session, offers the line a resume has
yet to offer (`offering`), lets go of the connections that only look past those it keeps (`letGo`),
says what it did to the holder and then shows it (`settle`), carries out an upgrade the round asked
for, gives the holder a new base once its notes outgrew the last (`rebase`), and asks the name's end
record to say what the daemon sees. A round that heard nothing, as one that only writes what a
client is owed, steps nothing, and still judges how far behind each client is as it settles. A round
that fails goes on with what it read, and the loop naps after it and tells it (`Rounds.after`),
never giving the session up for it. Once the session exits it gives the name up only once those its
ending told have read it, its program has ended and the session's last writes are over, answering
every request until then (`release`).

An error the loop has no answer for ends the worker alone: it raises, and the holder starts another
from the last round. A holder that is gone ends the session with this worker, which closes every
connection, saves a last checkpoint unless the session asked for its end record, leaving that record
as the loop last wrote it, which says that the session runs, waits for every write still in flight,
and ends, closing the terminal, so that the system hangs up a program that still runs. -/
def run (id : String) (rt : Rt M) : IO Unit := do
  -- what the record says this daemon sees, before it first sleeps: a summary then reads it instead
  -- of waking the daemon to ask
  let mut rt ← publish (← settle rt) (← monotonicMs)
  while !rt.exiting && !rt.lost do
    let (polled, events) ← pollRound rt
    let events ← observing polled events
    let now ← monotonicMs
    rt := polled
    unless events.isEmpty && (M.wake rt.st).all (now < ·) do
      rt ← letGo now (← offering (← pump (rt.passing events now) (events ++ [.tick now])))
    rt ← upgradeAsked id (← settle rt)
    rt ← publish (← rebase rt) now
    rt := { rt with rounds := ← rt.rounds.after }
  unless rt.lost do
    rt ← release id rt
  for fd in ← rt.owned.modifyGet fun fds => (fds, []) do
    close fd
  if rt.lost && !rt.recorded then
    report "linger: the session's holder ended before its session did; saving it to resume"
    rt ← rt.saveNow
  -- what the loop left in flight reaches the disk while the name is still this session's, as a
  -- release waited for every write (`release`)
  rt ← finishSaves rt
  for ended in ← rt.records.finish "the session's record" do
    if let .error err := ended then
      report s!"linger: writing the session's record failed: {err}"
  rt ← rt.askDue
  for ended in ← rt.finals.finish "the session's final screen" do
    if let .error err := ended then
      report s!"linger: {err}"

end Linger.Session.Shell.Daemon
