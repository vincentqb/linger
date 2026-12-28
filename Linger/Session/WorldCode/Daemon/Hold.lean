module

public import Os.WorldCode
public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreCode.Hold
import Os.CoreCode.Write
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Daemon.Writers

public section

/-! # Linger.Session.Shell.Daemon.Hold — the loop of a session's holder

A session's holder is the daemon that started its program, or took it over: it keeps the program,
its terminal, the session's keyboard, the socket the program's notifications come to and its own
signal pipe, and nothing else of the session (`Linger/Session/CoreSpec/Hold.lean`). It starts a
worker, its child, which holds the listener, the locks and the terminal's descriptor as well and
does all the rest (`Daemon/Loop.lean`), and tells it what it reads, as linger's holder says
(`Session.holder`), in linger's words (`Session.talk`). When the worker ends, however it ends, the
holder starts another at once, and once two in a row failed it naps between them as after failed
rounds (`Hold.Effect.run`). It decides nothing about the session: what the program is given is what
people type on their lines, each a connection to the keyboard, and what its workers say, and when
the program is asked to end, its workers say.

The holder keeps the program's terminal open itself (`Os.Shell.ptyPeer`), so that it closes only as
the program ends: a program may close it in each of its processes and open it again, as one that
sends its output to a file does to ask for a password, and is then heard, and hears what was typed.

Nothing holds this loop up. The start of a worker waits for no file system: the child waits, whose
exec reads its binary, and says on a pipe why it could not start (`Os.Shell.spawnKeeping`). A worker
that crashes is gone at once, whatever memory it held, since none dumps a core (`Os.Shell.noCore`).
The loop writes to its worker, which may be stopped or busy, only what the worker's socket takes at
once, and keeps the rest; it leaves the program's output in the terminal once it has read as much
ahead of the worker as it does, as any slow reader of a terminal does, but for no longer at once than
it has patience for (`Session.holder.patience`), and then reads on whatever becomes of the worker;
and it leaves what is typed on its lines, whose clients then wait, once the program has as much of it
yet to read as the holder keeps. Its log's lines go to the log's thread, which it tries again to
start while it cannot, and wait for that thread, within what the log holds, when there is none
(`Writers`). After a round that failed it naps at its poll's deadline, in a round that polls its
keyboard and the lines it reads alone, so that what is typed wakes it (`Holding.round`).

No worker keeps the session either. While the holder awaits its worker, as its machine says
(`Session.holder.awaits`), it counts how long the wait has stood, of the time it ran itself, a round
`heldMs` at most, so that a host that froze and a holder that was stopped end no worker, and only
while a worker's process runs, so that a start that takes long is the start's to bound. The count
begins anew whenever the machine names another wait. Once it reaches what the wait lasts, and the
round has heard what the worker's channel held, the machine hears that the worker is silent
(`Hold.Event.silent`), and the holder ends that worker as one that said what is no word
(`Hold.Effect.bury`), and starts the next. -/

namespace Linger.Session.Shell.Daemon

open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close setNonblock read poll write accept
  socketPair signalGroup signalChild sigcont signalRead peekNohang reapNohang monotonicMs
  spawnKeeping spawnReport ptyPeer noCore nap)
open Linger.Session (Event Outcome)
open Linger.Session.Buf (Buf)

/-! ## Rounds that fail -/

/-- The poll rounds of a daemon that failed in a row, since the last that did not. -/
structure Streak where
  /-- When the first of them failed, on the monotonic clock. -/
  since : Nat
  /-- How long, in milliseconds, the loop napped after the last of them (`Failures.nap`). -/
  napped : Nat
  /-- How many of them failed. -/
  count : Nat
  /-- Whether the log told one of them, so that it tells when the loop runs again. -/
  told : Bool

/-- What a loop keeps of its rounds that failed (`Rounds.after`). -/
structure Rounds where
  /-- The first error the round at hand met that it has no answer for, if it met one: the round goes
  on with what it read, and the loop then naps and tells it. -/
  failure : Option String := none
  /-- The rounds that failed in a row, while the last round failed. -/
  streak : Option Streak := none
  /-- When the log last told a failed round, on the monotonic clock, `none` before it told any
  (`Failures.tells`): whether its failures persist or come and go, it tells one at most each
  `failedLogMs`. -/
  told : Option Nat := none
  /-- How many rounds failed since the log last told one, which its next line says. -/
  untold : Nat := 0

/-- The rounds once the one at hand met `what`, an error it has no answer for. -/
def Rounds.fails (r : Rounds) (what : String) : Rounds :=
  { r with failure := r.failure <|> some what }

/-- A count of failed rounds, as a log line says it. -/
private def roundsText (n : Nat) : String :=
  if n == 1 then "1 failed round" else s!"{n} failed rounds"

/-- What a loop keeps of its rounds after one, of the error the round met, if any, and until when it
then naps, on the monotonic clock (`failures_survived`). A round that failed is one more of the
rounds that failed in a row, after which the loop naps as the session's process says
(`Failures.nap`), twice as long as after the round before when that one failed too, up to its cap,
and the log tells it as the process says (`Failures.tells`), the first and then a line at most each
`failedLogMs`, saying how many failed since the line before; the loop gives the session up only as
the process says (`Failures.givesUp`), which never does, so that the program runs on, at worst
pausing while its output goes unread. A round that did not fail ends the rounds that failed before
it, and when the log told one of them, it says that the loop runs again. -/
def Rounds.ends (r : Rounds) : IO (Rounds × Option Nat) := do
  let P := Linger.Session.process
  let some err := r.failure |
    do
      if let some streak := r.streak then
        if streak.told then
          report s!"linger: the session's loop runs again after {roundsText streak.count}"
      return ({ r with streak := none }, none)
  let now ← monotonicMs
  let since := (r.streak.map (·.since)).getD now
  if Linger.Session.Failures.givesUp P since now then
    throw (IO.userError s!"the session's loop failed for {now - since} ms: {err}")
  let untold := r.untold + 1
  let tell := Linger.Session.Failures.tells P r.told now
  if tell then
    let more := if untold == 1 then "" else s!" ({untold} failed since the line before)"
    report s!"linger: a round of the session's loop failed, and it tries again{more}: {err}"
  let napped := Linger.Session.Failures.nap P (r.streak.map (·.napped))
  let streak : Streak :=
    { since, napped, count := (r.streak.map (·.count)).getD 0 + 1,
      told := tell || r.streak.any (·.told) }
  return ({ failure := none, streak := some streak, told := if tell then some now else r.told,
            untold := if tell then 0 else untold },
      some (now + napped))

/-- What a loop that has nothing to do meanwhile does after a round (`Rounds.ends`): it sleeps
until the nap's end. -/
def Rounds.after (r : Rounds) : IO Rounds := do
  let (r, due) ← r.ends
  if let some due := due then
    discard <| nap due (due - (← monotonicMs))
  return r

/-! ## The connections a listener takes -/

/-- Retry admission without spinning on a readable listener under resource pressure. -/
def acceptRetryMs : Nat := 1000

/-- The next connection a client opened to the nonblocking listener `fd`, nonblocking itself, or
`none` when none waits. A failure throws, as that of a process that has no descriptor left for it,
and leaves no connection open. -/
def takeConn (fd : UInt32) : IO (Option UInt32) := do
  let taken ← accept fd
  if taken < 0 then
    return none
  let conn := taken.toUInt64.toUInt32
  try
    setNonblock conn
  catch err =>
    close conn
    throw err
  return some conn

/-! ## The program -/

/-- The session's program as its holder reaches it: its pid, and, of a program that is not its
child, the pidfd it was taken over by. -/
structure Program where
  /-- The program's pid. -/
  pid : UInt32
  /-- The pidfd of a program that is not the holder's child, which says when it has ended and
  reaches it alone, whatever process its pid names once its new parent has reaped it; `none` for the
  holder's child. -/
  taken : Option Os.Shell.Pidfd := none

/-- Whether the program's pid is still its own, and so its process group's id and no one else's:
always, of the holder's child, which stays unreaped until the holder ends, and of a program the
holder took over, while its pidfd says that its new parent has not reaped it
(`Os.Shell.Pidfd.alive`). A pidfd that cannot say answers no. -/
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
ours to wait for, as a program the holder took over never is, whose pidfd says that it ended and
nothing of how. The holder's child stays unreaped, so its zombie keeps its pid, which is its process
group's id, until the holder ends. -/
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

/-- Ask the program to end, as `ask` says: its signal to the program's process group at once
(`Os.Shell.signalGroup`), by the program's pid, only while that is still its own
(`Program.unreaped`), and after a hang-up SIGCONT, so that a stopped program hears it, as the
system's own hang-up of a terminal does. Nothing else of the terminal session is signalled: a job in
a group of its own hears what its shell tells it, and, in the terminal's foreground, what the system
tells it as the program ends. The holder waits for nothing here: a poll round hears the program's
end, whenever it comes. A signal that cannot be sent is reported. -/
private def askProgram (program : Program) (ask : Linger.Session.Stop.Ask) : IO Unit := do
  unless ← program.unreaped do
    return
  try
    discard <| signalGroup program.pid ask.signal
    if ask == .hangUp then
      discard <| signalGroup program.pid sigcont
  catch err =>
    report s!"linger: signalling the program's process group failed: {err}"

/-! ## The holder -/

/-- What a holder holds of its session. -/
structure Holding where
  /-- The session's ID. -/
  id : String
  /-- The path of the holder's own image, which outlives the file it was started from: Linux's link
  to it, and elsewhere the path it was started by. The holder keeps it from its start, so that it
  looks up no file later. -/
  own : String
  /-- What it keeps for its workers, through linger's holder alone (`Session.holder`). -/
  kept : Session.holder.State
  /-- The nonblocking master of the program's terminal. -/
  ptyFd : UInt32
  /-- The session's program. -/
  program : Program
  /-- The read end of the holder's signal pipe (`Os.Shell.signalPipe`), which carries a 0 when a
  child of it ends and the number of each stop signal it hears, or `none` when it could not be made:
  every poll round then asks whether the program has ended, and a stop signal has its default
  action. -/
  signals : Option UInt32 := none
  /-- The datagram socket at the path the program's `NOTIFY_SOCKET` names, which the holder closes,
  or `none` when it could not be made and once the session ended (`Holding.hush`). -/
  notifyFd : Option UInt32 := none
  /-- The session's keyboard, the nonblocking socket on which each client that types opens a line of
  its own, or `none` when it could not be made: nothing can be typed at the session then. -/
  keysFd : Option UInt32 := none
  /-- The open lines, each the nonblocking descriptor of its connection, whose number names it to
  the holder's machine. -/
  lines : List UInt32 := []
  /-- When the next line may be taken, after one could not be. -/
  acceptAfter : Option Nat := none
  /-- The descriptors each worker holds as well, at the same numbers. -/
  handed : Array UInt32
  /-- The words that come first in a worker's command line (`Paths.childArgs`). -/
  childArgs : List String := []
  /-- What the program was given and has yet to read. It starts empty and is sealed. This end drops
  none of it: the workers keep what their rounds give within `ptyInCap`, dropping what would pass it
  before they say it (`queuePty`), and what is typed stays on its line once the program has as much
  of it yet to read as the holder keeps (`Session.holder.hears`). -/
  input : Buf := Session.queue.empty
  /-- The holder's nonblocking end of its worker's channel, `none` while it has no worker. -/
  chan : Option UInt32 := none
  /-- The worker's pid. -/
  worker : UInt32 := 0
  /-- The read end of the pipe on which the worker says why it could not start
  (`Os.Shell.spawnReport`), until it says that it is here. -/
  starting : Option UInt32 := none
  /-- The workers that ended and are yet to be reaped. -/
  gone : List UInt32 := []
  /-- What the channel has yet to take, in chunks. -/
  out : Array ByteArray := #[]
  /-- How many bytes of the first chunk it took. -/
  sent : Nat := 0
  /-- The part of a word the channel gave. -/
  part : ByteArray := .empty
  /-- Whether the terminal can still be read. It closes only where the holder does not keep it open
  (`keepOpen`), or as the program ends, where the system then revokes it, as macOS does. Its end of
  file is not the session's end: only the program's own exit ends the session. -/
  ptyOpen : Bool := true
  /-- Whether the terminal last polled hung up, no process holding it open, so that nothing reads
  what it is given until a read of it says that it closed. -/
  hung : Bool := false
  /-- Since when the holder leaves the program's output in the terminal, while it does. -/
  heldSince : Option Nat := none
  /-- How the program ended, once a wait has said. The program stays unreaped until the holder ends,
  so its pid stays its own until then. -/
  ending : Option Outcome := none
  /-- Whether a kill has asked the program to end, which decides what the next kill asks of it
  (`Process.stop`) and how the session is told of its end (`Process.programEnd`). -/
  killed : Bool := false
  /-- Without a signal pipe, how long the next poll waits for the program's end while its terminal
  is closed. The end usually follows at once, so the wait starts at 10 ms; it doubles each round up
  to a second. -/
  reapWaitMs : Nat := 10
  /-- The next worker, while it is to start: its binary (`Hold.Effect.run`), and when. -/
  due : Option (Option String × Nat) := none
  /-- When the worker was started, or its new image said that it is here, on the monotonic clock. -/
  startedAt : Nat := 0
  /-- How long the holder napped before it started the last worker, `none` for not at all. -/
  napped : Option Nat := none
  /-- When the log last told that a worker ended (`Failures.tells`). -/
  told : Option Nat := none
  /-- When the log last told why a worker could not start. -/
  toldStart : Option Nat := none
  /-- The wait for its worker that the holder counts (`Session.holder.awaits`), as its machine named
  it when a round last began, none while it awaited nothing. -/
  awaited : Option Hold.Wait := none
  /-- How long that wait has stood, in milliseconds: what the holder itself ran since the wait began
  while a worker's process ran, a round `heldMs` at most (`Holding.count`). -/
  waited : Nat := 0
  /-- When the holder last counted, on the monotonic clock. -/
  countedAt : Nat := 0
  /-- Whether the machine said to end the worker the holder awaited (`Hold.Effect.bury`), which the
  round that told it of the wait's end does once the machine has stepped (`Holding.silenced`). -/
  buries : Bool := false
  /-- Whether the session is over, and the holder with it. -/
  over : Bool := false
  /-- The rounds that failed. -/
  rounds : Rounds := {}
  /-- Until when the holder naps after a round that failed, on the monotonic clock, while the round
  that rests until then is yet to begin (`Holding.after`). -/
  rests : Option Nat := none
  /-- Whether the last round rested, and so read nothing and met no error (`Holding.round`). -/
  rested : Bool := false

/-- The most bytes the holder's small chunks to its worker join into, and one read of its takes. -/
private def chunkCap : Nat := 65536

/-- How many lines the holder keeps open at once, more than the clients a session lets in
(`maxClients`). One more waits at the keyboard for one of them to close, and what is typed on it
with it. -/
def linesCap : Nat := 2 * Linger.Session.maxClients

/-- The holding once its channel also owes `bytes`: joined to the chunk before them while both are
small, so that small words go in one write, and else a chunk of their own, which nothing copies. -/
private def Holding.owe (h : Holding) (bytes : ByteArray) : Holding :=
  if h.out.back?.any fun last => last.size + bytes.size ≤ chunkCap then
    { h with out := h.out.modify (h.out.size - 1) (· ++ bytes) }
  else { h with out := h.out.push bytes }

/-- Stop listening for the program's notifications, as the session ends: a summary that finds nobody
there asks the session's daemon, since the end record may say yet that the session runs
(`Inventory.publishedSeen`). -/
private def Holding.hush (h : Holding) : IO Holding := do
  if let some fd := h.notifyFd then
    close fd
  return { h with notifyFd := none }

/-- Do what the holder's machine says. -/
private def Holding.perform (h : Holding) : Hold.Effect → IO Holding
  | .tell word => do
    if h.chan.isNone then
      return h
    return (Session.talk.tell word).foldl Holding.owe h
  | .give bytes => do
    -- the workers count what their rounds gave and drop what would pass their cap, and what is
    -- typed waits on its line: nothing is dropped here
    let (input, dropped) :=
      Session.queue.offer (Session.queue.owed h.input + bytes.size) h.input bytes
    if dropped then
      report s!"linger: {bytes.size} bytes of input could not be queued"
    return { h with input }
  | .ask .stop => do
    if h.ending.isNone then
      askProgram h.program (Linger.Session.process.stop h.killed)
    return { h with killed := true }
  | .ask .hangUp => do
    if h.ending.isNone then
      askProgram h.program .hangUp
    h.hush
  | .run exe failed => do
    let napped :=
      if failed < 2 then none
      else some (Linger.Session.Failures.nap Linger.Session.process h.napped)
    return { h with
        napped, due := some (exe, (← monotonicMs) + napped.getD 0) }
  | .over => do
    return { h with over := true }
  | .answer line typed => do
    let fd := UInt32.ofNat line
    -- a client that is gone reads no answer
    discard <| (write fd (Session.talk.answer typed) 0).toBaseIO
    close fd
    return { h with lines := h.lines.erase fd }
  | .bury => do
    -- the round that told the machine of the wait's end ends the worker (`Holding.silenced`), whose
    -- end the machine then hears, which it could not while it steps
    return { h with buries := true }

/-- What the holder's machine does about what it hears (`Session.holder`), done. -/
private def Holding.hear (h : Holding) (e : Hold.Event) : IO Holding := do
  let kept := h.kept
  -- the machine alone holds what it keeps while it steps, so that it changes it in place
  let h := { h with kept := Session.holder.begin "" false .empty }
  let (kept, effects) := Session.holder.step kept e
  effects.foldlM Holding.perform { h with kept }

/-- The holder's machine hears that a worker ended or could not start, and whether it did soon after
its start (`Failures.soon`). -/
private def Holding.died (h : Holding) : IO Holding := do
  h.hear (.died (Linger.Session.Failures.soon h.startedAt (← monotonicMs)))

/-- Tell in the log why a worker could not start, a line at most each `failedLogMs`
(`Failures.tells`), since a host that can start none refuses each try. -/
private def Holding.tellUnstarted (h : Holding) (why : String) : IO Holding := do
  let now ← monotonicMs
  unless Linger.Session.Failures.tells Linger.Session.process h.toldStart now do
    return h
  reportNamed h.id "linger: session '" s!"': its worker could not start: {why}"
  return { h with toldStart := some now }

/-- Start a worker of the binary at `exe`, or of the holder's own image, on a channel of its own: it
holds the session's descriptors (`handed`), and, with `conns`, the connections among them that this
process was handed, which are then the worker's alone. It waits for no exec, and hears of one that
failed as of any other end of a worker (`Holding.bury`). Where no child could be made, a worker
ended. -/
private def Holding.launch (h : Holding) (exe : Option String) (conns : Array UInt32 := #[]) :
    IO Holding := do
  let h := { h with startedAt := ← monotonicMs }
  let started ←
    (do
          let (ours, theirs) ← socketPair
          try
            setNonblock ours
            let words := h.childArgs ++ Session.talk.begins h.id theirs.toNat !conns.isEmpty
            let (pid, starting) ←
              spawnKeeping (exe.getD h.own) words.toArray (h.handed ++ conns ++ #[theirs])
            return (ours, pid, starting)
          catch err =>
            close ours
            throw err
          finally
            close theirs).toBaseIO
  match started with
  | .ok (ours, pid, starting) =>
    return { h with
        chan := some ours, worker := pid, starting := some starting, due := none, out := #[],
        sent := 0, part := .empty }
  | .error err =>
    let h ← h.tellUnstarted (toString err)
    { h with due := none }.died

/-- What the worker said of why it could not start, if it did: the pipe it says so on closes. -/
private def Holding.unstarted (h : Holding) : IO (Holding × Option String) := do
  let some starting := h.starting | return (h, none)
  let why ← (spawnReport starting).toBaseIO
  close starting
  return ({ h with starting := none }, why.toOption.join)

/-- The worker ended, or said what is no word, as `why` says, or could not start: it ends for good,
and the holder's machine hears it. -/
private def Holding.bury (h : Holding) (why : String) : IO Holding := do
  let some chan := h.chan | return h
  close chan
  discard <| (signalChild h.worker 9).toBaseIO
  let now ← monotonicMs
  let (h, unstarted) ← h.unstarted
  let mut h :=
    { h with
      chan := none, gone := h.gone ++ [h.worker], out := #[] }
  if let some why := unstarted then
    h ← h.tellUnstarted why
  else if !h.over && Linger.Session.Failures.tells Linger.Session.process h.told now then
    reportNamed h.id "linger: session '" s!"': its worker {why}; another goes on from there"
    h := { h with told := some now }
  h.died

/-- What the log says of a worker the holder ended once its wait for it, of `ms` milliseconds, was
over, after the session's name (`Holding.bury`). -/
def silentLine (ms : Nat) : String := s!"got nowhere for {ms} ms"

/-- Count the round that begins at `now` towards the holder's wait for its worker
(`Session.holder.awaits`): the count begins anew when the machine names another wait than the one
counted, and else grows, while a worker's process runs, by what the holder itself ran since it last
counted, `heldMs` at most, however long the clock says that was. So a host that froze and a holder
that was stopped end no worker, and the time before a worker's start counts against none. -/
private def Holding.count (h : Holding) (now : Nat) : Holding :=
  let wait := Session.holder.awaits h.kept
  let ran := min (now - h.countedAt) Linger.Session.Hold.heldMs
  { h with
    awaited := wait, countedAt := now,
    waited :=
      if wait.isNone || wait != h.awaited then 0
      else if h.chan.isSome then h.waited + ran else h.waited }

/-- When the wait the holder counts is over, as far as a round that begins at `now` can tell, none
while it awaits nothing or no worker's process runs: `heldMs` from now at most, since a round
counts no more than that (`Holding.count`). -/
private def Holding.silentAt (h : Holding) (now : Nat) : Option Nat :=
  if h.chan.isNone then none
  else h.awaited.map fun wait => now + min (wait.ms - h.waited) Linger.Session.Hold.heldMs

/-- End the worker the holder's wait for which is over (`Holding.count`), once the round has heard
what its channel held, so that a word that came while the holder did not run counts: while the
machine still names the wait the holder counted, and that count has reached what the wait lasts, the
machine hears that the worker is silent (`Hold.Event.silent`), and the worker it then says to end
(`Hold.Effect.bury`) ends as one that said what is no word does: its channel closes, it is killed,
and the machine hears its end (`Holding.bury`), after which the holder counts the wait for the
next. -/
private def Holding.silenced (h : Holding) : IO Holding := do
  let some wait := h.awaited | return h
  unless h.chan.isSome && wait.ms ≤ h.waited && Session.holder.awaits h.kept == some wait do
    return h
  let mut h ← h.hear .silent
  if h.buries then
    h ← { h with buries := false }.bury (silentLine wait.ms)
  return { h with
      awaited := Session.holder.awaits h.kept, waited := 0 }

/-- Write to the worker what its channel takes at once, and keep the rest. -/
private def Holding.flush (h : Holding) : IO Holding := do
  let some chan := h.chan | return h
  let mut next := 0
  let mut sent := h.sent
  while next < h.out.size do
    let chunk := h.out[next]!
    let written ←
      try
        write chan chunk (USize.ofNat sent)
      catch _ =>
        -- the channel broke with its worker, whose end the next read of it says
        pure .full
    match Os.Write.next chunk.size sent written with
    | .write to =>
      sent := to
    | .done =>
      next := next + 1
      sent := 0
    | .await | .gone =>
      break
  if next == 0 then
    return { h with sent }
  return { h with
      out := h.out.drop next, sent }

/-- Write to the program what its terminal takes at once of what it was given, and count what it
took. A full terminal and a gone program both stop it: the program's end is heard as such, and there
is nothing to disconnect. -/
private def Holding.feed (h : Holding) : IO Holding := do
  if h.hung then
    return h
  let mut h := h
  let mut wrote := 0
  let owed := Session.queue.owed h.input
  while wrote < owed do
    let written ←
      try
        write h.ptyFd (Session.queue.pending h.input) (USize.ofNat wrote)
      catch err =>
        -- the round fails, and what it did not write waits for the next round's write
        h := { h with rounds := h.rounds.fails s!"writing to the program's terminal failed: {err}" }
        pure .full
    match Os.Write.next owed wrote written with
    | .write to =>
      wrote := to
    | .done =>
      wrote := owed
    | .await | .gone =>
      break
  if wrote == 0 then
    return h
  { h with input := Session.queue.advance h.input wrote }.hear (.took wrote)

/-- How many reads of the terminal, and of the worker's channel, a round makes, and the program's
last output may take once it has ended. -/
private def readsPerRound : Nat := 16

/-- Hear the words the worker's channel holds, all of them: a pair of sockets holds less than a
round reads. So what a round gave the program, which its client may have seen done, comes before
what that client then typed, which the holder reads after. -/
private def Holding.listen (h : Holding) : IO Holding := do
  let mut h := h
  for _ in [0:readsPerRound] do
    let some chan := h.chan | break
    match ← (read chan (USize.ofNat chunkCap)).toBaseIO with
    | .ok (some bytes) =>
      let part := h.part
      h := { h with part := .empty }
      match Session.talk.said (part ++ bytes) with
      | some (words, part) =>
        h := { h with part }
        for word in words do
          if let .here _ := word then
            h := { (← h.unstarted).1 with startedAt := ← monotonicMs }
          h ← h.hear (.said word)
      | none =>
        h ← h.bury "said what is no word"
      if bytes.size < chunkCap then
        break
    | _ =>
      h ← h.bury "ended"
  return h

/-- Take the lines that clients opened, while there is room for them (`linesCap`). When one cannot
be taken, they wait at the keyboard, with what is typed on them, for the next try, `acceptRetryMs`
later. -/
private def Holding.admit (h : Holding) : IO Holding := do
  let some keysFd := h.keysFd | return h
  let mut h := h
  for _ in [h.lines.length:linesCap] do
    match ← (takeConn keysFd).toBaseIO with
    | .ok (some fd) =>
      h ←
        { h with
                lines := h.lines ++ [fd], acceptAfter := none }.hear
            (.opened fd.toNat)
    | .ok none =>
      break
    | .error err =>
      if h.acceptAfter.isNone then
        report s!"linger: what is typed on a new line waits; retrying: {err}"
      h := { h with acceptAfter := some ((← monotonicMs) + acceptRetryMs) }
      break
  return h

/-- Read what was typed on `lines`, the lines that have something to read, one read of each, in the
order of their turns, while the holder reads them (`Session.holder.hears`): the last may have typed
as much as it keeps. A line whose client types no more on it, or is gone, is answered. -/
private def Holding.hearTyping (h : Holding) (lines : List UInt32) : IO Holding := do
  let mut h := h
  for fd in lines do
    if (Session.holder.hears h.kept).contains fd.toNat then
      match ← (read fd (USize.ofNat chunkCap)).toBaseIO with
      | .ok (some bytes) =>
        unless bytes.isEmpty do
          h ← h.hear (.typed fd.toNat bytes)
      | _ =>
        h ← h.hear (.left fd.toNat)
  return h

/-- Read what the terminal holds, a bounded number of reads, each an item, while the holder reads
(`Holder.reads`), or, with `last`, whether or not it does. -/
private def Holding.drain (h : Holding) (last : Bool := false) : IO Holding := do
  let mut h := h
  for _ in [0:readsPerRound] do
    unless h.ptyOpen && (last || Session.holder.reads h.kept) do
      break
    match ← (read h.ptyFd (USize.ofNat chunkCap)).toBaseIO with
    | .ok (some bytes) =>
      if bytes.isEmpty then
        break
      h ← h.hear (.read (.ptyOut bytes.data.toList))
    | .ok none =>
      -- the terminal closed; the session lasts until its program ends
      h := { h with ptyOpen := false }
    | .error err =>
      -- the terminal stays open, and the next round reads it again
      h := { h with rounds := h.rounds.fails s!"reading the program's terminal failed: {err}" }
      break
  return h

/-- One poll round: the holder reads what its worker says and does it, ends a worker its wait for
which is over (`Holding.silenced`), reads what is typed and gives it to the program at once, reads
the program's output, its notifications, a stop and its end, telling its worker each, and writes to
the worker what it takes. It sleeps until one of them has something, until its next worker is due,
until its worker is late (`Session.holder.patience`), until it next counts its wait for its worker,
or that wait is over (`Holding.silentAt`), until it may take a line again, or until the next try to
start its log's thread where that could not start (`Writers.restart`).

The round after one that failed rests (`Holding.after`): it polls its keyboard and the lines it reads
alone, until the nap's end, and reads nothing. So the holder naps at a deadline of its one poll and
in no sleep: a line a client opens and what is typed on one wake it, and the round after reads them,
whether or not it fails again, so that what is typed waits for no nap's end before the program reads
it. Where the poll of a round that rests fails, the holder sleeps until the nap's end. -/
def Holding.round (h : Holding) : IO Holding := do
  let P := Linger.Session.process
  let now ← monotonicMs
  let restartAt ← Writers.restart now
  -- until when the holder naps after a round that failed, while that is yet to come
  let rests := h.rests.filter (now < ·)
  let h :=
    { h with
      rests := none, rested := rests.isSome }
  let mut h := h.count now
  if let some (exe, at?) := h.due then
    if at? ≤ now then
      h ← h.launch exe
  let mut deadlines : List Nat := (h.due.map (·.2)).toList ++ (h.silentAt now).toList
  if let some due := restartAt then
    deadlines := due :: deadlines
  -- without a pipe the program's end, and a worker's, are asked for
  if h.signals.isNone && (h.ending.isNone || !h.gone.isEmpty) then
    deadlines := (now + if h.ptyOpen then 1000 else h.reapWaitMs) :: deadlines
  -- the program waits for the worker no longer at once than the holder has patience for
  let heldSince := if Session.holder.reads h.kept then none else h.heldSince <|> some now
  h := { h with heldSince }
  if let some since := heldSince then
    let lateAt := since + Session.holder.patience
    if lateAt ≤ now then
      h ← { h with heldSince := none }.hear .late
    else
      deadlines := lateAt :: deadlines
  let reads := Session.holder.reads h.kept
  let pty :=
    (if reads then POLLIN else 0) |||
      if Session.queue.owed h.input != 0 && !h.hung then POLLOUT else 0
  let watchSignals := h.signals.isSome && (h.ending.isNone || !h.gone.isEmpty)
  -- a program the daemon took over is not its child, whose end no signal tells: its pidfd does
  let watchTaken := h.ending.isNone && h.program.taken.isSome
  let owes := !h.out.isEmpty
  -- the keyboard while there is room for a line, and the lines the holder reads: one it leaves
  -- unread, whose client may be gone, would never let the poll sleep
  let admits := h.lines.length < linesCap && h.acceptAfter.all (now ≥ ·)
  if let some retryAt := h.acceptAfter then
    if now < retryAt then
      deadlines := retryAt :: deadlines
  let lines := (Session.holder.hears h.kept).map UInt32.ofNat
  -- what a round that rests leaves unpolled
  let others : Array UInt32 :=
    #[h.chan.getD closedFd, if h.ptyOpen && pty != 0 then h.ptyFd else closedFd,
      if watchSignals then h.signals.getD closedFd else closedFd,
      if reads then h.notifyFd.getD closedFd else closedFd,
      if watchTaken then (h.program.taken.map (·.fd)).getD closedFd else closedFd]
  let fds : Array UInt32 :=
    (if rests.isSome then others.map fun _ => closedFd else others) ++
      #[if admits then h.keysFd.getD closedFd else closedFd] ++
      lines.toArray
  if let some due := rests then
    deadlines := [due]
  let evts : Array UInt32 :=
    #[POLLIN ||| (if owes then POLLOUT else 0), pty, POLLIN, POLLIN, POLLIN, POLLIN] ++
      Array.replicate lines.length POLLIN
  let some' : UInt32 := POLLIN ||| POLLHUP ||| POLLERR
  -- a poll that fails finds nothing ready but the worker's channel, the signal pipe, the program's
  -- pidfd, the keyboard and its lines, each of which the round reads without waiting, so that what
  -- the worker says, a stop, the program's end and what is typed are heard all the same
  let mut revs : Array UInt32 :=
    #[if h.chan.isSome then POLLIN else 0, 0, if watchSignals then POLLIN else 0, 0,
        if watchTaken then POLLIN else 0, if admits then POLLIN else 0] ++
      Array.replicate lines.length POLLIN
  try
    revs ← poll fds evts (P.pollTimeout now deadlines)
  catch err =>
    if let some due := rests then
      discard <| nap due (due - now)
    else
      h := { h with rounds := h.rounds.fails s!"its poll failed: {err}" }
  -- a round that rested reads nothing: the round after reads what ended its nap
  if rests.isSome then
    return h
  -- the worker, whose words come before what is typed (`Holding.listen`), and whose silence the
  -- holder judges only once it heard them
  if revs[0]! &&& some' != 0 then
    h ← h.listen
  h ← h.silenced
  -- the program, whose terminal a round that asked nothing of it says nothing of
  if fds[1]! != closedFd then
    h := { h with hung := revs[1]! &&& POLLHUP != 0 }
  -- what is typed, which the program is given before the round reads any more of its output
  if revs[5]! &&& some' != 0 then
    h ← h.admit
  h ←
    h.hearTyping
        ((lines.zip (revs.toList.drop 6)).filterMap fun (fd, r) =>
          if r &&& some' != 0 then some fd else none)
  h ← h.feed
  let mut closed := false
  if reads && revs[1]! &&& some' != 0 then
    h ← h.drain
    closed := !h.ptyOpen
  if revs[3]! &&& POLLIN != 0 then
    if let some fd := h.notifyFd then
      try
        -- each one datagram of at most `Notify.cap` bytes, of which the kernel discards the rest,
        -- at most `Notify.perRound` a round; the rest wait for the next round
        for _ in [0:Linger.Session.Notify.perRound] do
          let some bytes ← read fd (USize.ofNat Linger.Session.Notify.cap) | continue
          if bytes.isEmpty then
            break
          h ← h.hear (.read (.notified bytes.data.toList))
      catch err =>
        report s!"linger: reading the program's notifications failed: {err}"
  -- the program's end, whatever still holds its terminal, and the daemon's stop: the pipe carries
  -- each kind that came since the last read once, in the order the kinds came, a 0 for a child's
  -- end and a stop signal's number (`Os.Shell.signalRead`, `Os.Signal.Piped`)
  let mut heard : List UInt8 := []
  let carried := watchSignals && revs[2]! &&& some' != 0
  if carried then
    if let .ok bytes← (signalRead (h.signals.getD closedFd)).toBaseIO then
      heard := bytes.toList
  let taken := watchTaken && revs[4]! &&& some' != 0
  let mut ended : List Event := []
  if h.ending.isNone && P.asks { piped := h.signals.isSome, carried, closed, taken } then
    match ← (programEnd h.program).toBaseIO with
    | .error err =>
      -- the program runs on, as far as the holder knows, and a later round asks again
      h := { h with rounds := h.rounds.fails s!"asking whether the program ended failed: {err}" }
    | .ok none =>
      if !h.ptyOpen then
        h := { h with reapWaitMs := min 1000 (2 * h.reapWaitMs) }
    | .ok (some outcome) =>
      -- the output it left in the terminal comes first
      h ← { h with ending := some outcome }.drain (last := true)
      ended := [P.programEnd h.killed outcome]
  -- a stop that came before every child's end comes first, and either ends the session, which is
  -- hushed before its worker tells anyone
  let told := (P.endOfRound (P.stopOf heard) ended).2
  unless told.isEmpty do
    h ← h.hush
  for e in told do
    h ← h.hear (.read e)
  let gone ← h.gone.filterM fun pid => return (← reapNohang pid) == .running
  h := { h with gone }
  h.flush

/-- What the holder does after a round, of the error the round met, if any (`Rounds.ends`): after one
that failed, the round after it rests until the nap's end (`Holding.round`), and after one that
rested nothing, since that round read nothing and met no error, so that the rounds that failed before
it still count as failed in a row. -/
def Holding.after (h : Holding) : IO Holding := do
  if h.rested then
    return h
  let (rounds, rests) ← h.rounds.ends
  return { h with
      rounds, rests }

/-- Keep the program's terminal open from the holder's side (`Os.Shell.ptyPeer`): the descriptor of
its other end, which the caller closes. Without a signal pipe the terminal's closing is what says
soon that the program ended (`Process.asks`), so it is left to close. -/
private def Holding.keepOpen (h : Holding) : IO (Option UInt32) := do
  if h.signals.isNone then
    return none
  match ← (ptyPeer h.ptyFd).toBaseIO with
  | .ok peer =>
    return some peer
  | .error err =>
    report s!"linger: a program that closes its terminal and opens it again is not heard: {err}"
    return none

/-- Hold the session of `h` until a worker says that it is over: give the program `owed`, what the
image this one replaced still owed it, as that image's last round would, start its first worker,
with the connections `conns` this process was handed, which it then closes, and then a round after
another. It does not wait for that worker's end, which waits for its log alone. However it ends, it
closes the program's terminal, so that the system hangs up a program that still runs, and reaps the
program, unless it took it over, whose new parent reaps it. From its start, the lines of its log go
to the log's writer (`Writers.beginLoop`), and neither it nor what it starts dumps a core
(`Os.Shell.noCore`): the program, which started before, keeps the limit it was given. -/
def hold (h : Holding) (exe : String) (conns : List UInt32 := []) (owed : ByteArray := .empty) :
    IO Unit := do
  let peer ← h.keepOpen
  try
    Writers.beginLoop
    if let .error err← noCore.toBaseIO then
      report s!"linger: a worker of the session that crashes may dump a core: {err}"
    setNonblock h.ptyFd
    let mut h := h
    unless owed.isEmpty do
      h ← h.hear (.said (.round { input := owed }))
    h ← h.launch exe conns.toArray
    for fd in conns do
      close fd
    while !h.over do
      h ← (← h.round).after
    for fd in h.lines do
      close fd
    discard <| h.hush
  finally
    close h.ptyFd
    if let some fd := peer then
      close fd
    if h.program.taken.isNone then
      discard <| reapNohang h.program.pid

end Linger.Session.Shell.Daemon
