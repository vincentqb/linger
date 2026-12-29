module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Process
import Os.WorldCode
import Linger.Session.WorldCode.Names
import Std.Sync.Mutex

public section

/-! # Linger.Session.Shell.Daemon.Writers — the threads a daemon's loop hands its waits to

A daemon's loop answers its clients and relays its program's output, and no file system and no other
process holds it up (`loop_off_disk`). Each call it would make that can wait on a disk or on another
process it hands to one of the threads its image starts before its first round (`start`), as the
session's process says (`Process.writers`, `Process.callOn`), each of which makes the calls handed
to it one at a time, in the order handed (`call`): the disk's, which makes its writes, its removals
and its refreshes; the log's, which writes the lines of its log and reads the names they say in the
names directory; a look's at its program's foreground, which waits on the memory of the foreground's
process; and an upgrade's probe, which runs the binary it names. The loop waits for a call only as
the process says (`Process.awaits`, `waitOf`): for a look, `Loop.lookMs` at most, and for any other,
never. The end of a call wakes the loop's poll, through the bell every call's end rings (`bell`), so
that the loop looks at no clock to hear of one.

While the loop runs, and once it has run, the loop hands each line of its log to the log's thread
through a queue of at most `Process.logCap` bytes (`Process.offer`, `Process.take`), so that a log
that takes no more holds up nothing and fills no memory: a line that does not fit is dropped, and
the log tells how many were dropped where (`log_lines_told`). Before the loop starts a line is
written at once, as a start reports what the command that waits for it reads (`report`). The image
ends, by its process's end (`stop`) or by the exec that replaces it (`logBusy`), only once its log
holds every line its loop offered, however long the log takes, so that no line is lost with it.

A thread that cannot start, as on a host at its limit of processes, is absent: the loop makes its
calls itself, as it does before its image starts its threads and once it stopped them, and its
log tells it at once (`start`). The loop tries again to start it at a deadline of its poll, never
after a nap, as long after each try that failed as the session's process says
(`Process.restartAfter`), as long as it naps after a failed round (`Failures.nap`), so that a host
that stays at its limit costs it a try a second; its log tells the tries that failed as it tells
failed rounds (`Failures.tells`), and the thread that starts once it could not, and the daemon
gives its session up for them only as the process says (`Failures.givesUp`), which never does
(`restart`).

Two of those calls a loop never makes itself, since nothing bounds them and a loop held up by one
is a worker its holder ends, or a holder that keeps its program waiting. The lines of its log wait
in their queue while the log's thread is absent, within `Process.logCap` as while it is busy, for
that thread to start (`restart`) or for the image's end (`stop`), and an exec waits for them as for
lines a thread has yet to write (`logBusy`). And an upgrade's probe, which may run its binary for
`probeMs` and take as long to kill it, is not run: the upgrade is refused (`unprobed`), and its
client goes on with the image that answers. A write of the session's files, a refresh of their
times and a look at the foreground the loop does make itself, for as long as the disk or the
foreground's process takes, which no clock bounds: a worker one of them holds for longer than its
holder waits for it is ended as any that hangs, and the next makes the call again.
-/

namespace Linger.Session.Shell.Daemon

open Os.Shell

/-- Whether `done` holds within `ms` milliseconds, asked every `step`. -/
def within (ms step : Nat) (done : IO Bool) : IO Bool := do
  let deadline := (← monotonicMs) + ms
  repeat
    if ← done then
      return true
    unless ← nap deadline step do
      break
  done

namespace Writers

/-- A line of a daemon's log: text, or a line that says the name that leads to a session's ID,
which the log's thread reads in the names directory as it writes the line (`Names.said`). -/
inductive Line where
  /-- A line of text. -/
  | text (s : String)
  /-- `before`, then the name that leads to the ID `id`, then `after`. -/
  | named (id before after : String)

/-- The bytes a line holds in the log's queue: its text's, and of one that says a name, its ID's
in the name's place. -/
def Line.size : Line → Nat
  | .text s => s.utf8ByteSize
  | .named id before after => before.utf8ByteSize + id.utf8ByteSize + after.utf8ByteSize

/-- The text of a line as the log says it, the name a line says read in the names directory
(`Names.said`). -/
def Line.render : Line → IO String
  | .text s => pure s
  | .named id before after => return before ++ (← Names.said id) ++ after

/-- The note a log writes where it dropped `n` lines, which it could not take. -/
def droppedLine (n : Nat) : String :=
  s!"linger: {if n == 1 then "1 line" else s!"{n} lines"} dropped here, as the log took no more"

/-- Write `line` to the daemon's log, its standard error: a write failure must not turn recovery
into session loss, so it raises none. -/
private def writeLine (line : String) : IO Unit := do
  try
    IO.eprintln line
  catch _ =>
    pure ()

/-- What a writer's thread holds: the calls handed to it that it has yet to make, in order, whether
it is making one, and whether it ends once it has made them. -/
private structure Held where
  /-- The calls handed to it, in order, each of which makes its call and gives what tells its end.
  -/
  jobs : List (BaseIO (BaseIO Unit)) := []
  /-- Whether it is making a call, which it took from them and whose end it has yet to tell. -/
  busy : Bool := false
  /-- Whether it ends once it has made them. -/
  done : Bool := false

/-- One of a daemon's writers: a thread that makes the calls handed to it, one at a time, in the
order handed. -/
private structure Worker where
  /-- What it holds. -/
  held : Std.Mutex Held
  /-- Wakes it once a call is handed to it or it is to end. -/
  wake : Std.Condvar
  /-- Its thread, which ends once it is to end and has made every call handed to it. -/
  thread : Task (Except IO.Error Unit)

/-- The loop's bell, the end it polls and the end that is rung, once the loop has one (`hang`). -/
private initialize ends : IO.Ref (Option (UInt32 × UInt32)) ←
  IO.mkRef none

/-- Make the bell that every call's end rings, for a loop that polls it (`bell`) in place of looking
whether its calls ended. Throws when it cannot be made. -/
def hang : IO Unit := do
  let (heard, rung) ← socketPair
  setNonblock heard
  setNonblock rung
  ends.set (some (heard, rung))

/-- The end of the bell its loop polls, ready once a call ended since the loop last heard it
(`hear`), or no descriptor while there is no bell. -/
def bell : IO UInt32 := do
  return (← ends.get).elim closedFd (·.1)

/-- Hear the bell, so that it wakes the loop no more until another call ends. What ended is each
call's task to say, which the loop looks at after it heard the bell and before it sleeps. -/
def hear : IO Unit := do
  discard <| (read (← bell) 4096).toBaseIO

/-- Ring the bell: a byte, which waits for nobody, since a bell that takes no more holds some that
wake the loop already. -/
private def ring : BaseIO Unit := do
  if let some (_, rung)← ends.get then
    discard <| (write rung (ByteArray.mk #[0]) 0).toBaseIO

/-- Start a writer on a thread of its own, `what` naming it (`Os.Shell.dedicated`), which rings the
bell once it told each call's end, and throws when no thread can start. -/
private def Worker.start (what : String) : IO Worker := do
  let held ← Std.Mutex.new ({} : Held)
  let wake ← Std.Condvar.new
  let loop : IO Unit := do
    repeat
      let job ←
        held.atomicallyOnce wake
            (do
              return (← get).done || !(← get).jobs.isEmpty)
            do
            let now ← get
            match now.jobs with
            | job :: rest =>
              set
                  { now with
                    jobs := rest, busy := true }
              return some job
            | [] =>
              return none
      let some job := job | return
      let tell ← job
      -- a call is over before its end is told, so that who hears it finds the writer at rest
      held.atomically (modify fun now => { now with busy := false })
      tell
      ring
  return { held, wake, thread := ← Os.Shell.dedicated what loop }

/-- Hand `job` to the writer `w`, after the calls handed to it before. -/
private def Worker.hand (w : Worker) (job : BaseIO (BaseIO Unit)) : IO Unit := do
  w.held.atomically (modify fun held => { held with jobs := held.jobs ++ [job] })
  w.wake.notifyAll

/-- What a daemon holds for its log's thread: the lines its loop offered that the thread has yet
to write (`Process.offer`, `Process.take`), and whether the thread is writing them. -/
private structure Log where
  /-- The lines held. -/
  lines : Linger.Session.Loop.Lines Line := {}
  /-- Whether the log's thread is writing the lines held. -/
  draining : Bool := false

/-- The writers a daemon's image started, each with what it is (`Process.writers`), the lines
held for its log's thread, whether its loop has begun, and the look its loop handed off whose end it
has yet to hear. -/
private structure Runtime where
  /-- The writers that started, each with what it is. -/
  workers : List (Linger.Session.Loop.Writer × Worker)
  /-- The lines held for the log's thread. -/
  log : Std.Mutex Log
  /-- Whether the daemon's loop has begun (`beginLoop`). -/
  looping : IO.Ref Bool
  /-- The look the loop handed off whose end it has yet to hear (`lookBy`). -/
  looking : IO.Ref (Option (Task (Except IO.Error (Option (UInt32 × List String × String)))))

/-- The writers this image started, `none` before it started them and once it stopped them. -/
private initialize current : IO.Ref (Option Runtime) ←
  IO.mkRef none

/-- How long a daemon's loop waits for the call `c` it handed off, as the session's process says
(`Process.awaits`): its milliseconds, 0 for a call it never waits for. -/
def waitOf (c : Linger.Session.Loop.Call) : Nat :=
  match Linger.Session.process.awaits c with
  | .upTo ms => ms
  | .never => 0

/-- Hand `job`, the call `c`, to the writer the session's process hands it to (`Process.callOn`),
after the calls handed to it before: the task of its end, which the loop looks at, or waits for no
longer than the process says (`waitOf`), and which rings the loop's bell (`bell`). With no such
writer, before the image started its writers, once it stopped them, or while one could not start,
until a try to start it again succeeds (`restart`), the loop makes the call itself, and the task has
ended. -/
def call {α : Type} (c : Linger.Session.Loop.Call) (job : IO α) : IO (Task (Except IO.Error α)) :=
  do
  let some rt ← current.get | return .pure (← job.toBaseIO)
  let some w := (Linger.Session.process.callOn c).bind (List.lookup · rt.workers) |
    do
      let ended ← job.toBaseIO
      ring
      return .pure ended
  let promise ← IO.Promise.new
  w.hand do
      return promise.resolve (← job.toBaseIO)
  return promise.resultD (.error (IO.userError "the daemon's writer ended before it made the call"))

/-- Write the lines `log` holds, a take at a time (`Process.take`), until it holds none: each line
as it says (`Line.render`), and a note where lines were dropped (`droppedLine`). -/
private def drain (log : Std.Mutex Log) : IO Unit := do
  repeat
    let taken ←
      log.atomically do
          let now ← get
          match Linger.Session.process.take now.lines with
          | some (entries, lines) =>
            set { now with lines }
            return some entries
          | none =>
            set { now with draining := false }
            return none
    let some entries := taken | return
    for entry in entries do
      match entry with
      | .line l =>
        writeLine (← l.render)
      | .dropped n =>
        writeLine (droppedLine n)

/-- Whether the image whose writers are `rt` has a thread for the call `c` now
(`Process.callOn`). -/
private def threaded (rt : Runtime) (c : Linger.Session.Loop.Call) : Bool :=
  ((Linger.Session.process.callOn c).bind (List.lookup · rt.workers)).isSome

/-- Offer the line `l` to the log's thread, as the session's process offers it (`Process.offer`):
it joins the lines held when it fits beside them within `Process.logCap` bytes, and is dropped
otherwise, which the log tells; the log's thread writes them as it can (`drain`). While that thread
is absent the lines wait as they would for a thread that is busy, and the loop writes none itself,
whose write a log that takes no more would hold for good: the thread writes them once it starts
(`restart`), and else the image's end does (`stop`). -/
private def offer (rt : Runtime) (l : Line) : IO Unit := do
  let idle ←
    rt.log.atomically do
        let now ← get
        set
            { now with
              lines := Linger.Session.process.offer Line.size now.lines l, draining := true }
        return !now.draining
  -- the threads as they are once the line is held: one that starts meanwhile is handed all of them
  if idle && ((← current.get).any (threaded · (.write .log))) then
    discard <| call (.write .log) (drain rt.log)

/-- Say `l` in the daemon's log: once its loop has begun, by offering it to the log's thread
(`offer`), and else at once. -/
private def say (l : Line) : IO Unit := do
  if let some rt← current.get then
    if ← rt.looping.get then
      offer rt l
      return
  writeLine (← l.render)

/-- Begin the daemon's loop: from now on, until the image stops its writers, its log's lines go
to the log's thread (`say`). -/
def beginLoop : IO Unit := do
  if let some rt← current.get then
    rt.looping.set true

/-- Whether this image holds lines its log has yet to take, or its log's thread is writing them: a
write of the log in flight, which the end of the image, by an upgrade's exec too, waits for
(`Disk.Fence.exit`). Lines that wait for a thread that could not start are in flight until it starts
and has written them. -/
def logBusy : IO Bool := do
  let some rt ← current.get | return false
  rt.log.atomically do
      return (← get).draining

/-- What `read`, a look at the terminal's foreground, sees, as the look's thread makes it
(`Process.callOn`), waiting `Loop.lookMs` at most (`waitOf`) for the bell its end rings: `none` for
a look that failed or did not end in time, which stays in flight. What that one saw then is no
answer of a later look, which waits for it to end and then looks anew, within its own wait. -/
def lookBy (read : IO (Option (UInt32 × List String × String))) :
    IO (Option (UInt32 × List String × String)) := do
  let some rt ← current.get |
    try
      read
    catch _ =>
      pure none
  let deadline := (← monotonicMs) + waitOf .look
  let ends (task : Task (Except IO.Error (Option (UInt32 × List String × String)))) : IO Bool := do
    while !(← IO.hasFinished task) do
      let now ← monotonicMs
      if now ≥ deadline then
        return false
      discard <| poll #[← bell] #[POLLIN] (Int32.ofNat (deadline - now))
      hear
    return true
  if let some earlier← rt.looking.get then
    unless ← ends earlier do
      return none
  let task ← call .look read
  rt.looking.set (some task)
  unless ← ends task do
    return none
  rt.looking.set none
  match ← IO.wait task with
  | .ok seen =>
    return seen
  | .error _ =>
    return none

/-- The foreground of the terminal `fd`, its pid, words and directory (`Os.Shell.foreground`), as
the look's thread sees it now (`lookBy`). -/
def look (fd : UInt32) : IO (Option (UInt32 × List String × String)) := lookBy (foreground fd)

/-- Read the pipe end `fd` to its end, keeping nothing, and then close it: a probe's standard error,
which no write fills while this reads it. -/
private def discardAll (fd : UInt32) : IO Unit := do
  try
    repeat
      let some _ ← read fd 4096 | break
  finally
    close fd

/-- The bytes the binary at `exe`, run with `args` and no input, printed, which the process's reader
reads (`Upgrade.readFormats`), when it ended with status 0 and its output ended within the process's
`probeMs`, the hang bound (`patient`), since a loaded host slows a probe's answer and never changes
it, or why it gave no answer: it cannot be run, it printed more than an answer holds
(`Upgrade.answerCap`), it did not answer in time, or it failed. The binary runs in a session and
process group of its own, on pipes whose ends the daemon keeps (`Os.Shell.trySpawnPiped`), never
through Lean's runtime, which reaps a program it starts in the background and takes the daemon's
SIGCHLD from its signal pipe while it runs one; its input ends at once, and what it writes to its
errors is read and dropped on a thread of its own, so that no write waits on a full pipe. The daemon
reaps it only once it has answered, so that its pid stays its group's id: its answer ends when it
has ended and its group has closed its output, which a child it left in the background holds open as
long as it runs. The daemon reads that output a read at a time of what the cap leaves room for and a
byte more (`Upgrade.room`), and holds no more of it than the cap (`Upgrade.gather_size`). As soon as
a probe's output passes the cap, or once `probeMs` has passed and it has not answered, the probe is
killed with its group, SIGKILL, and reaped within `probeMs` more (`within`), so that a probe's
thread waits for none longer: a process that left the probe's group is not reached, and the probe's
output and errors are read until that process closes them or the output passes the cap, which the
daemon no longer waits for. A probe whose output or errors no thread can start to read
(`Os.Shell.dedicated`) is killed and reaped so, and gives no answer. -/
private def probeRun (exe : String) (args : Array String) : IO (Except String ByteArray) := do
  let child ←
    match ← (trySpawnPiped exe args true).toBaseIO with
    | .ok (.ok child) =>
      pure child
    | .ok (.error failure) =>
      return .error s!"cannot be run: {failure.why}"
    | .error err =>
      return .error s!"cannot be run: {err}"
  close child.input
  -- its output until it ends, or `none` once it passes the cap (`Upgrade.gather_eq_some`)
  let reading : IO (Option ByteArray) := do
    try
      let mut held := ByteArray.empty
      repeat
        let some chunk ← read child.output (Linger.Session.process.room held).toUSize | break
        let some more := Linger.Session.process.gather held chunk | return none
        held := more
      return some held
    finally
      close child.output
  -- its group, whose id its unreaped leader keeps, ends with it
  let kill : IO Unit := do
    discard <| (signalGroup child.pid 9).toBaseIO
    discard <|
        within Linger.Session.process.probeMs 10 do
          return (← reapNohang child.pid) != .running
  let printed ←
    match ← (Os.Shell.dedicated "the probe's reader" reading).toBaseIO with
    | .ok printed =>
      pure printed
    | .error err =>
      kill
      close child.output
      close child.errors
      return .error s!"cannot be read: {err}"
  match ← (Os.Shell.dedicated "the probe's errors" (discardAll child.errors)).toBaseIO with
  | .ok _ =>
    pure ()
  | .error err =>
    kill
    close child.errors
    return .error s!"cannot be read: {err}"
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
    kill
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

/-- Why a daemon whose probe's thread could not start gives an upgrade's binary no answer
(`probe`). -/
def unprobed : String := "cannot be run now: the daemon has no thread to run it on"

/-- Probe the binary at `exe` with `args` on the probe's thread (`Process.callOn`): the task of its
answer, or of why it gave none, which ends within its answer's `probeMs` and its kill's
(`probeRun`). A daemon whose image started its threads and has none for a probe now runs none
(`unprobed`): its loop would stand still for as long as the probe takes, twice `probeMs` at worst,
which is longer than its holder waits for a worker. -/
def probe (exe : String) (args : Array String) :
    IO (Task (Except IO.Error (Except String ByteArray))) := do
  if (← current.get).any (!threaded · .probe) then
    ring
    return .pure (.ok (.error unprobed))
  call .probe (probeRun exe args)

/-- What a writer's thread is named for. -/
private def whose : Linger.Session.Loop.Writer → String
  | .disk => "disk"
  | .log => "log"
  | .look => "look"
  | .probe => "probe"

/-- The writers of the session's process this image could not start, which its loop tries again
to start (`restart`): which they are, when the next try is due, how long the loop let pass before
it, since when they have been missing, when the log last told a try that failed, how many failed
since, and how many failed in all. -/
private structure Missing where
  /-- The writers that could not start. -/
  writers : List Linger.Session.Loop.Writer := []
  /-- When the next try is due, on the monotonic clock. -/
  due : Nat := 0
  /-- How long, in milliseconds, the loop lets pass before the next try (`Process.restartAfter`). -/
  waits : Nat := 0
  /-- Since when they have been missing, on the monotonic clock. -/
  since : Nat := 0
  /-- When the log last told a try that failed. -/
  told : Option Nat := none
  /-- How many tries failed since the log last told one, which its next line says. -/
  untold : Nat := 0
  /-- How many tries failed in all. -/
  count : Nat := 0
  deriving Inhabited

/-- The writers this image could not start, none before it started them and once it stopped them. -/
private initialize missing : IO.Ref Missing ←
  IO.mkRef {}

/-- What a daemon does while the thread of its writer `w` is absent, as its log says after why that
thread could not start (`start`, `restart`): its loop makes that thread's calls itself, but for the
two it never makes, the lines of its log, which wait for the thread (`offer`), and an upgrade's
probe, which it refuses (`probe`); and it tries again to start the thread. -/
def without : Linger.Session.Loop.Writer → String
  | .log => "the lines of the daemon's log wait for it, and its loop tries again"
  | .probe => "the daemon refuses an upgrade meanwhile, and its loop tries again"
  | _ => "the daemon's loop makes its calls itself and tries again"

/-- The line a daemon's log says of the thread of its writer `w` that could not start, of `err`, and
of what it does without it (`without`). -/
private def missingLine (w : Linger.Session.Loop.Writer) (err : IO.Error) : String :=
  s!"linger: {err}, so {without w}"

/-- A count of the tries to start a writer's thread that failed, as a line of the log says it. -/
private def startsText (n : Nat) : String :=
  if n == 1 then "1 failed start" else s!"{n} failed starts"

/-- Start this image's writers, the session's process's (`Process.writers`), each on a thread of
its own, before the daemon's first round, once: one that cannot start is absent, the loop makes
its calls itself, but those it never makes (`without`), which the log says at once, and the loop
tries again to start it as long after this first try as the session's process says
(`Process.restartAfter`, `restart`). -/
def start : IO Unit := do
  if (← current.get).isSome then
    return
  let mut workers := []
  let mut absent : List Linger.Session.Loop.Writer := []
  for w in Linger.Session.process.writers do
    match ← (Worker.start s!"the daemon's {whose w} thread").toBaseIO with
    | .ok worker =>
      workers := workers ++ [(w, worker)]
    | .error err =>
      absent := absent ++ [w]
      writeLine (missingLine w err)
  current.set
      (some
        { workers, log := ← Std.Mutex.new {}, looping := ← IO.mkRef false,
          looking := ← IO.mkRef none })
  let now ← monotonicMs
  let waits := Linger.Session.process.restartAfter none
  missing.set
      (if absent.isEmpty then {}
      else
        { writers := absent, due := now + waits, waits, since := now, told := some now,
          count := 1 })

/-- Try again, at `now`, to start the writers this image could not (`start`), once the try is due,
giving back when the next try is due while one is still missing: a deadline of the loop's poll,
never a nap. Each that starts takes the calls handed to its kind from then on (`call`), which the
log says, and the log's takes the lines that waited for it (`offer`). While one cannot, the loop
makes its calls itself, but those it never makes (`offer`, `probe`), and tries again as long after
this try as the session's process says, of how long it let pass before it
(`Process.restartAfter`), as long as it naps after a failed round (`Failures.nap`); the log tells
the tries that failed as it tells failed rounds (`Failures.tells`), the first and then a line at
most each `failedLogMs`, saying how many failed since the line before, and the daemon gives its
session up for them only as the process says (`Failures.givesUp`), which never does. -/
def restart (now : Nat) : IO (Option Nat) := do
  let P := Linger.Session.process
  let m ← missing.get
  if m.writers.isEmpty then
    return none
  let some rt ← current.get | return none
  if now < m.due then
    return some m.due
  let mut workers := rt.workers
  let mut still : List Linger.Session.Loop.Writer := []
  let mut failures : List (Linger.Session.Loop.Writer × IO.Error) := []
  for w in m.writers do
    match ← (Worker.start s!"the daemon's {whose w} thread").toBaseIO with
    | .ok worker =>
      workers := workers ++ [(w, worker)]
    | .error err =>
      still := still ++ [w]
      failures := failures ++ [(w, err)]
  current.set (some { rt with workers })
  if m.writers.contains .log && !still.contains .log then
    discard <| call (.write .log) (drain rt.log)
  for w in m.writers do
    unless still.contains w do
      say (.text s!"linger: the daemon's {whose w} thread runs after {startsText m.count}")
  if still.isEmpty then
    missing.set {}
    return none
  if Linger.Session.Failures.givesUp P m.since now then
    throw (IO.userError s!"the daemon's threads could not start for {now - m.since} ms")
  let untold := m.untold + 1
  let tell := Linger.Session.Failures.tells P m.told now
  if tell then
    let more := if untold == 1 then "" else s!" ({untold} failed since the line before)"
    for (w, err) in failures do
      say (.text s!"{missingLine w err}{more}")
  let waits := P.restartAfter (some m.waits)
  missing.set
      { m with
        writers := still, due := now + waits, waits, count := m.count + 1,
        told := if tell then some now else m.told, untold := if tell then 0 else untold }
  return some (now + waits)

/-- Stop this image's writers as its daemon ends: wait until its log holds every line its loop
offered it, however long the log takes, as the session's process says of the end of a daemon's image
(`Process.fenceDecides`, `Disk.Fence.exit`): the log's thread makes its calls in the order handed,
so that one handed now, which writes what lines are held, is over once each line is written, and
where that thread could not start, the lines that waited for it are written here; every other write
is over by then, which giving the name up waited for. Then let each writer end, and wait for the
threads of those at rest, which end at once. Whether every thread ended: one whose call is not over,
as a refresh a disk holds up or a look a stopped process does, ends with the process, which then
exits without it. From then on the daemon's log takes each line at once. Nothing but the log holds
it up: a session is over, and its name free, before its daemon stops its writers. -/
def stop : IO Bool := do
  let some rt ← current.get | return true
  let last ← call (.write .log) (drain rt.log)
  let over : IO Bool := do
    let lines : Linger.Session.Disk.Stands := if ← IO.hasFinished last then .landed else .running
    let stands : Linger.Session.Disk.Kind → Linger.Session.Disk.Stands := fun
      | .log => lines
      | _ => .landed
    return (Linger.Session.process.fenceDecides .exit stands).isSome
  unless ← over do
    discard <| IO.wait last
  current.set none
  missing.set {}
  let mut ended := true
  for (_, w) in rt.workers do
    let resting ←
      w.held.atomically do
          modify fun held => { held with done := true }
          let now ← get
          return !now.busy && now.jobs.isEmpty
    w.wake.notifyAll
    if resting then
      discard <| IO.wait w.thread
    ended := ended && resting
  return ended

end Writers

/-- Writes a diagnostic line to the daemon's log, its standard error, raising nothing: a write
failure must not turn recovery into session loss. Once the daemon's loop has begun, the line goes
to the log's thread, which a log that takes no more holds up in place of the loop (`Writers.say`).
-/
def report (message : String) : IO Unit := Writers.say (.text message)

/-- `report` the line `before`, the name that leads to the session ID `id`, which the log's thread
reads in the names directory once the loop has begun (`Names.said`), and `after`. -/
def reportNamed (id before after : String) : IO Unit := Writers.say (.named id before after)

end Linger.Session.Shell.Daemon
