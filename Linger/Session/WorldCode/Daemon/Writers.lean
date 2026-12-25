module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Process
import Os.WorldCode
import Linger.Os.CoreCode.Env
import Linger.Session.WorldCode.Paths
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
process; and an upgrade's probes, which run the binary it names. The loop waits for a call only as
the process says (`Process.awaits`, `waitOf`): for a write, only before an upgrade's exec, and that
long at most; for a refresh and a name, never; for a look, `Loop.lookMs`, and for a probe, its
answer and then its kill's end.

While the loop runs, and once it has run, the loop hands each line of its log to the log's thread
through a queue of at most `Process.logCap` bytes (`Process.offer`, `Process.take`), so that a log
that takes no more holds up nothing and fills no memory: a line that does not fit is dropped, and
the log tells how many were dropped where (`log_lines_told`). Before the loop starts a line is
written at once, as a start reports what the command that waits for it reads (`report`). The image's
process ends only once its log holds every line its loop offered, however long the log takes
(`stop`), so that no line is lost with it.

A thread that cannot start, as on a host at its limit of processes, is absent: the loop makes its
calls itself, as it does before its image starts its threads and once it stopped them, and its
log tells it at once (`start`). The loop tries again to start it at a deadline of its poll, never
after a nap, as long after each try that failed as the session's process says
(`Process.restartAfter`), as long as it naps after a failed round (`Failures.nap`), so that a host
that stays at its limit costs it a try a second; its log tells the tries that failed as it tells
failed rounds (`Failures.tells`), and the thread that starts once it could not, and the daemon
gives its session up for them only as the process says (`Failures.givesUp`), which never does
(`restart`).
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

/-- Start a writer on a thread of its own, `what` naming it (`Os.Shell.dedicated`), which throws
when no thread can start. -/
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
held for its log's thread, whether its loop has begun, and the look and the probe its loop handed
off whose end it has yet to hear. -/
private structure Runtime where
  /-- The writers that started, each with what it is. -/
  workers : List (Linger.Session.Loop.Writer × Worker)
  /-- The lines held for the log's thread. -/
  log : Std.Mutex Log
  /-- Whether the daemon's loop has begun (`beginLoop`). -/
  looping : IO.Ref Bool
  /-- The look the loop handed off whose end it has yet to hear (`look`). -/
  looking : IO.Ref (Option (Task (Except IO.Error (Option (UInt32 × List String × String)))))
  /-- The probe the loop handed off whose end it has yet to hear (`probe`). -/
  probing : IO.Ref (Option (Task (Except IO.Error (Except String ByteArray))))

/-- The writers this image started, `none` before it started them and once it stopped them. -/
private initialize current : IO.Ref (Option Runtime) ←
  IO.mkRef none

/-- How long a daemon's loop waits for the call `c` it handed off, as the session's process says
(`Process.awaits`): its milliseconds, of a write before an upgrade's exec alone, and else none. -/
def waitOf (c : Linger.Session.Loop.Call) : Nat :=
  match Linger.Session.process.awaits c with
  | .upTo ms => ms
  | .upgrade ms => ms
  | .never => 0

/-- Hand `job`, the call `c`, to the writer the session's process hands it to (`Process.callOn`),
after the calls handed to it before: the task of its end, which the loop looks at, or waits for no
longer than the process says (`waitOf`). With no such writer, before the image started its writers,
once it stopped them, or while one could not start, until a try to start it again succeeds
(`restart`), the loop makes the call itself, and the task has ended. -/
def call {α : Type} (c : Linger.Session.Loop.Call) (job : IO α) : IO (Task (Except IO.Error α)) :=
  do
  let some rt ← current.get | return .pure (← job.toBaseIO)
  let some w :=
    (Linger.Session.process.callOn c).bind
      (List.lookup · rt.workers) | return .pure (← job.toBaseIO)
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

/-- Offer the line `l` to the log's thread, as the session's process offers it (`Process.offer`):
it joins the lines held when it fits beside them within `Process.logCap` bytes, and is dropped
otherwise, which the log tells; the log's thread writes them as it can (`drain`). -/
private def offer (rt : Runtime) (l : Line) : IO Unit := do
  let idle ←
    rt.log.atomically do
        let now ← get
        set
            { now with
              lines := Linger.Session.process.offer Line.size now.lines l, draining := true }
        return !now.draining
  if idle then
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

/-- Whether the log's thread holds lines it has yet to write, or is writing them: a write of the
log in flight, which an upgrade's exec waits for (`Disk.waitsFor`). -/
def logBusy : IO Bool := do
  let some rt ← current.get | return false
  rt.log.atomically do
      return (← get).draining

/-- The foreground of the terminal `fd`, its pid, words and directory (`Os.Shell.foreground`), as
the look's thread reads it (`Process.callOn`), waiting `Loop.lookMs` at most (`waitOf`), asking
every millisecond: `none` for a look that failed or did not end in time, which stays in flight,
and the next look waits for it in place of starting another. -/
def look (fd : UInt32) : IO (Option (UInt32 × List String × String)) := do
  let some rt ← current.get |
    try
      foreground fd
    catch _ =>
      pure none
  let task ←
    match ← rt.looking.get with
    | some task =>
      pure task
    | none =>
      call .look (foreground fd)
  rt.looking.set (some task)
  unless ← within (waitOf .look) 1 (IO.hasFinished task) do
    return none
  rt.looking.set none
  match ← IO.wait task with
  | .ok seen =>
    return seen
  | .error _ =>
    return none

/-- Read the pipe end `fd` to its end, keeping nothing, and then close it: a probe's standard error,
which no write fills while this reads it. -/
private def discardAll (fd : UInt32) : IO Unit := do
  try
    repeat
      let some _ ← read fd 4096 | break
  finally
    close fd

/-- The bytes the binary at `exe`, run with `args` and no input, printed, which the process's
readers read (`Upgrade.readFormats`, `Upgrade.readTakes`), when it ended with status 0 and its
output ended within the process's `probeMs`, the hang bound (`patient`), since a loaded host slows a
probe's answer and never changes it, or why it gave no answer: it cannot be run, it printed more
than an answer holds (`Upgrade.answerCap`), it did not answer in time, or it failed. The binary runs
in a session and process group of its own, on pipes whose ends the daemon keeps
(`Os.Shell.trySpawnPiped`), never through Lean's runtime, which reaps a program it starts in the
background and takes the daemon's SIGCHLD from its signal pipe while it runs one; its input ends at
once, and what it writes to its errors is read and dropped on a thread of its own, so that no write
waits on a full pipe. The daemon reaps it only once it has answered, so that its pid stays its
group's id: its answer ends when it has ended and its group has closed its output, which a child it
left in the background holds open as long as it runs. The daemon reads that output a read at a time
of what the cap leaves room for and a byte more (`Upgrade.room`), and holds no more of it than the
cap (`Upgrade.gather_size`). As soon as a probe's output passes the cap, or once `probeMs` has
passed and it has not answered, the probe is killed with its group, SIGKILL, and reaped within
`probeMs` more (`within`), so that a probe's thread waits for none longer: a process that left the
probe's group is not reached, and the probe's output and errors are read until that process closes
them or the output passes the cap, which the daemon no longer waits for. A probe whose output or
errors no thread can start to read (`Os.Shell.dedicated`) is killed and reaped so, and gives no
answer. -/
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

/-- Probe the binary at `exe` with `args` on the probe's thread (`Process.callOn`), waiting at most
`waitOf .probe`, its answer's `probeMs` and its kill's (`probeRun`), every 10 ms: its answer, or
why it gave none. One that has not ended in time stays in flight, and while it does, no other
probe starts. -/
def probe (exe : String) (args : Array String) : IO (Except String ByteArray) := do
  let some rt ← current.get | probeRun exe args
  if let some task := ← rt.probing.get then
    unless ← IO.hasFinished task do
      return .error "cannot be asked while the probe of an earlier upgrade runs"
    rt.probing.set none
  let task ← call .probe (probeRun exe args)
  rt.probing.set (some task)
  unless ← within (waitOf .probe) 10 (IO.hasFinished task) do
    return .error s!"did not answer within {waitOf .probe} ms"
  rt.probing.set none
  match ← IO.wait task with
  | .ok answer =>
    return answer
  | .error err =>
    return .error s!"cannot be run: {err}"

/-- Write `bytes` as the handoff of the session `id` at the path it derives (`Paths.handoffPath`),
on the disk's thread (`Process.callOn`): the task of the path it wrote, or of why it failed. -/
def handoff (id : String) (bytes : ByteArray) : IO (Task (Except IO.Error String)) :=
  call (.write .handoff) do
    let path ← Paths.handoffPath id
    Os.Shell.writeFile Linger.Os.Env.fileMode path bytes
    pure path

/-- Remove the handoff that `write` writes (`handoff`), on the disk's thread, which makes its calls
in the order handed, so that the write is over by then, whenever this was asked: the task of the
removal's end. A write that failed left none, and a removal that fails is ignored. -/
def remove (write : Task (Except IO.Error String)) : IO (Task (Except IO.Error Unit)) :=
  call (.write .handoff) do
    if let .ok path← IO.wait write then
      discard <| (IO.FS.removeFile path).toBaseIO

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

/-- The line a daemon's log says of a writer's thread that could not start, of `err`: the loop
makes its calls itself, and tries again to start it (`restart`). -/
private def missingLine (err : IO.Error) : String :=
  s!"linger: {err}, so the daemon's loop makes its calls itself and tries again"

/-- A count of the tries to start a writer's thread that failed, as a line of the log says it. -/
private def startsText (n : Nat) : String :=
  if n == 1 then "1 failed start" else s!"{n} failed starts"

/-- Start this image's writers, the session's process's (`Process.writers`), each on a thread of
its own, before the daemon's first round, once: one that cannot start is absent, the loop makes
its calls itself, which the log says at once, and the loop tries again to start it as long after
this first try as the session's process says (`Process.restartAfter`, `restart`). -/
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
      writeLine (missingLine err)
  current.set
      (some
        { workers, log := ← Std.Mutex.new {}, looping := ← IO.mkRef false,
          looking := ← IO.mkRef none, probing := ← IO.mkRef none })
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
log says. While one cannot, the loop makes its calls itself and tries again as long after this
try as the session's process says, of how long it let pass before it (`Process.restartAfter`), as
long as it naps after a failed round (`Failures.nap`); the log tells the tries that failed as it
tells failed rounds (`Failures.tells`), the first and then a line at most each `failedLogMs`,
saying how many failed since the line before, and the daemon gives its session up for them only
as the process says (`Failures.givesUp`), which never does. -/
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
  let mut failures : List IO.Error := []
  for w in m.writers do
    match ← (Worker.start s!"the daemon's {whose w} thread").toBaseIO with
    | .ok worker =>
      workers := workers ++ [(w, worker)]
    | .error err =>
      still := still ++ [w]
      failures := failures ++ [err]
  current.set (some { rt with workers })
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
    for err in failures do
      say (.text s!"{missingLine err}{more}")
  let waits := P.restartAfter (some m.waits)
  missing.set
      { m with
        writers := still, due := now + waits, waits, count := m.count + 1,
        told := if tell then some now else m.told, untold := if tell then 0 else untold }
  return some (now + waits)

/-- Stop this image's writers as its daemon ends: wait until its log holds every line its loop
offered it, however long the log takes, as the session's process says of the end of a daemon's
process (`Process.fenceDecides`, `Disk.Fence.exit`): the log's thread makes its calls in the order
handed, so that one handed now is over once it wrote each line. Then let each writer end, and wait
for the threads of those at rest, which end at once. Whether every thread ended: one whose call is
not over, as a refresh a disk holds up or a look a stopped process does, ends with the process,
which then exits without it. From then on the daemon's log takes each line at once. -/
def stop : IO Bool := do
  let some rt ← current.get | return true
  let last ← call (.write .log) (pure ())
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
The takeover's daemon reports through it too. -/
def report (message : String) : IO Unit := Writers.say (.text message)

/-- `report` the line `before`, the name that leads to the session ID `id`, which the log's thread
reads in the names directory once the loop has begun (`Names.said`), and `after`. -/
def reportNamed (id before after : String) : IO Unit := Writers.say (.named id before after)

end Linger.Session.Shell.Daemon
