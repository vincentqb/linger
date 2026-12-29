module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Process
import Os.WorldCode
import Linger.Session.WorldCode.Names
import Std.Sync.Mutex

public section

namespace Linger.Session.Shell.Daemon

open Os.Shell

def within (ms step : Nat) (done : IO Bool) : IO Bool := do
  let deadline := (← monotonicMs) + ms
  repeat
    if ← done then
      return true
    unless ← nap deadline step do
      break
  done

namespace Writers

inductive Line where
  | text (s : String)
  | named (id before after : String)

def Line.size : Line → Nat
  | .text s => s.utf8ByteSize
  | .named id before after => before.utf8ByteSize + id.utf8ByteSize + after.utf8ByteSize

def Line.render : Line → IO String
  | .text s => pure s
  | .named id before after => return before ++ (← Names.said id) ++ after

def droppedLine (n : Nat) : String :=
  s!"linger: {if n == 1 then "1 line" else s!"{n} lines"} dropped here, as the log took no more"

private def writeLine (line : String) : IO Unit := do
  try
    IO.eprintln line
  catch _ =>
    pure ()

private structure Held where
  jobs : List (BaseIO (BaseIO Unit)) := []
  busy : Bool := false
  done : Bool := false

private structure Worker where
  held : Std.Mutex Held
  wake : Std.Condvar
  thread : Task (Except IO.Error Unit)

private initialize ends : IO.Ref (Option (UInt32 × UInt32)) ←
  IO.mkRef none

def hang : IO Unit := do
  let (heard, rung) ← socketPair
  setNonblock heard
  setNonblock rung
  ends.set (some (heard, rung))

def bell : IO UInt32 := do
  return (← ends.get).elim closedFd (·.1)

def hear : IO Unit := do
  discard <| (read (← bell) 4096).toBaseIO

private def ring : BaseIO Unit := do
  if let some (_, rung)← ends.get then
    discard <| (write rung (ByteArray.mk #[0]) 0).toBaseIO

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
      held.atomically (modify fun now => { now with busy := false })
      tell
      ring
  return { held, wake, thread := ← Os.Shell.dedicated what loop }

private def Worker.hand (w : Worker) (job : BaseIO (BaseIO Unit)) : IO Unit := do
  w.held.atomically (modify fun held => { held with jobs := held.jobs ++ [job] })
  w.wake.notifyAll

private structure Log where
  lines : Linger.Session.Loop.Lines Line := {}
  draining : Bool := false

private structure Runtime where
  workers : List (Linger.Session.Loop.Writer × Worker)
  log : Std.Mutex Log
  looping : IO.Ref Bool
  looking : IO.Ref (Option (Task (Except IO.Error (Option (UInt32 × List String × String)))))

private initialize current : IO.Ref (Option Runtime) ←
  IO.mkRef none

def waitOf (c : Linger.Session.Loop.Call) : Nat :=
  match Linger.Session.process.awaits c with
  | .upTo ms => ms
  | .never => 0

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

private def threaded (rt : Runtime) (c : Linger.Session.Loop.Call) : Bool :=
  ((Linger.Session.process.callOn c).bind (List.lookup · rt.workers)).isSome

private def offer (rt : Runtime) (l : Line) : IO Unit := do
  let idle ←
    rt.log.atomically do
        let now ← get
        set
            { now with
              lines := Linger.Session.process.offer Line.size now.lines l, draining := true }
        return !now.draining
  if idle && ((← current.get).any (threaded · (.write .log))) then
    discard <| call (.write .log) (drain rt.log)

private def say (l : Line) : IO Unit := do
  if let some rt← current.get then
    if ← rt.looping.get then
      offer rt l
      return
  writeLine (← l.render)

def beginLoop : IO Unit := do
  if let some rt← current.get then
    rt.looping.set true

def logBusy : IO Bool := do
  let some rt ← current.get | return false
  rt.log.atomically do
      return (← get).draining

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

def look (fd : UInt32) : IO (Option (UInt32 × List String × String)) := lookBy (foreground fd)

private def discardAll (fd : UInt32) : IO Unit := do
  try
    repeat
      let some _ ← read fd 4096 | break
  finally
    close fd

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

def unprobed : String := "cannot be run now: the daemon has no thread to run it on"

def probe (exe : String) (args : Array String) :
    IO (Task (Except IO.Error (Except String ByteArray))) := do
  if (← current.get).any (!threaded · .probe) then
    ring
    return .pure (.ok (.error unprobed))
  call .probe (probeRun exe args)

private def whose : Linger.Session.Loop.Writer → String
  | .disk => "disk"
  | .log => "log"
  | .look => "look"
  | .probe => "probe"

private structure Missing where
  writers : List Linger.Session.Loop.Writer := []
  due : Nat := 0
  waits : Nat := 0
  since : Nat := 0
  told : Option Nat := none
  untold : Nat := 0
  count : Nat := 0
  deriving Inhabited

private initialize missing : IO.Ref Missing ←
  IO.mkRef {}

def without : Linger.Session.Loop.Writer → String
  | .log => "the lines of the daemon's log wait for it, and its loop tries again"
  | .probe => "the daemon refuses an upgrade meanwhile, and its loop tries again"
  | _ => "the daemon's loop makes its calls itself and tries again"

private def missingLine (w : Linger.Session.Loop.Writer) (err : IO.Error) : String :=
  s!"linger: {err}, so {without w}"

private def startsText (n : Nat) : String :=
  if n == 1 then "1 failed start" else s!"{n} failed starts"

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

def report (message : String) : IO Unit := Writers.say (.text message)

def reportNamed (id before after : String) : IO Unit := Writers.say (.named id before after)

end Linger.Session.Shell.Daemon
