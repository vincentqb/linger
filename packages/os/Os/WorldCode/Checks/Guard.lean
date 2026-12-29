module

import Os.WorldCode

public section

namespace Os.Checks

def hangMs : Nat := 60000

def hung (what : String) : IO.Error :=
  IO.userError s!"hang guard expired: {what}, not within {hangMs} ms"

def awaitSome {α β : Type} (what : α → String) (look : IO α) (pick : α → Option β) : IO β := do
  let deadline := (← Os.Shell.monotonicMs) + hangMs
  let mut seen ← look
  repeat
    if let some value := pick seen then
      return value
    let more ← Os.Shell.nap deadline 10
    seen ← look
    if !more && (pick seen).isNone then
      throw (hung (what seen))
  throw (hung (what seen))

def await (what : String) (p : IO Bool) : IO Unit :=
  awaitSome (fun _ => what) p fun held => if held then some () else none

def settle (what : String) (p : IO Bool) : IO Bool := do
  match ← (await what p).toBaseIO with
  | .ok () =>
    return true
  | .error note =>
    IO.eprintln note
    return false

def watched {α : Type} (what : String) (wake : IO Unit) (wait : IO α) : IO α := do
  let returned ← IO.mkRef false
  let watchdog ←
    IO.asTask
        (do
          try
            await what returned.get
          catch note =>
            wake
            throw note)
        Task.Priority.dedicated
  let value ←
    try
      wait
    finally
      returned.set true
  IO.ofExcept (← IO.wait watchdog)
  return value

def envWith (extra : Array String) : IO (Array ByteArray) := do
  let nameOf (entry : List UInt8) : List UInt8 := entry.takeWhile (· != 61)
  let mut entries := (← Os.Shell.environ).toList.map (·.data.toList)
  for word in extra do
    let entry := word.toUTF8.data.toList
    entries := entries.filter (nameOf · != nameOf entry)
    if entry.contains 61 then
      entries := entries ++ [entry]
  return (entries.map List.toByteArray).toArray

structure Ran where
  exitCode : UInt32
  stdout : ByteArray
  stderr : ByteArray

def run (what : String) (args : IO.Process.SpawnArgs) (input : ByteArray := .empty) : IO Ran := do
  let child ←
    IO.Process.spawn
        { args with
          stdin := .piped, stdout := .piped, stderr := .piped, setsid := true }
  let (stdin, child) ← child.takeStdin
  let writing ←
    IO.asTask
        (do
          try
            stdin.write input
            stdin.flush
          catch _ =>
            pure ())
        Task.Priority.dedicated
  let stdout ← IO.asTask child.stdout.readBinToEnd Task.Priority.dedicated
  let stderr ← IO.asTask child.stderr.readBinToEnd Task.Priority.dedicated
  let done : IO Bool := do
    return (← child.tryWait).isSome && (← IO.hasFinished writing) && (← IO.hasFinished stdout) &&
        (← IO.hasFinished stderr)
  if let .error note := ← (await what done).toBaseIO then
    discard <| (Os.Shell.signalGroup child.pid 9).toBaseIO
    discard <|
        settle s!"{what}: the process, killed, to be reaped" do
          return (← child.tryWait).isSome
    throw note
  let exitCode ← child.wait
  let out ← IO.ofExcept (← IO.wait stdout)
  let err ← IO.ofExcept (← IO.wait stderr)
  return { exitCode, stdout := out, stderr := err }

end Os.Checks
