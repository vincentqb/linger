module

import Os.WorldCode

public section

/-! # The hang guard of the checks of world claims

Load changes latency, never results, for the checks of world claims as for the suites: a check
waits for the event it observes, a file a program writes, a report the system gives, a process
that ends, under the hang guard alone (`Os.Checks.hangMs`), which only a hang outlasts, and a
guard that expires ends what the check waits for and fails it with the guard's note
(`Os.Checks.hung`), which no wrong result's failure reads as: it kills the group of a process the
check runs (`Os.Checks.run`), tells a task to stop, and wakes a wait with no bound that is itself
what a claim says (`Os.Checks.watched`). A window in which something must not happen stays only
where load can only make it miss. The os package's checks and linger's wait under this guard, and
so do linger's suites and the shim's smoke tests, since the packages cannot import linger's
verifier but it can import them (`Verify.Harness.hangMs`); they start a program with the
environment of their own the same way (`envWith`). No program module imports this one. -/

namespace Os.Checks

/-- The hang guard: the ceiling of every wait of a check of a world claim, a suite or a smoke test
for the event it observes, which a loaded host makes slower but that comes. A wait returns as soon
as its event comes, so the guard bounds only a failure, and only a hang outlasts it: 60 s. -/
def hangMs : Nat := 60000

/-- The failure of a check whose wait for `what` outlasted the hang guard, `hang guard expired:
WHAT, not within N ms`, as the suites' harness says it. -/
def hung (what : String) : IO.Error :=
  IO.userError s!"hang guard expired: {what}, not within {hangMs} ms"

/-- Wait for an event under the hang guard alone: look with `look` every 10 ms until `pick` takes
a value from what it sees, and give that value; a look after the guard's deadline still counts.
Once the guard has expired, fail with its note for the wait for `what` of the last sight
(`hung`). -/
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

/-- Wait until `p` holds, under the hang guard alone (`awaitSome`), failing with the guard's note
for the wait for `what`. -/
def await (what : String) (p : IO Bool) : IO Unit :=
  awaitSome (fun _ => what) p fun held => if held then some () else none

/-- Wait until `p` holds, under the hang guard, in a check's cleanup, which must not hide the
check's own verdict: whether it came to hold, and once the guard has expired, its note on standard
error and `false`. -/
def settle (what : String) (p : IO Bool) : IO Bool := do
  match ← (await what p).toBaseIO with
  | .ok () =>
    return true
  | .error note =>
    IO.eprintln note
    return false

/-- Run `wait`, a wait with no bound that is itself what a claim says, under a watchdog: what
`wait` gives once it returns, or, once the hang guard has expired, `wake`, which makes `wait`
return, and the guard's note for the wait for `what`. -/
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

/-- This process's environment, each entry as its exec gave it (`Os.Shell.environ`), with `extra`
over it, as a check, a suite or a smoke test gives a program it starts (`Os.Shell.spawnPty`'s
`env`): each entry of `extra`, in its order, takes the place of every entry of its variable, its
bytes before its first `=`, and follows the entries kept, unless it holds no `=`, which unsets the
variable alone. -/
def envWith (extra : Array String) : IO (Array ByteArray) := do
  let nameOf (entry : List UInt8) : List UInt8 := entry.takeWhile (· != 61)
  let mut entries := (← Os.Shell.environ).toList.map (·.data.toList)
  for word in extra do
    let entry := word.toUTF8.data.toList
    entries := entries.filter (nameOf · != nameOf entry)
    if entry.contains 61 then
      entries := entries ++ [entry]
  return (entries.map List.toByteArray).toArray

/-- What a process that `run` ran to its end gave: its exit code and the bytes it wrote to its
standard output and its standard error. -/
structure Ran where
  /-- The process's exit code. -/
  exitCode : UInt32
  /-- What it wrote to its standard output. -/
  stdout : ByteArray
  /-- What it wrote to its standard error. -/
  stderr : ByteArray

/-- Run `args` to its end, as `IO.Process.output` does with no bound, under the hang guard alone: in
a session and process group of its own, writing `input` to its standard input and then its end, until
it has ended and its group has closed its standard output and error; and give what it gave. Once the
guard has expired, end what the check waits for, the process's group, with SIGKILL, and fail with
the guard's note for the wait for `what`. Lean's runtime reaps the process once it has ended and
tells its end (`IO.Process.Child.tryWait`); the group's id names no other group while a member of
the group lives, as one does that holds what the check waits for when the guard expires. -/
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
  -- the process ends, and what it left of its group may still hold its input or output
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
