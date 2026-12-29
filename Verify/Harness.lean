module

public import Os.WorldCode
public import Verify.Environment
import Os.CoreCode.Write
import Os.WorldCode.Checks.Guard
public import Linger.Display.CoreCode.Status
public import Linger.Display.CoreCode.Listing
import Linger.Selector.CoreCode.Picker
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
public import Linger.App.CoreSpec.Commands
import Linger.Os.CoreCode.Env
import Linger.Session.CoreSpec
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name
public import ExactJSON.Codec
import ExactJSON.Solution.Read
public import ExactJSON.Solution.Render
public import Terminal.CoreCode.Render
import Std.Sync.Mutex
import Std.Async.System

public section

/-! # Verify.Harness — the shared harness for the pty suites, in Lean

The suites drive the real binary through ptys, so they are `IO` and tested, not
proved. Assertions read the implementation's definitions (`status` parses with
`Linger.Display.Listing.statusOf`), so renaming a status constructor is a compile error.
Ptys, sockets and polling come from `Os.Shell`.

OUTPUT CONTRACT — load-bearing, do not reformat. Every check prints `PASS <name>`,
`FAIL <name>` or, where the platform cannot measure what it claims (`expectMeasured`),
`SKIP <name>`, and each suite ends with `FAILURES: <n>`. `Verify.Runner` requires exit 0,
last line `FAILURES: 0`, no `FAIL` line and exactly the check and skip counts that
`scripts/verify.sh` passes, so a suite that stops checking fails the gate and so does
one that quietly grows — either way it is a reviewable edit.

LOAD CHANGES LATENCY, NEVER RESULTS. A verdict depends on the code under test, not on how
fast the host is: a check waits for the event it checks (`await`), a file that appears, a row
a listing shows, a process that exits, under the hang guard alone (`hangMs`), which only a hang
outlasts; a guard that expires says so, on a line of its own and in the `FAIL` line of each
check that reads its wait (`hung`), which a wrong result's never does. A deadline the program
promises is checked by its outcome where load cannot flip it and by a shape that a regression
would break whatever the load, and what something costs, a claim about time, is the opt-in
performance suite's to report (`Linger.Session.Suites.Perf`). -/

namespace Verify.Harness

open Os.Shell

/-- The detach key, ctrl-\\ — the one byte every suite sends to leave. -/
def detachKey : ByteArray := ByteArray.mk #[0x1C]

/-- The failures this process has recorded. `IO.Ref.modify` is atomic, so the
concurrent check groups of `Linger.App.Suites.Manager` share it. -/
private initialize recorded : IO.Ref Nat ←
  IO.mkRef 0

/-- Record a failure that has no check line of its own, such as a check group
that threw before reaching its checks. -/
def recordFailure : IO Unit := recorded.modify (· + 1)

/-- The failures recorded so far, for a caller that compares before and after. -/
def failureCount : IO Nat := recorded.get

/-- What bears on a thread's checks (`expect`): the waits whose hang guard expired (`hung`) and
the listings that lacked what a check read of them (`misread`), since the thread last began a wait
after a check (`beginWait`). -/
private structure Bearing where
  /-- What each wait whose hang guard expired was for, latest first. -/
  hangs : List String := []
  /-- What each listing that lacked what a check read of it held, latest first, under its key, the
  session and what was read of it: the latest for each key, and at most `misreadsKept` keys. -/
  misreads : List (String × String) := []
  /-- What each step the checks rest on that failed was (`failed`), latest first. -/
  failures : List String := []
  /-- Whether a check has printed since the latest. -/
  checked : Bool := false

/-- What bears on each thread's checks, by the thread's id. -/
private initialize bearings : IO.Ref (List (UInt64 × Bearing)) ←
  IO.mkRef []

/-- What bears on this thread's checks, noting that a check has printed since. A wait's outcome,
or a listing's, may feed several checks, the first of which need not be the one it fails, so what
bears on a check bears on every check until its thread begins another wait (`beginWait`). -/
private def bearing : IO Bearing := do
  let thread ← IO.getTID
  bearings.modifyGet fun all =>
      match all.lookup thread with
      | some b => (b, (thread, { b with checked := true }) :: all.filter (·.1 != thread))
      | none => ({}, all)

/-- Begin a wait on this thread: once a check has printed since what bears on it, what the checks
after this wait read is this wait's, and what came before bears on none of them. -/
private def beginWait : IO Unit := do
  let thread ← IO.getTID
  bearings.modify (·.filter fun (t, b) => t != thread || !b.checked)

/-- Add to what bears on this thread's checks, `add`: once a check has printed since the latest, it
begins a new set of what bears on the checks to come. -/
private def bear (add : Bearing → Bearing) : IO Unit := do
  let thread ← IO.getTID
  bearings.modify fun all =>
      let earlier :=
        match all.lookup thread with
        | some b => if b.checked then {} else b
        | none => {}
      (thread, add earlier) :: all.filter (·.1 != thread)

/-- One check: print its `PASS` or `FAIL` line, recording a failure for `FAIL`. A failed check
says in its `FAIL` line what bears on it, on its thread since the thread last began a wait after a
check (`beginWait`): what each step it rests on that failed was (`failed`), what each wait whose
hang guard expired was for (`hung`), and what each listing that lacked what a check read of it
held (`misread`), oldest first; a check that saw a wrong result after steps that succeeded, waits
that held and listings that had what it read says nothing more. -/
def expect (cond : Bool) (name : String) : IO Unit := do
  let bears ← bearing
  if cond then
    printLine s!"PASS {name}"
  else
    let failures :=
      if bears.failures.isEmpty then ""
      else s!" [failed: {"; ".intercalate bears.failures.reverse}]"
    let hangs :=
      if bears.hangs.isEmpty then ""
      else s!" [hang guard expired: {"; ".intercalate bears.hangs.reverse}]"
    let misreads :=
      if bears.misreads.isEmpty then ""
      else s!" [read: {"; ".intercalate (bears.misreads.reverse.map (·.2))}]"
    printLine s!"FAIL {name}{failures}{hangs}{misreads}"
    recordFailure

/-- One check whose claim rests on a measurement the platform may not offer, as `/proc` on
macOS: where `measured` holds it is `expect`; where not, it prints `SKIP <name>` when the
rest of the check, `cond`, holds, since its claim went unmeasured, and fails when `cond` does
not, so a skip never hides what could be checked. `Verify.Runner` counts `SKIP` lines apart
from `PASS` lines, and `scripts/verify.sh` pins how many each platform skips. -/
def expectMeasured (measured cond : Bool) (name : String) : IO Unit := do
  if measured || !cond then
    expect cond name
  else
    printLine s!"SKIP {name}"

/-- Play a check that bounds how long something takes, which a host under load overruns now and then
and what the check is there to see overruns each time. Each play of `round` is given its number, to
name what it makes, and what to end with: whether it was in time, whether all else held, and what
says the check, `expect` or as it. A play that only its bound failed is played again, five in all
at most. -/
def inTime (round : Nat → (Bool → Bool → (Bool → IO Unit) → IO Unit) → IO Unit) : IO Unit := do
  for play in List.range 5 do
    let late ← IO.mkRef false
    round play fun soon held say =>
        if held && !soon && play < 4 then late.set true else say (held && soon)
    unless ← late.get do
      return

/-- Util-linux's `prlimit`, which sets the limits of a running process on Linux and which macOS
lacks: a check that sets a limit with it measures none where it is not there (`expectMeasured`). -/
def prlimitPath : String := "/usr/bin/prlimit"

/-- The soft and the hard limit of processes (RLIMIT_NPROC) of the running process `pid`, as
`prlimit` reads them, each a count or `unlimited`: none where it read none. -/
def nprocLimits (pid : UInt32) : IO (Option (String × String)) := do
  let out ←
    IO.Process.output
        { cmd := prlimitPath,
          args :=
            #["--pid", toString pid, "--nproc", "--raw", "--noheadings", "--output", "SOFT,HARD"] }
  match (out.stdout.trimAscii.toString.splitOn " ").filter (!·.isEmpty) with
  | [soft, hard] =>
    return some (soft, hard)
  | _ =>
    return none

/-- Give the running process `pid` the soft limit of processes (RLIMIT_NPROC) `soft` under the hard
limit `hard`, through `prlimit`: whether it took. A soft limit of 1, below what the user runs,
leaves the process able to start neither a thread nor a process, as a host at its limit leaves it,
and the soft limit `nprocLimits` read gives it its room back, since its hard limit stays. -/
def setNproc (pid : UInt32) (soft hard : String) : IO Bool := do
  let out ←
    IO.Process.output
        { cmd := prlimitPath, args := #["--pid", toString pid, s!"--nproc={soft}:{hard}"] }
  return out.exitCode == 0

/-- Lower the soft limit of processes (RLIMIT_NPROC) of the running process `pid` to 1, keeping its
hard limit (`setNproc`): the limits it had, once it took, to give back. -/
def lowerNproc (pid : UInt32) : IO (Option (String × String)) := do
  let some (soft, hard) ← nprocLimits pid | return none
  return if ← setNproc pid "1" hard then some (soft, hard) else none

/-- Print the verdict line `FAILURES: <n>` with the recorded count and return the
process code: 0 when nothing failed, otherwise 1. -/
def finish : IO UInt32 := do
  let failures ← failureCount
  printLine s!"FAILURES: {failures}"
  return if failures == 0 then 0 else 1

/-- Substring test (core `String.contains`; an empty needle is contained everywhere). -/
def has (haystack needle : String) : Bool := haystack.contains needle

/-- `text` as a check's line shows it: each character outside printable ASCII, a control and a
bidirectional control among them, as `U+` and its code point in four hex digits or more, so that
the line neither drives nor reorders the terminal it is read on. -/
def escapedText (text : String) : String :=
  String.join <|
    text.toList.map fun c =>
      if 0x20 ≤ c.toNat && c.toNat < 0x7F then c.toString
      else
        let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
        "U+" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

/-- Poll `p` until it holds or `ms` elapses; the result is whether it ever held.

The primitive under `await`, and the window of an assertion that something did **not**
happen, which must keep its fixed settle time: polling for a change that should never arrive
would return early on the very first look and prove nothing. A wait for something to
**appear** is `await`'s, under the hang guard: a fixed sleep, or a short deadline, budgets for
the typical host and fails on a busy one, as `Linger.Session.Suites.Agent`'s `^C` check did
once (2026-09-11, a full verifier run racing a `lake build`) and the manager's and the remote
suite's 15-second waits did at a load near 200 (2026-12). -/
def waitFor (ms : Nat) (p : IO Bool) : IO Bool := do
  beginWait
  let deadline := (← monotonicMs) + ms
  let mut ok ← p
  while !ok && (← monotonicMs) < deadline do
    IO.sleep 50
    ok ← p
  return ok

/-- The hang guard: the ceiling of every wait for an event, a command, or a workload such as
filling a 10,000-row ring, that a loaded host makes slower but that ends. At a load of about
200 (2026-11-11), `capture --history` of a full ring took 3.5 s, six times what it cost when its
budget was set, and at loads from 150 to 240 (2026-12) one start of the suites' binary took up
to 4 s, which a picker's first listing pays three times. A wait returns as soon as its event
comes, so the guard bounds only a failure, and only a hang outlasts it. It is the guard of the
checks of the world claims (`Os.Checks.hangMs`), so one guard bounds every wait of the verifier. -/
def hangMs : Nat := Os.Checks.hangMs

/-- How long a fixture holds what a regression would wait for, so that the regression outlasts
the hang guard of the check that waits for it, which a regression that only slows a check down
could otherwise pass: twice the guard. -/
def outlastMs : Nat := 2 * hangMs

/-- The guard of a one-shot command (`Env.cliEnv`): the longest linger's commands wait for their
daemons (`Linger.App.client`), a hand-over's answer, `upgradeWaitMs`, and then a start's report,
`startWaitMs`, and the further wait for a daemon that took the ticket, `takenWaitMs`, one after
another, and then the hang guard, which only a command that hangs outlasts. -/
def commandMs : Nat :=
  Linger.App.client.upgradeWaitMs + Linger.App.client.startWaitMs + Linger.App.client.takenWaitMs +
    hangMs

/-- Say that the hang guard of a wait for `what` expired after `ms`: on a line of its own, which
no check's line begins as, and in each `FAIL` line this thread prints until it begins another
wait after a check (`expect`, `beginWait`), so that a check that failed because something never
happened reads apart from one that saw a wrong result. A guard that expires after a check has
printed begins a new set of the guards that bear on the checks to come. -/
def hung (what : String) (ms : Nat := hangMs) : IO Unit := do
  let note := s!"{what}, not within {ms} ms"
  bear fun bears => { bears with hangs := note :: bears.hangs }
  printLine s!"hang guard expired: {note}"

/-- Say that a step the checks after it rest on failed, as `what` says: on a line of its own, which
no check's line begins as, and in each `FAIL` line this thread prints until it begins another wait
after a check (`expect`, `beginWait`), as `hung` says a hang; and record a failure
(`recordFailure`), since a check after it may pass without what the step was for. -/
def failed (what : String) : IO Unit := do
  bear fun bears => { bears with failures := what :: bears.failures }
  printLine s!"step failed: {what}"
  recordFailure

/-- Wait for an event, `p`, under the hang guard alone: poll it until it holds, or until `ms`
have passed, a hang, which `hung` reports as the wait for `what`. The result is whether it
held. -/
def await (what : String) (p : IO Bool) (ms : Nat := hangMs) : IO Bool := do
  let ok ← waitFor ms p
  unless ok do
    hung what ms
  return ok

/-- Run `act`, a wait that gives up at the absolute deadline, in monotonic ms, it is passed, under
the hang guard: its result, or `none` when it threw, a throw at or after the guard's deadline
reported as a hang of the wait for `what` (`hung`), apart from one that came before it. -/
def awaitBy {α : Type} (what : String) (act : Nat → IO α) (ms : Nat := hangMs) : IO (Option α) := do
  beginWait
  let deadline := (← monotonicMs) + ms
  try
    return some (← act deadline)
  catch _ =>
    if (← monotonicMs) ≥ deadline then
      hung what ms
    return none

/-- Whether `p` held within `ms`: it looks at once, then after a millisecond and after twice as long
each time, up to 50 ms, so that what comes soon is seen soon after. It begins no wait of its
thread's (`beginWait`), which its caller does where the checks after it read what it waited for. -/
private def pollSoon (ms : Nat) (p : IO Bool) : IO Bool := do
  let deadline := (← monotonicMs) + ms
  let mut ok ← p
  let mut pause : UInt32 := 1
  while !ok && (← monotonicMs) < deadline do
    IO.sleep pause
    pause := min 50 (2 * pause)
    ok ← p
  return ok

/-- Return once every process this one forked before the call has run its program or ended
(`retireSentinel`, `retiredFree`), under the hang guard: until then such a process holds a copy of
every descriptor this one had open, whichever check opened it, so a lock a check let go is still
held, a program it wrote is still open to write, which no system runs (`Text file busy`), and a
socket it closed still listens, and linger, which looks once, finds it so. A check calls it once it
has closed a descriptor whose being open linger can observe and before it lets linger look,
through `closeEverywhere`, `writeProgram` or the release of a name's locks (`nameHold`); it begins
no wait of its thread's (`beginWait`), and a descriptor a starting process keeps past its exec is
`launch`'s matter. -/
def settle : IO Unit := do
  let some upTo ← retireSentinel | return
  unless ← pollSoon hangMs (retiredFree upTo) do
    hung "each process forked before a descriptor was closed to run its program or end"

/-- Close `fd`, a descriptor whose being open linger can observe, a lock's (`holdLock`), a
listener's, a connection's or a FIFO's end, and return once no process holds a copy of it
(`settle`): what a check does before it lets linger look at what the descriptor held. -/
def closeEverywhere (fd : UInt32) : IO Unit := do
  close fd
  settle

/-- Take the lock of the file at `path`, made with the mode `mode` if missing, for a check to hold
as a process of linger's or an offline reader holds it (`Os.Shell.flock`): the descriptor that
holds it, which the check lets go with `closeEverywhere`, never with `close` alone, or `-1` when a
process holds it. A check that only asks whether one is held keeps none (`lockFree`). -/
def holdLock (mode : UInt32) (path : String) : IO Int64 := flock mode path

/-- Whether no process holds the lock of the file at `path` (`Os.Shell.lockHeld`): a shared attempt
that waits for nothing and makes no file, whose lock, once taken, this process unlocks before its
descriptor closes, which lets it go in a process forked meanwhile as well, where the close alone
would leave it held there until that process's exec, for linger to find. Between the attempt and
the unlock, two system calls of one thread, the lock is held, shared; a path that names nothing is
free. -/
def lockFree (path : String) : IO Bool := return !(← lockHeld path)

/-- Write `text` to the file at `path`, a program a check or linger then runs, give it the mode
`mode`, and return once no process holds it open to write (`settle`): a system refuses to run a
file that is open to write (`Text file busy`), as this one is, until its exec, in a process forked
while this wrote it. -/
def writeProgram (path : System.FilePath) (text : String) (mode : UInt32 := 0o755) : IO Unit := do
  IO.FS.writeFile path text
  chmod path.toString mode
  settle

/-- Wait for a spawned process without letting a regression hang the suite, so that a command
that ends soon is reaped soon after (`pollSoon`). -/
def waitProcess {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) :
    IO (Option UInt32) := do
  beginWait
  let code ← IO.mkRef none
  discard <|
      pollSoon ms do
        code.set (← child.tryWait)
        return (← code.get).isSome
  code.get

/-- Reap `child` whatever state it is in: wait up to `ms` for it to exit, then send it SIGKILL and
wait up to `grace`, and then once more, so a signalled child is reaped rather than left a zombie.
Each signal goes through `signalChild`, which sends it only while `child` is this process's child
and not reaped: a child that an earlier wait already reaped, which makes `tryWait` raise ECHILD
and counts as finished, never has its pid signalled, since it may belong to another process. -/
def reapOrKill {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat)
    (grace : Nat := 1000) : IO Unit := do
  let finished (budget : Nat) : IO Bool := do
    try
      return (← waitProcess child budget).isSome
    catch
    | .noSuchThing .. =>
      return true
    | err =>
      throw err
  if ← finished ms then
    return
  discard <| signalChild child.pid 9
  if ← finished grace then
    return
  discard <| signalChild child.pid 9
  discard (finished grace)

/-- `waitProcess`, retiring a child still running at the deadline with `reapOrKill`;
`none` means it was still running then, though it may exit before a signal is sent. -/
def waitOrKill {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) :
    IO (Option UInt32) := do
  let code ← waitProcess child ms
  if code.isNone then
    reapOrKill child 0
  return code

/-- `waitOrKill` of a process a check waits to end, under the hang guard: its exit status, or
none, reported as the wait for `what` (`hung`), for one that runs on, which is killed. -/
def awaitProcess {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (what : String)
    (ms : Nat := hangMs) : IO (Option UInt32) := do
  let code ← waitOrKill child ms
  if code.isNone then
    hung what ms
  return code

/-- Whether `path` is the directory `dir` or a path below it. -/
def below (dir path : String) : Bool := path == dir || path.startsWith (dir ++ "/")

/-- The variables the harness sets, for each program a suite starts, to a directory of the suite's
own: its home (`homeVariables`), its runtime and tmux directories (`processSettings`,
`Env.fallbackEnv`, `Env.sourceEnv`) and its state directory (`Env.procEnv`). -/
def settings : List String := ["HOME", "XDG_RUNTIME_DIR", "TMUX_TMPDIR", "LINGER_DIR"]

/-- Whether an environment, its entries each ended by a NUL, as `/proc/<pid>/environ` holds them,
sets one of `settings` to one of `dirs` or a path below it (`below`). -/
def setsIn (dirs : List String) (entries : ByteArray) : Bool :=
  (entries.toList.splitOn 0).any fun entry =>
    match (String.fromUTF8? (ByteArray.mk entry.toArray)).map (·.splitOn "=") with
    | some (key :: value) => settings.contains key && dirs.any (below · ("=".intercalate value))
    | _ => false

/-- The environment of the process `pid`, its entries each ended by a NUL: `/proc/<pid>/environ`
where the host tells it there, as Linux does, and elsewhere, as on macOS, the words `ps -E` prints
after its command, of which a value with a blank in it makes two, as none of a suite's directories
has. Empty where neither tells it, as of another user's process or one that has ended. -/
def environOf (pid : UInt32) : IO ByteArray := do
  try
    if ← procfs then
      return ← IO.FS.readBinFile s!"/proc/{pid}/environ"
    let out ←
      IO.Process.output
          { cmd := "ps", args := #["-E", "-ww", "-o", "command=", "-p", toString pid] }
    if out.exitCode != 0 then
      return .empty
    let words := (out.stdout.split Char.isWhitespace).toStringList.filter (· != "")
    return (String.join (words.map (· ++ "\x00"))).toUTF8
  catch _ =>
    return .empty

/-- Whether the process `pid` is one a suite whose directories are `dirs` started: whether its
environment (`environOf`) sets one of `settings` to one of them or a path below one (`setsIn`), as
the harness gives every program a suite starts (`onAllowlist`, `Env.procEnv`, `Env.homeEnv`). A
person's own process sets none of them so, whatever its command line or directory names. The
judgement of a pin a check signals a process it did not start through (`Os.Shell.pin`). -/
def ownIn (dirs : List String) (pid : UInt32) : IO Bool := do
  return setsIn dirs (← environOf pid)

/-- What the kernel tells of a process (`procOf`). -/
structure Proc where
  /-- The letter of its state: `T` while a signal has it stopped, and `Z` once it has ended and
  waits to be reaped. -/
  state : Char
  /-- The process that reaps it, its parent. -/
  parent : Nat
  /-- Its process group. -/
  group : Nat

/-- What the kernel tells of the process `pid`: what `/proc/<pid>/stat` holds where the host tells
it there, as Linux does, and elsewhere, as on macOS, what `ps` prints, since `ps` may read every
process of the host to tell of one, for seconds on a busy host, longer than some deadlines a check
waits on. `none` once the process is gone. -/
def procOf (pid : UInt32) : IO (Option Proc) := do
  let words ←
    if ← procfs then
      let .ok bytes ← (IO.FS.readBinFile s!"/proc/{pid}/stat").toBaseIO | return none
      -- the state follows the process's name, which the last `)` ends
      pure
          (((String.fromUTF8? ⟨(bytes.toList.reverse.takeWhile (· != 41)).reverse.toArray⟩).getD
                "").splitOn
            " ")
    else
      let out ←
        IO.Process.output
            { cmd := "ps",
              args := #["-o", "stat=", "-o", "ppid=", "-o", "pgid=", "-p", toString pid] }
      pure (out.stdout.trimAscii.toString.splitOn " ")
  match words.filter (· != "") with
  | state :: parent :: group :: _ =>
    let some parent := parent.toNat? | return none
    let some group := group.toNat? | return none
    return some { state := state.front, parent, group }
  | _ =>
    return none

/-- Shell words that print the number that the field `field` of the `status` Linux keeps in `/proc`
of the process `pid` names holds, and elsewhere, as on macOS, what `ps` prints of it as `keyword`:
what a script asks as `procOf` does, for the same reason. They hold no single quote, so that a
script in single quotes may hold them. -/
def procWords (pid field keyword : String) : String :=
  s!"$(sed -n \"s/^{field}:[^0-9]*\\([0-9]*\\).*/\\1/p\" /proc/{pid}/status 2> /dev/null || " ++
    s!"ps -o {keyword}= -p {pid} | tr -d \" \")"

/-- Whether the process `pid` is stopped (`Proc.state`). -/
def stopped (pid : UInt32) : IO Bool := do
  return (← procOf pid).any (·.state == 'T')

/-- Whether the process `pid` has ended: it is gone, or it has exited and waits to be reaped, a
zombie (`Proc.state`), and so has each other thread of it, which Linux names in `/proc`: a process
that is killed reads as a zombie once its first thread exits, and its files, its sockets among them,
close only once its last one does. `alive` counts a zombie as alive, so a check of an ending that
asked it alone would wait on whoever reaps the process. -/
def hasEnded (pid : UInt32) : IO Bool := do
  unless (← procOf pid).all (·.state == 'Z') do
    return false
  let threads ← (System.FilePath.readDir s!"/proc/{pid}/task").toBaseIO
  return (threads.toOption.getD #[]).size ≤ 1

/-- Wait, under the hang guard, for the fixture `server`, a process a check started, to say that it
listens, by making the file `readyPath`: whether it did. One that ended before it made the file, as
one that found its socket's path taken, is told at once, as the fixture `what` names (`failed`), and
not waited for; it is not reaped, so that its caller still reads how it ended. -/
def awaitListening {cfg : IO.Process.StdioConfig} (server : IO.Process.Child cfg)
    (readyPath what : String) : IO Bool := do
  let ready := System.FilePath.pathExists readyPath
  discard <| await s!"{readyPath} to exist" (return (← ready) || (← hasEnded server.pid))
  if ← ready then
    return true
  if ← hasEnded server.pid then
    failed s!"{what} ended before it listened"
  return false

/-- The number by which Linux's `/proc/<pid>/task/<tid>/syscall` names openat(2) on this host's
architecture: 257 on x86-64, and 56 on arm64, which numbers its calls by the generic table; `none`
on any other. -/
def openatCall : Option String :=
  if System.Platform.target.startsWith "x86_64" then some "257"
  else if System.Platform.target.startsWith "aarch64" then some "56" else none

/-- Whether a thread of the process `pid` waits in an open, asleep in openat(2), as a daemon's write
waits in its open of a FIFO in the place of its file until a reader opens it, and its read in its
open of one until a writer does: by Linux's `/proc/<pid>/task/<tid>/syscall`, which names the call
each thread is in, and the state its `stat` gives that thread, `S`, a sleep that a signal ends, as
the wait for a FIFO's other end is, where an open of a file on a local disk waits, if at all, in
`D`. `none` where no thread's call can be read, as on a host without `/proc`, on an architecture
`openatCall` does not know, or where the kernel withholds the calls of a process this user may not
trace. -/
def waitsInOpen (pid : UInt32) : IO (Option Bool) := do
  let some openat := openatCall | return none
  let some threads := (← (System.FilePath.readDir s!"/proc/{pid}/task").toBaseIO).toOption
    | return none
  let mut read := false
  for thread in threads do
    let some call := (← (IO.FS.readFile (thread.path / "syscall")).toBaseIO).toOption | continue
    let some stat := (← (IO.FS.readFile (thread.path / "stat")).toBaseIO).toOption | continue
    read := true
    -- the state is the first word after the thread's name, which the last `)` ends
    let state := (((stat.splitOn ")").getLastD "").trimAscii.toString.splitOn " ").headD ""
    if (call.splitOn " ").headD "" == openat && state == "S" then
      return some true
  return if read then some false else none

/-- Wait for a thread of the process `pid` to wait in an open (`waitsInOpen`), as a daemon's write
does in its open of a FIFO a check planted, so that a check lets that write go on (`readFifo`) and
does not go ahead of it: true at once where no thread's call can be read. -/
def awaitOpen (pid : UInt32) : IO Bool :=
  await s!"a thread of process {pid} to wait in its open of a FIFO"
    (return (← waitsInOpen pid) != some false)

/-- How long a check holds what a patient wait waits on (`whileHeld`): longer than the two seconds
a listing gave a live daemon, the longest deadline such a wait gave up after before it waited for
the hang bound, and well within that bound, ten seconds. -/
def stopMs : Nat := 3000

/-- What an action did while a check held what it waits on (`whileHeld`). -/
structure Hold (α : Type) where
  /-- What the action gave. -/
  result : α
  /-- Whether the hold was taken. -/
  taken : Bool
  /-- Whether the action had not ended when the hold did, so that it waited across the hold. -/
  outlasted : Bool
  /-- Whether the hold was let go, so that the check reached its release. -/
  released : Bool

/-- Take a hold with `hold`, run `action` on a task of its own, let the hold last `ms`, then let it
go with `release`, in a `finally`, whatever the hold did, and wait for the action. A check of a
wait that load may lengthen holds what the action waits on for longer than a deadline that gives
up too soon, and well within the hang bound: an action that waits through the hold, then gives
its verdict, is patient, and one that gives up meanwhile is not. Load can only shorten what the
action waits through, never make a patient one give up. -/
def whileHeld {α : Type} (hold release : IO Bool) (ms : Nat) (action : IO α) : IO (Hold α) := do
  let released ← IO.mkRef false
  let (taken, task, outlasted) ←
    try
      let taken ← hold
      let task ← IO.asTask action Task.Priority.dedicated
      IO.sleep ms.toUInt32
      pure (taken, task, !(← IO.hasFinished task))
    finally
      released.set (← release)
  return { result := ← IO.ofExcept (← IO.wait task), taken, outlasted, released := ← released.get }

/-- `whileHeld` with the pinned process `held` stopped: SIGSTOP, held once `ps` reports it stopped,
and SIGCONT, let go once `ps` reports it running again, each sent through the pin
(`Os.Shell.Pin.signal`) by its number on this platform (`sigstop`, `sigcont`). A pin that no longer
reaches its process throws at the stop. -/
def whileStopped {α : Type} (held : Pin) (ms : Nat) (action : IO α) : IO (Hold α) :=
  whileHeld
    (do
      unless ← held.signal sigstop do
        throw (IO.userError s!"process {held.pid} had ended before it could be stopped")
      await s!"process {held.pid} to stop" (stopped held.pid))
    (do
      discard <| held.signal sigcont
      await s!"process {held.pid} to run again" (return !(← stopped held.pid)))
    ms action

/-- One attempt at both locks of the session with ID `id` in the state directory `dir`, its
socket's and its checkpoint's, as an offline reader takes them to read the session's files
(`Paths.withSessionLock`): the first action tries each once and waits for neither, keeps what it
took and says whether it took both, and the second lets go of what the first took, everywhere
(`settle`), and says whether it held both. A caller lets go of an attempt that did not take both
before its next, so that neither that one nor linger finds held a lock this process took and let
go. -/
def nameTry (dir id : String) : IO (IO Bool × IO Bool) := do
  let held ← IO.mkRef ([] : List Int64)
  let release : IO Bool := do
    let fds ← held.modifyGet fun fds => (fds, [])
    for fd in fds.reverse do
      if fd ≥ 0 then
        close fd.toUInt64.toUInt32
    if fds.any (· ≥ 0) then
      settle
    return !fds.isEmpty && fds.all (· ≥ 0)
  let attempt : IO Bool := do
    IO.FS.createDirAll s!"{dir}/.locks"
    held.set (← [s!"{dir}/{id}.lock", s!"{dir}/.locks/{id}.lock"].mapM (holdLock 0o600))
    return (← held.get).all (· ≥ 0)
  return (attempt, release)

/-- A hold, for `whileHeld`, of both locks of the session with ID `id` in the state directory
`dir`, as an offline reader holds them while it reads the session's files (`nameTry`): the first
action takes them once they are free, as the daemon of a session listed as ended frees them once
its last write is over, letting go after each attempt that took one lock of the two, and says
whether it took both, and the second lets go of what the first took, as such a reader does once it
has read, and says whether it held both. -/
def nameHold (dir id : String) : IO (IO Bool × IO Bool) := do
  let (attempt, release) ← nameTry dir id
  let hold : IO Bool :=
    await s!"the locks of {id} to be free" do
      if ← attempt then
        return true
      discard release
      return false
  return (hold, release)

/-- Whether a look at `p` that ended before `deadline`, on the monotonic clock, saw it hold: the
window of an assertion that something did not happen by a time. Each look's time is taken after
it, so a look a loaded host delayed past the deadline counts for nothing, and load can only miss
what the window would catch, never report what did not happen in it. -/
def observedBy (deadline : Nat) (p : IO Bool) : IO Bool := do
  repeat
    let held ← p
    if (← monotonicMs) ≥ deadline then
      return false
    if held then
      return true
    IO.sleep 50
  return false

/-- How many sockets the process `pid` holds: from `/proc` where there is one, else from `lsof`;
`none` when neither can tell. A process's own connections are events no reply reports, as a
command's lookup of a name before it connects. -/
def socketsHeld (pid : UInt32) : IO (Option Nat) := do
  let listed ← IO.Process.output { cmd := "ls", args := #["-l", s!"/proc/{pid}/fd"] }
  if listed.exitCode == 0 then
    return some ((listed.stdout.splitOn "\n").filter (has · "socket:")).length
  try
    -- `lsof` exits 1 when it lists nothing
    let out ←
      IO.Process.output { cmd := "lsof", args := #["-a", "-p", toString pid, "-U", "-F", "f"] }
    if out.exitCode > 1 then
      return none
    return some ((out.stdout.splitOn "\n").filter (·.startsWith "f")).length
  catch _ =>
    return none

/-- Accept one connection on a nonblocking listener within `ms`. -/
def acceptWithin (lfd : UInt32) (ms : Nat) : IO (Option UInt32) := do
  let deadline := (← monotonicMs) + ms
  while (← monotonicMs) < deadline do
    let fd ← accept lfd
    if fd ≥ 0 then
      return some fd.toUInt64.toUInt32
    IO.sleep 20
  return none

/-- How many runs of checks at once (`together`, `parallel`) this process is in: while it is in
one, every check that runs reads the one environment of the process, and every process a check
spawns without an environment of its own inherits it, so that none may change it
(`withVariables`). `IO.Ref.modify` is atomic, as `recorded`'s is. -/
private initialize sideBySide : IO.Ref Nat ←
  IO.mkRef 0

/-- Run `act`, which runs checks at once, as one more run of them (`sideBySide`) until it ends,
however it ends. -/
private def besideOneAnother {α : Type} (act : IO α) : IO α := do
  sideBySide.modify (· + 1)
  try
    act
  finally
    sideBySide.modify (· - 1)

/-- Run `jobs` on dedicated threads with at most `limit` (at least one) alive,
passing each outcome to `done` in completion order. A failed job does not stop
the others: every started job is waited for. No job may change the process's environment
(`withVariables`). -/
def parallel {α : Type} (limit : Nat) (jobs : List (IO α)) (done : Except IO.Error α → IO Unit) :
    IO Unit :=
  besideOneAnother do
    let mut pending := jobs
    let mut active : List (Task (Except IO.Error α)) := []
    repeat
      while active.length < max limit 1 do
        let job :: rest := pending | break
        pending := rest
        active := (← job.asTask .dedicated) :: active
      let task :: rest := active | break
      let (result, remaining) ← IO.waitAny' (task :: rest)
      active := remaining
      done result

/-- Serializes this process's launches of what may outlive a moment: `spawnPty` reads libc's one
`ptsname` buffer and holds its terminal's master open across exec until it marks it close-on-exec,
so a pty another thread spawned meanwhile could take the wrong terminal, and a process another
thread launched meanwhile would keep the master open, and the terminal from hanging up, while it
lives. -/
private initialize launchMutex : Std.Mutex Unit ←
  Std.Mutex.new ()

/-- Run `act`, a launch, under the launch lock (`launchMutex`), as `Env.spawnEnv`, `Env.cliEnv` and
`Env.cliTimeout` launch: of groups of checks that run at once (`together`), each launches its
ptys through it, and, beside a group that launches ptys, each process that may outlive a moment,
and waits for what it launched outside it. -/
def launch {α : Type} (act : IO α) : IO α := launchMutex.atomically fun _ => act

/-- The remotes file under `home`, a FIFO, and a feeder that opens it as a command opens it to read
it, says so by making the file `opened`, and writes one host there, `far`, whose transport runs
the script `transport` with `/bin/sh`, only once it reads a line on its input, which the check
writes once it has set the command's limit: whether the FIFO was made, the feeder, and its input.
The script makes the file `ran`, so that a transport that ran leaves it. -/
def heldRemotes (dir home : String) :
    IO (Bool × String × String × IO.FS.Handle × IO.Process.Child ⟨.null, .null, .null⟩) := do
  IO.FS.createDirAll s!"{home}/.config/linger"
  let remotes := s!"{home}/.config/linger/remotes"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[remotes] }
  let opened := s!"{dir}/remotes.opened"
  let ran := s!"{dir}/transport.ran"
  let transport := s!"{dir}/transport.sh"
  IO.FS.writeFile transport s!": > '{ran}'\nexec cat > /dev/null\n"
  let feeder ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", "exec 3>\"$1\"; : > \"$2\"; read go; printf 'far /bin/sh %s\\n' \"$3\" >&3",
                "feeder", remotes, opened, transport],
            stdin := .piped, stdout := .null, stderr := .null }
  let (go, feed) ← feeder.takeStdin
  return (made.exitCode == 0, opened, ran, go, feed)

/-- Write the bytes of the file `source` to the FIFO `fifo`, which a writer opens only once a reader
opens it: the feeder's exit status, or `none` for one that got no reader within the hang guard. -/
def feedFifo (source fifo : String) : IO (Option UInt32) := do
  let feed ←
    launch <|
        IO.Process.spawn
          { cmd := "sh", args := #["-c", s!"cat '{source}' > '{fifo}'"], stdin := .null,
            stdout := .null, stderr := .null }
  waitOrKill feed hangMs

/-- Make a FIFO at `path` once no write holds that file, which a write that holds it renames away
once written: whether it was made. -/
def plantFifo (path : String) : IO Bool :=
  await s!"a FIFO to take the place of {path}" do
    return (← IO.Process.output { cmd := "mkfifo", args := #[path] }).exitCode == 0

/-- Move the FIFO `fifo` aside, to `fifo ++ ".held"`, where a write blocked in its open still holds
it and no later write opens it: whether it was moved. -/
def setAside (fifo : String) : IO Bool := do
  match ← (IO.FS.rename fifo s!"{fifo}.held").toBaseIO with
  | .ok () =>
    return true
  | .error _ =>
    return false

/-- Let the write blocked in its open of the FIFO `fifo` go on, as a disk that at last takes it:
move the FIFO aside (`setAside`) and read it to its end into the file `sink`, so that the write
gives it its bytes. A write to a temporary file, which it then renames into its place
(`Os.Shell.replaceFile`), lands when `sink` is `fifo` itself, a regular file with its bytes then in
the FIFO's place, and with any other `sink` fails, its temporary file gone, and a later write of its
kind makes that file afresh. The reader's status, `none` when the FIFO could not be moved aside or
the reader did not end within the hang guard. -/
def readFifo (fifo sink : String) : IO (Option UInt32) := do
  unless ← setAside fifo do
    return none
  let held := s!"{fifo}.held"
  try
    let reader ←
      launch <|
          IO.Process.spawn
            { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > \"$2\"", "sh", held, sink],
              stdin := .null, stdout := .null, stderr := .null }
    awaitProcess reader s!"a write to give the FIFO {fifo} its bytes"
  finally
    discard <| (IO.FS.removeFile held).toBaseIO

/-- Let a write that may still wait in its open of the FIFO `fifo` go on, as a check cleans up, so
that its daemon can end: the FIFO, where one is there still and no file a later write made, is moved
aside (`setAside`), read by a reader that is killed when no write came, and removed. -/
def freeFifo (fifo : String) : IO Unit := do
  let held := s!"{fifo}.held"
  let planted ←
    match ← (System.FilePath.mk fifo).symlinkMetadata.toBaseIO with
    | .ok stat =>
      pure (stat.type == .other)
    | .error _ =>
      pure false
  if planted then
    if ← setAside fifo then
      let reader ←
        launch <|
            IO.Process.spawn
              { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > /dev/null", "sh", held],
                stdin := .null, stdout := .null, stderr := .null }
      reapOrKill reader 2000
  discard <| (IO.FS.removeFile held).toBaseIO

/-- Stand for the command of the request at `report`, whose daemon a check begins by hand: hold the
request's wait lock, `<report>.wait`, and make its ticket, `<report>.ticket`, as a command does
before it begins its daemon, since a daemon starts nothing for a command that went before the daemon
took the ticket. The descriptor that holds the lock, which the caller lets go once it waits for
that daemon no more (`closeEverywhere`). -/
def standFor (report : String) : IO UInt32 := do
  let lock := s!"{report}.wait"
  let held ← holdLock Linger.Os.Env.fileMode lock
  if held < 0 then
    throw (IO.userError s!"another process holds the wait lock {lock}")
  let wait := held.toUInt64.toUInt32
  try
    IO.FS.writeFile s!"{report}.ticket" ""
  catch err =>
    close wait
    throw err
  return wait

/-- Run the check groups `groups` at once, each on a thread of its own, and wait for all of them,
so that groups that wait, each on sessions of its own, take as long as the longest, not as long
as all. A group that throws stops none of the others; once all have ended, the first error is
thrown again, as a suite's own would be. The groups launch as `launch` says and share the
recorded failures (`recordFailure`), and a check's `FAIL` line says what bears on its own
thread's checks (`expect`). No group may change the process's environment (`withVariables`). -/
def together (groups : List (IO Unit)) : IO Unit :=
  besideOneAnother do
    let tasks ← groups.mapM (·.asTask .dedicated)
    let mut failed : Option IO.Error := none
    for task in tasks do
      if let .error err← IO.wait task then
        if failed.isNone then
          failed := some err
    if let some err := failed then
      throw err

/-- Set each of `values`' variables in this process's environment, unsetting it for `none`, run
`action`, and set each back as it was. The checks of a suite share the environment, and every
process a check spawns without an environment of its own inherits it, so this throws, changing
nothing, while checks run at once (`together`, `parallel`), on every run and not only on one whose
timing lets two checks meet: a check that changes the environment runs alone. -/
def withVariables {α : Type} (values : Array (String × Option String)) (action : IO α) : IO α := do
  if (← sideBySide.get) != 0 then
    throw <|
        IO.userError
          "a check changed the process's environment while checks ran at once; run it alone"
  let previous ← values.mapM fun (key, _) => return (key, ← IO.getEnv key)
  let set := fun (key, value) =>
    match value with
    | some value => Std.Async.System.setEnvVar key value
    | none => Std.Async.System.unsetEnvVar key
  try
    values.forM set
    action
  finally
    previous.forM set

/-- First index of `needle` in `hay`, walking the haystack once.

The primitive the other three are built on, and the reason it is `Option Nat`
rather than `Bool`: the ED-2-before-ED-3 ordering check in `Linger.Session.Suites.Attach` needs the
positions, not just presence.

Linear-ish by construction (`O(|hay| · |needle|)`), which matters more than it
looks: the first version of `hasBytes` scanned with `(h.drop i).take n`, and
`List.drop i` is `O(i)`, so it was QUADRATIC in the haystack — against a truecolour
reattach burst of tens of kilobytes that is ~10⁹ list steps. `isPrefixOf` on the
tail walks it once instead. -/
def findFrom (needle : List UInt8) (i : Nat) : List UInt8 → Option Nat
  | [] => if needle.isEmpty then some i else none
  | h :: t => if needle.isPrefixOf (h :: t) then some i else findFrom needle (i + 1) t

def findBytes (hay : ByteArray) (needle : List UInt8) : Option Nat := findFrom needle 0 hay.toList

/-- …and the same needle spelled as text. -/
def findText (hay : ByteArray) (needle : String) : Option Nat := findBytes hay needle.toUTF8.toList

/-- Does `hay` contain `needle` as a contiguous byte run?

The honest test for "the client wrote *this emitter's* output": a pty stream is
bytes, not text, and comparing against `Terminal.Render.leaveAnsi` itself is
what stops a suite hardcoding a copy of what the implementation emits — the copy
is what goes stale when the emitter changes. -/
def hasBytes (hay : ByteArray) (needle : List UInt8) : Bool := (findBytes hay needle).isSome

/-- Does `hay` *begin* with `needle`? `leaveFrom` leads with CAN or ST for a reason (a
program that died mid-OSC would otherwise eat the rest of the hand-back, and ST alone would
apply what it cut short), so "contains" is not enough for that one. -/
def startsWithBytes (hay : ByteArray) (needle : List UInt8) : Bool :=
  hay.toList.take needle.length == needle

/-- A `String` needle against a pty's bytes, without spelling the needle twice.
The byte-level form of `has`, for streams that also carry escape sequences. -/
def hasText (hay : ByteArray) (needle : String) : Bool := hasBytes hay needle.toUTF8.toList

/-- Whether `shown`, what a client wrote its terminal, ends with the title the client writes once
its session showed `mark`, its last output (`Terminal.Title.update`): its terminal then took all it
held, so a detach that follows drops nothing and hands back with no CAN, where one between the two
drops the title, after CAN. -/
def titledAfter (shown : ByteArray) (mark : String) : Bool :=
  match findText shown mark with
  | some i =>
    let after := shown.extract (i + mark.utf8ByteSize) shown.size
    startsWithBytes after [0x1B, 0x5D, 0x32, 0x3B] && after.toList.getLast? == some 0x07
  | none => false

/-- The scratch root: `$TMPDIR` when it is set and nonempty, else `/tmp`, the same choice as
the scripts' TMPDIR expansion. Logs, fixture trees and files without sockets go under it.
`IO.FS.withTempDir` and `IO.FS.createTempDir` follow `TMPDIR` as well; prefer them when a
check needs only a fresh directory. A directory that will hold a Unix socket goes under
`socketRoot`. -/
def tempRoot : IO System.FilePath := do
  return System.FilePath.mk (((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "/tmp")

/-- The path `path`, read from the directory `cwd` when it is relative, as one absolute path with no
empty component and no `.` or `..`, each `..` dropping the component before it: the directory a
program reaches by it, links aside. -/
def normalPath (cwd path : String) : String :=
  let whole := if path.startsWith "/" then path else s!"{cwd}/{path}"
  let kept :=
    (whole.splitOn "/").foldl
      (fun kept part =>
        if part.isEmpty || part == "." then kept
        else if part == ".." then kept.drop 1 else part :: kept)
      ([] : List String)
  "/" ++ "/".intercalate kept.reverse

/-- The entries of the environment a program starts with, of the entries `base` it inherits and the
changes `env` makes to them, left to right, as `IO.Process.SpawnArgs.env` makes them: a value sets
its variable in place of each entry that set it, and none removes them all. -/
def entriesWith (base : List (List UInt8)) (env : Array (String × Option String)) :
    List (List UInt8) :=
  env.foldl
    (fun entries (name, value) =>
      let key := name.toUTF8.data.toList ++ [61]
      let rest := entries.filter fun entry => !key.isPrefixOf entry
      match value with
      | some text => rest ++ [key ++ text.toUTF8.data.toList]
      | none => rest)
    base

/-- The bytes `printf` writes of the format `format`, which takes no argument: each escape the
suites write, a backslash and one to three octal digits, as the byte they name, and each other
character as its UTF-8, a backslash before no digit included. -/
def printfBytes (format : String) : List UInt8 :=
  match format.splitOn "\\" with
  | [] => []
  | first :: rest =>
    first.toUTF8.data.toList ++
      rest.flatMap fun piece =>
        let digits := (piece.toList.takeWhile fun c => '0' ≤ c && c ≤ '7').take 3
        let value := digits.foldl (fun n c => n * 8 + (c.toNat - '0'.toNat)) 0
        (if digits.isEmpty then [92] else [value.toUInt8]) ++
          (String.ofList (piece.toList.drop digits.length)).toUTF8.data.toList

/-- The directories a linger started with the environment `entries` in the directory `cwd` keeps
its sockets and its state in, each as linger reaches it (`Paths.Place.ofSockets`,
`Linger.Os.Env.stateDir`, `Paths.Place.ofState`), reading each variable as linger reads it
(`Linger.Os.Env.pathOf`, `Linger.Os.Env.xdgOf`), with the account's home (`Os.Shell.accountHome`),
and as an absolute path, a relative one read from `cwd` (`normalPath`); or why that linger refuses
before it keeps anything, as where a variable that names a path is not UTF-8 or nothing names a
directory for its state (`Linger.Os.Env.stateRefusal`). -/
def placesOf (cwd : String) (entries : List (List UInt8)) : IO (Except String (String × String)) :=
  do
  let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
  let account ← Os.Shell.accountHome
  let uid ← Os.Shell.getuid
  let read (policy : Option (List UInt8) → Linger.Os.Env.PathRead) (name : String) :
    Except String (Option String) := (policy (Linger.Session.Start.valueOf entries name)).value name
  return do
    let dir ← read Linger.Os.Env.pathOf "LINGER_DIR"
    let runtime ←
      if dir.isSome then
        pure none
      else
        read Linger.Os.Env.xdgOf "XDG_RUNTIME_DIR"
    let stateHome ←
      if dir.isSome then
        pure none
      else
        read Linger.Os.Env.xdgOf "XDG_STATE_HOME"
    let home ←
      if dir.isSome || stateHome.isSome then
        pure none
      else
        (Linger.Os.Env.homeDir · (some account)) <$> read Linger.Os.Env.pathOf "HOME"
    let state ←
      Linger.Session.Shell.Paths.Place.ofState (Linger.Os.Env.stateDir dir stateHome home host)
    let sockets := Linger.Session.Shell.Paths.Place.ofSockets dir runtime uid
    return (normalPath cwd sockets.path, normalPath cwd state.path)

/-- The directories that hold the developer's sessions, or may: where a linger run with the
environment this process was started with keeps its sockets and its state (`startedEnviron`,
`placesOf`), and each directory a linger keeps them in or below for this user: the one that
environment's LINGER_DIR names, `linger` below its absolute XDG_RUNTIME_DIR and XDG_STATE_HOME,
`.local/state/linger` below its absolute HOME and below the account's home, and `linger-$UID` below
`/tmp` (`Paths.Place.ofSockets`). -/
def ownPlaces : IO (List String) := do
  let cwd := (← IO.currentDir).toString
  let entries := (← startedEnviron).toList.map (·.data.toList)
  let absolute (name : String) : Option String :=
    ((Linger.Session.Start.valueOf entries name).bind fun bytes =>
          String.fromUTF8? bytes.toByteArray).filter
      (·.startsWith "/")
  let account := (some (← Os.Shell.accountHome)).filter (·.startsWith "/")
  let fallback := (Linger.Session.Shell.Paths.Place.ofSockets none none (← Os.Shell.getuid)).path
  let named :=
    [absolute "LINGER_DIR", (absolute "XDG_RUNTIME_DIR").map (s!"{·}/linger"),
          (absolute "XDG_STATE_HOME").map (s!"{·}/linger"),
          (absolute "HOME").map (s!"{·}/.local/state/linger"),
          account.map (s!"{·}/.local/state/linger")].filterMap
      id
  let reached ←
    match ← placesOf cwd entries with
    | .ok (sockets, state) =>
      pure [sockets, state]
    | .error _ =>
      pure []
  return (fallback :: named ++ reached).map (normalPath cwd)

/-- Whether the directory `path`, an absolute path, is scratch, where a linger a check starts may
keep its sockets or its state: strictly below the scratch root (`tempRoot`) or the sockets'
(`socketRoot`), and neither at, below nor above a directory of `own`, those that hold the
developer's sessions (`ownPlaces`). -/
def inScratch (own : List String) (path : String) : IO Bool := do
  let roots := [normalPath "/" (← tempRoot).toString, socketRoot.toString]
  return roots.any (fun root => path != root && below root path) &&
      !own.any fun dir => below dir path || below path dir

/-- Refuse to start `what`, a linger or a program that starts one, with the environment `entries`
in the directory `cwd`, unless that linger keeps its sockets and its state in scratch (`placesOf`,
`inScratch`), saying where it would keep them: a check runs linger in directories of its own alone,
never in one that holds the developer's sessions. A linger that refuses before it keeps anything
(`placesOf`) starts. -/
def guardEntries (what cwd : String) (entries : List (List UInt8)) : IO Unit := do
  let .ok (sockets, state) ← placesOf cwd entries | return
  let own ← ownPlaces
  for (kind, dir) in [("sockets", sockets), ("state", state)] do
    unless ← inScratch own dir do
      throw <|
          IO.userError
            s!"refusing to start {what}: it would keep its {kind} in {dir}, outside the suites' \
              scratch"

/-- Refuse to start `what` with the changes `env` to the environment this process passes on, all of
it unless `inherit` is false, in the directory `cwd`, else this process's, as
`IO.Process.SpawnArgs` starts a program (`entriesWith`), unless the linger it is or starts keeps its
sockets and its state in scratch (`guardEntries`). -/
def guardRun (what : String) (cwd : Option String) (env : Array (String × Option String))
    (inherit : Bool := true) : IO Unit := do
  let here := (← IO.currentDir).toString
  let base ←
    if inherit then
      (·.toList.map (·.data.toList)) <$> Os.Shell.environ
    else
      pure []
  guardEntries what ((cwd.map (normalPath here)).getD here) (entriesWith base env)

/-- `IO.Process.spawn` of `args`, which start a linger or a program that starts one, once `guardRun`
lets it start. -/
def spawnGuarded (args : IO.Process.SpawnArgs) : IO (IO.Process.Child args.toStdioConfig) := do
  guardRun args.cmd (args.cwd.map (·.toString)) args.env args.inheritEnv
  IO.Process.spawn args

/-- `IO.Process.output` of `args`, which start a linger or a program that starts one, once
`guardRun` lets it start. -/
def outputGuarded (args : IO.Process.SpawnArgs) (input? : Option String := none) :
    IO IO.Process.Output := do
  guardRun args.cmd (args.cwd.map (·.toString)) args.env args.inheritEnv
  IO.Process.output args input?

/-- `Os.Shell.spawnPty` of `prog`, a linger or a program that starts one, with `args` in `cwd` and
the entries `env`, else this process's environment, once `guardEntries` lets it start. -/
def spawnPtyGuarded (cols rows : UInt32) (cwd prog : String) (args : Array String)
    (reset : SpawnReset := {}) (env : Option (Array ByteArray) := none) : IO (UInt32 × UInt32) := do
  let entries ←
    match env with
    | some entries =>
      pure entries
    | none =>
      Os.Shell.environ
  guardEntries prog (normalPath (← IO.currentDir).toString cwd) (entries.toList.map (·.data.toList))
  spawnPty cols rows cwd prog args reset env

/-- `Os.Shell.trySpawnPiped` of `cmd` with `args`, with the changes `env` to this process's
environment, in `cwd`, else this process's directory: a program on pipes this process keeps, whose
end this process reads and reaps itself (`Os.Shell.peekNohang`, `awaitEnding`), as a daemon reads
its program's, where Lean's runtime reaps a program it starts in the background, unseen by such a
look, and on Linux takes SIGCHLD from a signal pipe's handler while it runs one. With `isolated` it
leads a session and process group of its own, else it is in this process's group. A directory goes
through `/bin/sh`, which changes to it, and a change of the environment through `/usr/bin/env`,
each of which execs the next, so that the program is the process started. It holds no descriptor of
this process's but its pipes, so it takes no launch lock (`launch`). Its input ends at once, and the
caller closes its output and errors (`retireKept`, `drainKept`). Throws when it cannot start. -/
def startKept (cmd : String) (args : Array String) (isolated : Bool)
    (env : Array (String × Option String) := #[]) (cwd : Option String := none) :
    IO Os.Shell.Piped := do
  let unsets := env.filterMap fun (name, value) => if value.isNone then some name else none
  let sets := env.filterMap fun (name, value) => value.map (s!"{name}={·}")
  let changed :=
    if env.isEmpty then (cmd, args)
    else ("/usr/bin/env", unsets.flatMap (#["-u", ·]) ++ sets ++ #[cmd] ++ args)
  let (prog, words) :=
    match cwd with
    | some dir => ("/bin/sh", #["-c", "cd -- \"$0\" && exec \"$@\"", dir, changed.1] ++ changed.2)
    | none => changed
  match ← Os.Shell.trySpawnPiped prog words isolated with
  | .ok child =>
    Os.Shell.close child.input
    return child
  | .error failure =>
    throw (IO.userError s!"could not start {cmd}: {failure.why}")

/-- `startKept` of `cmd`, a linger or a program that starts one, once `guardRun` lets it start. -/
def spawnKept (cmd : String) (args : Array String) (isolated : Bool)
    (env : Array (String × Option String) := #[]) (cwd : Option String := none) :
    IO Os.Shell.Piped := do
  guardRun cmd cwd env
  startKept cmd args isolated env cwd

/-- Read `fd`, the output or errors of a program `startKept` started, to its end on a thread of its
own, and close it: what it read. -/
def drainKept (fd : UInt32) : IO (Task (Except IO.Error ByteArray)) :=
  IO.asTask (prio := .dedicated) do
    try
      let mut bytes := ByteArray.empty
      repeat
        let some chunk ← Os.Shell.read fd 65536 | break
        bytes := bytes ++ chunk
      return bytes
    finally
      Os.Shell.close fd

/-- Retire `child`, a program `startKept` started whose output and errors no one drains, in a
check's cleanup: SIGKILL while it is this process's child and unreaped (`signalChild`), then reap
it under the hang guard, unless what the check ran reaped it, and close its output and errors. -/
def retireKept (child : Os.Shell.Piped) : IO Unit := do
  try
    discard <| signalChild child.pid 9
    discard <| waitFor hangMs (return (← reapNohang child.pid) != .running)
  finally
    Os.Shell.close child.output
    Os.Shell.close child.errors

/-- The descriptor a connect connected (`Os.Shell.unixConnect`), or a throw that `who` could not
connect and why: for a check whose later steps rest on the connection. -/
def connectedOr (who : String) : Except Os.Connect.Failure UInt32 → IO UInt32
  | .ok fd => pure fd
  | .error why => throw (IO.userError s!"{who} could not connect ({reprStr why})")

/-- One suite's world: where the binary is, which `LINGER_DIR` it owns, the home of the programs
its checks start, and what of its own environment they are not given.

Per-suite and pid-suffixed, so two suites — or a suite and the developer's own
sessions — can never see each other's sockets or checkpoints. It holds sockets, so it
lives under `socketRoot`. -/
structure Env where
  bin : String
  dir : String
  /-- The home of each program a check starts, and the directory it starts in (`Env.homeEnv`):
  a shell keeps its history there, a prompt its caches and its configuration, and a prompt's
  `git` runs there, never in the tree under test or the developer's home. -/
  home : String
  /-- The names of the variables of the suite's own environment, read when it made this `Env`,
  that `passedOn` does not name: `procEnv` removes each from what a program it starts inherits. -/
  unpassed : Array String

/-- The home's variables (`homeVariables`), as each program a check starts through this `Env` has
them, its session starting in the home, where a prompt's `git status` then runs. -/
def Env.homeEnv (e : Env) : Array (String × String) := homeVariables e.home

/-- Where a suite's linger looks for a tmux-resurrect save, so that it never lists the user's: the
tmux server it asks for its directory is one at a socket in the suite's directory that nothing
creates, as `TMUX` names it, so tmux neither reaches a server nor creates its own directory, and
the data directory and the legacy one are the home's (`homeEnv`). A tmux that names a server of
its own keeps it in the suite's directory too (`TMUX_TMPDIR`), since tmux keeps its servers by the
user's id under `/tmp`, whatever the home. -/
def Env.sourceEnv (e : Env) : Array (String × String) :=
  #[("TMUX", s!"{e.dir}/no-tmux-server,0,0"), ("TMUX_TMPDIR", e.dir)]

/-- Where a linger that runs without `LINGER_DIR` keeps its sockets, in the suite's directory, and
its state, in the home (`homeEnv`): a session's program never sees `LINGER_DIR`, so a linger it
runs, as a nested session does, uses these and never the user's. -/
def Env.fallbackEnv (e : Env) : Array (String × String) :=
  #[("XDG_RUNTIME_DIR", s!"{e.dir}/xdg-run")]

/-- What a suite sets for a program it starts with `IO.Process.output`, which wants pairs, over the
environment a program inherits, the suite's own: each variable of it that `passedOn` does not name
removed (`Env.unpassed`), then the state dir, a predictable shell and terminal, the home's variables
(`homeEnv`) and the suite's own tmux-resurrect source (`sourceEnv`) and fallback directories
(`fallbackEnv`), as `Env.ptyEnv` gives a program on a terminal. -/
def Env.procEnv (e : Env) : Array (String × Option String) :=
  e.unpassed.map (·, none) ++
    #[("LINGER_DIR", some e.dir), ("SHELL", some "/bin/sh"), ("TERM", some "xterm-256color")] ++
    (e.homeEnv ++ e.sourceEnv ++ e.fallbackEnv).map fun (k, v) => (k, some v)

/-- The `Env` of the binary `bin` and the state directory `dir`, with the home `home`, which it
makes below a directory its caller made of its own (`makeOwn`, `mktemp`, `IO.FS.withTempDir`) or
chose, since `IO.FS.createDirAll` takes a link for the directory it names, and the names of this
process's variables that `passedOn` does not name (`unpassedNames`): the suites' controls and the
process's own settings (`onAllowlist`), and, in a process `onAllowlist` has not run in, each of the
developer's own. It refuses one whose linger, run in the home with the environment it gives
(`procEnv`), would keep its sockets or its state outside scratch (`guardRun`), as where `dir` is
not scratch. -/
def Env.at (bin dir home : String) : IO Env := do
  let e := { bin, dir, home, unpassed := ← unpassedNames }
  guardRun "the suite's linger" (some home) e.procEnv
  IO.FS.createDirAll (System.FilePath.mk home)
  return e

/-- The state directory `Env.make` makes for the suite `slug` in the process `pid` while
`LINGER_TEST_DIR` is unset: `linger-<slug>-<pid>` under `socketRoot`, a name another user can
predict, so that `makeOwn` makes it. -/
def Env.dirOf (slug : String) (pid : UInt32) : System.FilePath :=
  socketRoot / s!"linger-{slug}-{pid}"

/-- Resolve the binary next to the build and make a private state dir under `socketRoot`
(`Env.dirOf`), with `mkdir` itself, which refuses whatever is there, a link included (`makeOwn`),
or take `LINGER_TEST_DIR` when that is set, from this directory when it is relative, and make its
home, `home` there (`Env.at`): the XDG base directories a suite's nested linger falls back to are
below it (`homeEnv`, `fallbackEnv`), and linger ignores a relative one, as the XDG Base Directory
Specification says. -/
def Env.make (slug : String) : IO Env := do
  let cwd ← IO.currentDir
  let bin := (cwd / ".lake" / "build" / "bin" / "linger").toString
  let pid ← getpid
  let envDir ← IO.getEnv "LINGER_TEST_DIR"
  let dir ←
    match envDir with
    | some d =>
      pure <| if (System.FilePath.mk d).isAbsolute then d else (cwd / d).toString
    | none =>
      (·.toString) <$> makeOwn (Env.dirOf slug pid)
  Env.at bin dir s!"{dir}/home"

/-- A state directory of its own, `name` below this one, for checks that run beside the rest
(`together`): a listing, a summary, a chooser and an attached client's attention sample ask every
daemon of their directory and count its sessions, and a fixture daemon may serve one connection,
which such a look would take from the command it waits for. It is readable by its user alone
(`makeOwn`), as linger takes a LINGER_DIR only when no one else may enter it. -/
def Env.apart (e : Env) (name : String) : IO Env := do
  let dir := (← makeOwn (System.FilePath.mk e.dir / name)).toString
  return { e with dir }

/-- Make the directory `dir`, with each missing one above it, as `IO.FS.createDirAll` does, and
give `dir` itself 0700, readable by its user alone, as linger takes a LINGER_DIR only when no one
else may enter it: a directory a check names as LINGER_DIR, below a directory of its own. -/
def makeClosed (dir : String) : IO Unit := do
  IO.FS.createDirAll (System.FilePath.mk dir)
  chmod dir 0o700

/-- What a suite sets for a program it starts on a terminal: the state dir plus a predictable
shell and terminal, the home's variables (`homeEnv`), the suite's own tmux-resurrect source
(`sourceEnv`) and fallback directories (`fallbackEnv`). The terminal is `xterm-256color` whatever
TERM the verifier runs under, since a chooser and an attach refuse a `dumb` one; a check of TERM
itself sets it, or removes it, after these. -/
def Env.ptyEnv (e : Env) : Array String :=
  #[s!"LINGER_DIR={e.dir}", "SHELL=/bin/sh", "TERM=xterm-256color"] ++
    (e.homeEnv ++ e.sourceEnv ++ e.fallbackEnv).map fun (k, v) => s!"{k}={v}"

/-- The entries of this process's environment that `passedOn` names, each as its exec gave it
(`Os.Shell.environ`), with `ptyEnv` and then `extra` over them, each `K=V` entry setting `K` and a
bare `K` unsetting it, as `spawnEnv` starts a program on a terminal with exactly them: none of the
suite's other variables. -/
def Env.ptyEnvWith (e : Env) (extra : Array String := #[]) : IO (Array ByteArray) := do
  let nameOf (entry : List UInt8) : List UInt8 := entry.takeWhile (· != 61)
  let passed := passedOn.map (·.toUTF8.data.toList)
  let mut entries :=
    ((← Os.Shell.environ).toList.map (·.data.toList)).filter (passed.contains <| nameOf ·)
  for word in e.ptyEnv ++ extra do
    let entry := word.toUTF8.data.toList
    entries := entries.filter (nameOf · != nameOf entry)
    if entry.contains 61 then
      entries := entries ++ [entry]
  return (entries.map List.toByteArray).toArray

/-- A live pty client: the child's pid and our end of its terminal. -/
structure Client where
  pid : UInt32
  fd : UInt32

/-- Spawn `linger <args>` on a pty of exactly this size, in the home, with the variables of this
process's environment that `passedOn` names and `ptyEnv` and then `extra` over them
(`ptyEnvWith`).

`spawnPty` sets the size before exec, so the client's startup `winsizeGet` reads it
(`Linger.Session.Suites.Watch`'s subject); `extra` overrides `ptyEnv`. It spawns under the launch
lock (`launch`), once the linger's sockets and state are known to be scratch
(`spawnPtyGuarded`). -/
def Env.spawnEnv (e : Env) (extra : Array String) (args : Array String) (cols : UInt32 := 80)
    (rows : UInt32 := 24) : IO Client := do
  let env ← e.ptyEnvWith extra
  let (pid, fd) ← launch (spawnPtyGuarded cols rows e.home e.bin args (env := some env))
  return { pid, fd }

/-- `Env.spawnEnv` with no extra environment. -/
def Env.spawn (e : Env) (args : Array String) (cols : UInt32 := 80) (rows : UInt32 := 24) :
    IO Client := e.spawnEnv #[] args cols rows

/-- Everything readable within a monotonic deadline; returns early on EOF. A read that would block,
as one of a client's terminal can once a write made it nonblocking (`Client.put`), is no end. -/
def drain (fd : UInt32) (ms : Nat) : IO ByteArray := do
  let deadline := (← monotonicMs) + ms
  let mut acc := ByteArray.empty
  while (← monotonicMs) < deadline do
    let revs ← poll #[fd] #[POLLIN] 100
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match ← read fd 65536 with
    | none =>
      return acc
    | some bs =>
      acc := acc ++ bs
  return acc

/-- Read `fd` to its end of file within `ms`: what came, and whether the end came. A task that
drains uses it, and whoever waits for the task reports an end that never came (`hung`), since a
hang note bears on the checks of the thread that raised it. A read that would block is no end, as
in `drain`. -/
def drainUntilEnd (fd : UInt32) (ms : Nat := hangMs) : IO (ByteArray × Bool) := do
  let deadline := (← monotonicMs) + ms
  let mut acc := ByteArray.empty
  while (← monotonicMs) < deadline do
    let revs ← poll #[fd] #[POLLIN] 100
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match ← read fd 65536 with
    | none =>
      return (acc, true)
    | some bs =>
      acc := acc ++ bs
  return (acc, false)

/-- Read `fd` to its end of file under the hang guard: what came, and an end that never does is
reported as the wait for `what` (`hung`). The positive counterpart of `drain`'s window, for a
peer that is to finish and close. -/
def drainToEnd (fd : UInt32) (what : String) (ms : Nat := hangMs) : IO ByteArray := do
  let (acc, ended) ← drainUntilEnd fd ms
  unless ended do
    hung what ms
  return acc

/-- Drain and decode. Lossy on purpose: a pty carries escape sequences and a
suite asserts on the printable parts, so an invalid split mid-sequence must not
throw. -/
def drainStr (fd : UInt32) (ms : Nat) : IO String := do
  return String.fromUTF8? (← drain fd ms) |>.getD ""

/-- Write all of `bytes` to a client's terminal, attempt after attempt, each from where the last
one stopped, as `Os.Write.next` decides, under the hang guard: the terminal is made nonblocking,
so that a write never blocks, and while it is full the write waits for room, which its reader makes
as it reads, until `ms` have passed since it last took some, when it is reported as the wait for
`what` (`hung`): a client whose reader takes nothing more, as one whose `serve` reads no input,
fails the check that wrote to it instead of holding the suite. Whether all of it went, a terminal
whose reader is gone taking no more. Every write a suite makes to a client goes through it, or
through `Client.fill`, which tells how much a client that reads no further took. -/
def Client.put (c : Client) (bytes : ByteArray) (what : String) (ms := hangMs) : IO Bool := do
  setNonblock c.fd
  let mut off : Nat := 0
  let mut deadline := (← monotonicMs) + ms
  repeat
    match Os.Write.next bytes.size off (← write c.fd bytes (USize.ofNat off)) with
    | .write to =>
      off := to
      deadline := (← monotonicMs) + ms
    | .await =>
      if (← monotonicMs) ≥ deadline then
        hung what ms
        return false
      let _ ← poll #[c.fd] #[POLLOUT] 50
    | .done =>
      return true
    | .gone =>
      return false
  return false

/-- Type at a client, all of `s` (`Client.put`). -/
def Client.type (c : Client) (s : String) : IO Unit := do
  discard <| c.put s.toUTF8 s!"the client to take the keys {s.quote}"

/-- Paste at a client: write all of `s` to its terminal, which a terminal hands its reader at most
a buffer at a time (`Client.put`): whether all of it went. -/
def Client.paste (c : Client) (s : String) (what := "the client to take a paste") (ms := hangMs) :
    IO Bool := c.put s.toUTF8 what ms

/-- Write as much of `bytes` to a client's terminal as it takes, as `Client.put` writes, attempt
after attempt, each from where the last one stopped, until it took all of them or none for
`quietMs`: how many it took. A client that reads its terminal no further, as an attach whose
daemon took nothing and whose hold filled reads it no further (`Session.Attach.room`), takes no
more, which this tells, and is no hang. -/
def Client.fill (c : Client) (bytes : ByteArray) (quietMs : Nat) : IO Nat := do
  setNonblock c.fd
  let mut off : Nat := 0
  let mut deadline := (← monotonicMs) + quietMs
  repeat
    match Os.Write.next bytes.size off (← write c.fd bytes (USize.ofNat off)) with
    | .write to =>
      off := to
      deadline := (← monotonicMs) + quietMs
    | .await =>
      if (← monotonicMs) ≥ deadline then
        return off
      let _ ← poll #[c.fd] #[POLLOUT] 50
    | .done =>
      return bytes.size
    | .gone =>
      return off
  return off

/-- Send the detach key (`Client.put`). Suites never touch `write` themselves. -/
def Client.detach (c : Client) : IO Unit := do
  discard <| c.put detachKey "the client to take the detach key"

/-- Resize a client's terminal, as dragging the window would. -/
def Client.resize (c : Client) (cols rows : UInt32) : IO Unit := winsizeSet c.fd cols rows

/-- Append the client's output to `acc` until `ready` holds of the bytes from offset `start`,
EOF arrives or `ms` elapses: whether `ready` held, and whether `ms` elapsed first. The window of
`Client.collect`, and the wait of `Client.awaitText`. -/
def Client.readUntil (c : Client) (acc : IO.Ref ByteArray) (ready : ByteArray → Bool) (start : Nat)
    (ms : Nat) : IO (Bool × Bool) := do
  let deadline := (← monotonicMs) + ms
  let holds : IO Bool := do
    let bytes ← acc.get
    return ready (bytes.extract start bytes.size)
  while !(← holds) do
    if (← monotonicMs) ≥ deadline then
      return (false, true)
    let revs ← poll #[c.fd] #[POLLIN] 50
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
      match ← read c.fd 65536 with
      | none =>
        return (← holds, false)
      | some bs =>
        acc.modify (· ++ bs)
  return (true, false)

/-- Append the client's output to `acc` for `ms`, or until EOF: the fixed window of an assertion
that output did **not** arrive. -/
def Client.collect (c : Client) (acc : IO.Ref ByteArray) (ms : Nat) : IO Unit := do
  discard <| c.readUntil acc (fun _ => false) 0 ms

/-- Append the client's output to `acc` until `ready` holds of the bytes from offset `start`, or
EOF arrives; the result is whether `ready` held. The positive counterpart of `drain`, under the
hang guard (`await`'s rule): a check that output **arrives** returns as soon as it does, instead
of reading out a fixed window, and output that never comes is reported as the wait for
`what`. -/
def Client.awaitText (c : Client) (acc : IO.Ref ByteArray) (ready : ByteArray → Bool) (start := 0)
    (what := "the client's output") (ms := hangMs) : IO Bool := do
  let (held, late) ← c.readUntil acc ready start ms
  if late then
    hung what ms
  return held

/-- Read the client's output until a frame of the attach has ended (`Terminal.Render.syncEnd`), or
EOF arrives, under the hang guard: whether one had. An attach draws only once its terminal is raw,
where the detach key and `ctrl-C` are bytes it reads rather than SIGQUIT and SIGINT, and the picker
draws no such frame. The daemon lists a client from its attach message, which the client sends
only once its terminal is raw, so a listed client takes keys too. -/
def Client.awaitFrame (c : Client) (what : String) : IO Bool := do
  c.awaitText (← IO.mkRef ByteArray.empty) (hasBytes · Terminal.Render.syncEnd) (what := what)

/-- Read the client's output until `needle` appears or EOF arrives, under the hang guard; the
result is whether it appeared, and a needle that never does is reported (`hung`). Only bytes that
could still begin a match are kept, so a replay of several megabytes is read in one linear pass,
which `awaitText`, rescanning everything from `start` after each read, is not. -/
def Client.awaitNeedle (c : Client) (needle : String) (ms := hangMs) : IO Bool := do
  let pattern := needle.toUTF8
  let deadline := (← monotonicMs) + ms
  let mut tail := ByteArray.empty
  while (← monotonicMs) < deadline do
    let revs ← poll #[c.fd] #[POLLIN] 50
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match ← read c.fd 65536 with
    | none =>
      return false
    | some bs =>
      let window := tail ++ bs
      if hasBytes window pattern.toList then
        return true
      tail := window.extract (window.size - min window.size (pattern.size - 1)) window.size
  hung s!"the client's output to show {needle}" ms
  return false

/-- Poll-wait for the child to be reaped, or give up.

Tolerant of ECHILD: a child already reaped (or never ours) is a child that is
gone, which is the answer the caller wants — and `bye` below promises never to
raise, so a cleanup path cannot be allowed to mask the failure that got it here. -/
def Client.reap (c : Client) (ms : Nat := hangMs) : IO Int64 := do
  let deadline := (← monotonicMs) + ms
  let mut status : Int64 := -1
  while status == -1 && (← monotonicMs) < deadline do
    status ←
      try
        waitpidNohang c.pid
      catch _ =>
        pure 0
    if status == -1 then
      IO.sleep 20
  return status

/-- `Client.reap` of a client a check waits to end, under the hang guard: its status, and `-1`,
reported as the wait for `what` (`hung`), for one that runs on. -/
def Client.awaitExit (c : Client) (what := "the client to exit") : IO Int64 := do
  let status ← c.reap hangMs
  if status == -1 then
    hung what
  return status

/-- How `pid`, a child of this process, ended, once it has within `ms`: its exit code, or the
signal that killed it, which the status a shell reports, as `Client.reap` gives it, cannot tell
from an exit with 128 plus the signal's number, and whether it still ran at the deadline. `none`
when it still runs then or is not ours to reap. It reaps the child. -/
def endingWithin (pid : UInt32) (ms : Nat) : IO (Option Reaped × Bool) := do
  let ended ← IO.mkRef (none : Option Reaped)
  let over ←
    waitFor ms do
        match ← reapNohang pid with
        | .running =>
          return false
        | .unreapable =>
          return true
        | how =>
          ended.set (some how)
          return true
  return (← ended.get, !over)

/-- How `pid`, a child of this process, ended, once it has within `ms`, as `endingWithin` finds:
`none` when it still runs at the deadline or is not ours to reap. -/
def endingOf (pid : UInt32) (ms : Nat := hangMs) : IO (Option Reaped) := do
  return (← endingWithin pid ms).1

/-- `endingOf` a process a check waits to end, under the hang guard: one that runs on is
reported as the wait for `what` (`hung`). -/
def awaitEnding (pid : UInt32) (what := "the process to end") : IO (Option Reaped) := do
  let (ended, running) ← endingWithin pid hangMs
  if running then
    hung what
  return ended

/-- The environment of a Git command in a fixture repository: the repository, work tree and index
are those it finds where it runs, never a hook's, and no configuration but the repository's own
changes what it does. -/
def fixtureEnv : Array (String × Option String) :=
  #[("GIT_DIR", none), ("GIT_WORK_TREE", none), ("GIT_INDEX_FILE", none),
    ("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_SYSTEM", some "/dev/null")]

/-- Give the fixture repository `repo` a clean filter for its file `path`, which hands Git the
file's bytes unchanged. Once `heldRun` arms it, each run marks `.git/compared`, and a run while
the index's lock, `.git/index.lock`, exists also marks `.git/held` and holds for `outlastMs`: so
a command whose Git compares the file's bytes holding the lock, as `git diff` does when it
refreshes the index, is held holding it, until `heldRun` kills it. -/
def holdFilter (repo : System.FilePath) (path : String) : IO Unit := do
  let mark := fun (name : String) => s!"'{repo / ".git" / name}'"
  IO.FS.writeFile (repo / ".git" / "hold.sh")
      s!"if [ -e {mark "armed"} ]; then\n  : > {mark "compared"}\n\
       \x20 if [ -e {mark "index.lock"} ]; then\n    : > {mark "held"}\n\
       \x20   sleep {outlastMs / 1000}\n  fi\nfi\nexec cat\n"
  IO.FS.writeFile (repo / ".gitattributes") s!"{path} filter=hold\n"
  let out ←
    IO.Process.output
        { cmd := "git", args := #["config", "filter.hold.clean", s!"sh {mark "hold.sh"}"],
          cwd := some repo.toString, env := fixtureEnv }
  unless out.exitCode == 0 do
    throw (IO.userError s!"hold filter setup (git config): {out.stderr}")

/-- What `heldRun` saw of a command. -/
structure HeldRun where
  /-- The command's exit code, when it ended by itself, unheld, within the hang guard. -/
  ended : Option UInt8
  /-- What it wrote to its standard output. -/
  out : String
  /-- What it wrote to its standard error. -/
  err : String
  /-- Whether the filter compared the file's bytes. -/
  compared : Bool
  /-- Whether the filter held, the index's lock existing as it compared them. -/
  held : Bool
  /-- Whether the index's lock outlived the command. -/
  locked : Bool

/-- Arm the filter of `repo` (`holdFilter`), run `cmd` with `args` there as the leader of a process
group of its own, and once the filter holds, kill the group, as a crash, a hang guard or a stopped
agent kills a command and the Git it runs. A linger it may start keeps its sockets and state in
scratch (`spawnKept`). The command runs on pipes this process keeps and is reaped last, so that its
id, the group's, stays its own until the group is killed. -/
def heldRun (repo : System.FilePath) (cmd : String) (args : Array String) : IO HeldRun := do
  let git := repo / ".git"
  IO.FS.writeFile (git / "armed") ""
  let child ← spawnKept cmd args true (env := fixtureEnv) (cwd := some repo.toString)
  let stdout ← drainKept child.output
  let stderr ← drainKept child.errors
  let ended ← IO.mkRef (none : Option UInt8)
  try
    discard <|
        await s!"{cmd} to end, or to be held holding the index's lock" do
          if ← (git / "held").pathExists then
            return true
          match ← peekNohang child.pid with
          | .running =>
            return false
          | .exited code =>
            ended.set (some code)
            return true
          | _ =>
            return true
  finally
    -- A leader still running keeps the group's id its own: the kill reaches the command, the Git
    -- it runs and the filter, and nothing else.
    if (← peekNohang child.pid) == .running then
      try
        discard <| signalGroup child.pid 9
      catch _ =>
        pure ()
  let text (read : Task (Except IO.Error ByteArray)) : IO String := do
    return ((← IO.wait read).toOption.bind String.fromUTF8?).getD ""
  let out ← text stdout
  let err ← text stderr
  discard <| awaitEnding child.pid s!"{cmd} to be reaped"
  return {
      ended := (← ended.get), out, err, compared := (← (git / "compared").pathExists)
      held := (← (git / "held").pathExists), locked := (← (git / "index.lock").pathExists) }

/-- `endingOf` the client's process. -/
def Client.ending (c : Client) (ms : Nat := hangMs) : IO (Option Reaped) := endingOf c.pid ms

/-- `awaitEnding` of the client's process. -/
def Client.awaitEnding (c : Client) (what := "the client to end") : IO (Option Reaped) :=
  Verify.Harness.awaitEnding c.pid what

/-- Retire a client: detach (unless it is already gone), close, reap. Never
raises — a suite's cleanup must not mask the failure that got it here. -/
def Client.bye (c : Client) (sendDetach : Bool := true) : IO Unit := do
  if sendDetach then
    try
      c.detach
    catch _ =>
      pure ()
    let _ ← c.reap 600
  try
    Os.Shell.close c.fd
  catch _ =>
    pure ()
  let _ ← c.reap
  pure ()

/-- Run a one-shot verb in the home with extra environment on top of `procEnv`, under the guard of
a command (`commandMs`). Returns exit code, stdout, stderr — the three things the suites assert on.
A verb still running at the guard is killed and fails the run (`recordFailure`), whatever a check
then finds in what this returns for it, the status 137, as a shell reports a program SIGKILL
ended, and no output: no check rests on a command that never ended (`hung`).

`IO.Process.SpawnArgs.env` is processed left to right over the inherited
environment, of which `procEnv` leaves only what `passedOn` names, so `extra` last is an override
and `("K", none)` removes a variable outright. Both are load-bearing for a suite whose SUBJECT is
the environment: `Linger.Terminal.Suites.Mediation` needs `TERM` inherited as one value, as
another, and then absent entirely, and `Linger.Target.Suites.Remote` needs a `PATH` whose first
entry holds a fake `ssh`. It spawns under the launch lock (`launch`), once the linger's sockets and
state are known to be scratch (`spawnGuarded`), and reads both pipes while the verb runs. -/
def Env.cliEnv (e : Env) (extra : Array (String × Option String)) (args : Array String) :
    IO (UInt32 × String × String) := do
  let child ←
    launch
        (spawnGuarded
          { cmd := e.bin, args, cwd := some e.home, env := e.procEnv ++ extra, stdin := .null,
            stdout := .piped, stderr := .piped })
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  match ← waitOrKill child commandMs with
  | some code =>
    return (code, ← IO.ofExcept (← IO.wait out), ← IO.ofExcept (← IO.wait err))
  | none =>
    -- the reads are not waited for, since a descendant may still hold a pipe
    hung s!"linger {" ".intercalate args.toList} to end" commandMs
    recordFailure
    return (137, "", "")

/-- `Env.cliEnv` with no extra environment. -/
def Env.cli (e : Env) (args : Array String) : IO (UInt32 × String × String) := e.cliEnv #[] args

/-- Run `args` under the environment `extra` until a run takes less than `boundMs`, at most three
times: the last run's exit code and outputs, and whether one took less. A command that waits for a
lock until a deadline `boundMs` after it starts takes at least that long on every run, which load
only lengthens, so one run under the bound shows that it did not wait. -/
def Env.quickly (e : Env) (extra : Array (String × Option String)) (args : Array String)
    (boundMs : Nat) : IO ((UInt32 × String × String) × Bool) := do
  let mut last := (0, "", "")
  for _ in [0:3] do
    let start ← monotonicMs
    last ← e.cliEnv extra args
    if (← monotonicMs) < start + boundMs then
      return (last, true)
  return (last, false)

/-- `Env.cliEnv`, with each of `bytes`' variables then set to the bytes `printf` writes of its
format, as `\377` writes the byte 0xFF, so that a variable may hold bytes that are not UTF-8,
which no Lean string holds: a shell sets them and runs linger in its place, once the linger's
sockets and state are known to be scratch with them set (`printfBytes`, `guardEntries`). -/
def Env.cliBytes (e : Env) (extra : Array (String × Option String))
    (bytes : Array (String × String)) (args : Array String) : IO (UInt32 × String × String) := do
  let inherited ← (·.toList.map (·.data.toList)) <$> Os.Shell.environ
  let entries :=
    bytes.foldl
      (fun entries (name, format) =>
        let key := name.toUTF8.data.toList ++ [61]
        entries.filter (fun entry => !key.isPrefixOf entry) ++ [key ++ printfBytes format])
      (entriesWith inherited (e.procEnv ++ extra))
  guardEntries s!"linger {" ".intercalate args.toList}" e.home entries
  let sets :=
    bytes.toList.map fun (name, format) => s!"{name}=\"$(printf '{format}')\"; export {name}; "
  { e with bin := "/bin/sh" }.cliEnv extra
      (#["-c", String.join sets ++ "exec \"$0\" \"$@\"", e.bin] ++ args)

/-- The entry `name=value` of an environment whose value is `bytes`, which need not be UTF-8, as
an exec takes it: no Lean string holds one that is not. -/
def rawEntry (name : String) (bytes : List UInt8) : ByteArray :=
  (name.toUTF8.data.toList ++ [61] ++ bytes).toByteArray

/-- Type `words`, joined by spaces and ended with a newline, into session `name`'s shell under
the extra environment `extra`: a saved session is resumed first, and when no session holds the
name, a new one starts the shell `extra` names, else `/bin/sh`, in the home (`Env.home`). The status
is that of the first command that failed, else `send`'s, for a check that reads it itself. -/
def Env.typeInStatus (e : Env) (extra : Array (String × Option String)) (name : String)
    (words : Array String) : IO (UInt32 × String × String) := do
  let resumed ← e.cliEnv extra #["resume", name]
  if resumed.1 == 127 then
    let shell :=
      match (extra.find? (·.1 == "SHELL")).bind (·.2) with
      | some program => if program.isEmpty then "/bin/sh" else program
      | none => "/bin/sh"
    let started ← e.cliEnv extra #["start", name, shell]
    if started.1 != 0 then
      return started
  else if resumed.1 != 0 then
    return resumed
  e.cliEnv extra #["send", name, String.intercalate " " words.toList ++ "\n"]

/-- `Env.typeInStatus`, asserting that the typing succeeded: another status says what failed on a
line of its own and fails the run (`failed`), since the checks after it read a session the words
may never have reached. -/
def Env.typeInEnv (e : Env) (extra : Array (String × Option String)) (name : String)
    (words : Array String) : IO Unit := do
  let (code, _, err) ← e.typeInStatus extra name words
  unless code == 0 do
    failed s!"typing into {name}, exit {code}: {err.trimAscii.toString.replace "\n" "; "}"

/-- `Env.typeInEnv` with no extra environment. -/
def Env.typeIn (e : Env) (name : String) (words : Array String) : IO Unit :=
  e.typeInEnv #[] name words

/-- `linger <args>` stdout only, for the common case. -/
def Env.out (e : Env) (args : Array String) : IO String := do
  return (← e.cli args).2.1

/-- Run a one-shot verb in the home under the hang guard, or a longer one, `ms`. `none` means it was
still running when the guard expired, which it reports (`hung`).

stdin is at EOF and a guard bounds the run, so a verb that blocks on input
fails instead of hanging (Overview's `linger ls`). Both pipes are read while the verb runs:
read only after it exited, output larger than a pipe's buffer, such as a full ring's
`capture --history`, would hold it up until the deadline. It spawns under the launch lock
(`launch`), once the linger's sockets and state are known to be scratch (`spawnGuarded`). -/
def Env.cliTimeout (e : Env) (args : Array String) (ms : Nat := hangMs) :
    IO (Option (UInt32 × String × String)) := do
  let child ←
    launch
        (spawnGuarded
          { cmd := e.bin, args, cwd := some e.home, env := e.procEnv, stdin := .null,
            stdout := .piped, stderr := .piped })
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let code ← waitOrKill child ms
  match code with
  | none =>
    -- still running at the deadline, then retired: the caller reports it as a fail. The reads
    -- are not waited for, since a descendant may still hold a pipe.
    hung s!"linger {" ".intercalate args.toList} to end" ms
    return none
  | some c =>
    return some (c, ← IO.ofExcept (← IO.wait out), ← IO.ofExcept (← IO.wait err))

/-- A command a check runs while what it waits for answers nothing (`Env.heldUp`). -/
structure Ask where
  /-- The command's arguments. -/
  args : Array String
  /-- What it says on standard error as it waits. -/
  says : String
  /-- What it reads of its standard input, which then ends. -/
  input : String := ""
  /-- Extra environment on top of `procEnv`. -/
  extra : Array (String × Option String) := #[]

/-- What a command did that a check ran while what it waits for answered nothing (`Env.heldUp`). -/
structure HeldUp where
  /-- The command's arguments, in one line, for a check's label. -/
  args : String
  /-- Whether it had said once, and only once, what it says as it waits, and still ran, when what it
  waits for was let go. -/
  waited : Bool
  /-- Its exit status, none for one that outlived the hang guard. -/
  code : Option UInt32
  /-- Its standard output. -/
  out : String
  /-- Its standard error. -/
  err : String

/-- Run each command of `asks` at once, `linger` with its arguments, while what they wait for
answers nothing, which the caller holds; once each has said what it says as it waits, and `ms` have
passed, let what they wait for go with `release`, run whatever the commands did, and wait for each
to end under the hang guard: what each did, in the order of `asks`. A command that says nothing, or
that ends before the release, waited for nothing. -/
def Env.heldUp (e : Env) (asks : List Ask) (ms : Nat) (release : IO Unit) : IO (List HeldUp) := do
  let began ← monotonicMs
  let running ←
    asks.mapM fun ask => do
        let child ←
          launch
              (spawnGuarded
                { cmd := e.bin, args := ask.args, cwd := some e.home, env := e.procEnv ++ ask.extra,
                  stdin := .piped, stdout := .piped, stderr := .piped })
        let (input, rest) ← child.takeStdin
        let child : IO.Process.Child ⟨.null, .piped, .piped⟩ := rest
        -- a command that reads none of it may have ended first
        try
          input.putStr ask.input
          input.flush
        catch _ =>
          pure ()
        let said ← IO.mkRef ""
        let lines : IO Unit := do
          repeat
            let line ← child.stderr.getLine
            if line.isEmpty then
              break
            said.modify (· ++ line)
        let err ← IO.asTask lines Task.Priority.dedicated
        let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
        return (ask, child, said, err, out)
  let waited ←
    try
      for (ask, child, said, _, _) in running do
        discard <|
            await s!"linger {" ".intercalate ask.args.toList} to say that it waits"
              (return has (← said.get) ask.says || (← hasEnded child.pid))
      discard <| waitFor (began + ms - (← monotonicMs)) (return false)
      running.mapM fun (ask, child, said, _, _) => do
          return ((← said.get).splitOn ask.says).length == 2 && !(← hasEnded child.pid)
    finally
      release
  (running.zip waited).mapM fun ((ask, child, said, err, out), waited) => do
      let args := " ".intercalate ask.args.toList
      let code ← awaitProcess child s!"linger {args} to end"
      if code.isNone then
        -- the reads are not waited for, since a descendant may still hold a pipe
        return { args, waited, code, out := "", err := ← said.get }
      discard <| IO.wait err
      return { args, waited, code, out := ← IO.ofExcept (← IO.wait out), err := ← said.get }

/-- One POSIX shell word, for the `/bin/sh` scripts the suites write: a quote in it closes the
single-quoted region, emits an escaped quote and reopens it. -/
def shellQuote (s : String) : String :=
  String.ofList
    (['\''] ++ s.toList.flatMap (fun c => if c == '\'' then ['\'', '\\', '\'', '\''] else [c]) ++
      ['\''])

/-- A `/bin/sh` command that runs on while `file` exists, for a program that hears no signal: a
suite removes its directory as it ends (`Env.retire`), and what a failed check left running ends
then. -/
def whileExists (file : String) : String := s!"while [ -e {file} ]; do sleep 0.05; done"

/-- A `/bin/sh` command that waits for `file`, or until its directory `dir` is gone, as a suite's is
once it ended (`Env.retire`), so that what a failed check left waiting ends then. -/
def untilExists (dir file : String) : String :=
  s!"while [ -d {dir} ] && [ ! -e {file} ]; do sleep 0.05; done"

/-- How many bytes a flood writes in one run (`flooding`): the lines of `seq 1 20000`. -/
def floodRun : Nat := 108894

/-- As many runs of a flood (`flooding`) as hold twice `kept` bytes, the most a session's worker
keeps for a client that falls behind: once the program has written them at a client whose reader a
check holds back, the client and all that lies between it and the worker hold what they hold, and
the worker has dropped what it kept. -/
def stallRuns (kept : Nat) : Nat := 2 * kept / floodRun + 1

/-- A `/bin/sh` script, a session's program, that makes its terminal raw, makes the file
`file "ready"` and runs `reads`, and, beside it, a flood of that terminal: it waits while the file
`file "hold"` exists, then writes run after run of numbers, `floodRun` bytes each, for as long as the
file `file "flood"` exists and its terminal takes them, saying in the file `file "runs"`, by rename,
how many it has written, and then writes `mark` on a line of its own and makes the file
`file "over"`. A check makes the two files before it starts the session (`holdFlood`), removes the
first to let the flood begin and the second to end it, and removes both as it cleans up
(`endFlood`). -/
def flooding (file : String → String) (mark reads : String) : String :=
  s!"stty raw -echo; : > {file "ready"}; ({whileExists (file "hold")}; i=0; \
     while [ -e {file "flood"} ] && seq 1 20000; do i=$((i+1)); \
     echo $i > {file "runs"}.tmp && mv {file "runs"}.tmp {file "runs"}; done; \
     printf '\\r\\n{mark}\\r\\n'; : > {file "over"}) & {reads}"

/-- Make the files that hold a flood back and keep it going (`flooding`). -/
def holdFlood (file : String → String) : IO Unit := do
  for kind in ["hold", "flood"] do
    IO.FS.writeFile (file kind) ""

/-- How many runs a flood has written (`flooding`), as its file says. -/
def floodRuns (file : String → String) : IO Nat := do
  let .ok said ← (IO.FS.readFile (file "runs")).toBaseIO | return 0
  return said.trimAscii.toString.toNat?.getD 0

/-- Remove the files that hold a flood back and keep it going (`flooding`), where they are there
still, so that it ends. -/
def endFlood (file : String → String) : IO Unit := do
  for kind in ["hold", "flood"] do
    discard <| (IO.FS.removeFile (file kind)).toBaseIO

/-- The bytes a terminal gives a program that takes pastes for a paste of `text`. -/
def pasted (text : String) : String := s!"\x1b[200~{text}\x1b[201~"

/-- What the shell of a resume was given so far, which it keeps at `kept` (`Env.resumeKeeping`). -/
def keptText (kept : String) : IO String := do
  let .ok bytes ← (IO.FS.readBinFile kept).toBaseIO | return ""
  return (String.fromUTF8? bytes).getD s!"{bytes.size} bytes that are no text"

/-- Wait, under the hang guard, for the shell of a resume to have been given exactly `text`
(`keptText`). -/
def awaitKept (kept text : String) : IO Bool :=
  await s!"{kept} to hold exactly {text.quote}" (return (← keptText kept) == text)

/-- Resume the saved session `name` into a shell that keeps what it is given: it reads its terminal
raw, prints `up$ ` and takes pastes, as a shell does at its prompt, and then keeps every byte it
reads in a file, and shows it. The result is the resume's status and that file's path. With `waits`,
the shell comes to its prompt only once the caller removes the file at that path with `.gate` after
it. -/
def Env.resumeKeeping (e : Env) (name : String) (waits : Bool := false) : IO (UInt32 × String) := do
  let shell := s!"{e.dir}/keeps.sh"
  let kept := s!"{e.dir}/keeps.{name}"
  unless ← System.FilePath.pathExists shell do
    writeProgram shell
        s!"#!/bin/sh\nstty raw -echo\n{whileExists "\"$KEEPS.gate\""}\n\
          printf 'up$ \\033[?2004h'\nexec tee \"$KEEPS\"\n"
        0o700
  if waits then
    IO.FS.writeFile s!"{kept}.gate" ""
  let (rc, _, _) ← e.cliEnv #[("SHELL", some shell), ("KEEPS", some kept)] #["resume", name]
  return (rc, kept)

/-- A lowercase hexadecimal numeral's value; `none` when empty or another character appears. -/
def hexValue? (s : String) : Option Nat :=
  s.foldl
    (fun acc c =>
      acc.bind fun n =>
        if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
        else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none)
    (if s.isEmpty then none else some 0)

/-- `stty -g` settings without Darwin's PENDIN (`0x20000000`), which is kernel state: turning
ICANON back on sets it until the next read, and BSD `stty -g` prints it, so no program can
restore it. Linux `stty -g` has no `lflag=` field and passes through unchanged. -/
def withoutPendin (settings : String) : String :=
  String.intercalate ":" <|
    (settings.splitOn ":").map fun field =>
      match (field.dropPrefix? "lflag=").bind (fun hex => hexValue? hex.toString) with
      | some flags =>
        "lflag=" ++
          String.ofList (Nat.toDigits 16 (if flags.testBit 29 then flags - 0x20000000 else flags))
      | none => field

/-- The text of the file at `path`, or `""` while there is none. -/
def readText (path : System.FilePath) : IO String := do
  if ← path.pathExists then
    IO.FS.readFile path
  else
    pure ""

/-- A stream's lines, without the empty field a trailing newline leaves.

Was duplicated verbatim in two suites, each with a comment noting the other copy.
Deliberately NOT `String.Slice.lines`, which also strips a trailing `\r`: these are
pty streams full of `\r\n`, so that would be a behaviour change dressed as a
cleanup. Worth revisiting as its own measured change. -/
def lines (s : String) : List String :=
  let l := s.splitOn "\n"
  if l.getLast? == some "" then l.dropLast else l

/-- Names in this suite's state dir ending in `ext`, sorted.

Sorted because a directory read order is not defined and the failure labels print
the list; every assertion on it is about a one-element or empty list, so order never
decides one. Was `ckptNames` in one suite and `dirNames` in another — same body, one
of them hardcoding the extension. -/
def Env.dirNames (e : Env) (ext : String) : IO (List String) := do
  let entries ← System.FilePath.readDir (System.FilePath.mk e.dir)
  let names :=
    entries.toList.filterMap fun de => if de.fileName.endsWith ext then some de.fileName else none
  return names.toArray.qsort (· < ·) |>.toList

/-- The daemon log of session `name` in this state dir, empty until it exists. -/
def Env.log (e : Env) (name : String) : IO String := do
  try
    IO.FS.readFile s!"{e.dir}/logs/{name}.log"
  catch _ =>
    pure ""

/-- Wait, under the hang guard, for the log of session `name` to say `line`: a daemon's loop hands
its log's lines to a thread of its own, so that the log may say one after what it tells of. -/
def Env.awaitLog (e : Env) (name line : String) : IO Bool :=
  await s!"the log of {name} to say {line.quote}" (return has (← e.log name) line)

/-- Parse `k<TAB>v` lines into an association list: the shape of a probe's report. -/
def tabRecords (txt : String) : List (String × String) :=
  txt.splitOn "\n" |>.filterMap fun line =>
    match line.splitOn "\t" with
    | [k, v] => some (k, v)
    | _ => none

/-- Canonical text as ExactJSON reads it, within the depth linger reads: the value ExactJSON reads
of the text (`Value.reader`) when the text is that value's canonical text (`Value.render`), and else
ExactJSON's reason, or, of a text that reads but is not canonical, that it is not. -/
def readCanonical (bytes : ByteArray) : Except ExactJSON.ReadError ExactJSON.Value :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes with
  | .ok value =>
    if (ExactJSON.Value.render value).toUTF8.data == bytes.data then .ok value
    else .error ⟨0, "not the canonical text of the value it reads"⟩
  | .error e => .error e

/-- The records of a listing `linger ls --porcelain` prints: one session's record a line, its
canonical JSON read as a record (`readCanonical`, then the record's codec), each record's fields as
a row holds them (`Record.fields`); a line that is no record's canonical text is left out. -/
def listingRecords (txt : String) : List (List (String × String)) :=
  ((txt.splitOn "\n").filter (!·.isEmpty)).filterMap fun line => do
    let value ← (readCanonical line.toUTF8).toOption
    let record : Linger.Display.Listing.Record ← (ExactJSON.fromValue? value).toOption
    pure record.fields

/-- The fields of a listing's records, in order, every record's: what a listing of one session
holds, or each session's `name` in turn. -/
def records (txt : String) : List (String × String) := (listingRecords txt).flatten

/-- The most keys of the listings that lacked what a check read of them that bear on a check
(`misread`). -/
private def misreadsKept : Nat := 4

/-- Note, for the checks of this thread it bears on (`expect`), what a listing held that lacked
what a check read of it, `note`, under `key`, the session and what was read of it: the latest
note for each key, and those of the latest `misreadsKept` keys. -/
private def misread (key note : String) : IO Unit :=
  bear fun bears =>
    { bears with misreads := ((key, note) :: bears.misreads.filter (·.1 != key)).take misreadsKept }

/-- The name a human `linger ls` row lists: its first word after the attention's mark, the
state's glyph and the space after each. -/
def rowName (row : String) : String := ((String.ofList (row.toList.drop 4)).splitOn " ").headD ""

/-- Whether a listing's record is of a session whose daemon did not answer the listing: its state
`live` and its status unknown, as `Inventory.localRows` lists a session whose daemon did not
answer within its deadline (`rowStatus (.live [])`), which `status_declared` says reads `?` with
no attention. -/
def notAnswered (record : List (String × String)) : Bool :=
  record.lookup "state" == some "live" && (Linger.Display.Listing.statusOf record).state == .unknown

/-- Whether a row of a human listing reads its session's daemon as not having answered: the unknown
state's icon in its state column, after its attention's mark and a blank (`rowName`). -/
def rowNotAnswered (row : String) : Bool :=
  (row.toList.drop 2).head? == some (Linger.Display.Status.icon .unknown)

/-- Whether a porcelain listing, `out`, holds a record of one of `names`, or of any session when
`names` is empty, whose daemon did not answer it (`notAnswered`). -/
def recordsLate (names : List String) (out : String) : Bool :=
  (listingRecords out).any fun record =>
    (names.isEmpty || names.any (record.lookup "name" == some ·)) && notAnswered record

/-- Whether a human listing, `out`, holds a row of one of `names`, or of any session when `names`
is empty, whose daemon did not answer it (`rowNotAnswered`). -/
def rowsLate (names : List String) (out : String) : Bool :=
  (lines out).any fun row => (names.isEmpty || names.contains (rowName row)) && rowNotAnswered row

/-- `the daemon of a`, or `the daemons of a, b`, as a listing's wait names them, or `the daemon
of each session listed` for no names. -/
private def daemonsOf (names : List String) : String :=
  if names.isEmpty then "the daemon of each session listed"
  else s!"the daemon{if names.length == 1 then "" else "s"} of {", ".intercalate names}"

/-- Take listings, `listing`, until one is not `late`, one in which the daemon of each of `names`,
or of each session listed for no names, answered, under the hang guard, as a wait (`waitFor`,
`hung`). A listing's deadline is its own: a loaded host can delay a daemon's answer past it, and
the listing then honestly reads the session as unknown (`status_declared`), so a check that took
one listing for the session's answer would read latency as a verdict, where load changes latency,
never results. After each late listing it runs `onLate` before the next, for a check that holds a
daemon back across a listing. The result is the last listing and how many came back late; when
any did, a line of its own, which no check's line begins as, says how many. -/
def readThrough {α : Type} (names : List String) (listing : IO α) (late : α → Bool)
    (onLate : IO Unit := pure ()) : IO (α × Nat) := do
  beginWait
  let last ← IO.mkRef (← listing)
  let count ← IO.mkRef 0
  -- a look reads the listing taken before it, and takes the next only after a late one
  let look : IO Bool := do
    unless late (← last.get) do
      return true
    count.modify (· + 1)
    onLate
    last.set (← listing)
    return false
  let _ ← waitFor hangMs look
  let got ← last.get
  let answered := !late got
  -- the last listing, when it too came back late, is one more
  let n := (← count.get) + if answered then 0 else 1
  let plural := if n == 1 then "" else "s"
  if !answered then
    hung s!"a listing in which {daemonsOf names} answered, after {n} that came back unanswered"
  else if n > 0 then
    printLine s!"unanswered: {n} listing{plural} came back before {daemonsOf names} answered"
  return (got, n)

/-- A listing, `linger ls --porcelain` of every session or of one, and one session's record in
it, from a listing in which its daemon answered (`Env.reading`). -/
structure Reading where
  /-- The listing's exit status. -/
  code : UInt32
  /-- What the listing printed on stdout. -/
  out : String
  /-- What the listing printed on stderr. -/
  err : String
  /-- The session's record, `none` when the listing holds none. -/
  record : Option (List (String × String))
  /-- How many listings came back before it in which the session's daemon had not answered
  (`notAnswered`). -/
  unanswered : Nat

/-- A listing's text on one line, for a check's `FAIL` line: its lines joined by the two
characters `\n`. -/
private def oneLine (text : String) : String := "\\n".intercalate (lines text)

/-- What a reading of session `name` held, for a check that read of it what it lacked: its record's
state, status and attention, or that it has none, how many listings came back before it while its
daemon had not answered, and the whole listing, its exit status, stdout and stderr. -/
def Reading.why (r : Reading) (name : String) : String :=
  let record :=
    match r.record with
    | none => s!"no record names {name}"
    | some fields =>
      let shown (key : String) := (fields.lookup key).getD "(none)"
      s!"its record reads state {shown "state"}, status {shown "status"}, attention \
        {shown "attention"}"
  let plural := if r.unanswered == 1 then "" else "s"
  let late :=
    if r.unanswered == 0 then ""
    else s!", after {r.unanswered} listing{plural} its daemon did not answer"
  s!"{record}{late}; the listing exited {r.code}, stdout: {oneLine r.out}, stderr: \
    {oneLine r.err}"

/-- Session `name`'s record in the listing `linger <args>` prints with the extra environment
`extra` (`Env.cliEnv`), from one in which its daemon answered (`readThrough`, `recordsLate`),
running `onLate` after each that came back before: a session the listing holds no record of, or
one that is not live, is read from the first. -/
def Env.reading (e : Env) (name : String) (args : Array String)
    (extra : Array (String × Option String) := #[]) (onLate : IO Unit := pure ()) : IO Reading := do
  let ((code, out, err), unanswered) ←
    readThrough [name] (e.cliEnv extra args) (fun (_, out, _) => recordsLate [name] out) onLate
  let record := (listingRecords out).find? (·.lookup "name" == some name)
  return { code, out, err, record, unanswered }

/-- The rows of the human listing `linger <args>`, from one in which the daemon of each of `names`
that it lists answered (`readThrough`, `rowsLate`). -/
def Env.rows (e : Env) (names : List String) (args : Array String := #["ls"]) : IO (List String) :=
  (lines ·.1) <$> readThrough names (e.out args) (rowsLate names)

/-- Field `field` of a reading's record of session `name`; when it has none, what the reading held
bears on this thread's checks (`misread`). -/
def Reading.field (r : Reading) (name field : String) : IO (Option String) := do
  let value := r.record.bind (·.lookup field)
  if value.isNone then
    misread s!"{name} {field}" s!"{name} has no {field}: {r.why name}"
  return value

/-- One field of `linger ls --porcelain -- <name>`, under the extra environment `extra`
(`Env.reading`, `Reading.field`). -/
def Env.info (e : Env) (name field : String) (extra : Array (String × Option String) := #[]) :
    IO (Option String) := do
  (← e.reading name #["ls", "--porcelain", "--", name] extra).field name field

/-- One field of one session's `ls --porcelain` record (`Env.reading`, `Reading.field`). -/
def Env.field (e : Env) (name field : String) : IO (Option String) := do
  (← e.reading name #["ls", "--porcelain"]).field name field

/-- Wait, under the hang guard, for session `name` to count `n` attached clients (`await`). -/
def Env.awaitClients (e : Env) (name : String) (n : Nat) : IO Bool :=
  await s!"{name} to count {n} client{if n == 1 then "" else "s"}"
    (return (← e.info name "clients") == some (toString n))

/-- Wait, under the hang guard, for the first save of session `name` to land (`await`): its start
answers before. -/
def Env.awaitFirstSave (e : Env) (name : String) : IO Bool :=
  await s!"the first save of {name} to land" (return (← e.info name "lastsave").isSome)

/-- Wait, under the hang guard, for a capture of session `name`'s history to show `marker`
(`await`). -/
def Env.awaitCapture (e : Env) (name marker : String) : IO Bool :=
  await s!"a capture of {name} to show {marker}"
    (return has (← e.out #["capture", "--history", name]) marker)

/-- Wait, under the hang guard, for `path` to exist (`await`). -/
def awaitPath (path : System.FilePath) : IO Bool :=
  await s!"{path} to exist" (System.FilePath.pathExists path)

/-- One session's `ls --porcelain` record, from a listing in which its daemon answered
(`Env.reading`): its fields but its `name`. When the listing holds no record of it, or one whose
daemon did not answer (`notAnswered`), what the listing held bears on this thread's checks
(`misread`). -/
def Env.row (e : Env) (name : String) : IO (List (String × String)) := do
  let r ← e.reading name #["ls", "--porcelain"]
  if r.record.all notAnswered then
    misread s!"{name} status" s!"{name}'s status: {r.why name}"
  return (r.record.getD []).filter (·.1 != "name")

/-- A session's two status columns, its attention and its state, from one listing, parsed with
`Linger.Display.Listing.statusOf` rather than compared as string literals, so a renamed
constructor is a compile error in the suites that read it. -/
def Env.status (e : Env) (name : String) : IO Linger.Display.Status.Status := do
  return Linger.Display.Listing.statusOf (← e.row name)

/-- A session's state column, as `Env.status` reads it. -/
def Env.state (e : Env) (name : String) : IO Linger.Display.Status.State := do
  return (← e.status name).state

/-- A session's attention column, as `Env.status` reads it. -/
def Env.attention (e : Env) (name : String) : IO Linger.Display.Status.Attention := do
  return (← e.status name).attention

/-- Whether the process `pid` is one of this suite's own (`ownIn`): whether its environment sets
the suite's state directory or its home, or a path below one, as each daemon and each program the
suite's checks start does. -/
def Env.owns (e : Env) (pid : UInt32) : IO Bool := ownIn [e.dir, e.home] pid

/-- Send `sig` to the process `pid` through a pin (`Os.Shell.withPin`) once judged one of this
suite's own (`Env.owns`), and say whether it was sent: `false` for a process that is not the
suite's own, or that has ended. A check signals so a process the suite started and does not wait
for, a daemon, a program or a job, whose id it read: never by that id alone. -/
def Env.signalOwn (e : Env) (pid sig : UInt32) : IO Bool := do
  return (← withPin pid (e.owns pid) (·.signal sig)).getD false

/-- Whether a signal through the pin `held` ends its process: sent (`Os.Shell.Pin.signal`), and
then, within the hang guard (`await`), ended: no longer reached by the pin, as once it is reaped,
or a zombie, which keeps its id until it is reaped (`hasEnded`). -/
def signalEnds (held : Pin) (sig : UInt32) (what : String) : IO Bool := do
  unless ← held.signal sig do
    return false
  await what (return !(← held.alive) || (← hasEnded held.pid))

/-- The program of session `name`, by its `pid` field under the extra environment `extra`
(`Env.info`), pinned (`Os.Shell.pin`) once judged one of this suite's own (`Env.owns`), which the
caller closes: `none` when no daemon answers, or when the process is not the suite's own. -/
def Env.program (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Pin) := do
  let some program := (← e.info name "pid" extra).bind (·.toNat?) | return none
  if program == 0 || program > 0x7FFFFFFF then
    return none
  pin program.toUInt32 (e.owns program.toUInt32)

/-- The holder of the session `name` (`Linger.Session.Hold`), the process that keeps its program and
its terminal, pinned (`Os.Shell.pin`) once judged one of this suite's own (`Env.owns`), which the
caller closes. `linger ls` is answered over `<LINGER_DIR>/<name>.sock`, so the reply comes from this
directory's daemon. Its `pid` is the program's, and the holder is the program's parent (`procOf`),
read while the program is pinned and owned (`Env.program`), and taken only once the pin still
reaches it, so that the parent read is that program's, whose id no other process holds until it is
reaped. `none` when no daemon answers, or when the program or its parent is not the suite's own.
`getcwdOf` cannot identify it: `spawnDetached` does not chdir. Under the extra environment `extra`,
the session is the one that environment's listing names. -/
def Env.holder (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Pin) := do
  let some held ← e.program name extra | return none
  try
    let some { parent, .. } ← procOf held.pid | return none
    unless 1 < parent && parent ≤ 0x7FFFFFFF && (← held.alive) do
      return none
    pin parent.toUInt32 (e.owns parent.toUInt32)
  finally
    held.close

/-- The worker of the holder `holder`, which serves its session: its child that runs with the words
that begin a worker (`Session.talk`), found among the children Linux names in `/proc` of each thread
of a process, where one that ends meanwhile may hide another, or else among the processes `ps`
lists, every one of the host (`procOf`); `none` while it has none, as between a worker's end and the
next one's start. -/
def workerOf (holder : UInt32) : IO (Option UInt32) := do
  let works (child : UInt32) : IO Bool := do
    return ((← (cmdlineOf child).toBaseIO).toOption.getD []).contains "__work"
  let named : IO (Option UInt32) := do
    for thread in ← System.FilePath.readDir s!"/proc/{holder}/task" do
      let children ← IO.FS.readFile (thread.path / "children")
      if let some worker←
          ((children.splitOn " ").filterMap (·.toNat?.map (·.toUInt32))).findM? works then
        return some worker
    return none
  if let .ok (some worker)← named.toBaseIO then
    return some worker
  let out ←
    IO.Process.output { cmd := "ps", args := #["-A", "-o", "pid=", "-o", "ppid=", "-o", "args="] }
  return (lines out.stdout).findSome? fun line =>
      match (line.splitOn " ").filter (· != "") with
      | pid :: parent :: words =>
        if parent == toString holder && words.contains "__work" then pid.toNat?.map (·.toUInt32)
        else none
      | _ => none

/-- The processes of the daemon of a session, each pinned (`Os.Shell.pin`) once judged one of this
suite's own (`Env.owns`). -/
structure Served where
  /-- The one that keeps the session's program (`Env.holder`). -/
  holder : Pin
  /-- The one that serves the session (`workerOf`), `none` while the holder has none. -/
  worker : Option Pin

/-- The pids of the daemon's processes, the holder's first. -/
def Served.pids (s : Served) : List UInt32 := s.holder.pid :: (s.worker.map (·.pid)).toList

/-- Close the pins. -/
def Served.close (s : Served) : IO Unit := do
  if let some worker := s.worker then
    worker.close
  s.holder.close

/-- The processes of the daemon behind the session `name`, which the caller closes: `none` when no
daemon answers, or when one of the processes they are found by is not the suite's own. -/
def Env.served (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Served) := do
  let some holder ← e.holder name extra | return none
  let found : IO (Option Served) := do
    let some pid ← workerOf holder.pid | return some { holder, worker := none }
    unless ← holder.alive do
      return none
    return (← pin pid (e.owns pid)).map fun worker => { holder, worker := some worker }
  match ← found.toBaseIO with
  | .ok (some served) =>
    return some served
  | .ok none =>
    holder.close
    return none
  | .error err =>
    holder.close
    throw err

/-- A line to the keyboard of the session `name`, as an attach opens one, which the caller closes:
what is written there is typed at the session, with no worker of its between. -/
def Env.line (e : Env) (name : String) : IO UInt32 := do
  connectedOr s!"a line to '{name}'" (← unixConnect s!"{e.dir}/{name}.keys")

/-- The pid of the holder of the session `name`, its program's parent, judged one of this suite's
own while pinned: for a check that compares it, as every worker of the session keeps it. -/
def Env.holderPid (e : Env) (name : String) : IO (Option UInt32) := do
  let some holder ← e.holder name | return none
  holder.close
  return some holder.pid

/-- The daemon that serves the session `name`, pinned, which the caller closes: the worker of the
session's holder, which answers its clients, keeps its terminal's screen and saves it, or, of a
session that has no worker, its holder (`Env.served`). -/
def Env.daemon (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Pin) := do
  let some served ← e.served name extra | return none
  let some worker := served.worker | return some served.holder
  served.holder.close
  return some worker

/-- `f` with the daemon behind `name` pinned (`Env.daemon`), the pin closed after: `none` when no
daemon of the suite's own answers. -/
def Env.withDaemon {α : Type} (e : Env) (name : String) (f : Pin → IO α) : IO (Option α) := do
  let some held ← e.daemon name | return none
  try
    return some (← f held)
  finally
    held.close

/-- The pid of the daemon behind `name`, judged one of this suite's own while pinned
(`Env.daemon`): for a check that compares it, as an upgrade keeps it, or names it. A check that
signals the daemon or reads what the system tells of it does so through the pin. -/
def Env.daemonPid (e : Env) (name : String) : IO (Option UInt32) := e.withDaemon name (return ·.pid)

/-- The pids `/proc/locks` lists as holding a lock taken with `flock`, or waiting for one: on each
of its lines, the word three after the lock's kind, `FLOCK`, past its mode and its access. -/
private def flockHolders (table : String) : List Nat :=
  ((table.splitOn "\n").filterMap fun line =>
      match ((line.splitOn " ").filter (· != "")).dropWhile (· != "FLOCK") with
      | _ :: _ :: _ :: pid :: _ => pid.toNat?
      | _ => none).eraseDups

/-- The arguments a `/proc/<pid>/cmdline` holds, each ended by a NUL, as UTF-8: one that is not
reads as empty. -/
private def argsOf (bytes : ByteArray) : List String :=
  let args := bytes.toList.splitOn 0
  (if args.getLast? == some [] then args.dropLast else args).map fun arg =>
    (String.fromUTF8? (ByteArray.mk arg.toArray)).getD ""

/-- The processes a look for a daemon looks among, by pid, with their arguments. Where the host has
Linux's `/proc`, each that `/proc/locks` lists as holding a lock taken with `flock`, its arguments
read from `/proc/<pid>/cmdline` (`argsOf`): a daemon holds its name's locks, which it takes with
`flock`, from its claim, before its commit point, to its end (`Daemon.serve`), and such holders are
some tens where the host runs thousands of processes. Elsewhere, as on macOS, or where `/proc/locks`
cannot be read, every process, by the words `ps -ww -A -o pid= -o args=` prints after its pid, of
which an argument with a blank in it makes two, as none of a suite's paths has. At about 4,000
processes and a load near 400 (2026-12), `ps` took 2.8 to 4 s to list them, and `/proc/locks` listed
its holders in milliseconds. A process that ends as it is read is left out. -/
private def daemonCandidates : IO (List (UInt32 × List String)) := do
  if ← Os.Shell.procfs then
    if let .ok table← (IO.FS.readFile "/proc/locks").toBaseIO then
      let mut found := []
      for pid in flockHolders table do
        if let .ok bytes← (IO.FS.readBinFile s!"/proc/{pid}/cmdline").toBaseIO then
          found := (pid.toUInt32, argsOf bytes) :: found
      return found
  let listed ←
    IO.Process.output { cmd := "ps", args := #["-ww", "-A", "-o", "pid=", "-o", "args="] }
  return (listed.stdout.splitOn "\n").filterMap fun line =>
      match (line.splitOn " ").filter (· != "") with
      | pid :: args => pid.toNat?.map fun pid => (pid.toUInt32, args)
      | [] => none

/-- The pid of a daemon a command began whose arguments `wanted` holds of, among the candidates
(`daemonCandidates`), looked for every 50 ms under the hang guard, as the wait for `what`: a
process whose first argument is `__handed`, the linger that `Os.Shell.spawnDetached` runs, and not
the `/bin/sh` that begins it, whose own arguments carry the daemon's and which ends once it began
the daemon, so that a signal to its pid stops no daemon. -/
def begunDaemon (what : String) (wanted : List String → Bool) : IO (Option UInt32) := do
  let found ← IO.mkRef (none : Option UInt32)
  discard <|
      await what do
        let candidates ← daemonCandidates
        match candidates.find? fun (_, args) => args[1]? == some "__handed" && wanted args with
        | some (pid, _) =>
          found.set (some pid)
          return true
        | none =>
          return false
  found.get

/-- The pid of the daemon a command began for a request of the name `name` in `a`, once it runs
(`begunDaemon`): one whose arguments run `verb`, `__start` for `start`, `__resume` for `resume` and
`__daemon` for an attach, and name a report of that name in the logs directory of `a`, so that it is
no other suite's daemon of the name, of a verifier that runs at the same time. -/
def requestDaemon (a : Env) (verb name : String) : IO (Option UInt32) :=
  begunDaemon s!"the daemon of {verb} {name} to run" fun args =>
    args.contains verb && args.any (·.startsWith s!"{a.dir}/logs/{name}.start-")

/-- `f` with the daemon a command began for a request of the name `name` in `e`, which runs `verb`
(`requestDaemon`), pinned once judged one of this suite's own (`Env.owns`), the pin closed after:
`none` when none comes to run or no pin reaches it. Such a daemon answers no listing before it
listens, so that `Env.withDaemon` does not find one that its first write holds. -/
def Env.withBegun {α : Type} (e : Env) (verb name : String) (f : Pin → IO α) : IO (Option α) := do
  let some pid ← requestDaemon e verb name | return none
  let some held ← pin pid (e.owns pid) | return none
  try
    return some (← f held)
  finally
    held.close

/-- Wait, under the hang guard, for the session with the ID `id` to have let its name go: nothing
at its socket's path and neither lock of the ID held (`Os.Shell.lockHeld`, which creates no file),
as its holder leaves them, the last thing it does, after its worker ended (`Env.daemonPid`). A check
that puts a fixture in the session's place, which binds that path, or that looks at what the ending
left, waits for this, and not for the worker's end. The ID is the name a session was started under
where no session held that name before; for any other session, wait for its holder to end
(`Env.holderPid`). -/
def Env.letGo (e : Env) (id : String) : IO Bool :=
  await s!"the holder of {id} to let its socket and its locks go" do
    return !(← System.FilePath.pathExists s!"{e.dir}/{id}.sock") &&
        !(← lockHeld s!"{e.dir}/{id}.lock") &&
        !(← lockHeld s!"{e.dir}/.locks/{id}.lock")

/-- What `/proc/<pid>/<file>` holds of the daemon behind `name`, read while it is pinned
(`Env.daemon`) and kept only once the pin still reaches it, so that it is that daemon's. -/
def Env.daemonRecord (e : Env) (name file : String) : IO String := do
  let some held ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let record ← IO.FS.readFile s!"/proc/{held.pid}/{file}"
    unless ← held.alive do
      throw (IO.userError s!"the daemon of '{name}' ended while its {file} was read")
    return record
  finally
    held.close

/-- `whileStopped` with the daemon behind `name` pinned (`Env.daemon`), the pin closed after: `none`
when no daemon of the suite's own answers. -/
def Env.whileDaemonStopped {α : Type} (e : Env) (name : String) (ms : Nat) (action : IO α) :
    IO (Option (Hold α)) := e.withDaemon name (whileStopped · ms action)

/-- The peak resident set of the daemon behind `name`, in KiB: `VmHWM` from `/proc`.
`none` on a platform without `/proc`; where it exists, a daemon or field that cannot
be read is an error rather than an unmeasured pass. -/
def Env.daemonPeakKb (e : Env) (name : String) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/status" do
    return none
  let status ← e.daemonRecord name "status"
  let peak :=
    (lines status).findSome? fun line =>
      (line.dropPrefix? "VmHWM:").bind fun rest =>
        ((rest.toString.split Char.isWhitespace).toStringList.filter (· != "")).head?.bind
          String.toNat?
  match peak with
  | some kb =>
    return some kb
  | none =>
    throw (IO.userError s!"no VmHWM line for the daemon of '{name}'")

/-- The daemon behind `name`'s write(2) calls so far: `syscw` from `/proc/<pid>/io`.
`none` where `/proc/self/io` is absent, as without `/proc` or without per-task I/O
accounting; where it exists, an unreadable record is an error. -/
def Env.daemonWrites (e : Env) (name : String) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/io" do
    return none
  let io ← e.daemonRecord name "io"
  match
    (lines io).findSome? fun line =>
      (line.dropPrefix? "syscw:").bind (·.toString.trimAscii.toString.toNat?) with
  | some n =>
    return some n
  | none =>
    throw (IO.userError s!"no syscw line for the daemon of '{name}'")

/-- Why this host shows no process's opt-out of transparent huge pages, `none` where it shows it:
Linux's `/proc` status tells it as `THP_enabled` on a kernel with them, which shows
`/sys/kernel/mm/transparent_hugepage`. -/
def hugePagesUnshown : IO (Option String) := do
  unless ← System.FilePath.pathExists "/proc/self/status" do
    return some "no /proc"
  unless ← System.FilePath.isDir "/sys/kernel/mm/transparent_hugepage" do
    return some "no transparent huge pages"
  return none

/-- The value of the line `key` of a `/proc` record, trimmed: `none` where it has no such line. -/
def procField (record key : String) : Option String :=
  (lines record).findSome? fun line =>
    (line.dropPrefix? s!"{key}:").map (·.toString.trimAscii.toString)

/-- What a check of an opt-out of transparent huge pages read, for its name: `read`, or why this
host shows nothing to read (`hugePagesUnshown`). -/
def hugePagesSaid (unshown : Option String) (read : String) : String :=
  match unshown with
  | some why => s!"skipped: {why}"
  | none => read

/-- The fields of a `stat` record of `/proc` from its third, the state, on. -/
private def statOf (stat : String) : List String :=
  -- The parenthesized command name may hold spaces; the fields after it start at state.
  (((stat.splitOn ")").getLastD "").splitOn " ").filter (· != "")

/-- The fields of `/proc/<pid>/stat` from its third, the state, on. -/
private def statFields (pid : UInt32) : IO (List String) := do
  return statOf (← IO.FS.readFile s!"/proc/{pid}/stat")

/-- What process `pid` and the children it has reaped have used, from one read of
`/proc/<pid>/stat`: its CPU milliseconds and theirs, in USER_HZ ticks of 10 ms, and their minor
faults, a count that a child raises however little CPU it is charged. `none` on a platform without
`/proc`; where it exists, an unreadable record is an error rather than an unmeasured pass. -/
def processUsage (pid : UInt32) : IO (Option (Nat × Nat × Nat)) := do
  unless ← System.FilePath.pathExists "/proc/self/stat" do
    return none
  let fields ← statFields pid
  -- cminflt is field 11, and utime, stime, cutime and cstime are fields 14 to 17; state is field 3.
  match fields[8]?.bind String.toNat?, ((fields.drop 11).take 4).mapM String.toNat? with
  | some cminflt, some [utime, stime, cutime, cstime] =>
    return some ((utime + stime) * 10, (cutime + cstime) * 10, cminflt)
  | _, _ =>
    throw (IO.userError s!"unreadable /proc/{pid}/stat")

/-- The user-mode CPU milliseconds of process `pid`, from the utime of `/proc/<pid>/stat` in
USER_HZ ticks of 10 ms; `none` on a platform without `/proc`, and an error where it exists but
cannot be read. -/
def processUserMs (pid : UInt32) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/stat" do
    return none
  -- utime is field 14; state is field 3.
  match (← statFields pid)[11]?.bind String.toNat? with
  | some utime =>
    return some (utime * 10)
  | none =>
    throw (IO.userError s!"unreadable /proc/{pid}/stat")

/-- The user-mode CPU milliseconds of each thread of the daemon behind `name`, by thread id, from
the utime of `/proc/<pid>/task/<tid>/stat` in USER_HZ ticks of 10 ms, read while it is pinned
(`Env.daemon`); `none` on a platform without `/proc`. A thread that ends while they are read is
left out. -/
def Env.daemonThreadsUserMs (e : Env) (name : String) : IO (Option (List (String × Nat))) := do
  unless ← System.FilePath.pathExists "/proc/self/stat" do
    return none
  let some held ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let mut threads := []
    for t in ← System.FilePath.readDir s!"/proc/{held.pid}/task" do
      try
        let stat ← IO.FS.readFile s!"/proc/{held.pid}/task/{t.fileName}/stat"
        -- utime is field 14; state is field 3.
        if let some utime := (statOf stat)[11]?.bind String.toNat? then
          threads := threads ++ [(t.fileName, utime * 10)]
      catch _ =>
        pure ()
    unless ← held.alive do
      throw (IO.userError s!"the daemon of '{name}' ended while its threads were read")
    return some threads
  finally
    held.close

/-- SIGKILL the daemon's processes, the session `name`'s, through their pins, leaving its socket as
a real crash does: whether each was signalled, and is gone after. The worker stops first
(`sigstop`), so that it does not outlive its holder by the save it then makes: a crash takes both at
once, and makes none. -/
def Served.crash (s : Served) (name : String) : IO Bool := do
  -- SIGKILL: no cleanup, no checkpoint drop — a crash, not an exit; the holder is the job of a
  -- shell that has ended (init's child, not ours), so init reaps a SIGKILLed one, and then its
  -- worker, which the pins then no longer reach
  if let some worker := s.worker then
    discard <| worker.signal sigstop
  let ended ← signalEnds s.holder sigkill s!"the holder of '{name}', killed, to be gone"
  let some worker := s.worker | return ended
  return (← signalEnds worker sigkill s!"the worker of '{name}', killed, to be gone") && ended

/-- SIGKILL the daemon behind `name` (`Served.crash`): `true` iff a daemon was found, pinned as the
suite's own, signalled, and is gone after. The listing path—not the test harness—must classify and
safely clean the stale socket. -/
def Env.crashDaemon (e : Env) (name : String) : IO Bool := do
  let some served ← e.served name | return false
  try
    served.crash name
  finally
    served.close

/-- A linger command that runs beside its check, which reads what the command says on its standard
error while it runs (`Env.beside`). -/
structure Beside where
  /-- The command. -/
  child :
    IO.Process.Child { stdin := .null, stdout := .null, stderr := .piped : IO.Process.StdioConfig }
  /-- What it has said, whole lines. -/
  said : IO.Ref String
  /-- Its exit status, once a look found that it had ended. -/
  code : IO.Ref (Option UInt32)
  /-- What reads its standard error to the end. -/
  reader : Task (Except IO.Error Unit)

/-- Read what `child`, a linger command, says while it runs. -/
private def besideOf
    (child :
      IO.Process.Child
        { stdin := .null, stdout := .null, stderr := .piped : IO.Process.StdioConfig }) :
    IO Beside := do
  let said ← IO.mkRef ""
  let reader ←
    IO.asTask
        (do
          repeat
            let line ← child.stderr.getLine
            if line.isEmpty then
              break
            said.modify (· ++ line))
        Task.Priority.dedicated
  return { child, said, code := ← IO.mkRef none, reader }

/-- Run `linger args` beside the check, in the home, with `extra` environment on top of `procEnv`, as
`Env.cliEnv` runs a command it waits for. -/
def Env.beside (e : Env) (args : Array String) (extra : Array (String × Option String) := #[]) :
    IO Beside := do
  besideOf
      (←
        launch
            (spawnGuarded
              { cmd := e.bin, args, cwd := some e.home, env := e.procEnv ++ extra, stdin := .null,
                stdout := .null, stderr := .piped }))

/-- Send what comes on a pipe to the session `name`, `linger send name -` beside the check, as
`Env.beside` runs a command: the end of the pipe to write to, whose last use ends the send's input,
and the send. -/
def Env.sending (e : Env) (name : String) : IO (IO.FS.Handle × Beside) := do
  let child ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["send", name, "-"], cwd := some e.home, env := e.procEnv,
            stdin := .piped, stdout := .null, stderr := .piped })
  let (input, child) ← child.takeStdin
  return (input, ← besideOf child)

/-- The exit status and standard error of a send of `total` bytes to the session `name` that heard
`heard` of its keyboard, as linger's client answers and says it (`Linger.App.client.send`,
`Linger.App.client.sendSays`) and the command line renders that. -/
def sendAnswer (name : String) (total : Nat) (heard : Linger.App.Send.Heard) : UInt32 × String :=
  (Linger.App.cli.code (Linger.App.cli.answer (Linger.App.client.send total heard)),
    String.join
      ((Linger.App.client.sendSays name total heard).map fun text =>
        Linger.App.cli.render { text }))

/-- Whether the command has ended: its exit status is then kept. -/
def Beside.ended (b : Beside) : IO Bool := do
  if (← b.code.get).isNone then
    b.code.set (← b.child.tryWait)
  return (← b.code.get).isSome

/-- Wait for the command to say `text`, under the hang guard: false once it ended without it. -/
def Beside.says (b : Beside) (text : String) : IO Bool := do
  discard <|
      await s!"a command beside its check to say {text.quote} or to end"
        (return has (← b.said.get) text || (← b.ended))
  return has (← b.said.get) text

/-- Wait for the command to end, under the hang guard, after which it is killed and the wait for
`what` is reported (`hung`): its exit status, or none then, and all it said. -/
def Beside.finish (b : Beside) (what : String) : IO (Option UInt32 × String) := do
  if (← b.code.get).isNone then
    b.code.set (← awaitProcess b.child what)
  if (← b.code.get).isSome then
    discard <| IO.wait b.reader
  return (← b.code.get, ← b.said.get)

/-- What `linger kill` says once it has waited for the session `name` to end
(`Linger.App.Kill.says`). -/
def killWaits (name : String) : String := (Linger.App.client.killSays name .asked).getD ""

/-- What `Env.endByForce` saw. -/
structure Forced where
  /-- The first kill's exit status, none for one that never ended. -/
  first : Option UInt32
  /-- Whether the first kill said that it waits for the session to end, before a second came. -/
  waited : Bool
  /-- The second kill's exit status, none when the first ended the session by itself. -/
  second : Option UInt32
  /-- How long the second kill took, in milliseconds. -/
  ms : Nat

/-- End the session `name` whatever its program does of a hang-up: `linger kill` asks the program to
end and waits for it, and, once it says that it waits, a second one ends the program by force
(`Session.Stop.askOf`). Each name comes after `--`, which ends the options, so that a name that
starts with `-` is a name. -/
def Env.endByForce (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO Forced := do
  let kill ← e.beside #["kill", "--", name] extra
  let waited ← kill.says (killWaits name)
  let began ← monotonicMs
  let second ←
    if ← kill.ended then
      pure none
    else
      some <$> (·.1) <$> e.cliEnv extra #["kill", "--", name]
  let ms := (← monotonicMs) - began
  let (first, _) ← kill.finish s!"the kill of {name} to end"
  return { first, waited, second, ms }

/-- End every session named here (`Env.endByForce`), ignoring "no such session". -/
def Env.killAll (e : Env) (names : Array String) : IO Unit := do
  for n in names do
    discard <| e.endByForce n

/-- Every entry below `dir`, at any depth, each with its type, never through a symbolic link: a
link is an entry of its own, and a directory it names is not entered, so the walk stays inside
`dir` and ends. An entry that vanishes, or a directory that cannot be read, is left out. -/
def entriesBelow (dir : System.FilePath) : IO (Array (System.FilePath × IO.FS.FileType)) := do
  let mut pending := #[dir]
  let mut found := #[]
  repeat
    let some next := pending.back? | break
    pending := pending.pop
    let entries ←
      try
        next.readDir
      catch _ =>
        pure #[]
    for entry in entries do
      if let .ok metadata← entry.path.symlinkMetadata.toBaseIO then
        found := found.push (entry.path, metadata.type)
        if metadata.type == .dir then
          pending := pending.push entry.path
  return found

/-- The last `keep` lines of each daemon log below `dir`, a regular `*.log` file of a `logs`
directory, printed as `  log <path>: <line>`, so that what a red run's daemons said outlives the
directory the run removes. No such line begins a check's `PASS`, `FAIL` or `SKIP`. -/
def printLogs (dir : System.FilePath) (keep : Nat := 20) : IO Unit := do
  let logs :=
    (← entriesBelow dir).filter fun (path, type) =>
      type == .file && path.extension == some "log" && path.parent.bind (·.fileName) == some "logs"
  for (path, _) in logs.qsort (·.1.toString < ·.1.toString) do
    let text ←
      try
        IO.FS.readFile path
      catch _ =>
        pure ""
    let shown := lines text
    for line in shown.drop (shown.length - keep) do
      IO.println s!"  log {path}: {line}"

/-- The lock files below `dir` that a process holds: each `*.lock` file, a name's, a checkpoint's
or the names directory's, whose lock is not free (`lockFree`). -/
def heldLocks (dir : System.FilePath) : IO (List System.FilePath) := do
  let mut held := []
  for (path, type) in ← entriesBelow dir do
    if type == .file && path.extension == some "lock" then
      unless ← lockFree path.toString do
        held := path :: held
  return held.reverse

/-- End every session whose socket is in this state dir or a directory below it (`Env.endByForce`),
in the namespace of the directory its socket is in, by the name its ID shows there: an entry of that
directory's `names/` that holds the ID, else the ID itself, which every session whose name is its
ID has; then wait, under the hang guard, until no process holds a lock below the directory, which
a daemon lets go only after the last path it makes there, its end record and its lock files'
fate among them (`Paths.withSessionLockHeld`): a directory removed while a daemon still ended
would be made again by its next path, as `burst.end` once remade the serve suite's. Best effort:
a session that is already gone, or a kill that fails, does not stop the others. -/
def Env.endSessions (e : Env) : IO Unit := do
  for (socket, _) in (← entriesBelow (System.FilePath.mk e.dir)).filter (·.2 == .other) do
    let some id := (socket.fileName.bind (·.dropSuffix? ".sock")).map (·.toString) | continue
    let dir := (socket.parent.getD (System.FilePath.mk e.dir)).toString
    let entries ←
      try
        (← System.FilePath.readDir s!"{dir}/names").toList.filterMapM fun entry => do
            if entry.fileName.startsWith "." then
              return none
            return some ((← IO.FS.readFile entry.path).trimAscii.toString, entry.fileName)
      catch _ =>
        pure []
    try
      discard <| e.endByForce ((entries.lookup id).getD id) #[("LINGER_DIR", some dir)]
    catch _ =>
      pure ()
  discard <|
      await s!"every process of {e.dir} to let its locks go"
        (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)

/-- Retire the suite's state directory, whatever the run found: end every session whose socket
is in it (`endSessions`), print its daemons' logs when the run is `red` (`printLogs`), and remove
it, a directory `Env.make` made (`makeOwn`), so that the removal reaches only what this process
made. A directory supplied through `LINGER_TEST_DIR` is the caller's, and is left as it is. -/
def Env.retire (e : Env) (red : Bool) : IO Unit := do
  if (← IO.getEnv "LINGER_TEST_DIR").isSome then
    return
  e.endSessions
  if red then
    printLogs (System.FilePath.mk e.dir)
  try
    IO.FS.removeDirAll (System.FilePath.mk e.dir)
  catch err =>
    IO.eprintln s!"could not remove {e.dir}: {err}"

/-- Print the verdict line through `finish`, retire the suite's state directory (`Env.retire`),
and return the process code.

Takes the `Env` so the exit point the PTY suites already go through is also where their state
directory is retired, green or red: a cleanup a new suite must remember to call is a cleanup that
will be forgotten. A red run prints what its daemons logged first, and its check lines say what
failed; keeping a red run's directory for the post-mortem instead had left 142 of the identity
suite's alone in `/tmp`, as one directory per run of ten suites had left 538 before a green run
removed its own.

Suites without a state directory end with `finish` itself. The single exception is
`Verify/Coverage.lean`, a meta command outside this harness that prints its own
`FAILURES:` line, so it must be edited alongside `finish` if the contract changes. -/
def verdict (e : Env) : IO UInt32 := do
  let code ← finish
  e.retire (code != 0)
  return code

/-- Run one suite in a fresh state dir and return its `verdict`.

A body that throws aborts the suite, and its directory is retired before the exception
propagates (`Env.retire`), so an aborted run leaves no daemon behind (aborted Resume runs used to
leave `linger __daemon geom` alive for minutes) and no directory. A dir supplied through
`LINGER_TEST_DIR` is the caller's, so its sessions are left alone. -/
def Env.suite (slug : String) (body : Env → IO Unit) : IO UInt32 := do
  let e ← Env.make slug
  try
    body e
  catch err =>
    e.retire true
    throw err
  verdict e

/-! ## JSON as the suites write and read it -/

/-- JSON as a suite writes and reads it: an object's members in any order, which its text lists by
increasing key, as ExactJSON's canonical text does (`Json.render`). -/
inductive Json where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | str (value : String)
  | arr (items : List Json)
  | obj (members : List (String × Json))
  deriving Inhabited

mutual
/-- A suite's JSON as ExactJSON's value, each object's members by increasing key, the first of
each key (`Value.tableOf`). -/
def Json.value : Json → ExactJSON.Value
  | .null => .null
  | .bool value => .boolean value
  | .int value => .integer value
  | .str value => .string value
  | .arr items => .array (Json.values items).toArray
  | .obj members => .tableOf (Json.memberValues members)
/-- Each item as ExactJSON's value. -/
def Json.values : List Json → List ExactJSON.Value
  | [] => []
  | item :: rest => item.value :: Json.values rest
/-- Each member as ExactJSON's value. -/
def Json.memberValues : List (String × Json) → List (String × ExactJSON.Value)
  | [] => []
  | (key, item) :: rest => (key, item.value) :: Json.memberValues rest
end

mutual
/-- ExactJSON's value as a suite reads it; a decimal reads as `null`, which no linger text holds. -/
def Json.ofValue : ExactJSON.Value → Json
  | .null => .null
  | .boolean value => .bool value
  | .integer value => .int value
  | .decimal _ => .null
  | .string value => .str value
  | .array ⟨items⟩ => .arr (Json.ofValues items)
  | .table members => .obj (Json.ofMembers members)
/-- Each item as a suite reads it. -/
def Json.ofValues : List ExactJSON.Value → List Json
  | [] => []
  | item :: rest => Json.ofValue item :: Json.ofValues rest
/-- Each member as a suite reads it. -/
def Json.ofMembers {lo : Option String} : ExactJSON.Members lo → List (String × Json)
  | .nil => []
  | .cons key _ item rest => (key, Json.ofValue item) :: Json.ofMembers rest
end

/-- A suite's JSON as canonical text, ExactJSON's (`Value.render`). -/
def Json.render (value : Json) : String := ExactJSON.Value.render value.value

/-- Canonical text as a suite's JSON, read as ExactJSON reads canonical text, within the depth linger
reads (`readCanonical`), or ExactJSON's reason: a suite reads every line linger writes so, which
holds it to writing canonical text. -/
def Json.parse (text : String) : Except String Json :=
  match readCanonical text.toUTF8 with
  | .ok value => .ok (Json.ofValue value)
  | .error e => .error e.text

/-- The member `key` of an object, the first under it. -/
def Json.member? (key : String) : Json → Option Json
  | .obj members => members.lookup key
  | _ => none

/-- A string's text. -/
def Json.text? : Json → Option String
  | .str value => some value
  | _ => none

end Verify.Harness
