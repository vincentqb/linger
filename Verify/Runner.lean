module

import Verify.Harness

public section

namespace Verify.Runner

open Verify.Harness (below setsIn ownIn)

/-- The words a linger process serves a session under, after its program, any `__handed` and any
`__dirs`: its daemon's, whatever started it, its worker's, and those of the image the upgrade of a
daemon of a linger up to step 606 carries it over to. -/
def daemonVerbs : List String := ["__daemon", "__start", "__resume", "__work", "__upgraded"]

/-- Whether a scratch directory's name carries one of `pids`, as each suite names the directories
it creates with its own pid: `linger-<slug>-<pid>` for its state directory (`Env.make`) and
`linger-<slug>-<pid>-<suffix>` for one `mktemp` makes. -/
def carries (pids : List UInt32) (name : String) : Bool :=
  name.startsWith "linger-" &&
    ((name.splitOn "-").drop 1).any fun part => pids.any (toString · == part)

/-- What a run of suites can leave behind, as one look sees it: the `linger-*` directories under
the scratch roots, `Verify.Harness.tempRoot` and `Verify.Harness.socketRoot`, and the processes
that serve a session, each its pid and command line. -/
structure Left where
  /-- The paths of the scratch directories. -/
  dirs : List String
  /-- The daemons: each pid and command line. -/
  daemons : List (Nat × String)

/-- The scratch directories: the `linger-*` directories under the scratch roots,
`Verify.Harness.tempRoot` and `Verify.Harness.socketRoot`, each its path. -/
def scratchDirs : IO (List String) := do
  let mut dirs := []
  for root in [← Verify.Harness.tempRoot, Verify.Harness.socketRoot] do
    let entries ←
      try
        root.readDir
      catch _ =>
        pure #[]
    for entry in entries do
      if entry.fileName.startsWith "linger-" then
        if let .ok metadata← entry.path.symlinkMetadata.toBaseIO then
          if metadata.type == .dir then
            dirs := entry.path.toString :: dirs
  return dirs.eraseDups

/-- One look at what is left: the scratch directories (`scratchDirs`), and the daemons whose
program is `linger` or lies in a scratch directory `ours` names, from one `ps` read, as on Linux
and macOS alike. -/
def Left.look (linger : String) (ours : String → Bool) : IO Left := do
  let dirs ← scratchDirs
  let out ← IO.Process.output { cmd := "ps", args := #["-e", "-ww", "-o", "pid=,args="] }
  let daemons :=
    (out.stdout.splitOn "\n").filterMap fun line =>
      match (line.split Char.isWhitespace).toStringList.filter (· != "") with
      | pid :: program :: args =>
        if
            args.any daemonVerbs.contains &&
              (program == linger || (program.splitOn "/").any ours) then
          pid.toNat?.map (·, line.trimAscii.toString)
        else none
      | _ => none
  return { dirs, daemons }

/-- What `after` holds that `before` did not: the scratch directories whose names `ours` says a
suite of the run created, and every daemon. -/
def Left.since (before after : Left) (ours : String → Bool) : Left :=
  {
    dirs :=
      after.dirs.filter fun dir =>
        !before.dirs.contains dir && ours ((System.FilePath.mk dir).fileName.getD ""),
    daemons := after.daemons.filter fun (pid, _) => !before.daemons.any (·.1 == pid) }

/-- Whether the command line `line`, as `ps` prints it, or the directory `cwd` names the directory
`dir` or a path below it (`below`): `cwd`, or a word of `line`, split at blanks, quotes, `=` and
`:`, as a shell's script and a variable's setting spell paths. -/
def names (dir line cwd : String) : Bool :=
  let words := line.split fun c => c.isWhitespace || c == '\'' || c == '"' || c == '=' || c == ':'
  below dir cwd || words.toStringList.any (below dir)

/-- The processes whose command line or directory names one of `dirs` (`names`), but this one,
each its pid and command line, from one `ps` read, as on Linux and macOS alike, with each one's
directory where the host tells it through `/proc`, as Linux does (`Os.Shell.dirOf`), one that was
removed by the path it had, without the ` (deleted)` Linux puts after it. A look, which ends
nothing: a person's own process names such a directory too, as a shell does whose command line or
directory is there. -/
def naming (dirs : List String) : IO (List (Nat × String)) := do
  let me := (← Os.Shell.getpid).toNat
  let out ← IO.Process.output { cmd := "ps", args := #["-e", "-ww", "-o", "pid=,args="] }
  let mut found := []
  for line in out.stdout.splitOn "\n" do
    let words := (line.split Char.isWhitespace).toStringList.filter (· != "")
    let some pid := words.head?.bind (·.toNat?) | continue
    if pid == 0 || pid == me || pid > 0x7FFFFFFF then
      continue
    let dir ← Os.Shell.dirOf pid.toUInt32
    let cwd :=
      if dir.endsWith " (deleted)" then String.ofList (dir.toList.take (dir.length - 10)) else dir
    if dirs.any (names · line cwd) then
      found := (pid, line.trimAscii.toString) :: found
  return found.reverse

/-- The processes a suite whose directories are `dirs` started and left running, but this one,
each its pid and command line, from one `ps` read. Where the host tells a process's environment
through `/proc`, as Linux does, each one whose environment sets one of `settings` there (`setsIn`),
as each process the suite started has them (`Verify.Harness.onAllowlist`,
`Verify.Harness.Env.procEnv`): its daemons, its helpers, the commands it ran and its sessions'
programs. Elsewhere each one whose parent ended, so that `init` took it over, as each daemon is
once it began and, as macOS gives an orphan to `launchd`, each other once the suite ended, and
whose words name one of `dirs` (`names`). Neither its words nor its directory make a person's own
process one of these, as a shell's whose command line or directory names such a directory: its
environment is the person's session's, and its parent lives. -/
def startedIn (dirs : List String) : IO (List (Nat × String)) := do
  let me := (← Os.Shell.getpid).toNat
  let procfs ← Os.Shell.procfs
  let out ← IO.Process.output { cmd := "ps", args := #["-e", "-ww", "-o", "pid=,ppid=,args="] }
  let mut found := []
  for line in out.stdout.splitOn "\n" do
    let words := (line.split Char.isWhitespace).toStringList.filter (· != "")
    let some pid := words.head?.bind (·.toNat?) | continue
    if pid == 0 || pid == me || pid > 0x7FFFFFFF then
      continue
    let started ←
      if procfs then
        try
          pure (setsIn dirs (← IO.FS.readBinFile s!"/proc/{pid}/environ"))
        catch _ =>
          pure false
      else
        pure ((words.drop 1).head? == some "1" && dirs.any (names · line ""))
    if started then
      found := (pid, line.trimAscii.toString) :: found
  return found.reverse

/-- Whether the process `pid` is one that `startedIn` tells a suite whose directories are `dirs`
started, asked of it alone: where `/proc` tells its environment, whether that sets one of the
settings there (`Verify.Harness.ownIn`); elsewhere, whether `init` took it over and its words name
one of them (`names`). The judgement of the pin through which `endStarted` signals it. -/
def startedAs (dirs : List String) (pid : UInt32) : IO Bool := do
  if ← Os.Shell.procfs then
    return ← ownIn dirs pid
  let out ← IO.Process.output { cmd := "ps", args := #["-o", "ppid=,args=", "-p", toString pid] }
  let line := out.stdout.trimAscii.toString
  let words := (line.split Char.isWhitespace).toStringList.filter (· != "")
  return out.exitCode == 0 && words.head? == some "1" && dirs.any (names · line "")

/-- End each process a suite whose directories are `dirs` started and left running (`startedIn`),
with SIGKILL through a pin (`Os.Shell.pin`) judged as `startedIn` judged it (`startedAs`), again
under the hang guard (`Verify.Harness.hangMs`) until none is left: what a suite a signal ended left
that its own cleanup would have ended, as a daemon held in the open of a FIFO a check made, which
nothing opens once the check is gone, a helper that feeds one, or a command that waits for a
daemon, so that no process the suite started outlives it. A process that ended, whose pid another
process may then hold, is signalled no more: where the host has pidfds the pin was opened before
the judgement, and elsewhere the judgement is made again just before kill(2). -/
def endStarted (dirs : List String) : IO Unit := do
  if dirs.isEmpty then
    return
  discard <|
      Verify.Harness.waitFor Verify.Harness.hangMs do
        let left ← startedIn dirs
        for (pid, _) in left do
          try
            discard <|
                Os.Shell.withPin pid.toUInt32 (startedAs dirs pid.toUInt32) fun held =>
                  held.signal Os.Shell.sigkill
          catch _ =>
            pure ()
        return left.isEmpty

/-- Run independent suites in separate processes, with at most four alive.
The caller supplies the only assertion-count inventory: each suite's name, how many
checks it reports and how many of those say `SKIP`, which the platform could not
measure (`Verify.Harness.expectMeasured`); the rest must say `PASS`. Each process keeps
its combined output in its own log; ordinary `spawn` preserves inherited SIGINT.
Wait for every started suite even when another fails. Of one a signal ended, which neither its
own cleanup nor its `Verify.Harness.onAllowlist` reaches any more, end each process it started and
left running (`endStarted`), as its directories, those whose names carry its pid (`carries`), tell
them, and remove its directory (`Verify.Harness.processRootOf`), once a rename has shown that it is
the user's own.

With `checkLeaks`, the run also fails when it leaves anything behind that it did not find: a
scratch directory a suite created (`carries`, of its pid), or a daemon running this checkout's
`linger`, or a program in such a directory, as the upgrade suite's copy is; a daemon may take a
moment to exit once it has let its name go, so the run waits for one under the hang guard
(`Verify.Harness.hangMs`), and a daemon that outlives it is left running. Only one
run of a checkout's suites checks at a time, as one writer works in a tree, and a run in another
checkout names its directories with its own suites' pids and runs its own `linger`. -/
def run (binary : String) (args : Array String) (logDir : System.FilePath)
    (specs : List (String × Nat × Nat)) (checkLeaks : Bool := false) : IO UInt32 := do
  let names := specs.map (·.1)
  if
      specs.isEmpty || names.eraseDups.length != names.length ||
        specs.any
          (fun (name, count, skips) =>
            name.isEmpty || !name.toList.all (fun c => c.isAlphanum || c == '-') || count == 0 ||
              skips ≥ count) then
    IO.eprintln
        "suites: expected distinct suite names with positive check counts, fewer of them skipped"
    return 2
  if (← IO.getEnv "LINGER_TEST_DIR").isSome then
    IO.eprintln
        "suites: concurrent suites require separate state directories; unset LINGER_TEST_DIR"
    return 2
  -- every suite runs the `linger` its state directory's `Env.make` names, from this directory
  let linger := ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString
  let before ← Left.look linger fun _ => false
  let started ← IO.mkRef ([] : List UInt32)
  let suite (name : String) (expected skips : Nat) : IO (String × Bool × Nat) := do
    let start ← IO.monoMsNow
    let log := logDir / s!"linger-{name}.out"
    -- Redirect in the child, not global Lean streams. All arguments remain
    -- argv elements, and exec keeps the process and signal disposition.
    let child ←
      IO.Process.spawn
          { cmd := "sh"
            args := #["-c", "exec \"$@\" > \"$0\" 2>&1", log.toString, binary] ++ args ++ #[name] }
    started.modify (child.pid :: ·)
    let code ← child.wait
    -- a signal ended the suite, as `wait` reports 128 and its number, before its `onAllowlist`
    -- removed its directory, which a later process of its pid would refuse: `/tmp` is sticky, so
    -- that a rename there moves only an entry of the user's own, the suite's directory, which
    -- nobody else can change, and refuses another user's, whose entries that user could swap
    -- for links as a removal reads them
    if code ≥ 128 then
      endStarted <|
          (← scratchDirs).filter fun dir =>
            carries [child.pid] ((System.FilePath.mk dir).fileName.getD "")
      let root := Verify.Harness.processRootOf child.pid
      let held := System.FilePath.mk s!"{root}-left"
      if let .ok true← (Os.Shell.renameNew root.toString held.toString).toBaseIO then
        if (← held.symlinkMetadata).type == .dir then
          IO.FS.removeDirAll held
        else
          IO.FS.removeFile held
    let text ← IO.FS.readFile log
    let lines := Verify.Harness.lines text
    let count := (lines.filter (·.startsWith "PASS ")).length
    let skipped := (lines.filter (·.startsWith "SKIP ")).length
    let ok :=
      code == 0 && lines.getLast? == some "FAILURES: 0" && count + skipped == expected &&
        skipped == skips &&
        !lines.any (·.startsWith "FAIL ")
    if !ok then
      IO.eprintln
          s!"suites: {name} failed (exit {code}, {count} passed and {skipped} skipped of \
            {expected} checks, {skips} to skip); see {log}"
    return (name, ok, (← IO.monoMsNow) - start)
  let failed ← IO.mkRef false
  Verify.Harness.parallel 4 (specs.map fun (name, expected, skips) => suite name expected skips) fun
      | .error e => do
        failed.set true
        IO.eprintln s!"suites: {e}"
      | .ok (name, ok, elapsed) => do
        unless ok do
          failed.set true
        IO.println s!"  {name}: {if ok then "OK" else "FAILED"} ({elapsed} ms)"
  if checkLeaks then
    let ours := carries (← started.get)
    let left : IO Left := do
      return before.since (← Left.look linger ours) ours
    let _ ← Verify.Harness.waitFor Verify.Harness.hangMs (return (← left).daemons.isEmpty)
    let found ← left
    unless found.dirs.isEmpty do
      failed.set true
      IO.eprintln s!"suites: the run left scratch directories its suites created: {found.dirs}"
    unless found.daemons.isEmpty do
      failed.set true
      IO.eprintln
          s!"suites: the run left daemons running, which outlived the {Verify.Harness.hangMs} ms \
            hang guard: {found.daemons.map (·.2)}"
  return if ← failed.get then 1 else 0

end Verify.Runner
