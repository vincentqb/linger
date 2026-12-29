module

import Verify.Harness

public section

namespace Verify.Runner

open Verify.Harness (below setsIn ownIn)

def daemonVerbs : List String := ["__daemon", "__start", "__resume", "__work"]

def carries (pids : List UInt32) (name : String) : Bool :=
  name.startsWith "linger-" &&
    ((name.splitOn "-").drop 1).any fun part => pids.any (toString · == part)

structure Left where
  dirs : List String
  daemons : List (Nat × String)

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

def Left.since (before after : Left) (ours : String → Bool) : Left :=
  {
    dirs :=
      after.dirs.filter fun dir =>
        !before.dirs.contains dir && ours ((System.FilePath.mk dir).fileName.getD ""),
    daemons := after.daemons.filter fun (pid, _) => !before.daemons.any (·.1 == pid) }

def names (dir line cwd : String) : Bool :=
  let words := line.split fun c => c.isWhitespace || c == '\'' || c == '"' || c == '=' || c == ':'
  below dir cwd || words.toStringList.any (below dir)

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

def startedAs (dirs : List String) (pid : UInt32) : IO Bool := do
  if ← Os.Shell.procfs then
    return ← ownIn dirs pid
  let out ← IO.Process.output { cmd := "ps", args := #["-o", "ppid=,args=", "-p", toString pid] }
  let line := out.stdout.trimAscii.toString
  let words := (line.split Char.isWhitespace).toStringList.filter (· != "")
  return out.exitCode == 0 && words.head? == some "1" && dirs.any (names · line "")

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
  let linger := ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString
  let before ← Left.look linger fun _ => false
  let started ← IO.mkRef ([] : List UInt32)
  let suite (name : String) (expected skips : Nat) : IO (String × Bool × Nat) := do
    let start ← IO.monoMsNow
    let log := logDir / s!"linger-{name}.out"
    let child ←
      IO.Process.spawn
          { cmd := "sh"
            args := #["-c", "exec \"$@\" > \"$0\" 2>&1", log.toString, binary] ++ args ++ #[name] }
    started.modify (child.pid :: ·)
    let code ← child.wait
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
