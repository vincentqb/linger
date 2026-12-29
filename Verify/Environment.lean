module

import Os.WorldCode
import Std.Async.System
import Std.Sync.Mutex

public section

namespace Verify.Harness

open Os.Shell

def socketRoot : System.FilePath := "/tmp"

def printLine (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

def passedOn : Array String := #["PATH", "TMPDIR"]

def suiteControls : Array String := #["LINGER_TEST_DIR", "LINGER_EXE", "LINGER_REMOTE"]

def unpassedNames (keep : Array String := #[]) : IO (Array String) := do
  let mut names := #[]
  for entry in ← Os.Shell.environ do
    let some name := String.fromUTF8? (entry.data.toList.takeWhile (· != 61)).toByteArray
      | throw <|
          IO.userError "a variable of the suites' environment is not named in UTF-8; unset it"
    unless passedOn.contains name || keep.contains name || names.contains name do
      names := names.push name
  return names

def homeVariables (home : String) : Array (String × String) :=
  #[("HOME", home), ("XDG_CONFIG_HOME", s!"{home}/.config"),
    ("XDG_DATA_HOME", s!"{home}/.local/share"), ("XDG_CACHE_HOME", s!"{home}/.cache"),
    ("XDG_STATE_HOME", s!"{home}/.local/state"), ("GIT_OPTIONAL_LOCKS", "0")]

private initialize started : IO.Ref (Array (String × Option String)) ←
  IO.mkRef #[]

def lakeVariables : IO (Array (String × Option String)) :=
  started.get

private initialize startedEntries : IO.Ref (Option (Array ByteArray)) ←
  IO.mkRef none

def startedEnviron : IO (Array ByteArray) := do
  return (← startedEntries.get).getD #[]

def processRootOf (pid : UInt32) : System.FilePath :=
  socketRoot / s!"linger-process-{pid}"

def processRoot : IO System.FilePath :=
  return processRootOf (← getpid)

def makeOwn (dir : System.FilePath) : IO System.FilePath := do
  let made ←
    try
      Os.Shell.makeDir 0o700 dir.toString
    catch err =>
      throw <| IO.userError s!"cannot make this process's own directory, {dir}: {err}"
  unless made do
    throw <|
        IO.userError
          s!"cannot make this process's own directory, {dir}: something is already there"
  return dir

def processSettings (root : System.FilePath) : Array (String × String) :=
  homeVariables (root / "home").toString ++
    #[("XDG_RUNTIME_DIR", (root / "run").toString), ("TMUX_TMPDIR", (root / "tmux").toString)]

private structure Sentinels where
  dir : System.FilePath
  next : Nat
  number : Nat
  held : UInt32
  retired : List Nat

private initialize sentinels : Std.Mutex (Option Sentinels) ←
  Std.Mutex.new none

private def sentinelPath (dir : System.FilePath) (number : Nat) : String :=
  (dir / s!"sentinel.{number}").toString

private def takeSentinel (dir : System.FilePath) (number : Nat) : IO UInt32 := do
  let fd ← flock 0o600 (sentinelPath dir number)
  if fd < 0 then
    throw <| IO.userError s!"another process holds the lock of {sentinelPath dir number}"
  return fd.toUInt64.toUInt32

private def Sentinels.renew (s : Sentinels) : IO Sentinels := do
  let held ← takeSentinel s.dir s.next
  close s.held
  return { s with next := s.next + 1, number := s.next, held, retired := s.retired ++ [s.number] }

private def Sentinels.lower (s : Sentinels) : IO Sentinels := do
  let fd ← takeSentinel s.dir s.next
  if fd < s.held then
    close s.held
    return {
      s with next := s.next + 1, number := s.next, held := fd, retired := s.retired ++ [s.number] }
  close fd
  IO.FS.removeFile (sentinelPath s.dir s.next)
  return { s with next := s.next + 1 }

private def sentinelFree (dir : System.FilePath) (number : Nat) : IO Bool := do
  let fd ← flock 0o600 (sentinelPath dir number)
  if fd < 0 then
    return false
  close fd.toUInt64.toUInt32
  IO.FS.removeFile (sentinelPath dir number)
  return true

def retireSentinel : IO (Option Nat) :=
  sentinels.atomically do
    let some s ← get | return none
    let renewed ← s.renew
    set (some renewed)
    if renewed.held > s.held then
      set (some (← renewed.lower))
    return some s.number

def retiredFree (upTo : Nat) : IO Bool :=
  sentinels.atomically do
    let some s ← get | return true
    let mut left := []
    for number in s.retired do
      unless number ≤ upTo && (← sentinelFree s.dir number) do
        left := left ++ [number]
    set (some { s with retired := left })
    return left.all (· > upTo)

def withSentinel {α : Type} (act : UInt32 → IO α) : IO (Option α) :=
  sentinels.atomically do
    let some s ← get | return none
    return some (← act s.held)

def onAllowlist (act : IO UInt32) : IO UInt32 := do
  startedEntries.set (some (← Os.Shell.environ))
  started.set #[("HOME", ← IO.getEnv "HOME"), ("ELAN_HOME", ← IO.getEnv "ELAN_HOME")]
  let root ← makeOwn (← processRoot)
  for dir in ["home", "run", "tmux"] do
    IO.FS.createDir (root / dir)
  chmod (root / "run").toString 0o700
  let first : Sentinels :=
    { dir := root, next := 1, number := 0, held := ← takeSentinel root 0, retired := [] }
  sentinels.atomically (set (some first))
  for name in ← unpassedNames suiteControls do
    Std.Async.System.unsetEnvVar name
  for (key, value) in processSettings root do
    Std.Async.System.setEnvVar key value
  try
    act
  finally
    if ← root.pathExists then
      IO.FS.removeDirAll root

end Verify.Harness
