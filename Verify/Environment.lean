module

import Os.WorldCode
import Std.Async.System
import Std.Sync.Mutex

public section

/-! # The environment a verification executable runs on

Each executable that verifies linger, the suites (`Verify.Main`), the shim's smoke tests
(`Linger.Os.Suites.Shim`) and the checks of linger's world claims (`Verify.Checks`), runs what it
verifies with this process's environment reduced to an allowlist, `passedOn` and
`suiteControls`, and with scratch settings of its own (`onAllowlist`), so that every program it
starts, whatever environment its check gives it, starts from these: a result depends only on the
tree under test and the host's programs, and a run leaves the developer's files as it found them.
A probe, the executable started again by one of its checks, runs on the environment that check
gives it alone. -/

namespace Verify.Harness

open Os.Shell

/-- The root of every directory that will hold a Unix socket: `/tmp`, whatever `TMPDIR` says. A
socket path and its terminator must fit a 104-byte address field on macOS (108 on Linux), and
`packages/os/c/shim.c` refuses a longer path; macOS's `TMPDIR` alone takes about 49 bytes.
Measured by logging every `bind` of the 16 live suites, the longest socket path is 77 bytes under
`/tmp`, in `Linger.App.Suites.Manager`'s program-survives fixtures with a 5-digit pid (a 7-digit
Linux pid adds 2). Rooted at a 49-byte `TMPDIR` instead, that path is 122 bytes, and even on Linux
six `Linger.App.Suites.Manager` checks then fail because their sockets no longer fit. -/
def socketRoot : System.FilePath := "/tmp"

/-- Print `line` and hand it to the system at once, whole: standard output that is no terminal goes
out in blocks, which end within a line, where a line this process says on standard error, as a daemon
a check runs in it does, would then split a check's `PASS` from its name. -/
def printLine (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-- The variables of a verification executable's own environment that each program it starts is
given: `PATH`, where the host's programs are, and `TMPDIR`, where scratch goes
(`Verify.Harness.tempRoot`), which macOS sets for each user. Each other variable such a program
reads is one the harness sets (`onAllowlist`, `Verify.Harness.Env.procEnv`,
`Verify.Harness.Env.ptyEnv`) or one its check names, so that a result depends only on the tree under
test and the host's programs: none of the developer's own variables reaches it, whatever its name.
-/
def passedOn : Array String := #["PATH", "TMPDIR"]

/-- The suites' own controls, which a suite process keeps (`onAllowlist`) for the harness to read
and no linger a check starts is given (`Verify.Harness.Env.procEnv`,
`Verify.Harness.Env.ptyEnvWith`): `LINGER_TEST_DIR`, a suite's state directory
(`Verify.Harness.Env.make`), `LINGER_EXE`, the binary the interop and recipes suites run, and
`LINGER_REMOTE`, the host the live remote suite reaches. -/
def suiteControls : Array String := #["LINGER_TEST_DIR", "LINGER_EXE", "LINGER_REMOTE"]

/-- The names of this process's variables that neither `passedOn` nor `keep` names, each once: of
each entry of its environment (`Os.Shell.environ`), the bytes before its first `=`. It throws for
a variable whose name is not UTF-8, which no `IO.Process.SpawnArgs` names, so that none is passed
on unread. -/
def unpassedNames (keep : Array String := #[]) : IO (Array String) := do
  let mut names := #[]
  for entry in ← Os.Shell.environ do
    let some name := String.fromUTF8? (entry.data.toList.takeWhile (· != 61)).toByteArray
      | throw <|
          IO.userError "a variable of the suites' environment is not named in UTF-8; unset it"
    unless passedOn.contains name || keep.contains name || names.contains name do
      names := names.push name
  return names

/-- The variables of the home `home`: `HOME` and the XDG base directories below it, so that a
shell's history and startup files, a prompt's configuration and caches, a tmux-resurrect save in
its legacy place and linger's remotes file are the home's, which nothing fills but a check, and
`GIT_OPTIONAL_LOCKS=0`, so that a prompt's `git status` takes no lock. -/
def homeVariables (home : String) : Array (String × String) :=
  #[("HOME", home), ("XDG_CONFIG_HOME", s!"{home}/.config"),
    ("XDG_DATA_HOME", s!"{home}/.local/share"), ("XDG_CACHE_HOME", s!"{home}/.cache"),
    ("XDG_STATE_HOME", s!"{home}/.local/state"), ("GIT_OPTIONAL_LOCKS", "0")]

/-- What the environment this process was started with said of `HOME` and `ELAN_HOME`, which
`onAllowlist` keeps (`lakeVariables`). -/
private initialize started : IO.Ref (Array (String × Option String)) ←
  IO.mkRef #[]

/-- `HOME` and `ELAN_HOME` as the environment this process was started with set them, each unset
where it was, before `onAllowlist` gave it settings of its own: ci's Lake probes alone take them,
since `./lake` runs the toolchain elan keeps in `ELAN_HOME`, else in `~/.elan`, one of the host's
programs. Empty in a process `onAllowlist` has not run in, whose own variables these then are. -/
def lakeVariables : IO (Array (String × Option String)) :=
  started.get

/-- The entries of the environment this process was started with, which `onAllowlist` keeps before
it reduces the environment, or none before it runs. -/
private initialize startedEntries : IO.Ref (Option (Array ByteArray)) ←
  IO.mkRef none

/-- The entries of the environment this process was started with, each as its exec gave it
(`Os.Shell.environ`), before `onAllowlist` gave it settings of its own: the developer's own, of
which the harness reads where the developer's sessions are (`Verify.Harness.ownPlaces`). None in a
process `onAllowlist` has not run in, a probe a check starts with an environment of the check's,
which is no developer's. -/
def startedEnviron : IO (Array ByteArray) := do
  return (← startedEntries.get).getD #[]

/-- The directory a verification executable whose pid is `pid` keeps its own settings in
(`onAllowlist`): `linger-process-<pid>` under `socketRoot`, since a tmux may keep a socket there. -/
def processRootOf (pid : UInt32) : System.FilePath :=
  socketRoot / s!"linger-process-{pid}"

/-- This process's directory (`processRootOf`). -/
def processRoot : IO System.FilePath :=
  return processRootOf (← getpid)

/-- Make `dir`, readable by its user alone, with `mkdir` itself (`Os.Shell.makeDir`), which refuses
whatever is already there, a link included, saying so, and return it: a scratch root at a name
another user can predict, under `socketRoot`, such as this process's own (`processRoot`) or a
suite's state directory (`Verify.Harness.Env.dirOf`). Then nothing below it is another's, as `/tmp`
is sticky, so that only an entry's owner renames or removes it, and a removal of it reaches only
what this process made, where `IO.FS.createDirAll` would take a link planted there for the
directory, and a suite would fill the directory the link names and then empty it. -/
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

/-- The settings of a verification executable whose directory is `root` (`processRoot`): a home,
`home` there (`homeVariables`), a runtime directory, `run` (`XDG_RUNTIME_DIR`), and the directory
a tmux keeps its servers in, `tmux` (`TMUX_TMPDIR`), since tmux names its default server by the
user's id under `/tmp`, whatever the home. -/
def processSettings (root : System.FilePath) : Array (String × String) :=
  homeVariables (root / "home").toString ++
    #[("XDG_RUNTIME_DIR", (root / "run").toString), ("TMUX_TMPDIR", (root / "tmux").toString)]

/-- This process's sentinels (`retireSentinel`): files of its own directory, `sentinel.<n>`, whose
locks it takes one after another (`Os.Shell.flock`, on a descriptor that closes on exec), holding
one at every moment. A process it forks holds a copy of every descriptor it has open, the
sentinel's of that moment among them, until the child's exec or its end, and a lock is free only
once every copy of the descriptor that took it is closed: so a sentinel this process let go is
free once each process forked while it held it has run its program or ended. -/
private structure Sentinels where
  /-- The directory their files are in. -/
  dir : System.FilePath
  /-- The number of the next one's file. -/
  next : Nat
  /-- The number of the sentinel of the moment. -/
  number : Nat
  /-- The descriptor that holds its lock. -/
  held : UInt32
  /-- The numbers of those this process let go and has not yet seen free, oldest first. -/
  retired : List Nat

/-- This process's sentinels: none before `onAllowlist` takes the first, nor in a process it does
not run in, a probe. -/
private initialize sentinels : Std.Mutex (Option Sentinels) ←
  Std.Mutex.new none

/-- The file of the sentinel `number` in `dir`. -/
private def sentinelPath (dir : System.FilePath) (number : Nat) : String :=
  (dir / s!"sentinel.{number}").toString

/-- Take the lock of the sentinel `number` in `dir`, a file no process has opened: the descriptor
that holds it. -/
private def takeSentinel (dir : System.FilePath) (number : Nat) : IO UInt32 := do
  let fd ← flock 0o600 (sentinelPath dir number)
  if fd < 0 then
    throw <| IO.userError s!"another process holds the lock of {sentinelPath dir number}"
  return fd.toUInt64.toUInt32

/-- Take the next sentinel, then let the one of the moment go, in that order, so that a process
forked at any moment holds one this process holds or has let go since. -/
private def Sentinels.renew (s : Sentinels) : IO Sentinels := do
  let held ← takeSentinel s.dir s.next
  close s.held
  return { s with next := s.next + 1, number := s.next, held, retired := s.retired ++ [s.number] }

/-- Take one sentinel more and keep, of it and the one of the moment, the one whose descriptor has
the lower number: the other goes, the one of the moment as `renew` lets one go, the new one with
its file, since a process that holds a copy of it holds one of the other too. -/
private def Sentinels.lower (s : Sentinels) : IO Sentinels := do
  let fd ← takeSentinel s.dir s.next
  if fd < s.held then
    close s.held
    return {
      s with next := s.next + 1, number := s.next, held := fd, retired := s.retired ++ [s.number] }
  close fd
  IO.FS.removeFile (sentinelPath s.dir s.next)
  return { s with next := s.next + 1 }

/-- Whether the sentinel `number` in `dir`, which this process let go, is free: a lock of it that
this process takes at once, lets go and whose file it removes; one that a process still holds a
copy of is not. -/
private def sentinelFree (dir : System.FilePath) (number : Nat) : IO Bool := do
  let fd ← flock 0o600 (sentinelPath dir number)
  if fd < 0 then
    return false
  close fd.toUInt64.toUInt32
  IO.FS.removeFile (sentinelPath dir number)
  return true

/-- Let the sentinel of the moment go, the next one taken first: its number, up to which each one
let go must be free (`retiredFree`) for every process this one forked before the call to have run
its program or ended, and so to hold no copy of a descriptor this process closed before it; `none`
in a process that holds none, a probe. A child lets its copies go one by one, the highest number
first, at its exec and at its end, as Linux since 4.3 and macOS do, so the call keeps the sentinel
at the lowest number it can (`Sentinels.lower`), where one seen free shows every copy above it
closed: one below it, or one a child closes itself before its exec, as `Os.Shell.spawnPty`'s does,
may outlast it by the few system calls that takes. -/
def retireSentinel : IO (Option Nat) :=
  sentinels.atomically do
    let some s ← get | return none
    let renewed ← s.renew
    set (some renewed)
    if renewed.held > s.held then
      set (some (← renewed.lower))
    return some s.number

/-- Whether each sentinel this process let go, up to the one numbered `upTo`, is free
(`sentinelFree`): one look, which never waits, at what `retireSentinel` says a free one shows. -/
def retiredFree (upTo : Nat) : IO Bool :=
  sentinels.atomically do
    let some s ← get | return true
    let mut left := []
    for number in s.retired do
      unless number ≤ upTo && (← sentinelFree s.dir number) do
        left := left ++ [number]
    set (some { s with retired := left })
    return left.all (· > upTo)

/-- Run `act` with the descriptor that holds the sentinel of the moment, which no other thread lets
go meanwhile (`retireSentinel`): `none`, running nothing, in a process that holds none. For the
check of `Verify.Harness.settle`, which starts a program that keeps a copy of that descriptor past
its exec while no other thread starts a process: one started meanwhile would keep it too. -/
def withSentinel {α : Type} (act : UInt32 → IO α) : IO (Option α) :=
  sentinels.atomically do
    let some s ← get | return none
    return some (← act s.held)

/-- Run `act`, the whole of a verification executable's work, with this process's environment
reduced to the variables `passedOn` and `suiteControls` name, and with its settings
(`processSettings`) in its directory (`processRoot`), which it makes, readable by its user alone,
and removes once `act` has ended. It refuses a directory already there, a link included, which is
not its own: one that a process of its pid left as it was killed, which the batch runner removes for
each suite it runs (`Verify.Runner.run`), or one another user made. Every program `act` starts
inherits these, with whatever its check gives it over them: none of the developer's own variables
reaches it, nor the session it may run in (`LINGER_SESSION`, `NOTIFY_SOCKET`) nor the developer's
locale, and a shell's history, a prompt's configuration and caches, a linger's directories without
`LINGER_DIR` and a tmux's servers are there, never in the developer's home or directories. It keeps
the entries it was started with, the developer's (`startedEnviron`), and writes the environment
before `act` starts any task, since a write races any read another thread makes;
`Verify.Harness.withVariables` changes it later, while no checks run at once. It takes this
process's first sentinel there too (`retireSentinel`), before `act` starts any process, so that
every process `act` forks holds one. -/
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
