module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.WorldCode.Api
import Linger.Session.CoreCode.Build
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Wire
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Takeover
import Linger.Session.Suites.Upgrade

public section

/-! # Takeover: a command takes a session over from a daemon that cannot hand it over

A daemon of a linger from before handoffs, which `--ancient-daemon` stands in for, runs its program
on a terminal of its own as its child and answers `info` with no wire level. A send to its session
takes the session over (`Session.Takeover.order`): the daemon ends by SIGKILL, and a daemon of this
binary serves its program, terminal, socket and locks, hands its session over to a newer build as
every daemon of this one does, its program's pid kept, and ends it as it ends its own. A takeover
that fails before it stops the daemon leaves it untouched; one that fails once it stopped it
continues it, and a command whose words every older linger reads as this one does then runs the
image that started that daemon in its own place, its words unchanged, and any other is refused. A
takeover readies itself before it ends the daemon, so that one whose daemon lock cannot be taken,
or whose session's name cannot be read, gives the session back to the daemon, leaving neither the
daemon lock it took nor its file. A command killed as it waits for its takeover leaves nothing of
it once the daemon that took the session over serves it. -/

namespace Linger.Session.Suites.Takeover

open Verify.Harness
open Os.Shell

/-- How long the fixture daemon lives at most: longer than any check of it takes. -/
private def ancientMs : Nat := 12 * hangMs

/-- What the fixture daemon does in mode `unnamed` as a daemon that takes its session over asks it
`info` on `fd`, before it answers: once, it puts a link to the names directory of its state, the
one beside its socket, where that directory was, so that the takeover can no longer read the
session's name, as linger reads no directory it chose through a link. -/
private def unnameFor (fd : UInt32) (socketPath : String) : IO Unit := do
  let some pid ← peerPid fd | return
  unless (← cmdlineOf pid).contains "__take-over" do
    return
  let some dir := (System.FilePath.mk socketPath).parent | return
  let names := (dir / "names").toString
  let aside := (dir / "names.aside").toString
  if ← System.FilePath.pathExists aside then
    return
  if ← System.FilePath.isDir names then
    IO.FS.rename names aside
  else
    IO.FS.createDirAll aside
  discard <| IO.Process.output { cmd := "ln", args := #["-s", aside, names] }

/-- A daemon of a linger from before handoffs, of the session at `socketPath`: it holds the
session's locks, `socketLock` and `stateLock`, and in mode `unlocked` only the first; runs
`/bin/sh` on a terminal of its own as its child, which answers each line it reads, `l`, with
`got-l`; listens at `socketPath`; names its program's pid at `readyPath` once it listens; and
answers each connection's `info` with that pid, or with 1 in mode `foreign`, and no wire level, as
such a daemon did, reading its terminal all the while, in mode `unnamed` once it put the names
directory behind a link, when a daemon that takes its session over asks (`unnameFor`). It ends
when its program ends, 0, and otherwise after `ancientMs`, 1; 2 when it cannot hold its locks. -/
def ancientDaemon (socketPath readyPath socketLock stateLock mode : String) : IO UInt32 := do
  if let some dir := (System.FilePath.mk stateLock).parent then
    IO.FS.createDirAll dir
  let locks ←
    (if mode == "unlocked" then [socketLock] else [socketLock, stateLock]).mapM (flock 0o600)
  unless locks.all (· ≥ 0) do
    return 2
  let (program, master) ←
    spawnPty 80 24 "" "/bin/sh" #["-c", "while read l; do echo \"got-$l\"; done"]
  setNonblock master
  let lfd ← unixListen socketPath
  setNonblock lfd
  IO.FS.writeFile s!"{readyPath}.part" (toString program)
  IO.FS.rename s!"{readyPath}.part" readyPath
  let named := if mode == "foreign" then 1 else program
  let fields := s!"pid\t{named}\ncmd\t/bin/sh\nstart_dir\t/\ncreated\t0\n"
  let mut conns : Array (UInt32 × Linger.Session.Wire.Decoder) := #[]
  let mut draining := true
  let deadline := (← monotonicMs) + ancientMs
  while (← monotonicMs) < deadline do
    if (← peekNohang program) != .running then
      return 0
    let watched := if draining then #[lfd, master] else #[lfd]
    let fds := watched ++ conns.map (·.1)
    let revs ← poll fds (fds.map fun _ => POLLIN) 100
    -- a terminal whose program ended reads as its end of file, or fails, as on Linux
    if draining && revs[1]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
      match ← (read master 65536).toBaseIO with
      | .ok (some _) =>
        pure ()
      | _ =>
        draining := false
    let mut kept : Array (UInt32 × Linger.Session.Wire.Decoder) := #[]
    for ((fd, dec), rev) in conns.toList.zip (revs.toList.drop watched.size) do
      if rev &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
        kept := kept.push (fd, dec)
        continue
      match ← (read fd 65536).toBaseIO with
      | .ok (some bytes) =>
        let (next, msgs) := dec.feed bytes.toList
        for m in msgs do
          if let .info := m then
            if mode == "unnamed" then
              unnameFor fd socketPath
            -- a client that is done may close before the last write
            try
              Linger.Session.Shell.Client.sendMsg fd (.infoReply fields.toUTF8.toList)
              Linger.Session.Shell.Client.sendMsg fd .done
            catch _ =>
              pure ()
        kept := kept.push (fd, next)
      | _ =>
        close fd
    -- a connection accepted now is polled from the next round on
    if revs[0]! &&& POLLIN != 0 then
      let fd ← accept lfd
      if fd ≥ 0 then
        kept := kept.push (fd.toUInt64.toUInt32, {})
    conns := kept
  return 1

/-- What the image of the fixture daemon does when a command runs it in its own place with the
words of a send (`Handover.runsImage`): print those words on one line, `fallbackLine`, and answer
3, so that a check sees that the command ran it and gave it its words unchanged. -/
def fallbackProbe (words : List String) : IO UInt32 := do
  IO.println (fallbackLine ("send" :: words))
  return 3
where
  /-- The line `fallbackProbe` prints of the words `argv`. -/
  fallbackLine (argv : List String) : String := s!"fallback-probe {repr argv}"

/-- A fixture daemon of a linger from before handoffs (`--ancient-daemon`), as `besideAncient`
starts it. -/
private structure Ancient where
  /-- The fixture daemon's pid. -/
  daemon : UInt32
  /-- Its program's pid. -/
  program : UInt32

/-- Run `action` beside the fixture daemon of the session `name`, a linger's from before handoffs,
in `mode` (`--ancient-daemon`), with it and a wait for its end under the hang guard, and then end
it, its socket and its ready file gone. -/
private def besideAncient {α : Type} (e : Env) (name mode : String)
    (action : Ancient → IO (Option UInt32) → IO α) : IO α := do
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let server ←
    launch
        (IO.Process.spawn
          { cmd := (← IO.appPath).toString,
            args :=
              #["--ancient-daemon", socketPath, readyPath, s!"{e.dir}/{name}.lock",
                s!"{e.dir}/.locks/{name}.lock", mode],
            stdout := .null, stderr := .null })
  try
    let named : IO (Option Nat) := do
      try
        return (← IO.FS.readFile readyPath).trimAscii.toString.toNat?
      catch _ =>
        return none
    unless ← await s!"{readyPath} to name a program" (return (← named).isSome) do
      throw (IO.userError s!"the ancient daemon of {name} did not become ready")
    let program := UInt32.ofNat ((← named).getD 0)
    action { daemon := server.pid, program }
        (awaitProcess server s!"the ancient daemon of {name} to end")
  finally
    reapOrKill server 0
    for path in [socketPath, readyPath] do
      try
        IO.FS.removeFile path
      catch _ =>
        pure ()

/-- The process that runs the daemon a command began to take the session `id` of the state
directory `dir` over: the one whose command line names `__take-over` and a report of that session
there. -/
private def takerOf (dir id : String) : IO (Option UInt32) := do
  let report := s!"{dir}/logs/{id}.takeover-"
  for entry in ← System.FilePath.readDir "/proc" do
    let some pid := entry.fileName.toNat? | continue
    unless 0 < pid && pid ≤ 0x7FFFFFFF do
      continue
    let words ←
      try
        cmdlineOf (UInt32.ofNat pid)
      catch _ =>
        pure []
    if words.contains "__take-over" && words.any (·.startsWith report) then
      return some (UInt32.ofNat pid)
  return none

/-- Whether this system has pidfds: whether this process can open its own. -/
private def pidfdsHere : IO Bool := do
  match ← pidfdOpen (← getpid) with
  | .ok own =>
    own.close
    return true
  | .error _ =>
    return false

/-- Whether a daemon here may take a descriptor from a process that is not its descendant, as a
takeover does: this system has `pidfd_getfd(2)`, which this process tries on itself, taking its
own pidfd, and Yama's ptrace scope (`/proc/sys/kernel/yama/ptrace_scope`), where the kernel has
Yama, is 0. -/
private def takesHere : IO Bool := do
  let .ok own ← pidfdOpen (← getpid) | return false
  try
    let .ok fd ← own.takeFd own.fd | return false
    close fd
    let scope ←
      try
        pure (← IO.FS.readFile "/proc/sys/kernel/yama/ptrace_scope").trimAscii.toString
      catch _ =>
        pure "0"
    return scope == "0"
  finally
    own.close

/-- The exit status of a command whose daemon it refused, as linger's client answers a send it
refused (`Linger.App.client.send`). -/
private def refusedCode : UInt32 := (sendAnswer "" 0 (.refused "")).1

/-- What a command says, as the command line renders it, that it refused the daemon of the session
`name` that names no wire level (`Linger.App.client.refusal`). -/
private def refusalLine (name : String) : String :=
  Linger.App.cli.render { text := Linger.App.client.refusal name [] }

/-- Whether the fixture daemon `ancient` and its program still run, neither stopped. -/
private def untouched (ancient : Ancient) : IO Bool := do
  return !(← hasEnded ancient.daemon) && !(← stopped ancient.daemon) &&
      !(← hasEnded ancient.program)

/-- A send to a session whose daemon a linger from before handoffs started takes the session over:
the send answers once the daemon that took it over serves it, the replaced daemon ended by SIGKILL,
and the session's program is the same process, which its record names and whose output its screen
shows. That daemon hands its session over to a newer build as a daemon of this one does, in the same
process, its program's pid kept, and a kill ends the program and the session. Where a daemon may not
take a descriptor from a process that is not its descendant, or this system has no pidfd, the
takeover fails, and the send runs the image that started the daemon in its place, or, with no
pidfd, is refused, saying that the takeover is unsupported. -/
private def takenChecks (e : Env) (pidfds takes : Bool) : IO Unit := do
  let name := "ancient"
  besideAncient e name "taken" fun ancient ended => do
      let sent ← e.cliTimeout #["send", name, "probe\n"] (ms := 7 * hangMs)
      let (rc, out, err) := sent.getD (1, "", "hung")
      let failed := has err (Linger.App.Api.takeoverFailed name "")
      if takes then
        let killed ← ended
        let line ← e.line name
        writeAll line "typed\n".toUTF8
        close line
        let shown ← ["got-probe", "got-typed"].allM (e.awaitCapture name)
        expect
            (rc == 0 && !failed && killed == some (128 + 9) &&
              (← e.info name "pid") == some (toString ancient.program) &&
              (← e.info name "build") == some (toString Linger.Session.Build.number) &&
              shown &&
              !(← hasEnded ancient.program))
            s!"a send to a session whose daemon a linger from before handoffs started takes the \
            session over: the replaced daemon ends by SIGKILL, and a daemon of this build serves \
            the same program, which its record names, which reads what is typed at its keyboard and \
            whose output its screen shows (exit {rc}, the old daemon {killed}: {err.trimAscii})"
      else
        let cond :=
          if pidfds then rc == 3 && has out (fallbackProbe.fallbackLine ["send", name, "probe\n"])
          else
            rc == refusedCode && has err (Linger.App.Api.takeoverUnsupported name "") &&
              has err (refusalLine name)
        expectMeasured false cond
            s!"a send to a session whose daemon a linger from before handoffs started takes the \
            session over (exit {rc}: {err.trimAscii})"
      let newer := s!"{e.dir}/linger-999"
      if takes then
        let stamped ← Linger.Session.Suites.Upgrade.copyAsBuild e.bin newer 999
        let taker ← takerOf e.dir name
        let serving : IO (Option UInt32) :=
          match taker with
          | some pid => workerOf pid
          | none => pure none
        let worker ← serving
        let renamed := "succeeded"
        let after ← Linger.Session.Suites.Upgrade.runAs e newer #["rename", name, renamed]
        let handed ←
          await s!"{renamed}'s daemon to report build 999" do
              return (← e.info renamed "build") == some "999"
        let (sendRc, _, _) ← e.cli #["send", renamed, "after\n"]
        let shown ← e.awaitCapture renamed "got-after"
        let image ←
          match worker with
          | some pid =>
            Linger.Session.Suites.Upgrade.imageOf pid
          | none =>
            pure none
        expect
            (stamped && after.any (·.1 == 0) && handed && sendRc == 0 && shown &&
              (← e.info renamed "pid") == some (toString ancient.program) &&
              worker == (← serving) &&
              image == some (← IO.FS.realPath newer).toString)
            s!"the worker of the daemon that took a session over runs a newer build that asks, as \
            a daemon of this one's does, in the same process, its program's pid kept \
            ({worker}, {image})"
        let (killRc, _, _) ← e.cli #["kill", renamed]
        let programGone ← await s!"the program of {name} to end" (hasEnded ancient.program)
        let daemonGone ←
          match taker with
          | some pid =>
            await s!"the daemon of {name} to end" (return !(← alive pid))
          | none =>
            pure false
        expect (killRc == 0 && programGone && daemonGone)
            s!"a kill ends the program a daemon took over and its session (exit {killRc})"
      else
        expectMeasured false true
            "the worker of the daemon that took a session over runs a newer build that asks, as \
            a daemon of this one's does, in the same process, its program's pid kept"
        expectMeasured false true "a kill ends the program a daemon took over and its session"

/-- A takeover that fails before it stops the daemon, as of a program that is not the daemon's
child, leaves the daemon running and runs no image: the send is refused, saying why. -/
private def foreignChecks (e : Env) (pidfds : Bool) : IO Unit := do
  let name := "foreign"
  besideAncient e name "foreign" fun ancient _ => do
      let sent ← e.cliTimeout #["send", name, "foreign-probe"] (ms := 7 * hangMs)
      let (rc, out, err) := sent.getD (1, "", "hung")
      let why := Linger.App.Api.takeoverFailed name "its program 1 is not its child"
      expectMeasured pidfds
          (rc == refusedCode && has err (refusalLine name) && !has out "fallback-probe" &&
            (← untouched ancient) &&
            (!pidfds || has err why))
          s!"a takeover that fails before it stops the daemon, at a program that is not the \
          daemon's child, leaves the daemon running, and the send is refused, saying why and \
          running no image (exit {rc}: {err.trimAscii})"

/-- A takeover that fails once it stopped the daemon, as at a lock another process holds, or, where
a daemon may not take a descriptor from a process that is not its descendant, at its terminal,
continues it, and a send of words then runs the image that started the daemon in its place, its
words unchanged; a send of standard input, which no older linger read so, is refused and runs
none. -/
private def unlockedChecks (e : Env) (pidfds takes : Bool) : IO Unit := do
  let name := "unlocked"
  IO.FS.createDirAll s!"{e.dir}/.locks"
  let lock ← flock 0o600 s!"{e.dir}/.locks/{name}.lock"
  try
    besideAncient e name "unlocked" fun ancient _ => do
        let sent ← e.cliTimeout #["send", name, "fallback-probe"] (ms := 7 * hangMs)
        let (rc, out, err) := sent.getD (1, "", "hung")
        let ran := fallbackProbe.fallbackLine ["send", name, "fallback-probe"]
        -- each after the stop
        let why :=
          if takes then s!"another process holds {e.dir}/.locks/{name}.lock"
          else "its terminal's master cannot be taken"
        -- with no pidfd there is no takeover, and the send is refused
        let cond :=
          if pidfds then
            rc == 3 && has out ran && has err (Linger.App.Api.takeoverFailed name why) &&
              has err (Linger.App.Api.runsImageSaid name)
          else
            rc == refusedCode && has err (Linger.App.Api.takeoverUnsupported name "") &&
              !has out "fallback-probe"
        expectMeasured pidfds (lock ≥ 0 && cond && (← untouched ancient))
            s!"a takeover that fails once it stopped the daemon continues it, and a send of words \
            then runs the image that started the daemon in its place, its words unchanged \
            (exit {rc}: {err.trimAscii})"
        let piped ← e.cliTimeout #["send", name, "-"] (ms := 7 * hangMs)
        let (pipeRc, pipeOut, pipeErr) := piped.getD (1, "", "hung")
        expect
            (pipeRc == refusedCode && has pipeErr (refusalLine name) &&
              !has pipeOut "fallback-probe" &&
              (← untouched ancient))
            s!"a send of standard input to a session whose daemon a linger from before handoffs \
            started is refused, running no image, and leaves the daemon running \
            (exit {pipeRc}: {pipeErr.trimAscii})"
  finally
    if lock ≥ 0 then
      close lock.toUInt64.toUInt32

/-- A takeover that fails as it readies itself, once it stopped the daemon and before it ends it
(`Session.Takeover.Step.ready`), as at a directory where the name's daemon lock goes, or at a names
table it can no longer read, gives the session back to the daemon: it continues the daemon, which
goes on untouched, and a send of words then runs the image that started the daemon in its place;
a takeover that took the daemon lock lets it go and removes its file, so that a probe finds
neither. Where a daemon may not take a descriptor from a process that is not its descendant, the
takeover fails at the terminal, before it readies itself, and with no pidfd it is refused. -/
private def readyChecks (e : Env) (pidfds takes : Bool) : IO Unit := do
  let outcome (name probe why : String) (rc : UInt32) (out err : String) : Bool :=
    let ran := has out (fallbackProbe.fallbackLine ["send", name, probe])
    if takes then
      rc == 3 && ran && has err (Linger.App.Api.takeoverFailed name why) &&
        has err (Linger.App.Api.runsImageSaid name)
    else
      if pidfds then
        rc == 3 && ran &&
          has err (Linger.App.Api.takeoverFailed name "its terminal's master cannot be taken")
      else
        rc == refusedCode && has err (Linger.App.Api.takeoverUnsupported name "") &&
          !has out "fallback-probe"
  -- a directory where the name's daemon lock goes
  let blocked := "blocked"
  let blockedLock := s!"{e.dir}/.locks/{blocked}.daemon"
  IO.FS.createDirAll blockedLock
  try
    besideAncient e blocked "taken" fun ancient _ => do
        let sent ← e.cliTimeout #["send", blocked, "blocked-probe"] (ms := 7 * hangMs)
        let (rc, out, err) := sent.getD (1, "", "hung")
        let why := s!"its daemon lock {blockedLock} cannot be taken"
        expectMeasured takes
            (outcome blocked "blocked-probe" why rc out err && (← untouched ancient))
            s!"a takeover whose daemon lock cannot be taken gives the session back to the daemon \
            before it ends it, which goes on untouched (exit {rc}: {err.trimAscii})"
  finally
    discard <| (IO.FS.removeDir blockedLock).toBaseIO
  -- a names table behind a link from the moment the takeover asks the daemon
  let unnamed := "unnamed"
  let unnamedLock := s!"{e.dir}/.locks/{unnamed}.daemon"
  let names := s!"{e.dir}/names"
  let namesAside := s!"{e.dir}/names.aside"
  try
    besideAncient e unnamed "unnamed" fun ancient _ => do
        let sent ← e.cliTimeout #["send", unnamed, "unnamed-probe"] (ms := 7 * hangMs)
        let (rc, out, err) := sent.getD (1, "", "hung")
        expectMeasured takes
            (outcome unnamed "unnamed-probe" "its name cannot be read" rc out err &&
              (← untouched ancient) &&
              !(← lockHeld unnamedLock) &&
              !(← System.FilePath.pathExists unnamedLock))
            s!"a takeover that cannot read the session's name gives the session back to the \
            daemon before it ends it, which goes on untouched, and lets the daemon lock it took \
            go, its file removed (exit {rc}: {err.trimAscii})"
  finally
    if ← System.FilePath.pathExists namesAside then
      discard <| (IO.FS.removeFile names).toBaseIO
      IO.FS.rename namesAside names

/-- The files of the takeovers of the session `name` in the logs directory of `e`, by their names:
reports, their temporary files and their wait locks, `logs/<name>.takeover-…`. -/
private def takeoverFiles (e : Env) (name : String) : IO (List String) := do
  let logs := s!"{e.dir}/logs"
  unless ← System.FilePath.isDir logs do
    return []
  return (← System.FilePath.readDir logs).toList.filterMap fun entry =>
      if entry.fileName.startsWith s!"{name}.takeover-" then some entry.fileName else none

/-- The marks a takeover of the session `name` told in its report in the logs directory of `e`, the
one file of its takeovers there that is neither a temporary file nor a wait lock: none while there
is none (`Takeover.readMarks`). -/
private def toldMarks (e : Env) (name : String) : IO (List Linger.Session.Shell.Takeover.Mark) := do
  for file in ← takeoverFiles e name do
    unless file.endsWith ".tmp" || file.endsWith ".wait" do
      return ← Linger.Session.Shell.Takeover.readMarks s!"{e.dir}/logs/{file}"
  return []

/-- A takeover's report goes as its command does: a send killed as it waits for the daemon it began
to take the session over, which the session's checkpoint, a FIFO, holds as it readies itself once
it stopped the session's daemon, leaves nothing of the takeover once that daemon goes on and serves
the session: it removes the report it told how far it went in, which no command reads once its own
is gone, and the takeover's wait lock, which the kernel let go with the command (`settle`). Where a
daemon may not take a descriptor from a process that is not its descendant, or with no pidfd, no
takeover readies itself. -/
private def killedChecks (e : Env) (takes : Bool) : IO Unit := do
  let name := "killed"
  let what :=
    "a send killed as it waits for its takeover leaves nothing of the takeover once the daemon \
      that took the session over serves it"
  unless takes do
    expectMeasured false true what
    return
  let fifo := s!"{e.dir}/{name}.ckpt"
  let source := s!"{e.dir}/{name}.src"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 80 24, e.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  try
    besideAncient e name "taken" fun ancient ended => do
        let fed ← IO.mkRef (none : Option UInt32)
        let (told, killed, ending) ←
          try
            let client ← e.spawn #["send", name, "killed-probe"]
            try
              -- the takeover tells that it stops the daemon, and then readies itself on the FIFO
              let told ←
                await s!"the takeover of {name} to tell that it stops the session's daemon" do
                    return (← toldMarks e name).contains .stopped
              let killed := told && (← Os.Shell.signalChild client.pid 9)
              pure (told, killed, ← client.awaitEnding s!"the send to {name} to end once killed")
            finally
              client.bye (sendDetach := false)
          finally
            fed.set (← feedFifo source fifo)
        let served ←
          await s!"a daemon of this build to serve {name}" do
              return (← e.info name "build") == some (toString Linger.Session.Build.number)
        let gone ← ended
        let left ← takeoverFiles e name
        let fedRc ← fed.get
        discard <| e.cli #["kill", name]
        discard <| await s!"the program of {name} to end" (hasEnded ancient.program)
        expect
            (made.exitCode == 0 && told && killed && ending == some (.signaled 9) &&
              fedRc == some 0 &&
              served &&
              gone == some (128 + 9) &&
              left.isEmpty)
            s!"{what} (told={told}, killed={killed}, {repr ending}, fed={fedRc}, \
            served={served}, the old daemon {gone}, left {left})"
  finally
    for file in [source, fifo] do
      discard <| (IO.FS.removeFile file).toBaseIO

/-- The takeover suite. -/
def run : IO UInt32 :=
  Env.suite "takeover" fun e => do
    let pidfds ← pidfdsHere
    let takes ← takesHere
    try
      takenChecks e pidfds takes
      foreignChecks e pidfds
      unlockedChecks e pidfds takes
      readyChecks e pidfds takes
      killedChecks e takes
    finally
      e.endSessions

end Linger.Session.Suites.Takeover
