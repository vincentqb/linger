module

public import Linger.Display.Suites.Overview
import Linger.Os.CoreCode.Env
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name

public section

/-! # Linger.Session.Suites.Paths — directory fallback checks included in the overview suite

Each probe runs in a fresh process with all four directory variables explicitly
set or removed, and some set to bytes that are not UTF-8 (`Env.cliBytes`). It only resolves
names, so a broken fallback cannot create a directory at the filesystem root. One check runs
linger itself, with a LINGER_DIR that is not UTF-8, in a directory of its own. -/

namespace Linger.Session.Suites.Paths

open Verify.Harness

/-- Re-entered with the case's environment; even empty directories remain visible
as empty lines in the byte-exact response. A variable it refuses prints only `linger: ` and why,
on standard error, as linger's `main` does, and answers 1. -/
def probe : IO UInt32 := do
  try
    let sockets ← Linger.Session.Shell.Paths.socketDir
    let state ← Linger.Session.Shell.Paths.stateDir
    IO.println sockets
    IO.println state
    return 0
  catch e =>
    IO.eprintln s!"linger: {e}"
    return 1

private def check (e : Env) (name sockets state : String)
    (override runtime stateHome home : Option String := none) : IO Unit := do
  let (rc, out, err) ←
    e.cliEnv
        #[("LINGER_DIR", override), ("XDG_RUNTIME_DIR", runtime), ("XDG_STATE_HOME", stateHome),
          ("HOME", home)]
        #["--paths-probe"]
  expect (rc == 0 && out == s!"{sockets}\n{state}\n" && err.isEmpty) name

/-- `check`, with `bytes`' variables then set to the bytes `printf` writes of each format
(`Env.cliBytes`): the probe answers `rc` and writes exactly `out` and `err`. -/
private def checkBytes (e : Env) (name : String) (bytes : Array (String × String)) (rc : UInt32)
    (out err : String) (override runtime stateHome home : Option String := none) : IO Unit := do
  let (code, stdout, stderr) ←
    e.cliBytes
        #[("LINGER_DIR", override), ("XDG_RUNTIME_DIR", runtime), ("XDG_STATE_HOME", stateHome),
          ("HOME", home)]
        bytes #["--paths-probe"]
  expect (code == rc && stdout == out && stderr == err)
      s!"{name} (rc={code}, out={stdout.quote}, err={stderr.quote})"

/-- What linger says, on its one line, of a variable that names a path whose bytes are not
UTF-8, which it refuses. -/
private def refused (name : String) : String := s!"linger: {Linger.Os.Env.unreadableWhy name}\n"

/-- linger refuses a start whose LINGER_DIR is not UTF-8, saying so on one line, and makes no
directory: a read that took the bytes for U+FFFD would make one of another name, beside the one
the variable names. -/
private def unreadableStart : IO Unit := do
  let root := socketRoot / s!"linger-paths-{← Os.Shell.getpid}"
  IO.FS.createDirAll root
  -- its home is the root, whose entries the check counts, so that the home adds none
  let real ←
    Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString root.toString
        root.toString
  let home := ("HOME", some (root / "home").toString)
  let unreadable := #[("LINGER_DIR", s!"{root}/\\377")]
  try
    let (rc, out, err) ← real.cliBytes #[home] unreadable #["start", "unreadable", "true"]
    let left ← (← root.readDir).mapM fun entry => pure entry.fileName
    expect (rc == 1 && out.isEmpty && err == refused "LINGER_DIR" && left.isEmpty)
        s!"a start whose LINGER_DIR is not UTF-8 is refused with one line and makes no \
          directory (rc={rc}, err={err.quote}, made {left.toList})"
  finally
    -- a lossy read starts the session in the directory it made, which this ends, and its daemon
    -- may still be letting its files go
    discard <| real.cliBytes #[home] unreadable #["kill", "unreadable"]
    discard <|
        waitFor hangMs do
          try
            IO.FS.removeDirAll root
            return true
          catch _ =>
            return !(← root.pathExists)

/-- The directory fallbacks' probes, which `e` runs in its home: every probe overrides the
harness's LINGER_DIR, and no fixture directory is used. -/
private def probes (e : Env) : IO Unit := do
  let uid ← Os.Shell.getuid
  let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
  let sockets := s!"/tmp/linger-{uid}"
  let state := s!"{sockets}/state/{host}"
  let home := "/tmp/linger paths/home"
  let homeState := s!"{home}/.local/state/linger/{host}"
  let runtime := "/tmp/linger paths/runtime"
  let stateHome := "/tmp/linger paths/state"
  let xdgState := s!"{stateHome}/linger/{host}"
  check e "unset directory variables use uid and host fallbacks" sockets state
  check e "empty XDG_RUNTIME_DIR uses the uid fallback" sockets state (runtime := some "")
  check e "empty XDG_STATE_HOME falls through to HOME" sockets homeState (stateHome := some "")
      (home := some home)
  check e "empty HOME uses the uid and host state fallback" sockets state (home := some "")
  check e "all empty fallback variables behave as absent" sockets state (runtime := some "")
      (stateHome := some "") (home := some "")
  check e "nonempty XDG directories take precedence and preserve spaces" s!"{runtime}/linger"
      xdgState (runtime := some runtime) (stateHome := some stateHome) (home := some home)
  check e "nonempty HOME supplies state when XDG_STATE_HOME is absent" sockets homeState (home :=
      some home)
  check e "nonempty XDG_STATE_HOME takes precedence over empty HOME" sockets xdgState (stateHome :=
      some stateHome) (home := some "")
  check e "LINGER_DIR overrides all fallback variables verbatim" "relative/override"
      "relative/override" (override := some "relative/override") (runtime := some runtime)
      (stateHome := some stateHome) (home := some home)
  check e "explicitly empty LINGER_DIR remains an override" "" "" (override := some "") (runtime :=
      some runtime) (stateHome := some stateHome) (home := some home)
  -- the XDG Base Directory Specification ignores a relative base directory, so linger does
  check e "a relative XDG_RUNTIME_DIR is ignored and uses the uid fallback" sockets state
      (runtime := some "relative/runtime")
  check e "a relative XDG_STATE_HOME is ignored and HOME supplies state" sockets homeState
      (stateHome := some "relative/state") (home := some home)
  checkBytes e "relative XDG directories that are not UTF-8 are ignored, not refused"
      #[("XDG_RUNTIME_DIR", "relative\\377"), ("XDG_STATE_HOME", "relative\\377")] 0
      s!"{sockets}\n{state}\n" ""
  -- a variable that names a path and is not UTF-8 is refused where it is read, and never read
  -- as unset or as another text
  let unreadable := "/tmp/linger paths/\\377"
  checkBytes e "a LINGER_DIR that is not UTF-8 is refused with one line"
      #[("LINGER_DIR", unreadable)] 1 "" (refused "LINGER_DIR")
  checkBytes e "an absolute XDG_RUNTIME_DIR that is not UTF-8 is refused"
      #[("XDG_RUNTIME_DIR", unreadable)] 1 "" (refused "XDG_RUNTIME_DIR")
  checkBytes e "an absolute XDG_STATE_HOME that is not UTF-8 is refused"
      #[("XDG_STATE_HOME", unreadable)] 1 "" (refused "XDG_STATE_HOME") (home := some home)
  checkBytes e "a HOME that is not UTF-8 is refused where state falls back to it"
      #[("HOME", unreadable)] 1 "" (refused "HOME")
  checkBytes e "a HOME that is not UTF-8 is not read when XDG_STATE_HOME names state"
      #[("HOME", unreadable)] 0 s!"{sockets}\n{xdgState}\n" "" (stateHome := some stateHome)
  checkBytes e "LINGER_DIR leaves the variables it overrides unread, readable or not"
      #[("XDG_RUNTIME_DIR", unreadable), ("XDG_STATE_HOME", unreadable), ("HOME", unreadable)] 0
      "relative/override\nrelative/override\n" "" (override := some "relative/override")

/-- The overview suite: the directory fallbacks, then `Linger.Display.Suites.Overview`. The
probes' home is a scratch directory, which they leave empty. -/
def run : IO UInt32 := do
  let bin := (← IO.appPath).toString
  IO.FS.withTempDir fun home => do
      probes (← Env.at bin "" home.toString)
  unreadableStart
  -- The overview's verdict counts these checks' failures too.
  Linger.Display.Suites.Overview.run

end Linger.Session.Suites.Paths
