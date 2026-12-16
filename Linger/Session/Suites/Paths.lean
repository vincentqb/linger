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
linger itself, with a LINGER_DIR that is not UTF-8, in a directory of its own. How linger judges a
directory it would keep sockets or state in runs on places planted in a scratch directory and at
`/`, which root owns (`judged`), the fallback `/tmp/linger-$UID/state/<host>` by its shape alone,
at a scratch path, since its own comes from the user's id; and linger itself refuses a LINGER_DIR
root owns and a link where it chose its sockets' directory. As root, whose own `/` is, linger would
close `/` to 0700, so neither check of `/` judges it or starts linger there: each fails. -/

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
  let root ← makeOwn (socketRoot / s!"linger-paths-{← Os.Shell.getpid}")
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

/-- Whether `path` is a directory, not a link, with exactly the mode `mode`, in octal digits, as
`find -perm` reads one. -/
private def dirWithMode (path : System.FilePath) (mode : String) : IO Bool := do
  let out ←
    IO.Process.output
        { cmd := "find", args := #[path.toString, "-prune", "-type", "d", "-perm", mode, "-print"] }
  return out.exitCode == 0 && out.stdout == s!"{path}\n"

/-- Whether `path` is a link. -/
private def isLink (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .ok data =>
    return data.type == .symlink
  | .error _ =>
    return false

/-- A link at `link` to `target`, as `ln -s` makes one. -/
private def plant (target link : System.FilePath) : IO Unit := do
  let made ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  unless made.exitCode == 0 do
    throw (IO.userError s!"ln -s {target} {link}: {made.stderr}")

/-- A directory at `path`, given the mode `mode` whatever the umask. -/
private def dirAt (path : System.FilePath) (mode : UInt32) : IO Unit := do
  IO.FS.createDir path
  Os.Shell.chmod path.toString mode

/-- What `Paths.ensurePlace` says of the place `p`: nothing once it takes it, and otherwise why
not. -/
private def judge (p : Linger.Session.Shell.Paths.Place) : IO String := do
  match ← (Linger.Session.Shell.Paths.ensurePlace p).toBaseIO with
  | .ok _ =>
    return ""
  | .error err =>
    return toString err

/-- The names in the directory `dir`. -/
private def namesIn (dir : System.FilePath) : IO (List String) := do
  return ((← dir.readDir).map (·.fileName)).toList

/-- How linger judges a directory it would keep sockets or state in (`Paths.ensurePlace`), at
places in the scratch directory `root` and at `/`, which another user owns: a link where linger
chose the directory is refused, naming it, and what it leads to is left as it was; a directory of
the user's own that others may enter is closed to 0700, whether the person named it, linger chose
it or a link the person named leads to it; a missing one is made 0700, with each missing one above
it; what is not a directory is refused, a link the person named to nothing included; and another
user's directory is refused, named or reached through a link the person named. As root, whose own
`/` is, linger would close `/` to 0700, so there the last check judges nothing and fails. -/
private def judged (root : System.FilePath) : IO Unit := do
  let chosen (base : System.FilePath) (names : List String) : Linger.Session.Shell.Paths.Place :=
    { base := base.toString, named := false, chosen := names }
  let named (dir : System.FilePath) := Linger.Session.Shell.Paths.Place.ofNamed dir.toString
  let refusal (path : System.FilePath) (why : String) := s!"refusing the directory {path}: {why}"
  -- a link where linger chose the directory, alone and below a directory of its own
  dirAt (root / "target") 0o755
  IO.FS.writeFile (root / "target" / "kept") "kept"
  plant (root / "target") (root / "planted")
  dirAt (root / "chain") 0o700
  dirAt (root / "chain" / "linger-u") 0o700
  dirAt (root / "elsewhere") 0o755
  plant (root / "elsewhere") (root / "chain" / "linger-u" / "state")
  let planted ← judge (chosen root ["planted"])
  let chained ← judge (chosen (root / "chain") ["linger-u", "state", "host"])
  let kept ← namesIn (root / "target")
  let elsewhere ← namesIn (root / "elsewhere")
  expect
      (planted == refusal (root / "planted") "a link" &&
        chained == refusal (root / "chain" / "linger-u" / "state") "a link" &&
        (← dirWithMode (root / "target") "755") &&
        kept == ["kept"] &&
        (← dirWithMode (root / "elsewhere") "755") &&
        elsewhere.isEmpty &&
        (← isLink (root / "planted")) &&
        (← isLink (root / "chain" / "linger-u" / "state")))
      s!"a link where linger chose a directory is refused, naming it, and what it leads to is left \
        as it was (said {planted.quote} and {chained.quote}, left {kept} and {elsewhere})"
  -- directories of the user's own that others may enter
  dirAt (root / "open") 0o755
  dirAt (root / "named open") 0o755
  dirAt (root / "linked") 0o755
  plant (root / "linked") (root / "named link")
  let chosenOpen ← judge (chosen root ["open"])
  let namedOpen ← judge (named (root / "named open"))
  let namedLink ← judge (named (root / "named link"))
  expect
      (chosenOpen.isEmpty && namedOpen.isEmpty && namedLink.isEmpty &&
        (← dirWithMode (root / "open") "700") &&
        (← dirWithMode (root / "named open") "700") &&
        (← dirWithMode (root / "linked") "700") &&
        (← isLink (root / "named link")))
      s!"a directory of the user's own that others may enter is closed to 0700, chosen, named or \
        reached through a link the person named (said {chosenOpen.quote}, {namedOpen.quote} and \
        {namedLink.quote})"
  -- missing directories, below missing ones
  let fresh ← judge (chosen (root / "fresh") ["linger-u", "state", "host"])
  let deep ← judge (named (root / "deep" / "er" / "est"))
  let made :=
    [root / "fresh", root / "fresh" / "linger-u", root / "fresh" / "linger-u" / "state",
      root / "fresh" / "linger-u" / "state" / "host", root / "deep", root / "deep" / "er",
      root / "deep" / "er" / "est"]
  let modes ← made.mapM (dirWithMode · "700")
  expect (fresh.isEmpty && deep.isEmpty && modes.all id)
      s!"a missing directory is made 0700, with each missing one above it (said {fresh.quote} and \
        {deep.quote}, 0700: {modes})"
  -- what is not a directory
  IO.FS.writeFile (root / "a file") "a file"
  plant (root / "nothing") (root / "dangling")
  let file ← judge (chosen root ["a file"])
  let dangling ← judge (named (root / "dangling"))
  expect
      (file == refusal (root / "a file") "not a directory" &&
        dangling == refusal (root / "dangling") "not a directory" &&
        !(← (root / "nothing").pathExists) &&
        (← isLink (root / "dangling")))
      s!"what is not a directory is refused, a link the person named to nothing included, and \
        nothing is made there (said {file.quote} and {dangling.quote})"
  -- another user's directory: `/`, which root owns, and which is root's own as root
  if (← Os.Shell.getuid) == 0 then
    expect false
        "another user's directory is refused: not checked as root, whose own `/` linger would \
        close to 0700"
    return
  plant (System.FilePath.mk "/") (root / "to root")
  let rootDir ← judge (named (System.FilePath.mk "/"))
  let throughLink ← judge (named (root / "to root"))
  expect
      (rootDir == refusal (System.FilePath.mk "/") "owned by uid 0" &&
        throughLink == refusal (root / "to root") "owned by uid 0")
      s!"another user's directory is refused, named or reached through a link the person named \
        (said {rootDir.quote} and {throughLink.quote})"

/-- linger refuses a LINGER_DIR another user owns, `/`, which root owns, saying so on one line,
and answers 1. As root, whose own `/` is, linger would close `/` to 0700, so there the check starts
no linger and fails. -/
private def refusedRoot : IO Unit := do
  if (← Os.Shell.getuid) == 0 then
    expect false
        "linger refuses a LINGER_DIR another user owns: not checked as root, whose own `/` linger \
        would close to 0700"
    return
  IO.FS.withTempDir fun home => do
      let real ←
        Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString home.toString
            (home / "home").toString
      let (rc, out, err) ← real.cliEnv #[("LINGER_DIR", some "/")] #["ls"]
      expect (rc == 1 && out.isEmpty && err == "linger: refusing the directory /: owned by uid 0\n")
          s!"linger refuses a LINGER_DIR another user owns with one line and answers 1 (rc={rc}, \
          out={out.quote}, err={err.quote})"

/-- linger refuses a link where it chose its sockets' directory, `$XDG_RUNTIME_DIR/linger`, saying
so on one line, answers 1, and leaves the link and the directory it leads to as they were, its
mode and its entries: the command line works in the namespace the environment names, which it
names itself (`Paths.withDirs`), and a directory linger chose there stays one it chose. -/
private def refusedLink : IO Unit :=
  IO.FS.withTempDir fun root => do
    let real ←
      Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString root.toString
          (root / "home").toString
    let link := root / "run" / "linger"
    dirAt (root / "run") 0o700
    dirAt (root / "elsewhere") 0o755
    plant (root / "elsewhere") link
    let (rc, out, err) ←
      real.cliEnv #[("LINGER_DIR", none), ("XDG_RUNTIME_DIR", some (root / "run").toString)] #["ls"]
    let left ← namesIn (root / "elsewhere")
    expect
        (rc == 1 && out.isEmpty && err == s!"linger: refusing the directory {link}: a link\n" &&
          (← isLink link) &&
          (← dirWithMode (root / "elsewhere") "755") &&
          left.isEmpty)
        s!"linger refuses a link where it chose its sockets' directory with one line, answers 1 \
          and leaves what it leads to as it was (rc={rc}, out={out.quote}, err={err.quote}, left \
          {left})"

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

/-- The overview suite: the directory fallbacks, how linger judges a directory it would keep
sockets or state in, then `Linger.Display.Suites.Overview`. The probes' home is a scratch
directory, which they leave empty. -/
def run : IO UInt32 := do
  let bin := (← IO.appPath).toString
  IO.FS.withTempDir fun home => do
      probes (← Env.at bin "" home.toString)
  unreadableStart
  IO.FS.withTempDir judged
  refusedRoot
  refusedLink
  -- The overview's verdict counts these checks' failures too.
  Linger.Display.Suites.Overview.run

end Linger.Session.Suites.Paths
