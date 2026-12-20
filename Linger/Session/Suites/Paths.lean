module

public import Linger.Display.Suites.Overview
import Linger.Os.CoreCode.Env
import Linger.Session.Suites.Migrate
import Linger.Session.Suites.Sweep
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name

public section

/-! # Linger.Session.Suites.Paths — directory fallback checks included in the overview suite

Each probe runs in a fresh process with all four directory variables explicitly
set or removed, and some set to bytes that are not UTF-8 (`probeRun`). It only resolves
names, so a broken fallback cannot create a directory at the filesystem root. One check runs
linger itself, with a LINGER_DIR that is not UTF-8, in a directory of its own. How linger judges a
directory it would keep sockets or state in runs on places planted in a scratch directory and at
`/`, which root owns (`judged`), a chain of three directories linger chose by its shape alone, at a
scratch path; and linger itself refuses a LINGER_DIR
root owns, one below a file, whose ESC the line that refuses it shows as U+FFFD, and a link where
it chose its sockets' directory. As root, who owns `/`, neither check of `/` has another user's
directory to judge, so neither judges it or starts linger there: each fails.
linger also refuses a LINGER_DIR others may enter and one its owner may not write in, leaving each
as it was, and reaches HOME's state through a link at `.local/state/linger`, but not at the
`<host>` it chose below it. Where nothing names a directory for the state, its place is why linger
refuses; an upgraded image works in the state its handoff is in; the move of an older linger's
sessions runs between scratch places (`Linger.Session.Suites.Migrate`); and the sweep of the files
no name leads to runs in one (`Linger.Session.Suites.Sweep`). -/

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

/-- The probe, this executable run again in the home of `e`, with the changes `extra` to the
environment `e` gives a program (`Env.procEnv`) and then each of `bytes`' variables set to the
bytes `printf` writes of its format, by a shell, under the guard of a command (`commandMs`): its
exit code, standard output and standard error. It resolves names alone and keeps nothing, so it may
name the places that hold the user's sessions, where no linger a check starts may keep anything
(`guardRun`). -/
private def probeRun (e : Env) (extra : Array (String × Option String))
    (bytes : Array (String × String) := #[]) : IO (UInt32 × String × String) := do
  let sets :=
    bytes.toList.map fun (name, format) => s!"{name}=\"$(printf '{format}')\"; export {name}; "
  let child ←
    launch
        (IO.Process.spawn
          { cmd := "/bin/sh",
            args := #["-c", String.join sets ++ "exec \"$0\" --paths-probe", e.bin],
            cwd := some e.home, env := e.procEnv ++ extra, stdin := .null, stdout := .piped,
            stderr := .piped })
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  match ← waitOrKill child commandMs with
  | some code =>
    return (code, ← IO.ofExcept (← IO.wait out), ← IO.ofExcept (← IO.wait err))
  | none =>
    hung "the paths probe to end" commandMs
    recordFailure
    return (137, "", "")

/-- What the probe writes where it resolves the sockets' directory `sockets` and the state's
`state`, or, where there is no state's directory, the account having no absolute home, what it
says on standard error: its exit code, standard output and standard error. -/
private def resolved (sockets : String) (state : Option String) : UInt32 × String × String :=
  match state with
  | some state => (0, s!"{sockets}\n{state}\n", "")
  | none => (1, "", s!"linger: {Linger.Os.Env.stateRefusal}\n")

private def check (e : Env) (name sockets : String) (state : Option String)
    (override runtime stateHome home : Option String := none) : IO Unit := do
  let got ←
    probeRun e
        #[("LINGER_DIR", override), ("XDG_RUNTIME_DIR", runtime), ("XDG_STATE_HOME", stateHome),
          ("HOME", home)]
  expect (got == resolved sockets state)
      s!"{name} (rc={got.1}, out={got.2.1.quote}, err={got.2.2.quote})"

/-- `check`, with `bytes`' variables then set to the bytes `printf` writes of each format: the
probe answers `rc` and writes exactly `out` and `err`. -/
private def checkBytes (e : Env) (name : String) (bytes : Array (String × String)) (rc : UInt32)
    (out err : String) (override runtime stateHome home : Option String := none) : IO Unit := do
  let (code, stdout, stderr) ←
    probeRun e
        #[("LINGER_DIR", override), ("XDG_RUNTIME_DIR", runtime), ("XDG_STATE_HOME", stateHome),
          ("HOME", home)]
        bytes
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
the user's own that others may enter is closed to 0700 where linger chose it, and refused and left
as it was where the person named it or a link the person named leads to it; one the person named
that no one else may enter is used as it is, and refused when its owner may not write in it or
enter it; a missing one is made 0700, with each missing one above it; what is not a directory is
refused, a link the person named to nothing included; and another user's directory is refused,
named or reached through a link the person named. As root, who owns `/`, the last check has no
directory of another user's to judge, so there it judges nothing and fails. -/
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
  dirAt (root / "group") 0o750
  dirAt (root / "linked") 0o755
  plant (root / "linked") (root / "named link")
  let chosenOpen ← judge (chosen root ["open"])
  let namedOpen ← judge (named (root / "named open"))
  let namedGroup ← judge (named (root / "group"))
  let namedLink ← judge (named (root / "named link"))
  let opened (path : System.FilePath) (mode : UInt32) :=
    refusal path (Linger.Os.Env.Refusal.opened mode).words
  expect
      (chosenOpen.isEmpty && namedOpen == opened (root / "named open") 0o755 &&
        namedGroup == opened (root / "group") 0o750 &&
        namedLink == opened (root / "named link") 0o755 &&
        (← dirWithMode (root / "open") "700") &&
        (← dirWithMode (root / "named open") "755") &&
        (← dirWithMode (root / "group") "750") &&
        (← dirWithMode (root / "linked") "755") &&
        (← isLink (root / "named link")))
      s!"a directory of the user's own that others may enter is closed to 0700 where linger chose \
        it, and refused and left as it was where the person named it, its group's bits included, \
        or a link the person named leads to it (said {chosenOpen.quote}, {namedOpen.quote}, \
        {namedGroup.quote} and {namedLink.quote})"
  -- directories of the user's own that the person named and no one else may enter
  dirAt (root / "sticky") 0o1700
  dirAt (root / "unwritable") 0o500
  dirAt (root / "unenterable") 0o600
  let sticky ← judge (named (root / "sticky"))
  let unwritable ← judge (named (root / "unwritable"))
  let unenterable ← judge (named (root / "unenterable"))
  let unusable (path : System.FilePath) (mode : UInt32) :=
    refusal path (Linger.Os.Env.Refusal.unusable mode).words
  expect
      (sticky.isEmpty && unwritable == unusable (root / "unwritable") 0o500 &&
        unenterable == unusable (root / "unenterable") 0o600 &&
        (← dirWithMode (root / "sticky") "1700") &&
        (← dirWithMode (root / "unwritable") "500") &&
        (← dirWithMode (root / "unenterable") "600"))
      s!"a directory the person named that no one else may enter is used as it is, whatever its \
        other bits, and refused and left as it was when its owner may not write in it or enter it \
        (said {sticky.quote}, {unwritable.quote} and {unenterable.quote})"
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
    expect false "another user's directory is refused: not checked as root, who owns `/`"
    return
  plant (System.FilePath.mk "/") (root / "to root")
  let rootDir ← judge (named (System.FilePath.mk "/"))
  let throughLink ← judge (named (root / "to root"))
  expect
      (rootDir == refusal (System.FilePath.mk "/") "owned by uid 0" &&
        throughLink == refusal (root / "to root") "owned by uid 0")
      s!"another user's directory is refused, named or reached through a link the person named \
        (said {rootDir.quote} and {throughLink.quote})"

/-- linger refuses a LINGER_DIR another user owns, `/`, which root owns, reached through a link the
person named, saying so on one line, and answers 1: a check starts no linger whose LINGER_DIR is
outside scratch (`guardRun`), and a LINGER_DIR the person named may be a link. As root, who owns
`/`, there is no directory of another user's to name, so there the check starts no linger and
fails. -/
private def refusedRoot : IO Unit := do
  if (← Os.Shell.getuid) == 0 then
    expect false "linger refuses a LINGER_DIR another user owns: not checked as root, who owns `/`"
    return
  IO.FS.withTempDir fun home => do
      let real ←
        Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString home.toString
            (home / "home").toString
      let link := home / "to root"
      plant (System.FilePath.mk "/") link
      let (rc, out, err) ← real.cliEnv #[("LINGER_DIR", some link.toString)] #["ls"]
      expect
          (rc == 1 && out.isEmpty &&
            err == s!"linger: refusing the directory {link}: owned by uid 0\n")
          s!"linger refuses a LINGER_DIR another user owns with one line and answers 1 (rc={rc}, \
          out={out.quote}, err={err.quote})"

/-- linger draws what it says as it is written: a LINGER_DIR below a file, whose name holds ESC, is
refused on one line that shows U+FFFD for the ESC, so that the line drives no terminal it is read
on, and linger answers 1. -/
private def refusedEscape : IO Unit :=
  IO.FS.withTempDir fun root => do
    let real ←
      Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString root.toString
          (root / "home").toString
    IO.FS.writeFile (root / "a file") "a file"
    let (rc, out, err) ←
      real.cliEnv #[("LINGER_DIR", some (root / "a file" / "x\x1b[31m").toString)] #["ls"]
    expect
        (rc == 1 && out.isEmpty &&
          err ==
            s!"linger: refusing the directory {root / "a file" / "x\uFFFD[31m"}: not a directory\n")
        s!"a LINGER_DIR whose name holds ESC is refused on one line that shows U+FFFD for it, and \
          linger answers 1 (rc={rc}, out={escapedText out}, err={escapedText err})"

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

/-- linger refuses a LINGER_DIR others may enter, 0755, as `mkdir` makes one, saying so on one
line, answers 1, and leaves its mode and its entries as they were: it never changes a directory
the person named. -/
private def refusedOpen : IO Unit :=
  IO.FS.withTempDir fun root => do
    let real ←
      Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString root.toString
          (root / "home").toString
    let named := root / "named"
    dirAt named 0o755
    let (rc, out, err) ← real.cliEnv #[("LINGER_DIR", some named.toString)] #["ls"]
    let left ← namesIn named
    expect
        (rc == 1 && out.isEmpty &&
          err == s!"linger: refusing the directory {named}: open to others (mode 755)\n" &&
          (← dirWithMode named "755") &&
          left.isEmpty)
        s!"linger refuses a LINGER_DIR others may enter with one line, answers 1 and leaves it as \
          it was (rc={rc}, out={out.quote}, err={err.quote}, left {left})"

/-- linger refuses to start a session in a LINGER_DIR its owner may not write in, 0500, saying so
on one line before it makes anything, where taking it as it is would fail only as it first makes
something there, in the system's words, answers 1, and leaves the directory as it was. -/
private def refusedUnwritable : IO Unit :=
  IO.FS.withTempDir fun root => do
    let real ←
      Env.at ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString root.toString
          (root / "home").toString
    let named := root / "unwritable"
    dirAt named 0o500
    try
      let (rc, out, err) ←
        real.cliEnv #[("LINGER_DIR", some named.toString)] #["start", "unwritable", "true"]
      let left ← namesIn named
      expect
          (rc == 1 && out.isEmpty &&
            err ==
              s!"linger: refusing the directory {named}: its owner may not write in it \
                (mode 500)\n" &&
            (← dirWithMode named "500") &&
            left.isEmpty)
          s!"linger refuses to start a session in a LINGER_DIR its owner may not write in with one \
            line, answers 1 and leaves it as it was (rc={rc}, out={out.quote}, err={err.quote}, \
            left {left})"
    finally
      -- so that the scratch directory's removal may empty it, whatever a broken linger left there
      Os.Shell.chmod named.toString 0o700

/-- linger reaches HOME's state through a link at `.local/state/linger`, which it does not judge,
and makes the `<host>` it chose below it 0700, leaving what the link leads to as it was otherwise;
and it refuses a link at that `<host>`, saying so on one line, and answers 1. -/
private def stateHome : IO Unit :=
  IO.FS.withTempDir fun root => do
    let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
    let bin := ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString
    let ls (home : System.FilePath) : IO (UInt32 × String × String) := do
      let real ← Env.at bin root.toString home.toString
      real.cliEnv
          #[("LINGER_DIR", none), ("XDG_STATE_HOME", none),
            ("XDG_RUNTIME_DIR", some (root / "run").toString), ("HOME", some home.toString)]
          #["ls"]
    dirAt (root / "run") 0o700
    -- `linger` below HOME's state directory is a link to a directory others may enter
    let home := root / "home"
    IO.FS.createDirAll (home / ".local" / "state")
    dirAt (root / "elsewhere") 0o755
    plant (root / "elsewhere") (home / ".local" / "state" / "linger")
    let (rc, out, err) ← ls home
    let made ← namesIn (root / "elsewhere")
    expect
        (rc == 0 && err.isEmpty && (← dirWithMode (root / "elsewhere") "755") &&
          (← dirWithMode (root / "elsewhere" / host) "700") &&
          made == [host] &&
          (← isLink (home / ".local" / "state" / "linger")))
        s!"linger reaches HOME's state through a link at .local/state/linger and makes its host's \
          directory there 0700 (rc={rc}, out={out.quote}, err={err.quote}, made {made})"
    -- the `<host>` below it is a link
    let other := root / "other"
    let link := other / ".local" / "state" / "linger" / host
    IO.FS.createDirAll (other / ".local" / "state" / "linger")
    dirAt (root / "led to") 0o700
    plant (root / "led to") link
    let (rc, out, err) ← ls other
    let left ← namesIn (root / "led to")
    expect
        (rc == 1 && out.isEmpty && err == s!"linger: refusing the directory {link}: a link\n" &&
          (← isLink link) &&
          left.isEmpty)
        s!"linger refuses a link at the host's directory below HOME's state with one line and \
          answers 1 (rc={rc}, out={out.quote}, err={err.quote}, left {left})"

/-- Where nothing names a directory for the state, linger's place for it is why linger refuses,
before it keeps anything (`Paths.Place.ofState`, `Env.stateRefusal`), and otherwise the directory
the person named, or the host's below the base linger chose; and an upgraded image works in the
state directory that holds the `logs` its handoff is in (`Paths.handedState`), as where an older
build kept it, and in none of a handoff path of another shape. -/
private def statePlaces : IO Unit := do
  let ofState := Linger.Session.Shell.Paths.Place.ofState
  let refused :=
    match ofState none with
    | .error why => why == Linger.Os.Env.stateRefusal
    | .ok _ => false
  let named :=
    match ofState (some (.named "/named")) with
    | .ok p => p == .ofNamed "/named"
    | .error _ => false
  let chosen :=
    match ofState (some (.chosen "/base" "host")) with
    | .ok p => p == { base := "/base", named := false, chosen := ["host"] }
    | .error _ => false
  expect (refused && named && chosen)
      s!"where nothing names a directory for the state, linger refuses, saying why, before it \
        keeps anything (refused {refused}, named {named}, chosen {chosen})"
  let handed := Linger.Session.Shell.Paths.handedState
  expect
      (handed "a1" "/old/state/host/logs/a1.handoff" == some "/old/state/host" &&
        handed "a1" "/old/state/host/logs/b2.handoff" == none &&
        handed "a1" "/old/state/host/a1.handoff" == none)
      "an upgraded image works in the state directory whose logs hold its handoff, and in none of \
        a handoff path of another shape"

/-- The directory fallbacks' probes, which `e` runs in its home: every probe overrides the
harness's LINGER_DIR, and no fixture directory is used. Without HOME, or with one that is empty or
relative, the state is the home of the user's entry in the account database
(`Os.Shell.accountHome`), and where that is no absolute path, nowhere, which the probe refuses. -/
private def probes (e : Env) : IO Unit := do
  let uid ← Os.Shell.getuid
  let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
  let sockets := s!"/tmp/linger-{uid}"
  let account ← Os.Shell.accountHome
  let state :=
    if account.startsWith "/" then some s!"{account}/.local/state/linger/{host}" else none
  let home := "/tmp/linger paths/home"
  let homeState := some s!"{home}/.local/state/linger/{host}"
  let runtime := "/tmp/linger paths/runtime"
  let stateHome := "/tmp/linger paths/state"
  let xdgState := s!"{stateHome}/linger/{host}"
  check e "unset directory variables use the uid fallback and the account's home" sockets state
  check e "empty XDG_RUNTIME_DIR uses the uid fallback" sockets state (runtime := some "")
  check e "empty XDG_STATE_HOME falls through to HOME" sockets homeState (stateHome := some "")
      (home := some home)
  check e "empty HOME uses the account's home" sockets state (home := some "")
  check e "all empty fallback variables behave as absent" sockets state (runtime := some "")
      (stateHome := some "") (home := some "")
  check e "nonempty XDG directories take precedence and preserve spaces" s!"{runtime}/linger"
      (some xdgState) (runtime := some runtime) (stateHome := some stateHome) (home := some home)
  check e "nonempty HOME supplies state when XDG_STATE_HOME is absent" sockets homeState (home :=
      some home)
  check e "nonempty XDG_STATE_HOME takes precedence over empty HOME" sockets (some xdgState)
      (stateHome := some stateHome) (home := some "")
  check e "LINGER_DIR overrides all fallback variables verbatim" "relative/override"
      (some "relative/override") (override := some "relative/override") (runtime := some runtime)
      (stateHome := some stateHome) (home := some home)
  check e "explicitly empty LINGER_DIR remains an override" "" (some "") (override := some "")
      (runtime := some runtime) (stateHome := some stateHome) (home := some home)
  -- the XDG Base Directory Specification ignores a relative base directory, so linger does, and a
  -- relative HOME names no home
  check e "a relative XDG_RUNTIME_DIR is ignored and uses the uid fallback" sockets state
      (runtime := some "relative/runtime")
  check e "a relative XDG_STATE_HOME is ignored and HOME supplies state" sockets homeState
      (stateHome := some "relative/state") (home := some home)
  check e "a relative HOME is ignored and the account's home supplies state" sockets state (home :=
      some "relative/home")
  let (rc, out, err) := resolved sockets state
  checkBytes e "relative XDG directories that are not UTF-8 are ignored, not refused"
      #[("XDG_RUNTIME_DIR", "relative\\377"), ("XDG_STATE_HOME", "relative\\377")] rc out err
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
      -- no linger runs in this `Env`, which names no state directory: the probe runs alone
      -- (`probeRun`), never through `Env.cli`, which would refuse it
      probes { bin, dir := "", home := home.toString, unpassed := ← unpassedNames }
  unreadableStart
  IO.FS.withTempDir judged
  refusedRoot
  refusedEscape
  refusedLink
  refusedOpen
  refusedUnwritable
  stateHome
  statePlaces
  Linger.Session.Suites.Migrate.run
  Linger.Session.Suites.Sweep.run
  -- The overview's verdict counts these checks' failures too.
  Linger.Display.Suites.Overview.run

end Linger.Session.Suites.Paths
