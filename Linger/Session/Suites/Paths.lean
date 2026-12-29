module

public import Linger.Display.Suites.Overview
import Linger.Os.CoreCode.Env
import Linger.Session.Suites.Sweep
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name

public section

namespace Linger.Session.Suites.Paths

open Verify.Harness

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

private def checkBytes (e : Env) (name : String) (bytes : Array (String × String)) (rc : UInt32)
    (out err : String) (override runtime stateHome home : Option String := none) : IO Unit := do
  let (code, stdout, stderr) ←
    probeRun e
        #[("LINGER_DIR", override), ("XDG_RUNTIME_DIR", runtime), ("XDG_STATE_HOME", stateHome),
          ("HOME", home)]
        bytes
  expect (code == rc && stdout == out && stderr == err)
      s!"{name} (rc={code}, out={stdout.quote}, err={stderr.quote})"

private def refused (name : String) : String := s!"linger: {Linger.Os.Env.unreadableWhy name}\n"

private def unreadableStart : IO Unit := do
  let root ← makeOwn (socketRoot / s!"linger-paths-{← Os.Shell.getpid}")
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
    discard <| real.cliBytes #[home] unreadable #["kill", "unreadable"]
    discard <|
        waitFor hangMs do
          try
            IO.FS.removeDirAll root
            return true
          catch _ =>
            return !(← root.pathExists)

private def dirWithMode (path : System.FilePath) (mode : String) : IO Bool := do
  let out ←
    IO.Process.output
        { cmd := "find", args := #[path.toString, "-prune", "-type", "d", "-perm", mode, "-print"] }
  return out.exitCode == 0 && out.stdout == s!"{path}\n"

private def isLink (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .ok data =>
    return data.type == .symlink
  | .error _ =>
    return false

private def plant (target link : System.FilePath) : IO Unit := do
  let made ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  unless made.exitCode == 0 do
    throw (IO.userError s!"ln -s {target} {link}: {made.stderr}")

private def dirAt (path : System.FilePath) (mode : UInt32) : IO Unit := do
  IO.FS.createDir path
  Os.Shell.chmod path.toString mode

private def judge (p : Linger.Session.Shell.Paths.Place) : IO String := do
  match ← (Linger.Session.Shell.Paths.ensurePlace p).toBaseIO with
  | .ok _ =>
    return ""
  | .error err =>
    return toString err

private def namesIn (dir : System.FilePath) : IO (List String) := do
  return ((← dir.readDir).map (·.fileName)).toList

private def judged (root : System.FilePath) : IO Unit := do
  let chosen (base : System.FilePath) (names : List String) : Linger.Session.Shell.Paths.Place :=
    { base := base.toString, named := false, chosen := names }
  let named (dir : System.FilePath) := Linger.Session.Shell.Paths.Place.ofNamed dir.toString
  let refusal (path : System.FilePath) (why : String) := s!"refusing the directory {path}: {why}"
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
      Os.Shell.chmod named.toString 0o700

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
  check e "a relative XDG_RUNTIME_DIR is ignored and uses the uid fallback" sockets state
      (runtime := some "relative/runtime")
  check e "a relative XDG_STATE_HOME is ignored and HOME supplies state" sockets homeState
      (stateHome := some "relative/state") (home := some home)
  check e "a relative HOME is ignored and the account's home supplies state" sockets state (home :=
      some "relative/home")
  let (rc, out, err) := resolved sockets state
  checkBytes e "relative XDG directories that are not UTF-8 are ignored, not refused"
      #[("XDG_RUNTIME_DIR", "relative\\377"), ("XDG_STATE_HOME", "relative\\377")] rc out err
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

def run : IO UInt32 := do
  let bin := (← IO.appPath).toString
  IO.FS.withTempDir fun home => do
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
  Linger.Session.Suites.Sweep.run
  Linger.Display.Suites.Overview.run

end Linger.Session.Suites.Paths
