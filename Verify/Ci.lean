module

import Verify.Harness
import Verify.Runner
import Linger.Os.CoreCode.Env
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name

public section

open Verify.Harness

namespace Verify.Ci

def guardsPlaces : IO Unit :=
  IO.FS.withTempDir fun temp => do
    let scratch := (← IO.FS.realPath temp).toString
    let fallback := (Linger.Session.Shell.Paths.Place.ofSockets none none (← Os.Shell.getuid)).path
    let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
    let accountState :=
      (Linger.Os.Env.homeDir none (some (← Os.Shell.accountHome))).map fun home =>
        normalPath "/" s!"{home}/.local/state/linger/{host}"
    let said (what kind dir : String) : String :=
      s!"refusing to start {what}: it would keep its {kind} in {dir}, outside the suites' scratch"
    let refusal (env : Array (String × Option String)) : IO String := do
      match ← (guardEntries "a probe" scratch (entriesWith [] env)).toBaseIO with
      | .ok () =>
        return ""
      | .error error =>
        return toString error
    let run := (System.FilePath.mk scratch / "run").toString
    let bare ← refusal #[]
    let homeless ← refusal #[("XDG_RUNTIME_DIR", some run)]
    let relative ←
      refusal
          #[("XDG_RUNTIME_DIR", some run), ("XDG_STATE_HOME", some "state"), ("HOME", some "home")]
    let root ← refusal #[("LINGER_DIR", some socketRoot.toString)]
    let top ← refusal #[("LINGER_DIR", some "../../../../../../../../../../..")]
    let here := (← IO.currentDir).toString
    let started := (← startedEnviron).toList.map (·.data.toList)
    let developer ← (guardEntries "a probe" here started).toBaseIO
    let developerRefused :=
      match ← placesOf here started, developer with
      | .ok (sockets, _), .error error => toString error == said "a probe" "sockets" sockets
      | .error _, .ok () => true
      | _, _ => false
    let stateSaid := (accountState.map (said "a probe" "state")).getD ""
    expect
        (bare == said "a probe" "sockets" fallback && homeless == stateSaid &&
          relative == stateSaid &&
          developerRefused &&
          root == said "a probe" "sockets" socketRoot.toString &&
          top == said "a probe" "sockets" "/")
        s!"the harness refuses to start a linger whose sockets or state would be outside scratch, \
          where the developer's sessions are or may be, and says where \
          ({[bare, homeless, relative, root, top]}, the developer's refused {developerRefused})"
    let state := (System.FilePath.mk scratch / "state").toString
    let allowed ←
      [#[("LINGER_DIR", some state)], #[("LINGER_DIR", some "state")],
              #[("XDG_RUNTIME_DIR", some run), ("HOME", some scratch)]].mapM
          refusal
    expect (allowed.all (·.isEmpty))
        s!"the harness lets a linger start whose sockets and state are below scratch, a relative \
          LINGER_DIR read from its directory ({allowed})"
    let marker := System.FilePath.mk scratch / "started"
    let touch := #["-c", s!"touch '{marker}'"]
    let unset :=
      #[("LINGER_DIR", none), ("XDG_RUNTIME_DIR", none), ("XDG_STATE_HOME", none), ("HOME", none)]
    let spawned ← (spawnGuarded { cmd := "/bin/sh", args := touch, env := unset }).toBaseIO
    let onPty ← (spawnPtyGuarded 80 24 scratch "/bin/sh" touch (env := some #[])).toBaseIO
    let made ← (Env.at "/bin/sh" fallback scratch).toBaseIO
    if let .ok child := spawned then
      reapOrKill child hangMs
    if let .ok (pid, fd) := onPty then
      discard <| ({ pid, fd } : Client).reap
      Os.Shell.close fd
    let refusedAll :=
      match spawned, onPty, made with
      | .error spawn, .error pty, .error env =>
        toString spawn == said "/bin/sh" "sockets" fallback &&
          toString pty == said "/bin/sh" "sockets" fallback &&
          toString env == said "the suite's linger" "sockets" fallback
      | _, _, _ => false
    expect (refusedAll && !(← marker.pathExists))
        "each way the harness starts a linger refuses one whose places are outside scratch before \
          it starts anything"

def runners (script cwd : String) (event ref : String) (base : String := "") : IO String := do
  let out ←
    IO.Process.output
        { cmd := "sh", args := #[script, event, ref, base], cwd := some cwd, env := fixtureEnv }
  if out.exitCode != 0 then
    throw (IO.userError s!"ci-runners.sh failed ({out.exitCode}): {out.stderr}")
  return out.stdout.trimAscii.toString

def repoWithCommit (daysAgo : Nat) : IO String := do
  let dir ← IO.FS.createTempDir
  try
    let git := "git -c user.email=t@t -c user.name=t -c commit.gpgsign=false"
    let script :=
      s!"set -e; git init -q .; \
         {git} commit -q --allow-empty -m probe --date='{daysAgo} days ago'; \
         iso=\"$(git log -1 --format=%aI)\"; \
         GIT_COMMITTER_DATE=\"$iso\" {git} commit -q --amend --allow-empty --no-edit --date=\"$iso\""
    let out ←
      IO.Process.output
          { cmd := "sh", args := #["-c", script], cwd := some dir.toString, env := fixtureEnv }
    if out.exitCode != 0 then
      throw (IO.userError s!"probe repo setup failed: {out.stderr}")
    return dir.toString
  catch err =>
    IO.FS.removeDirAll dir
    throw err

def repoWithChange (path : String) : IO (String × String) := do
  let dir ← IO.FS.createTempDir
  try
    let git := "git -c user.email=t@t -c user.name=t -c commit.gpgsign=false"
    let script :=
      s!"set -e; git init -q .; {git} commit -q --allow-empty -m base; \
         mkdir -p \"$(dirname '{path}')\"; : > '{path}'; git add -- '{path}'; \
         {git} commit -q -m change; git rev-parse HEAD~1"
    let out ←
      IO.Process.output
          { cmd := "sh", args := #["-c", script], cwd := some dir.toString, env := fixtureEnv }
    if out.exitCode != 0 then
      throw (IO.userError s!"probe repo setup failed: {out.stderr}")
    return (dir.toString, out.stdout.trimAscii.toString)
  catch err =>
    IO.FS.removeDirAll dir
    throw err

def repoRoot : IO String := do
  let out ←
    IO.Process.output { cmd := "git", args := #["rev-parse", "--show-toplevel"], env := fixtureEnv }
  unless out.exitCode == 0 do
    throw (IO.userError s!"repository root lookup failed ({out.exitCode}): {out.stderr}")
  return out.stdout.trimAscii.toString

def ubuntuOnly : String := "[\"ubuntu-latest\"]"

def both : String := "[\"ubuntu-latest\", \"macos-latest\"]"

def noRunners : String := "[]"

def heldIn (root : System.FilePath) : IO (List UInt32) := do
  let linger := ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString
  makeClosed (root / "state").toString
  let e ← Env.at linger (root / "state").toString (root / "home").toString
  let reads ← Os.Shell.procfs
  let fifos := [s!"{e.dir}/held.end.tmp", (root / "written").toString, (root / "read").toString]
  for fifo in if reads then fifos else fifos.take 2 do
    discard <| IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let start ←
    spawnGuarded
        { cmd := e.bin, args := #["start", "held", "/bin/cat"], cwd := some e.home,
          env := e.procEnv, stdin := .null, stdout := .null, stderr := .null }
  let env := (processSettings root).map fun (key, value) => (key, some value)
  let writer ←
    IO.Process.spawn
        { cmd := "sh", args := #["-c", "exec 3> \"$1\"", "sh", (root / "written").toString], env,
          stdin := .null, stdout := .null, stderr := .null }
  let mut helpers := [writer.pid]
  if reads then
    let reader ←
      IO.Process.spawn
          { cmd := "sh", args := #["-c", "exec 3< read"], cwd := some root, env, stdin := .null,
            stdout := .null, stderr := .null }
    helpers := helpers ++ [reader.pid]
  let daemon ← IO.mkRef (none : Option UInt32)
  let seen ←
    waitFor hangMs do
        let started ← Verify.Runner.startedIn [root.toString]
        daemon.set <| (started.find? (has ·.2 " __start ")).map (·.1.toUInt32)
        let found := (← Verify.Runner.naming [root.toString]).map (·.1)
        return (← daemon.get).isSome && helpers.all fun pid => found.contains pid.toNat
  let waiting ←
    if reads then
      pure ((← Os.Shell.peekNohang start.pid) == .running)
    else
      pure true
  unless reads do
    discard <| Os.Shell.signalChild start.pid 9
  return match ← daemon.get with
    | some pid =>
      if seen && waiting then pid :: (if reads then [start.pid] else []) ++ helpers else []
    | none => []

def runnerProbe (dir name : String) : IO UInt32 := do
  if name.startsWith "job-" then
    IO.FS.writeFile s!"{dir}/{name}" ""
    unless ← waitFor hangMs (System.FilePath.pathExists s!"{dir}/release") do
      IO.println "FAILURES: 1"
      return 1
    let signal ←
      IO.Process.output
          { cmd := "sh", args := #["-c", "trap 'exit 9' INT; kill -s INT $$; exit 7"] }
    if signal.exitCode != 9 then
      IO.println "FAILURES: 1"
      return 1
    IO.eprint (String.ofList (List.replicate 70000 'e') ++ "\n")
    IO.print (String.ofList (List.replicate 70000 'o') ++ "\n")
  if name == "leaky" then
    let left ← makeOwn (socketRoot / s!"linger-leaky-{← Os.Shell.getpid}")
    IO.FS.writeFile s!"{dir}/{name}.left" left.toString
  if name == "killed" || name == "held" then
    let root ← makeOwn (processRootOf (← Os.Shell.getpid))
    IO.FS.writeFile s!"{dir}/{name}.left" root.toString
    if name == "held" then
      let pids ← heldIn root
      IO.FS.writeFile s!"{dir}/{name}.left" ("\n".intercalate (root.toString :: pids.map toString))
    Os.Shell.raiseSignal Os.Shell.sigkill.toUInt8
  if name == "bad-exit" then
    IO.FS.writeFile s!"{dir}/bad-exit.pid.tmp" (toString (← Os.Shell.getpid))
    IO.FS.rename s!"{dir}/bad-exit.pid.tmp" s!"{dir}/bad-exit.pid"
  if name == "after-error" then
    let reaped ←
      waitFor hangMs do
          match (← readText s!"{dir}/bad-exit.pid").toNat? with
          | some pid =>
            return !(← Os.Shell.alive pid.toUInt32)
          | none =>
            return false
    unless reaped do
      IO.println "FAILURES: 1"
      return 1
  if name == "reported-failure" then
    IO.println "FAIL extra fixture"
  if name == "skipped" then
    IO.println "SKIP unmeasured fixture"
  IO.println "PASS fixture"
  IO.println (if name == "bad-verdict" then "FAILURES: 1" else "FAILURES: 0")
  return if name == "bad-exit" then 1 else 0

def suiteRunner : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let binary := (← IO.appPath).toString
    let run := Verify.Runner.run binary #["--runner-probe", dir.toString] dir
    let jobs := (List.range 5).map fun n => (s!"job-{n}", 1, 0)
    let batch ← (run jobs).asTask .dedicated
    let ready ←
      await "the runner to start four of its five jobs" do
          return ((← dir.readDir).filter (·.fileName.startsWith "job-")).size == 4
    IO.sleep 200
    let held ← dir.readDir
    IO.FS.writeFile (dir / "release") ""
    let code ← IO.ofExcept (← IO.wait batch)
    let logs ← jobs.mapM fun (name, _, _) => IO.FS.readFile (dir / s!"linger-{name}.out")
    let streams :=
      logs.all fun text =>
        ['e', 'o'].all fun c => (lines text).contains (String.ofList (List.replicate 70000 c))
    expect (ready && (held.filter (·.fileName.startsWith "job-")).size == 4)
        "suite runner overlaps four children and holds the fifth until a slot opens"
    expect (code == 0 && streams && (← System.FilePath.pathExists (dir / "job-4")))
        "suite runner captures both streams, preserves SIGINT and waits for every child"
    let bad ← run [("bad-exit", 1, 0), ("after-error", 1, 0)]
    let peer ← IO.FS.readFile (dir / "linger-after-error.out")
    expect (bad == 1 && peer.endsWith "FAILURES: 0\n")
        "suite runner rejects a nonzero exit and still waits for the other children"
    expect ((← run [("bad-verdict", 1, 0)]) == 1)
        "suite runner rejects an unsuccessful final verdict"
    expect ((← run [("wrong-count", 2, 0)]) == 1) "suite runner rejects missing assertions"
    let skipped ← run [("skipped", 2, 1)]
    let unexpected ← run [("skipped", 2, 0)]
    let uncounted ← run [("skipped", 1, 0)]
    expect (skipped == 0 && unexpected == 1 && uncounted == 1)
        "suite runner counts skipped checks apart from passes and rejects an unexpected skip"
    let reported ← run [("reported-failure", 1, 0)]
    let report ← IO.FS.readFile (dir / "linger-reported-failure.out")
    expect (reported == 1 && report == "FAIL extra fixture\nPASS fixture\nFAILURES: 0\n")
        "suite runner rejects a reported failure despite a successful summary and keeps its log"
    expect ((← run [("same", 1, 0), ("same", 1, 0)]) == 2)
        "suite runner rejects duplicate log identities before starting children"
    let leaky ←
      Verify.Runner.run binary #["--runner-probe", dir.toString] dir [("leaky", 1, 0)]
          (checkLeaks := true)
    let left ← readText (dir / "leaky.left")
    let wasLeft := !left.isEmpty && (← System.FilePath.isDir left)
    if wasLeft then
      IO.FS.removeDirAll left
    expect (leaky == 1 && wasLeft)
        "suite runner fails a run whose suite leaves a scratch directory it created"
    let killed ← run [("killed", 1, 0)]
    let root ← readText (dir / "killed.left")
    let kept ← System.FilePath.isDir root
    if kept then
      IO.FS.removeDirAll root
    expect (killed == 1 && !root.isEmpty && !kept)
        "suite runner removes the directory of a suite a signal ended"
    let heldRun ← run [("held", 1, 0)]
    let heldLeft := lines (← readText (dir / "held.left"))
    let heldRoot := heldLeft.headD ""
    let heldPids := (heldLeft.drop 1).filterMap fun pid => pid.toNat?.map (·.toUInt32)
    let heldEnded ←
      waitFor hangMs do
          heldPids.allM fun pid => return !(← Os.Shell.alive pid)
    let named ←
      if heldRoot.isEmpty then
        pure []
      else
        Verify.Runner.naming [heldRoot, s!"{heldRoot}-left"]
    for pid in heldPids do
      discard <|
          Os.Shell.withPin pid (Verify.Runner.startedAs [heldRoot] pid) fun held =>
            held.signal Os.Shell.sigkill
    let heldKept := !heldRoot.isEmpty && (← System.FilePath.isDir heldRoot)
    if heldKept then
      IO.FS.removeDirAll heldRoot
    let started := if ← Os.Shell.procfs then 4 else 2
    expect
        (heldRun == 1 && !heldRoot.isEmpty && heldPids.length == started && heldEnded &&
          named.isEmpty &&
          !heldKept)
        s!"suite runner ends what a suite a signal ended left waiting, its daemon and its helpers \
          in a FIFO's open, and leaves no process whose words or directory name a directory it \
          made ({heldPids.length} of {started} found, still named: {named.map (·.2)})"

def leakLook : IO Unit := do
  let linger := ((← IO.currentDir) / ".lake" / "build" / "bin" / "linger").toString
  let ours := Verify.Runner.carries [← Os.Shell.getpid]
  let before ← Verify.Runner.Left.look linger ours
  let dir := (← makeOwn (socketRoot / s!"linger-leaks-{← Os.Shell.getpid}")).toString
  let e ← Env.at linger dir s!"{dir}/home"
  let seen ← IO.mkRef false
  let gone ← IO.mkRef false
  try
    let (startRc, _, _) ← e.cli #["start", "leak", "sleep", "600"]
    let left := before.since (← Verify.Runner.Left.look linger ours) ours
    let daemons := (left.daemons.filter fun (_, line) => has line " leak ").map (·.1)
    seen.set (startRc == 0 && left.dirs.contains e.dir && !daemons.isEmpty)
    let _ ← e.cli #["kill", "leak"]
    discard <| await "the session's daemons to end" (daemons.allM fun pid => hasEnded pid.toUInt32)
    IO.FS.removeDirAll e.dir
    gone.set
        (←
          await "the ended session's directory and daemons to be gone" do
              let after := before.since (← Verify.Runner.Left.look linger ours) ours
              return !after.dirs.contains e.dir &&
                  after.daemons.all fun (pid, _) => !daemons.contains pid)
  finally
    if ← System.FilePath.isDir e.dir then
      let _ ← e.cli #["kill", "leak"]
      IO.FS.removeDirAll e.dir
  expect (← seen.get)
      "the runner sees a scratch directory a suite created and a daemon started there"
  expect (← gone.get) "the runner sees neither once the session has ended and the directory is gone"

def dependencyInstall (root : String) : IO Unit := do
  let workflow ← IO.FS.readFile s!"{root}/.github/workflows/ci.yml"
  let [_, rest] := workflow.splitOn "      - name: install test dependencies\n        run: |\n"
    | throw (IO.userError "missing or ambiguous dependency installation step")
  let script :=
    String.intercalate "\n"
      (((rest.splitOn "\n      - ").head!).splitOn "\n" |>.map (fun s => (s.drop 10).toString))
  let probe := fun (os mode : String) (present : List String) =>
    IO.FS.withTempDir fun dir => do
      let sudo := dir / "sudo"
      let brew := dir / "brew"
      writeProgram sudo
          "#!/bin/sh\n\
         test \"$1\" = apt-get || exit 90\n\
         shift\n\
         printf '%s\\0' apt-get \"$@\" >> \"$INSTALL_LOG\"\n\
         if [ \"$1\" = update ]; then\n\
         \x20 [ \"$INSTALL_MODE\" != update-fail ] || exit 93\n\
         \x20 : > \"$INSTALL_READY\"\n\
         elif [ \"$INSTALL_MODE\" = fail ]; then\n\
         \x20 exit 91\n\
         elif [ \"$INSTALL_MODE\" != fresh ] && [ ! -e \"$INSTALL_READY\" ]; then\n\
         \x20 exit 92\n\
         fi\n"
          0o700
      writeProgram brew
          "#!/bin/sh\n\
         printf '%s\\0' brew \"$@\" >> \"$INSTALL_LOG\"\n\
         [ \"$INSTALL_MODE\" != fail ]\n"
          0o700
      for tool in present do
        writeProgram (dir / tool) "#!/bin/sh\nexit 0\n" 0o700
      let log := dir / "install.log"
      IO.FS.writeFile log ""
      let out ←
        IO.Process.output
            { cmd := "/bin/bash", args := #["--noprofile", "--norc", "-e", "-c", script]
              env :=
                #[("RUNNER_OS", some os), ("PATH", some dir.toString),
                  ("INSTALL_LOG", some log.toString),
                  ("INSTALL_READY", some (dir / "install.ready").toString),
                  ("INSTALL_MODE", some mode)] }
      return (out.exitCode, ← IO.FS.readFile log)
  let install := "apt-get\x00install\x00-y\x00-qq\x00--no-install-recommends\x00"
  let fish := install ++ "fish\x00zsh\x00"
  let retry := fish ++ "apt-get\x00update\x00-qq\x00" ++ fish
  expect ((← probe "Linux" "fresh" ["clang"]) == (0, fish))
      "CI uses the runner's package index when installation succeeds"
  expect ((← probe "Linux" "stale" ["clang"]) == (0, retry))
      "CI refreshes stale package indexes and retries installation"
  let bad ← probe "Linux" "fail" ["clang"]
  expect (bad.1 != 0 && bad.2 == retry)
      "CI fails when dependency installation still fails after refreshing"
  let update ← probe "Linux" "update-fail" ["clang"]
  expect (update.1 != 0 && update.2 == fish ++ "apt-get\x00update\x00-qq\x00")
      "CI stops when refreshing package indexes fails"
  expect ((← probe "Linux" "fresh" ["fish", "zsh", "clang"]) == (0, ""))
      "CI skips package tools when Linux dependencies are present"
  expect ((← probe "Linux" "fresh" ["fish", "zsh"]) == (0, install ++ "clang\x00"))
      "CI installs only clang when fish and zsh are present"
  expect ((← probe "Linux" "fresh" []) == (0, install ++ "fish\x00zsh\x00clang\x00"))
      "CI installs every missing Linux dependency in one invocation"
  expect ((← probe "macOS" "fresh" ["fish"]) == (0, ""))
      "CI skips package tools when macOS fish is present"
  expect ((← probe "macOS" "fresh" []) == (0, "brew\x00install\x00fish\x00"))
      "CI installs missing macOS fish through Homebrew"
  let mac ← probe "macOS" "fail" []
  expect (mac.1 != 0 && mac.2 == "brew\x00install\x00fish\x00")
      "CI fails when macOS dependency installation fails"

def verificationInputs (root : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let git := fun (args : Array String) => do
      let out ←
        IO.Process.output { cmd := "git", args, cwd := some dir.toString, env := fixtureEnv }
      unless out.exitCode == 0 do
        throw (IO.userError s!"verification fixture git failed: {out.stderr}")
    git #["init", "--quiet"]
    git #["config", "core.fileMode", "true"]
    IO.FS.createDirAll (dir / "specs")
    let input := dir / "source with spaces.lean"
    IO.FS.writeFile input "def value := 1\n"
    let docs := ["AGENTS.md", "SCRATCHPAD.md", "specs/active.md"]
    for path in docs do
      IO.FS.writeFile (dir / path) "Documentation.\n"
    git #["add", "."]
    let probe :=
      IO.Process.output
        { cmd := "sh", args := #[s!"{root}/scripts/ci-inputs.sh"], cwd := some dir.toString,
          env := fixtureEnv }
    let original ← probe
    let key := original.stdout.trimAscii.toString
    expect (original.exitCode == 0 && key.length == 40) "verification inputs produce a content key"
    let checkKey := fun (same : Bool) => do
      let next ← probe
      return next.exitCode == 0 && next.stdout.trimAscii.toString.length == 40 &&
          ((next.stdout == original.stdout) == same)
    expect (← checkKey true) "unchanged inputs keep their verification key"
    for name in ["RUNNER_OS", "RUNNER_ARCH", "ImageOS", "ImageVersion"] do
      let value := (← IO.getEnv name).getD "" ++ "-changed"
      let image ←
        IO.Process.output
            { cmd := "sh", args := #[s!"{root}/scripts/ci-inputs.sh"], cwd := some dir.toString,
              env := fixtureEnv.push (name, some value) }
      expect (image.exitCode == 0 && image.stdout != original.stdout)
          s!"changed {name} invalidates completed verification"
    IO.FS.writeFile input "def value := 2\n"
    let dirty ← probe
    expect (dirty.exitCode != 0 && dirty.stdout.isEmpty)
        "unstaged input changes cannot reuse an indexed verification"
    git #["add", "."]
    let changed ← probe
    expect (changed.exitCode == 0 && changed.stdout != original.stdout)
        "changed source invalidates completed verification"
    IO.FS.writeFile input "def value := 1\n"
    git #["add", "."]
    let unknown := dir / "new-input.data"
    IO.FS.writeFile unknown "new input\n"
    let untracked ← probe
    expect (untracked.exitCode != 0 && untracked.stdout.isEmpty)
        "untracked inputs fail closed before a verification key is emitted"
    git #["add", "."]
    expect (← checkKey false) "new input kinds invalidate completed verification"
    git #["rm", "--quiet", "-f", "new-input.data"]
    for path in docs do
      IO.FS.writeFile (dir / path) "Updated documentation.\n"
      git #["add", "."]
      expect (← checkKey false) s!"documentation changes invalidate verification: {path}"
      IO.FS.writeFile (dir / path) "Documentation.\n"
      git #["add", "."]
    Os.Shell.chmod input.toString 0o755
    git #["add", "."]
    expect (← checkKey false) "file mode changes invalidate verification"
    Os.Shell.chmod input.toString 0o644
    git #["add", "."]
    git #["mv", "source with spaces.lean", "renamed.lean"]
    expect (← checkKey false) "renamed input paths invalidate verification despite identical bytes"
    git #["rm", "--quiet", "-f", "renamed.lean"]
    for path in docs do
      git #["rm", "--quiet", "-f", "--", path]
    let empty ← probe
    expect (empty.exitCode != 0 && empty.stdout.isEmpty)
        "an empty verification inventory is rejected"
    IO.FS.removeDirAll (dir / ".git")
    let missing ← probe
    expect (missing.exitCode != 0 && missing.stdout.isEmpty)
        "unreadable source inventory cannot emit a verification key"

def inputsTakeNoLock (root : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let run := fun (cmd : String) (args : Array String) => do
      let out ← IO.Process.output { cmd, args, cwd := some dir.toString, env := fixtureEnv }
      unless out.exitCode == 0 do
        throw (IO.userError s!"lock fixture setup ({cmd}): {out.stderr}")
      return out.stdout
    discard <| run "git" #["init", "--quiet"]
    holdFilter dir "input.lean"
    IO.FS.writeFile (dir / "input.lean") "def value := 1\n"
    discard <| run "git" #["add", "."]
    let script := s!"{root}/scripts/ci-inputs.sh"
    let key ← run "sh" #[script]
    discard <| run "touch" #["-t", "200001010000", "input.lean"]
    let read ← heldRun dir "sh" #[script]
    let ok := read.ended == some 0 && read.out == key && read.compared && !read.held && !read.locked
    unless ok do
      IO.eprintln
          s!"inputs fixture: ended {read.ended}, compared {read.compared}, held {read.held}, lock \
          left {read.locked}:\n{read.out}{read.err}"
    expect ok
        "a read of the verification inputs keys a touched input as before and takes no lock on the \
        index, which a kill would leave"

def lakeBuilds (root : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    IO.FS.createDirAll (dir / "Probe")
    IO.FS.writeFile (dir / "lean-toolchain") (← IO.FS.readFile s!"{root}/lean-toolchain")
    IO.FS.writeFile (dir / "lakefile.lean")
        "import Lake\nopen Lake DSL\npackage cacheProbe where\n\
       \x20 leanOptions := #[⟨`warningAsError, true⟩]\nlean_lib Probe\n"
    let source := dir / "Probe.lean"
    let dep := dir / "Probe" / "Dep.lean"
    let good := "import Probe.Dep\nexample : dependency = 1 := rfl\n"
    IO.FS.writeFile source good
    IO.FS.writeFile dep "def dependency : Nat := 1\n"
    let lake ← lakeVariables
    let build := fun (flags : Array String) =>
      IO.Process.output
        { cmd := s!"{root}/lake"
          args := #["--dir", dir.toString, "--no-ansi", "--rehash"] ++ flags ++ #["build", "Probe"]
          cwd := some root, env := lake }
    let seed : IO Unit := do
      let out ← build #["--wfail"]
      if out.exitCode != 0 then
        throw (IO.userError s!"Lake probe setup failed:\n{out.stdout}{out.stderr}")
    let check := fun (out : IO.Process.Output) (code : UInt32) (detail label : String) => do
      let ok := out.exitCode == code && has out.stdout detail
      if !ok then
        IO.eprintln s!"Lake probe exited {out.exitCode}:\n{out.stdout}{out.stderr}"
      expect ok label
    seed
    check (← build #["--wfail", "--no-build"]) 0 "All targets up-to-date"
        "unchanged Lake artifacts are reused without compilation"
    let artifact := dir / ".lake" / "build" / "lib" / "lean" / "Probe" / "Dep.olean"
    let compiled ← IO.FS.readBinFile artifact
    IO.FS.writeFile artifact "invalid cached dependency\n"
    check (← build #["--wfail"]) 1 "invalid header"
        "a changed dependency artifact cannot hide behind its cached hash"
    IO.FS.writeBinFile artifact compiled
    seed
    IO.FS.writeFile dep "def dependency : Nat := 2\n"
    check (← build #["--wfail"]) 1 "dependency = 1"
        "a changed dependency rechecks its cached importer"
    IO.FS.writeFile dep "def dependency : Nat := 1\n"
    seed
    IO.FS.writeFile source "import Probe.Dep\nexample : dependency = 2 := rfl\n"
    check (← build #["--wfail"]) 1 "dependency = 2"
        "changed source cannot reuse a previously valid artifact"
    IO.FS.writeFile source
        "import Probe.Dep\nset_option warningAsError false\n\
       def warningProbe (unused : Nat) : Nat := dependency\n"
    let warning ← build #[]
    if warning.exitCode != 0 || !has warning.stdout "warning:" then
      throw (IO.userError s!"Lake warning setup failed:\n{warning.stdout}{warning.stderr}")
    check (← build #["--wfail", "--no-build"]) 1 "warning:"
        "cached warnings fail even when warningAsError is locally disabled"

def offline : Array (String × Option String) :=
  let proxy := some "http://127.0.0.1:9"
  #[("GIT_ALLOW_PROTOCOL", some "file"), ("http_proxy", proxy), ("https_proxy", proxy),
    ("HTTP_PROXY", proxy), ("HTTPS_PROXY", proxy), ("ALL_PROXY", proxy), ("all_proxy", proxy),
    ("no_proxy", none), ("NO_PROXY", none)]

def copyPackage (source copy : System.FilePath) : IO Unit := do
  let git := fun (args : Array String) => do
    let out ← IO.Process.output { cmd := "git", args, env := fixtureEnv }
    unless out.exitCode == 0 do
      throw (IO.userError s!"package copy: git {" ".intercalate args.toList}: {out.stderr}")
    return out.stdout.trimAscii.toString
  let held ← git #["-C", source.toString, "rev-parse", "HEAD"]
  let url ← git #["-C", source.toString, "remote", "get-url", "origin"]
  discard <|
      git #["clone", "--quiet", "--no-checkout", "--no-hardlinks", source.toString, copy.toString]
  discard <| git #["-C", copy.toString, "checkout", "--quiet", "--detach", held]
  discard <| git #["-C", copy.toString, "remote", "set-url", "origin", url]

def lakeDrivers (root : String) : IO Unit :=
  IO.FS.withTempDir fun base => do
    let project := base / "project with spaces"
    IO.FS.createDirAll (project / "scripts")
    for file in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"] do
      IO.FS.writeFile (project / file) (← IO.FS.readFile s!"{root}/{file}")
    let fetched := System.FilePath.mk root / ".lake" / "packages"
    IO.FS.createDirAll (project / ".lake" / "packages")
    for entry in ← fetched.readDir do
      copyPackage entry.path (project / ".lake" / "packages" / entry.fileName)
    let mut required : Array (System.FilePath × System.FilePath) :=
      #[(System.FilePath.mk s!"{root}/first", project / "first")]
    for entry in ← System.FilePath.readDir s!"{root}/packages" do
      required := required.push (entry.path, project / "packages" / entry.fileName)
    for (source, copy) in required do
      IO.FS.createDirAll copy
      for file in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"] do
        if ← (source / file).pathExists then
          IO.FS.writeFile (copy / file) (← IO.FS.readFile (source / file))
    let toolchain := (← IO.FS.readFile s!"{root}/lean-toolchain").trimAscii.toString
    let lake ← lakeVariables
    let lake := lake ++ offline ++ #[("ELAN_TOOLCHAIN", some toolchain)]
    for (verb, file) in [("test", "verify.sh"), ("lint", "lint.sh")] do
      let script := project / "scripts" / file
      let run :=
        IO.Process.output
          { cmd := s!"{root}/lake", args := #["--dir", project.toString, "--no-ansi", verb]
            cwd := some base.toString, env := lake }
      let check := fun (out : IO.Process.Output) (ok : Bool) (label : String) => do
        unless ok do
          IO.eprintln s!"lake {verb} exited {out.exitCode}:\n{out.stdout}{out.stderr}"
        expect ok label
      let marker := s!"{verb} driver reached"
      IO.FS.writeFile script
          s!"#!/bin/sh\n[ -f lean-toolchain ] || exit 99\nprintf '%s\\n' '{marker}'\n"
      let passed ← run
      check passed (passed.exitCode == 0 && has passed.stdout marker)
          s!"lake {verb} invokes the configured script in its project directory"
      IO.FS.writeFile script s!"#!/bin/sh\nprintf '%s\\n' '{marker}' >&2\nexit 42\n"
      let failed ← run
      check failed (failed.exitCode == 42 && has failed.stderr marker)
          s!"lake {verb} preserves the verifier's exit status and diagnostics"
      IO.FS.removeFile script
      let missing ← run
      check missing (missing.exitCode != 0 && has (missing.stdout ++ missing.stderr) file)
          s!"lake {verb} rejects a missing verifier"

def aloneVariables : IO Unit := do
  let key := "LINGER_CI_ALONE"
  let before ← IO.getEnv key
  let during ← withVariables #[(key, some "alone")] (IO.getEnv key)
  let after ← IO.getEnv key
  let beside ← IO.mkRef (none : Option (Except IO.Error (Option String)))
  together
      [do
        let outcome ← (withVariables #[(key, some "beside")] (IO.getEnv key)).toBaseIO
        beside.set (some outcome)]
  let threw :=
    match ← beside.get with
    | some (.error _) => true
    | _ => false
  expect (during == some "alone" && after == before && threw && (← IO.getEnv key) == before)
      "an environment change holds for its action alone and throws beside other checks"

def startsOnAllowlist : IO Unit := do
  let out ← IO.Process.output { cmd := "env" }
  let seen :=
    ((lines out.stdout).filterMap fun line =>
        match line.splitOn "=" with
        | name :: value :: rest => some (name, "=".intercalate (value :: rest))
        | _ => none).toArray
  let mut want := processSettings (← processRoot)
  for name in passedOn ++ suiteControls do
    if let some value← IO.getEnv name then
      want := want.push (name, value)
  let extra := seen.filter fun (name, _) => !want.any (·.1 == name)
  let missing := want.filter fun (name, _) => !seen.any (·.1 == name)
  let wrong := want.filter fun (name, value) => seen.any fun (n, v) => n == name && v != value
  expect (out.exitCode == 0 && extra.isEmpty && missing.isEmpty && wrong.isEmpty)
      s!"a program started with no environment of its own has the allowlist and the process's \
        scratch settings alone (extra {extra.map (·.1)}, missing {missing.map (·.1)}, wrong \
        {wrong.map (·.1)})"

def refusesLeftRoot : IO Unit := do
  let child ←
    IO.Process.spawn
        { cmd := "sh"
          args :=
            #["-c",
              "mkdir \"$0/linger-process-$$\" && echo made >&2 && \
                exec \"$1\" delivery no-such-check",
              socketRoot.toString, (← IO.appPath).toString]
          stdout := .null, stderr := .piped }
  let root := processRootOf child.pid
  let err ← child.stderr.readToEnd
  let code ← child.wait
  let made := err.startsWith "made\n"
  let kept ← root.isDir
  if made && kept then
    IO.FS.removeDirAll root
  expect (code == 1 && made && kept && has err s!"cannot make this process's own directory, {root}")
      "a verification executable refuses a directory of its own already there and leaves it"

def refusesPlanted : IO Unit :=
  IO.FS.withTempDir fun target => do
    IO.FS.writeFile (target / "kept") "kept"
    let planted := Env.dirOf "planted" (← Os.Shell.getpid)
    let linked ←
      IO.Process.output { cmd := "ln", args := #["-s", target.toString, planted.toString] }
    try
      let made ←
        withVariables #[("LINGER_TEST_DIR", none)] do
            let made ← (Env.make "planted").toBaseIO
            if let .ok e := made then
              e.retire false
            return made
      let refused :=
        match made with
        | .error err => has (toString err) s!"cannot make this process's own directory, {planted}"
        | .ok _ => false
      let left ← (← target.readDir).mapM fun entry => pure entry.fileName
      let kept ← readText (target / "kept")
      expect (linked.exitCode == 0 && refused && left == #["kept"] && kept == "kept")
          s!"a suite refuses a link planted at the name of its state directory and leaves the \
            directory it names as it was (refused {refused}, left {left.toList})"
    finally
      if let .ok _← planted.symlinkMetadata.toBaseIO then
        IO.FS.removeFile planted

def settleWaits : IO Unit := do
  let waits (what : String) (act : IO Unit) : IO Unit := do
    let keeper ← IO.mkRef (none : Option UInt32)
    let held ←
      whileHeld
          (do
            let some (pid, report) ←
              withSentinel fun fd =>
                  Os.Shell.spawnKeeping "/bin/sleep" #["600"] #[fd] | return false
            Os.Shell.close report
            keeper.set (some pid)
            return true)
          (do
            let some pid ← keeper.get | return false
            discard <| Os.Shell.signalChild pid Os.Shell.sigkill
            return (← endingOf pid) == some (.signaled 9))
          300 do
          let begun ← Os.Shell.monotonicMs
          act
          return (← Os.Shell.monotonicMs) - begun
    expect (held.taken && held.outlasted)
        s!"{what} does not return while a process holds a copy of a descriptor this one had open"
    expect (held.released && held.result < hangMs)
        s!"{what} returns once that process has ended (after {held.result} ms)"
  waits "settle" settle
  IO.FS.withTempDir fun dir => do
      let path := (dir / "lock").toString
      let lock ← holdLock 0o600 path
      let taken := !(← lockFree path)
      waits "closeEverywhere" do
          if lock ≥ 0 then
            closeEverywhere lock.toUInt64.toUInt32
      expect
          (lock ≥ 0 && taken && (← lockFree path) && (← lockFree (dir / "none").toString) &&
            !(← (dir / "none").pathExists))
          "lockFree tells a lock a process holds from one let go, and makes no file where none is"
      waits "writeProgram" (writeProgram (dir / "program") "#!/bin/sh\n")
      let (hold, release) ← nameHold dir.toString "name"
      let named ← hold
      waits "the release of a name's locks" do
          if named then
            discard release
      let first := s!"{dir}/other.lock"
      let (attempt, letGo) ← nameTry dir.toString "other"
      IO.FS.createDirAll (dir / ".locks")
      let second ← holdLock 0o600 s!"{dir}/.locks/other.lock"
      let both ← attempt
      let partly := !(← lockFree first)
      let heldBoth ← letGo
      let freed ← lockFree first
      if second ≥ 0 then
        closeEverywhere second.toUInt64.toUInt32
      let whole ← attempt
      let wholly ← letGo
      expect (second ≥ 0 && !both && partly && !heldBoth && freed && whole && wholly)
          "one attempt at a name takes of its two locks the one that is free, says that it holds \
            not both, and lets it go, and takes both once both are free"

def run : IO UInt32 := do
  let root ← repoRoot
  let script := s!"{root}/scripts/ci-runners.sh"
  let made ← IO.mkRef ([] : List String)
  let repo (path : String) : IO (String × String) := do
    let (dir, base) ← repoWithChange path
    made.modify (dir :: ·)
    return (dir, base)
  try
    let (other, otherBase) ← repo "README.md"
    let (shim, shimBase) ← repo "packages/os/c/shim.c"
    let (wrapper, wrapperBase) ← repo "lake"
    expect ((← runners script other "push" "refs/heads/main" otherBase) == ubuntuOnly)
        "a push to main asks for ubuntu alone"
    expect ((← runners script other "pull_request" "refs/pull/7/merge" otherBase) == ubuntuOnly)
        "a pull request asks for ubuntu alone"
    expect ((← runners script shim "push" "refs/heads/main" shimBase) == both)
        "a push that changes packages/os/c/shim.c asks for both platforms"
    expect ((← runners script wrapper "pull_request" "refs/pull/7/merge" wrapperBase) == both)
        "a pull request that changes ./lake asks for both platforms"
    expect
        ((←
            runners script other "push" "refs/heads/main"
                "0000000000000000000000000000000000000000") ==
          both)
        "a push without a known base asks for both platforms"
    expect
        ((←
            runners script other "push" "refs/heads/main"
                "1111111111111111111111111111111111111111") ==
          both)
        "a push from a base this clone lacks asks for both platforms"
    let unborn ←
      IO.Process.output
          { cmd := "git", args := #["symbolic-ref", "HEAD", "refs/heads/unborn"], cwd := some other,
            env := fixtureEnv }
    if unborn.exitCode != 0 then
      throw (IO.userError s!"probe repo setup failed: {unborn.stderr}")
    let failedDiff ←
      IO.Process.output
          { cmd := "sh", args := #[script, "push", "refs/heads/main", otherBase], cwd := some other,
            env := fixtureEnv }
    expect
        (failedDiff.exitCode != 0 && failedDiff.stdout.trimAscii.isEmpty &&
          has failedDiff.stderr "HEAD")
        "a failed diff fails without emitting a runner matrix"
  finally
    for dir in ← made.get do
      IO.FS.removeDirAll (System.FilePath.mk dir)
  expect ((← runners script root "push" "refs/tags/v1.2.3") == both)
      "a v* tag asks for both platforms"
  expect ((← runners script root "workflow_dispatch" "refs/heads/main") == both)
      "a manual run asks for both platforms"
  let dated ← IO.mkRef ([] : List String)
  try
    let fresh ← repoWithCommit 1
    dated.modify (fresh :: ·)
    let boundary ← repoWithCommit 31
    dated.modify (boundary :: ·)
    let stale ← repoWithCommit 45
    dated.modify (stale :: ·)
    expect ((← runners script fresh "schedule" "refs/heads/main") == both)
        "a scheduled run with a recent commit asks for both platforms"
    expect ((← runners script boundary "schedule" "refs/heads/main") == both)
        "a scheduled run sees a commit from the start of a 31-day month"
    expect ((← runners script stale "schedule" "refs/heads/main") == noRunners)
        "a scheduled run on a month without commits asks for no runners"
    IO.FS.removeDirAll (System.FilePath.mk fresh / ".git")
    let freshDir := System.FilePath.mk fresh
    let failed ←
      IO.Process.output
          { cmd := "sh", args := #[script, "schedule", "refs/heads/main"], cwd := some fresh,
            env :=
              fixtureEnv ++
                #[("GIT_CEILING_DIRECTORIES", some (freshDir.parent.getD freshDir).toString),
                  ("LC_ALL", some "C")] }
    expect
        (failed.exitCode != 0 && failed.stdout.trimAscii.isEmpty &&
          has failed.stderr "not a git repository")
        "unreadable history fails without emitting a runner matrix"
  finally
    for dir in ← dated.get do
      IO.FS.removeDirAll (System.FilePath.mk dir)
  aloneVariables
  startsOnAllowlist
  refusesLeftRoot
  refusesPlanted
  guardsPlaces
  settleWaits
  together
      [lakeBuilds root, lakeDrivers root, do
        suiteRunner
        leakLook, do
        dependencyInstall root
        verificationInputs root
        inputsTakeNoLock root]
  finish

end Verify.Ci
