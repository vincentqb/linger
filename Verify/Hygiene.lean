module

import Verify.Harness

public section

/-! # Verify.Hygiene — source checks and pre-commit against real Git indexes

Fixtures run the repository's actual script from temporary repositories. A failed
fixture must name the offending path and check; an arbitrary subprocess error is
not evidence that hygiene worked. Installed hooks must check the staged snapshot
and preserve unstaged edits. The source gates run against a scratch copy of this
repository's index and must fail when a gated path is missing from it.
-/

namespace Verify.Hygiene

open Verify.Harness

private def command (cwd : System.FilePath) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args, cwd := some cwd.toString, env := fixtureEnv }
  unless out.exitCode == 0 do
    throw (IO.userError s!"hygiene fixture setup ({cmd}): {out.stdout}{out.stderr}")
  return out.stdout

private def git (cwd : System.FilePath) (args : Array String) : IO String :=
  command cwd "git" (#["-c", "core.autocrlf=false", "-c", "core.safecrlf=false"] ++ args)

/-- Run the script from `cwd` and judge it: success, or exit 1 naming `path` and
`diagnostic`. `also` is read after the script runs and must hold too. -/
private def check (script : String) (cwd : System.FilePath) (path diagnostic label : String)
    (also : IO Bool := pure true) : IO Unit := do
  let out ←
    IO.Process.output
        { cmd := "sh", args := #[script], cwd := some cwd.toString, env := fixtureEnv }
  let verdict :=
    if diagnostic.isEmpty then out.exitCode == 0
    else out.exitCode == 1 && has out.stderr path && has out.stderr diagnostic
  let ok := verdict && (← also)
  unless ok do
    IO.eprintln s!"hygiene fixture exited {out.exitCode}:\n{out.stdout}{out.stderr}"
  expect ok label

/-- The stamp gate alone, as `scripts/gates.sh` runs its parts, `fail` stopping it, from a fixture
repository, with the gates' parts under the tree at `$1`. -/
private def stampAlone : String :=
  "set -e\nfail() { printf 'GATE FAIL: %s\\n' \"$1\" >&2; exit 1; }\n\
   . \"$1/scripts/gates/code.sh\"\n. \"$1/scripts/gates/stamp.sh\"\nprintf 'stamp OK\\n'\n"

/-- A fresh Git repository in its own temporary directory. -/
private def withRepo (body : System.FilePath → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun repo => do
    let _ ← git repo #["init", "-q"]
    body repo

/-- One tracked file in a repository path with spaces; the check must also leave
the file's bytes unchanged. -/
private def fixture (script path content : String) (executable : Bool) (diagnostic label : String) :
    IO Unit :=
  IO.FS.withTempDir fun dir => do
    let repo := dir / "repo with spaces"
    IO.FS.createDirAll repo
    let _ ← git repo #["init", "-q"]
    let file := repo / path
    IO.FS.createDirAll file.parent.get!
    IO.FS.writeFile file content
    Os.Shell.chmod file.toString (if executable then 0o755 else 0o644)
    let _ ← git repo #["add", "--", path]
    check script repo path diagnostic label (return (← IO.FS.readFile file) == content)

def run : IO UInt32 := do
  let root ← command (← IO.currentDir) "git" #["rev-parse", "--show-toplevel"]
  let script := s!"{root.trimAscii}/scripts/hygiene.sh"
  let atLimit := String.ofList (List.replicate (256 * 1024 - 1) 'x') ++ "\n"
  let atChallengeLimit := String.ofList (List.replicate (512 * 1024 - 1) 'x') ++ "\n"
  let packageChallenge := String.ofList (List.replicate (300 * 1024 - 1) 'x') ++ "\n"
  for (path, content, executable, diagnostic, label) in
    [("empty.txt", "", false, "", "hygiene accepts an empty file"),
      ("newline.txt", "\n", false, "", "hygiene accepts a single newline"),
      ("nested/a file.lean", "def café := \"λ\"\n\n-- end\n", false, "",
        "hygiene accepts Unicode, interior blank lines and paths with spaces"),
      ("line breaks.md", "first  \nsecond\n", false, "", "hygiene preserves Markdown hard breaks"),
      ("line breaks.Md", "first  \nsecond\n", false, "",
        "hygiene recognizes Markdown extensions case insensitively"),
      ("-odd=name\\with\ttab.txt", "clean\n", false, "",
        "hygiene handles option-like paths, backslashes and tabs"),
      ("script with spaces.sh", "#!/bin/sh\nexit 0\n", true, "",
        "hygiene accepts an executable with a shebang"),
      ("markers.txt", "text <<<<<<< main\ntext =======\ntext >>>>>>> branch\n", false, "",
        "hygiene accepts inline marker text"),
      ("history.md", "||||||| parent of a historical change\n", false, "",
        "hygiene preserves standalone base labels in the immutable history"),
      ("heading.md", "Heading\n========\n", false, "",
        "hygiene accepts Markdown heading underlines"),
      ("newline\nname.txt", "clean\n", false, "", "hygiene handles newlines in tracked paths"),
      ("source with spaces.lean", "def x := 0 \n", false, "trailing whitespace",
        "hygiene rejects trailing spaces"),
      ("tab.txt", "text\t\n", false, "trailing whitespace", "hygiene rejects trailing tabs"),
      ("one.md", "text \n", false, "trailing whitespace",
        "hygiene rejects one trailing Markdown space"),
      ("three.md", "text   \n", false, "trailing whitespace",
        "hygiene rejects extra Markdown spaces"),
      ("blank.md", "text\n  \nend\n", false, "trailing whitespace",
        "hygiene rejects whitespace-only Markdown lines"),
      ("tab.md", "text\t  \n", false, "trailing whitespace",
        "hygiene rejects tabs before Markdown hard breaks"),
      ("missing.txt", "text", false, "final newline", "hygiene rejects a missing final newline"),
      ("blank.txt", "text\n\n", false, "trailing blank",
        "hygiene rejects extra trailing blank lines"),
      ("blank-only.txt", "\n\n", false, "trailing blank",
        "hygiene rejects multiple newline-only lines"),
      ("crlf.txt", "text\r\n", false, "carriage return", "hygiene rejects CRLF"),
      ("mixed.txt", "first\nsecond\r\n", false, "carriage return",
        "hygiene rejects mixed line endings"),
      ("cr.txt", "first\rsecond\n", false, "carriage return",
        "hygiene rejects bare carriage returns"),
      ("ours.txt", "<<<<<<< main\n", false, "conflict marker",
        "hygiene rejects opening conflict markers"),
      ("separator.txt", "=======\n", false, "conflict marker",
        "hygiene rejects conflict separators"),
      ("theirs.txt", ">>>>>>> branch\n", false, "conflict marker",
        "hygiene rejects closing conflict markers"),
      ("bare.txt", "<<<<<<<\n", false, "conflict marker", "hygiene rejects bare conflict markers"),
      ("executable.txt", "text\n", true, "executable without shebang",
        "hygiene rejects executable text without a shebang"),
      ("script.sh", "#!/bin/sh\nexit 0\n", false, "shebang without executable",
        "hygiene rejects nonexecutable scripts"),
      ("empty-executable", "", true, "executable without shebang",
        "hygiene rejects empty executables"),
      ("limit.txt", atLimit, false, "", "hygiene accepts exactly 256 KiB"),
      ("too big.txt", "x" ++ atLimit, false, "256 KiB", "hygiene rejects one byte over 256 KiB"),
      ("SCRATCHPAD.md", "x" ++ atLimit, false, "256 KiB",
        "hygiene applies the size limit to former work logs"),
      ("nested/SCRATCHPAD.md", "x" ++ atLimit, false, "256 KiB",
        "hygiene applies the size limit to nested work logs"),
      ("Challenge.lean", atChallengeLimit, false, "",
        "hygiene accepts linger's challenge at exactly 512 KiB"),
      ("Challenge.lean", "x" ++ atChallengeLimit, false, "512 KiB",
        "hygiene rejects linger's challenge one byte over 512 KiB"),
      ("packages/x/Challenge.lean", packageChallenge, false, "",
        "hygiene accepts a package's challenge over 256 KiB"),
      ("nested/Challenge.lean", "x" ++ atLimit, false, "256 KiB",
        "hygiene limits a challenge in any other directory to 256 KiB"),
      ("packages/x/y/Challenge.lean", "x" ++ atLimit, false, "256 KiB",
        "hygiene limits a challenge nested in a package to 256 KiB"),
      ("MyChallenge.lean", "x" ++ atLimit, false, "256 KiB",
        "hygiene limits a file whose name only ends as a challenge's to 256 KiB"),
      ("Challenge.lean.bak", "x" ++ atLimit, false, "256 KiB",
        "hygiene limits a file whose name only begins as a challenge's to 256 KiB"),
      ("SCRATCHPAD.md", "bad \n", false, "trailing whitespace",
        "hygiene checks whitespace in former work logs"),
      ("Challenge.lean",
        "def a : List String := [\"--\", \"/-\", \"\\\"--\", r#\"say \"-/\" -- \"#]\n\
         def b : Char × String := ('\"', \"--\")\n\
         def c : List Char := ['-', '/', '\\'', '\\\\', '…', '\\x1b']\n\
         theorem t (x' : Nat) : x' = x' := sorry\n",
        false, "", "hygiene accepts comment markers inside a challenge's literals"),
      ("NotChallenge.lean", "-- a comment\n/-! a module doc -/\n", false, "",
        "hygiene leaves comments outside a challenge alone"),
      ("Challenge.lean", "theorem t : True := by\n  trivial -- why\n", false,
        "Challenge.lean:2: comment in a challenge",
        "hygiene rejects a line comment in a challenge"),
      ("packages/p/Challenge.lean", "module\n\n/-! What is claimed -/\n", false,
        "packages/p/Challenge.lean:3: comment in a challenge",
        "hygiene rejects a module doc in a package's challenge"),
      ("Challenge.lean", "/-- The hole. -/\ndef x : Nat := sorry\n", false,
        "Challenge.lean:1: comment in a challenge", "hygiene rejects a doc comment in a challenge"),
      ("Challenge.lean", "def x : Nat := /- a /- nested -/ one -/ sorry\n", false,
        "Challenge.lean:1: comment in a challenge",
        "hygiene rejects a block comment in a challenge"),
      ("Challenge.lean", "def s := \"\\\"\"\n-- after an escaped quote\n", false,
        "Challenge.lean:2: comment in a challenge",
        "hygiene ends a challenge's string at its closing quote, not an escaped one"),
      ("Challenge.lean", "def c := '\"'\n-- after a quote character\n", false,
        "Challenge.lean:2: comment in a challenge",
        "hygiene reads a challenge's quote character as a character, not a string"),
      ("Challenge.lean", "def s := r\"\\\"\n-- after a raw string\n", false,
        "Challenge.lean:2: comment in a challenge",
        "hygiene ends a challenge's raw string at its first quote")] do
    fixture script path content executable diagnostic label
  withRepo fun repo => do
      IO.FS.writeFile (repo / "untracked file.txt") "bad \r\n\n"
      check script repo "" "" "hygiene ignores untracked files in an empty index"
  withRepo fun repo => do
      IO.FS.writeFile (repo / "target with spaces") "bad \r\n\n"
      let _ ← command repo "ln" #["-s", "target with spaces", "tracked link"]
      let _ ← git repo #["add", "--", "tracked link"]
      check script repo "" "" "hygiene does not follow tracked symbolic links"
  withRepo fun repo => do
      IO.FS.writeBinFile (repo / "binary fixture") (ByteArray.mk #[0, 13, 10, 32, 32, 255])
      let _ ← git repo #["add", "--", "binary fixture"]
      check script repo "" "" "hygiene skips binary text checks"
  withRepo fun repo => do
      IO.FS.writeBinFile (repo / "large binary") ((ByteArray.mk #[0]) ++ atLimit.toUTF8)
      let _ ← git repo #["add", "--", "large binary"]
      check script repo "large binary" "256 KiB" "hygiene still limits binary file size"
  withRepo fun repo => do
      IO.FS.writeFile (repo / "tracked.txt") "clean\n"
      let _ ← git repo #["add", "--", "tracked.txt"]
      IO.FS.writeFile (repo / "tracked.txt") "dirty \n"
      IO.FS.createDirAll (repo / "nested")
      check script (repo / "nested") "tracked.txt" "trailing whitespace"
          "hygiene checks working bytes and resolves the root from a subdirectory"
  withRepo fun repo => do
      IO.FS.writeFile (repo / "script.sh") "#!/bin/sh\nexit 0\n"
      Os.Shell.chmod (repo / "script.sh").toString 0o755
      let _ ← git repo #["add", "--", "script.sh"]
      let _ ← git repo #["update-index", "--chmod=-x", "--", "script.sh"]
      check script repo "script.sh" "shebang without executable"
          "hygiene checks the executable mode that Git will publish"
  withRepo fun repo => do
      IO.FS.writeFile (repo / "missing.txt") "clean\n"
      let _ ← git repo #["add", "--", "missing.txt"]
      IO.FS.removeFile (repo / "missing.txt")
      check script repo "missing.txt" "not a regular file"
          "hygiene fails closed on a missing tracked file"
  withRepo fun repo => do
      IO.FS.writeFile (repo / "conflicted.txt") "clean\n"
      let _ ← git repo #["add", "--", "conflicted.txt"]
      let blob ← git repo #["rev-parse", ":conflicted.txt"]
      let _ ← git repo #["update-index", "--force-remove", "--", "conflicted.txt"]
      IO.FS.writeFile (repo / "index entries") s!"100644 {blob.trimAscii} 1\tconflicted.txt\n"
      let _ ← command repo "sh" #["-c", "git update-index --index-info < 'index entries'"]
      check script repo "conflicted.txt" "unmerged index entry"
          "hygiene rejects an unmerged index even with clean working bytes"
  withRepo fun repo => do
      IO.FS.writeFile (repo / ".git" / "index") "broken index\n"
      let out ←
        IO.Process.output
            { cmd := "sh", args := #[script], cwd := some repo.toString, env := fixtureEnv }
      expect (out.exitCode != 0 && has out.stderr "index")
          "hygiene propagates a failed Git inventory"
  IO.FS.withTempDir fun dir => do
      -- Stop Git's upward search at the fixture: a TMPDIR inside a work tree must not lend
      -- it a repository.
      let ceiling := (dir.parent.getD dir).toString
      let out ←
        IO.Process.output
            { cmd := "sh", args := #[script], cwd := some dir.toString,
              env := fixtureEnv.push ("GIT_CEILING_DIRECTORIES", some ceiling) }
      expect (out.exitCode != 0 && has out.stderr "not a git repository")
          "hygiene fails when Git cannot provide the source inventory"
  IO.FS.withTempDir fun dir => do
      let repo := dir / "repo with spaces"
      let tools := dir / "tools"
      IO.FS.createDirAll repo
      IO.FS.createDirAll tools
      let _ ← git repo #["init", "-q"]
      IO.FS.createDirAll (repo / "scripts")
      IO.FS.writeFile (repo / "scripts" / "hygiene.sh") (← IO.FS.readFile script)
      IO.FS.writeFile (repo / "scripts" / "lint.sh")
          (← IO.FS.readFile s!"{root.trimAscii}/scripts/lint.sh")
      IO.FS.writeFile (repo / ".pre-commit-config.yaml")
          (← IO.FS.readFile s!"{root.trimAscii}/.pre-commit-config.yaml")
      -- Exercise the actual configuration without recursively running gates
      -- or linting this deliberately incomplete project.
      IO.FS.writeFile (repo / "scripts" / "gates.sh")
          "#!/bin/sh\nprintf 'source-gates:%s\\n' \"$*\" >> .git/hook-trace\n\
           if [ -f .git/reject-gates ]; then\n\
           printf '%s\\n' 'fixture: source gates rejected' >&2\nexit 42\nfi\n"
      for tool in ["actionlint", "lean-fmt"] do
        IO.FS.writeFile (tools / tool)
            s!"#!/bin/sh\nprintf '{tool}:%s\\n' \"$*\" >> .git/hook-trace\n\
               if [ -f \".git/reject-{tool}-$1\" ]; then\n\
               printf '%s\\n' 'fixture: {tool} rejected' >&2\nexit 43\nfi\n"
        Os.Shell.chmod (tools / tool).toString 0o755
      for name in ["hygiene.sh", "gates.sh", "lint.sh"] do
        Os.Shell.chmod (repo / "scripts" / name).toString 0o755
      IO.FS.writeFile (repo / "staged.txt") "clean\n"
      let _ ← git repo #["add", "--", ".pre-commit-config.yaml", "scripts", "staged.txt"]
      let commitArgs :=
        #["-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "-c",
          "commit.gpgsign=false", "commit", "-q", "--allow-empty", "-m", "fixture"]
      let _ ← git repo commitArgs
      let env :=
        fixtureEnv ++
          #[("PATH", some s!"{tools}:{(← IO.getEnv "PATH").getD ""}"),
            ("PRE_COMMIT_HOME", some (dir / "cache").toString), ("SKIP", none),
            ("PRE_COMMIT_ALLOW_NO_CONFIG", none)]
      let invoke := fun cmd args => IO.Process.output { cmd, args, cwd := some repo.toString, env }
      let installed ← invoke "pre-commit" #["install"]
      unless installed.exitCode == 0 do
        throw (IO.userError s!"hook installation: {installed.stdout}{installed.stderr}")
      let trace := repo / ".git" / "hook-trace"
      let commit := do
        IO.FS.writeFile trace ""
        let out ← invoke "git" commitArgs
        return (out, ← IO.FS.readFile trace)
      let workflowTrace := "source-gates:\nactionlint:-shellcheck= -pyflakes=\n"
      let layoutTrace := workflowTrace ++ "lean-fmt:format --check\n"
      let expected := layoutTrace ++ "lean-fmt:check\n"
      let (empty, calls) ← commit
      expect (empty.exitCode == 0 && calls == expected)
          "pre-commit runs every check once with the intended arguments on an empty commit"
      IO.FS.writeFile (repo / "staged.txt") "bad \n"
      let _ ← git repo #["add", "--", "staged.txt"]
      IO.FS.writeFile (repo / "staged.txt") "clean\n"
      let (hidden, calls) ← commit
      expect
          (hidden.exitCode == 1 &&
            has (hidden.stdout ++ hidden.stderr) "staged.txt:1: trailing whitespace" &&
            calls.isEmpty)
          "pre-commit rejects invalid staged bytes hidden by an unstaged correction"
      expect
          ((← IO.FS.readFile (repo / "staged.txt")) == "clean\n" &&
            (← git repo #["show", ":staged.txt"]) == "bad \n")
          "pre-commit restores unstaged edits and preserves the rejected index"
      let _ ← git repo #["add", "--", "staged.txt"]
      IO.FS.writeFile (repo / "staged.txt") "unstaged \n"
      let (stagedOnly, calls) ← commit
      expect
          (stagedOnly.exitCode == 0 && calls == expected &&
            (← IO.FS.readFile (repo / "staged.txt")) == "unstaged \n" &&
            (← git repo #["show", "HEAD:staged.txt"]) == "clean\n")
          "pre-commit accepts a clean index without committing or changing unstaged bytes"
      let _ ← git repo #["add", "--", "staged.txt"]
      let (invalid, calls) ← commit
      expect
          (invalid.exitCode == 1 &&
            has (invalid.stdout ++ invalid.stderr) "staged.txt:1: trailing whitespace" &&
            calls.isEmpty)
          "pre-commit rejects fully staged invalid content before later checks"
      IO.FS.writeFile (repo / "staged.txt") "clean\n"
      let _ ← git repo #["add", "--", "staged.txt"]
      IO.FS.writeFile (repo / ".git" / "reject-gates") ""
      let (rejected, calls) ← commit
      expect
          (rejected.exitCode == 1 &&
            has (rejected.stdout ++ rejected.stderr) "fixture: source gates rejected" &&
            calls == "source-gates:\n")
          "pre-commit propagates source-gate failure and stops before optional tools"
      IO.FS.removeFile (repo / ".git" / "reject-gates")
      for (tool, arg, expectedCalls) in
        [("actionlint", "-shellcheck=", workflowTrace), ("lean-fmt", "format", layoutTrace),
          ("lean-fmt", "check", expected)] do
        let marker := repo / ".git" / s!"reject-{tool}-{arg}"
        IO.FS.writeFile marker ""
        let (rejected, calls) ← commit
        expect
            (rejected.exitCode == 1 &&
              has (rejected.stdout ++ rejected.stderr) s!"fixture: {tool} rejected" &&
              calls == expectedCalls)
            s!"pre-commit propagates {tool} {arg} failure and stops later checks"
        IO.FS.removeFile marker
      let _ ← git repo #["rm", "--", "staged.txt"]
      let (deleted, calls) ← commit
      expect (deleted.exitCode == 0 && calls == expected)
          "pre-commit runs every check on a deletion-only commit"
  -- A gate failing inside `$(...)` or a pipeline must still stop the gates. A scratch
  -- copy of this repository's index drops one gated module; the files stay in place.
  IO.FS.withTempDir fun dir => do
      let top := root.trimAscii.toString
      let index := dir / "index"
      let current ← git top #["rev-parse", "--path-format=absolute", "--git-path", "index"]
      IO.FS.writeBinFile index (← IO.FS.readBinFile current.trimAscii.toString)
      let env :=
        fixtureEnv.map fun (key, value) =>
          (key, if key == "GIT_INDEX_FILE" then some index.toString else value)
      let removed ←
        IO.Process.output
            { cmd := "git",
              args := #["rm", "-q", "-f", "--cached", "--", "Linger/Target/CoreCode/Name.lean"]
              cwd := some top, env }
      unless removed.exitCode == 0 do
        throw (IO.userError s!"gate fixture setup (git rm): {removed.stderr}")
      let out ←
        IO.Process.output
            { cmd := "sh", args := #[s!"{top}/scripts/gates.sh"], cwd := some top, env }
      let ok :=
        out.exitCode != 0 && has out.stderr "Linger/Target/CoreCode/Name.lean" &&
          !has out.stdout "gates OK"
      unless ok do
        IO.eprintln s!"gates fixture exited {out.exitCode}:\n{out.stdout}{out.stderr}"
      expect ok "source gates fail closed when a gated path leaves the index"
  -- The stamp gate reads whether the tree differs from HEAD without a lock on the index, which a
  -- gate killed meanwhile would leave behind: a file touched but holding HEAD's bytes leaves the
  -- tree as HEAD has it, and the gate compares the file's bytes without the lock, which its clean
  -- filter would hold it under (`heldRun`).
  IO.FS.withTempDir fun repo => do
      let _ ← git repo #["init", "-q"]
      holdFilter repo "input.lean"
      for (path, content) in
        [("Linger/Session/CoreCode/Build.lean", "def stamp : String := \"linger-build:1\"\n"),
          ("Linger/App/Remote.lean",
            "def Remote.fencedBuild : Nat := 1\ndef Remote.sendCountBuild : Nat := 1\n\
            def Remote.keyCountBuild : Nat := 1\ndef Remote.noticeBuild : Nat := 1\n"),
          ("README.md", "Fenced on a host of build 1 or later, and not on a build before 1.\n"),
          ("input.lean", "def value := 1\n")] do
        IO.FS.createDirAll (repo / path).parent.get!
        IO.FS.writeFile (repo / path) content
      let _ ← git repo #["add", "."]
      let _ ←
        git repo
            #["-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "-c",
              "commit.gpgsign=false", "commit", "-q", "-m", "step 1: a fixture"]
      -- A time the index does not hold for it, so that Git compares the file's bytes.
      let _ ← command repo "touch" #["-t", "200001010000", "input.lean"]
      let gate ← heldRun repo "sh" #["-c", stampAlone, "sh", root.trimAscii.toString]
      let ok :=
        gate.ended == some 0 && has gate.out "stamp OK" && gate.compared && !gate.held &&
          !gate.locked
      unless ok do
        IO.eprintln
            s!"stamp fixture: ended {gate.ended}, compared {gate.compared}, held {gate.held}, lock \
            left {gate.locked}:\n{gate.out}{gate.err}"
      expect ok
          "the stamp gate reads a touched file as HEAD has it and takes no lock on the index, which \
          a kill would leave"
  finish

end Verify.Hygiene
