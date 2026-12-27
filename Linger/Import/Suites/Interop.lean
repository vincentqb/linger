module

import Linger.Import.Suites.Recipes
import Linger.Os.CoreCode.Answer
import Linger.Os.CoreCode.Env
import Linger.Target.CoreCode.Name
import Linger.Session.CoreCode.Checkpoint
import all Linger.Import.WorldCode

public section

/-! # Linger.Import.Suites.Interop — a tmux-resurrect save as a read-only source

Each check owns fresh state below a new directory under `socketRoot`, since its
sessions put their sockets there. Its saves sit where tmux-resurrect keeps them for the fixture's
home and data directories, and every linger command it runs is bracketed by a digest of each
directory a save or archive was written to (`Fixture.cli`): a command that writes, moves or
deletes anything there fails the check. Foreign commands only write a fixture marker if
accidentally executed; a subsequent shell command is the completion barrier. No tmux server or
user save is involved.

The parser supplies the common-field projection. Checkpoint fixtures use the
production codec, and the crash check also exercises an actual last detach.
-/

namespace Linger.Import.Suites.Interop

open Verify.Harness
open Linger.Import.Suites.Recipes (paneLine tmuxFixtureEnv sourceNames slowMs)
open Linger.Session.Checkpoint

private def process (args : IO.Process.SpawnArgs) (ms : Nat := hangMs) :
    IO (UInt32 × String × String) := do
  let child ←
    launch
        (spawnGuarded
          { args with
            stdin := .null, stdout := .piped, stderr := .piped })
  match ← waitOrKill child ms with
  | some code =>
    return (code, ← child.stdout.readToEnd, ← child.stderr.readToEnd)
  | none =>
    throw (IO.userError s!"process timed out: {args.cmd} {args.args}")

private structure Fixture where
  root : System.FilePath
  env : Env
  owned : IO.Ref (List (Env × String))
  tmuxEnv : Array (String × Option String)
  /-- The directories a save or a capture archive was written to, which no command may change. -/
  saveDirs : IO.Ref (List System.FilePath)
  /-- What the check found where it asserted otherwise, in the order found, which its `FAIL` line
  says (`Fixture.holds`). -/
  notes : IO.Ref (List String)
  /-- Whether this host measured what the check claims: a check whose claim rests on what the host
  lacks (`Os.Shell.lacks`) clears it, and then says SKIP where it holds (`expectMeasured`). -/
  measured : IO.Ref Bool

/-- Whether `cond` holds; when it does not, `what`, what the check found instead, goes to its
`FAIL` line. -/
private def Fixture.holds (f : Fixture) (cond : Bool) (what : String) : IO Bool := do
  unless cond do
    f.notes.modify (· ++ [what])
  return cond

private def Fixture.procEnv (f : Fixture) : Array (String × Option String) :=
  f.env.procEnv ++
    #[("HOME", some (f.root / "home").toString), ("XDG_DATA_HOME", some (f.root / "data").toString),
      ("LINGER_SESSION", none), ("ENV", none), ("BASH_ENV", none)] ++
    f.tmuxEnv

/-- What a directory holds, as a digest of each entry's name, type, size, modification time and,
for a file, its bytes; `none` for no directory. -/
private def digest (dir : System.FilePath) : IO (Option UInt64) := do
  let some entries ← (dir.readDir).toBaseIO.map (·.toOption) | return none
  let mut acc : UInt64 := 7
  for entry in entries.qsort (·.fileName < ·.fileName) do
    let metadata ← entry.path.symlinkMetadata
    let bytes ←
      if metadata.type == .file then
        IO.FS.readBinFile entry.path
      else
        pure ByteArray.empty
    acc :=
      mixHash acc
        (hash
          (entry.fileName, toString (repr metadata.type), metadata.byteSize,
            toString metadata.modified.sec, metadata.modified.nsec, bytes))
  return some acc

/-- The digests of every directory a save or archive was written to. -/
private def Fixture.saveState (f : Fixture) : IO (List (System.FilePath × Option UInt64)) := do
  (← f.saveDirs.get).mapM fun dir => return (dir, ← digest dir)

/-- Run linger with the fixture's environment, failing the check when the command changed a
directory a save or archive was written to: linger writes, moves and deletes nothing in tmux's
directory. -/
private def Fixture.cli (f : Fixture) (args : Array String)
    (extra : Array (String × Option String) := #[]) (cwd : Option System.FilePath := none) :
    IO (UInt32 × String × String) := do
  let before ← f.saveState
  let result ←
    process { cmd := f.env.bin, args, env := f.procEnv ++ extra, cwd := cwd.or (some f.root) }
  let after ← f.saveState
  unless after == before do
    throw (IO.userError s!"linger {args} changed tmux's directory")
  return result

private def Fixture.own (f : Fixture) (name : String) : IO Unit :=
  f.owned.modify fun names =>
    if names.any (fun (e, n) => e.dir == f.env.dir && n == name) then names
    else (f.env, name) :: names

/-- One field of `ls NAME --porcelain`, from a listing in which the daemon of `name` answered
(`readThrough`, `recordsLate`); `none` when the listing fails. -/
private def Fixture.info (f : Fixture) (name field : String) : IO (Option String) := do
  let ((code, out, _), _) ←
    readThrough [name] (f.cli #["ls", "--porcelain", name]) (recordsLate [name] ·.2.1)
  return if code != 0 then none else (records out |>.find? (·.1 == field)).map (·.2)

private def Fixture.pid (f : Fixture) (name : String) : IO (Option UInt32) := do
  return (← f.info name "pid").bind fun text => do
      let n ← text.toNat?
      if 0 < n && n < UInt32.size then
        some n.toUInt32
      else
        none

private def Fixture.cwdIs (f : Fixture) (name : String) (dir : System.FilePath) : IO Bool :=
  await s!"the program of {name} to run in {dir}" do
    match ← f.pid name with
    | none =>
      return false
    | some pid =>
      return (← Os.Shell.getcwdOf pid) == dir.toString

/-- The field `key` that session `name`'s checkpoint holds. -/
private def Fixture.savedLabel (f : Fixture) (name key : String) : IO (Option String) := do
  match ← (IO.FS.readBinFile (System.FilePath.mk f.env.dir / s!"{name}.ckpt")).toBaseIO with
  | .ok bytes =>
    return (Linger.Session.Checkpoint.loadBytes bytes).bind (·.fields.lookup key)
  | .error _ =>
    return none

/-- Run a saved session's shell again, as an attach would: whether `resume` succeeded. -/
private def Fixture.resume (f : Fixture) (name : String) : IO Bool := do
  return (← f.cli #["resume", name]).1 == 0

/-- Start `name`'s shell in `dir` and wait for its daemon's first checkpoint, which it saves at its
first tick, its boot counting as unsaved work and `lastCkptMs` starting at 0: a name the state
directory did not hold. It saves again only a minute on, or as its last client leaves, over that
file (`Os.Shell.replaceFile`), so every name the session keeps in the directory is there once this
returns. -/
private def Fixture.start (f : Fixture) (name : String) (dir : System.FilePath) : IO Unit := do
  f.own name
  let (code, _, err) ← f.cli #["start", name, "/bin/sh"] (cwd := some dir)
  unless code == 0 && (← f.cwdIs name dir) do
    throw (IO.userError s!"session did not start in {dir}: {name}: {err}")
  let checkpoint := System.FilePath.mk f.env.dir / s!"{name}.ckpt"
  unless ← await s!"{name}'s first checkpoint to be saved" checkpoint.pathExists do
    throw (IO.userError s!"{name}'s daemon saved no checkpoint")

private def Fixture.seed (f : Fixture) (name cwd : String) : IO Unit := do
  let ck : Ckpt Terminal.Vt.Vt := { vt := Terminal.Vt.Vt.init 20 5, cwd, fields := [] }
  IO.FS.writeBinFile (System.FilePath.mk f.env.dir / s!"{name}.ckpt") (saveBytes ck)

/-- Where tmux-resurrect keeps the latest save for the fixture's data directory. -/
private def Fixture.latest (f : Fixture) : System.FilePath := f.root / "data/tmux/resurrect/last"

/-- The panes of the save `text`, named as `ls` names them (`Resurrect.named`); none for a save
that does not parse. -/
private def savedPanes (f : Fixture) (text : String) : List Linger.Import.Resurrect.Pane :=
  match Linger.Import.Resurrect.parseSave (f.root / "home").toString text with
  | .ok raw =>
    Linger.Import.Resurrect.named (raw.map (Linger.Import.Resurrect.preparePane text raw))
  | .error _ => []

/-- Write `text` as the save at `path`, with its file's UTC mtime fixed, and own its panes'
names. Its directory is one no command may change. -/
private def Fixture.writeSave (f : Fixture) (text : String) (path : System.FilePath := f.latest) :
    IO Unit := do
  let dir := path.parent.getD f.root
  IO.FS.createDirAll dir
  IO.FS.writeFile path text
  let (code, _, err) ←
    process
        { cmd := "touch", args := #["-h", "-t", "200102030405.06", path.toString],
          env := #[("TZ", some "UTC")] }
  unless code == 0 do
    throw (IO.userError s!"could not timestamp fixture save: {err}")
  f.saveDirs.modify fun dirs => if dirs.contains dir then dirs else dirs ++ [dir]
  for pane in savedPanes f text do
    f.own pane.name

/-- Make `text` the latest save and resume each of its panes, as an attach would: the first
failing resume's result, or, for a save that does not parse, what `ls` says of it. -/
private def Fixture.importText (f : Fixture) (text : String) : IO (UInt32 × String × String) := do
  f.writeSave text
  match Linger.Import.Resurrect.parseSave (f.root / "home").toString text with
  | .ok _ =>
    for pane in savedPanes f text do
      let result ← f.cli #["resume", pane.name]
      unless result.1 == 0 do
        return result
    return (0, "", "")
  | .error _ =>
    let (_, out, err) ← f.cli #["ls", "--porcelain"]
    return (1, out, err)

private def readBytes (path : System.FilePath) : IO (Option ByteArray) := do
  try
    return some (← IO.FS.readBinFile path)
  catch _ =>
    return none

private def namesIn (dir : System.FilePath) : IO (List String) := do
  return (← dir.readDir).toList.map (·.fileName) |>.toArray.qsort (· < ·) |>.toList

private def commonFields (home text : String) : Option (List (String × String)) :=
  (Linger.Import.Resurrect.parseSave home text).toOption.map fun raw =>
    Linger.Import.Resurrect.common
      (Linger.Import.Resurrect.named (raw.map (Linger.Import.Resurrect.preparePane text raw)))

private def sameFields (a b : List (String × String)) : Bool :=
  a.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)) ==
    b.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2))

/-- What `ls --resurrect` did: its exit status, what it wrote to standard output and to standard
error, what the state directory held after it, and whether the output directory held what it
held before. -/
private structure Export where
  code : UInt32
  out : String
  err : String
  /-- The names of the state directory after the export. -/
  after : List String
  /-- The names of the state directory after the export that it did not hold before. -/
  added : List String
  /-- Whether the output directory holds the names it held before the export. -/
  outsKept : Bool

/-- Whether `name` is the temporary of a daemon's write: a live session's daemon replaces its
checkpoint (`Paths.ckptPath`) and its end record (`Paths.recordPath`) on its own schedule, by
writing a file of the same name and `.tmp` and renaming it over the one it replaces
(`Os.Shell.replaceFile`). -/
private def daemonTemporary (name : String) : Bool :=
  name.endsWith ".ckpt.tmp" || name.endsWith ".end.tmp"

/-- `ls --resurrect`, which writes no file: its one run is the verdict, which no retry replaces,
since it waits for each live session's daemon up to the hang bound (`patient`), which no load
outlasts. A live session's daemon writes on its own schedule: its end record whenever what
it sees of the output changes, and its checkpoint at its first tick and then every minute while
output comes, or as the last client leaves, each through a temporary (`daemonTemporary`) over a
file the state directory holds, a new session's first checkpoint once `Fixture.start` has returned.
So the listing after the export is the first that holds no daemon's temporary the listing before
did not: every write that began while the export ran has ended, and the names the export left read
apart from the daemons'. -/
private def Fixture.export (f : Fixture) (extra : Array (String × Option String) := #[])
    (cwd : Option System.FilePath := none) : IO Export := do
  let state ← namesIn (System.FilePath.mk f.env.dir)
  let outs ← namesIn (f.root / "out")
  let (code, out, err) ← f.cli #["ls", "--resurrect"] extra cwd
  let after ← IO.mkRef state
  let _ ←
    await "the writes the daemons began during the export to end" do
        let names ← namesIn (System.FilePath.mk f.env.dir)
        after.set names
        return !names.any fun name => daemonTemporary name && !state.contains name
  let after ← after.get
  return { code, out, err, after, added := after.filter (!state.contains ·),
           outsKept := (← namesIn (f.root / "out")) == outs }

/-- Whether the export `what` exited 0, noting its exit status and what it said when not. -/
private def Fixture.ran (f : Fixture) (what : String) (e : Export) : IO Bool :=
  f.holds (e.code == 0) s!"{what} exited {e.code}: {e.err.quote}"

/-- Whether the export `what` left the state directory as it was, but for the locks of the saved
sessions it reads, whose lock files may appear, and the output directory as it was, noting the
names it left when not. -/
private def Fixture.kept (f : Fixture) (what : String) (e : Export) : IO Bool := do
  let left := e.added.filter fun name => !(name.endsWith ".lock" || name == ".locks")
  return (← f.holds left.isEmpty s!"{what} left {left} in the state directory") &&
      (← f.holds e.outsKept s!"{what} changed the output directory")

/-- Whether the save the export `what` wrote reads, a relative directory from `home`, as exactly
the common fields `expected`, noting what it reads as when not. -/
private def Fixture.wrote (f : Fixture) (what home : String) (e : Export)
    (expected : List (String × String)) : IO Bool := do
  let fields := commonFields home e.out
  f.holds (fields.any (sameFields · expected)) s!"{what} wrote the fields {fields}, not {expected}"

/-- `ls --resurrect` writes, to standard output alone, a save of exactly `expected`; the check
keeps that save as `out/file`. -/
private def Fixture.exportFields (f : Fixture) (file : String) (expected : List (String × String)) :
    IO Bool := do
  let e ← f.export
  IO.FS.writeFile (f.root / "out" / file) e.out
  let what := s!"the export kept as {file}"
  return (← f.ran what e) && (← f.kept what e) &&
      (← f.wrote what (f.root / "home").toString e expected)

/-- `ls --resurrect` refuses, writing nothing to standard output and saying why. -/
private def Fixture.refused (f : Fixture) : IO Bool := do
  let e ← f.export
  return (← f.holds (e.code == 1) s!"the export exited {e.code}, not 1") &&
      (← f.holds e.out.isEmpty s!"the export printed {e.out.utf8ByteSize} bytes") &&
      (← f.holds (e.err.startsWith "linger: ") s!"the export said {e.err.quote}") &&
      (← f.kept "the export" e)

private def link (target path : System.FilePath) : IO Unit := do
  let (code, _, err) ← process { cmd := "ln", args := #["-s", target.toString, path.toString] }
  unless code == 0 do
    throw (IO.userError s!"could not create fixture symlink: {err}")

private def queryCall : String := "CALL\x00show-options\x00-gqv\x00@resurrect-dir\x00\n"

private def Fixture.queries (f : Fixture) : IO String := IO.FS.readFile (f.root / "tmux-calls")

private def field (row : List (String × String)) (key : String) : String := (row.lookup key).getD ""

/-- The source rows of a porcelain listing, as records. -/
private def sourceRecords (listing : String) : List (List (String × String)) :=
  (listingRecords listing).filter (·.lookup "source" == some Linger.Import.Resurrect.sourceName)

/-- The porcelain rows of the saved panes `ls` lists match the save's panes `expected`, by name
order, each with its source, its status and state, the window's name as its description, its
directory and the provenance an import records, by increasing key. -/
private def Fixture.rowsMatch (f : Fixture) (text out : String) (expected : List String) : Bool :=
  match Linger.Import.Resurrect.parseSave (f.root / "home").toString text with
  | .error _ => false
  | .ok raw =>
    let panes :=
      Linger.Import.Resurrect.named (raw.map (Linger.Import.Resurrect.preparePane text raw))
    let rows := sourceRecords out
    rows.map (field · "name") == expected &&
      rows.all fun row =>
        match panes.find? (·.name == field row "name") with
        | none => false
        | some pane =>
          let dir :=
            if pane.dir.isEmpty || (System.FilePath.mk pane.dir).isAbsolute then pane.dir
            else (f.root / pane.dir).toString
          let shown := Linger.Import.Resurrect.diagnostic
          -- a canonical object lists its keys in increasing order
          row.map (·.1) ==
              (if pane.details.windowTitle.isEmpty then [] else ["description"]) ++
                ["directory", "name", "source", "state", "status", "tmux.command", "tmux.pane",
                  "tmux.saved-command", "tmux.session", "tmux.title", "tmux.window",
                  "tmux.window-title"] &&
            field row "status" == Linger.Display.Status.name .resumable &&
            field row "state" == "resumable" &&
            field row "description" == shown pane.details.windowTitle &&
            field row "directory" == shown dir &&
            field row "tmux.session" == shown pane.details.session &&
            field row "tmux.window" == shown pane.details.window &&
            field row "tmux.pane" == shown pane.details.index &&
            field row "tmux.title" == shown pane.details.title &&
            field row "tmux.command" == shown pane.details.command &&
            field row "tmux.saved-command" == shown pane.details.savedCommand &&
            field row "tmux.window-title" == shown pane.details.windowTitle

private def sourceOrder (f : Fixture) : IO Bool := do
  let first := (f.root / "first dir").toString
  let second := (f.root / "second dir").toString
  let third := (f.root / "third dir").toString
  let text :=
    "# Save order is deliberately neither name nor numeric order.\n" ++
      "window\tzeta\t12\t:Review window\tlayout\tunused\n" ++
      paneLine "zeta" "12" "8" first "vi 'draft.txt'" ++
      "state\tzeta\tunused\n" ++
      paneLine "alpha" "3" "1" second "" ++
      paneLine "zeta" "12" "2" third "make check" ++
      "window\talpha\t3\t:Build window\tignored\n"
  f.writeSave text
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  let (humanRc, human, humanErr) ← f.cli #["ls"]
  let rows := (lines human).filter (has · "(saved by tmux)")
  return rc == 0 && err.isEmpty &&
      f.rowsMatch text out ["Build_window", "Review_window", "Review_window-2"] &&
      humanRc == 0 &&
      humanErr.isEmpty &&
      rows.length == 3 &&
      (rows.zip ["Build_window", "Review_window", "Review_window-2"]).all
        (fun (row, name) => has row name) &&
      has (rows[0]?.getD "") "Build window" &&
      has (rows[1]?.getD "") "Review window" &&
      (← f.queries) == queryCall ++ queryCall &&
      (← namesIn (System.FilePath.mk f.env.dir)).isEmpty

/-- A pane takes its name from its window, as a key, and a later pane whose window's name an
earlier pane took gets the next natural-order suffix, so two windows of one name and two panes of
one window each get their own; a pane of a window the save names nothing keeps the name its record
projects. -/
private def windowNames (f : Fixture) : IO Bool := do
  let home := (f.root / "home").toString
  f.writeSave
      ("window\tdesk\t0\t:editor\n" ++ "window\tdesk\t1\t:editor\n" ++
        "window\tlab\t0\t:my notes\n" ++
        paneLine "desk" "0" "0" home "" ++
        paneLine "desk" "0" "1" home "" ++
        paneLine "desk" "1" "0" home "" ++
        paneLine "lab" "0" "0" home "" ++
        paneLine "bare" "0" "0" home "")
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  let names := sourceNames out
  let desk := (sourceRecords out).filter (field · "tmux.session" == "desk")
  return rc == 0 && err.isEmpty &&
      names == ["bare-w0-p0", "editor", "editor-2", "editor-3", "my_notes"] &&
      desk.map (fun row => (field row "tmux.window", field row "tmux.pane", field row "name")) ==
        [("0", "0", "editor"), ("0", "1", "editor-2"), ("1", "0", "editor-3")]

private def sourceControls (f : Fixture) : IO Bool := do
  let controls := "\x07\x1b[2J\r\x7f\u0080\u0085\u009b\u009d\u009f"
  let dir := (f.root / ("quote \" and backslash\\ café 会" ++ controls ++ "  trailing ")).toString
  let command := "printf 'saved command' " ++ controls
  let text :=
    "window\tcontrol\t4\t:title" ++ controls ++ "\n" ++ paneLine "control" "4" "0" dir command
  f.writeSave text
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  let (humanRc, human, humanErr) ← f.cli #["ls"]
  let printable := fun c => Terminal.Render.textChar c == c
  return rc == 0 && err.isEmpty &&
      f.rowsMatch text out [Linger.Target.Name.sanitize ("title" ++ controls)] &&
      humanRc == 0 &&
      humanErr.isEmpty &&
      human.toList.all (fun c => c == '\n' || printable c) &&
      (out.splitOn "\n").all (fun row => row.toList.all printable) &&
      has out (Linger.Import.Resurrect.diagnostic command) &&
      (← namesIn (System.FilePath.mk f.env.dir)).isEmpty

private def sourceRelativeCwd (f : Fixture) : IO Bool := do
  IO.FS.createDirAll (f.root / "physical" / "child")
  link (f.root / "physical" / "child") (f.root / "alias")
  let text := paneLine "relative" "0" "0" "alias/.." ""
  f.writeSave text
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  return rc == 0 && err.isEmpty && f.rowsMatch text out ["relative-w0-p0"] &&
      (listingRecords out).any (·.lookup "directory" == some s!"{f.root / "alias" / ".."}") &&
      !has out (f.root / "physical").toString &&
      (← namesIn (System.FilePath.mk f.env.dir)).isEmpty

private def sourceReadOnly (f : Fixture) : IO Bool := do
  let marker := f.root / "saved-command-marker"
  IO.FS.writeFile marker "UNTOUCHED\n"
  f.seed "native.only" (f.root / "home").toString
  let before ← f.cli #["ls", "--porcelain", "native.only"]
  let checkpoint ← readBytes (System.FilePath.mk f.env.dir / "native.only.ckpt")
  let entries ← namesIn (System.FilePath.mk f.env.dir)
  let command := s!"printf EXECUTED > '{marker}'"
  let text :=
    paneLine "foreign" "2" "0" (f.root / "home").toString command ++
      "window\tforeign\t2\t:Original title\tlayout\n" ++
      "state\tforeign\tignored\nfuture-record\tignored\x00metadata\n"
  f.writeSave text
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  -- the window of the check that no listing ran the saved command ends with the listings, not
  -- after a time: `Fixture.cli` reads each one's output to its end, so a command a listing ran,
  -- waited for or holding its output, has ended, and a session a listing started answered
  -- before the listing returned, so its socket is among the entries compared below
  let (humanRc, human, humanErr) ← f.cli #["ls"]
  let after ← f.cli #["ls", "--porcelain", "native.only"]
  return rc == 0 && err.isEmpty && f.rowsMatch text out ["Original_title"] && humanRc == 0 &&
      humanErr.isEmpty &&
      before.1 == 0 &&
      after == before &&
      has out "native.only" &&
      has out "EXECUTED" &&
      has human "Original title" &&
      !has out "future-record" &&
      (← IO.FS.readFile f.latest) == text &&
      (← IO.FS.readFile marker) == "UNTOUCHED\n" &&
      (← readBytes (System.FilePath.mk f.env.dir / "native.only.ckpt")) == checkpoint &&
      (← namesIn (System.FilePath.mk f.env.dir)) == entries

/-- A pane is listed exactly while linger keeps no record of its name: a live session's socket, a
saved one's checkpoint and an ended one's end record each hide the pane of that name, and
`ls NAME` lists the pane of a name no record names. -/
private def listedUnrecorded (f : Fixture) : IO Bool := do
  let home := (f.root / "home").toString
  f.start "live-w0-p0" (f.root / "home")
  f.seed "saved-w0-p0" home
  f.start "ended-w0-p0" (f.root / "home")
  let (killed, _, _) ← f.cli #["kill", "ended-w0-p0"]
  let text :=
    paneLine "live" "0" "0" home "" ++ paneLine "saved" "0" "0" home "" ++
      paneLine "ended" "0" "0" home "" ++
      paneLine "fresh" "0" "0" home ""
  f.writeSave text
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  let (namedRc, named, _) ← f.cli #["ls", "--porcelain", "fresh-w0-p0"]
  let (endedRc, ended, _) ← f.cli #["ls", "--porcelain", "ended-w0-p0"]
  return killed == 0 && rc == 0 && err.isEmpty && sourceNames out == ["fresh-w0-p0"] &&
      namedRc == 0 &&
      sourceNames named == ["fresh-w0-p0"] &&
      endedRc == 0 &&
      sourceNames ended == [] &&
      has ended "\"name\":\"ended-w0-p0\"" &&
      (← (System.FilePath.mk f.env.dir / "ended-w0-p0.end").pathExists)

/-- The saved panes sort last within `~`: after a saved session whose name sorts after theirs. -/
private def sourceLast (f : Fixture) : IO Bool := do
  f.seed "zzz" (f.root / "home").toString
  f.writeSave (paneLine "aaa" "0" "0" (f.root / "home").toString "")
  let (rc, human, _) ← f.cli #["ls"]
  let names := (lines human).map rowName
  return rc == 0 && names == ["zzz", "aaa-w0-p0"]

/-- An attach of a saved pane through a terminal writes its checkpoint and attaches to the fresh
shell in its directory, and the pane is no longer listed as saved. -/
private def attachPane (f : Fixture) : IO Bool := do
  let dir := f.root / "attached cwd"
  IO.FS.createDirAll dir
  let marker := f.root / "saved-command-ran"
  f.writeSave
      ("window\tpty\t1\t:Pty window\n" ++
        paneLine "pty" "1" "0" dir.toString s!"printf bad > '{marker}'")
  let client ←
    f.env.spawnEnv
        (#[s!"HOME={f.root}/home", s!"XDG_DATA_HOME={f.root}/data"] ++
          f.tmuxEnv.filterMap fun (k, v) => v.map (s!"{k}={·}"))
        #["attach", "Pty_window"]
  try
    let shown ← client.awaitNeedle "Saved foreground command"
    let attached ←
      await "Pty_window to count 1 client" do
          return (← f.info "Pty_window" "clients") == some "1"
    let here ← f.cwdIs "Pty_window" dir
    let description ← f.info "Pty_window" "description"
    -- the completion barrier: the shell runs a line typed now after anything the attach had it
    -- run; Ctrl-U first clears the pane's command, which may stand at the prompt by now
    let barrier := f.root / "attached-ready"
    let (sent, _, _) ← f.cli #["send", "Pty_window", s!"\x15printf ready > '{barrier}'\n"]
    let ready ←
      await s!"{barrier} to hold ready" do
          return (← readBytes barrier) == some "ready".toUTF8
    client.detach
    let _ ← client.reap
    let (_, out, _) ← f.cli #["ls", "--porcelain"]
    return shown && attached && here && description == some "Pty window" && sourceNames out == [] &&
        has out "\"name\":\"Pty_window\"" &&
        sent == 0 &&
        ready &&
        !(← marker.pathExists)
  finally
    client.bye (sendDetach := false)

/-- An attach or a resume never replaces a record: a name with a checkpoint resumes that
checkpoint, not the pane, and a name with only an end record starts no pane and writes no
checkpoint. -/
private def adoptExclusive (f : Fixture) : IO Bool := do
  let mine := f.root / "mine"
  IO.FS.createDirAll mine
  f.seed "taken-w0-p0" mine.toString
  let checkpoint := System.FilePath.mk f.env.dir / "taken-w0-p0.ckpt"
  let before ← readBytes checkpoint
  f.start "gone-w0-p0" (f.root / "home")
  let (killed, _, _) ← f.cli #["kill", "gone-w0-p0"]
  f.writeSave
      (paneLine "taken" "0" "0" (f.root / "home").toString "" ++
        paneLine "gone" "0" "0" (f.root / "home").toString "")
  let unchanged := (← readBytes checkpoint) == before
  let (rc, _, _) ← f.cli #["resume", "taken-w0-p0"]
  let here ← f.cwdIs "taken-w0-p0" mine
  let labels ← f.info "taken-w0-p0" "tmux.session"
  let (goneRc, _, _) ← f.cli #["resume", "gone-w0-p0"]
  return killed == 0 && unchanged && rc == 0 && here && labels.isNone && goneRc == 127 &&
      !(← (System.FilePath.mk f.env.dir / "gone-w0-p0.ckpt").pathExists)

/-- A resume of a saved pane refuses a SHELL its session would run, or a HOME the import reads,
whose bytes are not UTF-8, on one line that names it, before it writes the pane's checkpoint, so
the pane stays listed as saved and no file names it; a resume of a live session reads no SHELL,
and an attach of a pane that gives a command adopts it and runs the command in its directory. -/
private def adoptUnreadable (f : Fixture) : IO Bool := do
  let dir := f.root / "unreadable cwd"
  IO.FS.createDirAll dir
  f.start "live-w0-p0" dir
  f.writeSave
      (paneLine "shell" "0" "0" dir.toString "" ++ paneLine "home" "0" "0" dir.toString "" ++
        paneLine "cmd" "0" "0" dir.toString "" ++
        paneLine "live" "0" "0" dir.toString "")
  -- linger with `name` set to the bytes / and 0xFF, which no Lean string holds
  let raw (name : String) (args : Array String) : IO (UInt32 × String × String) :=
    { f with env := { f.env with bin := "/bin/sh" } }.cli
      (#["-c", s!"{name}=\"$(printf '/\\377')\"; export {name}; exec \"$0\" \"$@\"", f.env.bin] ++
        args)
  let refused (name pane : String) : IO Bool := do
    let (rc, _, err) ← raw name #["resume", pane]
    let (_, listing, _) ← f.cli #["ls", "--porcelain"]
    let written ← (System.FilePath.mk f.env.dir / s!"{pane}.ckpt").pathExists
    f.holds
        (rc == 1 && has err s!"linger: {Linger.Os.Env.unreadableWhy name}" &&
          (sourceNames listing).contains pane &&
          !written)
        s!"the resume of {pane} with {name} not UTF-8 exited {rc}: {err.quote}, the \
          save's panes listed {sourceNames listing}, its checkpoint written {written}"
  let shell ← refused "SHELL" "shell-w0-p0"
  let home ← refused "HOME" "home-w0-p0"
  let (liveRc, _, liveErr) ← raw "SHELL" #["resume", "live-w0-p0"]
  let live ← f.holds (liveRc == 0) s!"the resume of a live session exited {liveRc}: {liveErr.quote}"
  let entries :=
    (←
          f.env.ptyEnvWith
              (#[s!"HOME={f.root}/home", s!"XDG_DATA_HOME={f.root}/data", "SHELL"] ++
                f.tmuxEnv.filterMap fun (k, v) => v.map (s!"{k}={·}"))).push
      (rawEntry "SHELL" [0x2F, 0xFF])
  let (pid, fd) ←
    launch
        (spawnPtyGuarded 80 24 "" f.env.bin #["attach", "cmd-w0-p0", "/bin/sh"] (env :=
          some entries))
  let client : Client := { pid, fd }
  try
    let shown ← client.awaitNeedle "Saved foreground command"
    let here ← f.cwdIs "cmd-w0-p0" dir
    client.detach
    let _ ← client.reap
    let attached ←
      f.holds (shown && here)
          s!"the attach with a command showed the pane {shown}, ran in its directory {here}"
    return shell && home && live && attached
  finally
    client.bye (sendDetach := false)

/-- The fixture's tmux, asked for its `@resurrect-dir`, names the directory of the fixture's latest
save (`Fixture.latest`), so that a linger whose home is not the fixture's, as the account's, reads
the fixture's save and no save of that home. -/
private def Fixture.configured (f : Fixture) : String × Option String :=
  ("LINGER_TMUX_DIRECTORY", some (f.latest.parent.getD f.root).toString)

/-- The account's home, the one home where HOME is unset, empty or relative (`Env.homeDir`), and
the directory a program that runs there reports as its own, which no link spells; none, noting it,
for an account whose home is not an absolute path. -/
private def Fixture.accountHome (f : Fixture) : IO (Option (String × System.FilePath)) := do
  let account ← Os.Shell.accountHome
  match Linger.Os.Env.homeDir none (some account) with
  | some home =>
    return some (home, ← IO.FS.realPath home)
  | none =>
    discard <| f.holds false s!"the account's home {account.quote} is not an absolute path"
    return none

/-- A resume of a saved pane whose directory is gone, with HOME unset, empty or relative, runs its
session in the account's home, the one home (`Paths.home`), where its daemon runs it
(`Env.resumeIn`), and says so. -/
private def adoptHomeless (f : Fixture) : IO Bool := do
  let gone := f.root / "homeless gone"
  let some (home, cwd) ← f.accountHome | return false
  let mut ok := true
  for (value, index) in [none, some "", some "relative"].zipIdx do
    let pane := s!"homeless{index}-w0-p0"
    f.writeSave (paneLine s!"homeless{index}" "0" "0" gone.toString "")
    let ran :=
      match
        Linger.Os.Env.resumeIn pane (Linger.Os.Env.homeDir value (some home)) gone.toString
          false with
      | .ok run => run
      | .error why => why
    let (rc, _, err) ← f.cli #["resume", pane] #[("HOME", value), f.configured]
    let here ←
      if rc == 0 then
        f.cwdIs pane cwd
      else
        pure false
    let resumed ←
      f.holds
          (rc == 0 && has err s!"session '{pane}' resumed in {ran}: its directory {gone} is gone" &&
            here)
          s!"the resume with HOME {repr value} exited {rc}: {err.quote}, its program ran in {cwd} \
            {here}"
    ok := ok && resumed
  return ok

/-- A kill of a saved pane writes an end record and nothing else, which says only that a kill
discarded what the name kept, so `wait` answers for it, as before the kill, that no session has
the name, and no signal: before the kill, as `capture` does, that the latest tmux-resurrect save
has a pane of the name, which `linger resume NAME` runs, and after it, that a kill discarded
what the name kept. `ls` of its name lists no row and finds no session (`named_as_listed`); the
pane stays hidden, even once the save is written again; a kill of a name neither linger nor the
save knows finds nothing. -/
private def killDismisses (f : Fixture) : IO Bool := do
  let text := paneLine "dismissed" "0" "0" (f.root / "home").toString ""
  f.writeSave text
  let before ← namesIn (System.FilePath.mk f.env.dir)
  let pane :=
    "no session 'dismissed-w0-p0': the latest tmux-resurrect save has a pane of that name, which \
      `linger resume dismissed-w0-p0` runs"
  let (waitBefore, _, waitBeforeErr) ← f.cli #["wait", "dismissed-w0-p0"]
  let (captureBefore, captured, captureBeforeErr) ← f.cli #["capture", "dismissed-w0-p0"]
  let (rc, _, err) ← f.cli #["kill", "dismissed-w0-p0"]
  let after ← namesIn (System.FilePath.mk f.env.dir)
  let written := after.filter (!before.contains ·)
  let (waitRc, _, waitErr) ← f.cli #["wait", "dismissed-w0-p0"]
  let (namedRc, named, namedErr) ← f.cli #["ls", "--porcelain", "dismissed-w0-p0"]
  let (_, out, _) ← f.cli #["ls", "--porcelain"]
  f.writeSave text
  let (_, again, _) ← f.cli #["ls", "--porcelain"]
  let (unknownRc, _, _) ← f.cli #["kill", "unknown-w0-p0"]
  return rc == 0 && err.isEmpty &&
      written.all
        (fun name => name == "dismissed-w0-p0.end" || name.endsWith ".lock" || name == ".locks") &&
      written.contains "dismissed-w0-p0.end" &&
      waitBefore == (Linger.Os.Answer.code .notFound) &&
      has waitBeforeErr pane &&
      captureBefore == Linger.Os.Answer.code .notFound &&
      captured.isEmpty &&
      has captureBeforeErr pane &&
      waitRc == (Linger.Os.Answer.code .notFound) &&
      has waitErr "no session 'dismissed-w0-p0': a kill discarded what it kept" &&
      namedRc == Linger.Os.Answer.code .notFound &&
      named.isEmpty &&
      has namedErr "no session" &&
      sourceNames out == [] &&
      sourceNames again == [] &&
      unknownRc == 127 &&
      !(← (System.FilePath.mk f.env.dir / "unknown-w0-p0.end").pathExists) &&
      !(← (System.FilePath.mk f.env.dir / "dismissed-w0-p0.ckpt").pathExists)

/-- `tmux`, a word no command has, gets the usage error any unknown word gets, saying nothing of
what it once was, and reads no save. -/
private def retiredSpellings (f : Fixture) : IO Bool := do
  f.writeSave (paneLine "mustnot" "0" "0" (f.root / "home").toString "")
  let (_, _, unknown) ← f.cli #["no-such-word"]
  let mut ok := true
  for args in
    [#["tmux"], #["tmux", "help"], #["tmux", "ls", "--porcelain"], #["tmux", "select"],
      #["tmux", "import", "save"], #["tmux", "export", "save"]] do
    let (rc, out, err) ← f.cli args
    ok := ok && rc == 2 && out.isEmpty && err == unknown && !has err "removed"
  return ok && (← f.queries).isEmpty && (← namesIn (System.FilePath.mk f.env.dir)).isEmpty &&
      (← namesIn (f.root / "out")).isEmpty

private structure Discovery where
  directory : System.FilePath → String := fun _ => ""
  source : String := "data/tmux/resurrect/last"
  legacy : Bool := false
  /-- XDG_DATA_HOME: a directory below the fixture's root, there as an absolute path unless
  `relative`, which passes it as written, from the invocation's directory, the root. -/
  xdg : Option String := some "data"
  relative : Bool := false
  rc : String := "0"
  missingTmux : Bool := false

private def discovery (f : Fixture) (config : Discovery) : IO Bool := do
  let legacy := "home/.tmux/resurrect/last"
  IO.FS.createDirAll (f.root / "home/.tmux/resurrect")
  let files :=
    ["data/tmux/resurrect/last", "home/.local/share/tmux/resurrect/last", "configured/last",
        "home/configured/last", "relative config /last", "home/last"] ++
      if config.legacy then [legacy] else []
  for (file, index) in files.zipIdx do
    f.writeSave (paneLine s!"saved{index}" "0" "0" (f.root / "home").toString "") (f.root / file)
  let some index := files.idxOf? config.source | return false
  let extra :=
    #[("LINGER_TMUX_DIRECTORY", some (config.directory f.root)), ("LINGER_TMUX_RC", some config.rc),
        ("XDG_DATA_HOME",
          config.xdg.map fun dir =>
            if dir.isEmpty || config.relative then dir else (f.root / dir).toString)] ++
      if config.missingTmux then #[("PATH", some (f.root / "tmux-sockets").toString)] else #[]
  let (rc, out, err) ← f.cli #["ls", "--porcelain"] extra
  let (humanRc, human, humanErr) ← f.cli #["ls"] extra
  return rc == 0 && err.isEmpty && sourceNames out == [s!"saved{index}-w0-p0"] && humanRc == 0 &&
      humanErr.isEmpty &&
      has human s!"saved{index}-w0-p0" &&
      (← f.queries) == (if config.missingTmux then "" else queryCall ++ queryCall) &&
      (← namesIn (System.FilePath.mk f.env.dir)).isEmpty

private def missingDiscovery (f : Fixture) (configured : Bool) : IO Bool := do
  let dir := if configured then f.root / "configured" else f.root / "data/tmux/resurrect"
  -- Historical files are never merged or substituted for a missing last.
  f.writeSave (paneLine "historical" "0" "0" (f.root / "home").toString "")
      (dir / "tmux_resurrect_20010203T040506.txt")
  if configured then
    f.writeSave (paneLine "fallback" "0" "0" (f.root / "home").toString "")
        (f.root / "home/.tmux/resurrect/last")
  let (rc, out, err) ←
    f.cli #["ls", "--porcelain"]
        #[("LINGER_TMUX_DIRECTORY", some (if configured then dir.toString else ""))]
  return rc == 0 && sourceNames out == [] && err.isEmpty && (← f.queries) == queryCall &&
      (← namesIn (System.FilePath.mk f.env.dir)).isEmpty

/-- The fixture's tmux answers only after twice `hangMs`, and `Fixture.cli` gives up at `hangMs`:
a query that timed out but was then waited for, rather than retired, cannot end in time, however
fast the host. The listing still lists the sessions, and says why it lists no pane. -/
private def discoveryTimeout (f : Fixture) : IO Bool := do
  f.writeSave (paneLine "fallback" "0" "0" (f.root / "home").toString "")
  f.seed "native" (f.root / "home").toString
  let (rc, out, err) ← f.cli #["ls", "--porcelain"] #[("LINGER_TMUX_WAIT", some "1")]
  return rc == 0 && sourceNames out == [] && has out "\"name\":\"native\"" &&
      has err "tmux configuration query timed out" &&
      (← f.queries) == queryCall

/-- Run linger while the fixture's tmux answers its query after `slowMs`: what the command gave,
and how long it took, at least `slowMs` for a command that asked tmux. -/
private def Fixture.slowCli (f : Fixture) (args : Array String) :
    IO ((UInt32 × String × String) × Nat) := do
  let start ← Os.Shell.monotonicMs
  let result ← f.cli args #[("LINGER_TMUX_WAIT", some "slow")]
  return (result, (← Os.Shell.monotonicMs) - start)

/-- The latest save of two panes of one window, `Slow window`, in `first dir`, `Slow_window`, and
`second dir`, `Slow_window-2`: its text and the first pane's directory. -/
private def Fixture.slowSave (f : Fixture) : IO (String × System.FilePath) := do
  let first := f.root / "first dir"
  let second := f.root / "second dir"
  IO.FS.createDirAll first
  IO.FS.createDirAll second
  let text :=
    "window\tslow\t1\t:Slow window\n" ++ paneLine "slow" "1" "0" first.toString "" ++
      paneLine "slow" "1" "1" second.toString ""
  f.writeSave text
  return (text, first)

/-- A tmux that answers its query after `slowMs`, later than the second the import once waited for
it, changes nothing `ls` lists: the save's panes, saying nothing on standard error. Load slows an
answer; it never changes what the answer is. -/
private def slowListing (f : Fixture) : IO Bool := do
  let (text, _) ← f.slowSave
  let ((rc, out, err), took) ← f.slowCli #["ls", "--porcelain"]
  let slow ← f.holds (took ≥ slowMs) s!"ls asked tmux and ended in {took} ms"
  let listed ← f.holds (rc == 0 && err.isEmpty) s!"ls answered {rc}: {err}"
  return slow && listed && f.rowsMatch text out ["Slow_window", "Slow_window-2"] &&
      (← f.queries) == queryCall

/-- A tmux that answers its query after `slowMs` changes nothing a resume of a saved pane runs: the
pane's fresh shell, in its directory. -/
private def slowResume (f : Fixture) : IO Bool := do
  let (_, first) ← f.slowSave
  let ((rc, _, err), took) ← f.slowCli #["resume", "Slow_window"]
  let slow ← f.holds (took ≥ slowMs) s!"the resume asked tmux and ended in {took} ms"
  let resumed ← f.holds (rc == 0 && err.isEmpty) s!"the resume answered {rc}: {err}"
  -- a resume that failed started no program to look for
  let here ←
    if resumed then
      f.cwdIs "Slow_window" first
    else
      pure false
  return slow && resumed && here

/-- A tmux that answers its query after `slowMs` changes nothing an attach of a saved pane attaches
to: the pane's fresh shell, described by its window's name, in its directory, which the attach
draws. -/
private def slowAttach (f : Fixture) : IO Bool := do
  let (_, first) ← f.slowSave
  let start ← Os.Shell.monotonicMs
  let client ←
    f.env.spawnEnv
        (#[s!"HOME={f.root}/home", s!"XDG_DATA_HOME={f.root}/data", "LINGER_TMUX_WAIT=slow"] ++
          f.tmuxEnv.filterMap fun (k, v) => v.map (s!"{k}={·}"))
        #["attach", "Slow_window"]
  try
    -- an attach that failed ends before it draws, so this returns at once
    let drawn ← client.awaitFrame "the attach of Slow_window to draw"
    let took := (← Os.Shell.monotonicMs) - start
    let attached ← f.holds drawn "the attach of Slow_window ended before it drew"
    let slow ← f.holds (took ≥ slowMs) s!"the attach asked tmux and drew in {took} ms"
    -- a session started in the pane's place has no window's name, and runs elsewhere
    let description ←
      if drawn then
        f.info "Slow_window" "description"
      else
        pure none
    let saved ←
      f.holds (description == some "Slow window")
          s!"the attach attached to a session described {description}, not the saved pane"
    let here ←
      if saved then
        f.cwdIs "Slow_window" first
      else
        pure false
    client.detach
    let _ ← client.reap
    return attached && slow && saved && here
  finally
    client.bye (sendDetach := false)

private def sourceInvalid (f : Fixture) (kind : String) : IO Bool := do
  let valid := paneLine "mustnot" "1" "0" (f.root / "home").toString ""
  let text :=
    match kind with
    | "malformed" => valid ++ "pane\tshort\n"
    | "duplicate" => valid ++ valid
    | "NUL" => valid ++ paneLine "invalid" "1" "0" (f.root / "home").toString "printf\x00ignored"
    | "empty" => "window\tignored\nstate\tignored\n"
    | _ => ""
  f.own "mustnot-w1-p0"
  if kind != "absent" then
    f.writeSave text
  let (rc, out, err) ← f.cli #["ls", "--porcelain"]
  let (resumed, _, _) ← f.cli #["resume", "mustnot-w1-p0"]
  let (killed, _, _) ← f.cli #["kill", "mustnot-w1-p0"]
  let said :=
    if kind == "absent" then err.isEmpty else has err "could not read the tmux-resurrect save"
  return rc == 0 && sourceNames out == [] && said && resumed == 127 && killed == 127 &&
      (← namesIn (System.FilePath.mk f.env.dir)).all
        (fun name => name.endsWith ".lock" || name == ".locks") &&
      !(← (System.FilePath.mk f.env.dir / "mustnot-w1-p0.ckpt").pathExists) &&
      !(← (System.FilePath.mk f.env.dir / "mustnot-w1-p0.end").pathExists)

private def rawText (f : Fixture) (revision : String := "first") : String :=
  ("# UTF8 café 会 — " ++ revision ++ "\n" ++
        "window\tforeign\t7\tunknown window fields\tlayout\n" ++
        paneLine "foreign" "7" "2" (f.root / "alias" / "..").toString
          s!"printf executed > '{f.root}/saved-command-ran'" ++
        "state\tforeign\t7\t2\tunknown state fields\n" ++
        "future-record\tkeep\tall\tthese\tfields\n").replace
    "\n" "\r\n"

private def setupRaw (f : Fixture) : IO Unit := do
  let dir := f.root / "pane 'quoted' $cash a b"
  IO.FS.createDirAll (dir / "child")
  link (dir / "child") (f.root / "alias")
  let text := rawText f
  let (code, _, err) ← f.importText text
  unless code == 0 && (← f.cwdIs "unknown_window_fields" dir) do
    throw (IO.userError s!"foreign pane did not resume in its physical cwd: {err}")

private def sourceIndependent (f : Fixture) : IO Bool := do
  setupRaw f
  let expected := [("unknown_window_fields", (f.root / "pane 'quoted' $cash a b").toString)]
  f.writeSave "source replaced after import\n"
  let first ← f.exportFields "replaced" expected
  IO.FS.removeFile f.latest
  let second ← f.exportFields "removed" expected
  let recorded ← (System.FilePath.mk f.env.dir / "tmux-import.json").pathExists
  let outs ← namesIn (f.root / "out")
  return first && second && (← f.holds (!recorded) "the state directory holds tmux-import.json") &&
      (← f.holds (outs == ["removed", "replaced"]) s!"the output directory holds {outs}")

private def metadataOnlyImport (f : Fixture) : IO Bool := do
  setupRaw f
  let before ← f.pid "unknown_window_fields"
  let expected := [("unknown_window_fields", (f.root / "pane 'quoted' $cash a b").toString)]
  let first ← f.exportFields "first" expected
  let latest := rawText f "latest successful import" ++ "last-record\tno trailing newline"
  let (importCode, _, _) ← f.importText latest
  let second ← f.exportFields "second" expected
  return importCode == 0 && before.isSome && (← f.pid "unknown_window_fields") == before && first &&
      second &&
      (← readBytes (f.root / "out" / "first")) == (← readBytes (f.root / "out" / "second")) &&
      !(← (System.FilePath.mk f.env.dir / "tmux-import.json").pathExists)

private def failedImport (f : Fixture) : IO Bool := do
  setupRaw f
  let before ← f.pid "unknown_window_fields"
  f.own "must-not-start-w0-p0"
  let malformed :=
    paneLine "must-not-start" "0" "0" (f.root / "home").toString "" ++ "pane\tbroken\n"
  let (importCode, _, _) ← f.importText malformed
  return importCode == 1 && before.isSome && (← f.pid "unknown_window_fields") == before &&
      (←
        f.exportFields "previous"
            [("unknown_window_fields", (f.root / "pane 'quoted' $cash a b").toString)]) &&
      !(← (System.FilePath.mk f.env.dir / "tmux-import.json").pathExists) &&
      !(← (System.FilePath.mk f.env.dir / "must-not-start-w0-p0.sock").pathExists)

private def topologyChange (f : Fixture) (remove : Bool) : IO Bool := do
  setupRaw f
  let dir := f.root / "home"
  f.start "added.name+" dir
  if remove then
    let (code, _, _) ← f.cli #["kill", "unknown_window_fields"]
    unless
      code == 0 &&
        (←
          await "unknown_window_fields to be removed" do
              return !(←
                    (System.FilePath.mk f.env.dir / "unknown_window_fields.sock").pathExists)) do
      throw (IO.userError "fixture session was not removed")
  let expected :=
    [("added.name+", dir.toString)] ++
      if remove then []
      else [("unknown_window_fields", (f.root / "pane 'quoted' $cash a b").toString)]
  f.exportFields "changed" expected

private def liveCwd (f : Fixture) : IO Bool := do
  setupRaw f
  let changed := f.root / "home"
  let (code, _, _) ← f.cli #["send", "unknown_window_fields", s!"cd {changed}\n"]
  return code == 0 && (← f.cwdIs "unknown_window_fields" changed) &&
      (← f.exportFields "changed-cwd" [("unknown_window_fields", changed.toString)])

private def nativeRoundtrip (f : Fixture) : IO Bool := do
  let dir := f.root / "one two 'three' $four 会é"
  IO.FS.createDirAll dir
  let names := ["a.b", "plus+", "plain"]
  for name in names do
    f.start name dir
  let fields := names.map fun name => (name, dir.toString)
  unless ← f.exportFields "native" fields do
    return false
  let second := { f with env := { f.env with dir := (f.root / "second").toString } }
  makeClosed second.env.dir
  for name in names do
    second.own name
  f.writeSave (← IO.FS.readFile (f.root / "out" / "native"))
  let mut ready := true
  for name in names do
    let resumed ← second.resume name
    let there ← second.cwdIs name dir
    let here ← f.cwdIs name dir
    ready := ready && resumed && there && here
  return ready && (← second.exportFields "second" fields)

/-- `act` with the daemon of the program `shell` pinned (`Os.Shell.pin`): its parent, read with
`ps -o ppid=` while the program is pinned and judged the fixture's own (`Env.owns`), and taken only
once that pin still reaches it and the daemon too is judged the fixture's own, as `Env.daemon`
takes one. It throws when either is not the fixture's own, as of a program that has ended. -/
private def Fixture.withDaemon {α : Type} (f : Fixture) (shell : UInt32)
    (act : Os.Shell.Pin → IO α) : IO α := do
  let pinned ← Os.Shell.pin shell (f.env.owns shell)
  let some program := pinned | throw (IO.userError "the fixture shell is not the fixture's own")
  let held ←
    try
      let (psCode, parent, _) ←
        process { cmd := "ps", args := #["-o", "ppid=", "-p", toString shell] }
      let some daemon :=
        parent.trimAscii.toString.toNat? | throw (IO.userError "fixture daemon pid is missing")
      unless psCode == 0 && 1 < daemon && daemon < UInt32.size && (← program.alive) do
        throw (IO.userError "invalid fixture daemon pid")
      let pinned ← Os.Shell.pin daemon.toUInt32 (f.env.owns daemon.toUInt32)
      let some held := pinned | throw (IO.userError "the fixture daemon is not the fixture's own")
      pure held
    finally
      program.close
  try
    act held
  finally
    held.close

private def resumableCwd (f : Fixture) : IO Bool := do
  let name := "resumed.name"
  let home := f.root / "home"
  f.start name home
  let changed := f.root / "saved cwd"
  IO.FS.createDirAll changed
  let (code, _, _) ← f.cli #["send", name, s!"cd '{changed}'\n"]
  unless code == 0 && (← f.cwdIs name changed) do
    throw (IO.userError "live fixture cwd did not change")
  -- without `/proc` a checkpoint keeps the directory its session started in
  -- (`Os.Lack.directory`), which the check then finds in place of the changed one, and says SKIP
  let kept ←
    if (← Os.Shell.lacks).contains .directory then
      do
        f.measured.set false
        pure home
    else
      pure changed
  let some shellPid ← f.pid name | throw (IO.userError "fixture shell pid is missing")
  let client ← f.env.spawnEnv #[s!"HOME={f.root}/home"] #["attach", name]
  try
    unless ← client.awaitFrame s!"the attach to {name} to draw its first frame" do
      throw (IO.userError "checkpoint fixture client did not attach")
    client.detach
    let _ ← client.reap
  finally
    client.bye (sendDetach := false)
  let checkpoint := System.FilePath.mk f.env.dir / s!"{name}.ckpt"
  unless
    ←
      await s!"the checkpoint of {name} to hold {kept}"
          (do
            let some bytes ← readBytes checkpoint | return false
            return (loadBytes bytes).any (·.cwd == kept.toString)) do
    throw (IO.userError s!"last detach did not checkpoint the cwd {kept}")
  try
    f.withDaemon shellPid fun daemon => do
        unless ← signalEnds daemon 9 s!"the fixture daemon {daemon.pid} to end" do
          throw (IO.userError "fixture daemon did not stop")
    return (← f.exportFields "resumable" [(name, kept.toString)]) && (← f.pid name).isNone
  finally
    discard <| f.env.signalOwn shellPid 9

/-- The row of session `name` in `ls`, from a listing in which its daemon answered (`readThrough`,
`rowsLate`), empty when none lists it. -/
private def Fixture.row (f : Fixture) (name : String) : IO String := do
  let ((_, out, _), _) ← readThrough [name] (f.cli #["ls"]) (rowsLate [name] ·.2.1)
  return ((out.splitOn "\n").find? fun line => rowName line == name).getD ""

/-- A session an import made before a row had a description: its checkpoint, in the format a
linger of then wrote, holds the import's provenance and no description. Resumed, its row shows the
description today's import gives, the window's name, until a rename ends it, which a crash and a
resume keep ended. -/
private def olderImport (f : Fixture) : IO Bool := do
  let dir := f.root / "home"
  let pane : Linger.Import.Resurrect.Pane :=
    { name := "older-w4-p0", dir := dir.toString, line := 1,
      details :=
        { session := "older", window := "4", index := "0", title := "pane title", command := "sh",
          windowTitle := "Old window" } }
  let today := Linger.Import.Resurrect.checkpoint pane none
  -- the record of a linger older than descriptions, in format 3
  let old : Ckpt Terminal.Vt.Vt :=
    { today with fields := today.fields.filter (·.1 != "description") }
  f.own "newer"
  let checkpoint := System.FilePath.mk f.env.dir / s!"{pane.name}.ckpt"
  IO.FS.writeBinFile checkpoint ⟨(saveV3 old).toArray⟩
  unless ← f.resume pane.name do
    throw (IO.userError "older import did not resume")
  let described ← f.info pane.name "description"
  let row ← f.row pane.name
  let (renamed, _, _) ← f.cli #["rename", pane.name, "newer"]
  let after ← f.info "newer" "description"
  let some shellPid ← f.pid "newer" | throw (IO.userError "fixture shell pid is missing")
  f.withDaemon shellPid fun daemon => do
      unless ← signalEnds daemon 9 s!"the older import daemon {daemon.pid} to end" do
        throw (IO.userError "older import daemon did not stop")
  discard <| f.env.signalOwn shellPid 9
  let resumed ← f.resume "newer"
  let again ← f.info "newer" "description"
  let window ← f.info "newer" "tmux.window-title"
  return described == some "Old window" && has row "Old window" && renamed == 0 && after.isNone &&
      resumed &&
      again.isNone &&
      window == some "Old window"

private def corruptCheckpoint (f : Fixture) (unreadable : Bool) : IO Bool := do
  f.seed "valid" (f.root / "home").toString
  let checkpoint := System.FilePath.mk f.env.dir / "broken.ckpt"
  if unreadable then
    IO.FS.createDirAll checkpoint
  else
    IO.FS.writeBinFile checkpoint (ByteArray.mk (magic ++ [80, 24, 0xFF]).toArray)
  f.refused

private def obsoleteProvenance (f : Fixture) (matching : Bool) : IO Bool := do
  let cwd := (f.root / "home").toString
  f.seed "valid" cwd
  let text :=
    if matching then
      "{\"version\":1,\"source\":\"obsolete foreign source\",\"fields\":[[\"valid\",\"" ++ cwd ++
        "\"]]}"
    else "{not-json"
  let path := System.FilePath.mk f.env.dir / "tmux-import.json"
  IO.FS.writeFile path text
  return (← f.exportFields "current" [("valid", cwd)]) && (← readBytes path) == some text.toUTF8

private def incompleteSnapshot (f : Fixture) : IO Bool := do
  f.seed "valid" (f.root / "home").toString
  let socket := System.FilePath.mk f.env.dir / "unresponsive.sock"
  let fd ← Os.Shell.unixListen socket.toString
  try
    f.refused
  finally
    Os.Shell.close fd
    IO.FS.removeFile socket

/-- A live session whose daemon is stopped for longer than a listing's provisional window, and
well within the hang bound, is exported once its daemon answers again: `ls --resurrect` waits for
each live daemon up to the hang bound (`patient`), and refuses only one that does not answer by
then (`incompleteSnapshot`). The first export is the verdict, which no retry replaces. -/
private def stoppedExport (f : Fixture) : IO Bool := do
  let dir := f.root / "home"
  let name := "stopped.name"
  f.start name dir
  let some held ←
    f.env.whileDaemonStopped name stopMs
        (f.cli #["ls", "--resurrect"]) | f.holds false s!"no daemon answered for {name}"
  let (code, out, err) := held.result
  let fields := commonFields (f.root / "home").toString out
  return (← f.holds held.taken s!"the daemon of {name} did not stop") &&
      (← f.holds held.released s!"the daemon of {name} did not run again") &&
      (← f.holds held.outlasted s!"the export ended while the daemon of {name} was stopped") &&
      (← f.holds (code == 0) s!"the export exited {code}: {err.quote}") &&
      (←
        f.holds (fields.any (sameFields · [(name, dir.toString)]))
            s!"the export wrote the fields {fields}")

/-- A saved session whose name another process holds for longer than a listing's provisional
window, and well within the hang bound, as an offline reader holds it while it reads, is exported
once the name is let go: `ls --resurrect` waits for the name's locks up to the hang bound
(`patient`). -/
private def heldExport (f : Fixture) : IO Bool := do
  let dir := f.root / "home"
  let name := "held.name"
  f.seed name dir.toString
  let (hold, release) ← nameHold f.env.dir name
  let held ← whileHeld hold release stopMs (f.cli #["ls", "--resurrect"])
  let (code, out, err) := held.result
  let fields := commonFields dir.toString out
  return (← f.holds (held.taken && held.released) s!"the locks of {name} were not held") &&
      (← f.holds held.outlasted s!"the export ended while the locks of {name} were held") &&
      (← f.holds (code == 0) s!"the export exited {code}: {err.quote}") &&
      (←
        f.holds (fields.any (sameFields · [(name, dir.toString)]))
            s!"the export wrote the fields {fields}")

/-- A saved session whose daemon died and left its socket, whose name another process holds as
`heldExport`'s does, is exported once the name is let go: the export's listing waits for the
socket's lock up to the hang bound (`patient`) before it removes the dead socket, and then reads
the session's checkpoint. -/
private def heldStaleExport (f : Fixture) : IO Bool := do
  let dir := f.root / "home"
  let name := "heldstale.name"
  f.seed name dir.toString
  let socket := System.FilePath.mk f.env.dir / s!"{name}.sock"
  -- a socket nothing listens on, as a daemon that was killed leaves it
  Os.Shell.close (← Os.Shell.unixListen socket.toString)
  let (hold, release) ← nameHold f.env.dir name
  let held ← whileHeld hold release stopMs (f.cli #["ls", "--resurrect"])
  let (code, out, err) := held.result
  let fields := commonFields dir.toString out
  let left ← socket.pathExists
  return (← f.holds (held.taken && held.released) s!"the locks of {name} were not held") &&
      (← f.holds held.outlasted s!"the export ended while the locks of {name} were held") &&
      (← f.holds (code == 0) s!"the export exited {code}: {err.quote}") &&
      (←
        f.holds (fields.any (sameFields · [(name, dir.toString)]))
            s!"the export wrote the fields {fields}") &&
      (← f.holds (!left) s!"the export left the dead socket of {name}")

/-- A resume of a saved pane whose name another process holds for a while, as an offline reader
holds it, adopts the pane once the name is let go and runs it in its directory: the adoption waits
for the name's locks up to the hang bound (`patient`). -/
private def heldAdopt (f : Fixture) : IO Bool := do
  let home := f.root / "home"
  let name := "heldpane-w0-p0"
  f.writeSave (paneLine "heldpane" "0" "0" home.toString "")
  f.own name
  let (hold, release) ← nameHold f.env.dir name
  let held ← whileHeld hold release stopMs (f.cli #["resume", name])
  let (code, _, err) := held.result
  unless ← f.holds (held.taken && held.released) s!"the locks of {name} were not held" do
    return false
  unless ← f.holds held.outlasted s!"the resume ended while the locks of {name} were held" do
    return false
  unless ← f.holds (code == 0) s!"the resume exited {code}: {err.quote}" do
    return false
  f.holds (← f.cwdIs name home) s!"{name} does not run in {home}"

/-- A kill of a saved pane whose name another process holds for a while, as an offline reader
holds it, dismisses the pane once the name is let go: the kill waits for the name's locks up to
the hang bound (`patient`), and then writes the end record a kill leaves. -/
private def heldDismiss (f : Fixture) : IO Bool := do
  let name := "helddismiss-w0-p0"
  f.writeSave (paneLine "helddismiss" "0" "0" (f.root / "home").toString "")
  let (hold, release) ← nameHold f.env.dir name
  let held ← whileHeld hold release stopMs (f.cli #["kill", name])
  let (code, _, err) := held.result
  let ended ← (System.FilePath.mk f.env.dir / s!"{name}.end").pathExists
  return (← f.holds (held.taken && held.released) s!"the locks of {name} were not held") &&
      (← f.holds held.outlasted s!"the kill ended while the locks of {name} were held") &&
      (← f.holds (code == 0) s!"the kill exited {code}: {err.quote}") &&
      (← f.holds ended s!"the kill left no end record for {name}")

private def unrepresentableCwd (f : Fixture) : IO Bool := do
  f.seed "valid" (f.root / "home").toString
  for (label, suffix) in
    [("backslash", "back\\slash"), ("tab", "a\tb"), ("LF", "a\nb"), ("CR", "a\rb"),
      ("repeated spaces", "a  b"), ("trailing space", "a "), ("star", "a*b"),
      ("question mark", "a?b"), ("bracket", "a[b"), ("hash format", "a#{pid}"),
      ("NUL", "home\x00ignored")] do
    let dir := f.root / suffix
    unless suffix.contains '\x00' do
      IO.FS.createDirAll dir
    f.seed "unsupported" dir.toString
    unless ← f.refused do
      throw (IO.userError s!"unsupported cwd was not refused without output: {label}")
  return true

private def discardedCommands (f : Fixture) : IO Bool := do
  setupRaw f
  let barrier := f.root / "barrier"
  let (code, _, _) ← f.cli #["send", "unknown_window_fields", s!"printf ready > '{barrier}'\n"]
  let ready ←
    await s!"{barrier} to hold ready" do
        return (← readBytes barrier) == some "ready".toUTF8
  return code == 0 && ready && !(← (f.root / "saved-command-ran").pathExists)

/-- `ls --resurrect` writes its save to standard output alone, a private file of no one's: no file
appears in the state or output directory, no temporary file is there but a daemon's write's, and
the save it writes reads back as the sessions. -/
private def exportStdout (f : Fixture) : IO Bool := do
  setupRaw f
  let e ← f.export
  let temporary :=
    e.after.filter fun name => !daemonTemporary name && (name.contains '~' || name.endsWith ".tmp")
  let expected := [("unknown_window_fields", (f.root / "pane 'quoted' $cash a b").toString)]
  return (← f.ran "the export" e) && (← f.holds e.err.isEmpty s!"the export said {e.err.quote}") &&
      (← f.kept "the export" e) &&
      (← f.wrote "the export" (f.root / "home").toString e expected) &&
      (← f.holds temporary.isEmpty s!"the state directory holds {temporary}")

/-- A relative LINGER_DIR is taken from the invocation's directory and a relative HOME names no
home, so a save's `~` is the account's home, the one home (`Paths.home`), by a resume and an export
alike; and without LINGER_DIR, a relative XDG_STATE_HOME is ignored, as the XDG Base Directory
Specification says, so the resumed session's state is where HOME's is. -/
private def relativeEnvironment (f : Fixture) : IO Bool := do
  let origin := f.root / "invoke"
  IO.FS.createDirAll origin
  f.writeSave (paneLine "relative" "0" "0" "~" "")
  let some (_, cwd) ← f.accountHome | return false
  let extra := #[("HOME", some "../home"), ("LINGER_DIR", some "../state"), f.configured]
  let (importCode, _, importErr) ← f.cli #["resume", "relative-w0-p0"] extra (some origin)
  let resumed ← f.holds (importCode == 0) s!"the resume exited {importCode}: {importErr.quote}"
  let e ← f.export extra (some origin)
  let shared :=
    resumed && (← f.ran "the export" e) && (← f.cwdIs "relative-w0-p0" cwd) &&
      (← f.wrote "the export" "" e [("relative-w0-p0", cwd.toString)])
  -- the sockets go where the absolute XDG_RUNTIME_DIR names them, below the fixture, and the
  -- state where the fixture's absolute HOME keeps it
  let xdg :=
    #[("LINGER_DIR", none), ("XDG_RUNTIME_DIR", some (f.root / "runtime").toString),
      ("XDG_STATE_HOME", some "../persistent")]
  let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
  try
    let (code, _, err) ← f.cli #["resume", "relative-w0-p0"] xdg (some origin)
    let homeState := f.root / "home/.local/state/linger" / host / "relative-w0-p0.ckpt"
    return shared &&
        (← f.holds (code == 0) s!"the resume without LINGER_DIR exited {code}: {err.quote}") &&
        (← f.holds (← homeState.pathExists) s!"no checkpoint at {homeState}") &&
        (←
          f.holds (!(← (f.root / "persistent").pathExists))
              "the relative XDG_STATE_HOME was read as a directory")
  finally
    discard <| f.cli #["kill", "relative-w0-p0"] xdg (some origin)

/-- A resume and an export read a save's `~` as the one home (`Paths.home`), the account's where
HOME, `home`, is unset, empty or relative (`Env.homeDir`). -/
private def fallbackHome (f : Fixture) (home : Option String) : IO Bool := do
  f.writeSave (paneLine "fallback" "0" "0" "~" "")
  let some (_, cwd) ← f.accountHome | return false
  let extra := #[("HOME", home), f.configured]
  let (importCode, _, importErr) ← f.cli #["resume", "fallback-w0-p0"] extra
  let resumed ← f.holds (importCode == 0) s!"the resume exited {importCode}: {importErr.quote}"
  let e ← f.export extra
  return resumed && (← f.ran "the export" e) && (← f.cwdIs "fallback-w0-p0" cwd) &&
      (← f.wrote "the export" "" e [("fallback-w0-p0", cwd.toString)])

/-- Build the same relative archive members tmux-resurrect saves, without a server, beside the
latest save. Its directory is one no command may change. -/
private def Fixture.archive (f : Fixture) (captures : List (String × ByteArray)) :
    IO System.FilePath := do
  let staging := f.root / "archive-source"
  IO.FS.createDirAll (staging / "pane_contents")
  for (member, bytes) in captures do
    IO.FS.writeBinFile (staging / "pane_contents" / member) bytes
  let dir := f.latest.parent.getD f.root
  IO.FS.createDirAll dir
  f.saveDirs.modify fun dirs => if dirs.contains dir then dirs else dirs ++ [dir]
  let path := dir / "pane_contents.tar.gz"
  let (rc, _, err) ←
    process
        { cmd := "tar",
          args := #["-czf", path.toString, "-C", staging.toString, "./pane_contents"] }
  unless rc == 0 do
    throw (IO.userError s!"could not create fixture archive: {err}")
  return path

private def captureImport (f : Fixture) : IO Bool := do
  let first := f.root / "first cwd"
  let second := f.root / "second cwd"
  IO.FS.createDirAll first
  IO.FS.createDirAll second
  let marker := f.root / "saved-command-ran"
  let command := s!"printf bad > '{marker}'"
  let secondCommand := s!"printf second > '{marker}'"
  let text :=
    "window\tcaptured\t3\t:Build window\t1\t:*\t1234,481x4,0,0{240x4,0,0,8,240x4,241,0,9}\toff\n" ++
      paneLine "captured" "3" "1" second.toString secondCommand ++
      paneLine "captured" "3" "0" first.toString command
  f.writeSave text
  let archive ←
    f.archive
        [("pane-captured:3.0", "first old λ\n\x1b[31mfirst red\x1b[0m\nfirst screen\n".toUTF8),
          ("pane-captured:3.1", "second old\nsecond saved\nsecond screen\n".toUTF8)]
  let savedBytes ← readBytes f.latest
  let archiveBytes ← readBytes archive
  let (listed, catalog, listError) ← f.cli #["ls", "--porcelain"]
  let (rc, _, err) ← f.importText text
  let resumed ← f.holds (rc == 0 && err.isEmpty) s!"the resume answered {rc}: {err}"
  let listedOk ← f.holds (listed == 0 && listError.isEmpty) s!"ls answered {listed}: {listError}"
  let rows ←
    f.holds (f.rowsMatch text catalog ["Build_window", "Build_window-2"])
        s!"ls listed {catalog.quote}"
  -- a resume that failed started no program to look for
  unless resumed && listedOk && rows do
    return false
  unless (← f.cwdIs "Build_window-2" first) && (← f.cwdIs "Build_window" second) do
    return false
  let firstPid ← f.pid "Build_window-2"
  let secondPid ← f.pid "Build_window"
  let (firstRc, firstHistory, _) ← f.cli #["capture", "--history", "Build_window-2"]
  let (secondRc, secondHistory, _) ← f.cli #["capture", "--history", "Build_window"]
  let labels ←
    ["tmux.session", "tmux.window", "tmux.pane", "tmux.title", "tmux.command", "tmux.saved-command",
            "tmux.window-title", "tmux.capture", "description"].mapM
        (fun key => f.info "Build_window-2" key)
  let barrier := f.root / "shell-ready"
  let secondBarrier := f.root / "second-shell-ready"
  let (ran, _, _) ← f.cli #["send", "Build_window-2", s!"printf ready > '{barrier}'\n"]
  let (secondRan, _, _) ← f.cli #["send", "Build_window", s!"printf ready > '{secondBarrier}'\n"]
  let ready ←
    await s!"{barrier} and {secondBarrier} to hold ready" do
        return (← readBytes barrier) == some "ready".toUTF8 &&
            (← readBytes secondBarrier) == some "ready".toUTF8
  let (again, _, againError) ← f.importText text
  let (_, repeatedHistory, _) ← f.cli #["capture", "--history", "Build_window-2"]
  return firstPid.isSome && secondPid.isSome && firstPid != secondPid && firstRc == 0 &&
      secondRc == 0 &&
      has firstHistory "first old λ" &&
      has firstHistory "first red" &&
      has firstHistory s!"first screen\nSaved foreground command: {command}\n" &&
      (firstHistory.splitOn "Saved foreground command: ").length == 2 &&
      !has firstHistory secondCommand &&
      !has firstHistory "second old" &&
      has secondHistory "second old" &&
      has secondHistory s!"second screen\nSaved foreground command: {secondCommand}\n" &&
      (secondHistory.splitOn "Saved foreground command: ").length == 2 &&
      !has secondHistory command &&
      !has secondHistory "first old" &&
      labels ==
        [some "captured", some "3", some "0", some "title", some "sh", some command,
          some "Build window", some "saved", some "Build window"] &&
      ran == 0 &&
      secondRan == 0 &&
      ready &&
      !(← marker.pathExists) &&
      again == 0 &&
      againError.isEmpty &&
      (← f.pid "Build_window-2") == firstPid &&
      (← f.pid "Build_window") == secondPid &&
      has repeatedHistory "first old λ" &&
      (repeatedHistory.splitOn "Saved foreground command: ").length == 2 &&
      (← readBytes f.latest) == savedBytes &&
      (← readBytes archive) == archiveBytes

/-- How long the slow `tar` takes to extract a pane's capture (`Fixture.slowTar`), a multiple of
100 ms: longer than the five seconds the import once waited for it, and inside the import's hang
bound (`Linger.Import.Shell.commandMs`), so that a slow answer is one a loaded host gives. -/
private def slowTarMs : Nat := 5500

/-- PATH with a directory first whose `tar` extracts a member, `-xOzf`, after `slowTarMs`, and runs
the `tar` the suite's PATH finds for the rest, at once. -/
private def Fixture.slowTar (f : Fixture) : IO String := do
  let search := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  let found ← (search.splitOn ":").findM? fun dir => (System.FilePath.mk dir / "tar").pathExists
  let some dir := found | throw (IO.userError "no tar on PATH")
  let bin := f.root / "slow-tar-bin"
  IO.FS.createDirAll bin
  IO.FS.writeFile (bin / "tar")
      (r#"#!/bin/sh
if [ "$1" = -xOzf ]; then
"# ++
        s!"    /bin/sleep {slowTarMs / 1000}.{slowTarMs % 1000 / 100}\nfi\n" ++
        s!"exec '{System.FilePath.mk dir / "tar"}' \"$@\"\n")
  Os.Shell.chmod (bin / "tar").toString 0o700
  let path := ((f.tmuxEnv.find? (·.1 == "PATH")).bind (·.2)).getD search
  return s!"{bin}:{path}"

/-- A `tar` that extracts a pane's capture after `slowTarMs`, later than the five seconds the import
once waited for it, changes nothing a resume of the pane reads: its fresh shell, in its directory,
with its capture in its history. -/
private def slowCapture (f : Fixture) : IO Bool := do
  let dir := f.root / "captured dir"
  IO.FS.createDirAll dir
  f.writeSave ("window\ttar\t1\t:Tar window\n" ++ paneLine "tar" "1" "0" dir.toString "")
  discard <| f.archive [("pane-tar:1.0", "slow tar screen\n".toUTF8)]
  let path ← f.slowTar
  let start ← Os.Shell.monotonicMs
  let (rc, _, err) ← f.cli #["resume", "Tar_window"] #[("PATH", some path)]
  let took := (← Os.Shell.monotonicMs) - start
  let slow ← f.holds (took ≥ slowTarMs) s!"the resume read the capture in {took} ms"
  let resumed ← f.holds (rc == 0 && err.isEmpty) s!"the resume answered {rc}: {err}"
  -- a resume that failed started no program to look for
  let here ←
    if resumed then
      f.cwdIs "Tar_window" dir
    else
      pure false
  let captured ←
    if here then
      do
        let (_, history, _) ← f.cli #["capture", "--history", "Tar_window"]
        f.holds (has history "slow tar screen") s!"the pane's history was {history.quote}"
    else
      pure false
  return slow && resumed && here && captured

private def emptyCapture (f : Fixture) : IO Bool := do
  let text :=
    paneLine "empty" "0" "0" (f.root / "home").toString "" ++
      paneLine "missing" "0" "0" (f.root / "home").toString ""
  f.writeSave text
  discard <| f.archive [("pane-empty:0.0", ByteArray.empty)]
  let (rc, _, err) ← f.importText text
  return rc == 0 && err.isEmpty && (← f.info "empty-w0-p0" "tmux.capture") == some "saved" &&
      (← f.info "missing-w0-p0" "tmux.capture") == some "none"

private def badCapture (f : Fixture) (kind : String) : IO Bool := do
  f.writeSave (paneLine "bad" "0" "0" (f.root / "home").toString "")
  let archive := f.latest.parent.getD f.root / "pane_contents.tar.gz"
  let expected ←
    if kind == "corrupt" then
      IO.FS.writeFile archive "not a gzip archive"
      pure "could not read pane capture archive"
    else
      let bytes :=
        if kind == "UTF-8" then ByteArray.mk #[0xFF]
        else
          if kind == "oversize" then
            ByteArray.mk (Array.replicate (Linger.Import.Resurrect.captureLimit + 1) 0x41)
          else "duplicate\n".toUTF8
      discard <| f.archive [("pane-bad:0.0", bytes)]
      if kind == "duplicate" then
        let (rc, _, err) ←
          process
              { cmd := "tar",
                args :=
                  #["-czf", archive.toString, "-C", (f.root / "archive-source").toString,
                    "./pane_contents/pane-bad:0.0", "./pane_contents/pane-bad:0.0"] }
        unless rc == 0 do
          throw (IO.userError s!"could not create duplicate fixture: {err}")
        pure "duplicate pane capture"
      else if kind == "oversize" then
        pure s!"command output exceeds {Linger.Import.Resurrect.captureLimit} bytes"
      else
        pure "command output is not UTF-8"
  let archiveBytes ← readBytes archive
  let (rc, _, err) ← f.cli #["resume", "bad-w0-p0"]
  return rc == 1 && has err expected &&
      (← namesIn (System.FilePath.mk f.env.dir)).all
        (fun name => name.endsWith ".lock" || name == ".locks") &&
      (← readBytes archive) == archiveBytes

/-- Overflow must drain both pipes, and collection must release ownership even on error. -/
private def boundedCommand (f : Fixture) (stderr : Bool) : IO Bool := do
  let reached := f.root / "output-finished"
  let redirect := if stderr then " >&2" else ""
  let script :=
    s!"i=0; while [ \"$i\" -lt 30000 ]; do printf 1234567890{redirect}; i=$((i+1)); done; printf done > '{reached}'"
  let pending ← IO.mkRef (some (← Os.Shell.Command.startLimited "/bin/sh" #["-c", script] 100))
  let refused ← IO.mkRef false
  try
    let done ←
      await "the overflowing command to be collected" do
          let result ← (Os.Shell.Command.poll pending).toBaseIO
          match result with
          | .error error =>
            refused.set <|
                has (toString error)
                  s!"command output exceeds {if stderr then 64 * 1024 else 100} bytes"
            return true
          | .ok result =>
            return result.isSome
    return done && (← refused.get) && (← pending.get).isNone &&
        (← readBytes reached) == some "done".toUTF8
  finally
    Os.Shell.Command.stop pending

/-- An exited leader must still own and retire a descendant holding its pipes open. The descendant
sleeps past the hang guard (`outlastMs`), so the check finds it running however long the wait for
its pid took, and only the stop the check makes retires it. -/
private def heldPipeCommand (f : Fixture) : IO Bool := do
  let reached := f.root / "descendant-pid"
  let script := s!"sleep {outlastMs / 1000} & printf '%s' \"$!\" > '{reached}'"
  let job ← Os.Shell.Command.startLimited "/bin/sh" #["-c", script] 100
  let pending ← IO.mkRef (some job)
  try
    unless ← awaitPath reached do
      return false
    let some pid := (← IO.FS.readFile reached).toNat? | return false
    let running ← Os.Shell.alive pid.toUInt32
    let uncollected ← Os.Shell.Command.poll pending
    let stillOwned := (← pending.get).isSome
    Os.Shell.Command.stop pending
    let retired ← await s!"the descendant {pid} to end" (hasEnded pid.toUInt32)
    return running && uncollected.isNone && stillOwned && retired && (← pending.get).isNone &&
        (← IO.hasFinished job.stdout) &&
        (← IO.hasFinished job.stderr)
  finally
    Os.Shell.Command.stop pending

/-- Observe the real default namespace without opening it. Only after that
observation does the capture callback redirect checkpoint IO into a fixture.
The live socket remains visible in both namespaces, so the wrong context can
produce a successful but incomplete save. These probes change the process's environment, so they
run alone, one after another, before the suite's other cases start (`withVariables`). -/
private def nativeFallback (f : Fixture) (home : Option String) (mixed : Bool) : IO Bool := do
  let runtime := f.root / "runtime"
  let sockets := runtime / "linger"
  makeClosed sockets.toString
  let live := { f with env := { f.env with dir := sockets.toString } }
  if mixed then
    live.start "live.name" (f.root / "home")
  let savedCwd := f.root / "saved cwd"
  IO.FS.createDirAll savedCwd
  withVariables
      #[("HOME", home), ("LINGER_DIR", none), ("XDG_STATE_HOME", none),
        ("XDG_RUNTIME_DIR", some runtime.toString)]
      do
      let native ← Linger.Session.Shell.Paths.stateDir
      let original := f.root / "native"
      let alternate := f.root / "alternate"
      let checkpointDir ←
        withVariables #[("XDG_STATE_HOME", some original.toString)] do
            let dir ← Linger.Session.Shell.Paths.stateDir
            Linger.Session.Shell.Paths.ensureDir dir
            return dir
      let checkpoints := { f with env := { f.env with dir := checkpointDir } }
      checkpoints.seed "saved.name" savedCwd.toString
      let target := f.root / "out" / "native-fallback"
      let observed ← IO.mkRef (none : Option String)
      let capture := do
        let observedDir ← Linger.Session.Shell.Paths.stateDir
        observed.set (some observedDir)
        let selected := if observedDir == native then original else alternate
        withVariables #[("XDG_STATE_HOME", some selected.toString)] Linger.Import.Shell.snapshot
      -- one export, in the namespace it observes, is the verdict: it waits for the live daemon
      -- up to the hang bound (`patient`)
      let outcome ←
        (withVariables #[("XDG_STATE_HOME", none)]
              (do
                let text ← IO.ofExcept (Linger.Import.Resurrect.renderSave (← capture))
                IO.FS.writeFile target text)).toBaseIO
      let actual :=
        (← readBytes target).bind fun bytes =>
          (String.fromUTF8? bytes).bind (commonFields (f.root / "home").toString)
      let expected :=
        [("saved.name", savedCwd.toString)] ++
          if mixed then [("live.name", (f.root / "home").toString)] else []
      let complete :=
        outcome.isOk && (← observed.get) == some native && actual.any (sameFields · expected)
      unless complete do
        let status :=
          match outcome with
          | .ok _ => "success"
          | .error error => toString error
        IO.eprintln
            s!"native fallback: expected namespace {native}; observed {← observed.get}; export {status}; expected {expected}; actual {actual}"
      return complete && (← namesIn (f.root / "out")) == ["native-fallback"]

private def check (root : System.FilePath) (bin : String) (index : Nat) (label : String)
    (body : Fixture → IO Bool) : IO Unit := do
  let root := root / toString index
  for dir in [root / "home", root / "data", root / "out"] do
    IO.FS.createDirAll dir
  makeClosed (root / "state").toString
  let owned ← IO.mkRef []
  let saveDirs ← IO.mkRef []
  let notes ← IO.mkRef []
  let measured ← IO.mkRef true
  let tmuxEnv ← tmuxFixtureEnv root
  -- the fixture's home, which its checks count apart from its state directory's entries
  let f : Fixture :=
    { root, env := ← Env.at bin (root / "state").toString (root / "home").toString, owned, tmuxEnv,
      saveDirs, notes, measured }
  let (ok, thrown) ←
    try
      pure (← body f, none)
    catch error =>
      pure (false, some (toString error))
  -- what the check found where it asserted otherwise, and what it threw, say why it failed
  let why := (← notes.get) ++ thrown.toList
  let detail := if ok || why.isEmpty then label else s!"{label}: {"; ".intercalate why}"
  let mut clean := true
  for (env, name) in ← owned.get do
    let cleanup := { f with env }
    try
      let _ ← cleanup.cli #["kill", name]
      let _ ← cleanup.cli #["ls"]
      let gone ←
        await s!"{name} to be removed" do
            return !(← (System.FilePath.mk env.dir / s!"{name}.sock").pathExists)
      clean := clean && gone
    catch _ =>
      clean := false
  expectMeasured (← measured.get) (ok && clean)
      (if clean then detail else detail ++ " (fixture cleanup failed)")

/-- Exercise a selected build from an isolated probe runner. -/
def runWith (binary : String) : IO UInt32 := do
  let bin ← IO.FS.realPath binary
  -- named with this suite's pid, as `Env.make` names a state directory, so that a run's check
  -- of what it leaves (`Verify.Runner.run`) knows it
  let (code, temp, err) ←
    process
        { cmd := "mktemp",
          args := #["-d", (socketRoot / s!"linger-i-{← Os.Shell.getpid}-XXXXXX").toString] }
  unless code == 0 do
    throw (IO.userError s!"could not create fresh fixture root: {err}")
  let root ← IO.FS.realPath temp.trimAscii.toString
  IO.println s!"interop fixtures: {root}"
  let mut cases : List (String × (Fixture → IO Bool)) := []
  cases :=
    cases ++
      [("ls --resurrect rejects other arguments with exit 2", fun (f : Fixture) => do
          let mut ok := true
          for args in
            [#["ls", "--resurrect", "save"], #["ls", "--resurrect", "--porcelain"],
              #["ls", "--porcelain", "--resurrect"], #["ls", "name", "--resurrect"]] do
            let (code, out, _) ← f.cli args
            ok := ok && code == 2 && out.isEmpty
          return ok && (← namesIn (System.FilePath.mk f.env.dir)).isEmpty),
        ("ls --resurrect refuses an empty session set, writing nothing", fun (f : Fixture) =>
          f.refused),
        ("ls --resurrect writes its save to standard output and creates no file", exportStdout),
        ("a resumed pane retains no foreign source and exports current fields after source replacement and deletion",
          sourceIndependent),
        ("resuming a changed save's pane again preserves the existing session and current export",
          metadataOnlyImport),
        ("a malformed save preserves existing sessions and creates no partial session",
          failedImport),
        ("adding a session generates complete current common fields", fun f =>
          topologyChange f false),
        ("removing a resumed pane's session generates complete current common fields", fun f =>
          topologyChange f true),
        ("export observes a live cwd change instead of its startup directory", liveCwd),
        ("native identities remain exact and preserve dot, plus and UTF8 cwd in a second state dir",
          nativeRoundtrip),
        ("a session an older import saved without a description reads with the import's, until a rename ends it",
          olderImport),
        ("export reads the changed checkpoint cwd after last detach and daemon crash",
          resumableCwd),
        ("a corrupt checkpoint refuses the entire export", fun f => corruptCheckpoint f false),
        ("an unreadable checkpoint refuses the entire export", fun f => corruptCheckpoint f true),
        ("corrupt obsolete provenance cannot block export and stays untouched", fun f =>
          obsoleteProvenance f false),
        ("matching obsolete provenance cannot replace current fields and stays untouched", fun f =>
          obsoleteProvenance f true),
        ("unrepresentable cwd fields are refused without a partial export", unrepresentableCwd),
        ("discarded saved commands are never executed after a shell completion barrier",
          discardedCommands),
        ("resume and export share a relative LINGER_DIR and read no relative HOME or XDG_STATE_HOME",
          relativeEnvironment),
        ("resume and export share account-home fallback when HOME is unset", fun f =>
          fallbackHome f none),
        ("resume and export share account-home fallback when HOME is empty", fun f =>
          fallbackHome f (some ""))]
  cases :=
    cases ++
      [("ls lists the latest save's panes in name order with their window, directory and provenance",
          sourceOrder),
        ("ls escapes titles, directories and commands in the rows of saved panes", sourceControls),
        ("ls takes a relative saved cwd from the invocation without resolving its symlink spelling",
          sourceRelativeCwd),
        ("ls leaves sessions, checkpoints, the save and its saved commands untouched",
          sourceReadOnly),
        ("a pane is listed exactly while no socket, checkpoint or end record names it",
          listedUnrecorded),
        ("saved panes sort last within the saved status", sourceLast),
        ("a pane takes its window's name, a duplicate the next natural-order suffix", windowNames),
        ("an attach of a saved pane resumes it as a fresh shell in its directory", attachPane),
        ("an attach or a resume never replaces a record of the pane's name", adoptExclusive),
        ("a resume of a saved pane refuses a SHELL or HOME that is not UTF-8 before it writes",
          adoptUnreadable),
        ("a resume of a saved pane whose directory is gone runs it in the account's home when HOME is unset, empty or relative",
          adoptHomeless),
        ("wait and capture of a saved pane say that linger resume NAME runs it, and a kill of it leaves only an end record that says a kill discarded what it kept, and hides it for good",
          killDismisses),
        ("tmux is an unknown word, refused as any other", retiredSpellings),
        ("a configured directory with no last lists no pane, without falling back or scanning history",
          fun f => missingDiscovery f true),
        ("a conventional directory with no last lists no pane, without scanning history", fun f =>
          missingDiscovery f false),
        ("resume keeps independent pane contents, layout, metadata and fresh shells; a second resume preserves them",
          captureImport),
        ("empty captures remain distinct from missing pane captures", emptyCapture),
        ("bounded command stdout overflow drains the pipe and releases ownership", fun f =>
          boundedCommand f false),
        ("bounded command stderr overflow drains the pipe and releases ownership", fun f =>
          boundedCommand f true),
        ("cancellation retires a descendant holding an exited leader's pipes", heldPipeCommand)]
  for kind in ["corrupt", "duplicate", "oversize", "UTF-8"] do
    cases :=
      cases ++
        [(s!"{kind} pane captures fail with a reached diagnostic before checkpoint publication",
            fun f => badCapture f kind)]
  for kind in ["absent", "malformed", "duplicate", "NUL", "empty"] do
    cases :=
      cases ++
        [(s!"an {kind} save lists no pane and creates no session", fun f => sourceInvalid f kind)]
  let discoveries : List (String × Discovery) :=
    [("configured absolute directory",
        { directory := fun root => (root / "configured").toString, source := "configured/last",
          legacy := true }),
      ("configured ~/ directory",
        { directory := fun _ => "~/configured", source := "home/configured/last", legacy := true }),
      ("configured bare ~ directory",
        { directory := fun _ => "~", source := "home/last", legacy := true }),
      ("configured invocation-relative directory with a trailing space",
        { directory := fun _ => "relative config ", source := "relative config /last",
          legacy := true }),
      ("legacy last before XDG", { source := "home/.tmux/resurrect/last", legacy := true }),
      ("XDG when only the legacy directory exists", {}),
      ("default data directory with unset XDG",
        { xdg := none, source := "home/.local/share/tmux/resurrect/last" }),
      ("default data directory with empty XDG",
        { xdg := some "", source := "home/.local/share/tmux/resurrect/last" }),
      ("default data directory with a relative XDG, which it ignores",
        { relative := true, source := "home/.local/share/tmux/resurrect/last" }),
      ("legacy after a failed tmux query",
        { directory := fun _ => "configured", rc := "1", legacy := true,
          source := "home/.tmux/resurrect/last" }),
      ("XDG after a failed tmux query", { directory := fun _ => "configured", rc := "1" }),
      ("XDG without tmux on PATH", { missingTmux := true }),
      ("legacy without tmux on PATH",
        { missingTmux := true, legacy := true, source := "home/.tmux/resurrect/last" })]
  for (label, config) in discoveries do
    cases :=
      cases ++
        [(s!"ls discovers {label} using only the read-only current-server query", fun f =>
            discovery f config)]
  -- the probes that change the process's environment, which every case running beside them would
  -- read, run alone (`withVariables`): one after another, before the rest start
  let alone : List (String × (Fixture → IO Bool)) :=
    [("export preserves the native resumable namespace without HOME or state overrides", fun f =>
        nativeFallback f none false),
      ("export preserves the native resumable namespace with empty HOME and no state overrides",
        fun f => nativeFallback f (some "") false),
      ("export includes live and resumable sessions without HOME or state overrides", fun f =>
        nativeFallback f none true),
      ("export includes live and resumable sessions with empty HOME and no state overrides",
        fun f => nativeFallback f (some "") true)]
  -- the cases that wait out an unresponsive or stopped daemon, a held name, a slow tool or a
  -- tool's timeout, each in a fixture of its own as every case is, run beside the rest
  -- (`together`), each on a thread of its own
  let waits : List (String × (Fixture → IO Bool)) :=
    [("an unresponsive live socket refuses a partial export", incompleteSnapshot),
      ("a live session whose daemon is stopped for a while is exported once it answers",
        stoppedExport),
      ("a saved session whose name another process holds a while is exported once it is let go",
        heldExport),
      ("a held name's dead socket goes once the name is let go, and its saved session exported",
        heldStaleExport),
      ("a resume of a saved pane another process holds a while adopts it once it is let go",
        heldAdopt),
      ("a kill of a saved pane another process holds a while dismisses it once it is let go",
        heldDismiss),
      ("tmux discovery times out, and the listing still lists the sessions", discoveryTimeout),
      ("ls lists a save's panes when tmux answers its query slowly", slowListing),
      ("a resume of a saved pane runs it in its directory when tmux answers its query slowly",
        slowResume),
      ("an attach of a saved pane attaches to it in its directory when tmux answers its query slowly",
        slowAttach),
      ("a resume of a captured pane reads its capture when tar extracts it slowly", slowCapture)]
  -- This run created the fixture root with `mktemp`, so it removes it, green or red, whatever
  -- `LINGER_TEST_DIR` says, a red run once it has printed what its daemons logged.
  let before ← failureCount
  try
    let indexed := (alone ++ cases ++ waits).zipIdx
    let one := fun (((label, body), index) : (String × (Fixture → IO Bool)) × Nat) =>
      check root bin.toString index label body
    for case in indexed.take alone.length do
      one case
    let rest := indexed.drop alone.length
    -- the rest in two lanes beside them, each lane every other case in turn
    together
        ((rest.drop cases.length).map one ++
          [0, 1].map fun lane => do
            for case in rest.take cases.length do
              if case.2 % 2 == lane then
                one case)
  finally
    if (← failureCount) != before then
      printLogs root
    IO.FS.removeDirAll root
  finish

/-- The interop suite: a tmux-resurrect save as a read-only source, against `LINGER_EXE` when it is set
and the built `linger` otherwise. -/
def run : IO UInt32 := do
  let binary :=
    (← IO.getEnv "LINGER_EXE").getD ((← IO.currentDir) / ".lake/build/bin/linger").toString
  runWith binary

end Linger.Import.Suites.Interop
