module

import Linger.Import.Suites.Recipes
import Linger.Os.CoreCode.Answer
import Linger.Os.CoreCode.Env
import Linger.Target.CoreCode.Name
import Linger.Session.CoreCode.Checkpoint
import all Linger.Import.WorldCode

public section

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
  saveDirs : IO.Ref (List System.FilePath)
  notes : IO.Ref (List String)
  measured : IO.Ref Bool

private def Fixture.holds (f : Fixture) (cond : Bool) (what : String) : IO Bool := do
  unless cond do
    f.notes.modify (· ++ [what])
  return cond

private def Fixture.procEnv (f : Fixture) : Array (String × Option String) :=
  f.env.procEnv ++
    #[("HOME", some (f.root / "home").toString), ("XDG_DATA_HOME", some (f.root / "data").toString),
      ("LINGER_SESSION", none), ("ENV", none), ("BASH_ENV", none)] ++
    f.tmuxEnv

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

private def Fixture.saveState (f : Fixture) : IO (List (System.FilePath × Option UInt64)) := do
  (← f.saveDirs.get).mapM fun dir => return (dir, ← digest dir)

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

private def Fixture.savedLabel (f : Fixture) (name key : String) : IO (Option String) := do
  match ← (IO.FS.readBinFile (System.FilePath.mk f.env.dir / s!"{name}.ckpt")).toBaseIO with
  | .ok bytes =>
    return (Linger.Session.Checkpoint.loadBytes bytes).bind (·.fields.lookup key)
  | .error _ =>
    return none

private def Fixture.resume (f : Fixture) (name : String) : IO Bool := do
  return (← f.cli #["resume", name]).1 == 0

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

private def Fixture.latest (f : Fixture) : System.FilePath := f.root / "data/tmux/resurrect/last"

private def savedPanes (f : Fixture) (text : String) : List Linger.Import.Resurrect.Pane :=
  match Linger.Import.Resurrect.parseSave (f.root / "home").toString text with
  | .ok raw =>
    Linger.Import.Resurrect.named (raw.map (Linger.Import.Resurrect.preparePane text raw))
  | .error _ => []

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

private structure Export where
  code : UInt32
  out : String
  err : String
  after : List String
  added : List String
  outsKept : Bool

private def daemonTemporary (name : String) : Bool :=
  name.endsWith ".ckpt.tmp" || name.endsWith ".end.tmp"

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

private def Fixture.ran (f : Fixture) (what : String) (e : Export) : IO Bool :=
  f.holds (e.code == 0) s!"{what} exited {e.code}: {e.err.quote}"

private def Fixture.kept (f : Fixture) (what : String) (e : Export) : IO Bool := do
  let left := e.added.filter fun name => !(name.endsWith ".lock" || name == ".locks")
  return (← f.holds left.isEmpty s!"{what} left {left} in the state directory") &&
      (← f.holds e.outsKept s!"{what} changed the output directory")

private def Fixture.wrote (f : Fixture) (what home : String) (e : Export)
    (expected : List (String × String)) : IO Bool := do
  let fields := commonFields home e.out
  f.holds (fields.any (sameFields · expected)) s!"{what} wrote the fields {fields}, not {expected}"

private def Fixture.exportFields (f : Fixture) (file : String) (expected : List (String × String)) :
    IO Bool := do
  let e ← f.export
  IO.FS.writeFile (f.root / "out" / file) e.out
  let what := s!"the export kept as {file}"
  return (← f.ran what e) && (← f.kept what e) &&
      (← f.wrote what (f.root / "home").toString e expected)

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

private def sourceRecords (listing : String) : List (List (String × String)) :=
  (listingRecords listing).filter (·.lookup "source" == some Linger.Import.Resurrect.sourceName)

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

private def sourceLast (f : Fixture) : IO Bool := do
  f.seed "zzz" (f.root / "home").toString
  f.writeSave (paneLine "aaa" "0" "0" (f.root / "home").toString "")
  let (rc, human, _) ← f.cli #["ls"]
  let names := (lines human).map rowName
  return rc == 0 && names == ["zzz", "aaa-w0-p0"]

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

private def adoptUnreadable (f : Fixture) : IO Bool := do
  let dir := f.root / "unreadable cwd"
  IO.FS.createDirAll dir
  f.start "live-w0-p0" dir
  f.writeSave
      (paneLine "shell" "0" "0" dir.toString "" ++ paneLine "home" "0" "0" dir.toString "" ++
        paneLine "cmd" "0" "0" dir.toString "" ++
        paneLine "live" "0" "0" dir.toString "")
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

private def Fixture.configured (f : Fixture) : String × Option String :=
  ("LINGER_TMUX_DIRECTORY", some (f.latest.parent.getD f.root).toString)

private def Fixture.accountHome (f : Fixture) : IO (Option (String × System.FilePath)) := do
  let account ← Os.Shell.accountHome
  match Linger.Os.Env.homeDir none (some account) with
  | some home =>
    return some (home, ← IO.FS.realPath home)
  | none =>
    discard <| f.holds false s!"the account's home {account.quote} is not an absolute path"
    return none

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

private def killDismisses (f : Fixture) : IO Bool := do
  let text := paneLine "dismissed" "0" "0" (f.root / "home").toString ""
  f.writeSave text
  let before ← namesIn (System.FilePath.mk f.env.dir)
  let pane :=
    "no session 'dismissed-w0-p0': the latest tmux-resurrect save has a pane of that name, which \
      `linger resume dismissed-w0-p0` opens"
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

private def discoveryTimeout (f : Fixture) : IO Bool := do
  f.writeSave (paneLine "fallback" "0" "0" (f.root / "home").toString "")
  f.seed "native" (f.root / "home").toString
  let start ← Os.Shell.monotonicMs
  let (rc, out, err) ← f.cli #["ls", "--porcelain"] #[("LINGER_TMUX_WAIT", some "1")]
  let took := (← Os.Shell.monotonicMs) - start
  let left := (← readText (f.root / "tmux-calls.left")).toNat?
  if let some pid := left then
    discard <| Os.Shell.withPin pid.toUInt32 (ownIn [f.root.toString] pid.toUInt32) (·.signal 9)
  let soon ←
    f.holds (left.isSome && took < Linger.Import.impl.commandMs)
        s!"ls waited {took} ms for a tmux that never answers, which left {left} holding its output"
  return soon && rc == 0 && sourceNames out == [] && has out "\"name\":\"native\"" &&
      has err "tmux configuration query timed out" &&
      (← f.queries) == queryCall

private def Fixture.slowCli (f : Fixture) (args : Array String) :
    IO ((UInt32 × String × String) × Nat) := do
  let start ← Os.Shell.monotonicMs
  let result ← f.cli args #[("LINGER_TMUX_WAIT", some "slow")]
  return (result, (← Os.Shell.monotonicMs) - start)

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

private def slowListing (f : Fixture) : IO Bool := do
  discard f.slowSave
  let ((rc, out, err), took) ← f.slowCli #["ls", "--porcelain"]
  let left ← f.holds (sourceNames out == []) s!"ls waited {took} ms for tmux and listed {out}"
  return left && rc == 0 && has err "tmux configuration query timed out" &&
      (← f.queries) == queryCall

private def slowResume (f : Fixture) : IO Bool := do
  let (_, first) ← f.slowSave
  let ((rc, _, err), took) ← f.slowCli #["resume", "Slow_window"]
  let slow ← f.holds (took ≥ slowMs) s!"the resume asked tmux and ended in {took} ms"
  let resumed ← f.holds (rc == 0 && err.isEmpty) s!"the resume answered {rc}: {err}"
  let here ←
    if resumed then
      f.cwdIs "Slow_window" first
    else
      pure false
  return slow && resumed && here

private def slowAttach (f : Fixture) : IO Bool := do
  let (_, first) ← f.slowSave
  let start ← Os.Shell.monotonicMs
  let client ←
    f.env.spawnEnv
        (#[s!"HOME={f.root}/home", s!"XDG_DATA_HOME={f.root}/data", "LINGER_TMUX_WAIT=slow"] ++
          f.tmuxEnv.filterMap fun (k, v) => v.map (s!"{k}={·}"))
        #["attach", "Slow_window"]
  try
    let drawn ← client.awaitFrame "the attach of Slow_window to draw"
    let took := (← Os.Shell.monotonicMs) - start
    let attached ← f.holds drawn "the attach of Slow_window ended before it drew"
    let slow ← f.holds (took ≥ slowMs) s!"the attach asked tmux and drew in {took} ms"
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
  let outs ← namesIn (f.root / "out")
  return first && second &&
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
      (← readBytes (f.root / "out" / "first")) == (← readBytes (f.root / "out" / "second"))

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

private def resumableCwd (f : Fixture) : IO Bool := do
  let name := "resumed.name"
  let home := f.root / "home"
  f.start name home
  let changed := f.root / "saved cwd"
  IO.FS.createDirAll changed
  let (code, _, _) ← f.cli #["send", name, s!"cd '{changed}'\n"]
  unless code == 0 && (← f.cwdIs name changed) do
    throw (IO.userError "live fixture cwd did not change")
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
    unless ← f.env.crashDaemon name do
      throw (IO.userError "the fixture daemon did not stop")
    return (← f.exportFields "resumable" [(name, kept.toString)]) && (← f.pid name).isNone
  finally
    discard <| f.env.signalOwn shellPid 9

private def corruptCheckpoint (f : Fixture) (unreadable : Bool) : IO Bool := do
  f.seed "valid" (f.root / "home").toString
  let checkpoint := System.FilePath.mk f.env.dir / "broken.ckpt"
  if unreadable then
    IO.FS.createDirAll checkpoint
  else
    IO.FS.writeBinFile checkpoint (ByteArray.mk (magic ++ [80, 24, 0xFF]).toArray)
  f.refused

private def incompleteSnapshot (f : Fixture) : IO Bool := do
  f.seed "valid" (f.root / "home").toString
  let socket := System.FilePath.mk f.env.dir / "unresponsive.sock"
  let fd ← Os.Shell.unixListen socket.toString
  try
    f.refused
  finally
    Os.Shell.close fd
    IO.FS.removeFile socket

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

private def heldStaleExport (f : Fixture) : IO Bool := do
  let dir := f.root / "home"
  let name := "heldstale.name"
  f.seed name dir.toString
  let socket := System.FilePath.mk f.env.dir / s!"{name}.sock"
  closeEverywhere (← Os.Shell.unixListen socket.toString)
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

private def fallbackHome (f : Fixture) (home : Option String) : IO Bool := do
  f.writeSave (paneLine "fallback" "0" "0" "~" "")
  let some (_, cwd) ← f.accountHome | return false
  let extra := #[("HOME", home), f.configured]
  let (importCode, _, importErr) ← f.cli #["resume", "fallback-w0-p0"] extra
  let resumed ← f.holds (importCode == 0) s!"the resume exited {importCode}: {importErr.quote}"
  let e ← f.export extra
  return resumed && (← f.ran "the export" e) && (← f.cwdIs "fallback-w0-p0" cwd) &&
      (← f.wrote "the export" "" e [("fallback-w0-p0", cwd.toString)])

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

private def slowTarMs : Nat := 5500

private def Fixture.slowTar (f : Fixture) : IO String := do
  let search := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  let found ← (search.splitOn ":").findM? fun dir => (System.FilePath.mk dir / "tar").pathExists
  let some dir := found | throw (IO.userError "no tar on PATH")
  let bin := f.root / "slow-tar-bin"
  IO.FS.createDirAll bin
  writeProgram (bin / "tar")
      (r#"#!/bin/sh
if [ "$1" = -xOzf ]; then
"# ++
        s!"    /bin/sleep {slowTarMs / 1000}.{slowTarMs % 1000 / 100}\nfi\n" ++
        s!"exec '{System.FilePath.mk dir / "tar"}' \"$@\"\n")
      0o700
  let path := ((f.tmuxEnv.find? (·.1 == "PATH")).bind (·.2)).getD search
  return s!"{bin}:{path}"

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

private def boundedCommand (f : Fixture) (stderr : Bool) : IO Bool := do
  let reached := f.root / "output-finished"
  let redirect := if stderr then "'\\n' >&2" else ""
  let script :=
    s!"i=0; while [ \"$i\" -lt 30000 ]; do printf 1234567890{redirect}; i=$((i+1)); done; printf done > '{reached}'"
  let pending ←
    IO.mkRef
        (some
          (← Os.Shell.Command.start "/bin/sh" #["-c", script] (Os.Shell.Command.text (some 100))))
  let bounded ← IO.mkRef false
  try
    let done ←
      await "the overflowing command to be collected" do
          match ← (Os.Shell.Command.poll pending).toBaseIO with
          | .error error =>
            bounded.set (!stderr && has (toString error) "command output exceeds 100 bytes")
            return true
          | .ok none =>
            return false
          | .ok (some fed) =>
            let said := fed.stderr.utf8ByteSize
            bounded.set
                (stderr && fed.exitCode == 0 && 0 < said && said ≤ Os.Shell.Command.Talk.errorsCap)
            return true
    return done && (← bounded.get) && (← pending.get).isNone &&
        (← readBytes reached) == some "done".toUTF8
  finally
    Os.Shell.Command.stop pending

private def heldPipeCommand (f : Fixture) : IO Bool := do
  let reached := f.root / "descendant-pid"
  let script := s!"sleep {outlastMs / 1000} & printf '%s' \"$!\" > '{reached}'"
  let job ← Os.Shell.Command.start "/bin/sh" #["-c", script] (Os.Shell.Command.text (some 100))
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
        (← IO.hasFinished job.talk.stderr)
  finally
    Os.Shell.Command.stop pending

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
  let f : Fixture :=
    { root, env := ← Env.at bin (root / "state").toString (root / "home").toString, owned, tmuxEnv,
      saveDirs, notes, measured }
  let (ok, thrown) ←
    try
      pure (← body f, none)
    catch error =>
      pure (false, some (toString error))
  let why := (← notes.get) ++ thrown.toList
  let detail := if ok || why.isEmpty then label else s!"{label}: {"; ".intercalate why}"
  let mut clean := true
  for (env, name) in ← owned.get do
    let cleanup := { f with env }
    try
      discard <| env.endByForce name cleanup.procEnv
      let _ ← cleanup.cli #["ls"]
      let gone ←
        await s!"{name} to be removed" do
            return !(← (System.FilePath.mk env.dir / s!"{name}.sock").pathExists)
      clean := clean && gone
    catch _ =>
      clean := false
  expectMeasured (← measured.get) (ok && clean)
      (if clean then detail else detail ++ " (fixture cleanup failed)")

def runWith (binary : String) : IO UInt32 := do
  let bin ← IO.FS.realPath binary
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
        ("export reads the changed checkpoint cwd after last detach and daemon crash",
          resumableCwd),
        ("a corrupt checkpoint refuses the entire export", fun f => corruptCheckpoint f false),
        ("an unreadable checkpoint refuses the entire export", fun f => corruptCheckpoint f true),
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
        ("wait and capture of a saved pane say that linger resume NAME opens it, and a kill of it leaves only an end record that says a kill discarded what it kept, and hides it for good",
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
  let alone : List (String × (Fixture → IO Bool)) :=
    [("export preserves the native resumable namespace without HOME or state overrides", fun f =>
        nativeFallback f none false),
      ("export preserves the native resumable namespace with empty HOME and no state overrides",
        fun f => nativeFallback f (some "") false),
      ("export includes live and resumable sessions without HOME or state overrides", fun f =>
        nativeFallback f none true),
      ("export includes live and resumable sessions with empty HOME and no state overrides",
        fun f => nativeFallback f (some "") true)]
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
      ("ls leaves a save's panes out when tmux answers its query slowly", slowListing),
      ("a resume of a saved pane runs it in its directory when tmux answers its query slowly",
        slowResume),
      ("an attach of a saved pane attaches to it in its directory when tmux answers its query slowly",
        slowAttach),
      ("a resume of a captured pane reads its capture when tar extracts it slowly", slowCapture)]
  let before ← failureCount
  try
    let indexed := (alone ++ cases ++ waits).zipIdx
    let one := fun (((label, body), index) : (String × (Fixture → IO Bool)) × Nat) =>
      check root bin.toString index label body
    for case in indexed.take alone.length do
      one case
    let rest := indexed.drop alone.length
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

def run : IO UInt32 := do
  let binary :=
    (← IO.getEnv "LINGER_EXE").getD ((← IO.currentDir) / ".lake/build/bin/linger").toString
  runWith binary

end Linger.Import.Suites.Interop
