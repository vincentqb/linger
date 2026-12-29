module

public import Verify.Harness
import Linger.Display.CoreCode.Listing
import Terminal.CoreCode.Vt
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Record
import Linger.Session.WorldCode.Inventory
import Linger.Target.CoreCode.Name
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Recovery

public section

/-! # Linger.Display.Suites.Overview — explicit `linger ls` prints a list and exits

The overview must be a plain, pipeable, self-terminating listing that never
blocks on stdin. The two exit checks run through `Env.cliTimeout`: a picker that
waited on redirected stdin would fail here, not hang the gate. `Linger.App.Suites.Manager`
separately checks bare help in every stream mode, explicit terminal selection and
`ls` with both streams on a terminal.
Selector acceptance chooses either an existing target or an explicit creation
row (`Linger/Selector/Proofs/Picker.lean`).

`cmdList` in `Linger.App.Shell` writes `terminalListing paint width` of its rows straight to
stdout, plain and without width when stdout is not a terminal, so `terminalListing .plain none []`
**is** the empty-state line and the suite cannot drift from its wording. A row shows the session's
present: the description an import gave it, until a rename ends it, the program in its terminal's
foreground and that program's directory, and a shell at its prompt by its directory alone. -/

namespace Linger.Display.Suites.Overview

open Verify.Harness
open Linger.Display.Listing (terminalListing)

/-- The row of session `name` in a plain `linger ls` in which its daemon answered (`Env.rows`), or
`""` when none lists it. -/
def rowOf (e : Env) (name : String) : IO String := do
  let rows ← e.rows [name]
  return (rows.find? fun row => rowName row == name).getD ""

/-- A row shows the session's present: the description an import gave it, where the program's title
would be while the program sets none, until a rename ends it; the program in its foreground with
that program's directory; and a shell at its prompt by its directory alone. -/
def present (e : Env) : IO Unit :=
  IO.FS.withTempDir fun scratch => do
    let dir := (← IO.FS.realPath scratch).toString
    let ck : Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt :=
      { vt := Terminal.Vt.Vt.init 80 24, cwd := dir,
        fields := [("description", "fixing the parser")] }
    IO.FS.writeBinFile s!"{e.dir}/described.ckpt" (Linger.Session.Checkpoint.saveBytes ck)
    let (rrc, _, _) ← e.cli #["resume", "described"]
    let shown ←
      await "the row of described to show its caption"
          (return has (← rowOf e "described") "fixing the parser")
    expect (rrc == 0 && shown)
        s!"an import's description shows as the caption: {← rowOf e "described"}"
    expect ((← e.field "described" "description") == some "fixing the parser")
        "porcelain carries the description an import gave"
    let (nrc, _, _) ← e.cli #["rename", "described", "renamed-now"]
    let row ← rowOf e "renamed-now"
    expect
        (nrc == 0 && !has row "fixing" && row != "" &&
          (← e.field "renamed-now" "description").isNone)
        s!"a rename ends an import's description: {row}"
    -- without `/proc` no row shows a program or its directory (`Os.Lack.words`): those checks
    -- say SKIP, and the porcelain then carries neither
    let measured := !(← Os.Shell.lacks).contains .words
    e.typeIn "sleeper" #["cd", shellQuote dir, "&&", "sleep", "600"]
    let busy ←
      if measured then
        await "the row of sleeper to show sleep 600 and its directory" do
            let row ← rowOf e "sleeper"
            return has row "sleep 600" && has row dir
      else
        pure false
    let sleeper ← rowOf e "sleeper"
    expectMeasured measured (sleeper != "" && (!measured || busy))
        s!"a session running sleep 600 shows sleep 600 and its directory: {sleeper}"
    let carries (fg fgdir : Option String) : IO Bool := do
      return (← e.field "sleeper" "fg") == fg && (← e.field "sleeper" "fgdir") == fgdir
    let carried ←
      if measured then
        await "the record of sleeper to carry sleep 600 and its directory"
            (carries (some "sleep 600") (some dir))
      else
        carries none none
    expectMeasured measured carried "porcelain carries the foreground program and its directory"
    let client ← e.spawn #["attach", "prompt"]
    let _ ← await "prompt to run its program" (return (← e.info "prompt" "pid").isSome)
    client.bye
    let _ ← e.cli #["send", "prompt", s!"cd {shellQuote dir}\n"]
    let atPrompt ←
      if measured then
        await "the row of prompt to show its directory and not its shell" do
            let row ← rowOf e "prompt"
            return has row dir && !has row "/bin/sh"
      else
        pure false
    let prompt ← rowOf e "prompt"
    expectMeasured measured (prompt != "" && (!measured || atPrompt))
        s!"a shell at its prompt shows its directory but not its shell: {prompt}"
    e.killAll #["renamed-now", "sleeper", "prompt"]

/-- Whether a program's terminal echoes, as the program last set it, is a machine field of its
own: `ls NAME --porcelain` gives `echo true` for a program whose terminal echoes and `echo false`
once it turns echo off, and no human row shows it. The program is a script file, so that its row
names no word of what it runs. -/
def echoes (e : Env) : IO Unit :=
  IO.FS.withTempDir fun scratch => do
    let script := scratch / "quiet.sh"
    IO.FS.writeFile script "read -r line\nstty -echo\nexec sleep 600\n"
    let _ ← e.cli #["start", "hushed", "sh", script.toString]
    let on ←
      await "the record of hushed to say its terminal echoes"
          (return (← e.info "hushed" "echo") == some "true")
    let _ ← e.cli #["send", "hushed", "go\n"]
    let off ←
      await "the record of hushed to say its terminal does not echo"
          (return (← e.info "hushed" "echo") == some "false")
    expect (on && off) "the porcelain says whether the program's terminal echoes, as it set it"
    -- without `/proc` the row shows no program (`Os.Lack.words`), and still not the echo
    let measured := !(← Os.Shell.lacks).contains .words
    -- the script turns echo off before it runs `sleep 600`, so the row may show the shell first
    let row ← IO.mkRef ""
    let running ←
      await "the row of hushed to show sleep 600" do
          row.set (← rowOf e "hushed")
          return (← row.get) != "" && (!measured || has (← row.get) "sleep 600")
    let row ← row.get
    expect (running && !has row "echo" && !has row "false")
        s!"no human row shows whether a terminal echoes: {row}"
    e.killAll #["hushed"]

/-- The display column where `needle` starts in `row`, as the terminal's reference types the row
(`Terminal.Vt.Ref.columns`), or none when the row lacks it. -/
def columnOf (row needle : String) : Option Nat :=
  let cs := row.toList
  (List.range cs.length).findSome? fun i =>
    if (cs.drop i).take needle.length == needle.toList then
      some (Terminal.Vt.Ref.columns (cs.take i))
    else none

/-- `x`, a heart, VS16 and `y`: four columns as a terminal draws them, three summed a character at
a time. -/
def heart : String := "x❤\uFE0Fy"

/-- One field, one column: a row's program starts at the same display column in every row,
whatever the names' lengths and however wide the characters of the captions before it, a heart
that VS16 widens among them. -/
def aligned (e : Env) : IO Unit :=
  IO.FS.withTempDir fun scratch => do
    let dir := (← IO.FS.realPath scratch).toString
    for (name, caption) in [("a", "漢字"), ("longer-name", "abcdefgh"), ("h", heart)] do
      -- the caption is the title the program gives its window
      e.typeIn name
          #["printf", s!"'\\033]2;{caption}\\007'", "&&", "cd", shellQuote dir, "&&", "sleep",
            "600"]
    -- without `/proc` no row shows a program (`Os.Lack.words`): the captions still align, and the
    -- check says SKIP
    let measured := !(← Os.Shell.lacks).contains .words
    -- alignment is a property of one listing, whose columns are as wide as its widest row's, and a
    -- daemon that answers one listing late narrows its row there: the rows come from one listing
    -- in which every daemon answered (`Env.rows`)
    let listed ← IO.mkRef ([] : List String)
    let row := fun (name : String) => do
      return ((← listed.get).find? fun r => rowName r == name).getD ""
    let shows := fun (caption : String) => if measured then "sleep 600" else caption
    let ready ←
      await "the rows of a, longer-name and h, in one listing, to show their programs" do
          listed.set (← e.rows ["a", "longer-name", "h"])
          return has (← row "a") (shows "漢字") && has (← row "longer-name") (shows "abcdefgh") &&
              has (← row "h") (shows heart)
    let short ← row "a"
    let long ← row "longer-name"
    let wide ← row "h"
    let programs :=
      (columnOf short "sleep 600").isSome &&
        columnOf short "sleep 600" == columnOf long "sleep 600" &&
        columnOf wide "sleep 600" == columnOf long "sleep 600"
    expectMeasured measured
        (ready && (!measured || programs) && columnOf short "漢字" == columnOf long "abcdefgh" &&
          columnOf wide heart == columnOf long "abcdefgh")
        s!"each field starts at one display column in every row: {short} / {long} / {wide}"
    e.killAll #["a", "longer-name", "h"]

/-- A row shows two facts, each in its own column: whether there is something for you, then what
the session is (`row_pair`). A program that rang while it declares itself working lists `⚑ ⣷`, one
that printed more lines than its screen holds `∙ ⣀`, a quiet program on the alternate screen, which
keeps no history, a blank mark and `⣀`, and one that ended while nobody was attached `∙ ✗`. A view
lists them by attention, then by lifecycle, then by name, and the summary counts attention alone;
the porcelain gives each column one machine field. -/
def columns (e : Env) : IO Unit := do
  let mark := fun (a : Linger.Display.Status.Attention) => Linger.Display.Status.mark a
  let icon := fun (st : Linger.Display.Status.State) => Linger.Display.Status.icon st
  let head := fun (a : Linger.Display.Status.Attention) (st : Linger.Display.Status.State) name =>
    s!"{mark a} {icon st} {name}"
  let _ ← e.cli #["start", "a-alt", "sh", "-c", "printf '\\033[?1049h'; exec sleep 600"]
  let _ ← e.cli #["start", "b-printed", "sh", "-c", "seq 100; exec sleep 600"]
  let _ ← e.cli #["start", "c-rang", "sh", "-c", "printf '\\033]9;4;3;\\007\\a'; exec sleep 600"]
  let _ ← e.cli #["start", "d-ended", "sh", "-c", "seq 100; exit 3"]
  -- without `/proc` no record names a program (`Os.Lack.words`), so a-alt has settled once its
  -- record says that it is on the alternate screen, which it enters before it runs `sleep 600`
  let measured := !(← Os.Shell.lacks).contains .words
  let settled ←
    await "c-rang to ask, b-printed to read unread, a-alt to run sleep 600 and d-ended to end" do
        let quiet ←
          if measured then
            pure ((← e.field "a-alt" "fg") == some "sleep 600")
          else
            pure ((← e.field "a-alt" "alt") == some (toString true))
        return (← e.status "c-rang") == ⟨.asked, .working⟩ &&
            (← e.status "b-printed") == ⟨.unread, .idle⟩ &&
            quiet &&
            (← e.state "d-ended") == .exitedBad
  let rows ← e.rows ["c-rang", "b-printed", "a-alt", "d-ended"]
  let rowOf := fun name => (rows.find? fun row => rowName row == name).getD ""
  expect (settled && (rowOf "c-rang").startsWith (head .asked .working "c-rang"))
      s!"a session that rang while it works shows both, {mark .asked} {icon .working}: {rows}"
  expect ((rowOf "b-printed").startsWith (head .unread .idle "b-printed"))
      s!"a session that printed lines nobody saw shows {mark .unread} {icon .idle}: {rows}"
  expect ((rowOf "a-alt").startsWith (head .none .idle "a-alt"))
      s!"a quiet program on the alternate screen shows a blank mark and {icon .idle}: {rows}"
  expect ((rowOf "d-ended").startsWith (head .unread .exitedBad "d-ended"))
      s!"an ending nobody was attached to see is news, {mark .unread} {icon .exitedBad}: {rows}"
  let order := rows.map rowName
  expect (order == ["c-rang", "b-printed", "d-ended", "a-alt"])
      s!"a view lists by attention, then by lifecycle, then by name: {order}"
  -- a summary asks a daemon whose end record does not yet say what it saw within a reply window of
  -- its own, which a loaded host can make it miss
  let expected := Linger.Display.Status.summary [.asked, .unread, .unread] ++ "\n"
  let summary ← IO.mkRef ""
  let counted ←
    await s!"ls --summary to print {expected.trimAscii}" do
        let (src, text, _) ← e.cli #["ls", "--summary"]
        summary.set text
        return src == 0 && text == expected
  expect counted s!"the summary counts attention alone: {(← summary.get).trimAscii}"
  let fields := (← e.row "c-rang").filter fun kv => kv.1 == "attention" || kv.1 == "status"
  expect (fields == [("attention", "asked"), ("status", "working")])
      s!"the porcelain gives each column one machine field: {fields}"
  e.killAll #["a-alt", "b-printed", "c-rang", "d-ended"]

/-- A listing of every session sweeps the files of each session no name leads to, holding the
names lock, which it takes at one attempt, and gives each session whose entry went and whose records
are there its name back (`records_named`), writing its entry and its name record and telling it, a
line on standard error (`Recovery.relinked`), only where it took the lock: a fresh ID that no entry
leads to and none of whose records is there loses every file, its sockets too; one whose end record
is there keeps every file, its sockets, its log and its lock files too, and takes the digits of its
ID as its name, whether another process holds its lock, a command waits for its report or neither;
a key whose name an entry has taken keeps its files too and takes the next free name, `older-2`;
the session an entry leads to gets the name record of the entry's name; a key no entry has as its
name and a file of no session keep theirs, and the listing tells none of them. Each session's files
are as linger names them, made by hand. -/
def sweeps (e : Env) : IO Unit := do
  let orphan := ".00000000000000f1"
  let stray := ".00000000000000f2"
  let entered := ".00000000000000a2"
  let locked := ".00000000000000e1"
  let waited := ".00000000000000d1"
  let entry := s!"names/{Linger.Session.names.entryFile "older"}"
  let gone :=
    [s!"{stray}.sock", s!"{stray}.keys", s!"{stray}.notify", s!"logs/{stray}.log",
      s!"logs/{stray}.start-1-2", s!"logs/{stray}.start-1-2.wait", s!".locks/{stray}.lock"]
  let kept :=
    [entry, s!"{entered}.end", "kept.end", "a b.ckpt", "a b.sock", "logs/notes.txt", "logs/--.log",
      s!"{locked}.end", s!".locks/{locked}.lock", s!"{waited}.end", s!"logs/{waited}.start-3-4",
      s!"logs/{waited}.start-3-4.wait", s!"{orphan}.end", s!"{orphan}.sock", s!"{orphan}.keys",
      s!"{orphan}.notify", s!"logs/{orphan}.log", s!".locks/{orphan}.lock", "older.end",
      "logs/older.log"]
  -- the re-links, by the name each gives and its session's ID, in the order a listing makes them:
  -- a key's first, then the fresh IDs', each in order
  let relinks :=
    [("older-2", "older"), ("00000000000000d1", waited), ("00000000000000e1", locked),
      ("00000000000000f1", orphan)]
  let told :=
    String.join
      (relinks.map fun (name, id) =>
        Linger.App.cli.render { text := Linger.App.Recovery.relinked name id e.dir })
  let written :=
    relinks.flatMap
        (fun (name, id) =>
          [(s!"names/{Linger.Session.names.entryFile name}", Linger.Session.names.entryBytes id),
            (s!"{id}.name", Linger.Session.names.recordBytes name)]) ++
      [(s!"{entered}.name", Linger.Session.names.recordBytes "older")]
  for file in gone ++ kept do
    let path := System.FilePath.mk s!"{e.dir}/{file}"
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile path
        (if file == entry then ByteArray.mk (Linger.Session.names.entryBytes entered).toArray
        else ByteArray.empty)
  let present := fun (files : List String) =>
    files.filterM fun file => System.FilePath.pathExists s!"{e.dir}/{file}"
  let bytesOf := fun (file : String) => do
    try
      return some (← IO.FS.readBinFile s!"{e.dir}/{file}").data.toList
    catch _ =>
      return none
  let hold := fun (file : String) => do
    let fd ← holdLock Linger.Os.Env.fileMode s!"{e.dir}/{file}"
    return if fd < 0 then none else some fd.toUInt64.toUInt32
  let held ← [s!".locks/{locked}.lock", s!"logs/{waited}.start-3-4.wait"].mapM hold
  let namesLock ← hold "names/.lock"
  let (busyRc, _, busyErr) ← e.cli #["ls"]
  let busyLeft ← present (gone ++ kept)
  let busyWritten ← present (written.map (·.1))
  if let some fd := namesLock then
    Os.Shell.unlinkHeld fd s!"{e.dir}/names/.lock"
    closeEverywhere fd
  let (rc, _, err) ← e.cli #["ls"]
  let socketLocks := [s!"{stray}.lock", s!".locks/{stray}.daemon", s!"{orphan}.lock"]
  let left ← present (gone ++ socketLocks)
  let stays ← present kept
  let lost := kept.filter (!stays.contains ·)
  let wrong ← written.filterM fun (file, bytes) => return (← bytesOf file) != some bytes
  for fd in held do
    if let some fd := fd then
      closeEverywhere fd
  for file in gone ++ socketLocks ++ kept ++ written.map (·.1) do
    discard <| (IO.FS.removeFile s!"{e.dir}/{file}").toBaseIO
  expect
      (held.all (·.isSome) && namesLock.isSome && busyRc == 0 && busyErr.isEmpty &&
        busyLeft.length == (gone ++ kept).length &&
        busyWritten.isEmpty)
      s!"a listing that cannot take the names lock removes nothing, writes nothing and tells \
        nothing (rc={busyRc}, {busyLeft.length} of {(gone ++ kept).length} left, written \
        {busyWritten}: {busyErr.trimAscii})"
  expect (rc == 0 && err == told && left.isEmpty && lost.isEmpty && wrong.isEmpty)
      s!"a listing of every session removes every file of each session no name leads to none of \
        whose records is there, and no other, and gives each other its name back, writing its \
        entry and its name record and telling it (rc={rc}: {err.trimAscii}; left {left}, lost \
        {lost}, not written {wrong.map (·.1)})"

/-- A listing of every session prunes the names that lead to no session (`entries_recorded`),
holding the names lock, which it takes at one attempt, and each such session's locks, which it
takes at one attempt each, and says nothing of it: the entry of a session that is not there, as a
start that crashed before its first writes leaves it, goes, and every file of its ID with it; a
name whose locks another process holds, one whose request a command waits for, one whose session
ended and a live session's keep their entries and files. Each name's entry and files are as linger
names them, made by hand, but the live session's, which `start` made. -/
def prunes (e : Env) : IO Unit := do
  let dangling := ".00000000000000c1"
  let claimed := ".00000000000000c2"
  let waited := ".00000000000000c3"
  let ended := ".00000000000000c4"
  let live := "live one"
  let entryOf := fun (name : String) => s!"names/{Linger.Session.names.entryFile name}"
  let entries :=
    [(entryOf "dangling one", dangling), (entryOf "claimed one", claimed),
      (entryOf "waited one", waited), (entryOf "ended one", ended)]
  let gone := [entryOf "dangling one", s!".locks/{dangling}.lock", s!"logs/{dangling}.log"]
  let kept :=
    [entryOf "claimed one", s!".locks/{claimed}.lock", s!"logs/{claimed}.log", entryOf "waited one",
      s!"logs/{waited}.start-5-6", s!"logs/{waited}.start-5-6.wait", entryOf "ended one",
      s!"{ended}.end"]
  for file in gone ++ kept do
    let path := System.FilePath.mk s!"{e.dir}/{file}"
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile path
        (match entries.lookup file with
        | some id => ByteArray.mk (Linger.Session.names.entryBytes id).toArray
        | none => ByteArray.empty)
  let (liveRc, _, _) ← e.cli #["start", live, "/bin/cat"]
  let named := kept ++ [entryOf live]
  let present := fun (files : List String) =>
    files.filterM fun file => System.FilePath.pathExists s!"{e.dir}/{file}"
  let hold := fun (file : String) => do
    let fd ← holdLock Linger.Os.Env.fileMode s!"{e.dir}/{file}"
    return if fd < 0 then none else some fd.toUInt64.toUInt32
  let held ← [s!".locks/{claimed}.lock", s!"logs/{waited}.start-5-6.wait"].mapM hold
  let namesLock ← hold "names/.lock"
  let (busyRc, _, busyErr) ← e.cli #["ls"]
  let busyLeft ← present (gone ++ named)
  if let some fd := namesLock then
    Os.Shell.unlinkHeld fd s!"{e.dir}/names/.lock"
    closeEverywhere fd
  let (rc, out, err) ← e.cli #["ls"]
  let left ← present gone
  let stays ← present named
  let lost := named.filter (!stays.contains ·)
  for fd in held do
    if let some fd := fd then
      closeEverywhere fd
  e.killAll #[live]
  -- the files made, and the lock files the listing's attempts made beside them
  let attempted :=
    [s!"{dangling}.lock", s!"{claimed}.lock", s!"{waited}.lock", s!".locks/{waited}.lock"]
  for file in gone ++ kept ++ attempted do
    discard <| (IO.FS.removeFile s!"{e.dir}/{file}").toBaseIO
  expect
      (held.all (·.isSome) && namesLock.isSome && liveRc == 0 && busyRc == 0 && busyErr.isEmpty &&
        busyLeft.length == (gone ++ named).length)
      s!"a listing that cannot take the names lock prunes no name (rc={busyRc}, \
        {busyLeft.length} of {(gone ++ named).length} left)"
  expect (rc == 0 && err.isEmpty && has out live && left.isEmpty && lost.isEmpty)
      s!"a listing of every session prunes the name of each session that is not there, with every \
        file of its ID, and no other (rc={rc}: {err.trimAscii}; left {left}, lost {lost})"

/-- A listing of every session ends as soon as it showed them, however many ended ones the state
directory keeps: with 200 saved sessions and 200 a person ended, each a fresh ID with the entry, the
name record and the end record linger writes, made by hand, one lists the saved ones and takes less
than it would give a daemon to answer (`Inventory.listingMs`). -/
def keepsMany (e : Env) : IO Unit := do
  let saved := (List.range 200).map fun n => (s!"saved-{n}", s!".{1000000000000000 + n}")
  let ended := (List.range 200).map fun n => (s!"ended-{n}", s!".{2000000000000000 + n}")
  let written := fun (bytes : List UInt8) => ByteArray.mk bytes.toArray
  let kept := fun (record : Linger.Session.Record) (session : String × String) =>
    let (name, id) := session
    [(s!"names/{Linger.Session.names.entryFile name}",
        written (Linger.Session.names.entryBytes id)),
      (s!"{id}.name", written (Linger.Session.names.recordBytes name)),
      (s!"{id}.end", written (Linger.Session.Record.encode record))]
  let screen := Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 20 2, e.dir, [], none⟩
  let files :=
    saved.map (fun (_, id) => (s!"{id}.ckpt", screen)) ++ saved.flatMap (kept (.saved 15)) ++
      ended.flatMap (kept .dismissed)
  IO.FS.createDirAll s!"{e.dir}/names"
  for (file, bytes) in files do
    IO.FS.writeBinFile s!"{e.dir}/{file}" bytes
  let ((rc, out, err), soon) ←
    e.quickly #[] #["ls", "--porcelain"] Linger.Session.Shell.Inventory.listingMs
  let listed := (records out).filterMap fun kv => if kv.1 == "name" then some kv.2 else none
  -- the files made, and the lock files the listing's looks at the saved sessions made beside them
  let locks := saved.flatMap fun (_, id) => [s!"{id}.lock", s!".locks/{id}.lock"]
  for file in files.map (·.1) ++ locks do
    discard <| (IO.FS.removeFile s!"{e.dir}/{file}").toBaseIO
  expect (rc == 0 && err.isEmpty && soon && listed.mergeSort == (saved.map (·.1)).mergeSort)
      s!"a listing that finds {saved.length + ended.length} ended sessions lists the \
        {saved.length} saved ones and ends as soon as it showed them (rc={rc}, {listed.length} \
        listed, within {Linger.Session.Shell.Inventory.listingMs} ms {soon}: {err.trimAscii})"

/-- The overview suite: explicit `linger ls` lists, exits and never reads stdin. -/
def run : IO UInt32 :=
  Env.suite "overview" fun e => do
    -- Without LINGER_DIR or XDG_STATE_HOME, the state is the home's, per host.
    let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
    let (vrc, vout, _) ← e.cliEnv #[("LINGER_DIR", none), ("XDG_STATE_HOME", none)] #["--version"]
    expect (vrc == 0 && has vout s!"state:   {e.home}/.local/state/linger/{host}\n")
        "the state without LINGER_DIR or XDG_STATE_HOME is the home's, namespaced by host"
    -- empty state: the explicit listing says so and exits 0 within the deadline
    let emptyLine := terminalListing .plain none []
    match ← e.cliTimeout #["ls"] with
    | none =>
      expect false "linger ls exits (it hung — a picker?)"
    | some (rc, out, err) =>
      expect (rc == 0 && out.toUTF8 == ByteArray.mk emptyLine.toArray && err.isEmpty)
          "linger ls prints exactly the empty overview and exits"
    -- two live sessions: both names survive in the explicit listing
    e.typeIn "alpha" #["true"]
    e.typeIn "beta" #["true"]
    match ← e.cliTimeout #["ls"] with
    | none =>
      expect false "linger ls exits (it hung — a picker?)"
    | some (rc, out, err) =>
      expect (rc == 0 && has out "alpha" && has out "beta" && err.isEmpty)
          "linger ls lists both live sessions"
    -- the porcelain is what a peer's `-r` parses, so assert that it PARSES as
    -- records rather than that the bytes appear
    let recs := records (← e.out #["ls", "--porcelain"])
    expect
        (recs.any (fun kv => kv.1 == "name" && kv.2 == "alpha") &&
          recs.any (fun kv => kv.1 == "state" && kv.2 == "live"))
        "porcelain carries name/state (the remote-parse contract)"
    e.killAll #["alpha", "beta"]
    -- names as people read them: a number in a name counts by its value, so w2 comes before w10
    for name in ["w10", "w2", "w1"] do
      e.typeIn name #["true"]
    let names :=
      (records (← e.out #["ls", "--porcelain"])).filterMap fun kv =>
        if kv.1 == "name" then some kv.2 else none
    expect (names == ["w1", "w2", "w10"]) s!"ls lists w1, w2 and w10 in natural order: {names}"
    e.killAll #["w1", "w2", "w10"]
    let _ ←
      await "ls to list no session"
          (return (← e.out #["ls"]).toUTF8 == ByteArray.mk emptyLine.toArray)
    -- Invalid filenames are ignored rather than rewritten into selectable aliases.
    -- Control bytes must not reach the terminal, and no resumable row may appear.
    let hostile := "ev\x1b[31mil\tfake.ckpt"
    IO.FS.writeBinFile ((System.FilePath.mk e.dir) / hostile)
        ("LINGER\x01".toUTF8 ++ ByteArray.mk (List.replicate 32 (0 : UInt8)).toArray)
    let out ← e.out #["ls"]
    expect (out.toUTF8 == ByteArray.mk emptyLine.toArray)
        "a hostile checkpoint filename neither injects an escape nor creates an alias"
    IO.FS.removeFile ((System.FilePath.mk e.dir) / hostile)
    sweeps e
    prunes e
    keepsMany e
    present e
    aligned e
    echoes e
    columns e

end Linger.Display.Suites.Overview
