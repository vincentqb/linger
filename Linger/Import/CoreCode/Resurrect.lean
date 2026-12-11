module

public import Linger.Import.CoreSpec
import Linger.Target.CoreCode.Name
import Linger.Display.CoreCode.Status
public import Terminal.CoreCode.Vt
public import Linger.Session.CoreSpec
import Linger.Target.CoreSpec

public section

/-! Pure tmux-resurrect reading, the rows of saved panes and their import.

Pane records supply identity, directory, title and command information. Captured
contents and a command notice seed a checkpoint; commands never become executable arguments.
The caller must preflight every directory it will import before performing effects.
Which panes are listed, what an attach writes and what a kill leaves are decided from linger's
records of the names (`listed`, `adopt`, `dismiss`); the caller reads those records holding the
name's locks.
-/

namespace Linger.Import.Resurrect

/-- Replace terminal controls in display text, preserving its other characters. -/
def diagnostic (message : String) : String :=
  message.map fun c => if 32 ≤ c.toNat && (c.toNat < 127 || 160 ≤ c.toNat) then c else '?'

/-- Session identity and directory, independent of the source line. -/
def common (panes : List Pane) : List (String × String) :=
  panes.map fun pane => (pane.name, pane.dir)

/-- Reserve an identity namespace whose dots survive tmux session naming. -/
def encodeName (name : String) : String :=
  "linger=" ++ name.map (fun c => if c == '.' then '~' else c)

private def projectName (session window pane : String) : Option String :=
  if session.startsWith "linger=" then
    let name := (session.drop 7).toString.map (fun c => if c == '~' then '.' else c)
    if
        window == "0" && pane == "0" && Linger.Target.Name.sanitize name == name &&
          encodeName name == session then
      some name
    else none
  else some (session ++ "-w" ++ window ++ "-p" ++ pane)

/-- Parse one tab-split row, retaining title and command information as data. -/
private def parseRow (home : String) (line : Nat) (fields : List String) :
    Except String (Option Pane) :=
  if fields.head? != some "pane" then .ok none
  else
    match fields with
    | [_, session, window, _, _, pane, title, cwd, _, command, savedCommand] =>
      if
          session.isEmpty || window.isEmpty || pane.isEmpty || !cwd.startsWith ":" ||
            !savedCommand.startsWith ":" then
        .error s!"malformed pane record at line {line}"
      else
        match projectName session window pane with
        | none => .error s!"malformed native session at line {line}: {session}"
        | some name =>
          let decoded := (cwd.drop 1).toString.replace "\\ " " "
          let dir :=
            if decoded == "~" then home
            else if decoded.startsWith "~/" then home ++ (decoded.drop 1).toString else decoded
          if dir.contains '\x00' || savedCommand.contains '\x00' then
            .error s!"malformed pane record at line {line}"
          else
            if Linger.Target.Name.sanitize name != name then
              .error s!"projected session is not a valid linger name at line {line}: {name}"
            else
              .ok
                (some
                  { name, dir, line,
                    details :=
                      { session, window, index := pane, title, command,
                        savedCommand := (savedCommand.drop 1).toString } })
    | _ => .error s!"malformed pane record at line {line}"

/-- Validate left to right so a duplicate reports its second occurrence. -/
private def parseRows (home : String) (line : Nat) (seen : List String) (rows : List String) :
    Except String (List Pane) :=
  match rows with
  | [] => .ok []
  | row :: rows =>
    match parseRow home line (row.splitOn "\t") with
    | .error error => .error error
    | .ok none => parseRows home (line + 1) seen rows
    | .ok (some pane) =>
      if seen.contains pane.name then
        .error s!"duplicate projected session at line {line}: {pane.name}"
      else (parseRows home (line + 1) (pane.name :: seen) rows).map (pane :: ·)

/-- All rows must validate, and at least one pane must be present. -/
def parseSave (home content : String) : Except String (List Pane) :=
  match parseRows home 1 [] (content.splitOn "\n") with
  | .error error => .error error
  | .ok [] => .error "no pane records in save"
  | .ok (pane :: panes) => .ok (pane :: panes)

/-- Leaf dimensions from the ordinary tmux layout grammar, in layout order.
Container nodes have no numeric pane ID; their first child begins with a size. -/
private def layoutLeaves : List String → List (Nat × Nat)
  | [] => []
  | size :: rest =>
    let later := layoutLeaves rest
    match size.splitOn "x", rest with
    | [cols, rows], x :: y :: id :: _ =>
      match cols.toNat?, rows.toNat?, x.toNat?, y.toNat?, id.toNat? with
      | some cols, some rows, some _, some _, some _ => (cols, rows) :: later
      | _, _, _, _, _ => later
    | _, _ => later

/-- Read tmux's leaf sizes without interpreting its layout checksum or pane IDs. -/
private def layoutSizes (layout : String) : List (Nat × Nat) :=
  layoutLeaves
    ((layout.map fun c => if ['{', '}', '[', ']'].contains c then ',' else c).splitOn ",")

/-- Enrich a pane from its window record. Numeric pane indices enumerate tmux's
layout leaves; unsupported layouts or a mismatched leaf count use 80×24. -/
def preparePane (content : String) (panes : List Pane) (pane : Pane) : Pane :=
  let record :=
    ((content.splitOn "\n").map (·.splitOn "\t")).find? fun fields =>
      fields[0]? == some "window" && fields[1]? == some pane.details.session &&
        fields[2]? == some pane.details.window
  let fields := record.getD []
  let sizes := layoutSizes (fields[6]?.getD "")
  let siblings :=
    (panes.filter fun p =>
        p.details.session == pane.details.session &&
          p.details.window == pane.details.window).toArray
  let ordered :=
    siblings.qsort (fun a b => a.details.index.toNat?.getD 0 < b.details.index.toNat?.getD 0)
  let rank := ordered.toList.findIdx? (fun p => p.name == pane.name)
  let size :=
    if sizes.length == siblings.size && siblings.all (·.details.index.toNat?.isSome) then
      rank.bind (sizes[·]?)
    else none
  { pane with
    details :=
      { pane.details with
        windowTitle := ((fields[3]?.getD "").dropPrefix ":").toString,
        cols := size.map Prod.fst |>.getD 80, rows := size.map Prod.snd |>.getD 24 } }

/-- The exact archive member for a validated source identity, the pane's session, window and
index, which still project to a canonical identity, whatever name the pane took from its window
(`named`). No path rewriting. -/
def contentMember (pane : Pane) : Option String :=
  match projectName pane.details.session pane.details.window pane.details.index with
  | some identity =>
    if Linger.Target.Name.sanitize identity == identity then
      some
        s!"./pane_contents/pane-{pane.details.session}:{pane.details.window}.{pane.details.index}"
    else none
  | none => none

/-- The name a pane would take from its window: the window's name, as a key
(`Name.sanitize`), so that the pane's files are keyed by it as every import's are; or the name its
record projects, for a window with no name and for a pane of a save linger wrote, whose names are
linger's own. -/
def windowName (pane : Pane) : String :=
  if pane.details.session.startsWith "linger=" || pane.details.windowTitle.isEmpty then pane.name
  else Linger.Target.Name.sanitize pane.details.windowTitle

/-- `base` with the suffix `-n`, cut so that it stays a key of at most `Name.maxLen`
characters. -/
def suffixed (base : String) (n : Nat) : String :=
  let suffix := s!"-{n}"
  String.ofList (base.toList.take (Linger.Target.Name.maxLen - suffix.length)) ++ suffix

/-- `base` when `taken` does not hold it, else `base-2`, `base-3` and so on, the first that
`taken` does not hold: one of the first `taken.length + 1` is free. -/
def unique (taken : List String) (base : String) : String :=
  if !taken.contains base then base
  else
    ((List.range (taken.length + 1)).map (suffixed base <| · + 2)).find? (!taken.contains ·) |>.getD
      base

/-- The panes of a save, each named from its window (`windowName`), in the save's order, a name
that an earlier pane took made unique with a natural-order suffix, `-2`, `-3` (`unique`). -/
def named (panes : List Pane) : List Pane :=
  (panes.foldl
      (fun (acc : List Pane × List String) pane =>
        let name := unique acc.2 (windowName pane)
        (acc.1 ++ [{ pane with name }], acc.2 ++ [name]))
      ([], [])).1

/-- Maximum retained capture bytes per pane; oversize input is refused at the `IO` boundary. -/
def captureLimit : Nat := 8 * 1024 * 1024

/-- Turn captured lines into terminal input. The archive's final newline is framing;
other newlines start at column zero. The pure adapter also bounds its input. -/
def captureBytes (contents : String) : List UInt8 :=
  let bytes := contents.toUTF8.toList.take captureLimit
  let bytes := if bytes.getLast? == some 10 then bytes.dropLast else bytes
  bytes.flatMap fun b => if b == 10 then [13, 10] else [b]

/-- Append the saved foreground command as printable output above a fresh prompt.
Reset the pen, character set and wrapping before the notice; absent commands add nothing. -/
private def commandNotice (details : Details) : String :=
  let command := if details.savedCommand.isEmpty then details.command else details.savedCommand
  if command.isEmpty then ""
  else "\x1b[0m\x1b(B\x0f\x1b[?7h\r\nSaved foreground command: " ++ diagnostic command ++ "\r\n"

/-- The provenance fields that record the pane: its source identity, title and exact commands, and whether
its contents were captured. -/
def paneLabels (pane : Pane) (contents : Option String) : List (String × String) :=
  [("tmux.session", pane.details.session), ("tmux.window", pane.details.window),
    ("tmux.pane", pane.details.index), ("tmux.title", pane.details.title),
    ("tmux.command", pane.details.command), ("tmux.saved-command", pane.details.savedCommand),
    ("tmux.window-title", pane.details.windowTitle),
    ("tmux.capture", if contents.isSome then "saved" else "none")]

/-- Seed screen and scrollback through the terminal's public parser, and retain
exact commands and source identity in provenance fields, with the description the import gives them, the
window's name (`Checkpoint.importDescription`), which an older import's record also reads with.
Quiesce captured controls before appending the informational command notice. -/
def checkpoint (pane : Pane) (contents : Option String) :
    Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt :=
  {
    vt :=
      (((Terminal.Vt.Vt.init pane.details.cols pane.details.rows).feed
              (captureBytes (contents.getD ""))).quiesce.feed
          (commandNotice pane.details).toUTF8.toList).quiesce,
    cwd := pane.dir,
    fields :=
      paneLabels pane contents ++
        Linger.Session.Checkpoint.importDescription (paneLabels pane contents) }

/-- The value `source` takes in a row of a saved tmux pane, which marks it a row of a source
linger only reads. -/
def sourceName : String := "tmux"

/-- The listing row of a saved tmux pane no record names, as `ls` and the chooser list it: its
name, the status `~` and the state of a saved session, since an attach resumes it, the `source`
that marks it, the description an import gives it (`Checkpoint.importDescription`), its
directory and the provenance fields an import records but whether its contents were captured,
which only an import reads. Every value is printable (`diagnostic`), so no value ends a field of
the porcelain. -/
def sourceRow (pane : Pane) : List (String × String) :=
  let labels := (paneLabels pane none).filter (·.1 != "tmux.capture")
  [("name", pane.name), ("state", "resumable"), ("status", Linger.Display.Status.name .resumable),
      ("source", sourceName)] ++
    ((Linger.Session.Checkpoint.importDescription labels ++ [("directory", pane.dir)] ++ labels).map
      fun (key, value) => (key, diagnostic value))

/-- The panes of a save that `ls` and the chooser list: those no record of linger's names, in
the save's order (`listed_unrecorded`). -/
def listed (records : Linger.Session.Records) (panes : List Pane) : List Pane :=
  panes.filter fun pane => !records.holds pane.name

/-- What an attach or a resume of a saved pane writes: the checkpoint an import gives the pane
(`checkpoint`) when no record names it, and nothing otherwise, so it never replaces a record
(`adopt_exclusive`). -/
def adopt (records : Linger.Session.Records) (pane : Pane) (contents : Option String) :
    Option (Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt) :=
  if records.holds pane.name then none else some (checkpoint pane contents)

/-- The end record a kill of a saved pane leaves its name: that the pane was dismissed, and
nothing ended, since linger never ran it, so `wait` answers that no session has the name, as it
did before the kill (`answers_true`). -/
def dismissal : Linger.Session.Record := .dismissed

/-- The records a kill of the saved pane `name` leaves: an end record for the name, and nothing
else (`dismiss_hides`). -/
def dismiss (records : Linger.Session.Records) (name : String) : Linger.Session.Records :=
  { records with endings := name :: records.endings }

/-- Literal absolute directories that survive save/restore field handling. -/
private def representableDir (dir : String) : Bool :=
  dir.startsWith "/" && !dir.endsWith " " && !dir.contains "  " &&
    !dir.toList.any (fun c => ['\\', '\x00', '\t', '\n', '\r', '*', '?', '[', '#'].contains c)

/-- Generate one window and pane per native session. Reparse the actual text
before returning it; a NUL home also excludes any dependence on home expansion. -/
def renderSave (fields : List (String × String)) : Except String String :=
  match fields.find? (fun field => !representableDir field.2) with
  | some (_, dir) => .error s!"unrepresentable cwd in tmux save: {dir}"
  | none =>
    let content :=
      String.join
          (fields.map fun (name, dir) =>
            let session := encodeName name
            s!"pane\t{session}\t0\t1\t:*\t0\t{name}\t:{dir}\t1\tsh\t:\n" ++
              s!"window\t{session}\t0\t:{name}\t1\t:*\teven-horizontal\toff\n") ++
        match fields.head? with
        | none => ""
        | some (name, _) => s!"state\t{encodeName name}\t{encodeName name}\n"
    match parseSave "\x00" content with
    | .error error => .error error
    | .ok panes =>
      if common panes == fields then .ok content
      else .error "generated tmux save changed session identity or cwd"

/-- How long `ls --resurrect` waits for each live session's daemon to say where its program runs,
all of them at once: the hang bound, past which it takes a silent daemon as hung and refuses the
export, which would otherwise give that session's start directory. -/
@[expose]
def exportMs : Nat := Os.hangMs

/-- How long each command the import runs may take, the query of a running tmux server and each
read of a pane's capture archive: the hang bound, past which the import retires the command and
says that it timed out. -/
@[expose]
def commandMs : Nat := Os.hangMs

end Linger.Import.Resurrect

namespace Linger.Import

/-- linger's import, the bundle `answers_true`, `bounded`, `patient`, `listing_exact`, `one_owner`
and `resume_restores` state: each field is the function of its name above, which the pure code
calls by that name and the `WorldCode` modules through the bundle. -/
def impl : Importer Terminal.Vt.Vt where
  listed := Resurrect.listed
  adopt := Resurrect.adopt
  dismiss := Resurrect.dismiss
  dismissal := Resurrect.dismissal
  captureLimit := Resurrect.captureLimit
  captureBytes := Resurrect.captureBytes
  checkpoint := Resurrect.checkpoint
  exportMs := Resurrect.exportMs
  commandMs := Resurrect.commandMs

end Linger.Import
