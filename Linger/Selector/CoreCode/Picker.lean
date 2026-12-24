module

import Input.CoreCode
public import Linger.Selector.CoreSpec
import Fuzzy.CoreCode
import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec
import Linger.Target.CoreCode.Remote
import Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
import Linger.Display.CoreCode.View
import ExactJSON.Codec
import ExactJSON.Solution.Read
import ExactJSON.Solution.Framing
public import Linger.Selector.CoreCode.Fetch

public section

/-! Pure selection over validated listing snapshots.

Matching folds ASCII capitals with `Char.toLower`; it performs neither Unicode
case folding nor normalization. Results retain listing order and original target
strings. A separate labelled row offers creation of the exact valid query,
or the default session name when the query is empty.
-/

namespace Linger.Selector.Picker

/-- Whether the query is a subsequence of the target after ASCII lowercase folding:
exactly the targets `Fuzzy.align` can align (`align_isSome_iff_matches`). -/
private def «matches» (query target : String) : Bool :=
  (query.toList.map Char.toLower).isSublist (target.toList.map Char.toLower)

/-- **A listing as rows**: its JSON Lines read as records (`ExactJSON.ByteReader.lines` of
`ExactJSON.Value.reader`'s `decode`), each line any JSON text nested at most `Listing.depth` deep,
as the lines `ls --porcelain` writes are, and the last one ended, each record's fields as a row
holds them (`Record.fields`). A diagnostic names no text of the listing. -/
def listingRows (text : String) : Except String (List (List (String × String))) :=
  match
    ((ExactJSON.Value.reader Linger.Display.Listing.depth).decode.lines.run text.toUTF8 :
          Array
            (Except (ExactJSON.FrameError ExactJSON.DecodeError)
              Linger.Display.Listing.Record)).mapM
      id with
  | .ok records => .ok (records.toList.map Linger.Display.Listing.Record.fields)
  | .error _ => .error "a listing that is not the JSON Lines of session records"

/-- The targets of records, in order: each record's name, which must be a valid target no record
before it has; a record without a name is no target. -/
def targets (seen : List String) : List (List (String × String)) → Except String (List String)
  | [] => .ok []
  | record :: rest =>
    match record.lookup "name" with
    | none => targets seen rest
    | some target =>
      if !Linger.Target.Remote.targetValid target then .error "invalid session target in listing"
      else
        if seen.contains target then .error "duplicate session target in listing"
        else (targets (target :: seen) rest).map (target :: ·)

/-- **The chooser's reading of a listing**: its records as rows (`listingRows`), and the targets
their names, validated before any is published. -/
def parseSnapshot (text : String) : Except String Snapshot := do
  let records ← listingRows text
  let candidates ← targets [] records
  pure { candidates, records }

/-- The columns of a view of the snapshot's rows (`Listing.layoutOf`). -/
def Snapshot.laidOut (snapshot : Snapshot) : Linger.Display.Listing.Layout :=
  Linger.Display.Listing.layoutOf (snapshot.candidates.map (rowOf snapshot))

/-- The snapshot with its columns fixed: `kept`'s, the name column grown to fit its names, since
a name is never cut, or, with none kept, its own rows' (`laidOut`). -/
def Snapshot.keepColumns (snapshot : Snapshot) (kept : Option Linger.Display.Listing.Layout) :
    Snapshot :=
  { snapshot with
    layout :=
      some
        (match kept with
        | some layout => { layout with nameCol := max layout.nameCol snapshot.laidOut.nameCol }
        | none => snapshot.laidOut) }

/-- Each target's description: the field `description` of its row. -/
def Snapshot.descriptions (snapshot : Snapshot) : List (String × String) :=
  snapshot.candidates.filterMap fun target =>
    ((rowOf snapshot target).lookup "description").map (target, ·)

/-- The snapshot whose rows show a foreground directory under `home` with `~`, as `ls` shows
it. -/
def Snapshot.atHome (home : String) (snapshot : Snapshot) : Snapshot :=
  { snapshot with
    records :=
      snapshot.records.map fun record =>
        record.map fun (key, value) =>
          if key == "fgdir" then (key, Linger.Display.Listing.tilde home value) else (key, value) }

/-- Whether a record is a remote host's: a row named `name@host`. -/
private def remoteRecord (record : List (String × String)) : Bool :=
  (record.lookup "name").any remoteTarget

/-- Local rows from `latest` and remote rows from `full`, the latest listing that
queried remote hosts, so a local-only listing refreshes local rows without
discarding remote ones. Local rows come first, as `ls -r` lists them. -/
def Snapshot.withRemote (latest full : Snapshot) : Snapshot where
  candidates := latest.candidates.filter (!remoteTarget ·) ++ full.candidates.filter remoteTarget
  records := latest.records.filter (!remoteRecord ·) ++ full.records.filter remoteRecord

/-- **What a later listing shows**: `incoming`, but the record of each live target (`state`
`live`) whose status, as `status` says, is that its daemon gave no answer (`unknown`) and that
`previous`, the snapshot shown before, listed is `previous`'s row of it, so that a late daemon's
row shows what it last answered and keeps its place in a sort; every other record is as listed,
among them a saved session's and one that names no state (`views_stable`). -/
def hold (previous incoming : Snapshot) (status : String → Linger.Display.Status.Status) :
    Snapshot :=
  { incoming with
    records :=
      incoming.records.map fun record =>
        (record.lookup "name").elim record fun target =>
          if
              record.lookup "state" = some "live" ∧
                (status target).state = .unknown ∧ target ∈ previous.candidates then
            rowOf previous target
          else record }

/-- Whether the query finds a target: it matches the target, or the target's description. -/
private def found (descriptions : List (String × String)) (query target : String) : Bool :=
  Linger.Selector.Picker.matches query target ||
    Linger.Selector.Picker.matches query ((descriptions.lookup target).getD "")

/-- The candidates the query finds, by name or description, in listing order. -/
private def visible (candidates : List String) (query : String)
    (descriptions : List (String × String) := []) : List String :=
  candidates.filter (found descriptions query)

/-- Existing rows use the listing's entire presentation. Creation keeps its
explicit label and exact target, and has no invented session status. -/
private def presentation (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout) :
    Item → List Linger.Display.Listing.RowPiece
  | .existing target => Linger.Display.Listing.rowPieces layout (rowOf snapshot target)
  | .create target => [{ text := s!"+ Create {target}".toList }]

/-- A displayed scalar keeps its shared row style independently of query emphasis. -/
structure HighlightedChar where
  /-- One displayed Unicode scalar. -/
  char : Char
  /-- The SGR parameters of the badge style it carries; none outside the badges. -/
  style : Option (List Nat)
  /-- Whether it receives query emphasis. -/
  matched : Bool
  deriving BEq, Repr

private def markPiece (marks : Array Bool) (piece : Linger.Display.Listing.RowPiece) :
    List HighlightedChar :=
  piece.text.zipIdx.map fun (char, index) =>
    { char, style := piece.style,
      matched :=
        match piece.nameSpan with
        | none => false
        | some (start, count) =>
          index ≥ start && index - start < count && marks[index - start]?.getD false }

/-- Align only existing names. The shared presentation supplies the name span;
every character and status survives, including on the unmarked creation row. -/
def highlightedPresentation (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (item : Item) : List HighlightedChar :=
  let marks : List Bool :=
    match item with
    | .existing target => ((Fuzzy.align query target).map (·.marks)).getD []
    | .create _ => []
  (presentation snapshot layout item).flatMap (markPiece marks.toArray)

/-- Each character of `chars` emphasized where it or a character after it that joins its glyph is
matched, of whether each character begins a glyph of its own (`begins`): a backward pass that
visits every scalar once. -/
def carryBack : List HighlightedChar → List Bool → List HighlightedChar
  | [], _ => []
  | char :: chars, begins =>
    let tail := carryBack chars begins.tail
    { char with
        matched :=
          char.matched || !begins.tail.headD true && tail.head?.any fun next => next.matched } ::
      tail

/-- A character that joins a glyph as the terminal's reference types the row's text after a blank
(`Terminal.Vt.Ref.Typing.begins`), a mark or a flag's second regional indicator, draws in the
glyph's cell and shares its pen. Carry its match back over the glyph before printing. -/
def emphasizeCells (chars : List HighlightedChar) : List HighlightedChar :=
  carryBack chars (Terminal.Vt.Ref.Typing.start.begins (chars.map (·.char)))

/-- Existing matches come first. Creation, when enabled, is explicit and never
rewrites the query. Saved catalogs disable it entirely. -/
def items (candidates : List String) (query : String) (allowCreate : Bool := true)
    (descriptions : List (String × String) := []) : List Item :=
  let target := if query.isEmpty then Linger.Target.Name.defaultName else query
  (visible candidates query descriptions).map Item.existing ++
    if allowCreate && Linger.Target.Remote.targetValid target && !candidates.contains target then
      [.create target]
    else []

/-- A zero cursor represents an empty result; otherwise it indexes a selectable row. -/
def State.Valid (s : State) : Prop :=
  s.cursor ≤ (items s.candidates s.query s.allowCreate s.descriptions).length - 1 ∧
    s.query.length ≤ maxQueryLength

/-- A state over these candidates with an empty query and the cursor on the first row. -/
def init (candidates : List String) (allowCreate : Bool := true) : State :=
  { candidates, allowCreate }

/-- The row under the cursor, or none when the cursor indexes no row. -/
def selected (s : State) : Option Item :=
  (items s.candidates s.query s.allowCreate s.descriptions)[s.cursor]?

/-- Keep the selected target across snapshots, even when its creation row becomes
an existing session. A vanished target leaves the cursor clamped in place. -/
def refresh (s : State) (candidates : List String)
    (descriptions : List (String × String) := s.descriptions) : State :=
  let choices := items candidates s.query s.allowCreate descriptions
  let target := (selected s).map Item.target
  let cursor :=
    (choices.findIdx? (fun item => some item.target == target)).getD
      (min s.cursor (choices.length - 1))
  { s with
    candidates, descriptions, cursor }

/-- The rows a view shows after it showed `shown` and a listing gave `ordered`: each row of `shown`
that `ordered` still lists, where `shown` had it, so a vanished row closes up, then each row of
`ordered` that `shown` did not have, in `ordered`'s order. -/
def arrange (shown ordered : List String) : List String :=
  shown.filter (ordered.contains ·) ++ ordered.filter (!shown.contains ·)

/-- The state after a listing that gives the targets `ordered`, as a view sorts them
(`View.sort`): in that order when `resort` asks for it, as when the visit opens and on the refresh
key, and otherwise the rows already shown where they are, with new rows last (`arrange`), so the
view moves only when the person moves it. The highlight follows its target (`refresh`). -/
def relist (s : State) (resort : Bool) (ordered : List String)
    (descriptions : List (String × String)) : State :=
  refresh s (if resort then ordered else arrange s.candidates ordered) descriptions

/-- The state a visit enters with, from `s`, the state it had while its first listing ran, once
that listing gives the targets `ordered`, as a view sorts them: the rows the view it returns from
showed, `shown`, where they were, with new rows last (`arrange`), and the cursor on `focus`, the
session it returns from or the one it was opened inside, while the query is empty and the listing
still has it; otherwise on the first row. Returning is the inverse of leaving. -/
def enter (s : State) (shown : List String) (focus : Option String) (ordered : List String)
    (descriptions : List (String × String)) : State :=
  let candidates := arrange shown ordered
  { s with
    candidates, descriptions,
    cursor :=
      match focus with
      | some target =>
        if s.query.isEmpty && candidates.contains target then candidates.idxOf target else 0
      | none => 0 }

/-- Editing resets the cursor. Up and down move around the rows as a cycle, as fzf's do with
`--cycle`: up from the first row selects the last, the creation row when there is one, and down
from the last selects the first; with no row they change nothing. First and last go to either end,
and acceptance acts on the selected row. No selectable row stays editable. Ctrl-D's
`deleteCharEof` ends the visit on an empty query and otherwise leaves the state as it is: the
cursor sits after the query, with no character under it. A refresh leaves the state as it is: what
it fetches and repaints is the executor's (`fetch`). Effects remain the caller's job. -/
def step (s : State) (key : Linger.Selector.Key) : Outcome :=
  match key with
  | .text char =>
    if Input.printable char && s.query.length < maxQueryLength then
      .stay
        { s with
          query := s.query.push char, cursor := 0 }
    else .stay s
  | .backspace =>
    .stay
      { s with
        query := String.ofList s.query.toList.dropLast, cursor := 0 }
  | .clear =>
    .stay
      { s with
        query := "", cursor := 0 }
  | .up =>
    let count := (items s.candidates s.query s.allowCreate s.descriptions).length
    .stay (if count = 0 then s else { s with cursor := (s.cursor + count - 1) % count })
  | .down =>
    let count := (items s.candidates s.query s.allowCreate s.descriptions).length
    .stay (if count = 0 then s else { s with cursor := (s.cursor + 1) % count })
  | .first => .stay { s with cursor := 0 }
  | .last =>
    .stay { s with cursor := (items s.candidates s.query s.allowCreate s.descriptions).length - 1 }
  | .accept =>
    match selected s with
    | some (.existing target) => .attach target
    | some (.create target) => .create target
    | none => .stay s
  | .cancel => .cancel
  | .deleteCharEof => if s.query.isEmpty then .cancel else .stay s
  | .refresh => .stay s

/-- How many listed rows the query matches: what the query line shows beside it. -/
def matchCount (s : State) : Nat := (visible s.candidates s.query s.descriptions).length

/-- What a picker shows, as lines of text pieces with their styles, for a terminal `rows` tall
(a style is the parameters of the SGR sequences that select it, in order):
the header, which counts every listed row and, with `statusOf`, those that ask for someone
(`View.headerParts`), then says how old the remote rows are (`ageParts`); the query, with how
many rows it matches; the rows around the cursor; a line that sums up the matching rows the window
leaves out (`View.hidden`); and the keys. It never has more lines than the terminal
(`frameLines_length`). -/
def frameLines (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (rows : Nat) : List (List (String × List (List Nat))) :=
  let height := max 1 rows
  let choices := items state.candidates state.query state.allowCreate state.descriptions
  let layout := snapshot.layout.getD (snapshot.laidOut)
  let labels := if savedTmux then ["tmux save"] else if state.allowCreate then [] else ["read-only"]
  let title : List (List (String × List (List Nat))) :=
    if height ≥ 7 then
      -- the counts once there is a listing to count
      let header :=
        "  " ++
          String.intercalate " · "
            (if loaded then
              Linger.Display.View.headerParts labels (snapshot.candidates.map statusOf) ++
                ageParts snapshot remoteAge
            else "linger" :: labels)
      let globals := snapshot.records.takeWhile fun record => (record.lookup "name").isNone
      let metadata : List String :=
        if savedTmux then
          (globals.flatMap fun record =>
                record.filterMap fun field =>
                  match field with
                  | ("source", value) => some s!"  source  {value}"
                  | ("saved", value) => some s!"  saved   {value}"
                  | _ => none).take
            (height - 7)
        else []
      [[(header, [])]] ++ metadata.map (fun text => [(text, [[2]])]) ++ [[]]
    else []
  let query : List (List (String × List (List Nat))) :=
    if height > 1 then
      let placeholder :=
        if savedTmux then "Find a saved pane"
        else if state.allowCreate then "Find or create a session" else "Find a session"
      let line :=
        if state.query.isEmpty then [("  › ", []), (placeholder, [[2]])]
        else [("  › ", []), (state.query, []), (s!" {matchCount state}", [[2]])]
      [line] ++ if height ≥ 6 then [[]] else []
    else []
  let footerRows := if height ≥ 6 then 2 else if height > 2 then 1 else 0
  let slots := max 1 (height - (title.length + query.length) - footerRows)
  let body : List (List (String × List (List Nat))) :=
    if !loaded then
      [[(if savedTmux then "  Loading saved panes…" else "  Loading sessions…", [[2]])]]
    else
      if choices.isEmpty then
        [[(if savedTmux then "  No matching saved panes"
              else if state.allowCreate then "  No valid target" else "  No matching sessions",
              [[2]])]]
      else
        -- the matching rows a window this short leaves out are summed up on its last line
        let summarize := slots ≥ 2 && choices.length > slots
        let shown := if summarize then slots - 1 else slots
        let start := state.cursor + 1 - shown
        let window :=
          ((choices.drop start).take shown).zipIdx start |>.map fun (item, index) =>
            let chosen := index == state.cursor
            let selection := if chosen then [[7]] else []
            (if chosen then "  ▸ " else "    ", selection) ::
              (emphasizeCells (highlightedPresentation snapshot layout state.query item)).map
                fun char =>
                (String.singleton char.char,
                  selection ++ (paint.keep char.style).toList ++ if char.matched then [[4]] else [])
        let left :=
          (choices.take start ++ choices.drop (start + shown)).filterMap fun item =>
            match item with
            | .existing target => some target
            | .create _ => none
        let (count, named) := Linger.Display.View.hidden left
        let summary :=
          s!"    … {count} more" ++
            if named.isEmpty then ""
            else ": " ++ String.intercalate " · " (named.map fun (key, n) => s!"{key} {n}")
        window ++ if summarize && !left.isEmpty then [[(summary, [[2]])]] else []
  let footer : List (List (String × List (List Nat))) :=
    if height > 2 then
      let action :=
        if !loaded then "  Type to search"
        else
          match selected state with
          | some (.existing _) =>
            if savedTmux then "  ↵ import / attach"
            else if state.allowCreate then "  ↵ attach" else "  ↵ view"
          | some (.create _) => "  ↵ create"
          | none => if state.allowCreate then "  Type a valid name" else "  Type to search"
      (if height ≥ 6 then [[]] else []) ++
        [[(s!"{action}  ·  ↑↓ move  ·  {if savedTmux then "" else "^L refresh  ·  "}esc / ^C quit",
              [[2]])]]
    else []
  (title ++ query ++ body ++ footer).take height

/-- A character as a frame shows it: itself when a terminal prints it and it is no bidirectional
control, which would reorder what a terminal shows after it, `?` otherwise. -/
private def frameChar (raw : Char) : Char :=
  if Input.printable raw && !Linger.Target.Name.bidiControl raw then raw else '?'

/-- The pen a style puts in effect after a reset: its SGR parameters, in order, as the spec's
`penOf` applies them, as a terminal does. -/
private def stylePen (style : List (List Nat)) : Terminal.Vt.Pen := penOf style.flatten

/-- The cells of a frame line's characters, each in its pen, added to `cells`, which holds the
cells so far, last first. Each character shows as `frameChar` shows it: a cell of its own when it
takes a column, and a mark of the cell before it when it takes none, dropped when no cell is
before it. -/
private def styledCells :
    List Terminal.Vt.Cell → List (Char × Terminal.Vt.Pen) → List Terminal.Vt.Cell
  | cells, [] => cells
  | cells, (raw, pen) :: rest =>
    if Terminal.Vt.charWidth (frameChar raw) == 0 then
      match cells with
      | last :: before =>
        styledCells ({ last with marks := last.marks ++ [frameChar raw] } :: before) rest
      | [] => styledCells [] rest
    else styledCells ({ base := frameChar raw, pen } :: cells) rest

/-- One frame line as the row of cells it shows on a terminal `cols` wide: the glyphs of its
characters' cells, as many as fit within `cols - 1` columns, laid out as the emulator's reference
lays glyphs out (`Terminal.Vt.Ref.placeFrom`), so that the final column stays blank, then blanks
to the width. -/
private def styledRow (cols : Nat) (line : List (String × List (List Nat))) : Terminal.Vt.Row :=
  let cells :=
    Terminal.Vt.Ref.placeFrom (cols - 1) 0
      (Terminal.Vt.Ref.glyphsOf
        (styledCells []
            (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2))).reverse)
  (cells ++ List.replicate (cols - cells.length) ({} : Terminal.Vt.Cell)).toArray

/-- What a frame shows on a terminal `cols` wide and `rows` tall: the row of each line of
`frameLines`, then blank rows, one row for each of the terminal's (at least one). -/
private def picture (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) : List Terminal.Vt.Row :=
  let lines := frameLines state snapshot statusOf loaded paint savedTmux remoteAge rows
  (lines ++ List.replicate (max 1 rows - lines.length) []).map (styledRow cols)

/-- Each row's paint, from the pen the row before it left in effect, as a full repaint
threads them. -/
private def threadRows : List Terminal.Vt.Row → Terminal.Vt.Pen → List (List UInt8)
  | [], _ => []
  | row :: rest, pen =>
    (Terminal.Render.rowAnsi row pen).1 :: threadRows rest (Terminal.Render.rowAnsi row pen).2

/-- Each row of a frame as its own paint: the pen reset, then every cell of the row, from the
first column to the last, so a row painted over another leaves nothing of it. -/
def frameRows (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) : List (List UInt8) :=
  (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map fun row =>
    Terminal.Render.csiNum 0 0x6D ++ (Terminal.Render.rowAnsi row {}).1

/-- The picker frame's terminal bytes, which paint every cell of the screen: reset the pen, home
the cursor, then each row of the frame, separated by CR LF. Each line keeps the final column
blank, so neither a full-width name nor a resize induces an automatic line wrap. -/
def frame (state : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
    (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
    (remoteAge : Option Nat) (cols rows : Nat) : List UInt8 :=
  Terminal.Render.csiNum 0 0x6D ++ Terminal.Render.csiPlain 0x48 ++
    ((threadRows (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows)
            {}).intersperse
        Terminal.Render.crlfB).flatten

/-- The rows from row `y` on of the update from the rows `before` shows there to `after`. -/
private def updateFrom : Nat → List (List UInt8) → List (List UInt8) → List UInt8
  | _, _, [] => []
  | y, before, row :: after =>
    (if before.head? = some row then [] else Terminal.Render.csiNum2 (y + 1) 1 0x48 ++ row) ++
      updateFrom (y + 1) before.tail after

/-- What turns a terminal that shows the rows `before` into one that shows `after`, rows as
`frameRows` gives them: for each row that differs, the cursor to its first column and the row's
paint, and nothing for a row that stays. -/
def update (before after : List (List UInt8)) : List UInt8 := updateFrom 0 before after

/-- What the picker writes when it takes the terminal: mouse reports off, every protocol and every
encoding, as the replay of no protocol and no encoding writes them, focus reports off, the keypad's
numeric mode and the keyboard quiet; the alternate screen, and kitty's keyboard flags popped there;
the left and right margins off, the end of a hyperlink, the whole screen as the scroll region, with
no parameters, ASCII in G0 and G1 with G0 shifted in, the cursor hidden, bracketed paste on. -/
def enterAnsi : List UInt8 :=
  Terminal.Render.mouseAnsi 0 ++ Terminal.Render.encodingAnsi .none ++
    Terminal.Render.modeSet 1004 false ++
    Terminal.Render.escSeq 0x3E ++
    Terminal.Keys.reset.bytes ++
    Terminal.Keys.pop.bytes ++
    Terminal.Render.modeSet 1049 true ++
    Terminal.Keys.pop.bytes ++
    Terminal.Render.modeSet 69 false ++
    Terminal.Render.Write.unlink.bytes ++
    Terminal.Render.csiPlain 0x72 ++
    Terminal.Render.escCharset 0x28 0x42 ++
    Terminal.Render.escCharset 0x29 0x42 ++
    [0x0F] ++
    Terminal.Render.modeSet 25 false ++
    Terminal.Render.modeSet 2004 true

/-- What the picker writes when it gives the terminal back: the pen reset, bracketed paste
off, the cursor shown, the main screen. -/
def exitAnsi : List UInt8 :=
  Linger.Display.Listing.sgr [0] ++ Terminal.Render.modeSet 2004 false ++
    Terminal.Render.modeSet 25 true ++
    Terminal.Render.modeSet 1049 false

/-- **Whether the chooser takes a listing**, of whether it asked remote hosts and the status it
exited with: one that answered `done`, and one that asked remote hosts and answered `notDone`, as
`ls -r` answers when a host listed nothing, so that the chooser shows what the other hosts
listed. -/
def takes (remote : Bool) (status : UInt32) : Bool :=
  status == Linger.Os.Answer.standard .done ||
    remote && status == Linger.Os.Answer.standard .notDone

end Linger.Selector.Picker

namespace Linger.Selector

/-- **linger's chooser**, the bundle `chooser_explicit`, `writes_clean`, `views_stable`,
`chooser_shows`, `listing_exact` and `chooser_keys` state: each field is the picker's function of
its name, `fetch` the one of `Linger/Selector/CoreCode/Fetch.lean`, `row` the spec's `rowOf`, which
the pure code calls by that name and the chooser's runtime through the bundle, and `keyOf` the
spec's bindings, `Key.ofInput`. -/
@[expose]
def impl : Machine where
  step := Picker.step
  keyOf := Key.ofInput
  enter := Picker.enter
  relist := Picker.relist
  matchCount := Picker.matchCount
  frame := Picker.frame
  frameRows := Picker.frameRows
  update := Picker.update
  fetch := Picker.fetch
  enterAnsi := Picker.enterAnsi
  exitAnsi := Picker.exitAnsi
  parseSnapshot := Picker.parseSnapshot
  row := Picker.rowOf
  hold := Picker.hold
  takes := Picker.takes

end Linger.Selector
