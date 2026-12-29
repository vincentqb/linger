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

namespace Linger.Selector.Picker

private def «matches» (query target : String) : Bool :=
  (query.toList.map Char.toLower).isSublist (target.toList.map Char.toLower)

def listingRows (text : String) : Except String (List (List (String × String))) :=
  match
    ((ExactJSON.Value.reader Linger.Display.Listing.depth).decode.lines.run text.toUTF8 :
          Array
            (Except (ExactJSON.FrameError ExactJSON.DecodeError)
              Linger.Display.Listing.Record)).mapM
      id with
  | .ok records => .ok (records.toList.map Linger.Display.Listing.Record.fields)
  | .error _ => .error "a listing that is not the JSON Lines of session records"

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

def parseSnapshot (text : String) : Except String Snapshot := do
  let records ← listingRows text
  let candidates ← targets [] records
  pure { candidates, records }

def Snapshot.laidOut (snapshot : Snapshot) : Linger.Display.Listing.Layout :=
  Linger.Display.Listing.layoutOf (snapshot.candidates.map (rowOf snapshot))

def Snapshot.keepColumns (snapshot : Snapshot) (kept : Option Linger.Display.Listing.Layout) :
    Snapshot :=
  { snapshot with
    layout :=
      some
        (match kept with
        | some layout => { layout with nameCol := max layout.nameCol snapshot.laidOut.nameCol }
        | none => snapshot.laidOut) }

def Snapshot.descriptions (snapshot : Snapshot) : List (String × String) :=
  snapshot.candidates.filterMap fun target =>
    ((rowOf snapshot target).lookup "description").map (target, ·)

def Snapshot.atHome (home : String) (snapshot : Snapshot) : Snapshot :=
  { snapshot with
    records :=
      snapshot.records.map fun record =>
        record.map fun (key, value) =>
          if key == "fgdir" then (key, Linger.Display.Listing.tilde home value) else (key, value) }

private def remoteRecord (record : List (String × String)) : Bool :=
  (record.lookup "name").any remoteTarget

def Snapshot.withRemote (latest full : Snapshot) : Snapshot where
  candidates := latest.candidates.filter (!remoteTarget ·) ++ full.candidates.filter remoteTarget
  records := latest.records.filter (!remoteRecord ·) ++ full.records.filter remoteRecord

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

private def found (descriptions : List (String × String)) (query target : String) : Bool :=
  Linger.Selector.Picker.matches query target ||
    Linger.Selector.Picker.matches query ((descriptions.lookup target).getD "")

private def visible (candidates : List String) (query : String)
    (descriptions : List (String × String) := []) : List String :=
  candidates.filter (found descriptions query)

private def presentation (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout) :
    Item → List Linger.Display.Listing.RowPiece
  | .existing target => Linger.Display.Listing.rowPieces layout (rowOf snapshot target)
  | .create target => [{ text := s!"+ Create {target}".toList }]

structure HighlightedChar where
  char : Char
  style : Option (List Nat)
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

def highlightedPresentation (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (item : Item) : List HighlightedChar :=
  let marks : List Bool :=
    match item with
    | .existing target => ((Fuzzy.align query target).map (·.marks)).getD []
    | .create _ => []
  (presentation snapshot layout item).flatMap (markPiece marks.toArray)

def carryBack : List HighlightedChar → List Bool → List HighlightedChar
  | [], _ => []
  | char :: chars, begins =>
    let tail := carryBack chars begins.tail
    { char with
        matched :=
          char.matched || !begins.tail.headD true && tail.head?.any fun next => next.matched } ::
      tail

def emphasizeCells (chars : List HighlightedChar) : List HighlightedChar :=
  carryBack chars (Terminal.Vt.Ref.Typing.start.begins (chars.map (·.char)))

def items (candidates : List String) (query : String) (allowCreate : Bool := true)
    (descriptions : List (String × String) := []) : List Item :=
  let target := if query.isEmpty then Linger.Target.Name.defaultName else query
  (visible candidates query descriptions).map Item.existing ++
    if allowCreate && Linger.Target.Remote.targetValid target && !candidates.contains target then
      [.create target]
    else []

def State.Valid (s : State) : Prop :=
  s.cursor ≤ (items s.candidates s.query s.allowCreate s.descriptions).length - 1 ∧
    s.query.length ≤ maxQueryLength

def init (candidates : List String) (allowCreate : Bool := true) : State :=
  { candidates, allowCreate }

def selected (s : State) : Option Item :=
  (items s.candidates s.query s.allowCreate s.descriptions)[s.cursor]?

def refresh (s : State) (candidates : List String)
    (descriptions : List (String × String) := s.descriptions) : State :=
  let choices := items candidates s.query s.allowCreate descriptions
  let target := (selected s).map Item.target
  let cursor :=
    (choices.findIdx? (fun item => some item.target == target)).getD
      (min s.cursor (choices.length - 1))
  { s with
    candidates, descriptions, cursor }

def arrange (shown ordered : List String) : List String :=
  shown.filter (ordered.contains ·) ++ ordered.filter (!shown.contains ·)

def relist (s : State) (resort : Bool) (ordered : List String)
    (descriptions : List (String × String)) : State :=
  refresh s (if resort then ordered else arrange s.candidates ordered) descriptions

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

def matchCount (s : State) : Nat := (visible s.candidates s.query s.descriptions).length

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

private def frameChar (raw : Char) : Char :=
  if Input.printable raw && !Linger.Target.Name.bidiControl raw then raw else '?'

private def stylePen (style : List (List Nat)) : Terminal.Vt.Pen := penOf style.flatten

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

private def styledRow (cols : Nat) (line : List (String × List (List Nat))) : Terminal.Vt.Row :=
  let cells :=
    Terminal.Vt.Ref.placeFrom (cols - 1) 0
      (Terminal.Vt.Ref.glyphsOf
        (styledCells []
            (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2))).reverse)
  (cells ++ List.replicate (cols - cells.length) ({} : Terminal.Vt.Cell)).toArray

private def picture (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) : List Terminal.Vt.Row :=
  let lines := frameLines state snapshot statusOf loaded paint savedTmux remoteAge rows
  (lines ++ List.replicate (max 1 rows - lines.length) []).map (styledRow cols)

private def threadRows : List Terminal.Vt.Row → Terminal.Vt.Pen → List (List UInt8)
  | [], _ => []
  | row :: rest, pen =>
    (Terminal.Render.rowAnsi row pen).1 :: threadRows rest (Terminal.Render.rowAnsi row pen).2

def frameRows (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) : List (List UInt8) :=
  (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map fun row =>
    Terminal.Render.csiNum 0 0x6D ++ (Terminal.Render.rowAnsi row {}).1

def frame (state : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
    (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
    (remoteAge : Option Nat) (cols rows : Nat) : List UInt8 :=
  Terminal.Render.csiNum 0 0x6D ++ Terminal.Render.csiPlain 0x48 ++
    ((threadRows (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows)
            {}).intersperse
        Terminal.Render.crlfB).flatten

private def updateFrom : Nat → List (List UInt8) → List (List UInt8) → List UInt8
  | _, _, [] => []
  | y, before, row :: after =>
    (if before.head? = some row then [] else Terminal.Render.csiNum2 (y + 1) 1 0x48 ++ row) ++
      updateFrom (y + 1) before.tail after

def update (before after : List (List UInt8)) : List UInt8 := updateFrom 0 before after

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

def exitAnsi : List UInt8 :=
  Linger.Display.Listing.sgr [0] ++ Terminal.Render.modeSet 2004 false ++
    Terminal.Render.modeSet 25 true ++
    Terminal.Render.modeSet 1049 false

def takes (remote : Bool) (status : UInt32) : Bool :=
  status == Linger.Os.Answer.standard .done ||
    remote && status == Linger.Os.Answer.standard .notDone

end Linger.Selector.Picker

namespace Linger.Selector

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
