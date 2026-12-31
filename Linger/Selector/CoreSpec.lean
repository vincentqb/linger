module

public import Linger.Display.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Target.CoreSpec
public import Input.CoreSpec
public import Leeway

public section

namespace Linger.Selector

inductive Key where
  | text (char : Char)
  | backspace
  | clear
  | up
  | down
  | first
  | last
  | accept
  | cancel
  | deleteCharEof
  | refresh
  deriving BEq, Repr

@[expose]
def Key.ofInput : Input.Key → Option Key
  | .text char => some (.text char)
  | .control byte =>
    match byte with
    | 21 => some .clear
    | 16 => some .up
    | 14 => some .down
    | 12 => some .refresh
    | 3 => some .cancel
    | 4 => some .deleteCharEof
    | _ => none
  | .backspace => some .backspace
  | .tab | .down => some .down
  | .enter => some .accept
  | .escape => some .cancel
  | .up => some .up
  | .home => some .first
  | .end => some .last

end Linger.Selector

namespace Linger.Selector.Picker

structure State where
  candidates : List String
  query : String := ""
  cursor : Nat := 0
  allowCreate : Bool := true
  descriptions : List (String × String) := []
  deriving BEq, Repr

structure Snapshot where
  candidates : List String := []
  records : List (List (String × String)) := []
  layout : Option Linger.Display.Listing.Layout := none
  deriving BEq, Repr, Inhabited

@[expose]
def rowOf (snapshot : Snapshot) (target : String) : List (String × String) :=
  (snapshot.records.find? fun record => record.lookup "name" == some target).getD [("name", target)]

inductive Outcome where
  | stay (state : State)
  | attach (target : String)
  | create (target : String)
  | cancel
  deriving BEq, Repr

@[expose]
def press (step : State → Key → Outcome) (s : State) : List Key → Outcome
  | [] => .stay s
  | key :: keys =>
    match step s key with
    | .stay next => press step next keys
    | outcome => outcome

inductive Event where
  | key (key : Key)
  | list
  deriving BEq, Repr

@[expose]
def Event.isKey : Event → Bool
  | .key _ => true
  | .list => false

@[expose]
def due (next : Bool → Event → Bool) (events : List Event) : Bool := events.foldl next true

inductive Op where
  | key (key : Key)
  |
  enter (shown : List String) (focus : Option String) (ordered : List String)
    (descriptions : List (String × String))
  | relist (resort : Bool) (ordered : List String) (descriptions : List (String × String))

@[expose]
def opening (allowCreate : Bool) : State := { candidates := [], allowCreate }

@[expose]
def visit (step : State → Key → Outcome)
    (enter : State → List String → Option String → List String → List (String × String) → State)
    (relist : State → Bool → List String → List (String × String) → State) (s : State) :
    List Op → Outcome
  | [] => .stay s
  | .key key :: ops =>
    match step s key with
    | .stay next => visit step enter relist next ops
    | outcome => outcome
  | .enter shown focus ordered descriptions :: ops =>
    visit step enter relist (enter s shown focus ordered descriptions) ops
  | .relist resort ordered descriptions :: ops =>
    visit step enter relist (relist s resort ordered descriptions) ops

@[expose]
def Reached (step : State → Key → Outcome)
    (enter : State → List String → Option String → List String → List (String × String) → State)
    (relist : State → Bool → List String → List (String × String) → State) (p : State → Prop) :
    Prop := ∀ allowCreate ops s, visit step enter relist (opening allowCreate) ops = .stay s → p s

@[expose]
def maxQueryLength : Nat := 256

inductive Item where
  | existing (target : String)
  | create (target : String)
  deriving BEq, Repr

@[expose]
def Item.target : Item → String
  | .existing target | .create target => target

abbrev Search : Type := ByteArray → ByteArray → Array Leeway.Hit

@[expose]
def found (search : Search) (query text : String) : Option Leeway.Hit :=
  (search query.toUTF8 text.toUTF8)[0]?

@[expose]
def holds (search : Search) (query text : String) : Bool :=
  (found search query text).any (·.typos == 0)

@[expose]
def whole (search : Search) (query text : String) : Bool :=
  (found search query text).any fun hit => hit.start == 0 && hit.stop == text.utf8ByteSize

@[expose]
def descriptions (cells : List (String × String) → List String) (snapshot : Snapshot) :
    List (String × String) :=
  snapshot.candidates.map fun target =>
    (target, String.intercalate "  " ((cells (rowOf snapshot target)).take 4))

@[expose]
def rank (search : Search) (s : State) (target : String) : Option Nat :=
  if holds search s.query target then
    some (if target == s.query then 0 else if whole search s.query target then 1 else 2)
  else
    (found search s.query s!"{target}  {(s.descriptions.lookup target).getD ""}").map (·.typos + 3)

@[expose]
def ranked (search : Search) (s : State) (r : Nat) : List String :=
  s.candidates.filter (rank search s · == some r)

@[expose]
def matching (search : Search) (s : State) : List String := (List.range 4).flatMap (ranked search s)

@[expose]
def nearest (search : Search) (s : State) : List String :=
  if (matching search s).isEmpty then
    (s.candidates.filterMap (rank search s)).min?.elim [] (ranked search s)
  else []

@[expose]
def created (s : State) : String :=
  if s.query.isEmpty then Linger.Target.Name.defaultName else s.query

@[expose]
def rows (search : Search) (s : State) : List Item :=
  (matching search s).map .existing ++
    (if
        s.allowCreate && Linger.Target.Remote.validOf Linger.Target.Name.accepting (created s) &&
          !s.candidates.contains (created s) then
      [.create (created s)]
    else []) ++
    (nearest search s).map .existing

-- \cite{readline, fzf}
@[expose]
def onKey (rows : State → List Item) (s : State) : Key → Outcome
  | .text c =>
    if Linger.Display.Printable c ∧ s.query.length < maxQueryLength then
      .stay
        { s with
          query := s.query.push c, cursor := 0 }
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
    .stay
      (if (rows s).length = 0 then s
      else { s with cursor := (s.cursor + (rows s).length - 1) % (rows s).length })
  | .down =>
    .stay (if (rows s).length = 0 then s else { s with cursor := (s.cursor + 1) % (rows s).length })
  | .first => .stay { s with cursor := 0 }
  | .last => .stay { s with cursor := (rows s).length - 1 }
  | .accept =>
    match (rows s)[s.cursor]? with
    | some (.existing target) => .attach target
    | some (.create target) => .create target
    | none => .stay s
  | .cancel => .cancel
  | .deleteCharEof => if s.query = "" then .cancel else .stay s
  | .refresh => .stay s

@[expose]
def canvas : List Terminal.Render.Write :=
  [.csi true [69] [] 0x6C, .unlink, .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42,
    .control 0x0F, .csi true [25] [] 0x6C, .csi true [2004] [] 0x68]

@[expose]
def takeover : List Terminal.Render.Write :=
  Terminal.Render.inputQuiet ++ .csi true [1049] [] 0x68 :: Terminal.Keys.pop :: canvas

@[expose]
def handback : List Terminal.Render.Write :=
  [.csi false [0] [] 0x6D, .csi true [2004] [] 0x6C, .csi true [25] [] 0x68,
    .csi true [1049] [] 0x6C]

@[expose]
def remoteTarget (target : String) : Bool := target.toList.contains '@'

@[expose]
def ageParts (snapshot : Snapshot) (remoteAge : Option Nat) : List String :=
  match remoteAge with
  | some seconds =>
    if snapshot.candidates.any remoteTarget then [s!"remote {Linger.Display.Listing.ago seconds}"]
    else []
  | none => []

@[expose]
def headerParts (S : Linger.Display.Statuses) (labels : List String)
    (statuses : List Linger.Display.Status.Status) : List String :=
  "linger" :: labels ++
    toString statuses.length ::
      if (S.summary (statuses.map (·.attention))).isEmpty then []
      else [S.summary (statuses.map (·.attention))]

@[expose]
def itemText (L : Linger.Display.Listings) (row : Snapshot → String → List (String × String))
    (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout) : Item → List Char
  | .existing target => L.rowText none layout (row snapshot target)
  | .create target => s!"+ Create {target}".toList

@[expose]
def inStyle (params : List Nat) (text : List Char) : List (Char × List Nat) :=
  text.map fun c => (c, params)

@[expose]
def withStyles : List (Option (List Nat)) → List Char → List (Char × List Nat)
  | _, [] => []
  | style :: styles, c :: cs => (c, style.getD []) :: withStyles styles cs
  | [], c :: cs => (c, []) :: withStyles [] cs

@[expose]
def itemStyles (S : Linger.Display.Statuses) (row : Snapshot → String → List (String × String))
    (snapshot : Snapshot) : Item → List (Option (List Nat))
  | .existing target =>
    Linger.Display.Listing.badges S.ofAttentionName S.ofName (row snapshot target)
  | .create _ => []

@[expose]
def itemMarked (search : Search) (query : String) (drawn : List Char) : Item → Nat → Bool
  | .existing _, i =>
    (query.toList.splitOn ' ').any fun word =>
      (found search (String.ofList word) (String.ofList drawn)).any fun hit =>
        hit.start ≤ ((drawn.take i).map Char.utf8Size).sum &&
          ((drawn.take i).map Char.utf8Size).sum < hit.stop
  | .create _, _ => false

@[expose]
def carried (marked : List (Char × Bool)) : List (Char × Bool) :=
  marked.mapIdx fun i cm =>
    (cm.1,
      cm.2 ||
        ((List.range' (i + 1) (marked.length - (i + 1))).takeWhile fun j =>
              !Terminal.Vt.Ref.cuts (marked.map (·.1)) j).any
          fun j => (marked.getD j (' ', false)).2)

@[expose]
def lines (S : Linger.Display.Statuses) (L : Linger.Display.Listings)
    (row : Snapshot → String → List (String × String)) (search : Search) (state : State)
    (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (rowCount : Nat) : List (List (Char × List Nat)) :=
  let height := max 1 rowCount
  let layout :=
    snapshot.layout.getD
      (Linger.Display.Listing.Layout.of L.cells (snapshot.candidates.map (row snapshot)) true)
  let labels := if savedTmux then ["tmux save"] else if state.allowCreate then [] else ["read-only"]
  let title : List (List (Char × List Nat)) :=
    if height ≥ 7 then
      let header :=
        "  " ++
          String.intercalate " · "
            (if loaded then
              headerParts S labels (snapshot.candidates.map statusOf) ++ ageParts snapshot remoteAge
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
      [inStyle [] header.toList] ++ metadata.map (fun text => inStyle [2] text.toList) ++ [[]]
    else []
  let query : List (List (Char × List Nat)) :=
    if height > 1 then
      let placeholder :=
        if savedTmux then "Find a saved pane"
        else if state.allowCreate then "Find or create a session" else "Find a session"
      let line :=
        if state.query.isEmpty then inStyle [] "  › ".toList ++ inStyle [2] placeholder.toList
        else
          inStyle [] ("  › ".toList ++ state.query.toList) ++
            inStyle [2] s!" {(matching search state).length}".toList
      [line] ++ if height ≥ 6 then [[]] else []
    else []
  let footerRows := if height ≥ 6 then 2 else if height > 2 then 1 else 0
  let slots := max 1 (height - (title.length + query.length) - footerRows)
  let body : List (List (Char × List Nat)) :=
    if !loaded then
      [inStyle [2] (if savedTmux then "  Loading saved panes…" else "  Loading sessions…").toList]
    else
      if (rows search state).isEmpty then
        [inStyle [2]
            (if savedTmux then "  No matching saved panes"
              else
                if state.allowCreate then "  No valid target" else "  No matching sessions").toList]
      else
        let summarize := slots ≥ 2 && (rows search state).length > slots
        let shown := if summarize then slots - 1 else slots
        let start := state.cursor + 1 - shown
        let window :=
          (((rows search state).drop start).take shown).zipIdx start |>.map fun (item, index) =>
            let chosen : List Nat := if index == state.cursor then [7] else []
            let text := itemText L row snapshot layout item
            inStyle chosen (if index == state.cursor then "  ▸ " else "    ").toList ++
              ((withStyles ((itemStyles S row snapshot item).map paint.keep) text).zip
                    (carried
                      (text.mapIdx fun i c => (c, itemMarked search state.query text item i)))).map
                fun ((c, params), (_, underlined)) =>
                (c, chosen ++ params ++ if underlined then [4] else [])
        let left :=
          ((rows search state).take start ++ (rows search state).drop (start + shown)).filterMap
            fun item =>
            match item with
            | .existing target => some target
            | .create _ => none
        let (count, named) := L.hidden left
        let summary :=
          s!"    … {count} more" ++
            if named.isEmpty then ""
            else ": " ++ String.intercalate " · " (named.map fun (key, n) => s!"{key} {n}")
        window ++ if summarize && !left.isEmpty then [inStyle [2] summary.toList] else []
  let footer : List (List (Char × List Nat)) :=
    if height > 2 then
      let action :=
        if !loaded then "  Type to search"
        else
          match (rows search state)[state.cursor]? with
          | some (.existing _) =>
            if savedTmux then "  ↵ import / attach"
            else if state.allowCreate then "  ↵ attach" else "  ↵ view"
          | some (.create _) => "  ↵ create"
          | none => if state.allowCreate then "  Type a valid name" else "  Type to search"
      let keys :=
        s!"{action}  ·  ↑↓ move  ·  {if savedTmux then "" else "^L refresh  ·  "}esc / ^C quit"
      (if height ≥ 6 then [[]] else []) ++ [inStyle [2] keys.toList]
    else []
  (title ++ query ++ body ++ footer).take height

@[expose]
def shownChar (c : Char) : Char := if Linger.Display.Drawable c then c else '?'

-- \cite{ecma48}
@[expose]
def attributeOf (n : Nat) : Option Terminal.Vt.Ref.Sgr :=
  ([.reset, .bold, .faint, .italic, .underline, .inverse, .conceal, .doubleUnderline,
          .notUnderlined, .reveal, .fg8 0, .fg8 1, .fg8 2, .fg8 3, .fg8 4, .fg8 5, .fg8 6, .fg8 7,
          .bg8 0, .bg8 1, .bg8 2, .bg8 3, .bg8 4, .bg8 5, .bg8 6, .bg8 7, .fgDefault, .bgDefault] :
        List Terminal.Vt.Ref.Sgr).find?
    fun a => a.params == [n]

@[expose]
def penOf (params : List Nat) : Terminal.Vt.Pen :=
  (params.filterMap attributeOf).foldl Terminal.Vt.Ref.Sgr.apply {}

@[expose]
def textCells : List Terminal.Vt.Cell → List (Char × List Nat) → List Terminal.Vt.Cell
  | cells, [] => cells
  | cells, (raw, params) :: rest =>
    if Terminal.Vt.Ref.width (shownChar raw) == 0 then
      match cells with
      | last :: before =>
        textCells ({ last with marks := last.marks ++ [shownChar raw] } :: before) rest
      | [] => textCells [] rest
    else textCells ({ base := shownChar raw, pen := penOf params } :: cells) rest

@[expose]
def lineRow (cols : Nat) (line : List (Char × List Nat)) : Terminal.Vt.Row :=
  let cells :=
    Terminal.Vt.Ref.placeFrom (cols - 1) 0 (Terminal.Vt.Ref.glyphsOf (textCells [] line).reverse)
  (cells ++ List.replicate (cols - cells.length) ({} : Terminal.Vt.Cell)).toArray

end Linger.Selector.Picker

namespace Linger.Selector

structure Machine where
  step : Picker.State → Key → Picker.Outcome
  keyOf : Input.Key → Option Key
  enter :
    Picker.State → List String → Option String → List String → List (String × String) → Picker.State
  relist : Picker.State → Bool → List String → List (String × String) → Picker.State
  rows : Picker.State → List Picker.Item
  matchCount : Picker.State → Nat
  frame :
    Picker.State →
      Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Display.Listing.Paint → Bool → Option Nat → Nat → Nat → List UInt8
  frameRows :
    Picker.State →
      Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Display.Listing.Paint → Bool → Option Nat → Nat → Nat → List (List UInt8)
  update : List (List UInt8) → List (List UInt8) → List UInt8
  fetch : Bool → Picker.Event → Bool
  enterAnsi : List UInt8
  exitAnsi : List UInt8
  parseSnapshot : String → Except String Picker.Snapshot
  row : Picker.Snapshot → String → List (String × String)
  descriptions : Picker.Snapshot → List (String × String)
  hold : Picker.Snapshot → Picker.Snapshot → (String → Display.Status.Status) → Picker.Snapshot
  takes : Bool → UInt32 → Bool

end Linger.Selector

namespace Linger.Selector.Picker

@[expose, reducible]
def Explicit (Sel : Machine) (L : Linger.Display.Listings) (search : Search) : Prop :=
  Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        (∀ key target, Sel.step s key = .attach target → target ∈ s.candidates) ∧
          (∀ key target,
            Sel.step s key = .create target →
              key = .accept ∧
                s.cursor = Sel.matchCount s ∧
                target ∉ s.candidates ∧
                target ≠ "" ∧ Linger.Target.Name.Accepted ((target.splitOn "@").headD "")) ∧
          Sel.step s .deleteCharEof = (if s.query = "" then .cancel else .stay s) ∧
          (∀ key,
            (∃ next, Sel.step s key = .stay next) ∨
              key = .accept ∨ key = .cancel ∨ key = .deleteCharEof) ∧
          (∀ n k,
            (∀ i, (∃ next, Sel.step { s with cursor := i } .accept = .stay next) ↔ n ≤ i) →
              s.cursor < n ∨ n = 0 →
              press Sel.step s (List.replicate k .down) =
                  .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
                press Sel.step s (List.replicate k .up) =
                  .stay
                    (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat })) ∧
          (Sel.matchCount s = (matching search s).length ∧
            ∀ c, Sel.matchCount { s with query := s.query.push c } ≤ Sel.matchCount s) ∧
          ∀ key, Sel.step s key = onKey Sel.rows s key) ∧
    (∀ targets,
      (L.hidden targets).2 = [] ∨ ((L.hidden targets).2.map (·.2)).sum = (L.hidden targets).1) ∧
    Sel.enterAnsi = takeover.flatMap Terminal.Render.Write.bytes ∧
    Sel.exitAnsi = handback.flatMap Terminal.Render.Write.bytes ∧
    Sel.keyOf = Key.ofInput ∧
    (∀ (remote : Bool) (status : UInt32),
      Sel.takes remote status =
        (status == Linger.Os.Answer.standard .done ||
          remote && status == Linger.Os.Answer.standard .notDone)) ∧
    (∀ s, Sel.rows s = rows search s) ∧
    ∀ snapshot, Sel.descriptions snapshot = descriptions L.cells snapshot

@[expose, reducible]
def Shows {T : Type} (Sel : Machine) (ready : T → Prop) (feed : T → List UInt8 → T)
    (getRow : T → Nat → Terminal.Vt.Row) (colCount rowCount : T → Nat) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (search : Search) : Prop :=
  ∀ (s : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
    (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
    (remoteAge : Option Nat) (v : T),
    ready v →
      ∀ y < rowCount v,
        getRow
            (feed v
              (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge (colCount v)
                (rowCount v)))
            y =
          lineRow (colCount v)
            ((lines S L Sel.row search s snapshot statusOf loaded paint savedTmux remoteAge
                  (rowCount v)).getD
              y [])

end Linger.Selector.Picker
