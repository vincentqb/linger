module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Api
import Linger.Os.CoreCode.Answer
import Linger.Session.CoreCode.Record
import Linger.Session.CoreCode.Wire
import Linger.Display.CoreCode.Listing
import Linger.Target.CoreCode.Remote
import Terminal.CoreCode.Mediation
import Linger.Session.CoreCode.Build
public import Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
import ExactJSON.Solution.Render

public section

namespace Linger.App.Serve

inductive Slot where
  | now (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
  | later (ticket : Nat)
  | stream

def Slot.ticket? : Slot → Option Nat
  | .later t => some t
  | _ => none

structure Pending where
  read : Except ExactJSON.ReadError ExactJSON.Value
  slots : List Slot

structure StateRec where
  stage : Phase := .fresh
  open? : Option Id := none
  toldRecords : Option (List Record) := none
  latestRecords : Option (List Record) := none
  watches : List (Id × Watch) := []
  queue : List Turn := []
  clientName : String := ""
  pending : List Pending := []
  nextTicket : Nat := 0
  listing : List Id := []

abbrev State : Type := StateRec

def State.init : State := {}

def State.phase (s : State) : Phase := s.stage

def State.subscription (s : State) : Option Id := s.open?

def State.told (s : State) : Option (List Record) := s.toldRecords

def State.latest (s : State) : Option (List Record) := s.latestRecords

def State.watching (s : State) (id : Id) : Option Watch := s.watches.lookup id

def State.turns (s : State) : List Turn := s.queue

def State.client (s : State) : String := s.clientName

def State.lines (s : State) : List (List Nat) := s.pending.map (·.slots.filterMap Slot.ticket?)

def State.listings (s : State) : List Id := s.listing

def cleanName (name : String) : Bool :=
  decide (name.toUTF8.size ≤ clientNameBytes) &&
    name.toList.all fun c =>
      decide (0x20 ≤ c.toNat) && c.toNat != 0x7F &&
        !(decide (0x80 ≤ c.toNat) && decide (c.toNat < 0xA0))

def State.setWatch (s : State) (id : Id) (w : Watch) : State :=
  { s with watches := s.watches.map fun entry => if entry.1 = id then (id, w) else entry }

def enqueue (ts : List Turn) (t : Turn) : List Turn := if t ∈ ts then ts else ts ++ [t]

def State.queueTurn (s : State) (t : Turn) : State := { s with queue := enqueue s.queue t }

def State.dropTurn (s : State) (t : Turn) : State := { s with queue := s.queue.filter (· != t) }

def State.dropWatch (s : State) (id : Id) : State :=
  { s with
    watches := s.watches.filter fun entry => entry.1 != id,
    queue := s.queue.filter (· != .watch id) }

def State.waits (s : State) (id : Id) : Nat :=
  match s.watching id with
  | some (.stream _ pending _) => pending.length
  | _ => 0

def Log.push {α : Type} (cap : Nat) (log : Log α) (entry : α) : Log α :=
  if (log.tail ++ [entry]).length ≤ cap then { log with tail := log.tail ++ [entry] }
  else { tail := (log.tail ++ [entry]).drop 1, dropped := log.dropped + 1 }

def Log.append {α : Type} (cap : Nat) (log more : Log α) : Log α :=
  more.tail.foldl (Log.push cap)
    (if more.dropped = 0 then log
    else { tail := [], dropped := log.dropped + log.tail.length + more.dropped })

def Span.runs (pens : List Terminal.Vt.Pen) : List Span :=
  pens.foldr
    (fun pen runs =>
      match runs with
      | run :: rest =>
        if run.pen = pen then { run with length := run.length + 1 } :: rest
        else ⟨1, pen⟩ :: run :: rest
      | [] => [⟨1, pen⟩])
    []

def Line.of (row : Terminal.Vt.Row) : Line :=
  { text := Terminal.Render.rowText row, spans := Span.runs (Line.pens row) }

def Screen.render (v : Terminal.Vt.Vt) : Screen :=
  { lines := (List.range v.rowCount).map fun y => Line.of (v.getRow y)
    cursor := { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible }
    title := Linger.Display.Listing.clean v.windowTitle }

def Screen.changes (told latest : Screen) : Screen.Update :=
  { lines :=
      (latest.lines.zipIdx.filter fun (line, y) => told.lines[y]? != some line).map fun (line, y) =>
        (y, line)
    removed := (List.range told.lines.length).filter fun y => latest.lines.length ≤ y
    cursor := if told.cursor = latest.cursor then none else some latest.cursor
    title := if told.title = latest.title then none else some latest.title }

def Table.runs (cells : List (Table.Pen × Table.Cell)) : List Table.Span :=
  cells.foldr
    (fun (pen, cell) runs =>
      match runs with
      | run :: rest =>
        if run.pen = pen then { run with cells := cell :: run.cells } :: rest
        else ⟨pen, [cell]⟩ :: run :: rest
      | [] => [⟨pen, [cell]⟩])
    []

def Table.row (row : Terminal.Vt.Row) : List Table.Span :=
  Table.runs (row.toList.map fun c => (Table.Pen.of c.pen, Table.Cell.of c))

def Table.render (v : Terminal.Vt.Vt) : Table.Grid :=
  { rows := v.rowCount, cols := v.colCount,
    lines := (List.range v.rowCount).map fun y => Table.row (v.getRow y),
    cursor := { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible }
    title := Linger.Display.Listing.clean v.windowTitle
    modes := Table.Modes.of v.getModes }

abbrev Table.Drawn := List (Terminal.Vt.Row × List Table.Span)

def Table.redraw (draw : Terminal.Vt.Row → List Table.Span) :
    List Terminal.Vt.Row → Table.Drawn → Table.Drawn
  | [], _ => []
  | row :: rows, [] => (row, draw row) :: Table.redraw draw rows []
  | row :: rows, (was, line) :: drawn =>
    (row, if row = was then line else draw row) :: Table.redraw draw rows drawn

def Table.look (drawn : Table.Drawn) (v : Terminal.Vt.Vt) : Table.Drawn × Table.Grid :=
  let rows := Table.redraw Table.row ((List.range v.rowCount).map v.getRow) drawn
  (rows,
    { rows := v.rowCount, cols := v.colCount, lines := rows.map (·.2),
      cursor := { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible }
      title := Linger.Display.Listing.clean v.windowTitle
      modes := Table.Modes.of v.getModes })

def Table.Color.same : Table.Color → Table.Color → Bool
  | .own, .own => true
  | .index i, .index j => i == j
  | .rgb r g b, .rgb r' g' b' => r == r' && g == g' && b == b'
  | _, _ => false

def Table.Pen.same (a b : Table.Pen) : Bool :=
  a.attrs == b.attrs && a.fg.same b.fg && a.bg.same b.bg

def Table.sameScalars : List Char → List Char → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && Table.sameScalars as bs
  | _, _ => false

def Table.Cell.same (a b : Table.Cell) : Bool :=
  a.width == b.width && Table.sameScalars a.scalars b.scalars

def Table.sameCells : List Table.Cell → List Table.Cell → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Table.sameCells as bs
  | _, _ => false

def Table.Span.same (a b : Table.Span) : Bool := a.pen.same b.pen && Table.sameCells a.cells b.cells

def Table.sameRow : List Table.Span → List Table.Span → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Table.sameRow as bs
  | _, _ => false

def Table.heldRow : Option (List Table.Span) → List Table.Span → Bool
  | some was, line => Table.sameRow was line
  | none, _ => false

def Table.sameLines : List (List Table.Span) → List (List Table.Span) → Bool
  | [], [] => true
  | a :: as, b :: bs => Table.sameRow a b && Table.sameLines as bs
  | _, _ => false

def Table.Modes.same (a b : Table.Modes) : Bool :=
  a.appCursor == b.appCursor && a.appKeypad == b.appKeypad &&
    a.bracketedPaste == b.bracketedPaste &&
    a.cursorBlink == b.cursorBlink &&
    a.cursorShape == b.cursorShape &&
    a.focus == b.focus &&
    a.mouse == b.mouse &&
    a.mouseEncoding == b.mouseEncoding &&
    a.reverseVideo == b.reverseVideo

def Table.Grid.held : Option Table.Grid → Table.Grid → Bool
  | some g, latest =>
    g.rows == latest.rows && g.cols == latest.cols && g.cursor.x == latest.cursor.x &&
      g.cursor.y == latest.cursor.y &&
      g.cursor.visible == latest.cursor.visible &&
      g.title == latest.title &&
      Table.Modes.same g.modes latest.modes &&
      Table.sameLines g.lines latest.lines
  | none, _ => false

def Table.changes (version : Nat) (told : Option Table.Grid) (latest : Table.Grid) : Table.Frame :=
  let base := Table.Grid.base told latest.rows latest.cols
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      (latest.lines.zipIdx.filter fun (line, i) => !Table.heldRow base[i]? line).map
        fun (line, i) => (i, line),
    cursor := latest.cursor, title := latest.title, modes := latest.modes }

def Table.count? : ExactJSON.Value → Option Nat
  | .integer n => if 0 ≤ n then some n.toNat else none
  | _ => none

def Table.byte? (v : ExactJSON.Value) : Option UInt8 :=
  (Table.count? v).bind fun n => if n < 256 then some n.toUInt8 else none

def Table.scalar? (v : ExactJSON.Value) : Option Char :=
  (Table.count? v).bind fun n => if h : n.isValidChar then some (Char.ofNatAux n h) else none

def Table.Color.read? : ExactJSON.Value → Option Table.Color
  | .null => some .own
  | .array ⟨[r, g, b]⟩ => do
    some (.rgb (← Table.byte? r) (← Table.byte? g) (← Table.byte? b))
  | v => (Table.byte? v).map .index

def Table.Pen.read? : ExactJSON.Value → Option Table.Pen
  | .array ⟨[fg, bg, attrs]⟩ => do
    let fg ← Table.Color.read? fg
    let bg ← Table.Color.read? bg
    let attrs ← Table.count? attrs
    if attrs ≤ 127 then
      some { fg, bg, attrs }
    else
      none
  | _ => none

def Table.Cell.read? : ExactJSON.Value → Option Table.Cell
  | .array ⟨width :: scalars⟩ => do
    let width ← Table.count? width
    let scalars ← scalars.mapM Table.scalar?
    if width = 0 ∧ scalars = [] ∨ (width = 1 ∨ width = 2) ∧ scalars ≠ [] then
      some { width, scalars }
    else
      none
  | _ => none

def Table.Span.read? : ExactJSON.Value → Option Table.Span
  | .array ⟨[pen, .array cells]⟩ => do
    let pen ← Table.Pen.read? pen
    let cells ← cells.toList.mapM Table.Cell.read?
    some { pen, cells }
  | _ => none

def Table.rowRead? : ExactJSON.Value → Option (Nat × List Table.Span)
  | .array ⟨[index, .array spans]⟩ => do
    let index ← Table.count? index
    let spans ← spans.toList.mapM Table.Span.read?
    some (index, spans)
  | _ => none

def Table.lineRead? : ExactJSON.Value → Option (List Table.Span)
  | .array spans => spans.toList.mapM Table.Span.read?
  | _ => none

def Table.Modes.read? : ExactJSON.Value → Option Table.Modes
  | .table members =>
    match members.toList with
    | [(k₁, .boolean appCursor), (k₂, .boolean appKeypad), (k₃, .boolean bracketedPaste),
        (k₄, .boolean cursorBlink), (k₅, cursorShape), (k₆, .boolean focus), (k₇, mouse),
        (k₈, mouseEncoding), (k₉, .boolean reverseVideo)] => do
      let cursorShape ← Table.count? cursorShape
      let mouse ← Table.count? mouse
      let mouseEncoding ← Table.count? mouseEncoding
      if [k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉] =
            ["appCursor", "appKeypad", "bracketedPaste", "cursorBlink", "cursorShape", "focus",
              "mouse", "mouseEncoding", "reverseVideo"] ∧
          cursorShape ≤ 6 ∧
          (mouse = 0 ∨ mouse = 9 ∨ mouse = 1000 ∨ mouse = 1002 ∨ mouse = 1003) ∧
          mouseEncoding ∈ [0, 1005, 1006, 1015, 1016] then
        some
          { appCursor, appKeypad, bracketedPaste, cursorBlink, cursorShape, focus, mouse,
            mouseEncoding, reverseVideo }
      else
        none
    | _ => none
  | _ => none

def Table.Edit.read? : ExactJSON.Value → Option Table.Edit
  | .table members =>
    match members.toList with
    | [(k₁, back), (k₂, dropped), (k₃, .boolean erase), (k₄, length), (k₅, .array rows)] => do
      let back ← Table.count? back
      let dropped ← Table.count? dropped
      let length ← Table.count? length
      let tail ← rows.toList.mapM Table.lineRead?
      if
          [k₁, k₂, k₃, k₄, k₅] = ["back", "dropped", "erase", "length", "rows"] ∧
            length ≤ Table.lengthCap ∧
            back ≤ Table.lengthCap ∧ dropped + tail.length ≤ length ∧ tail.length ≤ historyCap then
        some { erase, back, rows := { tail, dropped }, length }
      else
        none
    | _ => none
  | _ => none

def Table.clipRead? : ExactJSON.Value → Option (Option Terminal.Mediation.Clip)
  | .null => some none
  | .array ⟨[.string selection, .string data]⟩ =>
    if
        (∀ ch ∈ selection.toList ++ data.toList, 0x20 ≤ ch.toNat ∧ ch.toNat < 0x7F ∧ ch ≠ '?') ∧
          data.length ≤ Terminal.Mediation.holdCap then
      some (some { selection, data })
    else none
  | _ => none

def Table.clipsRead? : ExactJSON.Value → Option (Log (Option Terminal.Mediation.Clip))
  | .table members =>
    match members.toList with
    | [(k₁, dropped), (k₂, .array writes)] => do
      let dropped ← Table.count? dropped
      let tail ← writes.toList.mapM Table.clipRead?
      if [k₁, k₂] = ["dropped", "writes"] ∧ tail.length ≤ Table.clipCap then
        some { tail, dropped }
      else
        none
    | _ => none
  | _ => none

def Table.Frame.read? (params : ExactJSON.Value) : Option Table.Frame := do
  let version ← (member? "version" params).bind Table.count?
  let (rows, cols) ←
    match member? "size" params with
    | some (.array ⟨[rows, cols]⟩) =>
      do
        let rows ← Table.count? rows
        let cols ← Table.count? cols
        some (rows, cols)
    | _ =>
      none
  let changed ←
    match member? "rows" params with
    | some (.array lines) =>
      lines.toList.mapM Table.rowRead?
    | _ =>
      none
  let cursor ←
    match member? "cursor" params with
    | some (.array ⟨[y, x, .boolean visible]⟩) =>
      do
        let y ← Table.count? y
        let x ← Table.count? x
        some ({ x, y, visible } : Cursor)
    | _ =>
      none
  let title ←
    match member? "title" params with
    | some (.array scalars) =>
      String.ofList <$> scalars.toList.mapM Table.scalar?
    | _ =>
      none
  let modes ← (member? "modes" params).bind Table.Modes.read?
  let history ← (member? "history" params).bind Table.Edit.read?
  let clips ← (member? "clipboard" params).bind Table.clipsRead?
  if rows ≤ 1000 ∧ cols ≤ 1000 ∧ changed.all (·.1 < rows) then
    some { version, rows, cols, changed, cursor, title, modes, passed := { history, clips } }
  else
    none

def feedLeaving (v : Terminal.Vt.Vt) (bytes : List UInt8) (left : Log Line) :
    Terminal.Vt.Vt × Log Line :=
  bytes.foldl
    (fun (acc : Terminal.Vt.Vt × Log Line) b =>
      let next := acc.1.step b
      match next.scrollback with
      | [] => (next, acc.2)
      | rows =>
        (acc.1.observe [b],
          rows.foldl (fun log row => Log.push historyCap log (Line.of row)) acc.2))
    (v, left)

def Call.request? (call : Call) : Except String (Api.Request × List UInt8) :=
  Call.requestOf Api.parse call

def answered (answer : Os.Answer) (shows : Shows) : Result :=
  { toShows := shows, answer := answerName answer, code := answer.code.toNat }

def result (found : Api.Found) (shows : Shows) : ExactJSON.Value :=
  ExactJSON.toValue (answered (Api.answer found) shows)

def unsubscribe (s : State) (key : Id) : State × List Effect × Slot :=
  if s.subscription = some key ∨ (s.watching key).isSome then
    ((if s.subscription = some key then
            { s with
              open? := none, toldRecords := none, latestRecords := none,
              queue := s.queue.filter (· != .table) }
          else s).dropWatch
        key,
      (match s.watching key with
      | some (.asked _) | some (.attaching ..) | some (.tabling ..) =>
        [.answer key (result .done {})]
      | some w => (w.link?.map Link.settle).getD []
      | none => []),
      .now (.ok (.done, {})))
  else (s, [], .now (.error noSuchSubscription))

def Watch.asking (method : String) (readOnly : Bool) (host : Option String) : Watch :=
  if method = "session/attach" then .attaching readOnly host
  else
    if method = "session/table" then .tabling readOnly host else .asked (method = "session/history")

def Call.host : Call → Option String
  | .attach p => targetHost p.name
  | .table p => targetHost p.name
  | _ => none

def subscribes (method : String) : Bool :=
  method = "sessions/subscribe" || method = "session/screen" || method = "session/history" ||
    method = "session/attach" ||
    method = "session/table"

def performs (s : State) (ctx : Option (Option Id)) (limit : Nat) (method : String)
    (req : Api.Request) (bytes : List UInt8) (host : Option String) : State × List Effect × Slot :=
  if subscribes method then
    match ctx with
    | some (some id) =>
      if method = "sessions/subscribe" then
        if s.subscription = none ∧ (s.watching id).isNone then
          ({ s with
              open? := some id, toldRecords := none, latestRecords := none,
              queue := s.queue.filter (· != .table), listing := s.listing ++ [id] },
            [.perform (.stream id) method req bytes s.client], .stream)
        else (s, [], .now (.ok (.refused, {})))
      else
        if s.watches.length < maxWatches ∧ s.subscription ≠ some id ∧ (s.watching id).isNone then
          ({ s with watches := s.watches ++ [(id, Watch.asking method (readsOnly req) host)] },
            [.perform (.stream id) method req bytes s.client], .stream)
        else (s, [], .now (.ok (.refused, {})))
    | _ => (s, [], .now (.error (refused alone)))
  else
    if s.nextTicket < limit then
      ({ s with nextTicket := s.nextTicket + 1 },
        [.perform (.call s.nextTicket) method req bytes s.client], .later s.nextTicket)
    else (s, [], .now (.error (refused tooMany)))

abbrev Control := Link → Bool → Option (List Handed)

def forward (s : State) (ctx : Option (Option Id)) (key : Id) (w : Watch) (link : Link)
    (control : Control) : State × List Effect × Slot :=
  match ctx with
  | some (some n) =>
    match control link true with
    | none => (s, [], .now (.error (ExactJSON.RPC.invalidParams keysTooLong)))
    | some [] => (s, [], .now (.ok (.done, {})))
    | some handed =>
      if (link.awaiting.map (·.owed)).sum + handed.length ≤ awaitCap then
        (s.setWatch key
            (w.withLink
              { link with awaiting := link.awaiting ++ [{ asker := n, owed := handed.length }] }),
          [.forward key (some n) handed], .stream)
      else (s, [], .now (.error link.full))
  | some none =>
    (s, (control link false).toList.map (Effect.forward key none), .now (.ok (.done, {})))
  | none => (s, [], .now (.error (refused controlAlone)))

def converse (s : State) (ctx : Option (Option Id)) (key : Id) (detach : Bool)
    (control : Except String Control) : State × List Effect × Slot :=
  match control with
  | .error why => (s, [], .now (.error (ExactJSON.RPC.invalidParams why)))
  | .ok control =>
    match s.watching key with
    | some (.attaching ..) | some (.tabling ..) =>
      if detach then (s.dropWatch key, [.answer key (result .done {})], .now (.ok (.done, {})))
      else (s, [], .now (.error noSuchSubscription))
    | some w =>
      match w.converses, w.link? with
      | some readOnly, some link =>
        if detach then (s.dropWatch key, link.settle, .now (.ok (.done, {})))
        else
          if readOnly then (s, [], .now (.error readOnlyRefused))
          else forward s ctx key w link control
      | _, _ => (s, [], .now (.error noSuchSubscription))
    | none => (s, [], .now (.error noSuchSubscription))

def keyControl (data : String) : Except String Control :=
  match Base64.decode data.toList with
  | some bytes =>
    .ok fun link _ =>
      some
        (if link.host.isSome then (Session.Wire.inputChunks bytes).map .type
        else if bytes.isEmpty then [] else [.type bytes])
  | none => .error notBase64

def Link.groups (link : Link) (asks : Bool) (events : List Input.Event) : List (List Input.Event) :=
  if !events.isEmpty && link.fits asks events then [events] else events.map fun e => [e]

def strokeControl (strokes : List Stroke) : Except String Control :=
  match Stroke.events? strokes with
  | some events =>
    .ok fun link asks =>
      if events.all fun e => link.fits asks [e] then some ((link.groups asks events).map .keys)
      else none
  | none => .error unreadStroke

def sizeControl (cols rows : Nat) : Except String Control :=
  if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
    .ok fun _ _ => some [.size cols.toUInt32 rows.toUInt32]
  else .error sizeRange

def readyCall (ctx : Option (Option Id)) (limit : Nat) (s : State) :
    Method → State × List Effect × Slot
  | .«sessions/unsubscribe» key => unsubscribe s key
  | .«session/input» data key => converse s ctx key false (keyControl data)
  | .«session/keys» strokes key => converse s ctx key false (strokeControl strokes)
  | .«session/resize» cols none rows (some key) => converse s ctx key false (sizeControl cols rows)
  | .«session/detach» none (some key) => converse s ctx key true (.ok fun _ _ => some [])
  | .«session/resize» _ _ _ (some _) | .«session/detach» _ (some _) |
    .«session/resize» _ none _ none | .«session/detach» none none =>
    (s, [], .now (.error (ExactJSON.RPC.invalidParams oneTarget)))
  | m =>
    match m.call? with
    | some call =>
      match call.request? with
      | .ok (req, bytes) => performs s ctx limit call.method req bytes call.host
      | .error why => (s, [], .now (.error (ExactJSON.RPC.invalidParams why)))
    | none => (s, [], .now (.error notInitialized))

def greet (s : State) (asked : Option Id) :
    Method → State × Except ExactJSON.RPC.Error ExactJSON.Value
  | .initialize _ clientInfo protocolVersion =>
    match asked, s.phase with
    | some _, .fresh =>
      if cleanName clientInfo.name then
        if protocolVersion ∈ versions then
          ({ s with
              stage := .negotiated protocolVersion, clientName := clientInfo.name },
            .ok
              (ExactJSON.toValue
                (Welcome.of protocolVersion Terminal.Mediation.versionNumber
                  Linger.Session.Build.number)))
        else (s, .error unsupported)
      else (s, .error (ExactJSON.RPC.invalidParams unclean))
    | some _, _ => (s, .error (refused alreadyInitialized))
    | none, _ => (s, .error (refused alone))
  | .initialized =>
    match asked, s.phase with
    | none, .negotiated version => ({ s with stage := .ready version }, .ok .null)
    | none, _ => (s, .error notInitialized)
    | some _, _ => (s, .error (refused alone))
  | _ => (s, .error notInitialized)

def handleCall (ctx : Option (Option Id)) (limit : Nat) (s : State) :
    Method → State × List Effect × Slot
  | .initialize .. | .initialized => (s, [], .now (.error (refused alone)))
  | m =>
    match s.phase with
    | .ready _ => readyCall ctx limit s m
    | _ => (s, [], .now (.error notInitialized))

def handleCalls (ctx : Option (Option Id)) (limit : Nat) :
    State → List Method → State × List Effect × List Slot
  | s, [] => (s, [], [])
  | s, m :: ms =>
    let first := handleCall ctx limit s m
    let rest := handleCalls ctx limit first.1 ms
    (rest.1, first.2.1 ++ rest.2.1, first.2.2 :: rest.2.2)

def Slot.answer? : Slot → Option (Except ExactJSON.RPC.Error ExactJSON.Value)
  | .now (.ok (found, shows)) => some (.ok (result found shows))
  | .now (.error e) => some (.error e)
  | _ => none

def Slot.waits : Slot → Bool
  | .later _ => true
  | _ => false

def Slot.streams : Slot → Bool
  | .stream => true
  | _ => false

def Slot.fill (ticket : Nat) (found : Api.Found) (shows : Shows) : Slot → Slot
  | .later t => if t = ticket then .now (.ok (found, shows)) else .later t
  | slot => slot

def Pending.holds (ticket : Nat) (p : Pending) : Bool :=
  p.slots.any fun
    | .later t => t == ticket
    | _ => false

def Pending.response (p : Pending) : Option ExactJSON.Value :=
  respondIn Method.reader p.read (p.slots.filterMap Slot.answer?)

def handleLine (s : State) (read : Except ExactJSON.ReadError ExactJSON.Value) :
    State × List Effect :=
  let handled := handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)
  if handled.2.2.any Slot.streams then (handled.1, handled.2.1)
  else
    if handled.2.2.any Slot.waits then
      ({ handled.1 with pending := { read, slots := handled.2.2 } :: handled.1.pending },
        handled.2.1)
    else
      (handled.1,
        handled.2.1 ++
          (respondIn Method.reader read (handled.2.2.filterMap Slot.answer?)).toList.map
            Effect.respond)

def received (s : State) (read : Except ExactJSON.ReadError ExactJSON.Value) :
    State × List Effect :=
  match single read, Calls Method.reader read with
  | some asked, [m] =>
    if m.greets then
      ((greet s asked m).1,
        (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond)
    else handleLine s read
  | _, _ => handleLine s read

def answerLine (ticket : Nat) (found : Api.Found) (shows : Shows) :
    List Pending → List Pending × List Effect
  | [] => ([], [])
  | p :: rest =>
    if p.holds ticket then
      let filled : Pending := { p with slots := p.slots.map (Slot.fill ticket found shows) }
      if filled.slots.any Slot.waits then (filled :: rest, [])
      else (rest, filled.response.toList.map Effect.respond)
    else
      let after := answerLine ticket found shows rest
      (p :: after.1, after.2)

def endingRecord : Api.Found → Option Record
  | .ended ending => (Linger.Display.Listing.records [Linger.Session.endingFields ending]).head?
  | _ => none

def saidShows (said : Log String) : Shows :=
  { said? := some (said.tail.map Linger.Display.Listing.clean), saidDropped? := some said.dropped }

def foundShows (found : Api.Found) (said : Log String) : Shows :=
  { saidShows said with ending? := endingRecord found }

def closedResult (found : Api.Found) (said : Log String) : Result :=
  answered (Api.answer found) (foundShows found said)

def watched (s : State) (id : Id) (screen : Screen) (left : Log Line) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.asked false) =>
    ((s.setWatch id (.screen screen screen)).queueTurn (.watch id),
      [.answer id (result .done screen.shows)])
  | .ready _, some (.asked true) =>
    ((s.setWatch id (.history (Log.append historyCap {} left))).queueTurn (.watch id),
      [.answer id (result .done {})])
  | .ready _, some (.screen told _) =>
    ((s.setWatch id (.screen told screen)).queueTurn (.watch id), [])
  | .ready _, some (.history pending) =>
    ((s.setWatch id (.history (Log.append historyCap pending left))).queueTurn (.watch id), [])
  | _, _ => (s, [])

def Output.update (id : Id) (bytes : List UInt8) (closed : Option Result := none) :
    ExactJSON.Value :=
  ExactJSON.toValue
    ({ closed? := closed, data := Base64.encode bytes, subscription := id } : Output)

def Screen.changed (id : Id) (u : Screen.Update) (closed : Option Result := none) :
    ExactJSON.Value :=
  ExactJSON.toValue
    ({ closed? := closed, cursor? := u.cursor, removed := u.removed,
       rows := u.lines.map fun (y, line) => line.row y, subscription := id, title? := u.title } :
      ScreenChanged)

def Log.changed (id : Id) (log : Log Line) (closed : Option Result := none) : ExactJSON.Value :=
  ExactJSON.toValue
    ({ closed? := closed, dropped := log.dropped, lines := log.tail.map Line.scrolled,
       subscription := id } :
      HistoryChanged)

def changed (id : Id) (records : List Record) (gone : List String) : ExactJSON.Value :=
  ExactJSON.toValue ({ records, removed := gone, subscription := id } : Changed)

def readAttach (s : State) (id : Id) (bytes : List UInt8) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.attaching readOnly host) =>
    ((s.setWatch id (.stream readOnly bytes (Link.fresh host))).queueTurn (.watch id),
      [.answer id (result .done {})])
  | .ready _, some (.stream readOnly pending link) =>
    ((s.setWatch id (.stream readOnly (pending ++ bytes) link)).queueTurn (.watch id), [])
  | _, _ => (s, [])

def tabled (s : State) (id : Id) (look : Table.Look) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.tabling readOnly host) =>
    ((s.setWatch id
            (.table readOnly 0 none look.grid (Table.Passed.join {} look.passed)
              (Link.fresh host))).queueTurn
        (.watch id),
      [.answer id (result .done {})])
  | .ready _, some (.table readOnly version told _ pending link) =>
    ((s.setWatch id
            (.table readOnly version told look.grid (pending.join look.passed) link)).queueTurn
        (.watch id),
      [])
  | _, _ => (s, [])

def flushed (s : State) (id : Id) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.screen told latest) =>
    ((s.setWatch id (.screen latest latest)).dropTurn (.watch id),
      if told = latest then []
      else [.notify "session/screen/changed" (Screen.changed id (Screen.changes told latest))])
  | .ready _, some (.history pending) =>
    ((s.setWatch id (.history {})).dropTurn (.watch id),
      if pending.tail = [] ∧ pending.dropped = 0 then []
      else [.notify "session/history/changed" (Log.changed id pending)])
  | .ready _, some (.stream readOnly pending link) =>
    ((s.setWatch id (.stream readOnly [] link)).dropTurn (.watch id),
      if pending = [] then [] else [.notify "session/output" (Output.update id pending)])
  | .ready _, some (.table readOnly version told latest pending link) =>
    if Table.Grid.held told latest && pending.isEmpty then (s.dropTurn (.watch id), [])
    else
      ((s.setWatch id
              (.table readOnly (version + 1) (some latest) latest pending.flushed link)).dropTurn
          (.watch id),
        [.notify "session/table/changed"
            (Table.update id { Table.changes (version + 1) told latest with passed := pending }
              none)])
  | _, _ => (s, [])

def parted (s : State) (id : Id) (last : Option Table.Look) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.tabling _ host) =>
    match last with
    | some look =>
      ((s.setWatch id
              (.table true 0 none look.grid (Table.Passed.join {} look.passed)
                (Link.fresh host))).queueTurn
          (.watch id),
        [.answer id (result .done {})])
    | none => (s.setWatch id (.tabling true host), [])
  | .ready _, some (.table _ version told latest pending link) =>
    match last with
    | some look =>
      ((s.setWatch id
              (.table true version told look.grid (pending.join look.passed)
                link.drained)).queueTurn
          (.watch id),
        link.settle)
    | none =>
      ((s.setWatch id (.table true version told latest pending link.drained)).queueTurn (.watch id),
        link.settle)
  | .ready _, some (.attaching _ host) => (s.setWatch id (.attaching true host), [])
  | .ready _, some (.stream _ pending link) =>
    (s.setWatch id (.stream true pending link.drained), link.settle)
  | _, _ => (s, [])

def unwatched (s : State) (id : Id) (found : Api.Found) (said : Log String) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.asked _) | .ready _, some (.attaching ..) | .ready _, some (.tabling ..) =>
    (s.dropWatch id, [.answer id (result (neverOpened found) (foundShows found said))])
  | .ready _, some (.table _ version told latest pending link) =>
    (s.dropWatch id,
      link.settle ++
        [.notify "session/table/changed"
            (Table.update id { Table.changes (version + 1) told latest with passed := pending }
              (some (closedResult found said)))])
  | .ready _, some (.stream _ pending link) =>
    (s.dropWatch id,
      link.settle ++
        [.notify "session/output" (Output.update id pending (some (closedResult found said)))])
  | .ready _, some (.screen told latest) =>
    (s.dropWatch id,
      [.notify "session/screen/changed"
          (Screen.changed id (Screen.changes told latest) (some (closedResult found said)))])
  | .ready _, some (.history pending) =>
    (s.dropWatch id,
      [.notify "session/history/changed" (Log.changed id pending (some (closedResult found said)))])
  | _, _ => (s, [])

def replied (s : State) (id asker : Id) (answer : Except ExactJSON.RPC.Error ExactJSON.Value) :
    State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some w =>
    match w.link? with
    | some link =>
      (s.setWatch id (w.withLink (link.hear (result .done {}) asker answer).1),
        (link.hear (result .done {}) asker answer).2)
    | none => (s, [])
  | _, _ => (s, [])

def step (s : State) : Event → State × List Effect
  | .received read => received s read
  | .ended => (s, [])
  | .answered (.call ticket) found shows =>
    match s.phase with
    | .ready _ =>
      let after := answerLine ticket found shows s.pending
      ({ s with pending := after.1 }, after.2)
    | _ => (s, [])
  | .answered (.stream id) found shows =>
    match s.phase with
    | .ready _ =>
      if id ∈ s.listing then
        ({ s with listing := s.listing.erase id }, [.answer id (result found shows)])
      else (s, [])
    | _ => (s, [])
  | .opened id records =>
    match s.phase with
    | .ready _ =>
      if s.subscription = some id then
        ({ s with
            toldRecords := some records, latestRecords := some records },
          [])
      else (s, [])
    | _ => (s, [])
  | .sampled records =>
    match s.phase with
    | .ready _ =>
      if s.subscription.isSome ∧ s.told.isSome then
        ({ s with
            latestRecords := some records, queue := enqueue s.queue .table },
          [])
      else (s, [])
    | _ => (s, [])
  | .writable =>
    match s.phase, s.subscription, s.told, s.latest with
    | .ready _, some id, some told, some latest =>
      ({ s with
          toldRecords := some latest, queue := s.queue.filter (· != .table) },
        if changes told latest = [] ∧ removed told latest = [] then []
        else [.notify "sessions/changed" (changed id (changes told latest) (removed told latest))])
    | _, _, _, _ => (s, [])
  | .watched id screen left => watched s id screen left
  | .tabled id look => tabled s id look
  | .flush id => flushed s id
  | .unwatched id found said => unwatched s id found said
  | .read id bytes => readAttach s id bytes
  | .parted id last => parted s id last
  | .replied id asker answer => replied s id asker answer
  | .ticked =>
    match s.phase with
    | .ready _ => (s, if awaiting State.lines State.listings s = 0 then [] else [Effect.pending])
    | _ => (s, [])

def line (value : ExactJSON.Value) : String := (ExactJSON.Value.render value).push '\n'

def clean (text : String) : String := Linger.Display.Listing.clean text

def records (rows : List (List (String × String))) : List Record :=
  Linger.Display.Listing.records rows

def Remote.exactly {α : Type} [ExactJSON.ToValue α] [ExactJSON.FromValue α]
    (value : ExactJSON.Value) : Option α :=
  match ExactJSON.fromValue? value with
  | .ok a => if ExactJSON.toValue a == value then some a else none
  | .error _ => none

def Remote.shook (messages : List ExactJSON.Value) : Bool :=
  match (Remote.answerOf messages 1 "result").bind (Remote.exactly (α := Welcome)) with
  | some welcome =>
    versions.contains welcome.protocolVersion && Remote.floor ≤ welcome.serverInfo.build
  | none => false

def Remote.refusal (host : String) : String :=
  s!"{Linger.Target.Remote.scrub host} runs no linger this one can talk to; install the same \
    linger on both"

def answerNamed (name : String) (code : Nat) : Option Os.Answer :=
  (([.done, .notDone, .usage, .timedOut, .failed, .cannotRun, .notFound, .cancelled] ++
          (if 128 ≤ code ∧ code < 384 then
            [.stopped (code - 128).toUInt8, .saved (code - 128).toUInt8]
          else []) ++
          if code < 4294967296 then [.program code.toUInt32] else [] :
        List Os.Answer)).find?
    fun answer => answerName answer == name && answer.code.toNat == code

def Remote.answerIn (value : ExactJSON.Value) : Option (Os.Answer × Shows) :=
  (Remote.exactly value : Option Result).bind fun result =>
    (answerNamed result.answer result.code).map ((·, result.toShows))

def Remote.callAnswer (messages : List ExactJSON.Value) : Option (Os.Answer × Shows) :=
  match Remote.answerOf messages 2 "result" with
  | some result => Remote.answerIn result
  | none => if (Remote.answerOf messages 2 "error").isSome then some (.usage, {}) else none

def Remote.heard (messages : List ExactJSON.Value) (status : UInt32) : Remote.Heard :=
  if Remote.shook messages then
    match Remote.callAnswer messages with
    | some (answer, shows) => .answered answer shows
    | none => .silent
  else
    if
        status == 2 || (Remote.answerOf messages 1 "result").isSome ||
          (Remote.answerOf messages 1 "error").isSome then
      .refused
    else .silent

def Remote.answers (n : Int) (message : ExactJSON.Value) : Bool :=
  (ExactJSON.RPC.response? message).any fun read => read.1 == .integer n

def Remote.pends (message : ExactJSON.Value) : Bool :=
  (ExactJSON.RPC.notification? message).any fun note => note.1 == "serve/pending"

def Remote.keep (kept : List ExactJSON.Value) (message : ExactJSON.Value) : List ExactJSON.Value :=
  if
      (Remote.answers 1 message && !kept.any (Remote.answers 1)) ||
        (Remote.answers 2 message && !kept.any (Remote.answers 2)) then
    kept ++ [message]
  else kept

def Remote.firsts (messages : List ExactJSON.Value) : List ExactJSON.Value :=
  messages.foldl Remote.keep []

def Remote.row (host : String) (record : Record) : Record :=
  let live := (record.text? "state").getD "live" == "live"
  Linger.Display.Listing.Record.ofRow
    ([("name", record.key ++ "@" ++ host),
        ("cmd", Linger.Target.Remote.scrub ((record.text? "cmd").getD "")),
        ("state", if live then "live" else "resumable")] ++
      Linger.Display.Listing.statusFields
        (Linger.Display.Listing.rowStatus
          (.remote live ((record.text? "attention").getD "") ((record.text? "status").getD ""))))

def Remote.rows (host : String) (records : List Record) : List Record :=
  (records.filter fun record => Linger.Target.Name.accept record.key == some record.key).map
    (Remote.row host)

def Remote.record (host : String) (record : Record) : Option Record :=
  if Linger.Target.Name.accept record.key == some record.key then
    some (record.insert "name" (.text (record.key ++ "@" ++ host)))
  else none

def Remote.said (host : String) (shows : Shows) : List String :=
  (shows.said?.getD []).map fun text =>
    Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub text

def Remote.unheard (host : String) (errors : List String) : List String :=
  errors.map
      (fun line => Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub line) ++
    [(noAnswer (Linger.Target.Remote.scrub host)).message]

def Remote.overdue (method : String) (written : Bool) : Api.Found :=
  if written && !Remote.reads.contains method then .untold else .late

def Remote.overdueSays (host : String) (untold : Bool) (errors : List String) : List String :=
  errors.map
      (fun line => Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub line) ++
    [Remote.overdueWords (Linger.Target.Remote.scrub host) untold]

def Remote.deadSays (host : String) (untold : Bool) (errors : List String) : List String :=
  errors.map
      (fun line => Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub line) ++
    [Remote.deadWords (Linger.Target.Remote.scrub host) untold]

def Remote.listing (hosts : List (String × Option (List Record))) : List Record × Api.Found :=
  (hosts.flatMap fun host => (host.2.map (Remote.rows host.1)).getD [],
    if hosts.all fun host => host.2.isSome then .done else .refused)

def Remote.endingOf (fields : Record) : Option Linger.Session.Ending :=
  if fields.isEmpty then some .dismissed
  else Linger.Session.Ending.ofFields (Linger.Display.Listing.Record.fields fields)

def Remote.found (answer : Os.Answer) (shows : Shows) : Api.Found :=
  match shows.ending?.bind Remote.endingOf with
  | some ending => if ending.answer = answer then .ended ending else .heard answer
  | none => .heard answer

def Remote.outputFrames (bytes : List UInt8) : List Linger.Session.Wire.Msg :=
  (Linger.Session.Wire.inputChunks bytes).map .output

def Remote.endedText : List UInt8 :=
  [116, 104, 101, 32, 102, 97, 114, 32, 97, 116, 116, 97, 99, 104, 32, 101, 110, 100, 101, 100]

def Remote.ending (closed : ExactJSON.Value) : Linger.Session.Wire.Msg :=
  match ((Remote.exactly closed : Option Result).bind (·.ending?)).bind Remote.endingOf with
  | some (.program outcome) => .ended outcome
  | some (.saved signal) => .saved signal
  | _ => .err Remote.endedText

def Remote.text? : ExactJSON.Value → Option String
  | .string text => some text
  | _ => none

def Remote.texts? : ExactJSON.Value → Option (List String)
  | .array items => items.toList.mapM Remote.text?
  | _ => none

def Remote.relay (id : Id) (message : ExactJSON.Value) : List Linger.Session.Wire.Msg :=
  match ExactJSON.RPC.notification? message with
  | some ("session/output", params) =>
    if (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? = some id then
      let bytes :=
        match member? "data" params with
        | some (.string text) => (Base64.decode text.toList).getD []
        | _ => []
      Remote.outputFrames bytes ++
        match member? "closed" params with
        | some closed => [Remote.ending closed]
        | none => []
    else []
  | some _ => []
  | none =>
    match ExactJSON.RPC.response? message with
    | some (answered, .ok result) =>
      if answered = id then
        if (member? "answer" result).bind Remote.text? = some "done" then []
        else
          let said := ((member? "said" result).bind Remote.texts?).getD []
          let answer := ((member? "answer" result).bind Remote.text?).getD "unknown"
          [.err
              ((Linger.Target.Remote.scrub
                      (if said.isEmpty then s!"the attach was refused: {answer}"
                      else String.intercalate "; " said)).take
                  1024).copy.toUTF8.toList]
      else []
    | some (answered, .error error) =>
      if answered = id then
        let why := (error.data?.bind Remote.text?).getD error.message
        [.err ((Linger.Target.Remote.scrub why).take 1024).copy.toUTF8.toList]
      else []
    | none => []

@[expose]
def impl : Machine where
  State := State
  init := State.init
  phase := State.phase
  subscription := State.subscription
  told := State.told
  latest := State.latest
  watching := State.watching
  turns := State.turns
  client := State.client
  lines := State.lines
  listings := State.listings
  step := step
  noticeMs := Patience.noticeMs

end Linger.App.Serve
