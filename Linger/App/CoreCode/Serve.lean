module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Api
import Linger.Os.CoreCode.Answer
import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
import Linger.Display.CoreCode.Listing
import Linger.Target.CoreCode.Remote
import Terminal.CoreCode.Mediation
import Linger.Session.CoreCode.Build
public import Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
import ExactJSON.Solution.Render

public section

/-! # Linger.App.Serve — linger's operations as JSON-RPC 2.0, one message a line

`linger serve` reads JSON-RPC 2.0 messages from standard input and writes its own to standard
output, one JSON value a line (`json`, `Received`): it reads any JSON text, as ExactJSON reads it
(`Value.reader`), and writes the canonical text. Each line is answered as ExactJSON's JSON-RPC
answers it (`RPC.respond`): its envelope, its ids, its errors and its batches are JSON-RPC's, and
each call `Method.reader` reads of it is linger's to answer (`handleCall`). A connection is a state
machine (`step`): it answers `initialize`, a request of its own, with the version it chooses of
those it speaks, linger's version and its build, keeping the name the client gave, which must be
clean text (`ClientName`), and with an error any other call until the client says `initialized`, a
notification of its own; then each call of a method `methods` lists is the request of its command
line (`Call.words`, `parse`), which the shell performs as the command line does and answers with its
result (`result`): the answer the command line would exit with, its name and its code, then what
the request shows. A line's response waits for each request it performs (`Pending`), however they
finish. A subscription's request is a message of its own, whose subscription answers it. An
attach's conversation, `session/input`, `session/keys`, `session/resize` and `session/detach`
naming it by its subscription, relays its keys, its key events and its size to its daemon and ends
it (`converse`, `converseKeys`), and the reads of its connection are its stream (`readAttach`). A
table's looks are grids (`Table.render`, `tabled`), each drawn from the rows the last look kept,
anew only where the terminal holds another row (`Table.look`), which the writer sends as
serve-table 2's frames when it is free (`Table.changes`, `flushed`), comparing rows and grids with
direct calls (`Table.sameRow`, `Table.Grid.held`), and its conversation is an attach's; a read-only
attach or table refuses keys and sizes. The writer sends each update in its turn, first come, first
served (`State.turns`): a listing queues the sessions table's turn, and a watch's look, or a read of
an attach's connection, the watch's, unless it is queued already (`State.queueTurn`), and each time
nothing else waits the writer takes the first, so that it reads no screen and no grid to find an
update due. -/

namespace Linger.App.Serve

/-- What answers one of a line's calls once the handshake is done: an answer `serve` gives at once,
an error or a result, what a request found and shows (`result`), the result of the request
performed for it under this ticket, or, for a subscription's request, its subscription, which
answers it. -/
inductive Slot where
  /-- An answer given at once: an error, or the result of what was found and shown. -/
  | now (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
  /-- The result of the request performed under this ticket. -/
  | later (ticket : Nat)
  /-- The subscription the request opens, which answers it. -/
  | stream

/-- The ticket of the request a slot waits for, when it waits for one. -/
def Slot.ticket? : Slot → Option Nat
  | .later t => some t
  | _ => none

/-- A line whose response waits for the requests it performed: what it read as, and the slot of
each of its calls, in order. -/
structure Pending where
  /-- What the line read as. -/
  read : Except ExactJSON.ReadError ExactJSON.Value
  /-- The slot of each call, in order. -/
  slots : List Slot

/-- A connection's state: where its handshake stands, the subscription open, by the id of the
request that opened it, the records its subscriber was last told and the latest a listing found,
the watches of sessions' terminals it holds, each under the id of the request that asked for
it, the name its client gave in `initialize`, the lines whose responses wait for the requests they
performed, the ticket of the next such request, and the subscriptions whose listing has not answered
yet. -/
structure StateRec where
  /-- Where the handshake stands. -/
  stage : Phase := .fresh
  /-- The open subscription, by the id of the request that opened it. -/
  open? : Option Id := none
  /-- The records the subscriber was last told. -/
  toldRecords : Option (List Record) := none
  /-- The records the latest listing found. -/
  latestRecords : Option (List Record) := none
  /-- The watches, each under the id of the request that asked for it. -/
  watches : List (Id × Watch Session.Wire.Decoder) := []
  /-- The updates the writer sends when nothing else waits, in the order it takes them: each the
  turn of the sessions table, queued by a listing, or of a watch, queued by its look or by a read of
  its connection, since the writer last took it (`State.turns`). -/
  queue : List Turn := []
  /-- The name the client gave in `initialize`, once `initialize` took it; empty before. -/
  clientName : String := ""
  /-- The lines whose responses wait for the requests they performed, the latest first. -/
  pending : List Pending := []
  /-- The ticket of the next request performed for a line's call. -/
  nextTicket : Nat := 0
  /-- The subscriptions whose listing, the request `sessions/subscribe` performed, has not answered
  yet, by their id, the oldest first. -/
  listing : List Id := []

/-- A connection's state. -/
abbrev State : Type := StateRec

/-- A connection before any message. -/
def State.init : State := {}

/-- Where a connection stands in its handshake. -/
def State.phase (s : State) : Phase := s.stage

/-- The open subscription, by the id of the request that opened it. -/
def State.subscription (s : State) : Option Id := s.open?

/-- The records the subscriber was last told. -/
def State.told (s : State) : Option (List Record) := s.toldRecords

/-- The records the latest listing found. -/
def State.latest (s : State) : Option (List Record) := s.latestRecords

/-- What the connection holds for the watch with this id. -/
def State.watching (s : State) (id : Id) : Option (Watch Session.Wire.Decoder) :=
  s.watches.lookup id

/-- The updates the writer sends when nothing else waits, in the order it takes them. -/
def State.turns (s : State) : List Turn := s.queue

/-- The name the client gave in `initialize`, as which the connection performs each request
(`Effect.perform`), which only an `initialize` that takes it sets: a connection performs nothing
before it, and a later `initialize` is refused. -/
def State.client (s : State) : String := s.clientName

/-- The lines that wait, the latest first, each as the tickets of the requests performed for its
calls that have not answered yet: what `serve`'s executor counts as in flight, with the listings. -/
def State.lines (s : State) : List (List Nat) := s.pending.map (·.slots.filterMap Slot.ticket?)

/-- The subscriptions whose listing has not answered yet, by their id, the oldest first. -/
def State.listings (s : State) : List Id := s.listing

/-- Whether a client's name is one `serve` takes (`ClientName`): at most `clientNameBytes` bytes in
UTF-8, each character neither a C0 control, DEL nor a C1 control. -/
def cleanName (name : String) : Bool :=
  decide (name.toUTF8.size ≤ clientNameBytes) &&
    name.toList.all fun c =>
      decide (0x20 ≤ c.toNat) && c.toNat != 0x7F &&
        !(decide (0x80 ≤ c.toNat) && decide (c.toNat < 0xA0))

/-- The connection with the watch under `id` set to `w`. -/
def State.setWatch (s : State) (id : Id) (w : Watch Session.Wire.Decoder) : State :=
  { s with watches := s.watches.map fun entry => if entry.1 = id then (id, w) else entry }

/-- The turns `ts` with `t` last, unless they hold it: an update keeps its turn, first come, first
served, until the writer takes it. -/
def enqueue (ts : List Turn) (t : Turn) : List Turn := if t ∈ ts then ts else ts ++ [t]

/-- The connection with the turn `t` queued (`enqueue`). -/
def State.queueTurn (s : State) (t : Turn) : State := { s with queue := enqueue s.queue t }

/-- The connection without the turn `t`: the writer took it, or what it updates closed. -/
def State.dropTurn (s : State) (t : Turn) : State := { s with queue := s.queue.filter (· != t) }

/-- The connection without the watch under `id`, nor its turn. -/
def State.dropWatch (s : State) (id : Id) : State :=
  { s with
    watches := s.watches.filter fun entry => entry.1 != id,
    queue := s.queue.filter (· != .watch id) }

/-- Whether what waits for the subscriber of the attach `id` has reached `cap` bytes, so that the
attach's connection is read no further until its writer sends it: the bound that makes a reader that
does not read hold back its own attach alone, whose daemon then drops the output it has not written
and repaints the session, as it does for any client that falls behind. -/
def State.holdsBack (s : State) (id : Id) (cap : Nat) : Bool :=
  match s.watching id with
  | some (.stream _ _ pending _) => cap ≤ pending.length
  | _ => false

/-! ## Logs -/

/-- A log with `entry` appended: its last `cap` entries, and one more dropped when it held as many
already. -/
def Log.push {α : Type} (cap : Nat) (log : Log α) (entry : α) : Log α :=
  if (log.tail ++ [entry]).length ≤ cap then { log with tail := log.tail ++ [entry] }
  else { tail := (log.tail ++ [entry]).drop 1, dropped := log.dropped + 1 }

/-- A log with the entries of another after its own, as pushing each of them would leave it: the
other's entries pushed after its own, or, when the other dropped some, after a gap for each entry
it held and each the other dropped. -/
def Log.append {α : Type} (cap : Nat) (log more : Log α) : Log α :=
  more.tail.foldl (Log.push cap)
    (if more.dropped = 0 then log
    else { tail := [], dropped := log.dropped + log.tail.length + more.dropped })

/-! ## A session's terminal as rows -/

/-- The runs of equal pens in a list of pens, in order, each as long as its run. -/
def Span.runs (pens : List Terminal.Vt.Pen) : List Span :=
  pens.foldr
    (fun pen runs =>
      match runs with
      | run :: rest =>
        if run.pen = pen then { run with length := run.length + 1 } :: rest
        else ⟨1, pen⟩ :: run :: rest
      | [] => [⟨1, pen⟩])
    []

/-- **A row as a reader holds it**: its text as `capture` prints it (`Render.rowText`), and the
runs of its characters' pens (`Line.pens`). -/
def Line.of (row : Terminal.Vt.Row) : Line :=
  { text := Terminal.Render.rowText row, spans := Span.runs (Line.pens row) }

/-- **A terminal's screen as a reader holds it**: each row as `Line.of` renders it, top first, the
cursor where the terminal has it and whether it shows, and the window title as clean text. -/
def Screen.render (v : Terminal.Vt.Vt) : Screen :=
  { lines := (List.range v.rowCount).map fun y => Line.of (v.getRow y)
    cursor := { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible }
    title := Linger.Display.Listing.clean v.windowTitle }

/-- **The update from `told` to `latest`**: each line `latest` holds that `told` holds otherwise or
not at all, under its number, the numbers of the lines `told` holds and `latest` does not, and the
cursor and the title when they changed. -/
def Screen.changes (told latest : Screen) : Screen.Update :=
  { lines :=
      (latest.lines.zipIdx.filter fun (line, y) => told.lines[y]? != some line).map fun (line, y) =>
        (y, line)
    removed := (List.range told.lines.length).filter fun y => latest.lines.length ≤ y
    cursor := if told.cursor = latest.cursor then none else some latest.cursor
    title := if told.title = latest.title then none else some latest.title }

/-- The runs of neighbouring cells drawn with one pen, each cell with its pen, in order: the cells
of each run, each as long as the run of its pen. -/
def Table.runs (cells : List (Table.Pen × Table.Cell)) : List Table.Span :=
  cells.foldr
    (fun (pen, cell) runs =>
      match runs with
      | run :: rest =>
        if run.pen = pen then { run with cells := cell :: run.cells } :: rest
        else ⟨pen, [cell]⟩ :: run :: rest
      | [] => [⟨pen, [cell]⟩])
    []

/-- **A row as a table's grid holds it**: its cells, each as `Table.Cell.of` writes it, in order,
in maximal runs of one pen, each as `Table.Pen.of` writes it. -/
def Table.row (row : Terminal.Vt.Row) : List Table.Span :=
  Table.runs (row.toList.map fun c => (Table.Pen.of c.pen, Table.Cell.of c))

/-- **A terminal's screen as a table's grid**: its rows and its columns, each row as `Table.row`
renders it, top first, the cursor and the title as a reader of its screen holds them, as
`Screen.render` gives them, without rendering its lines as a reader holds them, and its modes, as
the terminal holds them (`Table.Modes.of`). -/
def Table.render (v : Terminal.Vt.Vt) : Table.Grid :=
  { rows := v.rowCount, cols := v.colCount,
    lines := (List.range v.rowCount).map fun y => Table.row (v.getRow y),
    cursor := { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible }
    title := Linger.Display.Listing.clean v.windowTitle
    modes := Table.Modes.of v.getModes }

/-- What a table's look keeps for the next: each row of the terminal it looked at, top first, with
the runs it drew of the row. -/
abbrev Table.Drawn := List (Terminal.Vt.Row × List Table.Span)

/-- **The rows of a look, from the last look's**: each row of `rows`, top first, with its runs: the
runs the last look drew of the row in its place, when it found the same row there, and the row
drawn with `draw` when it found another or none. -/
def Table.redraw (draw : Terminal.Vt.Row → List Table.Span) :
    List Terminal.Vt.Row → Table.Drawn → Table.Drawn
  | [], _ => []
  | row :: rows, [] => (row, draw row) :: Table.redraw draw rows []
  | row :: rows, (was, line) :: drawn =>
    (row, if row = was then line else draw row) :: Table.redraw draw rows drawn

/-- **A table's look, from the last look's rows**: the grid of the terminal `v`, as `Table.render`
draws it, each row's runs drawn by `Table.redraw` from the rows the last look kept, and the rows
this look keeps for the next. -/
def Table.look (drawn : Table.Drawn) (v : Terminal.Vt.Vt) : Table.Drawn × Table.Grid :=
  let rows := Table.redraw Table.row ((List.range v.rowCount).map v.getRow) drawn
  (rows,
    { rows := v.rowCount, cols := v.colCount, lines := rows.map (·.2),
      cursor := { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible }
      title := Linger.Display.Listing.clean v.windowTitle
      modes := Table.Modes.of v.getModes })

/-! ## A table's rows and grids compared with direct calls

The derived equality of a list compares its elements through a closure, which takes them owned, so
that comparing two grids the connection's threads share changed every cell's reference count, each
time atomically. These compare as the derived equalities do, each the decision of `a = b`
(`Table.sameRow_eq`, `Table.Grid.held_eq`), with direct calls only, which read their arguments
borrowed. -/

/-- Whether two colours are one, as `decide (a = b)` (`Table.Color.same_eq`). -/
def Table.Color.same : Table.Color → Table.Color → Bool
  | .own, .own => true
  | .index i, .index j => i == j
  | .rgb r g b, .rgb r' g' b' => r == r' && g == g' && b == b'
  | _, _ => false

/-- Whether two pens are one, as `decide (a = b)` (`Table.Pen.same_eq`). -/
def Table.Pen.same (a b : Table.Pen) : Bool :=
  a.attrs == b.attrs && a.fg.same b.fg && a.bg.same b.bg

/-- Whether two cells' scalars are one, in order, as `decide (a = b)` (`Table.sameScalars_eq`). -/
def Table.sameScalars : List Char → List Char → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && Table.sameScalars as bs
  | _, _ => false

/-- Whether two cells are one, as `decide (a = b)` (`Table.Cell.same_eq`). -/
def Table.Cell.same (a b : Table.Cell) : Bool :=
  a.width == b.width && Table.sameScalars a.scalars b.scalars

/-- Whether two runs' cells are one, in order, as `decide (a = b)` (`Table.sameCells_eq`). -/
def Table.sameCells : List Table.Cell → List Table.Cell → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Table.sameCells as bs
  | _, _ => false

/-- Whether two runs are one, as `decide (a = b)` (`Table.Span.same_eq`). -/
def Table.Span.same (a b : Table.Span) : Bool := a.pen.same b.pen && Table.sameCells a.cells b.cells

/-- **Whether two rows of a table are one**, as `decide (a = b)` (`Table.sameRow_eq`): their runs,
in order, each of one pen over the same cells. -/
def Table.sameRow : List Table.Span → List Table.Span → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Table.sameRow as bs
  | _, _ => false

/-- Whether a row a frame starts from, when there is one, is `line`, as `decide (was = some line)`
(`Table.heldRow_eq`). -/
def Table.heldRow : Option (List Table.Span) → List Table.Span → Bool
  | some was, line => Table.sameRow was line
  | none, _ => false

/-- Whether two grids' rows are one, top first, as `decide (a = b)` (`Table.sameLines_eq`). -/
def Table.sameLines : List (List Table.Span) → List (List Table.Span) → Bool
  | [], [] => true
  | a :: as, b :: bs => Table.sameRow a b && Table.sameLines as bs
  | _, _ => false

/-- Whether two tables' modes are one, as `decide (a = b)` (`Table.Modes.same_eq`), field by
field. -/
def Table.Modes.same (a b : Table.Modes) : Bool :=
  a.appCursor == b.appCursor && a.appKeypad == b.appKeypad &&
    a.bracketedPaste == b.bracketedPaste &&
    a.cursorBlink == b.cursorBlink &&
    a.cursorShape == b.cursorShape &&
    a.focus == b.focus &&
    a.mouse == b.mouse &&
    a.mouseEncoding == b.mouseEncoding &&
    a.reverseVideo == b.reverseVideo

/-- **Whether the grid a pane holds is `latest`**, none before the first frame, as
`decide (told = some latest)` (`Table.Grid.held_eq`): its size, its cursor, its title, its modes and
its rows. -/
def Table.Grid.held : Option Table.Grid → Table.Grid → Bool
  | some g, latest =>
    g.rows == latest.rows && g.cols == latest.cols && g.cursor.x == latest.cursor.x &&
      g.cursor.y == latest.cursor.y &&
      g.cursor.visible == latest.cursor.visible &&
      g.title == latest.title &&
      Table.Modes.same g.modes latest.modes &&
      Table.sameLines g.lines latest.lines
  | none, _ => false

/-- **The frame from `told` to `latest`**, numbered `version`: the size, the cursor, the title and
the modes of `latest`, and each row of `latest` that the rows the frame starts from on `told` hold
otherwise or not at all (`Table.Grid.base`), under its index, each row compared with
`Table.heldRow`. -/
def Table.changes (version : Nat) (told : Option Table.Grid) (latest : Table.Grid) : Table.Frame :=
  let base := Table.Grid.base told latest.rows latest.cols
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      (latest.lines.zipIdx.filter fun (line, i) => !Table.heldRow base[i]? line).map
        fun (line, i) => (i, line),
    cursor := latest.cursor, title := latest.title, modes := latest.modes }

/-- A count a frame holds: an integer at least 0. -/
def Table.count? : ExactJSON.Value → Option Nat
  | .integer n => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- A byte a colour holds: an integer from 0 to 255. -/
def Table.byte? (v : ExactJSON.Value) : Option UInt8 :=
  (Table.count? v).bind fun n => if n < 256 then some n.toUInt8 else none

/-- A Unicode scalar value a frame holds, as its number. -/
def Table.scalar? (v : ExactJSON.Value) : Option Char :=
  (Table.count? v).bind fun n => if h : n.isValidChar then some (Char.ofNatAux n h) else none

/-- A colour, read back from its JSON (`Table.Color.json`): `null`, an index or `[R, G, B]`. -/
def Table.Color.read? : ExactJSON.Value → Option Table.Color
  | .null => some .own
  | .array ⟨[r, g, b]⟩ => do
    some (.rgb (← Table.byte? r) (← Table.byte? g) (← Table.byte? b))
  | v => (Table.byte? v).map .index

/-- A pen, read back from its JSON (`Table.Pen.json`): its colours, and attributes at most 127. -/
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

/-- A cell, read back from its JSON (`Table.Cell.json`): one serve-table 2 admits, one column or two
with a base scalar and its marks, or none with no scalar (`Table.Cell.Admitted`). -/
def Table.Cell.read? : ExactJSON.Value → Option Table.Cell
  | .array ⟨width :: scalars⟩ => do
    let width ← Table.count? width
    let scalars ← scalars.mapM Table.scalar?
    if width = 0 ∧ scalars = [] ∨ (width = 1 ∨ width = 2) ∧ scalars ≠ [] then
      some { width, scalars }
    else
      none
  | _ => none

/-- A run, read back from its JSON (`Table.Span.json`): its pen and its cells. -/
def Table.Span.read? : ExactJSON.Value → Option Table.Span
  | .array ⟨[pen, .array cells]⟩ => do
    let pen ← Table.Pen.read? pen
    let cells ← cells.toList.mapM Table.Cell.read?
    some { pen, cells }
  | _ => none

/-- A row a frame carries, read back from its JSON (`Table.rowJson`): its index and its runs. -/
def Table.rowRead? : ExactJSON.Value → Option (Nat × List Table.Span)
  | .array ⟨[index, .array spans]⟩ => do
    let index ← Table.count? index
    let spans ← spans.toList.mapM Table.Span.read?
    some (index, spans)
  | _ => none

/-- A row of the history a frame carries, read back from its JSON: its runs. -/
def Table.lineRead? : ExactJSON.Value → Option (List Table.Span)
  | .array spans => spans.toList.mapM Table.Span.read?
  | _ => none

/-- **The modes a frame carries, read back** from their JSON (`Table.Modes.json`): each under its
key, in increasing order, when serve-table 2 admits them: a cursor shape at most 6, a mouse
tracking a terminal tracks (`Terminal.Vt.Ref.Tracking`) and a coding of its reports. -/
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

/-- **What a frame carries of its session's history, read back** from its JSON: how many of the
newest rows held to drop, how many rows before those it carries were dropped, whether a pane drops
what it holds first, how many rows the history holds and the rows that follow, each as
`Table.lineRead?` reads it, when serve-table 2 admits them: at most `Table.lengthCap` rows held and
as many dropped, at most `historyCap` carried, and no more counted than held. -/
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

/-- A clipboard write a frame carries, read back from its JSON (`Table.Clip.json`): `null` for one
too long to hold, and else its selection and its data, when serve-table 2 admits it
(`Table.Clip.Admitted`). -/
def Table.clipRead? : ExactJSON.Value → Option (Option Terminal.Mediation.Clip)
  | .null => some none
  | .array ⟨[.string selection, .string data]⟩ =>
    if
        (∀ ch ∈ selection.toList ++ data.toList, 0x20 ≤ ch.toNat ∧ ch.toNat < 0x7F ∧ ch ≠ '?') ∧
          data.length ≤ Terminal.Mediation.holdCap then
      some (some { selection, data })
    else none
  | _ => none

/-- **The clipboard writes a frame carries, read back** from their JSON: how many were dropped and
the writes, each as `Table.clipRead?` reads it, at most `Table.clipCap` of them. -/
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

/-- **A frame, read back** from serve-table 2's `screen/changed` params, or from an update of a
table, whose other members it reads past: its number, its size, the rows it carries, the cursor,
the title, the modes and what passed, the history's edit and the clipboard writes, when serve-table
2 admits it (`Table.Admits`): its rows and its columns each at most 1000, each row it carries one
of the grid's, and its modes, its history and its writes as their readers admit them; none for
params that are no such frame. -/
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

/-- Feed output to a mirror of a terminal whose history is empty, and keep it empty: the mirror
after `bytes`, and `left` with the rows they pushed into its history, oldest first, each as
`Line.of` renders it, kept as a log of at most `historyCap` lines does (`Log.push`). A byte that
pushes no row leaves the history empty; one that pushes rows pushes at most as many as the screen
has, all of which an empty history keeps, and the mirror after it is the one `Vt.observe` gives,
its history emptied. -/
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

/-- **The request of a call**, its command line's, as the spec reads it (`Call.requestOf`): the
request `Api.parse` reads from the words of the command line the call is (`Call.words`), with the
standard input it gives (`Call.input`); for a call whose words its command line does not take, or
whose `data` is no base64, why it is refused. -/
def Call.request? (call : Call) : Except String (Api.Request × List UInt8) :=
  Call.requestOf Api.parse call

/-- An answer's result: its name and its code, and what `shows` shows. -/
def answered (answer : Os.Answer) (shows : Shows) : Result :=
  { toShows := shows, answer := answerName answer, code := answer.code.toNat }

/-- **The result of a performed request**: the answer the command line exits with for what it
found (`Api.answer`), its name and its code, then what it shows. -/
def result (found : Api.Found) (shows : Shows) : ExactJSON.Value :=
  ExactJSON.toValue (answered (Api.answer found) shows)

/-- `sessions/unsubscribe` of the subscription `key` names: the sessions table's, a watch's, or both
when they share the id, each closed, with its turn; a watch, an attach or a table not answered yet
is answered `done`, as a detach ends an attach, and every control an open one's link awaits is
answered that its daemon did not confirm it or that its host gave no answer (`Link.settle`). A key
that names none is refused. -/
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

/-- What a watch's request asks for, read-only or not, of a session on `host` or on this one: an
attach for `session/attach`, a table for `session/table`, and otherwise a watch of a history, for
`session/history`, or of a screen. -/
def Watch.asking (method : String) (readOnly : Bool) (host : Option String) :
    Watch Session.Wire.Decoder :=
  if method = "session/attach" then .attaching readOnly host
  else
    if method = "session/table" then .tabling readOnly host {}
    else .asked (method = "session/history")

/-- The host of the session a call's attach or table reaches, as its target names it after its
first `@` (`targetHost`), as the command line reaches it (`targetHost_parseTarget`); none for any
other call. -/
def Call.host : Call → Option String
  | .attach p => targetHost p.name
  | .table p => targetHost p.name
  | _ => none

/-- Whether a method opens a subscription: `sessions/subscribe`, a table of the sessions' records,
and the watches of a session's terminal, `session/screen`, `session/history`, `session/attach` and
`session/table`. -/
def subscribes (method : String) : Bool :=
  method = "sessions/subscribe" || method = "session/screen" || method = "session/history" ||
    method = "session/attach" ||
    method = "session/table"

/-- What a connection does with a call of a method `methods` lists, the command line's request
`req` with the standard input `bytes`, of a session on `host` or on this one, which it performs as
its client: a subscription's request, alone with its id (`ctx`), opens the sessions table, which
has told nothing and has no turn yet, when the connection holds no subscription and no watch under
the id, or asks for a watch or an attach under the id, when it holds fewer than `maxWatches`
watches and no subscription and no watch under the id, and is refused otherwise; any other call is
performed under the next ticket, unless the line has performed as many as `limit` allows already,
when it is refused. -/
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

/-- **A control of a writable attach or table of this host's session**, the watch `w` under `key`,
whose controls its daemon has yet to confirm are `near`, the control a request alone with its id, a
notification of its own, or in a batch, as `ctx` says, its messages `messages`: a request of no
message is answered `done` at once; any other, while fewer than `awaitCap` controls await, goes on
the connection, followed by an `info` when none is in flight there (`Near.fence`), and is answered
once its daemon answered an `info` that went after it (`Link.heard`), which the daemon does only
once it stepped it, one of keys (`Near.keyed`) as what the daemon told it dropped says; at the cap
it is refused (`nearFull`) and nothing is written; a notification goes on the connection and awaits
nothing; and a control in a batch is refused (`controlAlone`), since the batch's response would wait
on its daemon. -/
def fence (s : State) (ctx : Option (Option Id)) (key : Id) (w : Watch Session.Wire.Decoder)
    (near : Near) (messages : List Session.Wire.Msg) : State × List Effect × Slot :=
  match ctx with
  | some (some n) =>
    if messages = [] then (s, [], .now (.ok (.done, {})))
    else
      if (near.fenced ++ near.waiting).length < awaitCap then
        (s.setWatch key (w.withLink (.near (near.took n (Near.keyed messages)))),
          [.relay key (some n) (messages ++ near.fence)], .stream)
      else (s, [], .now (.error nearFull))
  | some none => (s, [.relay key none messages], .now (.ok (.done, {})))
  | none => (s, [], .now (.error (refused controlAlone)))

/-- **A control of a writable attach or table over a bridge to a host**, `far`, the watch `w`
under `key`, the control a request alone with its id, a notification of its own, or in a batch, as
`ctx` says, its messages `messages`: a request of no message is answered `done` at once, as a local
one is; any other, when the requests the bridge awaits and its own number at most `awaitCap`, is
forwarded, its messages written on the bridge as requests, and answered once the host answered
each (`Far.hear`), the watch awaiting it last; past that, it is refused (`farFull`) and nothing is
written, so that the host, whose cap is as many, answers each request in turn, and a host that
does not answer holds back no attach or table but its own; a notification is forwarded as
notifications, which await nothing; and a control in a batch is refused (`controlAlone`), since the
batch's response would wait on the host's answers. -/
def forward (s : State) (ctx : Option (Option Id)) (key : Id) (w : Watch Session.Wire.Decoder)
    (far : Far) (messages : List Session.Wire.Msg) : State × List Effect × Slot :=
  match ctx with
  | some (some n) =>
    if messages = [] then (s, [], .now (.ok (.done, {})))
    else
      if (far.awaiting.map (·.owed)).sum + messages.length ≤ awaitCap then
        (s.setWatch key
            (w.withLink
              (.far
                { far with
                  awaiting := far.awaiting ++ [{ asker := n, owed := messages.length }] })),
          [.forward key (some n) messages], .stream)
      else (s, [], .now (.error (farFull far.host)))
  | some none => (s, [.forward key none messages], .now (.ok (.done, {})))
  | none => (s, [], .now (.error (refused controlAlone)))

/-- **A request of an attach's or a table's conversation**, of the attach or the table `key` names,
held as `ctx` says, with the messages it writes on its connection, or why its params are not taken:
`session/input` writes its keys on the connection and `session/resize` its terminal's size, as an
attach client does, and `session/detach` (`detach`) ends it, as an attach client's leaving does,
answering one not answered yet `done`, and every control an open one's link awaits that its daemon
did not confirm or its host did not answer (`Link.settle`); each is answered `done`, a local one's
once its daemon confirmed it (`fence`), and one over a bridge to a host once the host answered it
(`forward`), a read-only one refuses the keys and the size (`readOnlyRefused`) and writes nothing,
and one that names no attach or table open is refused. -/
def converse (s : State) (ctx : Option (Option Id)) (key : Id) (detach : Bool)
    (messages : Except String (List Session.Wire.Msg)) : State × List Effect × Slot :=
  match messages with
  | .error why => (s, [], .now (.error (ExactJSON.RPC.invalidParams why)))
  | .ok messages =>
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
          else
            match link with
            | .far far => forward s ctx key w far messages
            | .near near => fence s ctx key w near messages
      | _, _ => (s, [], .now (.error noSuchSubscription))
    | none => (s, [], .now (.error noSuchSubscription))

/-- The groups of key events a control forwards to a host, each a keys message on a line of its
own, a request's (`asks`) or a notification's: the events as they came, when they are any and their
line fits the host's `lineCap` (`Far.fits`), and else each alone. -/
def Far.groups (asks : Bool) (events : List Input.Event) : List (List Input.Event) :=
  if !events.isEmpty && Far.fits asks (Far.keysLine events) then [events]
  else events.map fun e => [e]

/-- **`session/keys` of an attach's or a table's conversation**, of the attach or the table `key`
names, held as `ctx` says, of the events `Stroke.events?` reads, or why its params are not taken
(`unreadStroke`): to a writable one over a bridge to a host, a request whose every event's line
fits the host's `lineCap` as a request (`Far.fits`) is forwarded in groups of events each on a line
that fits (`Far.groups`), and one with an event whose line alone would not is refused as invalid
params (`keysTooLong`); a notification is forwarded so too, or else dropped, and one in a batch is
refused (`controlAlone`); every other is a control of its keys messages, each of which fits a frame
(`Wire.keyFrames`), as `converse` takes it. -/
def converseKeys (s : State) (ctx : Option (Option Id)) (key : Id) (strokes : List Stroke) :
    State × List Effect × Slot :=
  match Stroke.events? strokes with
  | none => (s, [], .now (.error (ExactJSON.RPC.invalidParams unreadStroke)))
  | some events =>
    match s.watching key with
    | some w =>
      match w.converses, w.link? with
      | some false, some (.far far) =>
        match ctx with
        | some asker =>
          if events.all fun e => Far.fits asker.isSome (Far.keysLine [e]) then
            forward s ctx key w far
              ((Far.groups asker.isSome events).map fun g => .keys (g.map .event))
          else
            if asker.isSome then (s, [], .now (.error (ExactJSON.RPC.invalidParams keysTooLong)))
            else (s, [], .now (.ok (.done, {})))
        | none => (s, [], .now (.error (refused controlAlone)))
      | _, _ => converse s ctx key false (.ok (Session.Wire.keyFrames events))
    | none => converse s ctx key false (.ok (Session.Wire.keyFrames events))

/-- The keys `session/input`'s `data` encodes in base64, as the input frames `send` cuts
(`Wire.inputFrames`), or why not. -/
def keyFrames (data : String) : Except String (List Session.Wire.Msg) :=
  match Base64.decode data.toList with
  | some bytes => .ok (Session.Wire.inputFrames bytes)
  | none => .error notBase64

/-- `session/resize`'s size of an attach's terminal, one the emulator keeps as it is, as `resize`
takes it, or why not. -/
def sizeFrames (cols rows : Nat) : Except String (List Session.Wire.Msg) :=
  if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
    .ok [.resize cols.toUInt32 rows.toUInt32]
  else .error sizeRange

/-- What a ready connection does with a call: `sessions/unsubscribe`, the requests of an attach's
conversation, which name the attach by its subscription (`converse`, `converseKeys`), and each
method `methods` lists, performed as its command line's request (`Call.request?`, `performs`). -/
def readyCall (ctx : Option (Option Id)) (limit : Nat) (s : State) :
    Method → State × List Effect × Slot
  | .«sessions/unsubscribe» key => unsubscribe s key
  | .«session/input» data key => converse s ctx key false (keyFrames data)
  | .«session/keys» strokes key => converseKeys s ctx key strokes
  | .«session/resize» cols none rows (some key) => converse s ctx key false (sizeFrames cols rows)
  | .«session/detach» none (some key) => converse s ctx key true (.ok [])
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

/-- **The handshake**, a call of a message of its own, a request with an id (`some`) or a
notification (`none`), as `asked` says: `initialize`, a request, before anything else, keeps the
name its client gave, when it is clean text, and chooses the version it asked for, when `serve`
speaks it, which its result, the welcome, names; `initialized`, a notification, after it, makes the
connection ready. -/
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

/-- **What a connection does with a call** that is no handshake of its own, the line holding it as
`ctx` says, its requests performed under tickets below `limit`: the handshake's calls are refused,
since each must be a message of its own, and, once the connection is ready, any other call is
handled (`readyCall`); before, it is refused. -/
def handleCall (ctx : Option (Option Id)) (limit : Nat) (s : State) :
    Method → State × List Effect × Slot
  | .initialize .. | .initialized => (s, [], .now (.error (refused alone)))
  | m =>
    match s.phase with
    | .ready _ => readyCall ctx limit s m
    | _ => (s, [], .now (.error notInitialized))

/-- A line's calls, each handled in turn (`handleCall`), from `s`: the state after them, what they
do, in order, and each call's slot, in order. -/
def handleCalls (ctx : Option (Option Id)) (limit : Nat) :
    State → List Method → State × List Effect × List Slot
  | s, [] => (s, [], [])
  | s, m :: ms =>
    let first := handleCall ctx limit s m
    let rest := handleCalls ctx limit first.1 ms
    (rest.1, first.2.1 ++ rest.2.1, first.2.2 :: rest.2.2)

/-- The answer a slot holds, when it holds one: its error, or the result of what was found and
shown (`result`). -/
def Slot.answer? : Slot → Option (Except ExactJSON.RPC.Error ExactJSON.Value)
  | .now (.ok (found, shows)) => some (.ok (result found shows))
  | .now (.error e) => some (.error e)
  | _ => none

/-- Whether a slot waits for a performed request. -/
def Slot.waits : Slot → Bool
  | .later _ => true
  | _ => false

/-- Whether a slot is a subscription's. -/
def Slot.streams : Slot → Bool
  | .stream => true
  | _ => false

/-- A slot once the request performed under `ticket` answered, finding `found` and showing `shows`.
-/
def Slot.fill (ticket : Nat) (found : Api.Found) (shows : Shows) : Slot → Slot
  | .later t => if t = ticket then .now (.ok (found, shows)) else .later t
  | slot => slot

/-- Whether a line waits for the request performed under `ticket`. -/
def Pending.holds (ticket : Nat) (p : Pending) : Bool :=
  p.slots.any fun
    | .later t => t == ticket
    | _ => false

/-- The response JSON-RPC gives a line whose calls all answered, each with its slot's answer. -/
def Pending.response (p : Pending) : Option ExactJSON.Value :=
  respondIn Method.reader p.read (p.slots.filterMap Slot.answer?)

/-- What a connection does with a line, read as `read`, that is no handshake of its own: each call
`Method.reader` reads of it is handled in turn (`handleCalls`), the line holding it alone or in a
batch, performing at most `maxAsks` requests; then, unless a subscription answers it, its response
is the one JSON-RPC gives it (`respondIn`), each call answered with its slot's answer: at once, when
every call answered, or else once each request it performed answered (`answerLine`). -/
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

/-- **What a connection does with a line**, read as `read`: the handshake's call, a message of its
own, is answered as `greet` answers it, and the response is the one JSON-RPC gives the line
(`respondIn`); any other line is handled as `handleLine` handles it. -/
def received (s : State) (read : Except ExactJSON.ReadError ExactJSON.Value) :
    State × List Effect :=
  match single read, Calls Method.reader read with
  | some asked, [m] =>
    if m.greets then
      ((greet s asked m).1,
        (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond)
    else handleLine s read
  | _, _ => handleLine s read

/-- The lines that wait, the latest first, once the request performed under `ticket` answered,
finding `found` and showing `shows`: the latest line that waits for it holds what it found and
shows in its call's slot, and, once every one of its calls answered, writes its response and waits
no more. -/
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

/-- The record of how a session ended that a request found, when it found that it ended: the record
`ls` gives of it (`Session.endingFields`). -/
def endingRecord : Api.Found → Option Record
  | .ended ending => (Linger.Display.Listing.records [Linger.Session.endingFields ending]).head?
  | _ => none

/-- What a result shows of a log of what a request said: its last lines, as clean text, and how
many before them it dropped. -/
def saidShows (said : Log String) : Shows :=
  { said? := some (said.tail.map Linger.Display.Listing.clean), saidDropped? := some said.dropped }

/-- What a call's result shows of what its request found and said: what it said (`saidShows`) and
how a session it found ended (`endingRecord`). -/
def foundShows (found : Api.Found) (said : Log String) : Shows :=
  { saidShows said with ending? := endingRecord found }

/-- How a watch ended, which a watch not answered yet answers its request with and an open one
gives as its last update's `closed`: the answer the command line exits with for what the watch
found, its name and its code, and what a call's result shows of what it found and its request said
(`foundShows`). -/
def closedResult (found : Api.Found) (said : Log String) : Result :=
  answered (Api.answer found) (foundShows found said)

/-- What a connection does with a watch's look: the first one answers the watch's request, a
screen's with the screen and a history's with nothing, and holds what it found, and a later one
replaces a screen's latest look, or adds the lines that left to a history's log, and sends
nothing; each queues the watch's turn (`State.queueTurn`). -/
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

/-- The params of `session/output`: the subscription it updates, the id of the request that opened
the attach, the bytes it carries, as base64 `data` (`Base64.encode`), and, on its last update,
how the attach ended. -/
def Output.update (id : Id) (bytes : List UInt8) (closed : Option Result := none) :
    ExactJSON.Value :=
  ExactJSON.toValue
    ({ closed? := closed, data := Base64.encode bytes, subscription := id } : Output)

/-- The params of `session/screen/changed` of an update: the subscription it updates, the lines
that changed, each under its number, the numbers of the lines that went, the cursor and the title
when they changed, and, on its last update, how the watch ended. -/
def Screen.changed (id : Id) (u : Screen.Update) (closed : Option Result := none) :
    ExactJSON.Value :=
  ExactJSON.toValue
    ({ closed? := closed, cursor? := u.cursor, removed := u.removed,
       rows := u.lines.map fun (y, line) => line.row y, subscription := id, title? := u.title } :
      ScreenChanged)

/-- The params of `session/history/changed` of a log: the subscription it updates, the lines that
left the screen, oldest first, how many before them it dropped, and, on its last update, how the
watch ended. -/
def Log.changed (id : Id) (log : Log Line) (closed : Option Result := none) : ExactJSON.Value :=
  ExactJSON.toValue
    ({ closed? := closed, dropped := log.dropped, lines := log.tail.map Line.scrolled,
       subscription := id } :
      HistoryChanged)

/-- The params of `sessions/changed`: the records that replace those under their keys, the keys
that go, and the subscription it updates. -/
def changed (id : Id) (records : List Record) (gone : List String) : ExactJSON.Value :=
  ExactJSON.toValue ({ records, removed := gone, subscription := id } : Changed)

/-- What an attach found when the first of `messages` that ends it (`Wire.Msg.ends`) did, as an
attach client reads it: how the program ended, the status of an older daemon's report, that a
signal saved the session, or, for a refusal or none, `refused`. -/
def stopFound (messages : List Session.Wire.Msg) : Api.Found :=
  match messages.find? Session.Wire.Msg.ends with
  | some (.ended outcome) => .ended (.program outcome)
  | some (.exited status) => .status status
  | some (.saved signal) => .ended (.saved signal)
  | _ => .refused

/-- What a read of an attach's connection does, the attach, read-only or not, holding the decoder
`dec` and `pending` for its subscriber, and its link `link`: the messages the read's bytes end
decode (`Wire.Decoder.feed`) add the bytes an attach client writes of them (`Wire.shown`) after what
waits, queue the attach's turn (`State.queueTurn`) and answer the controls they confirm
(`Link.heard`); when one of them ends the attach it answers every other control its link awaits
that its daemon did not confirm or its host did not answer (`Link.settle`), sends what waits as the
stream's last update, with `closed`, what the attach found and what its request said as of the
read, `said`, and holds the attach no more, and when the framing breaks, where an attach client
writes nothing of the read and loses the connection, it answers every control its link awaits so
and sends what waited so, `closed` with `refused` and `said`. -/
def streamed (s : State) (id : Id) (readOnly : Bool) (link : Link) (dec : Session.Wire.Decoder)
    (pending bytes : List UInt8) (said : Log String) : State × List Effect :=
  let decoded := dec.feed bytes
  if decoded.1.errored then
    (s.dropWatch id,
      link.settle ++
        [.notify "session/output" (Output.update id pending (some (closedResult .refused said)))])
  else
    let waiting := pending ++ Session.Wire.shown decoded.2
    let heard := link.heard (result .done {}) id decoded.2
    if decoded.2.any Session.Wire.Msg.ends then
      (s.dropWatch id,
        heard.2 ++ heard.1.settle ++
          [.notify "session/output"
              (Output.update id waiting (some (closedResult (stopFound decoded.2) said)))])
    else
      ((s.setWatch id (.stream readOnly decoded.1 waiting heard.1)).queueTurn (.watch id), heard.2)

/-- **The read a screen an attach shows is**, as a daemon sends an attach its repaint: the screen's
bytes as output frames, each holding at most a frame's worth (`Wire.inputChunks`), in order. -/
def paint (screen : List UInt8) : List UInt8 :=
  ((Linger.Session.Wire.inputChunks screen).map Linger.Session.Wire.Msg.output).flatMap
    Linger.Session.Wire.encode

/-- What a connection does with a read of an attach's or a table's connection, the attach's request
having said `said` as of the read: an attach's first answers its request `done` and opens its link,
which awaits nothing yet, to its host's session when its session is a host's, and each is
`streamed`; a table's feeds its decoder, and, once the table is open, answers the controls its
messages confirm (`Link.heard`), or, when the framing breaks, every control its link awaits that its
daemon did not confirm or its host did not answer (`Link.settle`), its link awaiting nothing
more. -/
def readAttach (s : State) (id : Id) (bytes : List UInt8) (said : Log String) :
    State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.attaching readOnly host) =>
    ((streamed s id readOnly (Link.fresh host) {} [] bytes said).1,
      .answer id (result .done {}) :: (streamed s id readOnly (Link.fresh host) {} [] bytes said).2)
  | .ready _, some (.stream readOnly dec pending link) =>
    streamed s id readOnly link dec pending bytes said
  | .ready _, some (.tabling readOnly host dec) =>
    (s.setWatch id (.tabling readOnly host (dec.feed bytes).1), [])
  | .ready _, some (.table readOnly version told latest pending dec link) =>
    if (dec.feed bytes).1.errored then
      (s.setWatch id (.table readOnly version told latest pending (dec.feed bytes).1 link.drained),
        link.settle)
    else
      (s.setWatch id
          (.table readOnly version told latest pending (dec.feed bytes).1
            (link.heard (result .done {}) id (dec.feed bytes).2).1),
        (link.heard (result .done {}) id (dec.feed bytes).2).2)
  | _, _ => (s, [])

/-- What a connection does with a table's look: the first answers the table's request `done` and
holds the grid it found and what passed with it, whose subscriber holds none yet, and opens its
link, which awaits nothing yet, to its host's session when its session is a host's, and a later one
replaces the latest grid, keeps what passed after what waits (`Table.Passed.join`) and sends
nothing; either queues the table's turn (`State.queueTurn`). -/
def tabled (s : State) (id : Id) (look : Table.Look) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.tabling readOnly host dec) =>
    ((s.setWatch id
            (.table readOnly 0 none look.grid (Table.Passed.join {} look.passed) dec
              (Link.fresh host))).queueTurn
        (.watch id),
      [.answer id (result .done {})])
  | .ready _, some (.table readOnly version told _ pending dec link) =>
    ((s.setWatch id
            (.table readOnly version told look.grid (pending.join look.passed) dec link)).queueTurn
        (.watch id),
      [])
  | _, _ => (s, [])

/-- What a free writer sends a watch at its turn: a screen's changes since what its subscriber was
last told, when any, a history's lines and drops since its last update, when any, the bytes waiting
for an attach's subscriber, when any, or a table's next frame, from the grid its subscriber holds
to the latest, with what passed since its last, when the grids differ or something passed
(`Table.Grid.held`, `Table.changes`, `Table.Passed.isEmpty`), without reading a grid to find whether
a table has one due; then it has told them, and the watch's turn is taken (`State.dropTurn`), which
is all its flush does when a table's two grids are one and nothing passed. -/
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
  | .ready _, some (.stream readOnly dec pending link) =>
    ((s.setWatch id (.stream readOnly dec [] link)).dropTurn (.watch id),
      if pending = [] then [] else [.notify "session/output" (Output.update id pending)])
  | .ready _, some (.table readOnly version told latest pending dec link) =>
    if Table.Grid.held told latest && pending.isEmpty then (s.dropTurn (.watch id), [])
    else
      ((s.setWatch id
              (.table readOnly (version + 1) (some latest) latest pending.flushed dec
                link)).dropTurn
          (.watch id),
        [.notify "session/table/changed"
            (Table.update id { Table.changes (version + 1) told latest with passed := pending }
              none)])
  | _, _ => (s, [])

/-- What a connection does when the connection an attach or a table converses over parted, which
carries, for a table, the last look its session's program left, when there is one: the attach or
the table converses read-only from then on, so nothing more reaches its session, and an open one
answers every control its link awaits that its daemon did not confirm or its host did not answer
(`Link.settle`), its link awaiting nothing more; a table not answered yet takes that look as its
first, which answers its request, and an open one as its latest, keeping what passed after what
waits, each a look, which queues the table's turn (`State.queueTurn`); and it sends nothing else. -/
def parted (s : State) (id : Id) (last : Option Table.Look) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.tabling _ host dec) =>
    match last with
    | some look =>
      ((s.setWatch id
              (.table true 0 none look.grid (Table.Passed.join {} look.passed) dec
                (Link.fresh host))).queueTurn
          (.watch id),
        [.answer id (result .done {})])
    | none => (s.setWatch id (.tabling true host dec), [])
  | .ready _, some (.table _ version told latest pending dec link) =>
    match last with
    | some look =>
      ((s.setWatch id
              (.table true version told look.grid (pending.join look.passed) dec
                link.drained)).queueTurn
          (.watch id),
        link.settle)
    | none =>
      ((s.setWatch id (.table true version told latest pending dec link.drained)).queueTurn
          (.watch id),
        link.settle)
  | .ready _, some (.attaching _ host) => (s.setWatch id (.attaching true host), [])
  | .ready _, some (.stream _ dec pending link) =>
    (s.setWatch id (.stream true dec pending link.drained), link.settle)
  | _, _ => (s, [])

/-- What a connection does when a watch ends: one not answered yet is answered with what it found
and what its request said, as a call's result shows them (`foundShows`); an open one answers every
control its link awaits that its daemon did not confirm or its host did not answer (`Link.settle`)
and sends its last update, a table's its next frame, with `closed`, what it found and what its
request said (`closedResult`); and it holds the watch no more. -/
def unwatched (s : State) (id : Id) (found : Api.Found) (said : Log String) : State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some (.asked _) | .ready _, some (.attaching ..) | .ready _, some (.tabling ..) =>
    (s.dropWatch id, [.answer id (result found (foundShows found said))])
  | .ready _, some (.table _ version told latest pending _ link) =>
    (s.dropWatch id,
      link.settle ++
        [.notify "session/table/changed"
            (Table.update id { Table.changes (version + 1) told latest with passed := pending }
              (some (closedResult found said)))])
  | .ready _, some (.stream _ _ pending link) =>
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

/-- What a connection does with a host's answer of the oldest request forwarded on the bridge of
the attach or the table `id` (`Event.replied`): it takes it for the control that request came of,
which, once the host answered every request of the control, it answers (`Far.hear`); a watch with
no bridge takes nothing. -/
def replied (s : State) (id : Id) (answer : Except ExactJSON.RPC.Error ExactJSON.Value) :
    State × List Effect :=
  match s.phase, s.watching id with
  | .ready _, some w =>
    match w.far? with
    | some far =>
      (s.setWatch id (w.withLink (.far (Far.hear (result .done {}) far answer).1)),
        (Far.hear (result .done {}) far answer).2)
    | none => (s, [])
  | _, _ => (s, [])

/-- **What a connection does with an event.** Before it is ready it writes nothing but responses
whose only results are `initialize`'s, and performs nothing, and it sends `sessions/changed` only to
the open subscription (`serve_is_jsonrpc`); each line is answered as JSON-RPC answers it, once the
requests it performed answered, and each request once (`serve_is_jsonrpc`, `lines_bounded`), the
input's end changing nothing and writing nothing; a listing's records replace the latest it holds
and send nothing, and each time the writer is free it sends the records that differ from those it
last told the subscriber, and the keys that went, when any do (`subscriptions_exact`); a read of an
attach's connection keeps what an attach client would write of it for the attach's subscriber
(`subscriptions_exact`); a table's look replaces its latest grid, which the writer sends as the next
frame when it is free (`table_follows`); the writer takes the updates in their turn, first come,
first served (`updates_in_turn`); and the clock's tick changes nothing, and writes, once the
connection is ready and has yet to answer a request, that it still works on its requests
(`pending_noticed`). -/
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
  | .read id bytes said => readAttach s id bytes said
  | .parted id last => parted s id last
  | .replied id answer => replied s id answer
  | .ticked =>
    match s.phase with
    | .ready _ => (s, if awaiting State.lines State.listings s = 0 then [] else [Effect.pending])
    | _ => (s, [])

/-! ## Lines -/

/-- **The line `serve` writes for a value**: its JSON text (`Value.render`), which holds no C0
control, DEL, C1 control, U+2028 or U+2029 as itself (ExactJSON's `render_no_control`), so no
newline, then one. -/
def line (value : ExactJSON.Value) : String := (ExactJSON.Value.render value).push '\n'

/-- Text as `serve` sends it: every control character, C0, DEL and C1, as U+FFFD, as listings and
`info` records give it (`Render.textChar`). -/
def clean (text : String) : String := Linger.Display.Listing.clean text

/-- Listing rows as `serve` sends them: their records, each key and value clean text
(`Listing.records`). -/
def records (rows : List (List (String × String))) : List Record :=
  Linger.Display.Listing.records rows

/-! ## Remote hosts through `serve`

A command on a remote session calls its host's `serve` with the method and params of its request
there (`Remote.call`), after the handshake (`Remote.lines`), and reads the host's answer of what
the host wrote (`Remote.heard`): the answer of the call, by name and code (`answerNamed`), with the
members of its result; a host that refused `serve` with a usage answer, as a linger from before it
does, is refused. A send's answer of a host whose `send` answers `done` whatever its session's
daemon dropped is no confirmation (`Remote.sendUncounted`), nor are the answers of a control's keys
of a host whose `serve` answers them so (`Remote.keysUncounted`, `Remote.taken`). A remote attach
relays the host's stream to an attach client as frames (`Remote.relay`) and the client's keys and
size as the attach's conversation, notifications, which await no answer, to a host of
`Remote.fencedBuild` or later (`Remote.fenced`) and requests to an older one (`Remote.up`), and its
leaving as a request. -/

/-- **A host's reply read exactly as a type writes it**: what the type's codec reads of the value,
when writing that writes the value back; none otherwise, as for a member the type does not see, so
that linger takes a host's answer only when it is exactly what one of linger's builds writes. -/
def Remote.exactly {α : Type} [ExactJSON.ToValue α] [ExactJSON.FromValue α]
    (value : ExactJSON.Value) : Option α :=
  match ExactJSON.fromValue? value with
  | .ok a => if ExactJSON.toValue a == value then some a else none
  | .error _ => none

/-- Whether a host's `serve` shook hands (`Remote.Shook`): its result of `initialize` is exactly a
`Welcome` of a version this linger speaks. -/
def Remote.shook (messages : List ExactJSON.Value) : Bool :=
  match (Remote.answerOf messages 1 "result").bind (Remote.exactly (α := Welcome)) with
  | some welcome => versions.contains welcome.protocolVersion
  | none => false

/-- Whether a host's `serve` shook hands (`Remote.shook`) as a build of `Remote.fencedBuild` or
later, as its welcome's `serverInfo` names its build. -/
def Remote.fenced (messages : List ExactJSON.Value) : Bool :=
  match (Remote.answerOf messages 1 "result").bind (Remote.exactly (α := Welcome)) with
  | some welcome =>
    versions.contains welcome.protocolVersion && Remote.fencedBuild ≤ welcome.serverInfo.build
  | none => false

/-- **The build of a host's `serve` on which linger refuses an attach or a table of `serve`'s**: a
writable one on a host that shook hands (`Remote.shook`) as a build before `Remote.fencedBuild`,
whose `serve` answers a control `done` once it wrote it, which `serve` would relay as its own; none
for a read-only one, or a host of a later build (`Remote.Stale`). -/
def Remote.refusing (readOnly : Bool) (messages : List ExactJSON.Value) : Option Nat :=
  if readOnly then none
  else
    match (Remote.answerOf messages 1 "result").bind (Remote.exactly (α := Welcome)) with
    | some welcome =>
      if
          versions.contains welcome.protocolVersion ∧
            welcome.serverInfo.build < Remote.fencedBuild then
        some welcome.serverInfo.build
      else none
    | none => none

/-- What linger says of a host whose `serve` is of the build `build`, before
`Remote.fencedBuild`, as it refuses a writable attach or table there (`Remote.refusing`): the one
refusal, which tells what to do. -/
def Remote.staleRefusal (host : String) (build : Nat) : String :=
  s!"{Linger.Target.Remote.scrub host} runs build {build} of linger, whose serve answers a key \
    before its session's daemon takes it; upgrade it, or attach read-only"

/-- The build a host's `serve` shook hands as (`Remote.shook`), as its welcome names it, when it is
one before `threshold`; none for a host that did not shake hands, or one of `threshold` or later
(`Remote.Before`). -/
def Remote.builtBefore (threshold : Nat) (messages : List ExactJSON.Value) : Option Nat :=
  match (Remote.answerOf messages 1 "result").bind (Remote.exactly (α := Welcome)) with
  | some welcome =>
    if versions.contains welcome.protocolVersion ∧ welcome.serverInfo.build < threshold then
      some welcome.serverInfo.build
    else none
  | none => none

/-- Whether a host's `serve` shook hands (`Remote.shook`) as the build `threshold` or a later one,
as its welcome's `serverInfo` names its build (`Remote.Since`). -/
def Remote.since (threshold : Nat) (messages : List ExactJSON.Value) : Bool :=
  match (Remote.answerOf messages 1 "result").bind (Remote.exactly (α := Welcome)) with
  | some welcome =>
    versions.contains welcome.protocolVersion && threshold ≤ welcome.serverInfo.build
  | none => false

/-- **The build of a host's `serve` whose answer of a request linger takes as no confirmation**:
the answer `done` or not done of a send, on a host that shook hands as a build before
`Remote.sendCountBuild` (`Remote.builtBefore`), whose `send` answers `done` whatever its session's
daemon dropped, and not done alike of what it knows did not reach the session and of what may or
may not have; none for any other request or answer, or a host of a later build. -/
def Remote.sendUncounted (request : Api.Request) (messages : List ExactJSON.Value)
    (answer : Os.Answer) : Option Nat :=
  if request.op = .send ∧ (answer = .done ∨ answer = .notDone) then
    Remote.builtBefore Remote.sendCountBuild messages
  else none

/-- **The build of a host's `serve` whose answers of a control's requests linger takes as no
confirmation**: those of keys, on a host that shook hands as a build before `Remote.keyCountBuild`
(`Remote.builtBefore`), whose `serve` answers keys `done` whatever its session's daemon dropped;
none for those of a size, which a daemon never drops, or a host of a later build. -/
def Remote.keysUncounted (keys : Bool) (messages : List ExactJSON.Value) : Option Nat :=
  if keys then Remote.builtBefore Remote.keyCountBuild messages else none

/-- What linger says of a send to a host whose `serve` is of the build `build`, one before
`Remote.sendCountBuild`, as it takes the host's answer as no confirmation
(`Remote.sendUncounted`): the one line, which tells what to do. -/
def Remote.sendUnconfirmed (host : String) (build : Nat) : String :=
  s!"{Linger.Target.Remote.scrub host} runs build {build} of linger, whose send does not tell what \
    its session's daemon drops, so what was sent may or may not have reached the session; upgrade \
    it"

/-- **The failure of keys a host's `serve` answered**, -32803, LSP's RequestFailed: of a host whose
`serve` is of the build `build`, one before `Remote.keyCountBuild`, which answers keys `done`
whatever its session's daemon dropped, so that they may or may not have reached the session
(`Remote.keysUncounted`); its message names the host, as clean text, and its build, and tells what
to do. -/
def Remote.keysUnconfirmed (host : String) (build : Nat) : ExactJSON.RPC.Error :=
  { code := -32803,
    message :=
      s!"{Linger.Target.Remote.scrub host} runs build {build} of linger, whose serve does not tell \
        what its session's daemon drops, so these keys may or may not have reached the session; \
        upgrade it" }

/-- **What linger hands `serve`'s step of a host's answer** of a request a control became
(`Event.replied`), `uncounted` the build of the host when it takes the host's answers of the
request as no confirmation (`Remote.keysUncounted`): of such a host, a result is that the
request's keys may or may not have reached the session (`Remote.keysUnconfirmed`), and any other
answer is the host's. -/
def Remote.taken (host : String) (uncounted : Option Nat)
    (answer : Except ExactJSON.RPC.Error ExactJSON.Value) :
    Except ExactJSON.RPC.Error ExactJSON.Value :=
  match uncounted, answer with
  | some build, .ok _ => .error (Remote.keysUnconfirmed host build)
  | _, _ => answer

/-- Whether a host's `serve` answered `initialize` with a result that is no `Welcome` of a version
this linger speaks, as another build of linger answers: its welcome holds another `serverInfo`, as a
linger from before its build was in it does. -/
def Remote.unwelcomed (messages : List ExactJSON.Value) : Bool :=
  (Remote.answerOf messages 1 "result").isSome && !Remote.shook messages

/-- Whether a host refused `serve` with a usage answer (`Remote.Usage`): it did not shake hands,
and its command exited 2 or its `serve` answered `initialize` with an error. -/
def Remote.usage (messages : List ExactJSON.Value) (status : UInt32) : Bool :=
  !Remote.shook messages && (status == 2 || (Remote.answerOf messages 1 "error").isSome)

/-- The answer named `name` whose code is `code`, as a result gives an answer (`answered`): none
for a name no answer has, or a code that is not the named answer's. -/
def answerNamed (name : String) (code : Nat) : Option Os.Answer :=
  (([.done, .notDone, .usage, .timedOut, .failed, .cannotRun, .notFound, .cancelled] ++
          (if 128 ≤ code ∧ code < 384 then
            [.stopped (code - 128).toUInt8, .saved (code - 128).toUInt8]
          else []) ++
          if code < 4294967296 then [.program code.toUInt32] else [] :
        List Os.Answer)).find?
    fun answer => answerName answer == name && answer.code.toNat == code

/-- The answer a result's `answer` and `code` give, by name and code, and what it shows, of a value
read exactly as a result (`Remote.exactly`). -/
def Remote.answerIn (value : ExactJSON.Value) : Option (Os.Answer × Shows) :=
  (Remote.exactly value : Option Result).bind fun result =>
    (answerNamed result.answer result.code).map ((·, result.toShows))

/-- What answered the call, request 2: the answer and what shows of its result, or, where no
result did and an error did, the usage answer, showing nothing, as a command line the host does not
take gets. -/
def Remote.callAnswer (messages : List ExactJSON.Value) : Option (Os.Answer × Shows) :=
  match Remote.answerOf messages 2 "result" with
  | some result => Remote.answerIn result
  | none => if (Remote.answerOf messages 2 "error").isSome then some (.usage, {}) else none

/-- **What a host's `serve` told linger of its call**, of the messages it wrote and its command's
exit status: the answer of the call and what its result shows, once it shook hands; a refusal when
it refused `serve` with a usage answer; and otherwise nothing linger reads. -/
def Remote.heard (messages : List ExactJSON.Value) (status : UInt32) : Remote.Heard :=
  if Remote.shook messages then
    match Remote.callAnswer messages with
    | some (answer, shows) => .answered answer shows
    | none => .silent
  else if Remote.usage messages status then .refused else .silent

/-- Whether `message` is a response to the request whose id is the integer `n`, as
`Remote.answerOf` finds one (`ExactJSON.RPC.response?`). -/
def Remote.answers (n : Int) (message : ExactJSON.Value) : Bool :=
  (ExactJSON.RPC.response? message).any fun read => read.1 == .integer n

/-- Whether `message` is a host's notice that its `serve` still works on its requests
(`Effect.pending`). -/
def Remote.pends (message : ExactJSON.Value) : Bool :=
  (ExactJSON.RPC.notification? message).any fun note => note.1 == "serve/pending"

/-- What linger keeps of a host's messages, `kept` of those before, after one more: `message` too
when it is the first response to request 1, the handshake's, or to request 2, the call's. -/
def Remote.keep (kept : List ExactJSON.Value) (message : ExactJSON.Value) : List ExactJSON.Value :=
  if
      (Remote.answers 1 message && !kept.any (Remote.answers 1)) ||
        (Remote.answers 2 message && !kept.any (Remote.answers 2)) then
    kept ++ [message]
  else kept

/-- **What linger keeps of what a host's `serve` wrote**: the first response to request 1 and the
first to request 2, in the order the host wrote them, and nothing else, so at most two messages
(`Remote.firsts_length`), however many a host writes: all that `Remote.answerOf` reads of either
request (`Remote.answerOf_firsts`), and so all that linger reads of what a host wrote, a welcome
and the answer of its call. -/
def Remote.firsts (messages : List ExactJSON.Value) : List ExactJSON.Value :=
  messages.foldl Remote.keep []

/-- A host's row of a record its `sessions/list` returned: `name@host`, its command as clean text,
its state, and the status and attention its record gives (`Listing.rowStatus`). -/
def Remote.row (host : String) (record : Record) : Record :=
  let live := (record.text? "state").getD "live" == "live"
  Linger.Display.Listing.Record.ofRow
    ([("name", record.key ++ "@" ++ host),
        ("cmd", Linger.Target.Remote.scrub ((record.text? "cmd").getD "")),
        ("state", if live then "live" else "resumable")] ++
      Linger.Display.Listing.statusFields
        (Linger.Display.Listing.rowStatus
          (.remote live ((record.text? "attention").getD "") ((record.text? "status").getD ""))))

/-- **A host's rows**: one for each record its `sessions/list` returned whose name a target takes
(`Name.accept`), in order, named `name@host`. -/
def Remote.rows (host : String) (records : List Record) : List Record :=
  (records.filter fun record => Linger.Target.Name.accept record.key == some record.key).map
    (Remote.row host)

/-- A host's record of one of its sessions, as `ls name@host` lists it: every field the host gave,
its name `name@host`; none for a record whose name a target does not take. -/
def Remote.record (host : String) (record : Record) : Option Record :=
  if Linger.Target.Name.accept record.key == some record.key then
    some (record.insert "name" (.text (record.key ++ "@" ++ host)))
  else none

/-- What a host's answer says it said, each line as its host's: `host: ` and the line, the host as
clean text. -/
def Remote.said (host : String) (shows : Shows) : List String :=
  (shows.said?.getD []).map fun text =>
    Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub text

/-- **What linger says of a host that gave no answer it reads**: each line its transport wrote on
standard error, in order, as the host's, `host: ` and the line, and then that its `serve` gave no
answer (`noAnswer`), the host and each line as clean text. -/
def Remote.unheard (host : String) (errors : List String) : List String :=
  errors.map
      (fun line => Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub line) ++
    [(noAnswer (Linger.Target.Remote.scrub host)).message]

/-- **What a command finds of a host that gave no answer in time** to a call of `method`, once
linger ended its transport: that it cannot tell what was done there, `untold`, once linger wrote
any of the call (`written`) and the method changes something there, one not in `Remote.reads`, and
that nothing was done, `late`, otherwise. -/
def Remote.overdue (method : String) (written : Bool) : Api.Found :=
  if written && !Remote.reads.contains method then .untold else .late

/-- **What a command says of a host that gave no answer in time**, of whether it can tell what was
done there (`untold`) and of the lines its transport wrote on standard error: each of those lines as
the host's, its name and then the line, each made clean text, then that no answer came within
`Patience.remoteWaitMs`, that linger ended the transport, and whether it can tell what was done
there (`Remote.overdueWords`). -/
def Remote.overdueSays (host : String) (untold : Bool) (errors : List String) : List String :=
  errors.map
      (fun line => Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub line) ++
    [Remote.overdueWords (Linger.Target.Remote.scrub host) untold]

/-- **How long a command waits for its host's `serve` to write something while it awaits the
host's answer to a call of `method`**, of what the host wrote: `Patience.remoteWaitMs` for a
method linger notices (`Remote.noticed`), `session/wait` or `session/kill`, on a host that shook
hands as `Remote.noticeBuild` or a later build (`Remote.since`), whose `serve` writes that it still
works on its requests at least every `Patience.noticeMs`; none otherwise, where the command waits
for the answer alone (`Remote.answerMs`). -/
def Remote.deadMs (messages : List ExactJSON.Value) (method : String) : Option Nat :=
  if Remote.noticed.contains method && Remote.since Remote.noticeBuild messages then
    some Patience.remoteWaitMs
  else none

/-- **What a command says of a host whose link it found dead**, of whether it can tell what was
done there (`untold`) and of the lines its transport wrote on standard error: each of those lines
as the host's, its name and then the line, each made clean text, then that the host's `serve`
wrote nothing for `Patience.remoteWaitMs`, that linger ended its transport, and whether it can tell
what was done there (`Remote.deadWords`). -/
def Remote.deadSays (host : String) (untold : Bool) (errors : List String) : List String :=
  errors.map
      (fun line => Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub line) ++
    [Remote.deadWords (Linger.Target.Remote.scrub host) untold]

/-- **What `ls -r` lists of its hosts**, each with the records it listed, none for a host that
listed nothing: the rows of each host that listed (`Remote.rows`), in host order, and nothing of a
host that listed nothing; and what it finds, `done` exactly when every host listed, else
`refused`. -/
def Remote.listing (hosts : List (String × Option (List Record))) : List Record × Api.Found :=
  (hosts.flatMap fun host => (host.2.map (Remote.rows host.1)).getD [],
    if hosts.all fun host => host.2.isSome then .done else .refused)

/-- How a session ended, of the record a host's answer gives of it (`Session.endingFields`): none
for a record no ending gives. -/
def Remote.endingOf (fields : Record) : Option Linger.Session.Ending :=
  let small (field : Option Linger.Display.Listing.Field) : Option UInt8 :=
    match field with
    | some (.count n) => if n < 256 then some n.toUInt8 else none
    | _ => none
  match fields["saved"]? with
  | some n => (small (some n)).map .saved
  | none =>
    if fields.text? "outcome" == some "unknown" then some (.program .unknown)
    else
      match fields["signal"]? with
      | some n => (small (some n)).map fun signal => .program (.signaled signal)
      | none =>
        match fields["exit"]? with
        | some n => (small (some n)).map fun code => .program (.exited code)
        | none => if fields.isEmpty then some .dismissed else none

/-- **What a remote command found**, of the host's answer and what its result shows: how the
session ended, when the result says it and its answer is the host's, and otherwise the host's
answer as it gave it. Either way, its answer is the host's. -/
def Remote.found (answer : Os.Answer) (shows : Shows) : Api.Found :=
  match shows.ending?.bind Remote.endingOf with
  | some ending => if ending.answer = answer then .ended ending else .heard answer
  | none => .heard answer

/-! ## A remote attach -/

/-- The frames of output bytes: runs of at most `Wire.inputChunk` bytes, in order. -/
def Remote.outputFrames (bytes : List UInt8) : List Linger.Session.Wire.Msg :=
  (Linger.Session.Wire.inputChunks bytes).map .output

/-- `the far attach ended`, in ASCII: what a refusal that ends a remote attach says. -/
def Remote.endedText : List UInt8 :=
  [116, 104, 101, 32, 102, 97, 114, 32, 97, 116, 116, 97, 99, 104, 32, 101, 110, 100, 101, 100]

/-- The message that ends an attach as the host's stream's `closed` says it ended, read exactly as a
result (`Remote.exactly`): how its program ended, or that a signal saved it, as its daemon would
say, and otherwise a refusal, whose answer the bridge keeps. -/
def Remote.ending (closed : ExactJSON.Value) : Linger.Session.Wire.Msg :=
  match ((Remote.exactly closed : Option Result).bind (·.ending?)).bind Remote.endingOf with
  | some (.program outcome) => .ended outcome
  | some (.saved signal) => .saved signal
  | _ => .err Remote.endedText

/-- A string value's text. -/
def Remote.text? : ExactJSON.Value → Option String
  | .string text => some text
  | _ => none

/-- An array of strings, their texts. -/
def Remote.texts? : ExactJSON.Value → Option (List String)
  | .array items => items.toList.mapM Remote.text?
  | _ => none

/-- **What linger relays to its attach client of a line the host's `serve` wrote** for the attach
`id`: an update of the attach's stream, the notification `session/output` naming it
(`ExactJSON.RPC.notification?`), as the frames of the bytes it carries, then, when it carries
`closed`, the message that ends the attach (`Remote.ending`); the response to the attach's request
(`ExactJSON.RPC.response?`), when it is no `done`, as a refusal that says what the host said; and
nothing of any other line, a notification of another method or subscription, a response to another
request, or a line that is neither. -/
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

/-- `serve`'s connection, the bundle `one_request`, `serve_is_jsonrpc`, `subscriptions_exact`,
`updates_in_turn`, `lines_bounded` and `pending_noticed` state: its states are `State`, its clock
ticks after `Patience.noticeMs`, and each other field is the function of its name, which the pure
code calls by that name and the `WorldCode` modules through the bundle; exposed, as the peer is, so
that a `WorldCode` module reads a state the bundle gives as a `State`. -/
@[expose]
def impl : Machine Session.wire where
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
