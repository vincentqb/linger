module

public import Terminal.CoreSpec

public section

namespace Linger.App.Serve

structure Log (α : Type) where
  tail : List α := []
  dropped : Nat := 0
  deriving DecidableEq

structure Span where
  length : Nat
  pen : Terminal.Vt.Pen
  deriving DecidableEq

structure Line where
  text : List UInt8
  spans : List Span
  deriving DecidableEq

structure Cursor where
  x : Nat
  y : Nat
  visible : Bool
  deriving DecidableEq

structure Screen where
  lines : List Line
  cursor : Cursor
  title : String
  deriving DecidableEq

@[expose]
def cellPens (c : Terminal.Vt.Cell) : List (Bool × Terminal.Vt.Pen) :=
  if c.width = 0 then []
  else (decide (c.base = ' '), c.pen) :: c.marks.map fun m => (decide (m = ' '), c.pen)

@[expose]
def Line.pens (row : Terminal.Vt.Row) : List Terminal.Vt.Pen :=
  ((row.toList.flatMap cellPens).reverse.dropWhile fun c => c.1 && c.2 == {}).reverse.map (·.2)

@[expose]
def Span.expand (spans : List Span) : List Terminal.Vt.Pen :=
  spans.flatMap fun s => List.replicate s.length s.pen

@[expose]
def Span.Compact (spans : List Span) : Prop :=
  (∀ s ∈ spans, 0 < s.length) ∧ ∀ pair ∈ spans.zip spans.tail, pair.1.pen ≠ pair.2.pen

structure Screen.Update where
  lines : List (Nat × Line)
  removed : List Nat
  cursor : Option Cursor
  title : Option String
  deriving DecidableEq

@[expose]
def Screen.View.line (told : Screen) (u : Screen.Update) (y : Nat) : Option Line :=
  if y ∈ u.removed then none else (u.lines.lookup y).or told.lines[y]?

@[expose]
def Screen.Exact (told latest : Screen) (u : Screen.Update) : Prop :=
  (∀ y, Screen.View.line told u y = latest.lines[y]?) ∧
    u.cursor.getD told.cursor = latest.cursor ∧
    u.title.getD told.title = latest.title ∧
    (∀ y line, (y, line) ∈ u.lines ↔ latest.lines[y]? = some line ∧ told.lines[y]? ≠ some line) ∧
    (u.lines.map (·.1)).Nodup ∧
    (∀ y, y ∈ u.removed ↔ told.lines[y]?.isSome ∧ latest.lines[y]? = none) ∧
    u.removed.Nodup ∧
    u.cursor = (if told.cursor = latest.cursor then none else some latest.cursor) ∧
    u.title = (if told.title = latest.title then none else some latest.title)

@[expose]
def historyCap : Nat := 1000

@[expose]
def Log.reads {α : Type} (log : Log α) : List (Option α) :=
  List.replicate log.dropped none ++ log.tail.map some

@[expose]
def Log.Masks {α : Type} : List (Option α) → List (Option α) → Prop
  | [], [] => True
  | shown :: rest, entry :: entries => (shown = entry ∨ shown = none) ∧ Log.Masks rest entries
  | _, _ => False

@[expose]
def Log.keep {α : Type} (cap dropped : Nat) (entries : List α) : Log α :=
  { tail := entries.drop (entries.length - cap), dropped := dropped + (entries.length - cap) }

@[expose]
def Log.join {α : Type} (cap : Nat) (log more : Log α) : Log α :=
  if more.dropped = 0 then Log.keep cap log.dropped (log.tail ++ more.tail)
  else Log.keep cap (log.dropped + log.tail.length + more.dropped) more.tail

@[expose]
def Log.retract {α : Type} (n : Nat) (log : Log α) : Log α :=
  { tail := log.tail.take (log.tail.length - n), dropped := log.dropped - (n - log.tail.length) }

namespace Table

inductive Color where
  | own
  | index (i : UInt8)
  | rgb (r g b : UInt8)
  deriving DecidableEq, Repr

@[expose]
def Color.of : Terminal.Vt.Color → Color
  | .default => .own
  | .idx i => .index i
  | .rgb r g b => .rgb r g b

structure Pen where
  fg : Color
  bg : Color
  attrs : Nat
  deriving DecidableEq, Repr

@[expose]
def flag (set : Bool) (bit : Nat) : Nat := if set then bit else 0

@[expose]
def Pen.of (p : Terminal.Vt.Pen) : Pen :=
  { fg := Color.of p.fg, bg := Color.of p.bg,
    attrs :=
      flag p.bold 1 + flag p.dim 2 + flag p.italic 4 + flag p.underline 8 + flag p.reverse 16 +
        flag p.strike 32 +
        flag p.blink 64 }

@[expose]
def scalar (c : Char) : Char :=
  if c.toNat < 0x20 ∨ c.toNat = 0x7F ∨ 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then '\uFFFD' else c

structure Cell where
  width : Nat
  scalars : List Char
  deriving DecidableEq, Repr

@[expose]
def Cell.of (c : Terminal.Vt.Cell) : Cell :=
  { width := c.width, scalars := if c.width = 0 then [] else scalar c.base :: c.marks.map scalar }

structure Span where
  pen : Pen
  cells : List Cell
  deriving DecidableEq, Repr

@[expose]
def cellsOf (spans : List Span) : List Cell := spans.flatMap (·.cells)

@[expose]
def pensOf (spans : List Span) : List Pen := spans.flatMap fun s => s.cells.map fun _ => s.pen

@[expose]
def scalarsOf (spans : List Span) : List Char := (cellsOf spans).flatMap (·.scalars)

@[expose]
def Compact (spans : List Span) : Prop :=
  (∀ s ∈ spans, s.cells ≠ []) ∧ ∀ pair ∈ spans.zip spans.tail, pair.1.pen ≠ pair.2.pen

structure Modes where
  appCursor : Bool := false
  appKeypad : Bool := false
  bracketedPaste : Bool := false
  cursorBlink : Bool := false
  cursorShape : Nat := 0
  focus : Bool := false
  mouse : Nat := 0
  mouseEncoding : Nat := 0
  reverseVideo : Bool := false
  deriving DecidableEq, Repr

@[expose]
def Modes.of (m : Terminal.Vt.Modes) : Modes :=
  { appCursor := m.appCursor, appKeypad := m.appKeypad, bracketedPaste := m.bracketedPaste,
    cursorBlink := m.cursorBlink, cursorShape := m.cursorShape.val, focus := m.focusEvents,
    mouse := m.mouse, mouseEncoding := m.mouseEncoding.mode, reverseVideo := m.reverseVideo }

@[expose]
def clipCap : Nat := 16

@[expose]
def lengthCap : Nat := 10000

structure Edit where
  erase : Bool := false
  back : Nat := 0
  rows : Log (List Span) := {}
  length : Nat := 0
  deriving DecidableEq

@[expose]
def Edit.apply (copy : List (Option (List Span))) (e : Edit) : List (Option (List Span)) :=
  Terminal.Vt.newest e.length
    ((if e.erase then [] else copy.take (copy.length - e.back)) ++ e.rows.reads)

@[expose]
def Edit.normal (e : Edit) : Edit :=
  if e.length < e.rows.dropped + e.rows.tail.length then
    { erase := true,
      rows :=
        { tail := e.rows.tail.drop (e.rows.tail.length - e.length),
          dropped := e.length - e.rows.tail.length },
      length := e.length }
  else { e with back := min e.back lengthCap }

@[expose]
def Edit.join (e more : Edit) : Edit :=
  Edit.normal
    (if more.erase then more
    else
      { erase := e.erase, back := e.back + (more.back - (e.rows.tail.length + e.rows.dropped)),
        rows := Log.join historyCap (Log.retract more.back e.rows) more.rows,
        length := more.length })

@[expose]
def Edit.between (runs : Terminal.Vt.Row → List Span) (pushed taken : Nat) (erased : Bool)
    (after : List Terminal.Vt.Row) : Edit :=
  if erased then
    { erase := true, rows := Log.keep historyCap 0 (after.map runs), length := after.length }
  else
    { back := taken, rows := Log.keep historyCap 0 ((Terminal.Vt.newest pushed after).map runs),
      length := after.length }

@[expose]
def Edit.of {S : Type} (runs : Terminal.Vt.Row → List Span) (scrollback : S → List Terminal.Vt.Row)
    (pushes takes erases : S → Nat) (prev : Option S) (v : S) : Edit :=
  match prev with
  | none => Edit.between runs 0 0 true (scrollback v)
  | some u =>
    Edit.between runs (pushes v - pushes u) (takes v - takes u) (decide (erases u < erases v))
      (scrollback v)

structure Passed where
  history : Edit := {}
  clips : Log (Option Terminal.Mediation.Clip) := {}
  deriving DecidableEq

@[expose]
def Passed.join (p more : Passed) : Passed :=
  { history := p.history.join more.history, clips := Log.join clipCap p.clips more.clips }

@[expose]
def Passed.isEmpty (p : Passed) : Bool :=
  !p.history.erase && p.history.back == 0 && p.history.rows.tail.isEmpty &&
    p.history.rows.dropped == 0 &&
    p.clips.tail.isEmpty &&
    p.clips.dropped == 0

@[expose]
def Passed.flushed (p : Passed) : Passed := { history := { length := p.history.length } }

@[expose]
def clipLog (clips : List (Option Terminal.Mediation.Clip)) :
    Log (Option Terminal.Mediation.Clip) :=
  clips.foldl (fun log c => Log.join clipCap log { tail := [c] }) {}

structure Grid where
  rows : Nat
  cols : Nat
  lines : List (List Span)
  cursor : Cursor
  title : String
  modes : Modes := {}
  deriving DecidableEq

structure Look where
  grid : Grid
  passed : Passed := {}

structure Frame where
  version : Nat
  rows : Nat
  cols : Nat
  changed : List (Nat × List Span)
  cursor : Cursor
  title : String
  modes : Modes := {}
  passed : Passed := {}
  deriving DecidableEq

@[expose]
def Grid.base (g : Option Grid) (rows cols : Nat) : List (List Span) :=
  match g with
  | some g => if g.rows = rows ∧ g.cols = cols then g.lines else List.replicate rows []
  | none => List.replicate rows []

@[expose]
def Grid.apply (g : Option Grid) (f : Frame) : Grid :=
  { rows := f.rows, cols := f.cols,
    lines := f.changed.foldl (fun lines r => lines.set r.1 r.2) (Grid.base g f.rows f.cols),
    cursor := f.cursor, title := f.title, modes := f.modes }

@[expose]
def Exact (told : Option Grid) (latest : Grid) (f : Frame) : Prop :=
  Grid.apply told f = latest ∧
    (∀ i spans,
      (i, spans) ∈ f.changed ↔
        latest.lines[i]? = some spans ∧ (Grid.base told latest.rows latest.cols)[i]? ≠ some spans) ∧
    (f.changed.map (·.1)).Nodup

@[expose]
def Cell.Admitted (c : Cell) : Prop :=
  c.width = 0 ∧ c.scalars = [] ∨ (c.width = 1 ∨ c.width = 2) ∧ c.scalars ≠ []

@[expose]
def Spans.Admitted (spans : List Span) : Prop :=
  ∀ s ∈ spans, s.pen.attrs ≤ 127 ∧ ∀ c ∈ s.cells, Cell.Admitted c

@[expose]
def Clip.Admitted (c : Terminal.Mediation.Clip) : Prop :=
  (∀ ch ∈ c.selection.toList ++ c.data.toList, 0x20 ≤ ch.toNat ∧ ch.toNat < 0x7F ∧ ch ≠ '?') ∧
    c.data.length ≤ Terminal.Mediation.holdCap

@[expose]
def Admits (f : Frame) : Prop :=
  f.rows ≤ 1000 ∧
    f.cols ≤ 1000 ∧
    (∀ r ∈ f.changed, r.1 < f.rows ∧ Spans.Admitted r.2) ∧
    f.modes.cursorShape ≤ 6 ∧
    Terminal.Vt.Ref.Tracking f.modes.mouse ∧
    f.modes.mouseEncoding ∈ [0, 1005, 1006, 1015, 1016] ∧
    f.passed.history.length ≤ lengthCap ∧
    f.passed.history.back ≤ lengthCap ∧
    f.passed.history.rows.dropped + f.passed.history.rows.tail.length ≤ f.passed.history.length ∧
    f.passed.history.rows.tail.length ≤ historyCap ∧
    (∀ row ∈ f.passed.history.rows.tail, Spans.Admitted row) ∧
    f.passed.clips.tail.length ≤ clipCap ∧ ∀ c, some c ∈ f.passed.clips.tail → Clip.Admitted c

@[expose]
def OneRenderer {V : Type} (live : V → Prop) (rowCount colCount : V → Nat)
    (getRow : V → Nat → Terminal.Vt.Row) (getModes : V → Terminal.Vt.Modes)
    (utf8s : List Char → List UInt8) (trim : List Char → List Char)
    (rowText : Terminal.Vt.Row → List UInt8) (screen : V → Screen)
    (row : Terminal.Vt.Row → List Span) (render : V → Grid)
    (changes : Nat → Option Grid → Grid → Frame) : Prop :=
  ∀ (v : V) (r : Terminal.Vt.Row) (sent : Nat) (told : Option Grid),
    live v →
      render v =
          { rows := rowCount v, cols := colCount v,
            lines := (List.range (rowCount v)).map fun y => row (getRow v y),
            cursor := (screen v).cursor, title := (screen v).title,
            modes := Modes.of (getModes v) } ∧
        cellsOf (row r) = r.toList.map Cell.of ∧
        pensOf (row r) = r.toList.map (fun c => Pen.of c.pen) ∧
        Compact (row r) ∧
        utf8s (trim (scalarsOf (row r))) = rowText r ∧ Admits (changes sent told (render v))

end Table

end Linger.App.Serve
