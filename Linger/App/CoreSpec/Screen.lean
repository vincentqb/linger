module

public import Terminal.CoreSpec

public section

/-! # What `serve` shows of a session's terminal

A session's screen as `serve` shows it, as rows and as serve-table 1's table, and the logs a reader
keeps. `Linger.App.CoreSpec` imports this module and states what each watch's updates send of
them. -/

namespace Linger.App.Serve

/-- A log as a reader keeps one: the last entries appended, at most its cap, and how many before
them it dropped. -/
structure Log (α : Type) where
  /-- The last entries, oldest first. -/
  tail : List α := []
  /-- How many entries before them were dropped. -/
  dropped : Nat := 0

/-- A wrong part: a log that keeps every entry, whatever its cap. -/
@[expose]
def Log.keepAll {α : Type} (_ : Nat) (log : Log α) (entry : α) : Log α :=
  { log with tail := log.tail ++ [entry] }

/-! ## A session's terminal as rows

A client with no terminal of its own follows a session's terminal as rows: the screen as a table
keyed by line number, with the cursor and the window title under keys of their own, and the lines
that leave the top of the screen as a log. A line is its text, exactly as `capture` prints the row,
and the runs of the pens its characters are drawn with, which run on past the text over blanks
drawn with a pen other than the default, so that a reader can draw a coloured bar that ends in
blanks. -/

/-- A run of a line's characters drawn with one pen: how many characters, and the pen. -/
structure Span where
  /-- How many characters the run covers. -/
  length : Nat
  /-- The pen they are drawn with. -/
  pen : Terminal.Vt.Pen
  deriving DecidableEq

/-- A line of a terminal as a reader holds it: its text, in UTF-8, and the runs of the pens its
characters are drawn with, in order. -/
structure Line where
  /-- The text, as `capture` prints the row: its characters, trailing blanks trimmed. -/
  text : List UInt8
  /-- The runs of its characters' pens (`Line.pens`). -/
  spans : List Span
  deriving DecidableEq

/-- The cursor as a reader holds it: its column and row, from 0, and whether it shows. -/
structure Cursor where
  /-- The column, from 0. -/
  x : Nat
  /-- The row, from 0. -/
  y : Nat
  /-- Whether it shows (DECTCEM). -/
  visible : Bool
  deriving DecidableEq

/-- A screen as a reader holds it: its lines, top first, keyed by their number, the cursor and the
window title. -/
structure Screen where
  /-- The lines, top first. -/
  lines : List Line
  /-- The cursor. -/
  cursor : Cursor
  /-- The window title, as clean text. -/
  title : String
  deriving DecidableEq

/-- A cell's characters, each with whether it is a blank and with the cell's pen: the character
it draws and each combining mark after it, and none for the shadow of a wide character, as
`capture` reads them. -/
@[expose]
def cellPens (c : Terminal.Vt.Cell) : List (Bool × Terminal.Vt.Pen) :=
  if c.width = 0 then []
  else (decide (c.base = ' '), c.pen) :: c.marks.map fun m => (decide (m = ' '), c.pen)

/-- **The pens a line's spans cover**: the pens of the row's characters, in order, up to the last
that is not a blank drawn with the default pen. -/
@[expose]
def Line.pens (row : Terminal.Vt.Row) : List Terminal.Vt.Pen :=
  ((row.toList.flatMap cellPens).reverse.dropWhile fun c => c.1 && c.2 == {}).reverse.map (·.2)

/-- The pens of runs, one per character, in order. -/
@[expose]
def Span.expand (spans : List Span) : List Terminal.Vt.Pen :=
  spans.flatMap fun s => List.replicate s.length s.pen

/-- Runs that are maximal: each covers a character, and no two in turn share a pen. -/
@[expose]
def Span.Compact (spans : List Span) : Prop :=
  (∀ s ∈ spans, 0 < s.length) ∧ ∀ pair ∈ spans.zip spans.tail, pair.1.pen ≠ pair.2.pen

/-- An update of a screen table: the lines that changed, each with its number, the numbers of the
lines that went, and the cursor and the title when they changed. -/
structure Screen.Update where
  /-- The lines that changed, each with its number. -/
  lines : List (Nat × Line)
  /-- The numbers of the lines that went. -/
  removed : List Nat
  /-- The cursor, when it changed. -/
  cursor : Option Cursor
  /-- The window title, when it changed. -/
  title : Option String
  deriving DecidableEq

/-- A screen's line under a number as a reader holds it after an update: none where the update
removes it, else the line the update carries under it, else the one held before. -/
@[expose]
def Screen.View.line (told : Screen) (u : Screen.Update) (y : Nat) : Option Line :=
  if y ∈ u.removed then none else (u.lines.lookup y).or told.lines[y]?

/-- **An update that is exact from `told` to `latest`**: it brings a reader holding `told` to
`latest`, under every line number and in its cursor and title, and carries exactly what changed:
each line whose number `told` holds otherwise or not at all, once, the numbers of the lines that
went, once each, and the cursor and the title only when they changed. -/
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

/-- A wrong part: an update that carries every line of the latest screen, changed or not, and its
cursor and title. -/
@[expose]
def Screen.everyLine (_ latest : Screen) : Screen.Update :=
  { lines := latest.lines.zipIdx.map fun (line, y) => (y, line), removed := [],
    cursor := some latest.cursor, title := some latest.title }

/-- A wrong part: an update that carries only the first line that changed. -/
@[expose]
def Screen.firstChange (told latest : Screen) : Screen.Update :=
  {
    lines :=
      ((latest.lines.zipIdx.filter fun (line, y) => told.lines[y]? != some line).map
            fun (line, y) => (y, line)).take
        1,
    removed := [], cursor := if told.cursor = latest.cursor then none else some latest.cursor,
    title := if told.title = latest.title then none else some latest.title }

/-- A wrong part: a second renderer of a terminal's screen, of the rows `rows` reads from it, which
writes each cell's character as it is, keeping trailing blanks, and draws no pens. -/
@[expose]
def Screen.untrimmed {V : Type} (rows : V → List Terminal.Vt.Row) (v : V) : Screen :=
  {
    lines :=
      (rows v).map fun row =>
        { text := row.toList.flatMap fun c => String.utf8EncodeChar c.base, spans := [] },
    cursor := { x := 0, y := 0, visible := true }, title := "" }

/-- The size of the log a watch of a session's history keeps between two updates: the last this
many lines that left the screen, and a count of those before them. -/
@[expose]
def historyCap : Nat := 1000

/-- A log as a reader reads it: a gap for each entry dropped, then each entry kept, in order. -/
@[expose]
def Log.reads {α : Type} (log : Log α) : List (Option α) :=
  List.replicate log.dropped none ++ log.tail.map some

/-- **What a reader reads shows exactly the entries**, in order: one place for each, which holds
the entry or a gap where it was dropped. -/
@[expose]
def Log.Masks {α : Type} : List (Option α) → List (Option α) → Prop
  | [], [] => True
  | shown :: rest, entry :: entries => (shown = entry ∨ shown = none) ∧ Log.Masks rest entries
  | _, _ => False

/-! ## A session's screen as serve-table 1's table

serve-table 1, whose text linger holds as `protocol/serve-table-1.txt` and whose SHA-256 is
`Table.digest`'s, serves a screen to a pane as a grid of cells, in frames. A table of a session's
screen is a second encoding of the screen `session/screen` follows and `capture` prints: each row
of the grid is the terminal's row, cell for cell, each cell its width and its scalars, the
character it draws and each mark after it as `capture` prints them, none for the right half of a
wide character, in maximal runs of cells drawn with one pen; and the cursor and the title are the
screen's. A frame cannot say what the protocol has no word for: a pen's blink, which has no
attribute bit, the cursor's shape, the terminal's modes, which keys and mouse reports a program
asked for among them, and the lines that left the screen. -/

namespace Table

/-- A colour as serve-table 1 writes it: the pane's own, a palette index, or red, green and blue. -/
inductive Color where
  /-- The pane's own colour, `null`. -/
  | own
  /-- An entry of the 256-colour palette. -/
  | index (i : UInt8)
  /-- A 24-bit colour, by red, green and blue. -/
  | rgb (r g b : UInt8)
  deriving DecidableEq, Repr

/-- **A terminal's colour as the table writes it**: the default the pane's own, a palette entry its
index, and a 24-bit colour its red, green and blue. -/
@[expose]
def Color.of : Terminal.Vt.Color → Color
  | .default => .own
  | .idx i => .index i
  | .rgb r g b => .rgb r g b

/-- A pen as serve-table 1 writes it: its foreground, its background and its attributes, a bit set.
-/
structure Pen where
  /-- The foreground. -/
  fg : Color
  /-- The background. -/
  bg : Color
  /-- The attributes, a bit set. -/
  attrs : Nat
  deriving DecidableEq, Repr

/-- An attribute's bit, `bit` when it is set and 0 when not. -/
@[expose]
def flag (set : Bool) (bit : Nat) : Nat := if set then bit else 0

/-- **A terminal's pen as the table writes it**: its colours, and its attributes as serve-table 1's
bits, bold 1, dim 2, italic 4, underline 8, reverse 16 and strike 32. Blink has no bit, and the
table drops it. -/
@[expose]
def Pen.of (p : Terminal.Vt.Pen) : Pen :=
  { fg := Color.of p.fg, bg := Color.of p.bg,
    attrs :=
      flag p.bold 1 + flag p.dim 2 + flag p.italic 4 + flag p.underline 8 + flag p.reverse 16 +
        flag p.strike 32 }

/-- A scalar as the table writes it, as `capture` prints it (`Render.textChar`): a C0 control, DEL
or a C1 control becomes U+FFFD, and any other scalar is itself. -/
@[expose]
def scalar (c : Char) : Char :=
  if c.toNat < 0x20 ∨ c.toNat = 0x7F ∨ 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then '\uFFFD' else c

/-- A cell as serve-table 1 writes it: the columns it covers and its scalars, a base and its marks,
none on the right half of a wide character. -/
structure Cell where
  /-- The columns it covers: 1, or 2 on a wide character's left half and 0 on its right half. -/
  width : Nat
  /-- Its scalars: a base and its marks, none on a wide character's right half. -/
  scalars : List Char
  deriving DecidableEq, Repr

/-- **A terminal's cell as the table writes it**: its width, and the character it draws and each
mark after it, as `capture` prints them (`scalar`), none for the right half of a wide character. -/
@[expose]
def Cell.of (c : Terminal.Vt.Cell) : Cell :=
  { width := c.width, scalars := if c.width = 0 then [] else scalar c.base :: c.marks.map scalar }

/-- A run of neighbouring cells drawn with one pen. -/
structure Span where
  /-- The pen. -/
  pen : Pen
  /-- The cells, in order. -/
  cells : List Cell
  deriving DecidableEq, Repr

/-- The cells a row's runs hold, in order. -/
@[expose]
def cellsOf (spans : List Span) : List Cell := spans.flatMap (·.cells)

/-- The pen of each cell a row's runs hold, in order. -/
@[expose]
def pensOf (spans : List Span) : List Pen := spans.flatMap fun s => s.cells.map fun _ => s.pen

/-- The scalars a row's cells hold, in order. -/
@[expose]
def scalarsOf (spans : List Span) : List Char := (cellsOf spans).flatMap (·.scalars)

/-- Runs that are maximal: each holds a cell, and no two in turn share a pen. -/
@[expose]
def Compact (spans : List Span) : Prop :=
  (∀ s ∈ spans, s.cells ≠ []) ∧ ∀ pair ∈ spans.zip spans.tail, pair.1.pen ≠ pair.2.pen

/-- A grid as a pane holds it: its rows and its columns, each row's runs, top first, the cursor and
the title. -/
structure Grid where
  /-- The rows. -/
  rows : Nat
  /-- The columns. -/
  cols : Nat
  /-- Each row's runs, top first. -/
  lines : List (List Span)
  /-- The cursor. -/
  cursor : Cursor
  /-- The title. -/
  title : String
  deriving DecidableEq

/-- A frame, serve-table 1's `screen/changed`: its number, the size of its grid, the rows it
replaces, each under its index, and the cursor and the title. -/
structure Frame where
  /-- Its number: the k-th frame of a table carries k. -/
  version : Nat
  /-- The grid's rows. -/
  rows : Nat
  /-- The grid's columns. -/
  cols : Nat
  /-- The rows it replaces, each under its index. -/
  changed : List (Nat × List Span)
  /-- The cursor. -/
  cursor : Cursor
  /-- The title. -/
  title : String
  deriving DecidableEq

/-- The rows a frame of a size starts from on the grid a pane holds, none before the first frame:
the grid's own when its size is the frame's, and blank rows of the frame's size otherwise. -/
@[expose]
def Grid.base (g : Option Grid) (rows cols : Nat) : List (List Span) :=
  match g with
  | some g => if g.rows = rows ∧ g.cols = cols then g.lines else List.replicate rows []
  | none => List.replicate rows []

/-- **serve-table 1's rule for applying a frame to the grid a pane holds**, none before the first: a
frame whose size differs from the grid's starts from a blank grid of its size, each row it carries
then replaces the row it names, and the cursor and the title are the frame's. -/
@[expose]
def Grid.apply (g : Option Grid) (f : Frame) : Grid :=
  { rows := f.rows, cols := f.cols,
    lines := f.changed.foldl (fun lines r => lines.set r.1 r.2) (Grid.base g f.rows f.cols),
    cursor := f.cursor, title := f.title }

/-- **A frame that is exact from `told` to `latest`**: applied to the grid a pane holds, `told`, it
gives `latest`, and it carries exactly the rows the pane would hold otherwise: each row of
`latest` that the rows the frame starts from hold otherwise or not at all, once. -/
@[expose]
def Exact (told : Option Grid) (latest : Grid) (f : Frame) : Prop :=
  Grid.apply told f = latest ∧
    (∀ i spans,
      (i, spans) ∈ f.changed ↔
        latest.lines[i]? = some spans ∧ (Grid.base told latest.rows latest.cols)[i]? ≠ some spans) ∧
    (f.changed.map (·.1)).Nodup

/-- A cell serve-table 1 admits: one column or two with a base scalar and its marks, or none with no
scalar. -/
@[expose]
def Cell.Admitted (c : Cell) : Prop :=
  c.width = 0 ∧ c.scalars = [] ∨ (c.width = 1 ∨ c.width = 2) ∧ c.scalars ≠ []

/-- **A frame serve-table 1 admits**: its rows and its columns each at most 1000, each row it
carries one of the grid's, and every pen's attributes at most 63 and every cell admitted. A
colour's index and parts are bytes, and a scalar a Unicode scalar value, by their types. -/
@[expose]
def Admits (f : Frame) : Prop :=
  f.rows ≤ 1000 ∧
    f.cols ≤ 1000 ∧
    ∀ r ∈ f.changed, r.1 < f.rows ∧ ∀ s ∈ r.2, s.pen.attrs ≤ 63 ∧ ∀ c ∈ s.cells, Cell.Admitted c

/-- A wrong part: a frame that carries every row of the latest grid, changed or not. -/
@[expose]
def everyRow (version : Nat) (_ : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed := latest.lines.zipIdx.map fun (line, i) => (i, line), cursor := latest.cursor,
    title := latest.title }

/-- A wrong part: a frame that carries only the first row that changed. -/
@[expose]
def firstRow (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      ((latest.lines.zipIdx.filter fun (line, i) =>
                decide ((Grid.base told latest.rows latest.cols)[i]? ≠ some line)).map
            fun (line, i) => (i, line)).take
        1,
    cursor := latest.cursor, title := latest.title }

/-- A wrong part: a frame that carries the rows that differ from the grid's, as though a frame of
another size kept the grid's rows. -/
@[expose]
def keepsRows (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      (latest.lines.zipIdx.filter fun (line, i) =>
            decide (((told.map (·.lines)).getD [])[i]? ≠ some line)).map
        fun (line, i) => (i, line),
    cursor := latest.cursor, title := latest.title }

/-- **One renderer draws a table's grids**, of the terminals `live` admits, whose rows and
columns `rowCount` and `colCount` count and whose rows `getRow` gives, where `utf8s` writes scalars
in UTF-8, `trim` drops trailing blanks and `rowText` is a row as `capture` prints it, for the grids
`render` gives, the runs `row` draws, the screens `screen` gives and the frames `changes` gives:
a live terminal's grid is its rows, each as `row` draws it, with the cursor and the title `screen`
gives; a row's runs hold its cells, cell for cell (`Cell.of`), and give each its pen, are maximal
(`Compact`), and hold scalars that, trimmed and in UTF-8, are the row as `capture` prints it; and
every frame of a live terminal's grid, from any grid a client holds, is one serve-table 1 admits
(`Admits`). -/
@[expose]
def OneRenderer {V : Type} (live : V → Prop) (rowCount colCount : V → Nat)
    (getRow : V → Nat → Terminal.Vt.Row) (utf8s : List Char → List UInt8)
    (trim : List Char → List Char) (rowText : Terminal.Vt.Row → List UInt8) (screen : V → Screen)
    (row : Terminal.Vt.Row → List Span) (render : V → Grid)
    (changes : Nat → Option Grid → Grid → Frame) : Prop :=
  ∀ (v : V) (r : Terminal.Vt.Row) (sent : Nat) (told : Option Grid),
    live v →
      render v =
          { rows := rowCount v, cols := colCount v,
            lines := (List.range (rowCount v)).map fun y => row (getRow v y),
            cursor := (screen v).cursor, title := (screen v).title } ∧
        cellsOf (row r) = r.toList.map Cell.of ∧
        pensOf (row r) = r.toList.map (fun c => Pen.of c.pen) ∧
        Compact (row r) ∧
        utf8s (trim (scalarsOf (row r))) = rowText r ∧ Admits (changes sent told (render v))

/-- A wrong part: runs of a row that drop each cell's marks. -/
@[expose]
def unmarked (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := if c.width = 0 then [] else [scalar c.base] }] }

/-- A wrong part: runs of a row that spell the right half of a wide character with the blank it
holds. -/
@[expose]
def spelledShadow (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := scalar c.base :: c.marks.map scalar }] }

end Table

end Linger.App.Serve
