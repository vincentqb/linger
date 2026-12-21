module

public import Terminal.CoreSpec

public section

/-! # What `serve` shows of a session's terminal

A session's screen as `serve` shows it, as rows and as serve-table 2's table, and the logs a reader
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
  deriving DecidableEq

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

/-- The log of `entries` after `dropped` gaps, as a reader keeps at most `cap` entries: the last
`cap` of them, and every entry before those counted as dropped. -/
@[expose]
def Log.keep {α : Type} (cap dropped : Nat) (entries : List α) : Log α :=
  { tail := entries.drop (entries.length - cap), dropped := dropped + (entries.length - cap) }

/-- **A log after more entries**, at most `cap` of them kept (`Log.keep`): `more`'s after `log`'s,
with `log`'s counted as dropped when `more` dropped any. -/
@[expose]
def Log.join {α : Type} (cap : Nat) (log more : Log α) : Log α :=
  if more.dropped = 0 then Log.keep cap log.dropped (log.tail ++ more.tail)
  else Log.keep cap (log.dropped + log.tail.length + more.dropped) more.tail

/-- A log less its newest `n` entries as a reader reads them (`Log.reads`): entries kept first, then
gaps. -/
@[expose]
def Log.retract {α : Type} (n : Nat) (log : Log α) : Log α :=
  { tail := log.tail.take (log.tail.length - n), dropped := log.dropped - (n - log.tail.length) }

/-! ## A session's terminal as serve-table 2's table

serve-table 2 serves a session's terminal to a pane as a grid of cells, in frames, and these
statements are its protocol: it has no text of its own. A table of a session's screen is a second
encoding of the screen `session/screen` follows and `capture` prints: each row of the grid is the
terminal's row, cell for cell, each cell its width and its scalars, the character it draws and each
mark after it as `capture` prints them, none for the right half of a wide character, in maximal runs
of cells drawn with one pen, blinking among its attributes; the cursor and the title are the
screen's, and the modes, carried by every frame, the terminal's, as its program set them. Each
frame also carries what passed since the frame before: what changed of the history (`Edit`), which
the first frame, the first after a parting or an erasure, and one whose rows would outnumber the
rows the history holds carry whole; and the clipboard writes the program asked for (OSC 52), none
for each too long to hold, at most `clipCap` of them, with a count of those dropped, and never a
read of the clipboard. -/

namespace Table

/-- A colour as serve-table 2 writes it: the pane's own, a palette index, or red, green and blue. -/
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

/-- A pen as serve-table 2 writes it: its foreground, its background and its attributes, a bit set.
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

/-- **A terminal's pen as the table writes it**: its colours, and its attributes as serve-table 2's
bits, bold 1, dim 2, italic 4, underline 8, reverse 16, strike 32 and blink 64. -/
@[expose]
def Pen.of (p : Terminal.Vt.Pen) : Pen :=
  { fg := Color.of p.fg, bg := Color.of p.bg,
    attrs :=
      flag p.bold 1 + flag p.dim 2 + flag p.italic 4 + flag p.underline 8 + flag p.reverse 16 +
        flag p.strike 32 +
        flag p.blink 64 }

/-- A scalar as the table writes it, as `capture` prints it (`Render.textChar`): a C0 control, DEL
or a C1 control becomes U+FFFD, and any other scalar is itself. -/
@[expose]
def scalar (c : Char) : Char :=
  if c.toNat < 0x20 ∨ c.toNat = 0x7F ∨ 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then '\uFFFD' else c

/-- A cell as serve-table 2 writes it: the columns it covers and its scalars, a base and its marks,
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

/-- The modes of a terminal a table carries, as its program set them: the cursor keys' (DECCKM) and
the keypad's (DECKPAM), bracketed paste (2004), the mouse's tracking, the last of the DEC private
modes 9, 1000, 1002 and 1003 it set and 0 for none, and the mouse reports' coding, the last of
1005, 1006, 1015 and 1016 and 0 for none, focus reports (1004), the whole screen's reverse video
(DECSCNM), and the cursor's shape, as DECSCUSR sets it, from 0 to 6, and whether it blinks. -/
structure Modes where
  /-- Application cursor keys (DECCKM). -/
  appCursor : Bool := false
  /-- Application keypad (DECKPAM). -/
  appKeypad : Bool := false
  /-- Bracketed paste (2004). -/
  bracketedPaste : Bool := false
  /-- The cursor blinks. -/
  cursorBlink : Bool := false
  /-- The cursor's shape, as DECSCUSR sets it, 0 for the terminal's own. -/
  cursorShape : Nat := 0
  /-- Focus reports (1004). -/
  focus : Bool := false
  /-- The mouse's tracking: 0, 9, 1000, 1002 or 1003. -/
  mouse : Nat := 0
  /-- The mouse reports' coding: 0, 1005, 1006, 1015 or 1016. -/
  mouseEncoding : Nat := 0
  /-- The whole screen's reverse video (DECSCNM). -/
  reverseVideo : Bool := false
  deriving DecidableEq, Repr

/-- **A terminal's modes as the table carries them**, exactly as the terminal holds them. -/
@[expose]
def Modes.of (m : Terminal.Vt.Modes) : Modes :=
  { appCursor := m.appCursor, appKeypad := m.appKeypad, bracketedPaste := m.bracketedPaste,
    cursorBlink := m.cursorBlink, cursorShape := m.cursorShape.val, focus := m.focusEvents,
    mouse := m.mouse, mouseEncoding := m.mouseEncoding.mode, reverseVideo := m.reverseVideo }

/-- The most clipboard writes a frame carries: the last this many since the frame before, and a
count of those before them. -/
@[expose]
def clipCap : Nat := 16

/-- The most rows a frame says its table's history holds (`Edit.length`). -/
@[expose]
def lengthCap : Nat := 10000

/-- What a frame carries of its session's history, serve-table 2's `history`: whether a pane
drops what it holds of it first, how many of its newest rows it drops then, the rows that follow,
oldest first, as a log keeps them, and how many rows the history holds. -/
structure Edit where
  /-- Drop what you hold of this session's history. -/
  erase : Bool := false
  /-- How many of the newest rows held to drop. -/
  back : Nat := 0
  /-- The rows that follow, each its runs. -/
  rows : Log (List Span) := {}
  /-- How many rows the history holds, of which a pane keeps the newest. -/
  length : Nat := 0
  deriving DecidableEq

/-- **serve-table 2's rule for applying a frame's history to the copy a pane holds**, of a row or a
gap for each: the copy less its `back` newest, none when the frame erases, then the frame's rows as
a reader reads them (`Log.reads`), of which the pane keeps the newest `length`. -/
@[expose]
def Edit.apply (copy : List (Option (List Span))) (e : Edit) : List (Option (List Span)) :=
  Terminal.Vt.newest e.length
    ((if e.erase then [] else copy.take (copy.length - e.back)) ++ e.rows.reads)

/-- **An edit as a table keeps it**: one whose rows as a reader reads them (`Log.reads`) outnumber
the rows its history holds is an erasure that carries the newest of them, one for each row, and
one that drops more than `lengthCap` of the rows held drops `lengthCap`. -/
@[expose]
def Edit.normal (e : Edit) : Edit :=
  if e.length < e.rows.dropped + e.rows.tail.length then
    { erase := true,
      rows :=
        { tail := e.rows.tail.drop (e.rows.tail.length - e.length),
          dropped := e.length - e.rows.tail.length },
      length := e.length }
  else { e with back := min e.back lengthCap }

/-- **What a table keeps of its history between frames**: `more` when it erases, and else `more`'s
rows after `e`'s less the `back` newest of those (`Log.retract`), at most `historyCap` of them
(`Log.join`), the rest of `back` dropped from the copy, and `more`'s length, each kept as an edit
is (`Edit.normal`). -/
@[expose]
def Edit.join (e more : Edit) : Edit :=
  Edit.normal
    (if more.erase then more
    else
      { erase := e.erase, back := e.back + (more.back - (e.rows.tail.length + e.rows.dropped)),
        rows := Log.join historyCap (Log.retract more.back e.rows) more.rows,
        length := more.length })

/-- **A look's edit of the history `after` holds**, which took back `taken` rows and pushed `pushed`
since the look before, or was `erased`: all of it when erased, and else `taken` rows dropped and
its newest `pushed` rows, each as `runs` draws it, at most `historyCap` of them (`Log.keep`). -/
@[expose]
def Edit.between (runs : Terminal.Vt.Row → List Span) (pushed taken : Nat) (erased : Bool)
    (after : List Terminal.Vt.Row) : Edit :=
  if erased then
    { erase := true, rows := Log.keep historyCap 0 (after.map runs), length := after.length }
  else
    { back := taken, rows := Log.keep historyCap 0 ((Terminal.Vt.newest pushed after).map runs),
      length := after.length }

/-- **A look's edit of the history of the terminal `v`**, the look before at the terminal `prev`,
none at a first look, of the history `scrollback` holds and its counts of rows pushed (`pushes`),
taken back (`takes`) and erasures (`erases`), each row as `runs` draws it: the whole history at a
first look and once the erasures rose, and else the rows the takes took back and the newest rows
the pushes pushed (`Edit.between`). -/
@[expose]
def Edit.of {S : Type} (runs : Terminal.Vt.Row → List Span) (scrollback : S → List Terminal.Vt.Row)
    (pushes takes erases : S → Nat) (prev : Option S) (v : S) : Edit :=
  match prev with
  | none => Edit.between runs 0 0 true (scrollback v)
  | some u =>
    Edit.between runs (pushes v - pushes u) (takes v - takes u) (decide (erases u < erases v))
      (scrollback v)

/-- What passed a table since its last frame: what changed of the history, and the clipboard
writes its program asked for, as a log keeps them. -/
structure Passed where
  /-- What changed of the history. -/
  history : Edit := {}
  /-- The clipboard writes, none for each too long to hold. -/
  clips : Log (Option Terminal.Mediation.Clip) := {}
  deriving DecidableEq

/-- **What a table keeps of what passes between frames**: `more`'s history after `p`'s
(`Edit.join`) and its writes after `p`'s, at most `clipCap` of them (`Log.join`). -/
@[expose]
def Passed.join (p more : Passed) : Passed :=
  { history := p.history.join more.history, clips := Log.join clipCap p.clips more.clips }

/-- Whether nothing passed but the history's length: no erasure, no row dropped or added, no write
and nothing dropped. -/
@[expose]
def Passed.isEmpty (p : Passed) : Bool :=
  !p.history.erase && p.history.back == 0 && p.history.rows.tail.isEmpty &&
    p.history.rows.dropped == 0 &&
    p.clips.tail.isEmpty &&
    p.clips.dropped == 0

/-- What waits of what passed once a frame carried it: the history's length alone. -/
@[expose]
def Passed.flushed (p : Passed) : Passed := { history := { length := p.history.length } }

/-- **The clipboard writes a table keeps of what a mediator told**, in order
(`Terminal.Mediation.Result.clips`): each write, none for one too long to hold, at most `clipCap`
of them (`Log.join`). -/
@[expose]
def clipLog (clips : List (Option Terminal.Mediation.Clip)) :
    Log (Option Terminal.Mediation.Clip) :=
  clips.foldl (fun log c => Log.join clipCap log { tail := [c] }) {}

/-- A grid as a pane holds it: its rows and its columns, each row's runs, top first, the cursor,
the title and the modes. -/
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
  /-- The modes. -/
  modes : Modes := {}
  deriving DecidableEq

/-- What a table sees of its session's terminal at a look: the grid, and what passed since its last
look (`Passed`), the whole history at the first. -/
structure Look where
  /-- The grid. -/
  grid : Grid
  /-- What passed since the last look. -/
  passed : Passed := {}

/-- A frame, serve-table 2's `screen/changed`: its number, the size of its grid, the rows it
replaces, each under its index, the cursor, the title and the modes, and what passed since the
frame before. -/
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
  /-- The modes. -/
  modes : Modes := {}
  /-- What passed since the frame before. -/
  passed : Passed := {}
  deriving DecidableEq

/-- The rows a frame of a size starts from on the grid a pane holds, none before the first frame:
the grid's own when its size is the frame's, and blank rows of the frame's size otherwise. -/
@[expose]
def Grid.base (g : Option Grid) (rows cols : Nat) : List (List Span) :=
  match g with
  | some g => if g.rows = rows ∧ g.cols = cols then g.lines else List.replicate rows []
  | none => List.replicate rows []

/-- **serve-table 2's rule for applying a frame to the grid a pane holds**, none before the first: a
frame whose size differs from the grid's starts from a blank grid of its size, each row it carries
then replaces the row it names, and the cursor, the title and the modes are the frame's. -/
@[expose]
def Grid.apply (g : Option Grid) (f : Frame) : Grid :=
  { rows := f.rows, cols := f.cols,
    lines := f.changed.foldl (fun lines r => lines.set r.1 r.2) (Grid.base g f.rows f.cols),
    cursor := f.cursor, title := f.title, modes := f.modes }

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

/-- A cell serve-table 2 admits: one column or two with a base scalar and its marks, or none with no
scalar. -/
@[expose]
def Cell.Admitted (c : Cell) : Prop :=
  c.width = 0 ∧ c.scalars = [] ∨ (c.width = 1 ∨ c.width = 2) ∧ c.scalars ≠ []

/-- Runs serve-table 2 admits: every pen's attributes at most 127 and every cell admitted. -/
@[expose]
def Spans.Admitted (spans : List Span) : Prop :=
  ∀ s ∈ spans, s.pen.attrs ≤ 127 ∧ ∀ c ∈ s.cells, Cell.Admitted c

/-- A clipboard write serve-table 2 admits: printable ASCII but `?`, and data of at most
`Terminal.Mediation.holdCap` bytes. -/
@[expose]
def Clip.Admitted (c : Terminal.Mediation.Clip) : Prop :=
  (∀ ch ∈ c.selection.toList ++ c.data.toList, 0x20 ≤ ch.toNat ∧ ch.toNat < 0x7F ∧ ch ≠ '?') ∧
    c.data.length ≤ Terminal.Mediation.holdCap

/-- **A frame serve-table 2 admits**: at most 1000 rows and columns, rows of the grid's with runs
admitted, modes a DEC private mode or DECSCUSR sets, the mouse's one a terminal tracks
(`Terminal.Vt.Ref.Tracking`), a history of at most `lengthCap` rows, of which it drops at most
`lengthCap` and carries at most `historyCap`, admitted, and counts as dropped no more than it
holds, and at most `clipCap` clipboard writes, each admitted. -/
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

/-- **One renderer draws a table's grids**, of the terminals `live` admits, whose rows and
columns `rowCount` and `colCount` count, whose rows `getRow` gives and whose modes `getModes` gives,
where `utf8s` writes scalars in UTF-8, `trim` drops trailing blanks and `rowText` is a row as
`capture` prints it, for the grids `render` gives, the runs `row` draws, the screens `screen` gives
and the frames `changes` gives: a live terminal's grid is its rows, each as `row` draws it, with
the cursor and the title `screen` gives and its modes, as the terminal holds them (`Modes.of`); a
row's runs hold its cells, cell for cell (`Cell.of`), and give each its pen, are maximal
(`Compact`), and hold scalars that, trimmed and in UTF-8, are the row as `capture` prints it; and
every frame of a live terminal's grid, from any grid a client holds, is one serve-table 2 admits
(`Admits`). -/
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
