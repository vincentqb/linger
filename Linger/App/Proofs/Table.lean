module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Peer
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
import all Linger.Session.Proofs.Wire
import Linger.App.Proofs.Readers
import Linger.App.Proofs.Params
import Linger.App.Proofs.Codec
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.PendingGlyph
import all Linger.App.Proofs.Frame

/-! # A session's screen as serve-table 2's table: one renderer, exact frames, a peer that projects

A table's row is the terminal's row, cell for cell, each as `Table.Cell.of` writes it, in maximal
runs of one pen, each as `Table.Pen.of` writes it, and its scalars, trimmed and in UTF-8, are the
row as `capture` prints it; every frame of a live terminal's grid is one serve-table 2 admits. Rows
and grids compared with direct calls are one exactly when they are. A look draws a row anew only
where the terminal holds another row than the last look found there, keeping the last look's runs of
every other, and at every state a table's looks reach its grid is the one `Table.render` draws
whole. A table's first look answers its request, a later one replaces the latest grid, a free writer
sends the next frame when the latest grid is not what the subscriber holds, and the table's end
answers its request or sends the last frame; each frame is exact, so that a subscriber that applies
it holds the latest grid. Each look queues its table's turn, which a table whose latest grid is not
what its subscriber holds keeps until the writer sends its frame (`updates_in_turn`), so that the
writer reads the turns and no grid; a flush of a table whose two grids are one takes its turn and
sends nothing. The peer of `linger serve-table` writes the hello first and asks for the table,
answers each request of the pane's once, by its id, writes each update of the table as its frame,
and hands `serve` the keys and sizes of a writable table, which a read-only one refuses. -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)

/-! ## Runs of cells -/

/-- The runs of cells, one more cell in front. -/
theorem Table.runs_cons (pen : Table.Pen) (cell : Table.Cell)
    (cells : List (Table.Pen × Table.Cell)) :
    Table.runs ((pen, cell) :: cells) =
      match Table.runs cells with
      | run :: rest =>
        if run.pen = pen then { run with cells := cell :: run.cells } :: rest
        else ⟨pen, [cell]⟩ :: run :: rest
      | [] => [⟨pen, [cell]⟩] := rfl

/-- **Runs hold exactly the cells they were cut from**, in order. -/
theorem Table.cellsOf_runs :
    ∀ cells : List (Table.Pen × Table.Cell), Table.cellsOf (Table.runs cells) = cells.map (·.2)
  | [] => rfl
  | (pen, cell) :: cells => by
    have ih := Table.cellsOf_runs cells
    rw [Table.runs_cons]
    split
    · rename_i run rest same
      rw [same] at ih
      split
      · simp only [Table.cellsOf, List.flatMap_cons, List.map_cons] at ih ⊢
        rw [← ih, List.cons_append]
      · simp only [Table.cellsOf, List.flatMap_cons, List.map_cons] at ih ⊢
        rw [← ih]
        rfl
    · rename_i none
      rw [none] at ih
      simp only [Table.cellsOf, List.flatMap_cons, List.flatMap_nil, List.map_cons] at ih ⊢
      rw [← ih]
      rfl

/-- **Runs give each cell the pen it was cut with**, in order. -/
theorem Table.pensOf_runs :
    ∀ cells : List (Table.Pen × Table.Cell), Table.pensOf (Table.runs cells) = cells.map (·.1)
  | [] => rfl
  | (pen, cell) :: cells => by
    have ih := Table.pensOf_runs cells
    rw [Table.runs_cons]
    split
    · rename_i run rest same
      rw [same] at ih
      split
      · rename_i samePen
        simp only [Table.pensOf, List.flatMap_cons, List.map_cons] at ih ⊢
        rw [← ih, samePen, List.cons_append]
      · simp only [Table.pensOf, List.flatMap_cons, List.map_cons] at ih ⊢
        rw [← ih]
        rfl
    · rename_i none
      rw [none] at ih
      simp only [Table.pensOf, List.flatMap_cons, List.flatMap_nil, List.map_cons] at ih ⊢
      rw [← ih]
      rfl

/-- A run cut from cells holds a cell. -/
theorem Table.runs_nonempty :
    ∀ cells : List (Table.Pen × Table.Cell), ∀ s ∈ Table.runs cells, s.cells ≠ []
  | [] => by simp [Table.runs]
  | (pen, cell) :: cells => by
    have ih := Table.runs_nonempty cells
    rw [Table.runs_cons]
    split
    · rename_i run rest same
      rw [same] at ih
      split
      · intro s member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · simp
        · exact ih s (List.mem_cons_of_mem _ member)
      · intro s member
        simp only [List.mem_cons] at member
        rcases member with rfl | rfl | member
        · simp
        · exact ih _ List.mem_cons_self
        · exact ih s (List.mem_cons_of_mem _ member)
    · intro s member
      simp only [List.mem_singleton] at member
      subst member
      simp

/-- No two runs in turn share a pen, for runs cut from cells. -/
theorem Table.runs_distinct :
    ∀ cells : List (Table.Pen × Table.Cell),
      ∀ pair ∈ (Table.runs cells).zip (Table.runs cells).tail, pair.1.pen ≠ pair.2.pen
  | [] => by simp [Table.runs]
  | (pen, cell) :: cells => by
    have ih := Table.runs_distinct cells
    rw [Table.runs_cons]
    split
    · rename_i run rest same
      rw [same] at ih
      split
      · cases rest with
        | nil => simp
        | cons next rest =>
          intro pair member
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at member ih
          rcases member with rfl | member
          · exact ih (run, next) (.inl rfl)
          · exact ih pair (.inr member)
      · rename_i differs
        intro pair member
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at member
        rcases member with rfl | member
        · exact fun h => differs h.symm
        · exact ih pair (by simpa using member)
    · simp

/-- **Runs cut from cells are maximal.** -/
theorem Table.runs_compact (cells : List (Table.Pen × Table.Cell)) :
    Table.Compact (Table.runs cells) := ⟨Table.runs_nonempty cells, Table.runs_distinct cells⟩

/-- A run's pen is the pen of a cell it was cut from. -/
theorem Table.pen_mem_runs {cells : List (Table.Pen × Table.Cell)} {s : Table.Span}
    (member : s ∈ Table.runs cells) : s.pen ∈ cells.map (·.1) := by
  rw [← Table.pensOf_runs cells]
  obtain ⟨c, rest, shape⟩ := List.exists_cons_of_ne_nil (Table.runs_nonempty cells s member)
  exact List.mem_flatMap.mpr ⟨s, member, by simp [shape]⟩

/-- A run's cell is one it was cut from. -/
theorem Table.cell_mem_runs {cells : List (Table.Pen × Table.Cell)} {s : Table.Span}
    {c : Table.Cell} (member : s ∈ Table.runs cells) (held : c ∈ s.cells) :
    c ∈ cells.map (·.2) := by
  rw [← Table.cellsOf_runs cells]
  exact List.mem_flatMap.mpr ⟨s, member, held⟩

/-! ## One renderer -/

/-- **A row's runs hold its cells**, each as `Table.Cell.of` writes it, in order. -/
theorem Table.row_cells (row : Terminal.Vt.Row) :
    Table.cellsOf (Table.row row) = row.toList.map Table.Cell.of := by
  rw [Table.row, Table.cellsOf_runs, List.map_map]
  rfl

/-- **A row's runs give each cell its pen**, as `Table.Pen.of` writes it, in order. -/
theorem Table.row_pens (row : Terminal.Vt.Row) :
    Table.pensOf (Table.row row) = row.toList.map fun c => Table.Pen.of c.pen := by
  rw [Table.row, Table.pensOf_runs, List.map_map]
  rfl

/-- A row's runs are maximal. -/
theorem Table.row_compact (row : Terminal.Vt.Row) : Table.Compact (Table.row row) :=
  Table.runs_compact _

/-- A scalar as the table writes it is the character as `capture` prints it. -/
theorem Table.scalar_eq_textChar : Table.scalar = Terminal.Render.textChar := by
  funext c
  unfold Table.scalar Terminal.Render.textChar Terminal.Render.safeChar
  by_cases low : c.toNat < 0x20 <;> by_cases del : c.toNat = 0x7F <;>
    by_cases above : 0x80 ≤ c.toNat <;>
    by_cases below : c.toNat < 0xA0 <;>
    simp [low, del, above, below]

/-- **A row's scalars are the characters `capture` prints of it**, before the trim. -/
theorem Table.scalars_row (row : Terminal.Vt.Row) :
    Table.scalarsOf (Table.row row) = Terminal.Render.rowChars row := by
  rw [Table.scalarsOf, Table.row_cells, List.flatMap_map]
  unfold Terminal.Render.rowChars
  congr 1
  funext c
  by_cases shadow : c.width = 0 <;> simp [Table.Cell.of, shadow, Table.scalar_eq_textChar]

/-- **A row's scalars, trimmed and in UTF-8, are the row as `capture` prints it.** -/
theorem Table.row_text (row : Terminal.Vt.Row) :
    Terminal.Render.utf8s (Terminal.Render.dropTrailingBlanks (Table.scalarsOf (Table.row row))) =
      Terminal.Render.rowText row := by
  rw [Table.scalars_row]
  rfl

/-! ## Rows and grids compared with direct calls -/

/-- Two colours compared with direct calls are one exactly when they are. -/
theorem Table.Color.same_eq (a b : Table.Color) : a.same b = decide (a = b) := by
  cases a <;> cases b <;> simp [Table.Color.same, Bool.beq_eq_decide_eq, Bool.and_assoc]

/-- Two pens compared with direct calls are one exactly when they are. -/
theorem Table.Pen.same_eq (a b : Table.Pen) : a.same b = decide (a = b) := by
  obtain ⟨fg, bg, attrs⟩ := a
  obtain ⟨fg', bg', attrs'⟩ := b
  by_cases h : attrs = attrs' <;>
    simp [Table.Pen.same, Table.Color.same_eq, Bool.beq_eq_decide_eq, h]

/-- Two cells' scalars compared with direct calls are one exactly when they are. -/
theorem Table.sameScalars_eq : ∀ a b : List Char, Table.sameScalars a b = decide (a = b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp [Table.sameScalars, Table.sameScalars_eq as bs, Bool.beq_eq_decide_eq]

/-- Two cells compared with direct calls are one exactly when they are. -/
theorem Table.Cell.same_eq (a b : Table.Cell) : a.same b = decide (a = b) := by
  obtain ⟨width, scalars⟩ := a
  obtain ⟨width', scalars'⟩ := b
  simp [Table.Cell.same, Table.sameScalars_eq, Bool.beq_eq_decide_eq]

/-- Two runs' cells compared with direct calls are one exactly when they are. -/
theorem Table.sameCells_eq : ∀ a b : List Table.Cell, Table.sameCells a b = decide (a = b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [Table.sameCells, Table.Cell.same_eq, Table.sameCells_eq as bs]

/-- Two runs compared with direct calls are one exactly when they are. -/
theorem Table.Span.same_eq (a b : Table.Span) : a.same b = decide (a = b) := by
  obtain ⟨pen, cells⟩ := a
  obtain ⟨pen', cells'⟩ := b
  simp [Table.Span.same, Table.Pen.same_eq, Table.sameCells_eq]

/-- **Two rows of a table compared with direct calls are one exactly when they are.** -/
theorem Table.sameRow_eq : ∀ a b : List Table.Span, Table.sameRow a b = decide (a = b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [Table.sameRow, Table.Span.same_eq, Table.sameRow_eq as bs]

/-- A row a frame starts from, when there is one, is `line` exactly when it is, as `Table.heldRow`
compares them. -/
theorem Table.heldRow_eq (was : Option (List Table.Span)) (line : List Table.Span) :
    Table.heldRow was line = decide (was = some line) := by
  cases was <;> simp [Table.heldRow, Table.sameRow_eq]

/-- Two grids' rows compared with direct calls are one exactly when they are. -/
theorem Table.sameLines_eq : ∀ a b : List (List Table.Span), Table.sameLines a b = decide (a = b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [Table.sameLines, Table.sameRow_eq, Table.sameLines_eq as bs]

/-- Two tables' modes are one exactly when they are, as `Table.Modes.same` compares them. -/
theorem Table.Modes.same_eq (a b : Table.Modes) : Table.Modes.same a b = decide (a = b) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  rw [Bool.eq_iff_iff]
  simp [Table.Modes.same, and_assoc]

/-- **The grid a pane holds is the latest exactly when it is**, as `Table.Grid.held` compares them,
none before the first frame. -/
theorem Table.Grid.held_eq (told : Option Table.Grid) (latest : Table.Grid) :
    Table.Grid.held told latest = decide (told = some latest) := by
  cases told with
  | none => rfl
  | some g =>
    obtain ⟨rows, cols, lines, ⟨x, y, visible⟩, title, modes⟩ := g
    obtain ⟨rows', cols', lines', ⟨x', y', visible'⟩, title', modes'⟩ := latest
    rw [Bool.eq_iff_iff]
    simp [Table.Grid.held, Table.sameLines_eq, Table.Modes.same_eq, and_comm, and_left_comm,
      and_assoc]

/-! ## Exact frames -/

/-- The rows a frame starts from on the grid a pane holds are as many as the frame's, when that grid
holds as many rows as it says. -/
theorem Table.Grid.base_length (told : Option Table.Grid) (rows cols : Nat)
    (toldRows : ∀ g, told = some g → g.lines.length = g.rows) :
    (Table.Grid.base told rows cols).length = rows := by
  cases told with
  | none => simp [Table.Grid.base]
  | some g =>
    simp only [Table.Grid.base]
    split
    · rename_i same
      rw [toldRows g rfl, same.1]
    · simp

/-- Setting rows one after another keeps the number of rows. -/
theorem Table.foldl_set_length {α : Type} :
    ∀ (sets : List (Nat × α)) (lines : List α),
      (sets.foldl (fun lines r => lines.set r.1 r.2) lines).length = lines.length
  | [], _ => rfl
  | (i, a) :: sets, lines => by rw [List.foldl_cons, Table.foldl_set_length sets, List.length_set]

/-- Setting rows one after another leaves each row no set names as it was. -/
theorem Table.foldl_set_absent {α : Type} :
    ∀ (sets : List (Nat × α)) (lines : List α) (j : Nat),
      j ∉ sets.map (·.1) → (sets.foldl (fun lines r => lines.set r.1 r.2) lines)[j]? = lines[j]?
  | [], _, _, _ => rfl
  | (i, a) :: sets, lines, j, absent => by
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [List.foldl_cons, Table.foldl_set_absent sets _ j absent.2, List.getElem?_set]
    simp [Ne.symm absent.1]

/-- Setting rows one after another, each under a distinct index, holds each set's row under its
index, where the rows reach it. -/
theorem Table.foldl_set_present {α : Type} :
    ∀ (sets : List (Nat × α)) (lines : List α) (j : Nat) (x : α),
      (sets.map (·.1)).Nodup →
        (j, x) ∈ sets →
        (sets.foldl (fun lines r => lines.set r.1 r.2) lines)[j]? =
          if j < lines.length then some x else none
  | [], _, _, _, _, member => by simp at member
  | (i, a) :: sets, lines, j, x, distinct, member => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    rw [List.foldl_cons]
    simp only [List.mem_cons, Prod.mk.injEq] at member
    rcases member with ⟨same, rfl⟩ | member
    · subst same
      rw [Table.foldl_set_absent sets _ j distinct.1, List.getElem?_set]
      simp
    · rw [Table.foldl_set_present sets _ j x distinct.2 member, List.length_set]

/-- The rows a frame carries, by index: each row of `latest` that the rows the frame starts from on
`told` hold otherwise or not at all. -/
theorem Table.changes_mem (version : Nat) (told : Option Table.Grid) (latest : Table.Grid) (i : Nat)
    (spans : List Table.Span) :
    (i, spans) ∈ (Table.changes version told latest).changed ↔
      latest.lines[i]? = some spans ∧
        (Table.Grid.base told latest.rows latest.cols)[i]? ≠ some spans := by
  simp only [Table.changes, List.mem_map, List.mem_filter, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨l, j, ⟨member, differs⟩, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at member
    exact ⟨member, by simpa [Table.heldRow_eq] using differs⟩
  · rintro ⟨holds, differs⟩
    have kept :
      (!Table.heldRow (Table.Grid.base told latest.rows latest.cols)[i]? spans) = true := by
      simpa [Table.heldRow_eq] using differs
    exact ⟨spans, i, ⟨List.mem_zipIdx_iff_getElem?.mpr holds, kept⟩, rfl, rfl⟩

/-- The indices of the rows a frame carries are distinct. -/
theorem Table.changes_nodup (version : Nat) (told : Option Table.Grid) (latest : Table.Grid) :
    ((Table.changes version told latest).changed.map (·.1)).Nodup := by
  have whole : (latest.lines.zipIdx.map (·.2)).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have kept :=
    whole.sublist
      (List.Sublist.map (·.2)
        (List.filter_sublist (p := fun (x : List Table.Span × Nat) =>
          !Table.heldRow (Table.Grid.base told latest.rows latest.cols)[x.2]? x.1) (l :=
          latest.lines.zipIdx)))
  simpa [Table.changes, List.map_map, Function.comp_def] using kept

/-- **A frame applied to the grid a pane holds gives the latest grid**, each grid with as many rows
as it says. -/
theorem Table.changes_apply (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (rowsOf : latest.lines.length = latest.rows)
    (toldRows : ∀ g, told = some g → g.lines.length = g.rows) :
    Table.Grid.apply told (Table.changes version told latest) = latest := by
  have base := Table.Grid.base_length told latest.rows latest.cols toldRows
  have member := Table.changes_mem version told latest
  have distinct := Table.changes_nodup version told latest
  have lines :
    (Table.changes version told latest).changed.foldl (fun lines r => lines.set r.1 r.2)
        (Table.Grid.base told latest.rows latest.cols) =
      latest.lines := by
    apply List.ext_getElem?
    intro j
    by_cases carried : j ∈ (Table.changes version told latest).changed.map (·.1)
    · obtain ⟨⟨k, x⟩, held, same⟩ := List.mem_map.mp carried
      simp only at same
      subst same
      have holds := ((member k x).mp held).1
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp holds
      rw [Table.foldl_set_present _ _ k x distinct held, holds, base, ← rowsOf]
      simp [inside]
    · rw [Table.foldl_set_absent _ _ j carried]
      cases holds : latest.lines[j]? with
      | some y =>
        by_cases same : (Table.Grid.base told latest.rows latest.cols)[j]? = some y
        · exact same
        · exact absurd (List.mem_map.mpr ⟨(j, y), (member j y).mpr ⟨holds, same⟩, rfl⟩) carried
      | none =>
        rw [List.getElem?_eq_none_iff] at holds ⊢
        omega
  unfold Table.Grid.apply
  have rowsIs : (Table.changes version told latest).rows = latest.rows := rfl
  have colsIs : (Table.changes version told latest).cols = latest.cols := rfl
  rw [rowsIs, colsIs, lines]
  rfl

/-- **The frame from `told` to `latest` is exact**, each grid with as many rows as it says. -/
theorem Table.changes_exact (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (rowsOf : latest.lines.length = latest.rows)
    (toldRows : ∀ g, told = some g → g.lines.length = g.rows) :
    Table.Exact told latest (Table.changes version told latest) :=
  ⟨Table.changes_apply version told latest rowsOf toldRows, Table.changes_mem version told latest,
    Table.changes_nodup version told latest⟩

/-! ## Frames serve-table 2 admits -/

/-- An attribute's bit is at most the bit. -/
theorem Table.flag_le (set : Bool) (bit : Nat) : Table.flag set bit ≤ bit := by
  unfold Table.flag
  split <;> omega

/-- A pen's attributes as the table writes them are at most 127. -/
theorem Table.Pen.of_attrs (p : Terminal.Vt.Pen) : (Table.Pen.of p).attrs ≤ 127 := by
  have := Table.flag_le p.bold 1
  have := Table.flag_le p.dim 2
  have := Table.flag_le p.italic 4
  have := Table.flag_le p.underline 8
  have := Table.flag_le p.reverse 16
  have := Table.flag_le p.strike 32
  have := Table.flag_le p.blink 64
  simp only [Table.Pen.of]
  omega

/-- A cell a repaint can reproduce, as the table writes it, is one serve-table 2 admits. -/
theorem Table.Cell.of_admitted {c : Terminal.Vt.Cell} (ok : Terminal.Vt.CellOk c) :
    Table.Cell.Admitted (Table.Cell.of c) := by
  by_cases shadow : c.width = 0
  · exact .inl ⟨shadow, by simp [Table.Cell.of, shadow]⟩
  · exact .inr ⟨Terminal.Render.PendingGlyph.base_width ok shadow, by simp [Table.Cell.of, shadow]⟩

/-- Every row a live terminal reads is one a repaint can reproduce, past its last row too. -/
theorem Table.getRow_rowOk {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v) (y : Nat) :
    Terminal.Vt.RowOk v.cols (v.getRow y) := by
  have shaped := Terminal.Vt.renderable_of_liveReachable hv
  by_cases inside : y < v.grid.size
  · have ok := shaped.main.2 y
    simp only [Terminal.Vt.Vt.getRow, Array.getD, inside, dite_true] at ok ⊢
    exact ok
  · simp only [Terminal.Vt.Vt.getRow, Array.getD, inside, dite_false]
    exact Terminal.Vt.rowOk_blankRow v.cols v.pen

/-- Every cell of a row a live terminal reads is one a repaint can reproduce. -/
theorem Table.cellOk_of_mem {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v) {y : Nat}
    {c : Terminal.Vt.Cell} (member : c ∈ (v.getRow y).toList) : Terminal.Vt.CellOk c := by
  obtain ⟨x, lt, same⟩ := List.getElem_of_mem member
  have ok := (Table.getRow_rowOk hv y).cells x
  have size : x < (v.getRow y).size := by simpa using lt
  have read : (v.getRow y).at x = c := by
    simp only [Terminal.Vt.Row.at, Array.getD, size, dite_true]
    simpa using same
  exact read ▸ ok

/-- The coding of a terminal's mouse reports is one serve-table 2 admits. -/
theorem Table.mode_mem (e : Terminal.Vt.Encoding) : e.mode ∈ [0, 1005, 1006, 1015, 1016] := by
  cases e <;> decide

/-- **Every frame of a live terminal's grid is one serve-table 2 admits.** -/
theorem Table.render_admits (v : Terminal.Vt.Vt) (hv : Terminal.Vt.LiveReachableVt v) (sent : Nat)
    (told : Option Table.Grid) : Table.Admits (Table.changes sent told (Table.render v)) := by
  have good := Terminal.Vt.good_of_liveReachable hv
  refine
    ⟨good.rowsLe, good.colsLe, ?_, Nat.lt_succ_iff.mp v.getModes.cursorShape.isLt, good.mouseOk,
      Table.mode_mem v.getModes.mouseEncoding, by simp [Table.changes]⟩
  rintro ⟨i, line⟩ member
  have held := ((Table.changes_mem sent told (Table.render v) i line).mp member).1
  obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp held
  have lt : i < v.rowCount := by simpa [Table.render] using inside
  simp only [Table.render, List.getElem_map, List.getElem_range] at read
  subst read
  refine ⟨lt, fun s inRow => ⟨?_, fun c inSpan => ?_⟩⟩
  · obtain ⟨x, inCells, penIs⟩ := List.mem_map.mp (Table.pen_mem_runs inRow)
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp inCells
    rw [← penIs]
    exact Table.Pen.of_attrs c.pen
  · obtain ⟨x, inCells, cellIs⟩ := List.mem_map.mp (Table.cell_mem_runs inRow inSpan)
    obtain ⟨c', inRow', rfl⟩ := List.mem_map.mp inCells
    rw [← cellIs]
    exact Table.Cell.of_admitted (Table.cellOk_of_mem hv inRow')

/-- **One renderer**, for every terminal a live session holds: a table's grid is its rows, each as
`Table.row` renders it; a row's runs hold its cells and give each its pen, are maximal, and hold
scalars that, trimmed and in UTF-8, are the row as `capture` prints it; and every frame of its grid
is one serve-table 2 admits. -/
theorem Table.one_renderer :
    Table.OneRenderer Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.colCount
      Terminal.Vt.Vt.getRow Terminal.Vt.Vt.getModes Terminal.Render.utf8s
      Terminal.Render.dropTrailingBlanks Terminal.Render.rowText Screen.render Table.row
      Table.render Table.changes :=
  fun v row sent told hv =>
  ⟨rfl, Table.row_cells row, Table.row_pens row, Table.row_compact row, Table.row_text row,
    Table.render_admits v hv sent told⟩

/-- A renderer that drops each cell's marks writes a marked cell without its mark. -/
theorem Table.rejects_unmarked :
    ¬Table.OneRenderer Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.colCount
        Terminal.Vt.Vt.getRow Terminal.Vt.Vt.getModes Terminal.Render.utf8s
        Terminal.Render.dropTrailingBlanks Terminal.Render.rowText Screen.render Table.unmarked
        Table.render Table.changes := by
  intro h
  have cells :=
    (h (Terminal.Vt.Vt.init 1 1) #[{ base := 'a', marks := ['\u0301'], width := 1 }] 0 none
        (.init 1 1)).2.1
  simp [Table.unmarked, Table.cellsOf, Table.Cell.of] at cells

/-- A renderer that spells a wide character's right half writes the blank it holds. -/
theorem Table.rejects_spelledShadow :
    ¬Table.OneRenderer Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.colCount
        Terminal.Vt.Vt.getRow Terminal.Vt.Vt.getModes Terminal.Render.utf8s
        Terminal.Render.dropTrailingBlanks Terminal.Render.rowText Screen.render Table.spelledShadow
        Table.render Table.changes := by
  intro h
  have cells := (h (Terminal.Vt.Vt.init 1 1) #[{ width := 0 }] 0 none (.init 1 1)).2.1
  simp [Table.spelledShadow, Table.cellsOf, Table.Cell.of] at cells

/-! ## A table follows its screen -/

/-- An attach's or a table's request, performed, opens under no id held yet only what its request
asks for (`Watch.asking`). -/
theorem performs_asking (s : State) (ctx : Option (Option Id)) (limit : Nat) (method : String)
    (req : Api.Request) (bytes : List UInt8) (host : Option String) (n : Id)
    (w : Watch Session.Wire.Decoder) (fresh : s.watching n = none)
    (opened : (performs s ctx limit method req bytes host).1.watching n = some w) :
    w = Watch.asking method (readsOnly req) host := by
  unfold performs at opened
  split at opened
  · split at opened
    · split at opened
      · split at opened
        · change s.watching n = some w at opened
          rw [fresh] at opened
          cases opened
        · rw [fresh] at opened
          cases opened
      · split at opened
        · change (s.watches ++ _).lookup n = some w at opened
          rw [lookup_append_one] at opened
          change (s.watching n).or _ = some w at opened
          rw [fresh] at opened
          split at opened
          · cases opened
            rfl
          · cases opened
        · rw [fresh] at opened
          cases opened
    · rw [fresh] at opened
      cases opened
  · split at opened
    · change s.watching n = some w at opened
      rw [fresh] at opened
      cases opened
    · rw [fresh] at opened
      cases opened

/-- **`session/table` opens a table not answered yet whose decoder starts afresh**, under an id no
watch holds yet. -/
theorem table_created (s : State) (version : String) (ready : s.phase = .ready version) (n : Id)
    (tabling : Tabling) (w : Watch Session.Wire.Decoder) (fresh : s.watching n = none)
    (opened :
      (step s (.received (.ok (request n "session/table" tabling.json)))).1.watching n = some w) :
    ∃ readOnly host, w = .tabling readOnly host {} := by
  have asked :
    ExactJSON.RPC.request? (request n "session/table" tabling.json) =
      some (some n, "session/table", tabling.json) :=
    request?_request n "session/table" _
  have watches :=
    (line_one s _ n _ _ _ asked
        (Method.reader_json (.«session/table» tabling.name tabling.readOnly?)) rfl version ready).2
  change (step s _).1.watches.lookup n = some w at opened
  rw [watches] at opened
  change
    (readyCall _ _ s (.«session/table» tabling.name tabling.readOnly?)).1.watching n =
      some w at opened
  simp only [readyCall, Method.call?] at opened
  split at opened
  · rw [performs_asking s _ _ _ _ _ _ n w fresh opened]
    exact ⟨_, _, rfl⟩
  · rw [fresh] at opened
    cases opened

/-- **A table follows its screen exactly, in numbered frames**, at a ready connection. -/
theorem table_follows_spec (s : State) (version : String) (ready : s.phase = .ready version) :
    TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
      records Linger.Session.endingFields Table.changes Session.Wire.Decoder.feed {}
      Session.Wire.Decoder.errored s := by
  intro id readOnly sent told latest pending look found said host dec link bytes tabling
  refine
    ⟨fun w fresh opened => table_created s version ready id tabling w fresh opened, fun asked => ?_,
      fun holds => ?_, rfl, fun rowsOf toldRows =>
      Table.changes_exact (sent + 1) told latest rowsOf toldRows⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [step, tabled, readAttach, parted, unwatched, ready, asked, setWatch_watching,
        dropWatch_watching, foundShows_eq]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [step, tabled, ready, holds]
    · simp [step, tabled, ready, holds, setWatch_watching]
    · by_cases broken : (dec.feed bytes).1.errored <;>
        simp [step, readAttach, ready, holds, broken, setWatch_watching]
    · simp [step, parted, ready, holds]
    · simp [step, parted, ready, holds, setWatch_watching]
    · simp [step, parted, ready, holds]
    · simp [step, parted, ready, holds, setWatch_watching]
    · by_cases same : told = some latest <;> by_cases empty : pending.isEmpty = true <;>
        simp [step, flushed, ready, holds, same, empty, Table.Grid.held_eq]
    · by_cases same : told = some latest <;> by_cases empty : pending.isEmpty = true <;>
        simp [step, flushed, ready, holds, same, empty, Table.Grid.held_eq, setWatch_watching]
    · simp [step, unwatched, ready, holds, closedResult_eq]
    · simp [step, unwatched, ready, holds, dropWatch_watching]

/-- A frame that carries every row carries one the subscriber holds already, at any state. -/
theorem table_follows_rejects_everyRow (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields Table.everyRow Session.Wire.Decoder.feed {}
        Session.Wire.Decoder.errored s := by
  intro h
  let g : Table.Grid := { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h (.integer 1) false 0 (some g) g {} { grid := g } .done {} none {} (.near {}) []
          ⟨"", none⟩).2.2.2.2
      rfl
      (fun g' same => by
        cases same; rfl)
  have := (exact.2.1 0 []).mp (by simp [Table.everyRow, g, List.zipIdx])
  simp [g, Table.Grid.base] at this

/-- A frame that carries only the first row that changed leaves the second as the subscriber held
it, at any state. -/
theorem table_follows_rejects_firstRow (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields Table.firstRow Session.Wire.Decoder.feed {}
        Session.Wire.Decoder.errored s := by
  intro h
  let span : Table.Span := { pen := ⟨.own, .own, 0⟩, cells := [⟨1, ['a']⟩] }
  let g : Table.Grid :=
    { rows := 2, cols := 1, lines := [[span], [span]], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h (.integer 1) false 0 none g {} { grid := g } .done {} none {} (.near {}) []
          ⟨"", none⟩).2.2.2.2
      rfl (fun g' same => by cases same)
  have := (exact.2.1 1 [span]).mpr ⟨by simp [g], by simp [Table.Grid.base, g]⟩
  simp [Table.firstRow, g, span, Table.Grid.base, List.zipIdx] at this

/-- A frame of another size that keeps the grid's rows leaves a row of the new size blank, at any
state. -/
theorem table_follows_rejects_keepsRows (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields Table.keepsRows Session.Wire.Decoder.feed {}
        Session.Wire.Decoder.errored s := by
  intro h
  let span : Table.Span := { pen := ⟨.own, .own, 0⟩, cells := [⟨1, ['a']⟩] }
  let t : Table.Grid :=
    { rows := 1, cols := 1, lines := [[span]], cursor := ⟨0, 0, true⟩, title := "" }
  let g : Table.Grid :=
    { rows := 1, cols := 2, lines := [[span]], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h (.integer 1) false 0 (some t) g {} { grid := g } .done {} none {} (.near {}) []
          ⟨"", none⟩).2.2.2.2
      rfl
      (fun g' same => by
        cases same; rfl)
  have := (exact.2.1 0 [span]).mpr ⟨by simp [g], by simp [Table.Grid.base, t, g, span]⟩
  simp [Table.keepsRows, t, g, span, List.zipIdx] at this

/-- A table parted as if its session's program left no grid ends with no frame of the grid it
left, at a ready connection that asked for a table. -/
theorem table_follows_rejects_gridless (s : State) (version : String)
    (ready : s.phase = .ready version) (id : Id) (readOnly : Bool) (host : Option String)
    (dec : Session.Wire.Decoder) (tabling : s.watching id = some (.tabling readOnly host dec)) :
    ¬TableFollows State.watching (Table.gridless step) result Api.answer Os.Answer.code
        Terminal.Render.textChar records Linger.Session.endingFields Table.changes
        Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored s := by
  intro h
  let g : Table.Grid := { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }
  have answered :=
    ((h id readOnly 0 none g {} { grid := g } .done {} host dec (.near {}) [] ⟨"", none⟩).2.1
        tabling).2.2.2.2.1
  have quiet :=
    ((table_follows_spec s version ready id readOnly 0 none g {} { grid := g } .done {} host dec
            (.near {}) [] ⟨"", none⟩).2.1
        tabling).2.2.2.2.2.2.1
  simp only [Table.gridless] at answered
  rw [quiet] at answered
  simp at answered

/-! ## A table's turn -/

/-- **A flush of a table whose latest grid is the one its subscriber holds, and to which nothing
passed, takes its turn and nothing else**: it sends nothing and leaves every watch as it was. -/
theorem flush_synced (s : State) (version : String) (ready : s.phase = .ready version) (id : Id)
    {readOnly : Bool} {sent : Nat} {told : Option Table.Grid} {latest : Table.Grid}
    {pending : Table.Passed} {dec : Session.Wire.Decoder} {link : Link}
    (held : s.watching id = some (.table readOnly sent told latest pending dec link))
    (same : told = some latest) (empty : pending.isEmpty = true) :
    step s (.flush id) = (s.dropTurn (.watch id), []) ∧
      ∀ key, (s.dropTurn (.watch id)).watching key = s.watching key := by
  refine ⟨?_, fun _ => rfl⟩
  show flushed s id = _
  unfold flushed
  rw [ready, held]
  simp [same, empty, Table.Grid.held_eq]

/-- **A table's cursor and title are its screen's**, as `Screen.render` gives them. -/
theorem Table.render_cursor_title (v : Terminal.Vt.Vt) :
    (Table.render v).cursor = (Screen.render v).cursor ∧
      (Table.render v).title = (Screen.render v).title := ⟨rfl, rfl⟩

/-! ## A look draws only the rows that changed -/

/-- Rows drawn with `draw`: the runs each holds are the ones `draw` draws of its row. -/
def Table.DrawnBy (draw : Terminal.Vt.Row → List Table.Span) (drawn : Table.Drawn) : Prop :=
  ∀ p ∈ drawn, p.2 = draw p.1

/-- A look keeps one row for each row it looked at, in order. -/
theorem Table.redraw_rows (draw : Terminal.Vt.Row → List Table.Span) :
    ∀ (rows : List Terminal.Vt.Row) (drawn : Table.Drawn),
      (Table.redraw draw rows drawn).map (·.1) = rows
  | [], _ => rfl
  | row :: rows, [] => by simp only [Table.redraw, List.map_cons, Table.redraw_rows draw rows []]
  | row :: rows, (was, line) :: drawn => by
    simp only [Table.redraw, List.map_cons, Table.redraw_rows draw rows drawn]

/-- **A look keeps the runs of each row it found unchanged**, whatever draws the others: a row the
terminal holds where the last look found that same row keeps the runs the last look drew. -/
theorem Table.redraw_kept (draw : Terminal.Vt.Row → List Table.Span) :
    ∀ (rows : List Terminal.Vt.Row) (drawn : Table.Drawn) (y : Nat) (row : Terminal.Vt.Row)
      (line : List Table.Span),
      rows[y]? = some row →
        drawn[y]? = some (row, line) → (Table.redraw draw rows drawn)[y]? = some (row, line)
  | [], _, _, _, _, at_, _ => by simp at at_
  | _ :: _, [], _, _, _, _, found => by simp at found
  | row' :: rows, (was, line') :: drawn, 0, row, line, at_, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at at_ found
    obtain ⟨rfl, rfl⟩ := found
    simp [Table.redraw, at_]
  | _ :: rows, (_, _) :: drawn, y + 1, row, line, at_, found => by
    simp only [List.getElem?_cons_succ] at at_ found
    simpa [Table.redraw] using Table.redraw_kept draw rows drawn y row line at_ found

/-- **A look draws each row it found changed**: a row the terminal holds where the last look found
another row, or none, is drawn with `draw`. -/
theorem Table.redraw_changed (draw : Terminal.Vt.Row → List Table.Span) :
    ∀ (rows : List Terminal.Vt.Row) (drawn : Table.Drawn) (y : Nat) (row : Terminal.Vt.Row),
      rows[y]? = some row →
        drawn[y]?.map (·.1) ≠ some row → (Table.redraw draw rows drawn)[y]? = some (row, draw row)
  | [], _, _, _, at_, _ => by simp at at_
  | row' :: rows, [], 0, row, at_, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
    simp [Table.redraw, at_]
  | _ :: rows, [], y + 1, row, at_, other => by
    simp only [List.getElem?_cons_succ] at at_
    simpa [Table.redraw] using Table.redraw_changed draw rows [] y row at_ other
  | row' :: rows, (was, line) :: drawn, 0, row, at_, other => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
    subst at_
    have differs : row' ≠ was := fun same => other (by simp [same])
    simp [Table.redraw, differs]
  | _ :: rows, (_, _) :: drawn, y + 1, row, at_, other => by
    simp only [List.getElem?_cons_succ] at at_ other
    simpa [Table.redraw] using Table.redraw_changed draw rows drawn y row at_ other

/-- **The rows a look keeps are drawn as `draw` draws them**, when the last look's were: they are
the rows it looked at, each with the runs `draw` draws of it. -/
theorem Table.redraw_drawnBy (draw : Terminal.Vt.Row → List Table.Span) :
    ∀ (rows : List Terminal.Vt.Row) (drawn : Table.Drawn),
      Table.DrawnBy draw drawn → Table.redraw draw rows drawn = rows.map fun row => (row, draw row)
  | [], _, _ => rfl
  | row :: rows, [], _ => by
    simp only [Table.redraw, List.map_cons,
      Table.redraw_drawnBy draw rows [] fun _ member => nomatch member]
  | row :: rows, (was, line) :: drawn, by_ => by
    have head : line = draw was := by_ (was, line) List.mem_cons_self
    have tail : Table.DrawnBy draw drawn := fun p member => by_ p (List.mem_cons_of_mem _ member)
    simp only [Table.redraw, List.map_cons, Table.redraw_drawnBy draw rows drawn tail]
    split
    · rename_i same
      rw [head, same]
    · rfl

/-- **A look draws the grid `Table.render` draws whole**, when the rows the last look kept were
drawn as `Table.row` draws them, and the rows it keeps for the next are drawn so too. -/
theorem Table.look_render (drawn : Table.Drawn) (by_ : Table.DrawnBy Table.row drawn)
    (v : Terminal.Vt.Vt) :
    (Table.look drawn v).2 = Table.render v ∧ Table.DrawnBy Table.row (Table.look drawn v).1 := by
  simp only [Table.look, Table.render, Table.redraw_drawnBy Table.row _ drawn by_, List.map_map]
  refine ⟨rfl, ?_⟩
  intro p member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

/-- The rows a table's looks keep after looking at each terminal of `vs` in turn, from none: the
states a table's looks reach. -/
def Table.looked (vs : List Terminal.Vt.Vt) : Table.Drawn :=
  vs.foldl (fun drawn v => (Table.look drawn v).1) []

/-- Looks from rows drawn as `Table.row` draws them keep rows drawn so. -/
theorem Table.looks_drawnBy :
    ∀ (vs : List Terminal.Vt.Vt) (drawn : Table.Drawn),
      Table.DrawnBy Table.row drawn →
        Table.DrawnBy Table.row (vs.foldl (fun drawn v => (Table.look drawn v).1) drawn)
  | [], _, by_ => by_
  | v :: vs, drawn, by_ => Table.looks_drawnBy vs _ (Table.look_render drawn by_ v).2

/-- **A look draws the whole grid, at every state a table's looks reach**: whatever terminals the
looks before it looked at, and however the terminal changed between them, a look's grid, drawn from
the rows the last look kept and anew only where the terminal holds another row, is the one
`Table.render` draws whole, the bundle's (`Linger.App.Serve.screen`, `Screener.grid`). -/
theorem Table.look_exact (vs : List Terminal.Vt.Vt) (v : Terminal.Vt.Vt) :
    (Table.look (Table.looked vs) v).2 = Table.render v :=
  (Table.look_render _ (Table.looks_drawnBy vs [] fun _ member => nomatch member) v).1

/-! ## A control's answer means what happened -/

/-- **A conversation's control of an attach or a table that converses writable with its session's
daemon on this host**: taken as `fence` takes it. -/
theorem converse_local (s : State) (ctx : Option (Option Id)) (key : Id)
    (messages : List Session.Wire.Msg) (w : Watch Session.Wire.Decoder) (near : Near)
    (held : s.watching key = some w) (writable : w.converses = some false)
    (local_ : w.near? = some near) :
    converse s ctx key false (.ok messages) = fence s ctx key w near messages := by
  unfold converse
  rw [held]
  cases w with
  | stream readOnly _ _ link =>
    cases link with
    | near
      pending =>
      simp only [Watch.converses, Watch.near?, Option.some.injEq] at writable local_
      subst writable local_
      rfl
    | far _ => simp [Watch.near?] at local_
  | table readOnly _ _ _ _ _ link =>
    cases link with
    | near
      pending =>
      simp only [Watch.converses, Watch.near?, Option.some.injEq] at writable local_
      subst writable local_
      rfl
    | far _ => simp [Watch.near?] at local_
  | _ => simp [Watch.converses] at writable

/-- **A conversation's control of an attach or a table that converses writable over a bridge to a
host**: forwarded as `forward` forwards it. -/
theorem converse_far (s : State) (ctx : Option (Option Id)) (key : Id)
    (messages : List Session.Wire.Msg) (w : Watch Session.Wire.Decoder) (far : Far)
    (held : s.watching key = some w) (writable : w.converses = some false)
    (bridged : w.far? = some far) :
    converse s ctx key false (.ok messages) = forward s ctx key w far messages := by
  unfold converse
  rw [held]
  cases w with
  | stream readOnly _ _ link =>
    cases link with
    | near _ => simp [Watch.far?] at bridged
    | far bridge =>
      simp only [Watch.converses, Watch.far?, Option.some.injEq] at writable bridged
      subst writable bridged
      rfl
  | table readOnly _ _ _ _ _ link =>
    cases link with
    | near _ => simp [Watch.far?] at bridged
    | far bridge =>
      simp only [Watch.converses, Watch.far?, Option.some.injEq] at writable bridged
      subst writable bridged
      rfl
  | _ => simp [Watch.converses] at writable

/-- **A conversation's control of an attach or a table that converses read-only**: refused, handing
the connection nothing. -/
theorem converse_readOnly (s : State) (ctx : Option (Option Id)) (key : Id)
    (messages : List Session.Wire.Msg)
    (readsOnly : (s.watching key).bind Watch.converses = some true) :
    converse s ctx key false (.ok messages) = (s, [], .now (.error readOnlyRefused)) := by
  unfold converse
  cases h : s.watching key with
  | none => simp [h] at readsOnly
  | some w =>
    rw [h] at readsOnly
    cases w with
    | stream readOnly _ _
      _ =>
      simp only [Option.bind, Watch.converses, Option.some.injEq] at readsOnly
      subst readsOnly
      rfl
    | table readOnly _ _ _ _
      _ =>
      simp only [Option.bind, Watch.converses, Option.some.injEq] at readsOnly
      subst readsOnly
      rfl
    | _ => simp [Watch.converses] at readsOnly

/-- **A conversation's control of what does not converse**: refused as naming no subscription. -/
theorem converse_unconversed (s : State) (ctx : Option (Option Id)) (key : Id)
    (messages : List Session.Wire.Msg)
    (unconversed : (s.watching key).bind Watch.converses = none) :
    converse s ctx key false (.ok messages) = (s, [], .now (.error noSuchSubscription)) := by
  unfold converse
  cases h : s.watching key with
  | none => rfl
  | some w =>
    rw [h] at unconversed
    cases w with
    | stream _ _ _ _ => simp [Watch.converses] at unconversed
    | table _ _ _ _ _ _ => simp [Watch.converses] at unconversed
    | _ => rfl

/-- Events each alone, joined, are the events. -/
theorem flatten_singletons : ∀ events : List Input.Event, (events.map fun e => [e]).flatten = events
  | [] => rfl
  | e :: rest => by
    rw [List.map_cons, List.flatten_cons, flatten_singletons rest]; rfl

/-- The groups of key events a control forwards to a host hold the events, in order. -/
theorem Far.groups_flatten (asks : Bool) (events : List Input.Event) :
    (Far.groups asks events).flatten = events := by
  unfold Far.groups
  split
  · exact List.flatten_singleton
  · exact flatten_singletons events

/-- Each group of key events a control forwards to a host fits a line to it, when each event
alone does. -/
theorem Far.groups_fit {asks : Bool} {events : List Input.Event}
    (fit : (events.all fun e => Far.fits asks (Far.keysLine [e])) = true) :
    ∀ g ∈ Far.groups asks events, Far.fits asks (Far.keysLine g) = true := by
  unfold Far.groups
  split
  · rename_i whole
    intro g member
    rw [List.mem_singleton.mp member]
    simp only [Bool.and_eq_true] at whole
    exact whole.2
  · intro g member
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
    exact List.all_eq_true.mp fit e he

/-- A control forwards a host no group of key events exactly when it carries none. -/
theorem Far.groups_eq_nil (asks : Bool) (events : List Input.Event) :
    Far.groups asks events = [] ↔ events = [] := by
  constructor
  · intro none
    have := Far.groups_flatten asks events
    rw [none] at this
    exact this.symm
  · rintro rfl
    rfl

/-- `session/keys` of events `Stroke.events?` does not read: refused as invalid params. -/
theorem converseKeys_unread {s : State} {ctx : Option (Option Id)} {key : Id}
    {strokes : List Stroke} (unread : Stroke.events? strokes = none) :
    converseKeys s ctx key strokes =
      (s, [], .now (.error (ExactJSON.RPC.invalidParams unreadStroke))) := by
  unfold converseKeys
  rw [unread]

/-- `session/keys` of what does not converse writable over a bridge to a host: a control of its
keys messages, as `converse` takes it. -/
theorem converseKeys_near {s : State} {ctx : Option (Option Id)} {key : Id} {strokes : List Stroke}
    {events : List Input.Event} (read : Stroke.events? strokes = some events)
    (unbridged :
      ∀ w far,
        s.watching key = some w → w.converses = some false → w.link? = some (.far far) → False) :
    converseKeys s ctx key strokes =
      converse s ctx key false (.ok (Session.Wire.keyFrames events)) := by
  unfold converseKeys
  rw [read]
  dsimp only
  cases hk : s.watching key with
  | none => rfl
  | some w =>
    dsimp only
    split
    · next far writable bridged => exact (unbridged w far hk writable bridged).elim
    · rfl

/-- `session/keys` of an attach or a table that converses writable over a bridge to a host: its
events forwarded in groups each on a line that fits, or refused, or dropped. -/
theorem converseKeys_far {s : State} {ctx : Option (Option Id)} {key : Id} {strokes : List Stroke}
    {events : List Input.Event} {w : Watch Session.Wire.Decoder} {far : Far}
    (read : Stroke.events? strokes = some events) (held : s.watching key = some w)
    (writable : w.converses = some false) (bridged : w.link? = some (.far far)) :
    converseKeys s ctx key strokes =
      match ctx with
      | some asker =>
        if events.all fun e => Far.fits asker.isSome (Far.keysLine [e]) then
          forward s ctx key w far
            ((Far.groups asker.isSome events).map fun g => .keys (g.map .event))
        else
          if asker.isSome then (s, [], .now (.error (ExactJSON.RPC.invalidParams keysTooLong)))
          else (s, [], .now (.ok (.done, {})))
      | none => (s, [], .now (.error (refused controlAlone))) := by
  unfold converseKeys
  rw [read]
  dsimp only
  rw [held]
  dsimp only
  rw [writable, bridged]
  rfl

/-- A ready connection handles `session/keys` as its subscription's conversation. -/
theorem handleCall_keys (ctx : Option (Option Id)) (limit : Nat) (s : State) (version : String)
    (ready : s.phase = .ready version) (strokes : List Stroke) (key : Id) :
    handleCall ctx limit s (.«session/keys» strokes key) = converseKeys s ctx key strokes := by
  simp only [handleCall, ready, readyCall]

/-- A ready connection's line that holds one request alone, of a call `Method.reader` reads and that
is no handshake's, whose call its handling answers at once: what the handling does, then the
request's answer, by its id. -/
theorem step_answered_call (s : State) (v : ExactJSON.Value) (n : Id) (method : String)
    (params : ExactJSON.Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some n, method, params))
    (read : Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (greets : m.greets = false) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (handled :
      handleCall (some (some n)) (s.nextTicket + maxAsks) s m = (after, effects, .now answer)) :
    step s (.received (.ok v)) =
      (after,
        effects ++
          [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) := by
  have hs : single (.ok v) = some (some n) := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show received s (.ok v) = _
  simp only [received, hs, hc, greets, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handled, List.append_nil]
  cases answer with
  | ok fs =>
    obtain ⟨found, shows⟩ := fs
    simp [Slot.streams, Slot.waits, Slot.answer?, respondIn_one asked read, Except.map]
  | error e => simp [Slot.streams, Slot.waits, Slot.answer?, respondIn_one asked read, Except.map]

/-- A ready connection's line that holds one request alone, of a call `Method.reader` reads and that
is no handshake's, whose call its handling answers later, as a subscription or a host does: what
the handling does, and no answer yet. -/
theorem step_streamed_call (s : State) (v : ExactJSON.Value) (n : Id) (method : String)
    (params : ExactJSON.Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some n, method, params))
    (read : Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (greets : m.greets = false) (after : State) (effects : List Effect)
    (handled :
      handleCall (some (some n)) (s.nextTicket + maxAsks) s m = (after, effects, .stream)) :
    step s (.received (.ok v)) = (after, effects) := by
  have hs : single (.ok v) = some (some n) := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show received s (.ok v) = _
  simp only [received, hs, hc, greets, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handled, List.append_nil]
  simp [Slot.streams]

/-- A ready connection handles `session/input` as its subscription's conversation. -/
theorem handleCall_input (ctx : Option (Option Id)) (limit : Nat) (s : State) (version : String)
    (ready : s.phase = .ready version) (data : String) (key : Id) :
    handleCall ctx limit s (.«session/input» data key) =
      converse s ctx key false (keyFrames data) := by
  simp only [handleCall, ready, readyCall]

/-- A ready connection handles `session/resize` of a subscription as its conversation. -/
theorem handleCall_resize (ctx : Option (Option Id)) (limit : Nat) (s : State) (version : String)
    (ready : s.phase = .ready version) (cols rows : Nat) (key : Id) :
    handleCall ctx limit s (.«session/resize» cols none rows (some key)) =
      converse s ctx key false (sizeFrames cols rows) := by
  simp only [handleCall, ready, readyCall]

/-- A size the emulator keeps as it is is one from 1 to 1000. -/
theorem clampDim_same (n : Nat) : Terminal.Vt.clampDim n = n ↔ 1 ≤ n ∧ n ≤ 1000 := by
  simp only [Terminal.Vt.clampDim]
  omega

/-- `session/resize` takes a size from 1 to 1000 each way. -/
theorem sizeFrames_sizable {cols rows : Nat} (sizable : Sizable cols rows) :
    sizeFrames cols rows = .ok [.resize cols.toUInt32 rows.toUInt32] := by
  unfold sizeFrames
  rw [ite_eq_left
      ⟨(clampDim_same cols).mpr ⟨sizable.1, sizable.2.1⟩,
        (clampDim_same rows).mpr ⟨sizable.2.2.1, sizable.2.2.2⟩⟩]

/-- `session/resize` refuses a size past 1 to 1000. -/
theorem sizeFrames_unsizable {cols rows : Nat} (unsizable : ¬Sizable cols rows) :
    sizeFrames cols rows = .error sizeRange := by
  unfold sizeFrames
  rw [ite_eq_right fun same =>
      unsizable
        (by
          have c := (clampDim_same cols).mp same.1
          have r := (clampDim_same rows).mp same.2
          exact ⟨c.1, c.2, r.1, r.2⟩)]

/-- `session/input`'s keys, when its data decodes. -/
theorem keyFrames_decoded {data : String} {bytes : List UInt8}
    (decoded : Base64.decode data.toList = some bytes) :
    keyFrames data = .ok (Session.Wire.inputFrames bytes) := by simp [keyFrames, decoded]

/-- `session/input`'s request, as `typing` writes it, is read as its call. -/
theorem typing_line (n key : Id) (data : String) :
    ExactJSON.RPC.request? (request n "session/input" (Keys.json { data, subscription := key })) =
        some (some n, "session/input", Keys.json { data, subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/input", Keys.json { data, subscription := key })]) =
        .ok (.«session/input» data key) :=
  ⟨request?_request n "session/input" _, Method.reader_json (.«session/input» data key)⟩

/-- `session/resize`'s request of a subscription, as `sizing` writes it, is read as its call. -/
theorem sizing_line (n key : Id) (cols rows : Nat) :
    ExactJSON.RPC.request?
          (request n "session/resize" (Sized.json { cols, rows, subscription := key })) =
        some (some n, "session/resize", Sized.json { cols, rows, subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/resize", Sized.json { cols, rows, subscription := key })]) =
        .ok (.«session/resize» cols none rows (some key)) :=
  ⟨request?_request n "session/resize" _,
    Method.reader_json (.«session/resize» cols none rows (some key))⟩

/-- What a ready connection does with `session/input` of the subscription `key`: what its
conversation does, then its answer. -/
theorem step_typing (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (data : String) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed :
      converse s (some (some n)) key false (keyFrames data) = (after, effects, .now answer)) :
    step s (typing n key data) =
      (after,
        effects ++ [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) :=
  step_answered_call s _ n _ _ _ (typing_line n key data).1 (typing_line n key data).2 rfl after
    effects answer
    (by
      rw [handleCall_input _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/input` of the subscription `key` that its
conversation forwards to a host: what its conversation does, and no answer yet. -/
theorem step_typing_streams (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (data : String) (after : State) (effects : List Effect)
    (conversed :
      converse s (some (some n)) key false (keyFrames data) = (after, effects, .stream)) :
    step s (typing n key data) = (after, effects) :=
  step_streamed_call s _ n _ _ _ (typing_line n key data).1 (typing_line n key data).2 rfl after
    effects
    (by
      rw [handleCall_input _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/resize` of the subscription `key`: what its
conversation does, then its answer. -/
theorem step_sizing (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (cols rows : Nat) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed :
      converse s (some (some n)) key false (sizeFrames cols rows) = (after, effects, .now answer)) :
    step s (sizing n key cols rows) =
      (after,
        effects ++ [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) :=
  step_answered_call s _ n _ _ _ (sizing_line n key cols rows).1 (sizing_line n key cols rows).2 rfl
    after effects answer
    (by
      rw [handleCall_resize _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/resize` of the subscription `key` that its
conversation forwards to a host: what its conversation does, and no answer yet. -/
theorem step_sizing_streams (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (cols rows : Nat) (after : State) (effects : List Effect)
    (conversed :
      converse s (some (some n)) key false (sizeFrames cols rows) = (after, effects, .stream)) :
    step s (sizing n key cols rows) = (after, effects) :=
  step_streamed_call s _ n _ _ _ (sizing_line n key cols rows).1 (sizing_line n key cols rows).2 rfl
    after effects
    (by
      rw [handleCall_resize _ _ s version ready]; exact conversed)

/-- **A control of this host's session, as a line's request alone**, whose step answers it as
`fence` answers it and otherwise writes what `fence` writes, does what `Fenced` says. -/
theorem fence_fences (s : State) (n key : Id) (w : Watch Session.Wire.Decoder) (near : Near)
    (messages : List Session.Wire.Msg) (after : State × List Effect)
    (held : s.watching key = some w)
    (answered :
      ∀ (s' : State) (effects : List Effect)
        (answer : Except ExactJSON.RPC.Error (Api.Found × Shows)),
        fence s (some (some n)) key w near messages = (s', effects, .now answer) →
          after =
            (s',
              effects ++
                [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]))
    (streamed :
      ∀ (s' : State) (effects : List Effect),
        fence s (some (some n)) key w near messages = (s', effects, .stream) →
          after = (s', effects)) :
    Fenced State.watching result key n w near messages after := by
  refine ⟨fun empty => ?_, fun nonempty room => ?_, fun nonempty full => ?_⟩
  · rw [answered s [] (.ok (.done, {})) (by simp [fence, empty])]
    rfl
  · rw [streamed (s.setWatch key (w.withLink (.near (near.took n (Near.keyed messages)))))
        [.relay key (some n) (messages ++ near.fence)]
        (by simp only [fence, nonempty, room, ↓reduceIte])]
    refine ⟨rfl, ?_⟩
    show (s.setWatch key _).watching key = _
    rw [setWatch_watching, ite_eq_left rfl, held]
    rfl
  · rw [answered s [] (.error nearFull)
        (by simp only [fence, nonempty, Nat.not_lt.mpr full, ↓reduceIte])]
    rfl

/-- **A control forwarded over a bridge, as a line's request alone**, whose step answers it as
`forward` answers it and otherwise writes what `forward` writes, does what `Forwards` says. -/
theorem forward_forwards (s : State) (n key : Id) (w : Watch Session.Wire.Decoder) (far : Far)
    (messages : List Session.Wire.Msg) (after : State × List Effect)
    (held : s.watching key = some w)
    (answered :
      ∀ (s' : State) (effects : List Effect)
        (answer : Except ExactJSON.RPC.Error (Api.Found × Shows)),
        forward s (some (some n)) key w far messages = (s', effects, .now answer) →
          after =
            (s',
              effects ++
                [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]))
    (streamed :
      ∀ (s' : State) (effects : List Effect),
        forward s (some (some n)) key w far messages = (s', effects, .stream) →
          after = (s', effects)) :
    Forwards State.watching result key n w far messages after := by
  refine ⟨fun empty => ?_, fun nonempty room => ?_, fun nonempty full => ?_⟩
  · rw [answered s [] (.ok (.done, {})) (by simp [forward, empty])]
    rfl
  · rw [streamed
        (s.setWatch key
          (w.withLink
            (.far
              { far with awaiting := far.awaiting ++ [{ asker := n, owed := messages.length }] })))
        [.forward key (some n) messages] (by simp only [forward, nonempty, room, ↓reduceIte])]
    refine ⟨rfl, ?_⟩
    show (s.setWatch key _).watching key = _
    rw [setWatch_watching, ite_eq_left rfl, held]
    rfl
  · rw [answered s [] (.error (farFull far.host))
        (by simp [forward, nonempty, Nat.not_le.mpr full])]
    rfl

/-- An attach or a table that converses converses read-only once its connection parted, and the
parting answers every control its link awaits that its daemon did not confirm or its host gave no
answer, its link awaiting nothing more. -/
theorem parted_converses (s : State) (version : String) (ready : s.phase = .ready version)
    (key : Id) (w : Watch Session.Wire.Decoder) (link : Link) (held : s.watching key = some w)
    (linked : w.link? = some link) :
    (step s (.parted key none)).2 = link.settle ∧
      ((step s (.parted key none)).1.watching key).bind Watch.converses = some true ∧
      ((step s (.parted key none)).1.watching key).bind Watch.link? = some link.drained := by
  show
    (parted s key none).2 = _ ∧
      ((parted s key none).1.watching key).bind Watch.converses = _ ∧
      ((parted s key none).1.watching key).bind Watch.link? = _
  unfold parted
  rw [ready, held]
  cases w with
  | stream readOnly dec pending
    l =>
    simp only [Watch.link?, Option.some.injEq] at linked
    subst linked
    simp [setWatch_watching, held, Watch.converses, Watch.link?]
  | table readOnly v t l dec
    g =>
    simp only [Watch.link?, Option.some.injEq] at linked
    subst linked
    simp [setWatch_watching, held, Watch.converses, Watch.link?]
  | _ => simp [Watch.link?] at linked

/-- `session/detach`'s request of a subscription, as `detaching` writes it, is read as its call. -/
theorem detaching_line (n key : Id) :
    ExactJSON.RPC.request?
          (request n "session/detach" (Subscription.json { subscription := key })) =
        some (some n, "session/detach", Subscription.json { subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/detach", Subscription.json { subscription := key })]) =
        .ok (.«session/detach» none (some key)) :=
  ⟨request?_request n "session/detach" _, Method.reader_json (.«session/detach» none (some key))⟩

/-- A ready connection handles `session/detach` of a subscription as its conversation's end. -/
theorem handleCall_detach (ctx : Option (Option Id)) (limit : Nat) (s : State) (version : String)
    (ready : s.phase = .ready version) (key : Id) :
    handleCall ctx limit s (.«session/detach» none (some key)) =
      converse s ctx key true (.ok []) := by
  simp only [handleCall, ready, readyCall]

/-- What a ready connection does with `session/detach` of the subscription `key`: what its
conversation does, then its answer. -/
theorem step_detaching (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed : converse s (some (some n)) key true (.ok []) = (after, effects, .now answer)) :
    step s (detaching n key) =
      (after,
        effects ++ [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) :=
  step_answered_call s _ n _ _ _ (detaching_line n key).1 (detaching_line n key).2 rfl after effects
    answer
    (by
      rw [handleCall_detach _ _ s version ready]; exact conversed)

/-- **A conversation's end of an attach or a table open**: it drops the watch, answering every
control its link awaits (`Link.settle`), and is answered `done`. -/
theorem converse_detach_open (s : State) (ctx : Option (Option Id)) (key : Id)
    (w : Watch Session.Wire.Decoder) (link : Link) (held : s.watching key = some w)
    (linked : w.link? = some link) :
    converse s ctx key true (.ok []) = (s.dropWatch key, link.settle, .now (.ok (.done, {}))) := by
  unfold converse
  rw [held]
  cases w with
  | stream readOnly _ _ l =>
    simp only [Watch.link?, Option.some.injEq] at linked
    subst linked
    rfl
  | table readOnly _ _ _ _
    l =>
    simp only [Watch.link?, Option.some.injEq] at linked
    subst linked
    rfl
  | _ => simp [Watch.link?] at linked

/-- **A conversation's end of an attach or a table asked for and not answered yet**: it drops the
watch, answering its request `done`, and is answered `done`. -/
theorem converse_detach_asked (s : State) (ctx : Option (Option Id)) (key : Id)
    (w : Watch Session.Wire.Decoder) (held : s.watching key = some w)
    (pending :
      (∃ readOnly host, w = .attaching readOnly host) ∨
        ∃ readOnly host decoder, w = .tabling readOnly host decoder) :
    converse s ctx key true (.ok []) =
      (s.dropWatch key, [.answer key (result .done {})], .now (.ok (.done, {}))) := by
  unfold converse
  rw [held]
  rcases pending with ⟨readOnly, host, rfl⟩ | ⟨readOnly, host, decoder, rfl⟩ <;> rfl

/-- **`session/detach` of an attach or a table open** ends it, every control its link awaits
answered so, then the detach `done`. -/
theorem detach_open (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (w : Watch Session.Wire.Decoder) (link : Link) (held : s.watching key = some w)
    (linked : w.link? = some link) :
    (step s (detaching n key)).2 =
        link.settle ++ [.respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
      (step s (detaching n key)).1.watching key = none := by
  rw [step_detaching s version ready n key _ _ _ (converse_detach_open s _ key w link held linked)]
  refine ⟨rfl, ?_⟩
  rw [dropWatch_watching]
  simp

/-- **`session/detach` of an attach or a table asked for and not answered yet** ends it, its request
answered `done`, then the detach `done`. -/
theorem detach_asked (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (w : Watch Session.Wire.Decoder) (held : s.watching key = some w)
    (pending :
      (∃ readOnly host, w = .attaching readOnly host) ∨
        ∃ readOnly host decoder, w = .tabling readOnly host decoder) :
    (step s (detaching n key)).2 =
        [.answer key (result .done {}),
          .respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
      (step s (detaching n key)).1.watching key = none := by
  rw [step_detaching s version ready n key _ _ _ (converse_detach_asked s _ key w held pending)]
  refine ⟨rfl, ?_⟩
  rw [dropWatch_watching]
  simp

/-- **A host's answer of a watch with a bridge** is taken as `Far.hear` takes it. -/
theorem replied_far (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (answer : Except ExactJSON.RPC.Error Value) (w : Watch Session.Wire.Decoder) (far : Far)
    (held : s.watching key = some w) (bridged : w.far? = some far) :
    (step s (.replied key answer)).2 = (Far.hear (result .done {}) far answer).2 ∧
      (step s (.replied key answer)).1.watching key =
        some (w.withLink (.far (Far.hear (result .done {}) far answer).1)) := by
  show (replied s key answer).2 = _ ∧ (replied s key answer).1.watching key = _
  unfold replied
  simp only [ready, held, bridged, setWatch_watching, ↓reduceIte, Option.map_some, and_self]

/-- **A host's answer of a watch with no bridge** writes nothing. -/
theorem replied_near (s : State) (key : Id) (answer : Except ExactJSON.RPC.Error Value)
    (near : (s.watching key).bind Watch.far? = none) : (step s (.replied key answer)).2 = [] := by
  show (replied s key answer).2 = []
  unfold replied
  split
  · rename_i w _ held
    rw [held] at near
    simp only [Option.bind] at near
    simp only [near]
  · rfl

/-- An attach's or a table's request, performed, opens a watch under no id held yet only of the
session on the host it names. -/
theorem performs_host (s : State) (ctx : Option (Option Id)) (limit : Nat) (method : String)
    (req : Api.Request) (bytes : List UInt8) (host : Option String) (n : Id)
    (w : Watch Session.Wire.Decoder) (fresh : s.watching n = none)
    (watched : method = "session/attach" ∨ method = "session/table")
    (opened : (performs s ctx limit method req bytes host).1.watching n = some w) :
    w.host? = host := by
  rw [performs_asking s ctx limit method req bytes host n w fresh opened]
  rcases watched with rfl | rfl <;> rfl

/-- **`session/table` opens a table of the session its target names**, on the host after its first
`@` or on this one. -/
theorem table_host (s : State) (version : String) (ready : s.phase = .ready version) (n : Id)
    (tabling : Tabling) (w : Watch Session.Wire.Decoder) (fresh : s.watching n = none)
    (opened :
      (step s (.received (.ok (request n "session/table" tabling.json)))).1.watching n = some w) :
    w.host? = targetHost tabling.name := by
  have asked :
    ExactJSON.RPC.request? (request n "session/table" tabling.json) =
      some (some n, "session/table", tabling.json) :=
    request?_request n "session/table" _
  have watches :=
    (line_one s _ n _ _ _ asked
        (Method.reader_json (.«session/table» tabling.name tabling.readOnly?)) rfl version ready).2
  change (step s _).1.watches.lookup n = some w at opened
  rw [watches] at opened
  change
    (readyCall _ _ s (.«session/table» tabling.name tabling.readOnly?)).1.watching n =
      some w at opened
  simp only [readyCall, Method.call?] at opened
  split at opened
  · exact performs_host s _ _ _ _ _ _ n w fresh (.inr rfl) opened
  · rw [fresh] at opened
    cases opened

/-- **`session/attach` opens an attach of the session its target names**, on the host after its
first `@` or on this one. -/
theorem attach_host (s : State) (version : String) (ready : s.phase = .ready version) (n : Id)
    (attaching : Attaching) (w : Watch Session.Wire.Decoder) (fresh : s.watching n = none)
    (opened :
      (step s (.received (.ok (request n "session/attach" attaching.json)))).1.watching n =
        some w) :
    w.host? = targetHost attaching.name := by
  have asked :
    ExactJSON.RPC.request? (request n "session/attach" attaching.json) =
      some (some n, "session/attach", attaching.json) :=
    request?_request n "session/attach" _
  have watches :=
    (line_one s _ n _ _ _ asked
        (Method.reader_json
          (.«session/attach» attaching.command? attaching.name attaching.readOnly?))
        rfl version ready).2
  change (step s _).1.watches.lookup n = some w at opened
  rw [watches] at opened
  change
    (readyCall _ _ s
            (.«session/attach» attaching.command? attaching.name attaching.readOnly?)).1.watching
        n =
      some w at opened
  simp only [readyCall, Method.call?] at opened
  split at opened
  · exact performs_host s _ _ _ _ _ _ n w fresh (.inl rfl) opened
  · rw [fresh] at opened
    cases opened

/-! ## Notifications of a conversation, and an unsubscribe -/

/-- A notification `serve` writes is a request object with no id, with its method and params. -/
theorem notification_request? (method : String) (ms : List (String × Value)) :
    ExactJSON.RPC.request? (notification method (.tableOf ms)) =
      some (none, method, .tableOf ms) := ExactJSON.RPC.request?_notification method rfl

/-- `session/input` as a notification, as `typingNote` writes it, is read as its call. -/
theorem typingNote_line (key : Id) (data : String) :
    ExactJSON.RPC.request?
          (notification "session/input" (Keys.json { data, subscription := key })) =
        some (none, "session/input", Keys.json { data, subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/input", Keys.json { data, subscription := key })]) =
        .ok (.«session/input» data key) :=
  ⟨notification_request? "session/input" _, Method.reader_json (.«session/input» data key)⟩

/-- `session/resize` of a subscription as a notification, as `sizingNote` writes it, is read as its
call. -/
theorem sizingNote_line (key : Id) (cols rows : Nat) :
    ExactJSON.RPC.request?
          (notification "session/resize" (Sized.json { cols, rows, subscription := key })) =
        some (none, "session/resize", Sized.json { cols, rows, subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/resize", Sized.json { cols, rows, subscription := key })]) =
        .ok (.«session/resize» cols none rows (some key)) :=
  ⟨notification_request? "session/resize" _,
    Method.reader_json (.«session/resize» cols none rows (some key))⟩

/-- A ready connection's line that holds one notification alone, of a call `Method.reader` reads
and that is no handshake's, whose call its handling answers at once: what the handling does, and
no response. -/
theorem step_noted_call (s : State) (v : ExactJSON.Value) (method : String)
    (params : ExactJSON.Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (none, method, params))
    (read : Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (greets : m.greets = false) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (handled :
      handleCall (some none) (s.nextTicket + maxAsks) s m = (after, effects, .now answer)) :
    step s (.received (.ok v)) = (after, effects) := by
  have hs : single (.ok v) = some none := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show received s (.ok v) = _
  simp only [received, hs, hc, greets, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handled, List.append_nil]
  cases answer <;>
    simp [Slot.streams, Slot.waits, Slot.answer?, respondIn_notification Method.reader asked]

/-- What a ready connection does with `session/input` of the subscription `key` as a notification:
what its conversation does, and no response. -/
theorem step_typingNote (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (data : String) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed :
      converse s (some none) key false (keyFrames data) = (after, effects, .now answer)) :
    step s (typingNote key data) = (after, effects) :=
  step_noted_call s _ _ _ _ (typingNote_line key data).1 (typingNote_line key data).2 rfl after
    effects answer
    (by
      rw [handleCall_input _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/resize` of the subscription `key` as a notification:
what its conversation does, and no response. -/
theorem step_sizingNote (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (cols rows : Nat) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed :
      converse s (some none) key false (sizeFrames cols rows) = (after, effects, .now answer)) :
    step s (sizingNote key cols rows) = (after, effects) :=
  step_noted_call s _ _ _ _ (sizingNote_line key cols rows).1 (sizingNote_line key cols rows).2 rfl
    after effects answer
    (by
      rw [handleCall_resize _ _ s version ready]; exact conversed)

/-- **Keys and a size as notifications of an attach or a table that converses writable with its
session's daemon on this host** go on its connection as they are, awaiting nothing and changing
nothing. -/
theorem noted_local (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (data : String) (bytes : List UInt8) (cols rows : Nat) (w : Watch Session.Wire.Decoder)
    (near : Near) (held : s.watching key = some w) (writable : w.converses = some false)
    (local_ : w.near? = some near) :
    (Base64.decode data.toList = some bytes →
        ∃ chunks : List (List UInt8),
          chunks.flatten = bytes ∧
            step s (typingNote key data) =
              (s, [.relay key none (chunks.map Session.Wire.Msg.input)])) ∧
      (Sizable cols rows →
        step s (sizingNote key cols rows) =
          (s, [.relay key none [.resize cols.toUInt32 rows.toUInt32]])) := by
  refine ⟨fun decoded => ?_, fun sizable => ?_⟩
  · obtain ⟨chunks, frames, flat, -⟩ := Session.Wire.inputFrames_exact bytes
    refine ⟨chunks, flat, ?_⟩
    rw [← frames]
    exact
      step_typingNote s version ready key data s _ (.ok (.done, {}))
        (by
          rw [keyFrames_decoded decoded, converse_local s _ key _ w near held writable local_]
          rfl)
  · exact
      step_sizingNote s version ready key cols rows s _ (.ok (.done, {}))
        (by
          rw [sizeFrames_sizable sizable, converse_local s _ key _ w near held writable local_]
          rfl)

/-- **Keys and a size as notifications of an attach or a table that converses writable over a
bridge to a host** are forwarded as they are, awaiting nothing and changing nothing. -/
theorem noted_far (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (data : String) (bytes : List UInt8) (cols rows : Nat) (w : Watch Session.Wire.Decoder)
    (far : Far) (held : s.watching key = some w) (writable : w.converses = some false)
    (bridged : w.far? = some far) :
    (Base64.decode data.toList = some bytes →
        ∃ chunks : List (List UInt8),
          chunks.flatten = bytes ∧
            step s (typingNote key data) =
              (s, [.forward key none (chunks.map Session.Wire.Msg.input)])) ∧
      (Sizable cols rows →
        step s (sizingNote key cols rows) =
          (s, [.forward key none [.resize cols.toUInt32 rows.toUInt32]])) := by
  refine ⟨fun decoded => ?_, fun sizable => ?_⟩
  · obtain ⟨chunks, frames, flat, -⟩ := Session.Wire.inputFrames_exact bytes
    refine ⟨chunks, flat, ?_⟩
    rw [← frames]
    exact
      step_typingNote s version ready key data s _ (.ok (.done, {}))
        (by
          rw [keyFrames_decoded decoded, converse_far s _ key _ w far held writable bridged]
          rfl)
  · exact
      step_sizingNote s version ready key cols rows s _ (.ok (.done, {}))
        (by
          rw [sizeFrames_sizable sizable, converse_far s _ key _ w far held writable bridged]
          rfl)

/-- **A conversation's control that hands nothing over**: one of what does not converse writable,
or whose params are not taken, is answered at once and changes nothing. -/
theorem converse_still (s : State) (ctx : Option (Option Id)) (key : Id)
    (messages : Except String (List Session.Wire.Msg))
    (still : (s.watching key).bind Watch.converses ≠ some false ∨ ∃ why, messages = .error why) :
    ∃ answer, converse s ctx key false messages = (s, [], .now answer) := by
  rcases still with idle | ⟨why, rfl⟩
  · cases messages with
    | error why => exact ⟨_, rfl⟩
    | ok messages =>
      cases h : (s.watching key).bind Watch.converses with
      | none => exact ⟨_, converse_unconversed s ctx key messages h⟩
      | some readOnly =>
        cases readOnly with
        | true => exact ⟨_, converse_readOnly s ctx key messages h⟩
        | false => exact absurd h idle
  · exact ⟨_, rfl⟩

/-- **Keys and a size as notifications of what does not converse writable** change nothing and
write nothing. -/
theorem noted_still (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (data : String) (cols rows : Nat) (still : (s.watching key).bind Watch.converses ≠ some false) :
    step s (typingNote key data) = (s, []) ∧ step s (sizingNote key cols rows) = (s, []) := by
  obtain ⟨a, typed⟩ := converse_still s (some none) key (keyFrames data) (.inl still)
  obtain ⟨b, sized⟩ := converse_still s (some none) key (sizeFrames cols rows) (.inl still)
  exact
    ⟨step_typingNote s version ready key data s [] a typed,
      step_sizingNote s version ready key cols rows s [] b sized⟩

/-- **Keys as a notification whose data is no base64** change nothing and write nothing. -/
theorem typingNote_undecoded (s : State) (version : String) (ready : s.phase = .ready version)
    (key : Id) (data : String) (undecoded : Base64.decode data.toList = none) :
    step s (typingNote key data) = (s, []) := by
  have refused : keyFrames data = .error notBase64 := by simp [keyFrames, undecoded]
  obtain ⟨a, typed⟩ := converse_still s (some none) key (keyFrames data) (.inr ⟨_, refused⟩)
  exact step_typingNote s version ready key data s [] a typed

/-- **A size as a notification past 1 to 1000** changes nothing and writes nothing. -/
theorem sizingNote_unsizable (s : State) (version : String) (ready : s.phase = .ready version)
    (key : Id) (cols rows : Nat) (unsizable : ¬Sizable cols rows) :
    step s (sizingNote key cols rows) = (s, []) := by
  obtain ⟨a, sized⟩ :=
    converse_still s (some none) key (sizeFrames cols rows)
      (.inr ⟨_, sizeFrames_unsizable unsizable⟩)
  exact step_sizingNote s version ready key cols rows s [] a sized

/-- `sessions/unsubscribe`'s request, as `unsubscribingFrom` writes it, is read as its call. -/
theorem unsubscribing_line (n key : Id) :
    ExactJSON.RPC.request?
          (request n "sessions/unsubscribe" (Subscription.json { subscription := key })) =
        some (some n, "sessions/unsubscribe", Subscription.json { subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("sessions/unsubscribe", Subscription.json { subscription := key })]) =
        .ok (.«sessions/unsubscribe» key) :=
  ⟨request?_request n "sessions/unsubscribe" _, Method.reader_json (.«sessions/unsubscribe» key)⟩

/-- A ready connection handles `sessions/unsubscribe` as `unsubscribe` does. -/
theorem handleCall_unsubscribe (ctx : Option (Option Id)) (limit : Nat) (s : State)
    (version : String) (ready : s.phase = .ready version) (key : Id) :
    handleCall ctx limit s (.«sessions/unsubscribe» key) = unsubscribe s key := by
  simp only [handleCall, ready, readyCall]

/-- An unsubscribe of a watch the connection holds is answered `done` at once. -/
theorem unsubscribe_slot (s : State) (key : Id) (w : Watch Session.Wire.Decoder)
    (held : s.watching key = some w) : (unsubscribe s key).2.2 = .now (.ok (.done, {})) := by
  have named : s.subscription = some key ∨ (s.watching key).isSome :=
    .inr
      (by
        rw [held]; rfl)
  unfold unsubscribe
  rw [ite_eq_left named]

/-- **An unsubscribe ends what it names**: the connection holds no watch under its key. -/
theorem unsubscribe_drops (s : State) (key : Id) : (unsubscribe s key).1.watching key = none := by
  unfold unsubscribe
  split
  · rw [dropWatch_watching]
    simp
  · rename_i unnamed
    simp only [not_or] at unnamed
    simpa using unnamed.2

/-- What a ready connection does with `sessions/unsubscribe` of a watch it holds: what
`unsubscribe` does, then its answer `done`. -/
theorem step_unsubscribing (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (w : Watch Session.Wire.Decoder) (held : s.watching key = some w) :
    step s (unsubscribingFrom n key) =
      ((unsubscribe s key).1,
        (unsubscribe s key).2.1 ++ [.respond (ExactJSON.RPC.response n (.ok (result .done {})))]) :=
  step_answered_call s _ n _ _ _ (unsubscribing_line n key).1 (unsubscribing_line n key).2 rfl _ _
    (.ok (.done, {}))
    (by rw [handleCall_unsubscribe _ _ s version ready, ← unsubscribe_slot s key w held])

/-- **`sessions/unsubscribe` of an attach or a table open** ends it, every control its link awaits
answered so, then the unsubscribe `done`. -/
theorem unsubscribe_open (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (w : Watch Session.Wire.Decoder) (link : Link) (held : s.watching key = some w)
    (linked : w.link? = some link) :
    (step s (unsubscribingFrom n key)).2 =
        link.settle ++ [.respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
      (step s (unsubscribingFrom n key)).1.watching key = none := by
  have named : s.subscription = some key ∨ (s.watching key).isSome :=
    .inr
      (by
        rw [held]; rfl)
  have wrote : (unsubscribe s key).2.1 = link.settle := by
    unfold unsubscribe
    rw [ite_eq_left named, held]
    cases w with
    | stream readOnly _ _
      l =>
      simp only [Watch.link?, Option.some.injEq] at linked
      subst linked
      rfl
    | table readOnly _ _ _ _
      l =>
      simp only [Watch.link?, Option.some.injEq] at linked
      subst linked
      rfl
    | _ => simp [Watch.link?] at linked
  rw [step_unsubscribing s version ready n key w held, wrote]
  exact ⟨rfl, unsubscribe_drops s key⟩

/-- **`sessions/unsubscribe` of a watch asked for and not answered yet** ends it, its request
answered `done`, then the unsubscribe `done`. -/
theorem unsubscribe_asked (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (w : Watch Session.Wire.Decoder) (held : s.watching key = some w)
    (pending :
      (∃ history, w = .asked history) ∨
        (∃ readOnly host, w = .attaching readOnly host) ∨
        ∃ readOnly host decoder, w = .tabling readOnly host decoder) :
    (step s (unsubscribingFrom n key)).2 =
        [.answer key (result .done {}),
          .respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
      (step s (unsubscribingFrom n key)).1.watching key = none := by
  have named : s.subscription = some key ∨ (s.watching key).isSome :=
    .inr
      (by
        rw [held]; rfl)
  have wrote : (unsubscribe s key).2.1 = [.answer key (result .done {})] := by
    unfold unsubscribe
    rw [ite_eq_left named, held]
    rcases pending with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  rw [step_unsubscribing s version ready n key w held, wrote]
  exact ⟨rfl, unsubscribe_drops s key⟩

/-- **`sessions/unsubscribe` of a screen or a history open** ends it, and is answered `done`. -/
theorem unsubscribe_shown (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (w : Watch Session.Wire.Decoder) (held : s.watching key = some w)
    (shown : (∃ told latest, w = .screen told latest) ∨ ∃ pending, w = .history pending) :
    (step s (unsubscribingFrom n key)).2 =
        [.respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
      (step s (unsubscribingFrom n key)).1.watching key = none := by
  have named : s.subscription = some key ∨ (s.watching key).isSome :=
    .inr
      (by
        rw [held]; rfl)
  have wrote : (unsubscribe s key).2.1 = [] := by
    unfold unsubscribe
    rw [ite_eq_left named, held]
    rcases shown with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [step_unsubscribing s version ready n key w held, wrote]
  exact ⟨rfl, unsubscribe_drops s key⟩

/-- **A control's answer means what happened**, at a ready connection. -/
theorem controls_reach_spec (s : State) (version : String) (ready : s.phase = .ready version) :
    ControlsReach State.watching step result s := by
  intro key n data bytes cols rows answer tabling attaching
  refine
    ⟨fun decoded =>
      ⟨fun w near held writable local_ => ?_, fun w far held writable bridged => ?_,
        fun readsOnly => ?_, fun unconversed => ?_⟩,
      fun sizable =>
      ⟨fun w near held writable local_ => ?_, fun w far held writable bridged => ?_,
        fun readsOnly => ?_, fun unconversed => ?_⟩,
      fun unsizable => ?_, noted_local s version ready key data bytes cols rows,
      noted_far s version ready key data bytes cols rows, fun unheld =>
      noted_still s version ready key data cols rows
        (by
          rw [unheld]; simp),
      fun w held unwritable =>
      noted_still s version ready key data cols rows
        (by
          rw [held]; exact unwritable),
      typingNote_undecoded s version ready key data,
      sizingNote_unsizable s version ready key cols rows, parted_converses s version ready key,
      detach_open s version ready n key, detach_asked s version ready n key,
      unsubscribe_open s version ready n key, unsubscribe_asked s version ready n key,
      unsubscribe_shown s version ready n key, fun w far held bridged =>
      replied_far s version ready key answer w far held bridged, replied_near s key answer,
      fun w fresh opened => table_host s version ready n tabling w fresh opened,
      fun w fresh opened => attach_host s version ready n attaching w fresh opened⟩
  · obtain ⟨chunks, frames, flat, -⟩ := Session.Wire.inputFrames_exact bytes
    refine ⟨chunks, flat, ?_⟩
    rw [← frames]
    refine
      fence_fences s n key w near _ _ held
        (fun s' effects answer fenced =>
          step_typing s version ready n key data s' effects answer
            (by
              rw [keyFrames_decoded decoded, converse_local s _ key _ w near held writable local_]
              exact fenced))
        fun s' effects fenced =>
        step_typing_streams s version ready n key data s' effects
          (by
            rw [keyFrames_decoded decoded, converse_local s _ key _ w near held writable local_]
            exact fenced)
  · obtain ⟨chunks, frames, flat, -⟩ := Session.Wire.inputFrames_exact bytes
    refine ⟨chunks, flat, ?_⟩
    rw [← frames]
    refine
      forward_forwards s n key w far _ _ held
        (fun s' effects answer forwarded =>
          step_typing s version ready n key data s' effects answer
            (by
              rw [keyFrames_decoded decoded, converse_far s _ key _ w far held writable bridged]
              exact forwarded))
        fun s' effects forwarded =>
        step_typing_streams s version ready n key data s' effects
          (by
            rw [keyFrames_decoded decoded, converse_far s _ key _ w far held writable bridged]
            exact forwarded)
  · rw [step_typing s version ready n key data s [] (.error readOnlyRefused)
        (by rw [keyFrames_decoded decoded, converse_readOnly s _ key _ readsOnly])]
    rfl
  · rw [step_typing s version ready n key data s [] (.error noSuchSubscription)
        (by rw [keyFrames_decoded decoded, converse_unconversed s _ key _ unconversed])]
    rfl
  · exact
      (fence_fences s n key w near _ _ held
          (fun s' effects answer fenced =>
            step_sizing s version ready n key cols rows s' effects answer
              (by
                rw [sizeFrames_sizable sizable,
                  converse_local s _ key _ w near held writable local_]
                exact fenced))
          fun s' effects fenced =>
          step_sizing_streams s version ready n key cols rows s' effects
            (by
              rw [sizeFrames_sizable sizable, converse_local s _ key _ w near held writable local_]
              exact fenced)).2
  · exact
      (forward_forwards s n key w far _ _ held
          (fun s' effects answer forwarded =>
            step_sizing s version ready n key cols rows s' effects answer
              (by
                rw [sizeFrames_sizable sizable, converse_far s _ key _ w far held writable bridged]
                exact forwarded))
          fun s' effects forwarded =>
          step_sizing_streams s version ready n key cols rows s' effects
            (by
              rw [sizeFrames_sizable sizable, converse_far s _ key _ w far held writable bridged]
              exact forwarded)).2
  · rw [step_sizing s version ready n key cols rows s [] (.error readOnlyRefused)
        (by rw [sizeFrames_sizable sizable, converse_readOnly s _ key _ readsOnly])]
    rfl
  · rw [step_sizing s version ready n key cols rows s [] (.error noSuchSubscription)
        (by rw [sizeFrames_sizable sizable, converse_unconversed s _ key _ unconversed])]
    rfl
  · rw [step_sizing s version ready n key cols rows s []
        (.error (ExactJSON.RPC.invalidParams sizeRange))
        (by
          rw [sizeFrames_unsizable unsizable]; rfl)]
    rfl

/-! ## Key events reach their session as its terminal asks for them -/

/-- A watch of this host's session has no bridge to a host. -/
theorem Watch.unbridged_of_near {w : Watch Session.Wire.Decoder} {near : Near}
    (local_ : w.near? = some near) (far : Far) : w.link? ≠ some (.far far) := by
  cases w with
  | stream _ _ _ link =>
    cases link with
    | near _ => simp [Watch.link?]
    | far _ => simp [Watch.near?] at local_
  | table _ _ _ _ _ _ link =>
    cases link with
    | near _ => simp [Watch.link?]
    | far _ => simp [Watch.near?] at local_
  | _ => simp [Watch.near?] at local_

/-- Every event `Stroke.events?` reads weighs at most a payload or is a paste. -/
theorem Stroke.events_fit {strokes : List Stroke} {events : List Input.Event}
    (read : Stroke.events? strokes = some events) :
    ∀ e ∈ events, Session.Wire.weight e ≤ Session.Wire.maxPayload ∨ ∃ text, e = .paste text := by
  unfold Stroke.events? at read
  cases mapped : strokes.mapM Stroke.event? with
  | none =>
    rw [mapped] at read
    cases read
  | some es =>
    rw [mapped, Option.bind_some] at read
    split at read
    · rename_i all
      cases read
      intro e he
      have weighed := List.all_eq_true.mp all e he
      cases e with
      | paste text => exact .inr ⟨text, rfl⟩
      | key name mods => exact .inl (of_decide_eq_true weighed)
      | mouse m => exact .inl (of_decide_eq_true weighed)
    · cases read

/-- `session/keys`'s request, as `keying` writes it, is read as its call. -/
theorem keying_line (n key : Id) (strokes : List Stroke) :
    ExactJSON.RPC.request?
          (request n "session/keys" (Strokes.json { events := strokes, subscription := key })) =
        some (some n, "session/keys", Strokes.json { events := strokes, subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/keys", Strokes.json { events := strokes, subscription := key })]) =
        .ok (.«session/keys» strokes key) :=
  ⟨request?_request n "session/keys" _, Method.reader_json (.«session/keys» strokes key)⟩

/-- `session/keys` as a notification, as `keyingNote` writes it, is read as its call. -/
theorem keyingNote_line (key : Id) (strokes : List Stroke) :
    ExactJSON.RPC.request?
          (notification "session/keys" (Strokes.json { events := strokes, subscription := key })) =
        some (none, "session/keys", Strokes.json { events := strokes, subscription := key }) ∧
      Method.reader.fromValue?
          (.tableOf [("session/keys", Strokes.json { events := strokes, subscription := key })]) =
        .ok (.«session/keys» strokes key) :=
  ⟨notification_request? "session/keys" _, Method.reader_json (.«session/keys» strokes key)⟩

/-- What a ready connection does with `session/keys` of the subscription `key`: what its
conversation does, then its answer. -/
theorem step_keying (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (strokes : List Stroke) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed : converseKeys s (some (some n)) key strokes = (after, effects, .now answer)) :
    step s (keying n key strokes) =
      (after,
        effects ++ [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) :=
  step_answered_call s _ n _ _ _ (keying_line n key strokes).1 (keying_line n key strokes).2 rfl
    after effects answer
    (by
      rw [handleCall_keys _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/keys` of the subscription `key` that its
conversation hands on to await: what its conversation does, and no answer yet. -/
theorem step_keying_streams (s : State) (version : String) (ready : s.phase = .ready version)
    (n key : Id) (strokes : List Stroke) (after : State) (effects : List Effect)
    (conversed : converseKeys s (some (some n)) key strokes = (after, effects, .stream)) :
    step s (keying n key strokes) = (after, effects) :=
  step_streamed_call s _ n _ _ _ (keying_line n key strokes).1 (keying_line n key strokes).2 rfl
    after effects
    (by
      rw [handleCall_keys _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/keys` of the subscription `key` as a notification:
what its conversation does, and no response. -/
theorem step_keyingNote (s : State) (version : String) (ready : s.phase = .ready version) (key : Id)
    (strokes : List Stroke) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed : converseKeys s (some none) key strokes = (after, effects, .now answer)) :
    step s (keyingNote key strokes) = (after, effects) :=
  step_noted_call s _ _ _ _ (keyingNote_line key strokes).1 (keyingNote_line key strokes).2 rfl
    after effects answer
    (by
      rw [handleCall_keys _ _ s version ready]; exact conversed)

/-- **Key events reach their session as its terminal asks for them**, at a ready connection. -/
theorem keys_reach_spec (s : State) (version : String) (ready : s.phase = .ready version) :
    KeysReach State.watching step result s := by
  intro key n strokes
  refine
    ⟨fun events read =>
      ⟨fun w near held writable local_ => ?_, fun w far held writable bridged => ?_,
        fun readsOnly => ?_, fun unconversed => ?_⟩,
      fun unread => ?_⟩
  · have unbridged :
      ∀ w' far,
        s.watching key = some w' →
          w'.converses = some false → w'.link? = some (.far far) → False := by
      intro w' far held' _ link
      rw [held, Option.some.injEq] at held'
      subst held'
      exact Watch.unbridged_of_near local_ far link
    obtain ⟨groups, frames, joined, last, fits⟩ :=
      Session.Wire.keyFrames_fit events (Stroke.events_fit read)
    refine
      ⟨groups, joined, last, fun g member => fits _ (frames ▸ List.mem_map_of_mem member), ?_, ?_⟩
    · rw [← frames]
      exact
        fence_fences s n key w near _ _ held
          (fun s' effects answer fenced =>
            step_keying s version ready n key strokes s' effects answer
              (by
                rw [converseKeys_near read unbridged,
                  converse_local s _ key _ w near held writable local_]
                exact fenced))
          fun s' effects fenced =>
          step_keying_streams s version ready n key strokes s' effects
            (by
              rw [converseKeys_near read unbridged,
                converse_local s _ key _ w near held writable local_]
              exact fenced)
    · rw [← frames]
      exact
        step_keyingNote s version ready key strokes s _ (.ok (.done, {}))
          (by
            rw [converseKeys_near read unbridged,
              converse_local s _ key _ w near held writable local_]
            rfl)
  · have link := far?_link bridged
    refine ⟨fun fit => ?_, fun unfit => ?_, fun fit => ?_, fun unfit => ?_⟩
    · refine ⟨Far.groups true events, Far.groups_flatten true events, Far.groups_fit fit, ?_⟩
      exact
        forward_forwards s n key w far _ _ held
          (fun s' effects answer forwarded =>
            step_keying s version ready n key strokes s' effects answer
              (by
                rw [converseKeys_far read held writable link]
                simp only [Option.isSome_some, fit, ↓reduceIte]
                exact forwarded))
          fun s' effects forwarded =>
          step_keying_streams s version ready n key strokes s' effects
            (by
              rw [converseKeys_far read held writable link]
              simp only [Option.isSome_some, fit, ↓reduceIte]
              exact forwarded)
    · rw [step_keying s version ready n key strokes s []
          (.error (ExactJSON.RPC.invalidParams keysTooLong))
          (by
            rw [converseKeys_far read held writable link]
            simp only [Option.isSome_some, unfit, Bool.false_eq_true, ↓reduceIte])]
      rfl
    · refine ⟨Far.groups false events, Far.groups_flatten false events, Far.groups_fit fit, ?_⟩
      exact
        step_keyingNote s version ready key strokes s _ (.ok (.done, {}))
          (by
            rw [converseKeys_far read held writable link]
            simp only [Option.isSome_none, fit, ↓reduceIte]
            rfl)
    · exact
        step_keyingNote s version ready key strokes s [] (.ok (.done, {}))
          (by
            rw [converseKeys_far read held writable link]
            simp only [Option.isSome_none, unfit, Bool.false_eq_true, ↓reduceIte])
  · have unbridged :
      ∀ w' far,
        s.watching key = some w' →
          w'.converses = some false → w'.link? = some (.far far) → False := by
      intro w' far held' writable' _
      simp [held', writable'] at readsOnly
    refine ⟨?_, ?_⟩
    · rw [step_keying s version ready n key strokes s [] (.error readOnlyRefused)
          (by rw [converseKeys_near read unbridged, converse_readOnly s _ key _ readsOnly])]
      rfl
    · exact
        step_keyingNote s version ready key strokes s [] (.error readOnlyRefused)
          (by rw [converseKeys_near read unbridged, converse_readOnly s _ key _ readsOnly])
  · have unbridged :
      ∀ w' far,
        s.watching key = some w' →
          w'.converses = some false → w'.link? = some (.far far) → False := by
      intro w' far held' writable' _
      simp [held', writable'] at unconversed
    refine ⟨?_, ?_⟩
    · rw [step_keying s version ready n key strokes s [] (.error noSuchSubscription)
          (by rw [converseKeys_near read unbridged, converse_unconversed s _ key _ unconversed])]
      rfl
    · exact
        step_keyingNote s version ready key strokes s [] (.error noSuchSubscription)
          (by rw [converseKeys_near read unbridged, converse_unconversed s _ key _ unconversed])
  · refine ⟨?_, ?_⟩
    · rw [step_keying s version ready n key strokes s []
          (.error (ExactJSON.RPC.invalidParams unreadStroke)) (converseKeys_unread unread)]
      rfl
    · exact step_keyingNote s version ready key strokes s [] _ (converseKeys_unread unread)

/-- A step that hands no connection anything answers a writable attach's or table's size only once
its daemon confirmed what it never received, at any state that holds one of this host's session
whose daemon has nothing to confirm. -/
theorem controls_reach_rejects_unrelayed (s : State) (key : Id) (w : Watch Session.Wire.Decoder)
    (held : s.watching key = some w) (writable : w.converses = some false)
    (local_ : w.near? = some {}) : ¬ControlsReach State.watching (unrelayed step) result s := by
  intro h
  have fenced :=
    ((h key (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
          (by
            unfold Sizable; decide)).1
      w {} held writable local_
  have sent := (fenced.1 (List.cons_ne_nil _ _) (by decide)).1
  have handed :
    Effect.relay key (some (.integer 3))
        ([.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32] ++ Near.fence {}) ∈
      (unrelayed step s (sizing (.integer 3) key 1 1)).2 := by
    rw [sent]
    exact List.mem_singleton_self _
  simp [unrelayed, List.mem_filter] at handed

/-- A step that relays nothing awaiting no confirmation hands a size sent as a notification to no
session, at any state that holds an attach or a table that converses writable with its session's
daemon on this host. -/
theorem controls_reach_rejects_unnoted (s : State) (version : String)
    (ready : s.phase = .ready version) (key : Id) (w : Watch Session.Wire.Decoder) (near : Near)
    (held : s.watching key = some w) (writable : w.converses = some false)
    (local_ : w.near? = some near) : ¬ControlsReach State.watching (unnoted step) result s := by
  intro h
  have sizable : Sizable 1 1 := by
    unfold Sizable; decide
  have sized :=
    ((h key (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.1 w near held
          writable local_).2
      sizable
  have muted :
    unnoted step s (sizingNote key 1 1) =
      ((step s (sizingNote key 1 1)).1, (step s (sizingNote key 1 1)).2.filter Effect.prompted) :=
    rfl
  rw [muted,
    (noted_local s version ready key "" [] 1 1 w near held writable local_).2 sizable] at sized
  simp [Effect.prompted] at sized

/-- A step that answers no subscription's request at a line but a detach leaves unanswered the
request of a watch asked for and not answered yet that an unsubscribe ends, at any state that holds
one. -/
theorem controls_reach_rejects_unsubscribedUnanswered (s : State) (version : String)
    (ready : s.phase = .ready version) (key : Id) (w : Watch Session.Wire.Decoder)
    (held : s.watching key = some w)
    (pending :
      (∃ history, w = .asked history) ∨
        (∃ readOnly host, w = .attaching readOnly host) ∨
        ∃ readOnly host decoder, w = .tabling readOnly host decoder) :
    ¬ControlsReach State.watching (unsubscribedUnanswered step) result s := by
  intro h
  have ended :=
    ((h key (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩
            ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        w held pending).1
  have muted :
    (unsubscribedUnanswered step s (unsubscribingFrom (.integer 3) key)).2 =
      (step s (unsubscribingFrom (.integer 3) key)).2.filter fun e =>
        e.notAnswer ||
          detaches
            (.ok
              (request (.integer 3) "sessions/unsubscribe"
                (Subscription.json { subscription := key }))) :=
    rfl
  rw [muted, (unsubscribe_asked s version ready (.integer 3) key w held pending).1] at ended
  simp [Effect.notAnswer, detaches, (unsubscribing_line (.integer 3) key).1] at ended

/-- A step that answers no control a link awaits at a line but a detach leaves unanswered a size an
open attach or table hands its daemon when an unsubscribe ends it, at any state that holds one
whose link awaits its daemon's confirmation of a size. -/
theorem controls_reach_rejects_unsubscribedUnsettled (s : State) (version : String)
    (ready : s.phase = .ready version) (key : Id) (w : Watch Session.Wire.Decoder)
    (held : s.watching key = some w)
    (linked : w.link? = some (.near { fenced := [{ asker := .integer 3, keys := false }] })) :
    ¬ControlsReach State.watching (unsubscribedUnsettled step) result s := by
  intro h
  have ended :=
    ((h key (.integer 4) "" [] 1 1 (.ok .null) ⟨"", none⟩
            ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.1
        w _ held linked).1
  have muted :
    (unsubscribedUnsettled step s (unsubscribingFrom (.integer 4) key)).2 =
      (step s (unsubscribingFrom (.integer 4) key)).2.filter fun e =>
        e.notReply ||
          detaches
            (.ok
              (request (.integer 4) "sessions/unsubscribe"
                (Subscription.json { subscription := key }))) :=
    rfl
  rw [muted, (unsubscribe_open s version ready (.integer 4) key w _ held linked).1] at ended
  simp [Link.settle, Effect.notReply, detaches, (unsubscribing_line (.integer 4) key).1] at ended

/-- A step that hands a read-only attach's or table's keys to its connection types into its
session though it refuses them, at any state that holds one under the key `2`. -/
theorem controls_reach_rejects_typesAlways (s : State)
    (readOnly : (s.watching (.integer 2)).bind Watch.converses = some true) :
    ¬ControlsReach State.watching (typesAlways step) result s := by
  intro h
  have refused :=
    ((h (.integer 2) (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (by simp [Base64.decode])).2.2.1
      readOnly
  have asked := (typing_line (.integer 3) (.integer 2) "").1
  simp only [typing, typesAlways, asked] at refused
  simp [Keys.json, member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.of?,
    ExactJSON.RPC.RequestId.value, Base64.decode] at refused

/-- A step that answers a control forwarded to a host `done` at once, before the host answers it,
as `hasty` does, at any state that holds a writable attach or table over a bridge that awaits
requests short of `awaitCap`: its size is answered and never forwarded. -/
theorem controls_reach_rejects_hasty (r : Api.Found → Shows → Value) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (far : Far) (held : s.watching key = some w)
    (writable : w.converses = some false) (bridged : w.far? = some far)
    (room : (far.awaiting.map (·.owed)).sum + 1 ≤ awaitCap) :
    ¬ControlsReach State.watching (hasty r step) r s := by
  intro h
  have forwards :=
    ((h key (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
          (by
            unfold Sizable; decide)).2.1
      w far held writable bridged
  have sent := (forwards.1 (List.cons_ne_nil _ _) room).1
  have within :
    Effect.forward key (some (.integer 3)) [.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32] ∈
      (hasty r step s (sizing (.integer 3) key 1 1)).2 := by
    rw [sent]
    exact List.mem_singleton_self _
  simp only [hasty, List.mem_flatMap] at within
  obtain ⟨e, -, inner⟩ := within
  cases e <;> simp at inner

/-- A step that answers a control of this host's session `done` as it hands its connection the
control's messages, as `written` does, at any state that holds a writable attach or table of this
host's session whose daemon has nothing to confirm: its size is answered before its daemon
confirmed it. -/
theorem controls_reach_rejects_written (r : Api.Found → Shows → Value) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (held : s.watching key = some w)
    (writable : w.converses = some false) (local_ : w.near? = some {}) :
    ¬ControlsReach State.watching (written r step) r s := by
  intro h
  have fenced :=
    ((h key (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
          (by
            unfold Sizable; decide)).1
      w {} held writable local_
  have sent := (fenced.1 (List.cons_ne_nil _ _) (by decide)).1
  have within :
    Effect.relay key (some (.integer 3))
        ([.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32] ++ Near.fence {}) ∈
      (written r step s (sizing (.integer 3) key 1 1)).2 := by
    rw [sent]
    exact List.mem_singleton_self _
  simp only [written, List.mem_flatMap] at within
  obtain ⟨e, -, inner⟩ := within
  cases e with
  | relay k asker ms => cases asker <;> simp at inner
  | _ => simp at inner

/-- A step that takes every answer of a host for `done`, as `agreeable` does, at any state that
holds an attach or a table whose bridge awaits one control that became one request: an error the
host answers is taken for `done`. -/
theorem controls_reach_rejects_agreeable (r : Api.Found → Shows → Value) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (far : Far) (held : s.watching key = some w)
    (bridged : w.far? = some far) (one : far.awaiting = [{ asker := .integer 3, owed := 1 }]) :
    ¬ControlsReach State.watching (agreeable r step) r s := by
  intro h
  have done :=
    ((h key (.integer 3) "" [] 1 1 (.ok (r .done {})) ⟨"", none⟩
            ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        w far held bridged).1
  have failed :=
    ((h key (.integer 3) "" [] 1 1 (.error readOnlyRefused) ⟨"", none⟩
            ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        w far held bridged).1
  have same := done.symm.trans failed
  simp [Far.hear, one, Far.fault, Far.answer] at same

/-! ## Links within the cap -/

/-- The bridge of an attach or a table open on a host's session is its link. -/
theorem Watch.far_link {w : Watch Session.Wire.Decoder} {far : Far} (bridged : w.far? = some far) :
    w.link? = some (.far far) := by
  cases w with
  | stream _ _ _ link =>
    cases link with
    | near _ => cases bridged
    | far bridge =>
      cases bridged
      rfl
  | table _ _ _ _ _ _ link =>
    cases link with
    | near _ => cases bridged
    | far bridge =>
      cases bridged
      rfl
  | _ => cases bridged

/-- A read of an attach's connection keeps every link of a connection within the cap, and a
read-only one awaiting nothing, its own included. -/
theorem Awaits.streamed {s : State} (awaits : Awaits s) (id : Id) (readOnly : Bool) (link : Link)
    (bound : link.Within) (quiet : readOnly = true → link.settle = []) (dec : Session.Wire.Decoder)
    (pending bytes : List UInt8) (said : Log String) :
    Awaits (Serve.streamed s id readOnly link dec pending bytes said).1 := by
  simp only [Serve.streamed]
  split
  · exact Awaits.drop rfl id awaits
  · split
    · exact Awaits.drop rfl id awaits
    · exact
        Awaits.set
          (Watch.Within.stream (Link.heard_within _ _ _ bound) fun readsOnly =>
            Link.heard_idle _ _ _ (quiet readsOnly))
          awaits

/-- **Every event keeps every link of a connection within the cap, and a read-only one awaiting
nothing.** -/
theorem Awaits.step {s : State} (awaits : Awaits s) (ev : Event) : Awaits (Serve.step s ev).1 := by
  have fresh : ∀ host : Option String, (Link.fresh host).Within := fun host =>
    Link.Within.idle (Link.fresh_settle host)
  have drained : ∀ link : Link, link.drained.Within := fun link =>
    Link.Within.idle (Link.drained_settle link)
  cases ev with
  | received read => exact received_awaits s read awaits
  | ended => exact awaits
  | answered asker found shows =>
    cases asker <;> simp only [Serve.step] <;> split <;> (try split) <;> exact Awaits.of rfl awaits
  | opened id records =>
    simp only [Serve.step]
    split
    · split <;> exact Awaits.of rfl awaits
    · exact Awaits.of rfl awaits
  | sampled records =>
    simp only [Serve.step]
    split
    · split <;> exact Awaits.of rfl awaits
    · exact Awaits.of rfl awaits
  | writable =>
    simp only [Serve.step]
    split <;> exact Awaits.of rfl awaits
  | ticked =>
    rw [step_ticked_state]
    exact awaits
  | watched id screen left =>
    show Awaits (Serve.watched s id screen left).1
    unfold Serve.watched
    split <;>
      first
      | exact Awaits.set (Watch.Within.unlinked rfl) awaits
      | exact awaits
  | tabled id grid =>
    show Awaits (Serve.tabled s id grid).1
    unfold Serve.tabled
    split
    · exact
        Awaits.of rfl
          (Awaits.set (Watch.Within.table (fresh _) fun _ => Link.fresh_settle _) awaits)
    · rename_i held
      exact Awaits.of rfl (Awaits.set (Watch.Within.same (awaits id _ held) rfl rfl) awaits)
    · exact awaits
  | flush id =>
    show Awaits (Serve.flushed s id).1
    unfold Serve.flushed
    split
    · exact Awaits.set (Watch.Within.unlinked rfl) awaits
    · exact Awaits.set (Watch.Within.unlinked rfl) awaits
    · rename_i held
      exact Awaits.set (Watch.Within.same (awaits id _ held) rfl rfl) awaits
    · rename_i held
      split
      · exact Awaits.of rfl awaits
      · exact Awaits.of rfl (Awaits.set (Watch.Within.same (awaits id _ held) rfl rfl) awaits)
    · exact awaits
  | unwatched id found said =>
    show Awaits (Serve.unwatched s id found said).1
    unfold Serve.unwatched
    split <;>
      first
      | exact Awaits.drop rfl id awaits
      | exact awaits
  | read id bytes said =>
    show Awaits (Serve.readAttach s id bytes said).1
    unfold Serve.readAttach
    split
    · exact awaits.streamed id _ _ (fresh _) (fun _ => Link.fresh_settle _) _ _ _ _
    · rename_i held
      obtain ⟨bound, quiet⟩ := Watch.Within.of (awaits id _ held) rfl rfl
      exact awaits.streamed id _ _ bound quiet _ _ _ _
    · exact Awaits.set (Watch.Within.unlinked rfl) awaits
    · rename_i held
      obtain ⟨bound, quiet⟩ := Watch.Within.of (awaits id _ held) rfl rfl
      split
      · exact Awaits.set (Watch.Within.table (drained _) fun _ => Link.drained_settle _) awaits
      · exact
          Awaits.set
            (Watch.Within.table (Link.heard_within _ _ _ bound) fun readsOnly =>
              Link.heard_idle _ _ _ (quiet readsOnly))
            awaits
    · exact awaits
  | parted id last =>
    show Awaits (Serve.parted s id last).1
    unfold Serve.parted
    split
    · split
      · exact
          Awaits.of rfl
            (Awaits.set (Watch.Within.table (fresh _) fun _ => Link.fresh_settle _) awaits)
      · exact Awaits.set (Watch.Within.unlinked rfl) awaits
    · split <;>
        exact
          Awaits.of rfl
            (Awaits.set (Watch.Within.table (drained _) fun _ => Link.drained_settle _) awaits)
    · exact Awaits.set (Watch.Within.unlinked rfl) awaits
    · exact Awaits.set (Watch.Within.stream (drained _) fun _ => Link.drained_settle _) awaits
    · exact awaits
  | replied id answer =>
    show Awaits (Serve.replied s id answer).1
    unfold Serve.replied
    split
    · rename_i w _ held
      split
      · rename_i far bridged
        obtain ⟨bound, quiet⟩ := awaits id w held (.far far) (Watch.far_link bridged)
        have bounded : (Link.far (Far.hear (result .done {}) far answer).1).Within := by
          simp only [Link.Within] at bound ⊢
          exact Nat.le_trans (Far.hear_sum _ far answer) bound
        refine Awaits.set (w.withLink_within bounded fun readsOnly => ?_) awaits
        have idle : far.awaiting = [] := by
          have settled := quiet readsOnly
          simpa [Link.settle, Far.lost] using settled
        simp [Link.settle, Far.lost, Far.hear_idle _ far answer idle]
      · exact awaits
    · exact awaits

/-- **At every state a connection reaches, every link awaits at most `awaitCap` controls, or the
requests they became, and a read-only one awaits none**: a control goes on only below the cap
(`fence`, `forward`), each confirmation or answer settles what it covers (`Link.heard`, `Far.hear`),
a link opens and drains awaiting nothing, and a parting drains it as it makes its watch read-only;
so what a connection holds of a daemon or a host that does not answer is bounded, and a control
past it is refused (`nearFull`, `farFull`). -/
theorem awaits_bounded : Reached State.init step Awaits := by
  intro evs
  suffices kept : ∀ s, Awaits s → Awaits (evs.foldl (fun s ev => (step s ev).1) s) from
    kept State.init fun _ _ held => by cases held
  induction evs with
  | nil => exact fun _ awaits => awaits
  | cons ev rest ih => exact fun s awaits => ih _ (awaits.step ev)

/-! ## The peer -/

namespace Table

open ExactJSON

/-- serve-table 2's controls are written as `Peer.Control.json` writes them. -/
theorem Peer.toValue_control (c : Peer.Control) : toValue c = c.json := by
  cases c with
  | «ui/keys» events =>
    exact
      congrArg (fun v => Value.tableOf [("ui/keys", Value.tableOf [("events", v)])])
        (toValue_strokeList events)
  | _ => rfl

/-- **How the peer reads a control is lawful against the object a control is**:
`Peer.Control.reader` reads a value as the control whose object (`Peer.Control.json`) is the part
of the value the controls' params see, and reads back every control's object. -/
theorem Peer.Control.reader_lawful :
    @LawfulValue Peer.Control ⟨Peer.Control.json⟩ Peer.Control.reader := by
  rw [show Peer.Control.json = (toValue : Peer.Control → Value) from
      funext fun c => (Peer.toValue_control c).symm]
  have lawful : LawfulValue Peer.Control := inferInstance
  have reads :
    ∀ (c : Peer.Control) w,
      Peer.Control.reader.fromValue? w = .ok c ↔
        (fromValue? w : Except String Peer.Control) = .ok c := by
    intro c w
    show
      Except.mapError (Peer.Control.refusal w) (fromValue? w : Except String Peer.Control) = .ok c ↔
        _
    cases (fromValue? w : Except String Peer.Control) <;> simp [Except.mapError]
  exact
    @LawfulValue.mk Peer.Control _ Peer.Control.reader
      (fun c w => (reads c w).trans (lawful.fromValue_iff c w)) lawful.view_toValue lawful.view_part
      lawful.view_max

/-- The peer reads a control's object as the control. -/
theorem Peer.Control.reader_json (c : Peer.Control) :
    Peer.Control.reader.fromValue? c.json = .ok c :=
  (Peer.Control.reader_lawful.fromValue_iff c c.json).mpr
    (Peer.Control.reader_lawful.view_toValue c)

/-- **The peer sees of a value what the controls' params see of it**, by name: of `ui/input`, its
`bytes`, of `ui/resize`, its `cols` and `rows`, and nothing of any other member. -/
theorem Peer.Control.reader_view :
    Peer.Control.reader.view = Params.callView Peer.Control.params := funext fun _ => rfl

/-- **The peer reads controls as `Peer.Control.params` states them**: lawfully, seeing what their
params see, and refusing a control saying why as `Params.callWhy` does. -/
theorem Peer.Control.reader_reads :
    Params.Reads Peer.Control.json Peer.Control.reader Peer.Control.params :=
  ⟨Peer.Control.reader_lawful, Peer.Control.reader_view, Peer.Control.reader_says⟩

/-- How the peer refuses a control it does not read: as `serve` refuses a call it does not read. -/
theorem Peer.refusal_reader (method : String) (params : Value) :
    Peer.refusal Peer.Control.reader method params =
      match Peer.Control.reader.fromValue? (.tableOf [(method, params)]) with
      | .ok _ => none
      | .error why => some (Peer.callError method params why) := by
  unfold Peer.refusal ExactJSON.RPC.call Peer.callError
  simp only
  cases Peer.Control.reader.fromValue? (.tableOf [(method, params)]) <;> rfl

/-- Once a peer's table ended, its step does nothing. -/
theorem Peer.step_ended {s : Peer.State} (h : Peer.State.ended s = true) (ev : Peer.Event) :
    Peer.step s ev = (s, []) := by simp [Peer.step, h]

/-- Before a peer's table ended, its step hears a line of the pane's. -/
theorem Peer.step_pane {s : Peer.State} (h : Peer.State.ended s = false)
    (read : Except ReadError Value) : Peer.step s (.pane read) = Peer.heard s read := by
  simp [Peer.step, h]

/-- Before a peer's table ended, its step hears a message of `serve`'s. -/
theorem Peer.step_serve {s : Peer.State} (h : Peer.State.ended s = false) (message : Value) :
    Peer.step s (.serve message) = Peer.told s message := by simp [Peer.step, h]

/-- What the peer does with a control it reads, by the request's id: refuses it when read-only,
and else hands `serve` its request under its next id, which it waits for. -/
theorem Peer.control_read (s : Peer.State) (id : Id) (method : String) (params : Value)
    (c : Peer.Control)
    (read : Peer.Control.reader.fromValue? (.tableOf [(method, params)]) = .ok c) :
    Peer.control s id method params =
      if Peer.State.readOnly s then (s, [.write (RPC.response id (.error readOnlyRefused))])
      else
        ({ s with
            handed := s.handed + 1, asked := (.integer (s.handed + 2), id) :: s.asked },
          [.ask (Peer.handing (.integer (s.handed + 2)) c)]) := by
  simp only [Peer.control, read]

/-- A peer's control keeps it read-only or writable, and its table's ending. -/
theorem Peer.control_kept (s : Peer.State) (id : Id) (method : String) (params : Value) :
    (Peer.control s id method params).1.readsOnly = s.readsOnly ∧
      (Peer.control s id method params).1.ending = s.ending := by
  simp only [Peer.control]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- What the peer hears of the pane keeps it read-only or writable, and its table's ending. -/
theorem Peer.heard_kept (s : Peer.State) (read : Except ReadError Value) :
    (Peer.heard s read).1.readsOnly = s.readsOnly ∧ (Peer.heard s read).1.ending = s.ending := by
  unfold Peer.heard
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact Peer.control_kept _ _ _ _

/-- The answer of a control the peer handed `serve` keeps it read-only or writable. -/
theorem Peer.answered_readOnly (s : Peer.State) (key : Id) (r : Except RPC.Error Value) :
    (Peer.answered s key r).1.readsOnly = s.readsOnly := by
  unfold Peer.answered
  split <;> rfl

/-- The answer of a control the peer handed `serve` keeps its table's ending. -/
theorem Peer.answered_ending (s : Peer.State) (key : Id) (r : Except RPC.Error Value) :
    (Peer.answered s key r).1.ending = s.ending := by
  unfold Peer.answered
  split <;> rfl

/-- A message of `serve`'s keeps the peer read-only or writable. -/
theorem Peer.told_readOnly (s : Peer.State) (message : Value) :
    (Peer.told s message).1.readsOnly = s.readsOnly := by
  unfold Peer.told
  repeat' split
  all_goals
    first
    | rfl
    | exact Peer.answered_readOnly _ _ _

/-- A message of `serve`'s hands `serve` no control. -/
theorem Peer.told_handed (s : Peer.State) (message : Value) :
    (Peer.told s message).1.handed = s.handed := by
  unfold Peer.told Peer.answered
  repeat' split
  all_goals rfl

/-- A peer's step keeps it read-only or writable. -/
theorem Peer.step_readOnly (s : Peer.State) (ev : Peer.Event) :
    Peer.State.readOnly (Peer.step s ev).1 = Peer.State.readOnly s := by
  cases ended : Peer.State.ended s
  · cases ev with
    | pane read =>
      rw [Peer.step_pane ended]
      exact (Peer.heard_kept s read).1
    | serve message =>
      rw [Peer.step_serve ended]
      exact Peer.told_readOnly s message
  · rw [Peer.step_ended ended]

/-- Once a peer's table ended, its step does nothing, and the table stays ended. -/
theorem Peer.ended_quiet (s : Peer.State) (ev : Peer.Event) (ended : Peer.State.ended s = true) :
    (Peer.step s ev).2 = [] ∧ Peer.State.ended (Peer.step s ev).1 = true := by
  rw [Peer.step_ended ended]
  exact ⟨rfl, ended⟩

/-- A message of `serve`'s that is no update and answers the request `key`. -/
theorem Peer.response_members (key : Id) (r : Except RPC.Error Value) :
    member? "method" (RPC.response key r) = none ∧
      member? "id" (RPC.response key r) = some key.value ∧
      member? "result" (RPC.response key r) =
        (match r with
        | .ok v => some v
        | .error _ => none) ∧
      member? "error" (RPC.response key r) =
        (match r with
        | .ok _ => none
        | .error e => some e.value) := by
  cases r <;> simp [RPC.response, member?_tableOf, List.lookup]

/-- The frame of an object built of members is the object of them but the subscription and
`closed`. -/
theorem Peer.frame_tableOf (l : List (String × Value)) :
    Peer.frame (Value.tableOf l) =
      Value.tableOf (l.filter fun m => m.1 != "subscription" && m.1 != "closed") := by
  obtain ⟨ms, eq, listed⟩ := tableOf_members l
  rw [eq]
  exact tableOf_filterKeys l (fun k => k != "subscription" && k != "closed") ms listed

/-- An update's frame is its members but the subscription and `closed`, serve-table 2's frame. -/
theorem Peer.frame_update (f : Frame) (closed : Option Result) :
    Peer.frame (update Peer.table f closed) = f.json := by
  cases closed <;>
    simp [Peer.frame_tableOf, update, Frame.json, Frame.lead, Frame.head, Frame.tail, optional]

/-- An update of a table as a wrong peer reads it (`Peer.unclosed`) is the update of its members
but `closed`. -/
theorem Peer.unclosed_tableOf (l : List (String × Value)) :
    Peer.unclosed (notification "session/table/changed" (.tableOf l)) =
      notification "session/table/changed" (.tableOf (l.filter fun m => m.1 != "closed")) := by
  obtain ⟨ms, eq, listed⟩ := tableOf_members l
  have method :
    member? "method" (notification "session/table/changed" (.tableOf l)) =
      some (.string "session/table/changed") := by
    simp [notification, member?_tableOf, List.lookup]
  have params :
    member? "params" (notification "session/table/changed" (.tableOf l)) = some (.table ms) := by
    simp [notification, member?_tableOf, List.lookup, eq]
  simp only [Peer.unclosed, method, params]
  exact
    congrArg (notification "session/table/changed")
      (tableOf_filterKeys l (fun k => k != "closed") ms listed)

/-- An update's number. -/
theorem Peer.update_version (f : Frame) (closed : Option Result) :
    Peer.integer? "version" (update Peer.table f closed) = some f.version := by
  cases closed <;>
    simp [Peer.integer?, update, Frame.lead, Frame.head, Frame.tail, member?_tableOf, optional,
      List.lookup]

/-- An update's `closed`, how the table ended on its last. -/
theorem Peer.update_closed (f : Frame) (closed : Option Result) :
    member? "closed" (update Peer.table f closed) = closed.map Result.json := by
  cases closed <;>
    simp [update, Frame.lead, Frame.head, Frame.tail, member?_tableOf, optional, List.lookup]

/-- An update of the table reads as a notification of it. -/
theorem Peer.notification?_update (method : String) (f : Frame) (closed : Option Result) :
    ExactJSON.RPC.notification? (notification method (update Peer.table f closed)) =
      some (method, update Peer.table f closed) := notification?_table method _

/-- What the peer does with an update of its table: it writes its frame, holds its number and, on
the last, how the table ended. -/
theorem Peer.told_update (s : Peer.State) (f : Frame) (closed : Option Result) :
    Peer.told s (notification "session/table/changed" (update Peer.table f closed)) =
      ({ s with
          frames := f.version
          ending := (closed.map fun c => Peer.endedOf c.json).or s.ending },
        [.write (notification "screen/changed" f.json)]) := by
  simp only [Peer.told, Peer.notification?_update, table_update_names, and_self, ↓reduceIte,
    Peer.update_version, Peer.frame_update, Peer.update_closed, Option.map_map]
  rfl

/-- What the peer does with an answer of its table's request. -/
theorem Peer.told_table (s : Peer.State) (r : Except RPC.Error Value) :
    Peer.told s (RPC.response Peer.table r) =
      match r with
      | .ok v =>
        if member? "answer" v = some (.string "done") then ({ s with opened := true }, [])
        else ({ s with ending := s.ending.or (some (Peer.endedOf v)) }, [])
      | .error _ => ({ s with ending := s.ending.or (some Peer.refused) }, []) := by
  simp only [Peer.told, notification?_response, response?_response, ↓reduceIte]
  cases r <;> rfl

/-- What the peer does with `serve`'s answer of a control it waits for under the id `key`, for the
pane's request `pane`: it answers the pane's request, with the number of the last frame written when
`serve` took it and with `serve`'s error when it refused it. -/
theorem Peer.told_waited (s : Peer.State) (key pane : Id) (asked : s.asked.lookup key = some pane)
    (other : key ≠ Peer.table) (r : Except RPC.Error Value) :
    (Peer.told s (RPC.response key r)).2 =
      [.write (RPC.response pane (r.map fun _ => Peer.answer (Peer.State.version s)))] := by
  simp only [Peer.told, notification?_response, response?_response, other, ↓reduceIte,
    Peer.answered, asked]

/-- What the peer does with `serve`'s answer of the control it handed it last, under the id `key`,
for the pane's request `pane`. -/
theorem Peer.told_answer (s : Peer.State) (key pane : Id) (rest : List (Id × Id))
    (asked : s.asked = (key, pane) :: rest) (other : key ≠ Peer.table)
    (r : Except RPC.Error Value) :
    (Peer.told s (RPC.response key r)).2 =
      [.write (RPC.response pane (r.map fun _ => Peer.answer (Peer.State.version s)))] :=
  Peer.told_waited s key pane (by simp [asked]) other r

/-- A line of the pane's gets at most one answer. -/
theorem Peer.heard_writes (s : Peer.State) (read : Except ReadError Value) :
    (Peer.writes (Peer.step s (.pane read)).2).length ≤ 1 := by
  cases ended : Peer.State.ended s
  · rw [Peer.step_pane ended]
    unfold Peer.heard
    split
    · simp [Peer.writes]
    · split
      · simp [Peer.writes]
      · simp [Peer.writes]
      · simp only [Peer.control]
        repeat' split
        all_goals simp [Peer.writes]
  · rw [Peer.step_ended ended]
    simp [Peer.writes]

/-- What the peer writes of a message of `serve`'s is a frame or an answer. -/
theorem Peer.told_writes (s : Peer.State) (message : Value) :
    ∀ line ∈ Peer.writes (Peer.step s (.serve message)).2,
      (∃ params, line = notification "screen/changed" params) ∨
        ∃ id r, line = RPC.response id r := by
  intro line member
  cases ended : Peer.State.ended s
  · rw [Peer.step_serve ended] at member
    simp only [Peer.told, Peer.answered] at member
    repeat' split at member
    all_goals
      simp only [Peer.writes, List.filterMap_cons, List.filterMap_nil, List.mem_singleton,
        List.not_mem_nil] at member
    all_goals
      first
      | exact .inl ⟨_, member⟩
      | exact .inr ⟨_, _, member⟩
  · rw [Peer.step_ended ended] at member
    simp [Peer.writes] at member

/-- The controls the peer waits for, but the one under the id `key`. -/
theorem Peer.lookup_filter (key k : Id) :
    ∀ l : List (Id × Id), (l.filter (·.1 != key)).lookup k = if k = key then none else l.lookup k
  | [] => by simp
  | (a, b) :: rest => by
    have ih := Peer.lookup_filter key k rest
    by_cases ha : a = key
    · have drop : ((a, b) :: rest).filter (·.1 != key) = rest.filter (·.1 != key) := by simp [ha]
      rw [drop, ih]
      by_cases hk : k = key
      · simp [hk]
      · have other : (k == a) = false := by simp [ha, hk]
        simp only [hk, ↓reduceIte, List.lookup, other]
    · have keep : ((a, b) :: rest).filter (·.1 != key) = (a, b) :: rest.filter (·.1 != key) := by
        simp [ha]
      rw [keep]
      by_cases hk : k = key
      · subst hk
        have other : (k == a) = false := by simpa using fun same => ha same.symm
        simp only [↓reduceIte, List.lookup, other, ih]
      · simp only [hk, ↓reduceIte, List.lookup, ih]

/-- A message of `serve`'s that is no answer of `k` keeps the peer waiting for `k` as it was. -/
theorem Peer.told_unanswered (s : Peer.State) (message : Value) (k : Id)
    (unanswered : ¬Peer.Answers message k) :
    (Peer.told s message).1.asked.lookup k = s.asked.lookup k := by
  unfold Peer.told
  split
  · split <;> rfl
  · split
    · rename_i key r answers
      split
      · split
        · split <;> rfl
        · rfl
      · unfold Peer.answered
        split
        · have other : k ≠ key := fun same => unanswered ⟨r, same ▸ answers⟩
          simp only [Peer.lookup_filter, other, ↓reduceIte]
        · rfl
    · rfl

/-- A message of `serve`'s that answers `k`, while the peer waits for no answer by its table's id,
leaves it waiting for no answer of `k`. -/
theorem Peer.told_answers (s : Peer.State) (message : Value) (k : Id)
    (answers : Peer.Answers message k) (noTable : s.asked.lookup Peer.table = none) :
    (Peer.told s message).1.asked.lookup k = none := by
  obtain ⟨r, read⟩ := answers
  unfold Peer.told
  split
  · rename_i method params note
    rw [response?_notification note] at read
    cases read
  · rw [read]
    simp only
    split
    · rename_i same
      subst same
      split
      · split <;> exact noTable
      · exact noTable
    · unfold Peer.answered
      split
      · simp [Peer.lookup_filter]
      · rename_i none'
        exact none'

/-- What the peer hears of the pane hands `serve` nothing, or one control under its next id. -/
theorem Peer.heard_asked (s : Peer.State) (read : Except ReadError Value) :
    ((Peer.heard s read).1.handed = s.handed ∧ (Peer.heard s read).1.asked = s.asked) ∨
      ∃ id c,
        (Peer.heard s read).1.handed = s.handed + 1 ∧
          (Peer.heard s read).1.asked = (.integer (s.handed + 2), id) :: s.asked ∧
          (Peer.heard s read).2 = [.ask (Peer.handing (.integer (s.handed + 2)) c)] := by
  unfold Peer.heard
  split
  · exact .inl ⟨rfl, rfl⟩
  · split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · rename_i id method params _
      unfold Peer.control
      split
      · exact .inl ⟨rfl, rfl⟩
      · rename_i c _
        split
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨id, c, rfl, rfl, rfl⟩

/-- A control's request is by the id the peer gave it. -/
theorem Peer.handing_id (key : Id) (c : Peer.Control) :
    member? "id" (Peer.handing key c) = some key.value := by
  cases c <;> simp [Peer.handing, request, member?_tableOf, List.lookup]

/-- No control the peer hands `serve` is by its table's id. -/
theorem Peer.handed_not_table (n : Nat) : (.integer (n + 2) : Id) ≠ Peer.table := by
  simp [Peer.table]
  omega

/-- No control the peer hands `serve` after it handed one under the id `s.handed + 2` is by that
id. -/
theorem Peer.handed_after (s : Peer.State) :
    ∀ n, s.handed + 1 ≤ n → (.integer (n + 2) : Id) ≠ .integer (s.handed + 2) := by
  intro n le same
  injection same with same
  omega

/-- The state a peer reaches by events and then one more. -/
theorem Peer.run_append {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (evs : List Peer.Event) (ev : Peer.Event) :
    Peer.run step s (evs ++ [ev]) = (step (Peer.run step s evs) ev).1 := by
  simp [Peer.run, List.foldl_append]

/-- A peer still awaits an answer of `k` after one more event that is no answer of it. -/
theorem Peer.awaits_append {σ : Type} {step : σ → Peer.Event → σ × List Peer.Effect} {s : σ}
    {evs : List Peer.Event} {k : Id} (awaits : Peer.Awaits step s evs k) (ev : Peer.Event)
    (unanswered : ∀ m, ev = .serve m → ¬Peer.Answers m k) : Peer.Awaits step s (evs ++ [ev]) k := by
  obtain ⟨a, ev', b, split, asked, rest⟩ := awaits
  refine ⟨a, ev', b ++ [ev], by simp [split], asked, fun m mem => ?_⟩
  rcases List.mem_append.mp mem with inB | inEv
  · exact rest m inB
  · exact unanswered m (List.mem_singleton.mp inEv).symm

/-- **What the peer waits for**: after any events from a start that waits for nothing, it waits
for no answer by its table's id, and, while its table is open, each control it waits for is one it
awaits (`Peer.Awaits`). -/
theorem Peer.awaited (s0 : Peer.State) (start : s0.asked = []) :
    ∀ evs,
      (Peer.run Peer.step s0 evs).asked.lookup Peer.table = none ∧
        (Peer.State.ended (Peer.run Peer.step s0 evs) = false →
          ∀ k pane,
            (Peer.run Peer.step s0 evs).asked.lookup k = some pane →
              Peer.Awaits Peer.step s0 evs k) := by
  have one :
    ∀ a ev,
      ((Peer.run Peer.step s0 a).asked.lookup Peer.table = none ∧
          (Peer.State.ended (Peer.run Peer.step s0 a) = false →
            ∀ k pane,
              (Peer.run Peer.step s0 a).asked.lookup k = some pane →
                Peer.Awaits Peer.step s0 a k)) →
        (Peer.run Peer.step s0 (a ++ [ev])).asked.lookup Peer.table = none ∧
          (Peer.State.ended (Peer.run Peer.step s0 (a ++ [ev])) = false →
            ∀ k pane,
              (Peer.run Peer.step s0 (a ++ [ev])).asked.lookup k = some pane →
                Peer.Awaits Peer.step s0 (a ++ [ev]) k) := by
    intro a ev ⟨noTable, awaited⟩
    rw [Peer.run_append]
    cases ended : Peer.State.ended (Peer.run Peer.step s0 a)
    · cases ev with
      | pane read =>
        rw [Peer.step_pane ended]
        rcases Peer.heard_asked (Peer.run Peer.step s0 a) read with ⟨_, same⟩ |
          ⟨id, c, _, asked, asks⟩
        · rw [same]
          refine ⟨noTable, fun live k pane waits => ?_⟩
          exact Peer.awaits_append (awaited ended k pane waits) _ (fun _ no => by cases no)
        · rw [asked]
          refine ⟨?_, fun live k pane waits => ?_⟩
          · simp only [List.lookup]
            have := Peer.handed_not_table (Peer.run Peer.step s0 a).handed
            split
            · rename_i same
              exact absurd (beq_iff_eq.mp same).symm this
            · exact noTable
          · simp only [List.lookup] at waits
            split at waits
            · rename_i same
              have same : k = .integer ((Peer.run Peer.step s0 a).handed + 2) := beq_iff_eq.mp same
              refine
                ⟨a, .pane read, [], rfl,
                  ⟨Peer.handing (.integer ((Peer.run Peer.step s0 a).handed + 2)) c, ?_, ?_⟩,
                  fun _ no => by cases no⟩
              · rw [Peer.step_pane ended, asks]
                exact List.mem_singleton.mpr rfl
              · rw [same]
                exact Peer.handing_id _ c
            · exact Peer.awaits_append (awaited ended k pane waits) _ (fun _ no => by cases no)
      | serve m =>
        rw [Peer.step_serve ended]
        refine ⟨?_, fun live k pane waits => ?_⟩
        · by_cases answers : Peer.Answers m Peer.table
          · exact Peer.told_answers _ m _ answers noTable
          · rw [Peer.told_unanswered _ m _ answers]
            exact noTable
        · by_cases answers : Peer.Answers m k
          · rw [Peer.told_answers _ m _ answers noTable] at waits
            cases waits
          · rw [Peer.told_unanswered _ m _ answers] at waits
            exact
              Peer.awaits_append (awaited ended k pane waits) _
                (fun m' same => by
                  cases same; exact answers)
    · rw [Peer.step_ended ended]
      exact
        ⟨noTable, fun live => by
          rw [ended] at live; cases live⟩
  have from_ :
    ∀ evs a,
      ((Peer.run Peer.step s0 a).asked.lookup Peer.table = none ∧
          (Peer.State.ended (Peer.run Peer.step s0 a) = false →
            ∀ k pane,
              (Peer.run Peer.step s0 a).asked.lookup k = some pane →
                Peer.Awaits Peer.step s0 a k)) →
        (Peer.run Peer.step s0 (a ++ evs)).asked.lookup Peer.table = none ∧
          (Peer.State.ended (Peer.run Peer.step s0 (a ++ evs)) = false →
            ∀ k pane,
              (Peer.run Peer.step s0 (a ++ evs)).asked.lookup k = some pane →
                Peer.Awaits Peer.step s0 (a ++ evs) k) := by
    intro evs
    induction evs with
    | nil =>
      intro a h; simpa using h
    | cons ev rest ih =>
      intro a h
      have := ih (a ++ [ev]) (one a ev h)
      simpa using this
  intro evs
  have :=
    from_ evs []
      ⟨by simp [Peer.run, start], fun _ k pane waits => by simp [Peer.run, start] at waits⟩
  simpa using this

/-- What the peer does with a message of `serve`'s that is no update of its table and answers no
control it waits for: nothing. -/
theorem Peer.told_quiet (s : Peer.State) (m : Value) (notUpdate : ¬Peer.Updates m)
    (unasked : ∀ k r, ExactJSON.RPC.response? m = some (k, r) → s.asked.lookup k = none) :
    (Peer.told s m).2 = [] := by
  unfold Peer.told
  split
  · rename_i method params note
    split
    · rename_i upd
      exact absurd ⟨params, by rw [note, upd.1], upd.2⟩ notUpdate
    · rfl
  · split
    · rename_i key r answers
      split
      · split
        · split <;> rfl
        · rfl
      · unfold Peer.answered
        rw [unasked key r answers]
    · rfl

/-- The peer keeps waiting for a control's answer, by its id, over events that are no answer of
it, while it hands no other control under that id. -/
theorem Peer.keeps_waiting (k pane : Id) :
    ∀ evs (st : Peer.State),
      (∀ n, st.handed ≤ n → (.integer (n + 2) : Id) ≠ k) →
        st.asked.lookup k = some pane →
        (∀ m, Peer.Event.serve m ∈ evs → ¬Peer.Answers m k) →
        (Peer.run Peer.step st evs).asked.lookup k = some pane
  | [], _, _, waits, _ => waits
  | ev :: rest, st, fresh, waits, unanswered => by
    have after :
      (∀ n, (Peer.step st ev).1.handed ≤ n → (.integer (n + 2) : Id) ≠ k) ∧
        (Peer.step st ev).1.asked.lookup k = some pane := by
      cases ended : Peer.State.ended st
      · cases ev with
        | pane read =>
          rw [Peer.step_pane ended]
          rcases Peer.heard_asked st read with ⟨handed, same⟩ | ⟨id, c, handed, asked, _⟩
          · rw [handed, same]
            exact ⟨fresh, waits⟩
          · rw [handed, asked]
            refine ⟨fun n le => fresh n (by omega), ?_⟩
            have new := fresh st.handed (Nat.le_refl _)
            simp only [List.lookup]
            split
            · rename_i same
              exact absurd (beq_iff_eq.mp same).symm new
            · exact waits
        | serve
          m =>
          rw [Peer.step_serve ended, Peer.told_handed,
            Peer.told_unanswered _ m _ (unanswered m (List.mem_cons_self ..))]
          exact ⟨fresh, waits⟩
      · rw [Peer.step_ended ended]
        exact ⟨fresh, waits⟩
    exact
      Peer.keeps_waiting k pane rest _ after.1 after.2
        (fun m mem => unanswered m (List.mem_cons_of_mem _ mem))

/-- **What the peer does with a message of `serve`'s that is no update of its table and answers no
request it awaits**: nothing. -/
theorem Peer.quiet (name : String) (ro : Bool) (evs : List Peer.Event) (m : Value)
    (notUpdate : ¬Peer.Updates m)
    (unawaited : ∀ k, Peer.Answers m k → ¬Peer.Awaits Peer.step (Peer.start name ro).1 evs k) :
    (Peer.step (Peer.run Peer.step (Peer.start name ro).1 evs) (.serve m)).2 = [] := by
  have waits := Peer.awaited (Peer.start name ro).1 rfl evs
  cases ended : Peer.State.ended (Peer.run Peer.step (Peer.start name ro).1 evs)
  · rw [Peer.step_serve ended]
    refine Peer.told_quiet _ m notUpdate fun k r answers => ?_
    cases asked : (Peer.run Peer.step (Peer.start name ro).1 evs).asked.lookup k with
    | none => rfl
    | some pane => exact absurd (waits.2 ended k pane asked) (unawaited k ⟨r, answers⟩)
  · rw [Peer.step_ended ended]

/-- **The peer's table ends only with an update of it or an answer of its request.** -/
theorem Peer.ends_only (s : Peer.State) (ev : Peer.Event) (live : Peer.State.ended s = false)
    (ends : Peer.State.ended (Peer.step s ev).1 = true) :
    ∃ m, ev = .serve m ∧ (Peer.Updates m ∨ Peer.Answers m Peer.table) := by
  have open_ : s.ending.isSome = false := live
  cases ev with
  | pane read =>
    rw [Peer.step_pane live] at ends
    simp only [Peer.State.ended, (Peer.heard_kept s read).2, open_] at ends
    cases ends
  | serve m =>
    refine ⟨m, rfl, ?_⟩
    rw [Peer.step_serve live] at ends
    revert ends
    unfold Peer.told
    split
    · rename_i method params note
      split
      · rename_i upd
        exact fun _ => .inl ⟨params, by rw [note, upd.1], upd.2⟩
      · intro ends
        simp only [Peer.State.ended, open_] at ends
        cases ends
    · split
      · rename_i key r answers
        split
        · rename_i same
          exact fun _ => .inr ⟨r, by rw [answers, same]⟩
        · intro ends
          simp only [Peer.State.ended, Peer.answered_ending, open_] at ends
          cases ends
      · intro ends
        simp only [Peer.State.ended, open_] at ends
        cases ends

/-- **A message of `serve`'s by its table's request's id that is no answer of it changes
nothing.** -/
theorem Peer.byTable_quiet (s : Peer.State) (m : Value)
    (byTable : member? "id" m = some Peer.table.value) (unanswered : ¬Peer.Answers m Peer.table) :
    Peer.step s (.serve m) = (s, []) := by
  cases ended : Peer.State.ended s
  · rw [Peer.step_serve ended]
    unfold Peer.told
    rw [notification?_id byTable]
    simp only
    cases read : ExactJSON.RPC.response? m with
    | none => rfl
    | some answer =>
      obtain ⟨key, r⟩ := answer
      have named := (response?_some read).2
      rw [byTable] at named
      simp only [Option.bind_some, Id.of_value, Option.some.injEq] at named
      subst named
      exact absurd ⟨r, read⟩ unanswered
  · exact Peer.step_ended ended _

/-- **A table's projection is serve-table 2's peer.** -/
theorem Peer.projects :
    Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
      Peer.Control.reader Peer.step := by
  refine
    ⟨fun name ro => ⟨rfl, ?_, rfl, rfl, rfl⟩, Peer.step_readOnly, Peer.Control.reader_reads,
      Peer.ended_quiet, ?_, ?_, ?_, Peer.heard_writes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      Peer.told_writes, Peer.quiet, Peer.ends_only, Peer.byTable_quiet, ?_⟩
  · simp [Peer.start, Peer.asks, Peer.handshake]
  · intro s f closed
    cases ended : Peer.State.ended s
    · rw [Peer.step_serve ended]
      simp [Peer.told_update, Peer.State.ended]
    · rw [Peer.step_ended ended]
      exact ended
  · intro s r notDone
    cases ended : Peer.State.ended s
    · rw [Peer.step_serve ended]
      simp [Peer.told_table, notDone, Peer.State.ended]
    · rw [Peer.step_ended ended]
      exact ended
  · intro s e
    cases ended : Peer.State.ended s
    · rw [Peer.step_serve ended]
      simp [Peer.told_table, Peer.State.ended]
    · rw [Peer.step_ended ended]
      exact ended
  · intro s why ended
    rw [Peer.step_pane ended]
    rfl
  · intro s v ended asked
    rw [Peer.step_pane ended]
    simp only [Peer.heard, asked]
  · intro s v method params asked
    cases ended : Peer.State.ended s
    · rw [Peer.step_pane ended]
      simp only [Peer.heard, asked]
    · rw [Peer.step_ended ended]
  · intro s v id method params e ended asked refused
    rw [Peer.refusal_reader] at refused
    rw [Peer.step_pane ended]
    simp only [Peer.heard, asked, Peer.control]
    split at refused
    · simp at refused
    · rename_i why read
      simp only [read, Option.some.injEq] at refused ⊢
      rw [refused]
  · intro s v id method params c ended readsOnly asked read
    rw [Peer.step_pane ended]
    simp only [Peer.heard, asked, Peer.control_read s id method params c read, readsOnly,
      ↓reduceIte]
  · intro s v id method params text t ended writable asked read stepped
    have handed := Peer.control_read s id method params _ read
    rw [writable] at handed
    simp only [Bool.false_eq_true, ↓reduceIte] at handed
    have live := Peer.step_pane ended (.ok v)
    simp only [Peer.heard, asked, handed] at live
    subst stepped
    rw [live]
    refine
      ⟨rfl, .integer (s.handed + 2), Base64.encode text.toUTF8.toList, rfl, Base64.decode_encode _,
        fun evs r unanswered open_ => ?_⟩
    rw [Peer.step_serve open_]
    exact
      Peer.told_waited _ _ id
        (Peer.keeps_waiting _ id evs _ (Peer.handed_after s) (by simp [List.lookup]) unanswered)
        (Peer.handed_not_table s.handed) r
  · intro s v id method params events t ended writable asked read stepped
    have handed := Peer.control_read s id method params _ read
    rw [writable] at handed
    simp only [Bool.false_eq_true, ↓reduceIte] at handed
    have live := Peer.step_pane ended (.ok v)
    simp only [Peer.heard, asked, handed] at live
    subst stepped
    rw [live]
    refine ⟨rfl, .integer (s.handed + 2), rfl, fun evs r unanswered open_ => ?_⟩
    rw [Peer.step_serve open_]
    exact
      Peer.told_waited _ _ id
        (Peer.keeps_waiting _ id evs _ (Peer.handed_after s) (by simp [List.lookup]) unanswered)
        (Peer.handed_not_table s.handed) r
  · intro s v id method params cols rows t ended writable asked read stepped
    have handed := Peer.control_read s id method params _ read
    rw [writable] at handed
    simp only [Bool.false_eq_true, ↓reduceIte] at handed
    have live := Peer.step_pane ended (.ok v)
    simp only [Peer.heard, asked, handed] at live
    subst stepped
    rw [live]
    refine ⟨rfl, .integer (s.handed + 2), rfl, fun evs r unanswered open_ => ?_⟩
    rw [Peer.step_serve open_]
    exact
      Peer.told_waited _ _ id
        (Peer.keeps_waiting _ id evs _ (Peer.handed_after s) (by simp [List.lookup]) unanswered)
        (Peer.handed_not_table s.handed) r
  · intro s f closed ended
    rw [Peer.step_serve ended, Peer.told_update]
    exact
      ⟨rfl, rfl, fun unclosed => by
        subst unclosed; exact ended⟩

/-- A start that writes a frame before the hello is no projection. -/
theorem Peer.rejects_framesFirst :
    ¬Peer.Projects (Peer.framesFirst Peer.start) Peer.State.readOnly Peer.State.version
        Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have := (h.1 "x" false).1
  simp [Peer.framesFirst, hello, notification] at this
  have method := congrArg (·.get? "method") this
  simp [ExactJSON.get?_tableOf, List.lookup] at method

/-- `ui/input` of no text, by the id 1. -/
theorem Peer.typed_line :
    RPC.request? (request (.integer 1) "ui/input" (.tableOf [("bytes", .string "")])) =
        some (some (.integer 1), "ui/input", .tableOf [("bytes", .string "")]) ∧
      Peer.Control.reader.fromValue? (.tableOf [("ui/input", .tableOf [("bytes", .string "")])]) =
        .ok (.«ui/input» "") :=
  ⟨request?_request (.integer 1) "ui/input" _, Peer.Control.reader_json (.«ui/input» "")⟩

/-- A peer that hands `serve` the keys of a read-only table is no projection. -/
theorem Peer.rejects_typist :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.typist Peer.step) := by
  intro h
  have refused :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" true).1 _ (.integer 1) "ui/input"
      (.tableOf [("bytes", .string "")]) (.«ui/input» "") rfl rfl Peer.typed_line.1
      Peer.typed_line.2
  simp only [Peer.typist, Peer.typed_line.1] at refused
  simp at refused

/-- A peer that answers `ui/input` at once, before `serve` took its keys, is no projection. -/
theorem Peer.rejects_eager :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.eagerOn .input Peer.step) := by
  intro h
  have handed :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 _ (.integer 1) "ui/input"
        (.tableOf [("bytes", .string "")]) "" _ rfl rfl Peer.typed_line.1 Peer.typed_line.2 rfl).1
  simp only [Peer.eagerOn, Peer.Kind.method, Peer.typed_line.1, ↓reduceIte, Peer.writes,
    List.filterMap_cons] at handed
  simp at handed

/-- A peer that answers a line of the pane's once its table ended is no projection. -/
theorem Peer.rejects_lateParser :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.lateParser Peer.step) := by
  intro h
  have quiet :=
    (h.2.2.2.1 ({ readsOnly := false, ending := some Peer.refused } : Peer.StateRec)
        (.pane (.error { offset := 0, message := "" })) rfl).1
  simp [Peer.lateParser] at quiet

end Table

end Linger.App.Serve
