module

public import Linger.App.CoreSpec
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Peer
import Linger.App.CoreCode.Base64
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.PendingGlyph

/-! # A session's screen as serve-table 1's table: one renderer, exact frames, a peer that projects

A table's row is the terminal's row, cell for cell, each as `Table.Cell.of` writes it, in maximal
runs of one pen, each as `Table.Pen.of` writes it, and its scalars, trimmed and in UTF-8, are the
row as `capture` prints it; every frame of a live terminal's grid is one serve-table 1 admits. A
table's first look answers its request, a later one replaces the latest grid, a free writer sends
the next frame when the latest grid is not what the subscriber holds, and the table's end answers
its request or sends the last frame; each frame is exact, so that a subscriber that applies it holds
the latest grid. The peer of `linger serve-table` writes the hello first and asks for the table,
answers each request of the pane's once, by its id, writes each update of the table as its frame,
and hands `serve` the keys and sizes of a writable table, which a read-only one refuses. -/

namespace Linger.App.Serve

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
    exact ⟨member, by simpa using differs⟩
  · rintro ⟨holds, differs⟩
    exact ⟨spans, i, ⟨List.mem_zipIdx_iff_getElem?.mpr holds, by simpa using differs⟩, rfl, rfl⟩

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
          (Table.Grid.base told latest.rows latest.cols)[x.2]? != some x.1) (l :=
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

/-! ## Frames serve-table 1 admits -/

/-- An attribute's bit is at most the bit. -/
theorem Table.flag_le (set : Bool) (bit : Nat) : Table.flag set bit ≤ bit := by
  unfold Table.flag
  split <;> omega

/-- A pen's attributes as the table writes them are at most 63. -/
theorem Table.Pen.of_attrs (p : Terminal.Vt.Pen) : (Table.Pen.of p).attrs ≤ 63 := by
  have := Table.flag_le p.bold 1
  have := Table.flag_le p.dim 2
  have := Table.flag_le p.italic 4
  have := Table.flag_le p.underline 8
  have := Table.flag_le p.reverse 16
  have := Table.flag_le p.strike 32
  simp only [Table.Pen.of]
  omega

/-- A cell a repaint can reproduce, as the table writes it, is one serve-table 1 admits. -/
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

/-- **Every frame of a live terminal's grid is one serve-table 1 admits.** -/
theorem Table.render_admits (v : Terminal.Vt.Vt) (hv : Terminal.Vt.LiveReachableVt v) (sent : Nat)
    (told : Option Table.Grid) : Table.Admits (Table.changes sent told (Table.render v)) := by
  have good := Terminal.Vt.good_of_liveReachable hv
  refine ⟨good.rowsLe, good.colsLe, ?_⟩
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
is one serve-table 1 admits. -/
theorem Table.one_renderer :
    Table.OneRenderer Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.colCount
      Terminal.Vt.Vt.getRow Terminal.Render.utf8s Terminal.Render.dropTrailingBlanks
      Terminal.Render.rowText Screen.render Table.row Table.render Table.changes :=
  fun v row sent told hv =>
  ⟨rfl, Table.row_cells row, Table.row_pens row, Table.row_compact row, Table.row_text row,
    Table.render_admits v hv sent told⟩

/-- A renderer that drops each cell's marks writes a marked cell without its mark. -/
theorem Table.rejects_unmarked :
    ¬Table.OneRenderer Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.colCount
        Terminal.Vt.Vt.getRow Terminal.Render.utf8s Terminal.Render.dropTrailingBlanks
        Terminal.Render.rowText Screen.render Table.unmarked Table.render Table.changes := by
  intro h
  have cells :=
    (h (Terminal.Vt.Vt.init 1 1) #[{ base := 'a', marks := ['\u0301'], width := 1 }] 0 none
        (.init 1 1)).2.1
  simp [Table.unmarked, Table.cellsOf, Table.Cell.of] at cells

/-- A renderer that spells a wide character's right half writes the blank it holds. -/
theorem Table.rejects_spelledShadow :
    ¬Table.OneRenderer Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.colCount
        Terminal.Vt.Vt.getRow Terminal.Render.utf8s Terminal.Render.dropTrailingBlanks
        Terminal.Render.rowText Screen.render Table.spelledShadow Table.render Table.changes := by
  intro h
  have cells := (h (Terminal.Vt.Vt.init 1 1) #[{ width := 0 }] 0 none (.init 1 1)).2.1
  simp [Table.spelledShadow, Table.cellsOf, Table.Cell.of] at cells

/-! ## A table follows its screen -/

/-- **A table follows its screen exactly, in numbered frames**, at a ready connection. -/
theorem table_follows_spec (s : State) (version : String) (ready : s.phase = .ready version) :
    TableFollows State.watching step result Api.answer Os.Answer.code Table.changes s := by
  intro id readOnly sent told latest grid found said
  refine
    ⟨fun asked => ?_, fun holds => ?_, rfl, fun rowsOf toldRows =>
      Table.changes_exact (sent + 1) told latest rowsOf toldRows⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨saidShows said, ?_⟩, ?_⟩ <;>
      simp [step, tabled, parted, unwatched, ready, asked, setWatch_watching, dropWatch_watching]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨tableClosed found said, ?_, rfl, rfl⟩, ?_⟩
    · simp [step, tabled, ready, holds]
    · simp [step, tabled, ready, holds, setWatch_watching]
    · simp [step, parted, ready, holds]
    · simp [step, parted, ready, holds, setWatch_watching]
    · simp [step, parted, ready, holds]
    · simp [step, parted, ready, holds, setWatch_watching]
    · by_cases same : told = some latest <;> simp [step, flushed, ready, holds, same]
    · by_cases same : told = some latest <;>
        simp [step, flushed, ready, holds, same, setWatch_watching]
    · simp [step, unwatched, ready, holds]
    · simp [step, unwatched, ready, holds, dropWatch_watching]

/-- A frame that carries every row carries one the subscriber holds already. -/
theorem table_follows_rejects_everyRow :
    ¬∀ (s : State) (version : String),
        s.phase = .ready version →
          TableFollows State.watching step result Api.answer Os.Answer.code Table.everyRow s := by
  intro h
  let g : Table.Grid := { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h ({ stage := .ready "1" } : StateRec) "1" rfl (.integer 1) false 0 (some g) g g .done
          {}).2.2.2
      rfl
      (fun g' same => by
        cases same; rfl)
  have := (exact.2.1 0 []).mp (by simp [Table.everyRow, g, List.zipIdx])
  simp [g, Table.Grid.base] at this

/-- A frame that carries only the first row that changed leaves the second as the subscriber held
it. -/
theorem table_follows_rejects_firstRow :
    ¬∀ (s : State) (version : String),
        s.phase = .ready version →
          TableFollows State.watching step result Api.answer Os.Answer.code Table.firstRow s := by
  intro h
  let span : Table.Span := { pen := ⟨.own, .own, 0⟩, cells := [⟨1, ['a']⟩] }
  let g : Table.Grid :=
    { rows := 2, cols := 1, lines := [[span], [span]], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h ({ stage := .ready "1" } : StateRec) "1" rfl (.integer 1) false 0 none g g .done {}).2.2.2
      rfl (fun g' same => by cases same)
  have := (exact.2.1 1 [span]).mpr ⟨by simp [g], by simp [Table.Grid.base, g]⟩
  simp [Table.firstRow, g, span, Table.Grid.base, List.zipIdx] at this

/-- A frame of another size that keeps the grid's rows leaves a row of the new size blank. -/
theorem table_follows_rejects_keepsRows :
    ¬∀ (s : State) (version : String),
        s.phase = .ready version →
          TableFollows State.watching step result Api.answer Os.Answer.code Table.keepsRows s := by
  intro h
  let span : Table.Span := { pen := ⟨.own, .own, 0⟩, cells := [⟨1, ['a']⟩] }
  let t : Table.Grid :=
    { rows := 1, cols := 1, lines := [[span]], cursor := ⟨0, 0, true⟩, title := "" }
  let g : Table.Grid :=
    { rows := 1, cols := 2, lines := [[span]], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h ({ stage := .ready "1" } : StateRec) "1" rfl (.integer 1) false 0 (some t) g g .done
          {}).2.2.2
      rfl
      (fun g' same => by
        cases same; rfl)
  have := (exact.2.1 0 [span]).mpr ⟨by simp [g], by simp [Table.Grid.base, t, g, span]⟩
  simp [Table.keepsRows, t, g, span, List.zipIdx] at this

/-- A table parted as if its session's program left no grid ends with no frame of the grid it
left. -/
theorem table_follows_rejects_gridless :
    ¬∀ (s : State) (version : String),
        s.phase = .ready version →
          TableFollows State.watching (Table.gridless step) result Api.answer Os.Answer.code
            Table.changes s := by
  intro h
  let g : Table.Grid := { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }
  have answered :=
    ((h ({ stage := .ready "1", watches := [(.integer 1, .tabling false)] } : StateRec) "1" rfl
            (.integer 1) false 0 none g g .done {}).1
        (by simp [State.watching])).2.2.1
  simp [Table.gridless, step, parted, State.phase, State.watching] at answered

/-! ## A control's answer means what happened -/

/-- **A conversation's control**, keys or a size its messages carry: handed to the connection and
answered `done` when the attach or the table converses writable, refused when it converses
read-only, and refused as naming no subscription when it does not converse. -/
theorem converse_control (s : State) (key : Id) (messages : List Session.Wire.Msg) :
    converse s key false (.ok messages) =
      if (s.watching key).bind Watch.converses = some false then
        (s, [.relay key messages], .now (.ok (.done, {})))
      else
        if (s.watching key).bind Watch.converses = some true then
          (s, [], .now (.error readOnlyRefused))
        else (s, [], .now (.error noSuchSubscription)) := by
  unfold converse
  cases h : s.watching key with
  | none => rfl
  | some w =>
    cases w with
    | stream readOnly _ _ => cases readOnly <;> rfl
    | table readOnly _ _ _ => cases readOnly <;> rfl
    | asked _ => rfl
    | screen _ _ => rfl
    | history _ => rfl
    | attaching _ => rfl
    | tabling _ => rfl

/-- A ready connection's line that holds one request alone, of a call `Method.reader` reads and that
is no handshake's, whose call its handling answers at once: what the handling does, then the
request's answer, by its id. -/
theorem step_answered_call (s : State) (v : ExactJSON.Value) (n : Id) (method : String)
    (params : ExactJSON.Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some n, method, params))
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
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

/-- A ready connection handles `session/input` as its subscription's conversation. -/
theorem handleCall_input (ctx : Option (Option Id)) (limit : Nat) (s : State) (version : String)
    (ready : s.phase = .ready version) (data : String) (key : Id) :
    handleCall ctx limit s (.«session/input» data key) = converse s key false (keyFrames data) := by
  simp only [handleCall, ready, readyCall]

/-- A ready connection handles `session/resize` of a subscription as its conversation. -/
theorem handleCall_resize (ctx : Option (Option Id)) (limit : Nat) (s : State) (version : String)
    (ready : s.phase = .ready version) (cols rows : Nat) (key : Id) :
    handleCall ctx limit s (.«session/resize» cols none rows (some key)) =
      converse s key false (sizeFrames cols rows) := by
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
          (.table #[("session/input", Keys.json { data, subscription := key })]) =
        .ok (.«session/input» data key) :=
  ⟨request?_request n "session/input" _, Method.reader_json (.«session/input» data key)⟩

/-- `session/resize`'s request of a subscription, as `sizing` writes it, is read as its call. -/
theorem sizing_line (n key : Id) (cols rows : Nat) :
    ExactJSON.RPC.request?
          (request n "session/resize" (Sized.json { cols, rows, subscription := key })) =
        some (some n, "session/resize", Sized.json { cols, rows, subscription := key }) ∧
      Method.reader.fromValue?
          (.table #[("session/resize", Sized.json { cols, rows, subscription := key })]) =
        .ok (.«session/resize» cols none rows (some key)) :=
  ⟨request?_request n "session/resize" _,
    Method.reader_json (.«session/resize» cols none rows (some key))⟩

/-- What a ready connection does with `session/input` of the subscription `key`: what its
conversation does, then its answer. -/
theorem step_typing (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (data : String) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed : converse s key false (keyFrames data) = (after, effects, .now answer)) :
    step s (typing n key data) =
      (after,
        effects ++ [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) :=
  step_answered_call s _ n _ _ _ (typing_line n key data).1 (typing_line n key data).2 rfl after
    effects answer
    (by
      rw [handleCall_input _ _ s version ready]; exact conversed)

/-- What a ready connection does with `session/resize` of the subscription `key`: what its
conversation does, then its answer. -/
theorem step_sizing (s : State) (version : String) (ready : s.phase = .ready version) (n key : Id)
    (cols rows : Nat) (after : State) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (conversed : converse s key false (sizeFrames cols rows) = (after, effects, .now answer)) :
    step s (sizing n key cols rows) =
      (after,
        effects ++ [.respond (ExactJSON.RPC.response n (answer.map fun fs => result fs.1 fs.2))]) :=
  step_answered_call s _ n _ _ _ (sizing_line n key cols rows).1 (sizing_line n key cols rows).2 rfl
    after effects answer
    (by
      rw [handleCall_resize _ _ s version ready]; exact conversed)

/-- An attach or a table that converses converses read-only once its connection parted, and the
parting sends nothing. -/
theorem parted_converses (s : State) (version : String) (ready : s.phase = .ready version)
    (key : Id) (converses : (s.watching key).bind Watch.converses ≠ none) :
    (step s (.parted key none)).2 = [] ∧
      ((step s (.parted key none)).1.watching key).bind Watch.converses = some true := by
  show (parted s key none).2 = [] ∧ ((parted s key none).1.watching key).bind Watch.converses = _
  unfold parted
  rw [ready]
  cases h : s.watching key with
  | none => simp [h] at converses
  | some w => cases w <;> simp_all [Watch.converses, setWatch_watching]

/-- **A control's answer means what happened**, at a ready connection. -/
theorem controls_reach_spec (s : State) (version : String) (ready : s.phase = .ready version) :
    ControlsReach State.watching step result s := by
  intro key n data bytes cols rows
  have readOnlyNot : (some true = some false) = False := by simp
  have writableNot : (some false = some true) = False := by simp
  refine
    ⟨fun decoded => ⟨fun writable => ?_, fun readsOnly => ?_, fun unconversed => ?_⟩, fun sizable =>
      ⟨fun writable => ?_, fun readsOnly => ?_, fun unconversed => ?_⟩, fun unsizable => ?_,
      parted_converses s version ready key⟩
  · obtain ⟨chunks, frames, flat, -⟩ := Session.Wire.inputFrames_exact bytes
    refine ⟨chunks, ?_, flat⟩
    rw [step_typing s version ready n key data s [.relay key (Session.Wire.inputFrames bytes)]
        (.ok (.done, {}))
        (by rw [keyFrames_decoded decoded, converse_control, ite_eq_left writable]),
      frames]
    rfl
  · rw [step_typing s version ready n key data s [] (.error readOnlyRefused)
        (by
          rw [keyFrames_decoded decoded, converse_control, readsOnly]
          simp)]
    rfl
  · rw [step_typing s version ready n key data s [] (.error noSuchSubscription)
        (by
          rw [keyFrames_decoded decoded, converse_control, unconversed]
          simp)]
    rfl
  · rw [step_sizing s version ready n key cols rows s
        [.relay key [.resize cols.toUInt32 rows.toUInt32]] (.ok (.done, {}))
        (by rw [sizeFrames_sizable sizable, converse_control, ite_eq_left writable])]
    rfl
  · rw [step_sizing s version ready n key cols rows s [] (.error readOnlyRefused)
        (by
          rw [sizeFrames_sizable sizable, converse_control, readsOnly]
          simp)]
    rfl
  · rw [step_sizing s version ready n key cols rows s [] (.error noSuchSubscription)
        (by
          rw [sizeFrames_sizable sizable, converse_control, unconversed]
          simp)]
    rfl
  · rw [step_sizing s version ready n key cols rows s []
        (.error (ExactJSON.RPC.invalidParams sizeRange))
        (by
          rw [sizeFrames_unsizable unsizable]; rfl)]
    rfl

/-- A step that hands no connection anything answers a writable attach's keys `done` though they
never reach its session. -/
theorem controls_reach_rejects_unrelayed :
    ¬∀ (s : State) (version : String),
        s.phase = .ready version → ControlsReach State.watching (unrelayed step) result s := by
  intro h
  obtain ⟨chunks, effects, -⟩ :=
    ((h ({ stage := .ready "1", watches := [(.integer 1, .stream false {} [])] } : StateRec) "1" rfl
              (.integer 1) (.integer 2) "" [] 1 1).1
          (by simp [Base64.decode])).1
      (by simp [State.watching, Watch.converses])
  have handed :
    Effect.relay (.integer 1) (chunks.map Session.Wire.Msg.input) ∈
      (unrelayed step
          ({ stage := .ready "1", watches := [(.integer 1, .stream false {} [])] } : StateRec)
          (typing (.integer 2) (.integer 1) "")).2 := by
    rw [effects]
    exact List.mem_cons_self
  simp [unrelayed, List.mem_filter] at handed

/-- A step that hands a read-only attach's keys to its connection types into its session though it
refuses them. -/
theorem controls_reach_rejects_typesAlways :
    ¬∀ (s : State) (version : String),
        s.phase = .ready version → ControlsReach State.watching (typesAlways step) result s := by
  intro h
  have refused :=
    ((h ({ stage := .ready "1", watches := [(.integer 1, .stream true {} [])] } : StateRec) "1" rfl
              (.integer 1) (.integer 2) "" [] 1 1).1
          (by simp [Base64.decode])).2.1
      (by simp [State.watching, Watch.converses])
  have asked := (typing_line (.integer 2) (.integer 1) "").1
  simp only [typing, typesAlways, asked] at refused
  simp [Keys.json, member?, List.lookup, ExactJSON.RPC.RequestId.of?, ExactJSON.RPC.RequestId.value,
    Base64.decode] at refused

/-! ## The peer -/

namespace Table

open ExactJSON

/-- serve-table 1's controls are written as `Peer.Control.json` writes them. -/
theorem Peer.toValue_control (c : Peer.Control) : toValue c = c.json := by cases c <;> rfl

/-- **How the peer reads a control is lawful against the object a control is**:
`Peer.Control.reader` reads a value as the control whose object (`Peer.Control.json`) is the part
of the value the controls' params see, and reads back every control's object. -/
theorem Peer.Control.reader_lawful :
    @LawfulValue Peer.Control ⟨Peer.Control.json⟩ Peer.Control.reader := by
  rw [show Peer.Control.json = (toValue : Peer.Control → Value) from
      funext fun c => (Peer.toValue_control c).symm]
  exact inferInstance

/-- The peer reads a control's object as the control. -/
theorem Peer.Control.reader_json (c : Peer.Control) :
    Peer.Control.reader.fromValue? c.json = .ok c :=
  (Peer.Control.reader_lawful.fromValue_iff c c.json).mpr
    (Peer.Control.reader_lawful.view_toValue c)

/-- How the peer refuses a control it does not read: as `serve` refuses a call it does not read. -/
theorem Peer.refusal_reader (method : String) (params : Value) :
    Peer.refusal Peer.Control.reader method params =
      match Peer.Control.reader.fromValue? (.table #[(method, params)]) with
      | .ok _ => none
      | .error why => some (Peer.callError method params why) := by
  unfold Peer.refusal ExactJSON.RPC.call Peer.callError
  simp only
  cases Peer.Control.reader.fromValue? (.table #[(method, params)]) <;> rfl

/-- An error object, as JSON-RPC writes it, reads back as the error. -/
theorem Peer.errorOf?_value (e : RPC.Error) : Peer.errorOf? e.value = some e := by
  obtain ⟨code, message, data?⟩ := e
  cases data? <;> simp [Peer.errorOf?, RPC.Error.value, member?, List.lookup]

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
    (read : Peer.Control.reader.fromValue? (.table #[(method, params)]) = .ok c) :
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
theorem Peer.answered_readOnly (s : Peer.State) (message : Value) :
    (Peer.answered s message).1.readsOnly = s.readsOnly := by
  unfold Peer.answered
  repeat' split
  all_goals rfl

/-- A message of `serve`'s keeps the peer read-only or writable. -/
theorem Peer.told_readOnly (s : Peer.State) (message : Value) :
    (Peer.told s message).1.readsOnly = s.readsOnly := by
  unfold Peer.told
  split
  · split
    · rfl
    · rfl
  · split
    · split
      · split
        · rfl
        · rfl
      · rfl
      · rfl
    · exact Peer.answered_readOnly s message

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
  cases r <;> simp [RPC.response, member?, List.lookup]

/-- An update's frame is its members but the subscription and `closed`, serve-table 1's frame. -/
theorem Peer.frame_update (f : Frame) (closed : Option Result) :
    Peer.frame (update Peer.table f closed) = f.json := by
  cases closed <;> simp [Peer.frame, update, Frame.json, Frame.head, Frame.tail, optional]

/-- An update's number. -/
theorem Peer.update_version (f : Frame) (closed : Option Result) :
    Peer.integer? "version" (update Peer.table f closed) = some f.version := by
  cases closed <;>
    simp [Peer.integer?, update, Frame.head, Frame.tail, member?, optional, List.lookup]

/-- An update's `closed`, how the table ended on its last. -/
theorem Peer.update_closed (f : Frame) (closed : Option Result) :
    member? "closed" (update Peer.table f closed) = closed.map Result.json := by
  cases closed <;> simp [update, Frame.head, Frame.tail, member?, optional, List.lookup]

/-- What the peer does with an update of its table: it writes its frame, holds its number and, on
the last, how the table ended. -/
theorem Peer.told_update (s : Peer.State) (f : Frame) (closed : Option Result) :
    Peer.told s (notification "session/table/changed" (update Peer.table f closed)) =
      ({ s with
          frames := f.version
          ending := (closed.map fun c => Peer.endedOf c.json).or s.ending },
        [.write (notification "screen/changed" f.json)]) := by
  have names := table_update_names Peer.table f closed
  have method :
    member? "method" (notification "session/table/changed" (update Peer.table f closed)) =
      some (.string "session/table/changed") := by
    simp [notification, member?, List.lookup]
  have params :
    member? "params" (notification "session/table/changed" (update Peer.table f closed)) =
      some (update Peer.table f closed) := by
    simp [notification, member?, List.lookup]
  simp only [Peer.told, method, params, names, ↓reduceIte, Peer.update_version, Peer.frame_update,
    Peer.update_closed, Option.map_map]
  rfl

/-- What the peer does with an answer of its table's request. -/
theorem Peer.told_table (s : Peer.State) (r : Except RPC.Error Value) :
    Peer.told s (RPC.response Peer.table r) =
      match r with
      | .ok v =>
        if member? "answer" v = some (.string "done") then ({ s with opened := true }, [])
        else ({ s with ending := s.ending.or (some (Peer.endedOf v)) }, [])
      | .error _ => ({ s with ending := s.ending.or (some Peer.refused) }, []) := by
  obtain ⟨method, id, result, error⟩ := Peer.response_members Peer.table r
  cases r <;> simp_all [Peer.told]

/-- What the peer does with `serve`'s answer of a control it handed it under the id `key`, waiting
for it for the pane's request `pane`: it answers the pane's request, with the number of the last
frame written when `serve` took it and with `serve`'s error when it refused it. -/
theorem Peer.told_answer (s : Peer.State) (key pane : Id) (rest : List (Id × Id))
    (asked : s.asked = (key, pane) :: rest) (other : key ≠ Peer.table)
    (r : Except RPC.Error Value) :
    (Peer.told s (RPC.response key r)).2 =
      [.write (RPC.response pane (r.map fun _ => Peer.answer (Peer.State.version s)))] := by
  obtain ⟨method, id, result, error⟩ := Peer.response_members key r
  have notTable : (some key.value = some Peer.table.value) = False := by
    simp only [Option.some.injEq, eq_iff_iff, iff_false]
    exact fun same => other (Id.value_inj same)
  cases r with
  | ok v =>
    simp only [Peer.told, method, id, notTable, ↓reduceIte, Peer.answered, Option.bind_some,
      Id.of_value, asked, List.lookup, BEq.rfl, result, Except.map]
  | error e =>
    simp only [Peer.told, method, id, notTable, ↓reduceIte, Peer.answered, Option.bind_some,
      Id.of_value, asked, List.lookup, BEq.rfl, result, error, Peer.errorOf?_value, Except.map]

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

/-- **A table's projection is serve-table 1's peer.** -/
theorem Peer.projects :
    Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
      Peer.Control.reader Peer.step := by
  refine
    ⟨fun name ro => ⟨rfl, ?_, rfl, rfl, rfl⟩, Peer.step_readOnly, Peer.Control.reader_lawful,
      Peer.ended_quiet, ?_, ?_, ?_, Peer.heard_writes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Peer.told_writes,
      ?_⟩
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
        fun r => ?_⟩
    have ended' :
      Peer.State.ended
          { s with
            handed := s.handed + 1, asked := (.integer (s.handed + 2), id) :: s.asked } =
        false :=
      ended
    rw [Peer.step_serve ended']
    exact
      Peer.told_answer _ _ id s.asked rfl
        (by
          simp [Peer.table]; omega)
        r
  · intro s v id method params cols rows t ended writable asked read stepped
    have handed := Peer.control_read s id method params _ read
    rw [writable] at handed
    simp only [Bool.false_eq_true, ↓reduceIte] at handed
    have live := Peer.step_pane ended (.ok v)
    simp only [Peer.heard, asked, handed] at live
    subst stepped
    rw [live]
    refine ⟨rfl, .integer (s.handed + 2), rfl, fun r => ?_⟩
    have ended' :
      Peer.State.ended
          { s with
            handed := s.handed + 1, asked := (.integer (s.handed + 2), id) :: s.asked } =
        false :=
      ended
    rw [Peer.step_serve ended']
    exact
      Peer.told_answer _ _ id s.asked rfl
        (by
          simp [Peer.table]; omega)
        r
  · intro s f closed ended
    rw [Peer.step_serve ended]
    simp [Peer.told_update, Peer.writes, Peer.State.version]

/-- A start that writes a frame before the hello is no projection. -/
theorem Peer.rejects_framesFirst :
    ¬Peer.Projects (Peer.framesFirst Peer.start) Peer.State.readOnly Peer.State.version
        Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have := (h.1 "x" false).1
  simp [Peer.framesFirst, hello, notification] at this

/-- `ui/input` of no text, by the id 1. -/
theorem Peer.typed_line :
    RPC.request? (request (.integer 1) "ui/input" (.table #[("bytes", .string "")])) =
        some (some (.integer 1), "ui/input", .table #[("bytes", .string "")]) ∧
      Peer.Control.reader.fromValue? (.table #[("ui/input", .table #[("bytes", .string "")])]) =
        .ok (.«ui/input» "") :=
  ⟨request?_request (.integer 1) "ui/input" _, Peer.Control.reader_json (.«ui/input» "")⟩

/-- A peer that hands `serve` the keys of a read-only table is no projection. -/
theorem Peer.rejects_typist :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.typist Peer.step) := by
  intro h
  have refused :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" true).1 _ (.integer 1) "ui/input"
      (.table #[("bytes", .string "")]) (.«ui/input» "") rfl rfl Peer.typed_line.1 Peer.typed_line.2
  simp only [Peer.typist, Peer.typed_line.1] at refused
  simp at refused

/-- A peer that answers `ui/input` at once, before `serve` took its keys, is no projection. -/
theorem Peer.rejects_eager :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.eager Peer.step) := by
  intro h
  have handed :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 _ (.integer 1) "ui/input"
        (.table #[("bytes", .string "")]) "" _ rfl rfl Peer.typed_line.1 Peer.typed_line.2 rfl).1
  simp only [Peer.eager, Peer.typed_line.1, Peer.writes, List.filterMap_cons] at handed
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
