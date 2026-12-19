module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.History

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The emulator's operations, as the reference's

The screen half of `vt_conforms`: `screenOf` reads a terminal as a `Vt.Ref.Screen`, and each
operation a sequence of the set dispatches to does to that screen what the reference says its
sequence does, on every terminal the facts below hold of. -/

namespace Terminal.Vt.Conform

open Terminal.Vt

/-- A grid read as cells by column and row. -/
abbrev gridOf (g : Array Row) (cols : Nat) (p : Pen) : Ref.Grid := fun x y =>
  (g.getD y (blankRow cols p)).getD x default

/-- What DECSC saved, as the reference holds it. -/
abbrev savedOf (s : Saved) : Ref.Saved :=
  { x := s.cur.x, y := s.cur.y, pending := s.cur.pending, pen := s.pen, origin := s.origin,
    g0 := s.g0Line, g1 := s.g1Line, so := s.shiftOut }

/-- A terminal as the reference's screen. -/
abbrev screenOf (v : Vt) : Ref.Screen :=
  { cols := v.cols, rows := v.rows, cell := gridOf v.grid v.cols v.pen,
    ends := fun y => endOf v.ends v.rows y, x := v.cursor.x, y := v.cursor.y,
    pending := v.cursor.pending, pen := v.pen, modes := v.modes, top := v.top, bot := v.bot,
    tabs := fun i => v.tabs.getD i false, saved := savedOf v.saved,
    main :=
      v.altGrid.map fun gs =>
        (gridOf gs.1 v.cols {}, fun y => endOf v.stashEnds v.rows y, savedOf gs.2),
    title := v.title, bell := v.bell, last := v.last, g0 := v.g0Line, g1 := v.g1Line,
    so := v.shiftOut, slots := v.slots, altCell := gridOf v.altKept v.cols {},
    altEnds := fun y => endOf v.keptEnds v.rows y, altSaved := savedOf v.altSaved, cap := sbCap,
    history := historyOf v.sb }

/-- A `Bool` predicate of the reference against its emulator form: both as propositions, then
arithmetic. -/
local macro "bool_omega" : tactic =>
  `(tactic|
    ( rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      simp <;> omega))

/-- What the proofs use of a live, plain terminal. -/
structure Facts (v : Vt) : Prop where
  colsPos : 1 ≤ v.cols
  rowsPos : 1 ≤ v.rows
  curX : v.cursor.x < v.cols
  curY : v.cursor.y < v.rows
  topLe : v.top ≤ v.bot
  botLt : v.bot < v.rows
  region : v.top < v.bot ∨ v.rows = 1
  originIn : v.modes.origin = true → v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot
  pendX : v.cursor.pending = true → v.cursor.x + 1 = v.cols
  savX : v.saved.cur.x < v.cols
  savY : v.saved.cur.y < v.rows
  gridSize : v.grid.size = v.rows
  rowSize : ∀ y < v.rows, (v.grid.getD y (blankRow v.cols v.pen)).size = v.cols
  narrow : ∀ y x, ((v.grid.getD y (blankRow v.cols v.pen)).getD x default).width = 1
  tabsSize : v.tabs.size = v.cols
  insertOff : v.modes.insert = false
  colsLe : v.cols ≤ 1000
  rowsLe : v.rows ≤ 1000
  altSize : ∀ g s, v.altGrid = some (g, s) → g.size = v.rows
  keptSize : v.altGrid = none → v.altKept.size = v.rows
  sbLe : v.sb.data.size ≤ sbCap

theorem screenOf_pstate (v : Vt) (p : PState) : screenOf { v with pstate := p } = screenOf v := rfl

theorem facts_pstate {v : Vt} (h : Facts v) (p : PState) : Facts { v with pstate := p } :=
  { h with }

theorem getD_blankRow (cols : Nat) (p : Pen) (x : Nat) :
    (blankRow cols p).getD x default = if x < cols then Cell.erased p else default := by
  unfold blankRow
  by_cases hx : x < cols <;> simp [Array.getD, hx]

theorem facts_of_live {v : Vt} (hv : LiveReachableVt v) {s : Ref.Seq}
    (hp : Ref.Plain Vt.colCount Vt.rowCount Vt.getRow Vt.getModes Vt.repeats v s) : Facts v := by
  have hg := good_of_liveReachable hv
  have hr := renderable_of_liveReachable hv
  have ht := tabsOk_of_liveReachable hv
  obtain ⟨hn, hi, -⟩ := hp
  refine
    { colsPos := hg.colsPos, rowsPos := hg.rowsPos, curX := hg.curX, curY := hg.curY,
      topLe := hg.topLe, botLt := hg.botLt, region := hg.region, originIn := hg.originIn,
      pendX := hg.pendX, savX := hg.savX, savY := hg.savY, gridSize := hr.main.1,
      rowSize := fun y _ => ?_, narrow := fun y x => ?_, tabsSize := ht, insertOff := hi,
      colsLe := hg.colsLe, rowsLe := hg.rowsLe, altSize := fun g s hg => (hr.alt g s hg).1,
      keptSize := fun hn => (hr.kept hn).1, sbLe := hg.sbLe }
  · have := (hr.main.2 y).size
    by_cases hy : y < v.grid.size
    · rwa [getD_of_lt v.grid y _ (blankRow v.cols {}) hy]
    · simp [Array.getD, hy, blankRow]
  · by_cases hy : y < v.rows
    · by_cases hx : x < v.cols
      · exact hn y hy x hx
      · have hs := (hr.main.2 y).size
        rw [getD_of_lt v.grid y _ (blankRow v.cols {})
            (by
              rw [hr.main.1]; exact hy)]
        rw [getD_of_lt v.grid y _ (blankRow v.cols {})
            (by
              rw [hr.main.1]; exact hy)] at hs
        have hd := at_of_size_le _ x (by omega : (v.grid.getD y (blankRow v.cols {})).size ≤ x)
        unfold Row.at at hd
        rw [hd]
        rfl
    · rw [show v.grid.getD y (blankRow v.cols v.pen) = blankRow v.cols v.pen from by
          simp [Array.getD, hr.main.1, hy],
        getD_blankRow]
      split <;> rfl

/-- Two screens alike but for their cells and how their rows end, which agree on the screen. -/
theorem same_with (b : Ref.Screen) (c c' : Ref.Grid) (e e' : Nat → End)
    (hc : ∀ y < b.rows, ∀ x < b.cols, c x y = c' x y) (he : ∀ y < b.rows, e y = e' y) :
    Ref.Same
      { b with
        cell := c, ends := e }
      { b with
        cell := c', ends := e' } := by
  unfold Ref.Same
  exact
    ⟨rfl, rfl, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g e c h =>
      ⟨g, e, h, fun _ _ _ _ => rfl, fun _ _ => rfl⟩, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ _ => rfl, rfl, he, fun _ _ => rfl, rfl, rfl⟩

theorem same_refl (a : Ref.Screen) : Ref.Same a a :=
  same_with a a.cell a.cell a.ends a.ends (fun _ _ _ _ => rfl) fun _ _ => rfl

theorem same_of_eq {a b : Ref.Screen} (h : a = b) : Ref.Same a b := h ▸ same_refl a

/-- A screen whose cells agree with another's on the screen, and which is otherwise the same. -/
theorem same_cell (b : Ref.Screen) (c : Ref.Grid)
    (h : ∀ y < b.rows, ∀ x < b.cols, c x y = b.cell x y) : Ref.Same { b with cell := c } b :=
  same_with b c b.cell b.ends b.ends h fun _ _ => rfl

/-- What two screens that are the same hold alike. -/
theorem Same.parts {a b : Ref.Screen} (h : Ref.Same a b) :
    a.cols = b.cols ∧
      a.rows = b.rows ∧
      a.top = b.top ∧
      a.bot = b.bot ∧
      a.pen = b.pen ∧
      (∀ y < a.rows, ∀ x < a.cols, a.cell x y = b.cell x y) ∧
      (∀ y < a.rows, a.ends y = b.ends y) ∧
      a.main.isNone = b.main.isNone ∧ a.cap = b.cap ∧ a.history = b.history := by
  obtain
    ⟨h1, h2, h3, -, -, -, h7, -, h9, h10, -, -, h13, h14, -, -, -, -, -, -, -, -, -, h24, -, h26,
      h27⟩ :=
    h
  refine ⟨h1, h2, h9, h10, h7, h3, h24, ?_, h26, h27⟩
  cases hm : a.main with
  | none => simp [h14 hm]
  | some p =>
    obtain ⟨g, e, c⟩ := p
    obtain ⟨g', e', hb, -⟩ := h13 g e c hm
    simp [hb]

/-! ## How rows end -/

/-- A row past the record, or the last one, ends hard. -/
theorem endOf_of_not_lt {es : Array End} {rows y : Nat} (h : ¬y + 1 < rows) :
    endOf es rows y = .hard := by
  unfold endOf; exact ite_eq_right h

/-- No row of an empty record of row ends runs on. -/
theorem endOf_empty (rows y : Nat) : endOf #[] rows y = .hard := by
  unfold endOf
  split
  · simp [Array.getD]
  · rfl

/-- The ends of a screen built row by row, read back. -/
theorem endOf_endsBy (rows : Nat) (f : Nat → End) (y : Nat) :
    endOf (endsBy rows f) rows y = if y + 1 < rows then f y else .hard := by
  unfold endOf endsBy
  split
  · rename_i h
    simp [Array.getD, show y < rows by omega]
  · rfl

/-- One row's end set, read back. -/
theorem getD_setEndAt (es : Array End) (y y' : Nat) (e : End) :
    (setEndAt es y e).getD y' .hard = if y' = y then e else es.getD y' .hard := by
  unfold setEndAt
  split
  · rename_i h
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases h1 : y = y'
    · subst h1; simp [h]
    · simp [h1, Ne.symm h1]
  · rename_i h
    have hy : es.size + (y - es.size) = y := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_append,
      Array.size_replicate, hy, Array.getElem?_append, Array.getElem?_replicate]
    by_cases h1 : y' = y
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : y' < es.size
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, Array.getElem?_eq_none (by omega)]
        split <;> rfl

/-- Row `y`'s end set, read back on a screen `rows` high. -/
theorem endOf_setEndAt (es : Array End) (rows y y' : Nat) (e : End) :
    endOf (setEndAt es y e) rows y' = if y' = y ∧ y' + 1 < rows then e else endOf es rows y' := by
  unfold endOf
  rw [getD_setEndAt]
  by_cases h1 : y' + 1 < rows
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : y' = y
    · rw [ite_eq_left h2, ite_eq_left ⟨h2, h1⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2), ite_eq_right h1]

/-- Setting the end of a row above the last is setting it in the reference. -/
theorem setEnd_ok (u : Vt) (y : Nat) (e : End) (hy : y + 1 < u.rows) :
    screenOf (u.setEnd y e) = (screenOf u).setEnd y e := by
  have he :
    (fun y' => endOf (setEndAt u.ends y e) u.rows y') = fun y' =>
      if y' = y then e else endOf u.ends u.rows y' := by
    funext y'
    rw [endOf_setEndAt]
    by_cases h : y' = y
    · subst h; rw [ite_eq_left ⟨rfl, hy⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]
  show
    { screenOf u with ends := fun y' => endOf (setEndAt u.ends y e) u.rows y' } =
      { screenOf u with ends := fun y' => if y' = y then e else endOf u.ends u.rows y' }
  rw [he]

/-- A row the history keeps is the screen's row as the reference reads it. -/
theorem ofFn_getD (r : Row) (n : Nat) (h : r.size = n) :
    (Array.ofFn (n := n) fun x => r.getD x.val default) = r := by
  subst h
  apply Array.ext
  · simp
  · intro i h1 h2
    simp [Array.getD]

/-- Two screens that are the same set the end of a row alike. -/
theorem same_setEnd {a b : Ref.Screen} (h : Ref.Same a b) (y : Nat) (e : End) :
    Ref.Same (a.setEnd y e) (b.setEnd y e) := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27⟩ :=
    h
  refine
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, fun y' hy' => ?_, h25, h26, h27⟩
  show (if y' = y then e else a.ends y') = if y' = y then e else b.ends y'
  split
  · rfl
  · exact h24 y' hy'

/-! ## Cursor motion -/

theorem count_pos (n : Nat) : 0 < Ref.count n := by
  unfold Ref.count; split <;> omega

theorem moveRel_up {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel 0 (-(Int.ofNat c))) =
      { screenOf w with
        y := max (w.cursor.y - c) (if w.top ≤ w.cursor.y then w.top else 0),
        pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveRel_down {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel 0 (Int.ofNat c)) =
      { screenOf w with
        y := min (w.cursor.y + c) (if w.cursor.y ≤ w.bot then w.bot else w.rows - 1),
        pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveRel_right {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel (Int.ofNat c) 0) =
      { screenOf w with
        x := min (w.cursor.x + c) (w.cols - 1), pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveRel_left {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel (-(Int.ofNat c)) 0) =
      { screenOf w with
        x := w.cursor.x - c, pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveTo_eq (w : Vt) (x y : Nat) :
    screenOf (w.moveTo x y) =
      { screenOf w with
        x := min x (w.cols - 1),
        y := if w.modes.origin then min (w.top + y) w.bot else min y (w.rows - 1),
        pending := false } := by
  simp only [screenOf, Vt.moveTo, Ref.Screen.mk.injEq, true_and, and_true]
  split <;> simp_all

theorem setCol_eq (w : Vt) (x : Nat) :
    screenOf (w.setCol x) =
      { screenOf w with
        x := min x (w.cols - 1), pending := false } := rfl

theorem carriageReturn_eq (w : Vt) : screenOf w.carriageReturn = (screenOf w).cr := rfl

/-! ## Arrays, read one cell at a time -/

theorem getD_setIfInBounds' {α : Type} (g : Array α) (i j : Nat) (x d : α) :
    (g.setIfInBounds i x).getD j d = if j = i ∧ i < g.size then x else g.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < g.size <;> simp [h2]
  · simp [h1, Ne.symm h1]

theorem getD_modify' {α : Type} (g : Array α) (i j : Nat) (f : α → α) (d : α) :
    (g.modify i f).getD j d = if j = i ∧ i < g.size then f (g.getD i d) else g.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < g.size <;> simp [h2]
  · simp [h1, Ne.symm h1]

theorem size_foldl_set {α : Type} (r : Array α) (k : Nat) (idx : Nat → Nat) (f : Nat → α) :
    ((List.range k).foldl (fun r i => r.setIfInBounds (idx i) (f i)) r).size = r.size := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]; simp [ih]

theorem foldl_set_fwd {α : Type} (r : Array α) (b k : Nat) (f : Nat → α) (j : Nat) (d : α) :
    ((List.range k).foldl (fun r i => r.setIfInBounds (b + i) (f i)) r).getD j d =
      if b ≤ j ∧ j < b + k ∧ j < r.size then f (j - b) else r.getD j d := by
  induction k with
  | zero =>
    simp; omega
  | succ k
    ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_setIfInBounds',
      ih, size_foldl_set]
    repeat' split
    all_goals
      first
      | rfl
      | (congr 1; omega)

theorem foldl_set_bwd {α : Type} (r : Array α) (t k : Nat) (hk : k ≤ t + 1) (f : Nat → α) (j : Nat)
    (d : α) :
    ((List.range k).foldl (fun r i => r.setIfInBounds (t - i) (f (t - i))) r).getD j d =
      if t + 1 - k ≤ j ∧ j ≤ t ∧ j < r.size then f j else r.getD j d := by
  induction k with
  | zero =>
    simp; omega
  | succ k
    ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_setIfInBounds',
      ih (by omega), size_foldl_set]
    repeat' split
    all_goals
      first
      | rfl
      | (congr 1; omega)

/-! ## Narrow rows need no mending -/

/-- Every cell of the row, and every read past it, is one column wide. -/
def Narrow (r : Row) : Prop := ∀ x, (r.getD x default).width = 1

theorem mendAt_narrow {r : Row} (h : Narrow r) (x : Nat) : r.mendAt x = r := by
  have hx : (r.at x).width = 1 := h x
  unfold Row.mendAt Row.halfPair
  simp [hx]

theorem mend_narrow {r : Row} (h : Narrow r) : r.mend = r := by
  unfold Row.mend
  generalize List.range r.size = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, mendAt_narrow h a, ih]

theorem mendNear_narrow {r : Row} (h : Narrow r) (x : Nat) : r.mendNear x = r := by
  unfold Row.mendNear
  rw [mendAt_narrow h, mendAt_narrow h, mendAt_narrow h, mendAt_narrow h]

theorem narrow_set {r : Row} (h : Narrow r) (i : Nat) {c : Cell} (hc : c.width = 1) :
    Narrow (r.setIfInBounds i c) := by
  intro x
  rw [getD_setIfInBounds']
  split
  · exact hc
  · exact h x

theorem narrow_foldl_set {r : Row} (h : Narrow r) (k : Nat) (idx : Nat → Nat) (f : Nat → Cell)
    (hf : ∀ i, (f i).width = 1) :
    Narrow ((List.range k).foldl (fun r i => r.setIfInBounds (idx i) (f i)) r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact narrow_set ih _ (hf k)

theorem narrow_blankRow (cols : Nat) (p : Pen) : Narrow (blankRow cols p) := by
  intro x
  rw [getD_blankRow]
  split <;> rfl

/-! ## Erasing -/

/-- A grid of `rows` narrow rows of `cols` cells. -/
structure Shape (v : Vt) : Prop where
  size : v.grid.size = v.rows
  rowSize : ∀ y < v.rows, (v.getRow y).size = v.cols
  narrow : ∀ y, Narrow (v.getRow y)

theorem Facts.shape {v : Vt} (h : Facts v) : Shape v := ⟨h.gridSize, h.rowSize, h.narrow⟩

theorem Shape.size_getRow {v : Vt} (hs : Shape v) (j : Nat) : (v.getRow j).size = v.cols := by
  by_cases hj : j < v.rows
  · exact hs.rowSize j hj
  · show (v.grid.getD j (blankRow v.cols v.pen)).size = v.cols
    rw [show v.grid.getD j (blankRow v.cols v.pen) = blankRow v.cols v.pen from by
        simp [Array.getD, hs.size, hj]]
    simp [blankRow]

theorem gridOf_getRow (v : Vt) (x y : Nat) :
    gridOf v.grid v.cols v.pen x y = (v.getRow y).getD x default := rfl

theorem eraseRowSpan_fields (v : Vt) (y a b : Nat) :
    v.eraseRowSpan y a b =
      { v with
        grid := (v.eraseRowSpan y a b).grid, ends := (v.eraseRowSpan y a b).ends } := rfl

/-- An erase that reaches the last column ends its row hard. -/
theorem rowEnd_eraseRowSpan (v : Vt) (y a b j : Nat) :
    (v.eraseRowSpan y a b).rowEnd j =
      if j = y ∧ a ≤ v.cols - 1 ∧ v.cols - 1 < b then .hard else v.rowEnd j := by
  show
    endOf (if a ≤ v.cols - 1 ∧ v.cols - 1 < b then setEndAt v.ends y .hard else v.ends) v.rows j = _
  by_cases hab : a ≤ v.cols - 1 ∧ v.cols - 1 < b
  · rw [ite_eq_left hab, endOf_setEndAt]
    by_cases hj : j = y
    · by_cases hr : j + 1 < v.rows
      · rw [ite_eq_left ⟨hj, hr⟩, ite_eq_left ⟨hj, hab⟩]
      · rw [ite_eq_right (fun h => hr h.2), ite_eq_left ⟨hj, hab⟩]; exact endOf_of_not_lt hr
    · rw [ite_eq_right (fun h => hj h.1), ite_eq_right (fun h => hj h.1)]; rfl
  · rw [ite_eq_right hab, ite_eq_right (fun h => hab h.2)]; rfl

/-- A terminal whose grid and row ends are replaced, as the reference reads it. -/
theorem screenOf_gridEnds (v : Vt) (g : Array Row) (es : Array End) :
    screenOf
        { v with
          grid := g, ends := es } =
      { screenOf v with
        cell := gridOf g v.cols v.pen, ends := fun y => endOf es v.rows y } := rfl

theorem getRow_eraseRowSpan {v : Vt} (hs : Shape v) (y a b j : Nat) (hj : j < v.rows) :
    (v.eraseRowSpan y a b).getRow j =
      if j = y then
        (List.range (b - a)).foldl (fun r i => r.setIfInBounds (a + i) (Cell.erased v.pen))
          (v.getRow y)
      else v.getRow j := by
  show (v.grid.modify y _).getD j (blankRow v.cols v.pen) = _
  rw [getD_modify']
  by_cases hjy : j = y
  · subst hjy
    rw [ite_eq_left
        ⟨rfl, by
          rw [hs.size]; exact hj⟩,
      ite_eq_left rfl]
    exact mend_narrow (narrow_foldl_set (hs.narrow j) _ _ _ fun _ => rfl)
  · rw [ite_eq_right (fun h => hjy h.1), ite_eq_right hjy]
    rfl

theorem shape_eraseRowSpan {v : Vt} (hs : Shape v) (y a b : Nat) :
    Shape (v.eraseRowSpan y a b) := by
  refine
    ⟨by
      show (v.grid.modify y _).size = v.rows; simp [hs.size], fun j hj => ?_, fun j => ?_⟩
  · show ((v.eraseRowSpan y a b).getRow j).size = v.cols
    rw [getRow_eraseRowSpan hs y a b j hj]
    split
    · rw [size_foldl_set]; subst_vars; exact hs.rowSize _ hj
    · exact hs.rowSize j hj
  · by_cases hj : j < v.rows
    · rw [getRow_eraseRowSpan hs y a b j hj]
      split
      · exact narrow_foldl_set (hs.narrow y) _ _ _ fun _ => rfl
      · exact hs.narrow j
    · show Narrow ((v.grid.modify y _).getD j (blankRow v.cols v.pen))
      rw [show (v.grid.modify y _).getD j (blankRow v.cols v.pen) = blankRow v.cols v.pen from by
          simp [Array.getD, hs.size, hj]]
      exact narrow_blankRow _ _

theorem cell_eraseRowSpan {v : Vt} (hs : Shape v) (y a b x j : Nat) (hx : x < v.cols)
    (hj : j < v.rows) :
    ((v.eraseRowSpan y a b).getRow j).getD x default =
      if j = y ∧ a ≤ x ∧ x < b then Cell.erased v.pen else (v.getRow j).getD x default := by
  rw [getRow_eraseRowSpan hs y a b j hj]
  by_cases hjy : j = y
  · subst hjy
    rw [ite_eq_left rfl, foldl_set_fwd, hs.rowSize j hj]
    by_cases hin : a ≤ x ∧ x < b
    · rw [ite_eq_left ⟨hin.1, by omega, hx⟩, ite_eq_left ⟨rfl, hin⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hjy, ite_eq_right (fun h => hjy h.1)]

/-- Erase `k` whole rows from row `b`, one at a time, as ED does. -/
def eraseRows (v : Vt) (b k : Nat) : Vt :=
  (List.range k).foldl (fun v' i => v'.eraseRowSpan (b + i) 0 v'.cols) v

theorem eraseRows_fields (v : Vt) (b k : Nat) :
    eraseRows v b k =
      { v with
        grid := (eraseRows v b k).grid, ends := (eraseRows v b k).ends } := by
  unfold eraseRows
  exact frame_gridEnds_foldl _ (fun w _ => frame_eraseRowSpan w _ _ _) _ v

theorem eraseRows_succ (v : Vt) (b k : Nat) :
    eraseRows v b (k + 1) = (eraseRows v b k).eraseRowSpan (b + k) 0 v.cols := by
  unfold eraseRows
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show ((List.range k).foldl (fun v' i => v'.eraseRowSpan (b + i) 0 v'.cols) v).cols = v.cols
      from by
      rw [show
          (List.range k).foldl (fun v' i => v'.eraseRowSpan (b + i) 0 v'.cols) v = eraseRows v b k
          from rfl,
        eraseRows_fields]]

theorem eraseRows_cell {v : Vt} (hs : Shape v) (hc1 : 1 ≤ v.cols) (b k : Nat) :
    Shape (eraseRows v b k) ∧
      (∀ x < v.cols,
        ∀ j < v.rows,
          ((eraseRows v b k).getRow j).getD x default =
            if b ≤ j ∧ j < b + k then Cell.erased v.pen else (v.getRow j).getD x default) ∧
      ∀ j, (eraseRows v b k).rowEnd j = if b ≤ j ∧ j < b + k then .hard else v.rowEnd j := by
  induction k with
  | zero =>
    exact
      ⟨hs, fun x _ j _ => by
        simp [eraseRows]; omega, fun j => by
        rw [ite_eq_right (by omega)]; rfl⟩
  | succ k ih =>
    obtain ⟨hs', hc, he⟩ := ih
    have hf := eraseRows_fields v b k
    rw [eraseRows_succ]
    refine ⟨shape_eraseRowSpan hs' _ _ _, fun x hx j hj => ?_, fun j => ?_⟩
    · have hx' : x < (eraseRows v b k).cols := by
        rw [hf]; exact hx
      have hj' : j < (eraseRows v b k).rows := by
        rw [hf]; exact hj
      rw [cell_eraseRowSpan hs' _ _ _ x j hx' hj', hc x hx j hj]
      rw [show (eraseRows v b k).pen = v.pen by rw [hf]]
      repeat' split
      all_goals
        first
        | rfl
        | (exfalso; omega)
    · rw [rowEnd_eraseRowSpan, he j, show (eraseRows v b k).cols = v.cols by rw [hf]]
      by_cases h1 : j = b + k
      · rw [ite_eq_left ⟨h1, by omega, by omega⟩, ite_eq_left (by omega)]
      · rw [ite_eq_right (fun h => h1 h.1)]
        by_cases h2 : b ≤ j ∧ j < b + k
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem same_cells (b : Ref.Screen) (c c' : Ref.Grid)
    (h : ∀ y < b.rows, ∀ x < b.cols, c x y = c' x y) :
    Ref.Same { b with cell := c } { b with cell := c' } :=
  same_with b c c' b.ends b.ends h fun _ _ => rfl

theorem screenOf_grid (v : Vt) (g : Array Row) :
    screenOf { v with grid := g } = { screenOf v with cell := gridOf g v.cols v.pen } := rfl

theorem same_pending {a b : Ref.Screen} (h : Ref.Same a b) (p : Bool) :
    Ref.Same { a with pending := p } { b with pending := p } := by
  obtain
    ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- An erase as the emulator does it: the cells it erases and the rows it ends hard, then the
pending wrap it drops. -/
theorem same_erase {u : Vt} {s : Ref.Screen} {f : Nat → Nat → Bool}
    (h :
      Ref.Same (screenOf u)
        { s with
          cell := fun x y => if f x y then Ref.blank s.pen else s.cell x y,
          ends := fun y => if f (s.cols - 1) y then .hard else s.ends y }) :
    Ref.Same (screenOf u.clearPending) (s.erase f) := same_pending h false

theorem span_ok {w : Vt} (h : Facts w) (a b : Nat) (f : Nat → Nat → Bool)
    (hf :
      ∀ x < w.cols, ∀ y < w.rows, f x y = (y == w.cursor.y && decide (a ≤ x) && decide (x < b))) :
    Ref.Same (screenOf (w.eraseRowSpan w.cursor.y a b).clearPending) ((screenOf w).erase f) := by
  have hc1 := h.colsPos
  refine same_erase ?_
  rw [eraseRowSpan_fields, screenOf_gridEnds]
  refine same_with _ _ _ _ _ (fun y hy x hx => ?_) (fun y hy => ?_)
  · show ((w.eraseRowSpan _ a b).getRow y).getD x default = _
    rw [cell_eraseRowSpan h.shape _ _ _ x y hx hy, hf x hx y hy]
    by_cases hc : y = w.cursor.y ∧ a ≤ x ∧ x < b
    · rw [ite_eq_left hc, ite_eq_left (by simp [hc])]; rfl
    · rw [ite_eq_right hc,
        ite_eq_right
          (by
            simp; omega)];
      rfl
  · show (w.eraseRowSpan w.cursor.y a b).rowEnd y = _
    rw [rowEnd_eraseRowSpan, hf (w.cols - 1) (by omega) y hy]
    by_cases hc : y = w.cursor.y ∧ a ≤ w.cols - 1 ∧ w.cols - 1 < b
    · rw [ite_eq_left hc, ite_eq_left (by simp [hc])]
    · rw [ite_eq_right hc,
        ite_eq_right
          (by
            simp; omega)];
      rfl

theorem eraseLine_ok {w : Vt} (h : Facts w) (m : Fin 3) :
    Ref.Same (screenOf (w.eraseLine m.val).clearPending) (Ref.Seq.act (screenOf w) (.el m)) := by
  have hx := h.curX
  rcases m with ⟨_ | _ | _ | m, hm⟩
  all_goals
    first
    | omega
    | refine span_ok h _ _ _ fun x hx y _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      simp
      omega

theorem gridOf_inb (g : Array Row) (c c' : Nat) (p p' : Pen) (x y : Nat) (hy : y < g.size) :
    gridOf g c p x y = gridOf g c' p' x y := by simp [gridOf, Array.getD, hy]

theorem same_of_frame {v u : Vt} (c : Ref.Grid) (hf : u = { v with grid := u.grid })
    (hsize : u.grid.size = v.rows)
    (hcell : ∀ y < v.rows, ∀ x < v.cols, (u.getRow y).getD x default = c x y) :
    Ref.Same (screenOf u) { screenOf v with cell := c } := by
  conv =>
    lhs; rw [hf]
  refine same_cells (screenOf v) (gridOf u.grid v.cols v.pen) c fun y hy x hx => ?_
  rw [← hcell y hy x hx]
  show gridOf u.grid v.cols v.pen x y = gridOf u.grid u.cols u.pen x y
  exact
    gridOf_inb _ _ _ _ _ x y
      (by
        rw [hsize]; exact hy)

/-- A terminal whose grid and row ends alone differ from another's, read against the other's
screen with its cells and row ends replaced. -/
theorem same_of_frameEnds {v u : Vt} (c : Ref.Grid) (e : Nat → End)
    (hf :
      u =
        { v with
          grid := u.grid, ends := u.ends })
    (hsize : u.grid.size = v.rows)
    (hcell : ∀ y < v.rows, ∀ x < v.cols, (u.getRow y).getD x default = c x y)
    (hend : ∀ y < v.rows, u.rowEnd y = e y) :
    Ref.Same (screenOf u)
      { screenOf v with
        cell := c, ends := e } := by
  have hr : u.rows = v.rows := by rw [hf]
  conv =>
    lhs; rw [hf]
  refine
    same_with (screenOf v) (gridOf u.grid v.cols v.pen) c _ e (fun y hy x hx => ?_) (fun y hy => ?_)
  · rw [← hcell y hy x hx]
    show gridOf u.grid v.cols v.pen x y = gridOf u.grid u.cols u.pen x y
    exact
      gridOf_inb _ _ _ _ _ x y
        (by
          rw [hsize]; exact hy)
  · rw [← hend y hy]
    show endOf u.ends v.rows y = endOf u.ends u.rows y
    rw [hr]

theorem rows_ok {w : Vt} (g : Array Row) (es : Array End)
    (hsu :
      Shape
        { w with
          grid := g, ends := es })
    (hc1 : 1 ≤ w.cols) (base k : Nat) (f : Nat → Nat → Bool)
    (hf :
      ∀ x < w.cols,
        ∀ y < w.rows,
          (g.getD y (blankRow w.cols w.pen)).getD x default =
            (if f x y && !(decide (base ≤ y) && decide (y < base + k)) then Cell.erased w.pen
            else (w.getRow y).getD x default))
    (hf' : ∀ x < w.cols, ∀ y < w.rows, decide (base ≤ y) && decide (y < base + k) → f x y)
    (he :
      ∀ y < w.rows,
        endOf es w.rows y =
          if f (w.cols - 1) y && !(decide (base ≤ y) && decide (y < base + k)) then .hard
          else w.rowEnd y) :
    Ref.Same
      (screenOf
        (eraseRows
            { w with
              grid := g, ends := es }
            base k).clearPending)
      ((screenOf w).erase f) := by
  refine same_erase ?_
  obtain ⟨hsh, hcl, hen⟩ := eraseRows_cell hsu hc1 base k
  have hfr :=
    eraseRows_fields
      { w with
        grid := g, ends := es }
      base k
  refine
    same_of_frameEnds (v := w) _ _ hfr (by rw [hsh.size, hfr]) (fun y hy x hx => ?_)
      (fun y hy => ?_)
  · rw [hcl x hx y hy]
    show
      (if base ≤ y ∧ y < base + k then Cell.erased w.pen
        else (g.getD y (blankRow w.cols w.pen)).getD x default) =
        _
    by_cases hb : base ≤ y ∧ y < base + k
    · rw [ite_eq_left hb, ite_eq_left (hf' x hx y hy (by simp [hb]))]; rfl
    · rw [ite_eq_right hb, hf x hx y hy]
      by_cases hfx : f x y = true
      · rw [ite_eq_left
            (by
              simp [hfx]; omega),
          ite_eq_left hfx];
        rfl
      · rw [ite_eq_right (by simp [hfx]), ite_eq_right hfx]; rfl
  · rw [hen y]
    show (if base ≤ y ∧ y < base + k then End.hard else endOf es w.rows y) = _
    by_cases hb : base ≤ y ∧ y < base + k
    · rw [ite_eq_left hb, ite_eq_left (hf' (w.cols - 1) (by omega) y hy (by simp [hb]))]
    · rw [ite_eq_right hb, he y hy]
      by_cases hfx : f (w.cols - 1) y = true
      · rw [ite_eq_left
            (by
              simp [hfx]; omega),
          ite_eq_left hfx]
      · rw [ite_eq_right (by simp [hfx]), ite_eq_right hfx]; rfl

theorem eraseScreen_ok {w : Vt} (h : Facts w) (m : Fin 3) :
    Ref.Same (screenOf (w.eraseScreen m.val).clearPending) (Ref.Seq.act (screenOf w) (.ed m)) := by
  have hs := h.shape
  have hx := h.curX
  have hc1 := h.colsPos
  rcases m with ⟨_ | _ | _ | m, hm⟩
  · show
      Ref.Same
        (screenOf
          (eraseRows (w.eraseRowSpan w.cursor.y w.cursor.x w.cols) (w.cursor.y + 1)
              (w.rows - w.cursor.y - 1)).clearPending)
        _
    rw [eraseRowSpan_fields]
    refine
      rows_ok _ _ (shape_eraseRowSpan hs w.cursor.y w.cursor.x w.cols) hc1 _ _ _
        (fun x hx' y hy => ?_)
        (fun x _ y _ hb => by
          revert hb; bool_omega)
        (fun y hy => ?_)
    · show ((w.eraseRowSpan w.cursor.y w.cursor.x w.cols).getRow y).getD x default = _
      rw [cell_eraseRowSpan hs _ _ _ x y hx' hy]
      by_cases hc : y = w.cursor.y ∧ w.cursor.x ≤ x ∧ x < w.cols
      · rw [ite_eq_left hc,
          ite_eq_left
            (by
              simp; omega)]
      · rw [ite_eq_right hc,
          ite_eq_right
            (by
              simp; omega)]
    · show (w.eraseRowSpan w.cursor.y w.cursor.x w.cols).rowEnd y = _
      rw [rowEnd_eraseRowSpan]
      by_cases hc : y = w.cursor.y ∧ w.cursor.x ≤ w.cols - 1 ∧ w.cols - 1 < w.cols
      · rw [ite_eq_left hc,
          ite_eq_left
            (by
              simp; omega)]
      · rw [ite_eq_right hc,
          ite_eq_right
            (by
              simp; omega)]
  · show
      Ref.Same
        (screenOf
          ((List.range w.cursor.y).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols)
              (w.eraseRowSpan w.cursor.y 0 (w.cursor.x + 1))).clearPending)
        _
    rw [show
        (fun (v' : Vt) (y : Nat) => v'.eraseRowSpan y 0 v'.cols) =
          (fun (v' : Vt) (i : Nat) => v'.eraseRowSpan (0 + i) 0 v'.cols)
        from by simp]
    rw [eraseRowSpan_fields]
    refine
      rows_ok _ _ (shape_eraseRowSpan hs w.cursor.y 0 (w.cursor.x + 1)) hc1 0 w.cursor.y _
        (fun x hx' y hy => ?_)
        (fun x _ y _ hb => by
          revert hb; bool_omega)
        (fun y hy => ?_)
    · show ((w.eraseRowSpan w.cursor.y 0 (w.cursor.x + 1)).getRow y).getD x default = _
      rw [cell_eraseRowSpan hs _ _ _ x y hx' hy]
      by_cases hc : y = w.cursor.y ∧ 0 ≤ x ∧ x < w.cursor.x + 1
      · rw [ite_eq_left hc,
          ite_eq_left
            (by
              simp; omega)]
      · rw [ite_eq_right hc,
          ite_eq_right
            (by
              simp; omega)]
    · show (w.eraseRowSpan w.cursor.y 0 (w.cursor.x + 1)).rowEnd y = _
      rw [rowEnd_eraseRowSpan]
      by_cases hc : y = w.cursor.y ∧ 0 ≤ w.cols - 1 ∧ w.cols - 1 < w.cursor.x + 1
      · rw [ite_eq_left hc,
          ite_eq_left
            (by
              simp; omega)]
      · rw [ite_eq_right hc,
          ite_eq_right
            (by
              simp; omega)]
  · show
      Ref.Same
        (screenOf
          ((List.range w.rows).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) w).clearPending)
        _
    rw [show
        (fun (v' : Vt) (y : Nat) => v'.eraseRowSpan y 0 v'.cols) =
          (fun (v' : Vt) (i : Nat) => v'.eraseRowSpan (0 + i) 0 v'.cols)
        from by simp]
    refine
      rows_ok w.grid w.ends hs hc1 0 w.rows _ (fun x _ y hy => ?_)
        (fun x _ y _ hb => by
          revert hb; bool_omega)
        (fun y hy => ?_)
    · rw [ite_eq_right
          (by
            simp; omega)]
      rfl
    · rw [ite_eq_right
          (by
            simp; omega)]
      rfl
  · omega

theorem eraseChars_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.eraseChars (Ref.count n)).clearPending)
      (Ref.Seq.act (screenOf w) (.ech n)) := span_ok h _ _ _ fun x hx y _ => by bool_omega

/-! ## Scrolling -/

theorem getRow_scrollUpPush (v : Vt) (top bot : Nat) (a : Bool) (e : End) (j : Nat) :
    (v.scrollUpPush top bot a e).getRow j =
      if j = bot ∧ bot < v.grid.size then blankRow v.cols v.pen
      else
        if top ≤ j ∧ j < top + (bot - top) ∧ j < v.grid.size then v.getRow (top + (j - top) + 1)
        else v.getRow j := by
  have e' :
    (v.scrollUpPush top bot a e).getRow j =
      (((List.range (bot - top)).foldl
                (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
                v.grid).setIfInBounds
            bot (blankRow v.cols v.pen)).getD
        j (blankRow v.cols v.pen) :=
    rfl
  rw [e', getD_setIfInBounds', size_foldl_set, foldl_set_fwd]
  rfl

theorem getRow_scrollUpIn (v : Vt) (top bot : Nat) (a : Bool) (j : Nat) :
    (v.scrollUpIn top bot a).getRow j =
      if j = bot ∧ bot < v.grid.size then blankRow v.cols v.pen
      else
        if top ≤ j ∧ j < top + (bot - top) ∧ j < v.grid.size then v.getRow (top + (j - top) + 1)
        else v.getRow j := getRow_scrollUpPush v top bot a _ j

theorem getRow_scrollDownIn (v : Vt) (top bot : Nat) (j : Nat) :
    (v.scrollDownIn top bot).getRow j =
      if j = top ∧ top < v.grid.size then blankRow v.cols v.pen
      else
        if bot + 1 - (bot - top) ≤ j ∧ j ≤ bot ∧ j < v.grid.size then v.getRow (j - 1)
        else v.getRow j := by
  have e :
    (v.scrollDownIn top bot).getRow j =
      (((List.range (bot - top)).foldl
                (fun g i => g.setIfInBounds (bot - i) (v.getRow (bot - i - 1)))
                v.grid).setIfInBounds
            top (blankRow v.cols v.pen)).getD
        j (blankRow v.cols v.pen) :=
    rfl
  rw [e, getD_setIfInBounds', size_foldl_set,
    foldl_set_bwd v.grid bot (bot - top) (by omega) (fun j => v.getRow (j - 1))]
  rfl

/-- A scroll up changes the grid, how its rows end and the history. -/
theorem scrollUpPush_fields (v : Vt) (top bot : Nat) (a : Bool) (e : End) :
    v.scrollUpPush top bot a e =
      { v with
        grid := (v.scrollUpPush top bot a e).grid, ends := (v.scrollUpPush top bot a e).ends,
        sb := (v.scrollUpPush top bot a e).sb } := rfl

theorem scrollUpIn_fields (v : Vt) (top bot : Nat) (a : Bool) :
    v.scrollUpIn top bot a =
      { v with
        grid := (v.scrollUpIn top bot a).grid, ends := (v.scrollUpIn top bot a).ends,
        sb := (v.scrollUpIn top bot a).sb } := rfl

theorem scrollDownIn_fields (v : Vt) (top bot : Nat) :
    v.scrollDownIn top bot =
      { v with
        grid := (v.scrollDownIn top bot).grid, ends := (v.scrollDownIn top bot).ends,
        sb := (v.scrollDownIn top bot).sb } := rfl

theorem shape_scrollUpPush {v : Vt} (hs : Shape v) (top bot : Nat) (a : Bool) (e : End) :
    Shape (v.scrollUpPush top bot a e) := by
  have hc : (v.scrollUpPush top bot a e).cols = v.cols := rfl
  refine ⟨?_, fun j _ => ?_, fun j => ?_⟩
  · show (((List.range (bot - top)).foldl _ v.grid).setIfInBounds bot _).size = v.rows
    simp [size_foldl_set, hs.size]
  · rw [getRow_scrollUpPush, hc]
    split
    · simp [blankRow]
    · split
      · exact hs.size_getRow _
      · exact hs.size_getRow _
  · rw [getRow_scrollUpPush]
    split
    · exact narrow_blankRow _ _
    · split
      · exact hs.narrow _
      · exact hs.narrow _

theorem shape_scrollUpIn {v : Vt} (hs : Shape v) (top bot : Nat) (a : Bool) :
    Shape (v.scrollUpIn top bot a) := shape_scrollUpPush hs top bot a _

theorem shape_scrollDownIn {v : Vt} (hs : Shape v) (top bot : Nat) :
    Shape (v.scrollDownIn top bot) := by
  refine ⟨?_, fun j _ => ?_, fun j => ?_⟩
  · show (((List.range (bot - top)).foldl _ v.grid).setIfInBounds top _).size = v.rows
    simp [size_foldl_set, hs.size]
  · rw [getRow_scrollDownIn]
    split
    · simp [blankRow]; rfl
    · split
      · exact hs.size_getRow _
      · exact hs.size_getRow _
  · rw [getRow_scrollDownIn]
    split
    · exact narrow_blankRow _ _
    · split
      · exact hs.narrow _
      · exact hs.narrow _

theorem cell_scrollUpPush {v : Vt} (hs : Shape v) (top bot : Nat) (a : Bool) (e : End)
    (htb : top ≤ bot) (hb : bot < v.rows) (x j : Nat) (hx : x < v.cols) (hj : j < v.rows) :
    ((v.scrollUpPush top bot a e).getRow j).getD x default =
      if top ≤ j ∧ j < bot then (v.getRow (j + 1)).getD x default
      else if j = bot then Cell.erased v.pen else (v.getRow j).getD x default := by
  rw [getRow_scrollUpPush, hs.size]
  by_cases h1 : j = bot
  · rw [ite_eq_left ⟨h1, hb⟩, ite_eq_right (by omega), ite_eq_left h1, getD_blankRow,
      ite_eq_left hx]
  · rw [ite_eq_right (fun h => h1 h.1)]
    by_cases h2 : top ≤ j ∧ j < bot
    · rw [ite_eq_left ⟨h2.1, by omega, hj⟩, ite_eq_left h2,
        show top + (j - top) + 1 = j + 1 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1]

theorem cell_scrollUpIn {v : Vt} (hs : Shape v) (top bot : Nat) (a : Bool) (htb : top ≤ bot)
    (hb : bot < v.rows) (x j : Nat) (hx : x < v.cols) (hj : j < v.rows) :
    ((v.scrollUpIn top bot a).getRow j).getD x default =
      if top ≤ j ∧ j < bot then (v.getRow (j + 1)).getD x default
      else if j = bot then Cell.erased v.pen else (v.getRow j).getD x default :=
  cell_scrollUpPush hs top bot a _ htb hb x j hx hj

theorem cell_scrollDownIn {v : Vt} (hs : Shape v) (top bot : Nat) (htb : top ≤ bot)
    (_hb : bot < v.rows) (x j : Nat) (hx : x < v.cols) (hj : j < v.rows) :
    ((v.scrollDownIn top bot).getRow j).getD x default =
      if top < j ∧ j ≤ bot then (v.getRow (j - 1)).getD x default
      else if j = top then Cell.erased v.pen else (v.getRow j).getD x default := by
  rw [getRow_scrollDownIn, hs.size]
  by_cases h1 : j = top
  · rw [ite_eq_left ⟨h1, by omega⟩, ite_eq_right (by omega), ite_eq_left h1, getD_blankRow,
      ite_eq_left hx]
  · rw [ite_eq_right (fun h => h1 h.1)]
    by_cases h2 : top < j ∧ j ≤ bot
    · rw [ite_eq_left ⟨by omega, h2.2, hj⟩, ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1]

/-- How the rows of a region scrolled up end, as the reference reads them once the region's top
row ends `e`: the region's rows keep how they end as they move, and the row above the region and
the region's last two rows end hard. -/
theorem rowEnd_scrollUpPush (v : Vt) (top bot : Nat) (a : Bool) (e : End) (htb : top ≤ bot)
    (hb : bot < v.rows) (y : Nat) :
    (v.scrollUpPush top bot a e).rowEnd y =
      if top ≤ y ∧ y + 1 < bot then (if y + 1 = top then e else v.rowEnd (y + 1))
      else
        if y + 1 = top ∨ top ≤ y ∧ y ≤ bot then .hard else if y = top then e else v.rowEnd y := by
  show
    endOf
        (endsBy v.rows fun y =>
          if top ≤ y ∧ y + 1 < bot then v.rowEnd (y + 1)
          else if y + 1 = top ∨ top ≤ y ∧ y ≤ bot then .hard else v.rowEnd y)
        v.rows y =
      _
  rw [endOf_endsBy]
  by_cases h1 : y + 1 < v.rows
  · rw [ite_eq_left h1]
    by_cases h2 : top ≤ y ∧ y + 1 < bot
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : y + 1 = top ∨ top ≤ y ∧ y ≤ bot
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]
    by_cases h3 : y + 1 = top ∨ top ≤ y ∧ y ≤ bot
    · rw [ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]
      exact (endOf_of_not_lt h1).symm

/-- How the rows of a region scrolled down end, as the reference reads them. -/
theorem rowEnd_scrollDownIn (v : Vt) (top bot : Nat) (hb : bot < v.rows) (y : Nat) :
    (v.scrollDownIn top bot).rowEnd y =
      if top < y ∧ y < bot then v.rowEnd (y - 1)
      else if y + 1 = top ∨ top ≤ y ∧ y ≤ bot then .hard else v.rowEnd y := by
  show
    endOf
        (endsBy v.rows fun y =>
          if top < y ∧ y < bot then v.rowEnd (y - 1)
          else if y + 1 = top ∨ top ≤ y ∧ y ≤ bot then .hard else v.rowEnd y)
        v.rows y =
      _
  rw [endOf_endsBy]
  by_cases h1 : y + 1 < v.rows
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]
    by_cases h3 : y + 1 = top ∨ top ≤ y ∧ y ≤ bot
    · rw [ite_eq_left h3]
    · rw [ite_eq_right h3]
      exact (endOf_of_not_lt h1).symm

/-- The history a scroll up leaves: the region's top row, ending `e`, joins it at the main
screen's top. -/
theorem historyOf_scrollUpPush (u : Vt) (top bot : Nat) (e : End) (hle : u.sb.data.size ≤ sbCap) :
    historyOf (u.scrollUpPush top bot true e).sb =
      if top = 0 ∧ u.altGrid.isNone then newest sbCap (historyOf u.sb ++ [(u.getRow top, e)])
      else historyOf u.sb := by
  show
    historyOf
        (if top == 0 && u.altGrid.isNone then
          if true then u.sb.push (u.getRow top) e else u.sb.hardenNewest
        else u.sb) =
      _
  by_cases ht : top = 0 ∧ u.altGrid.isNone
  · rw [ite_eq_left (by simp [ht.1, ht.2]), ite_eq_left rfl, ite_eq_left ht,
      historyOf_push _ _ _ hle]
  · rw [ite_eq_right (by simpa using ht), ite_eq_right ht]

/-- The screen shows the main screen exactly when the terminal does. -/
theorem main_isNone (u : Vt) : (screenOf u).main.isNone = u.altGrid.isNone := by
  cases h : u.altGrid <;> simp [h]

/-- Two screens whose cells agree on a row keep it alike in the history. -/
theorem rowOf_same {a b : Ref.Screen} {y : Nat} (hc : a.cols = b.cols)
    (h : ∀ x < a.cols, a.cell x y = b.cell x y) : a.rowOf y = b.rowOf y := by
  unfold Ref.Screen.rowOf
  apply Array.ext
  · simp [hc]
  · intro i h1 _
    simp only [Array.getElem_ofFn]
    exact h i (by simpa using h1)

/-- Two screens alike but for their cells, how their rows end and their histories, which agree. -/
theorem same_with_history (b : Ref.Screen) (c c' : Ref.Grid) (e e' : Nat → End)
    (l l' : List (Row × End)) (hc : ∀ y < b.rows, ∀ x < b.cols, c x y = c' x y)
    (he : ∀ y < b.rows, e y = e' y) (hl : l = l') :
    Ref.Same
      { b with
        cell := c, ends := e, history := l }
      { b with
        cell := c', ends := e', history := l' } := by
  subst hl
  unfold Ref.Same
  exact
    ⟨rfl, rfl, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g e c h =>
      ⟨g, e, h, fun _ _ _ _ => rfl, fun _ _ => rfl⟩, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ _ => rfl, rfl, he, fun _ _ => rfl, rfl, rfl⟩

/-- A terminal whose grid, row ends and history alone differ from another's, read against the
other's screen with its cells, row ends and history replaced. -/
theorem same_of_frameAll {v u : Vt} (c : Ref.Grid) (e : Nat → End) (l : List (Row × End))
    (hf :
      u =
        { v with
          grid := u.grid, ends := u.ends, sb := u.sb })
    (hsize : u.grid.size = v.rows)
    (hcell : ∀ y < v.rows, ∀ x < v.cols, (u.getRow y).getD x default = c x y)
    (hend : ∀ y < v.rows, u.rowEnd y = e y) (hl : historyOf u.sb = l) :
    Ref.Same (screenOf u)
      { screenOf v with
        cell := c, ends := e, history := l } := by
  have hr : u.rows = v.rows := by rw [hf]
  conv =>
    lhs; rw [hf]
  refine
    same_with_history (screenOf v) (gridOf u.grid v.cols v.pen) c _ e (historyOf u.sb) l
      (fun y hy x hx => ?_) (fun y hy => ?_) hl
  · rw [← hcell y hy x hx]
    show gridOf u.grid v.cols v.pen x y = gridOf u.grid u.cols u.pen x y
    exact
      gridOf_inb _ _ _ _ _ x y
        (by
          rw [hsize]; exact hy)
  · rw [← hend y hy]
    show endOf u.ends v.rows y = endOf u.ends u.rows y
    rw [hr]

/-- A row set to end as it ends leaves the screen as it is. -/
theorem setEnd_self (s : Ref.Screen) (y : Nat) : s.setEnd y (s.ends y) = s := by
  have he : (fun y' => if y' = y then s.ends y else s.ends y') = s.ends := by
    funext y'
    by_cases h : y' = y
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
  show { s with ends := fun y' => if y' = y then s.ends y else s.ends y' } = s
  rw [he]

/-- A scroll up, the evicted row ending `e`, as the reference scrolls once the region's top row
ends `e`. -/
theorem scrollUpPush_ok {u : Vt} (hs : Shape u) (htb : u.top ≤ u.bot) (hb : u.bot < u.rows)
    (hle : u.sb.data.size ≤ sbCap) (e : End) :
    Ref.Same (screenOf (u.scrollUpPush u.top u.bot true e))
      ((screenOf u).setEnd u.top e).scrollUp := by
  refine
    same_of_frameAll (v := u) _ _ _ (scrollUpPush_fields u _ _ _ _)
      (shape_scrollUpPush hs _ _ _ _).size (fun y hy x hx => ?_)
      (fun y _ => rowEnd_scrollUpPush u _ _ _ e htb hb y) ?_
  · rw [cell_scrollUpPush hs _ _ _ _ htb hb x y hx hy]
    rfl
  · rw [historyOf_scrollUpPush _ _ _ _ hle]
    show
      _ =
        if u.top = 0 ∧ (screenOf u).main.isNone = true then
          newest sbCap
            (historyOf u.sb ++
              [((screenOf u).rowOf 0, if 0 = u.top then e else endOf u.ends u.rows 0)])
        else historyOf u.sb
    rw [main_isNone]
    by_cases ht : u.top = 0 ∧ u.altGrid.isNone = true
    · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht.1.symm, ht.1,
        show (screenOf u).rowOf 0 = u.getRow 0 from ofFn_getD _ _ (hs.size_getRow 0)]
    · rw [ite_eq_right ht, ite_eq_right ht]

theorem scrollUp_ok {w : Vt} (hs : Shape w) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows)
    (hle : w.sb.data.size ≤ sbCap) : Ref.Same (screenOf w.scrollUp) (screenOf w).scrollUp := by
  have h := scrollUpPush_ok hs htb hb hle (w.rowEnd w.top)
  rw [show (screenOf w).setEnd w.top (w.rowEnd w.top) = screenOf w from
      setEnd_self (screenOf w) w.top] at h
  exact h

theorem scrollDown_ok {w : Vt} (hs : Shape w) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows) :
    Ref.Same (screenOf w.scrollDown) (screenOf w).scrollDown := by
  refine
    same_of_frameAll (v := w) _ _ _ (scrollDownIn_fields w _ _) (shape_scrollDownIn hs _ _).size
      (fun y hy x hx => ?_) (fun y _ => rowEnd_scrollDownIn w _ _ hb y) ?_
  · rw [Vt.scrollDown, cell_scrollDownIn hs _ _ htb hb x y hx hy]
    rfl
  · show
      historyOf (if w.top == 0 && w.altGrid.isNone then w.sb.hardenNewest else w.sb) =
        if w.top = 0 ∧ (screenOf w).main.isNone = true then Ref.hardenNewest (historyOf w.sb)
        else historyOf w.sb
    rw [main_isNone]
    by_cases ht : w.top = 0 ∧ w.altGrid.isNone = true
    · rw [ite_eq_left (by simp [ht.1, ht.2]), ite_eq_left ht, historyOf_hardenNewest]
    · rw [ite_eq_right (by simpa using ht), ite_eq_right ht]

theorem same_trans {a b d : Ref.Screen} (h : Ref.Same a b) (h' : Ref.Same b d) : Ref.Same a d := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27⟩ :=
    h
  obtain
    ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21,
      k22, k23, k24, k25, k26, k27⟩ :=
    h'
  refine
    ⟨h1.trans k1, h2.trans k2, fun y hy x hx => (h3 y hy x hx).trans (k3 y (by omega) x (by omega)),
      h4.trans k4, h5.trans k5, h6.trans k6, h7.trans k7, h8.trans k8, h9.trans k9, h10.trans k10,
      fun x hx => (h11 x hx).trans (k11 x (by omega)), h12.trans k12, fun g e c hg => ?_, fun hn =>
      k14 (h14 hn), h15.trans k15, h16.trans k16, h17.trans k17, h18.trans k18, h19.trans k19,
      h20.trans k20, h21.trans k21, fun y hy x hx =>
      (h22 y hy x hx).trans (k22 y (by omega) x (by omega)), h23.trans k23, fun y hy =>
      (h24 y hy).trans (k24 y (by omega)), fun y hy => (h25 y hy).trans (k25 y (by omega)),
      h26.trans k26, h27.trans k27⟩
  obtain ⟨g', e', hg', hgg, hee⟩ := h13 g e c hg
  obtain ⟨g'', e'', hg'', hgg', hee'⟩ := k13 g' e' c hg'
  exact
    ⟨g'', e'', hg'', fun y hy x hx => (hgg y hy x hx).trans (hgg' y (by omega) x (by omega)),
      fun y hy => (hee y hy).trans (hee' y (by omega))⟩

theorem same_cr {a b : Ref.Screen} (h : Ref.Same a b) : Ref.Same a.cr b.cr := by
  obtain
    ⟨h1, h2, h3, -, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact
    ⟨h1, h2, h3, rfl, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem same_scrollUp {a b : Ref.Screen} (h : Ref.Same a b) (hb : a.bot < a.rows) :
    Ref.Same a.scrollUp b.scrollUp := by
  obtain ⟨-, -, -, -, -, -, -, hn, -, -⟩ := Same.parts h
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27⟩ :=
    h
  refine
    ⟨h1, h2, fun y hy x hx => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, fun y hy => ?_, h25, h26, ?_⟩
  · show
      (if a.top ≤ y ∧ y < a.bot then a.cell x (y + 1)
        else if y = a.bot then Ref.blank a.pen else a.cell x y) =
        if b.top ≤ y ∧ y < b.bot then b.cell x (y + 1)
        else if y = b.bot then Ref.blank b.pen else b.cell x y
    rw [← h9, ← h10, ← h7]
    by_cases e1 : a.top ≤ y ∧ y < a.bot
    · rw [ite_eq_left e1, ite_eq_left e1]; exact h3 (y + 1) (by omega) x hx
    · rw [ite_eq_right e1, ite_eq_right e1]
      by_cases e2 : y = a.bot
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2]; exact h3 y hy x hx
  · show
      (if a.top ≤ y ∧ y + 1 < a.bot then a.ends (y + 1)
        else if y + 1 = a.top ∨ a.top ≤ y ∧ y ≤ a.bot then End.hard else a.ends y) =
        if b.top ≤ y ∧ y + 1 < b.bot then b.ends (y + 1)
        else if y + 1 = b.top ∨ b.top ≤ y ∧ y ≤ b.bot then End.hard else b.ends y
    rw [← h9, ← h10]
    by_cases e1 : a.top ≤ y ∧ y + 1 < a.bot
    · rw [ite_eq_left e1, ite_eq_left e1]; exact h24 (y + 1) (by omega)
    · rw [ite_eq_right e1, ite_eq_right e1]
      by_cases e2 : y + 1 = a.top ∨ a.top ≤ y ∧ y ≤ a.bot
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2]; exact h24 y hy
  · show
      (if a.top = 0 ∧ a.main.isNone = true then newest a.cap (a.history ++ [(a.rowOf 0, a.ends 0)])
        else a.history) =
        if b.top = 0 ∧ b.main.isNone = true then newest b.cap (b.history ++ [(b.rowOf 0, b.ends 0)])
        else b.history
    rw [← h9, ← hn, ← h26, ← h27, ← h24 0 (by omega), ←
      rowOf_same h1 fun x hx => h3 0 (by omega) x hx]

theorem same_lineFeed {a b : Ref.Screen} (h : Ref.Same a b) (hb : a.bot < a.rows) :
    Ref.Same a.lineFeed b.lineFeed := by
  have h' := id h
  obtain
    ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h'
  unfold Ref.Screen.lineFeed
  by_cases hy : a.y = a.bot
  · rw [ite_eq_left hy,
      ite_eq_left
        (show b.y = b.bot by
          rw [← h5, ← h10]; exact hy)]
    exact same_pending (same_scrollUp h hb) false
  · rw [ite_eq_right hy,
      ite_eq_right
        (show ¬b.y = b.bot by
          rw [← h5, ← h10]; exact hy)]
    by_cases hr : a.y + 1 < a.rows
    · rw [ite_eq_left hr,
        ite_eq_left
          (show b.y + 1 < b.rows by
            rw [← h5, ← h2]; exact hr)]
      exact
        ⟨h1, h2, h3, h4,
          (by
            show a.y + 1 = b.y + 1; rw [h5]),
          rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    · rw [ite_eq_right hr,
        ite_eq_right
          (show ¬b.y + 1 < b.rows by
            rw [← h5, ← h2]; exact hr)]
      exact same_pending h false

theorem same_noLast {a b : Ref.Screen} (h : Ref.Same a b) :
    Ref.Same { a with last := none } { b with last := none } := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl, h18, h19, h20⟩

/-- A sequence but a character does what it does and leaves REP no character. -/
theorem apply_of_ne (s : Ref.Screen) {q : Ref.Seq} (hq : ∀ c, q ≠ .print c) :
    Ref.Seq.apply s q = { Ref.Seq.act s q with last := none } := by
  cases q with
  | print c => exact absurd rfl (hq c)
  | _ => rfl

theorem same_last {w : Vt} {s : Ref.Screen} {q : Ref.Seq} (hq : ∀ c, q ≠ .print c)
    (h : Ref.Same (screenOf w) (Ref.Seq.act s q)) :
    Ref.Same (screenOf { w with last := none }) (Ref.Seq.apply s q) := by
  rw [apply_of_ne s hq]; exact same_noLast h

theorem same_ground_last {w : Vt} {s : Ref.Screen} {q : Ref.Seq} (hq : ∀ c, q ≠ .print c)
    (h : Ref.Same (screenOf w) (Ref.Seq.act s q)) :
    Ref.Same
      (screenOf
        { w with
          pstate := .ground, last := none })
      (Ref.Seq.apply s q) := by
  rw [apply_of_ne s hq]; exact same_noLast h

theorem Shape.cursor {v : Vt} (hs : Shape v) (c : Cursor) : Shape { v with cursor := c } :=
  ⟨hs.size, hs.rowSize, hs.narrow⟩

theorem lineFeed_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.lineFeed) (screenOf w).lineFeed := by
  unfold Vt.lineFeed Vt.clearPending Ref.Screen.lineFeed
  dsimp only
  by_cases hy : w.cursor.y = w.bot
  · rw [ite_eq_left (by simp [hy]), ite_eq_left hy]
    exact scrollUp_ok (h.shape.cursor _) h.topLe h.botLt h.sbLe
  · rw [ite_eq_right (by simp [hy]), ite_eq_right hy]
    by_cases hr : w.cursor.y + 1 < w.rows
    · rw [ite_eq_left hr, ite_eq_left hr]; exact same_refl _
    · rw [ite_eq_right hr, ite_eq_right hr]; exact same_refl _

theorem reverseIndex_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.reverseIndex) (screenOf w).reverseIndex := by
  unfold Vt.reverseIndex Vt.clearPending Ref.Screen.reverseIndex
  dsimp only
  by_cases hy : w.cursor.y = w.top
  · rw [ite_eq_left (by simp [hy]), ite_eq_left hy]
    exact scrollDown_ok (h.shape.cursor _) h.topLe h.botLt
  · rw [ite_eq_right (by simp [hy]), ite_eq_right hy]
    exact same_refl _

/-! ## Inserting and deleting lines -/

/-- The history a scroll down leaves: at the main screen's top its newest row ends hard. -/
theorem historyOf_scrollDownIn (u : Vt) (top bot : Nat) :
    historyOf (u.scrollDownIn top bot).sb =
      if top = 0 ∧ u.altGrid.isNone then Ref.hardenNewest (historyOf u.sb) else historyOf u.sb := by
  show historyOf (if top == 0 && u.altGrid.isNone then u.sb.hardenNewest else u.sb) = _
  by_cases ht : top = 0 ∧ u.altGrid.isNone
  · rw [ite_eq_left (by simp [ht.1, ht.2]), ite_eq_left ht, historyOf_hardenNewest]
  · rw [ite_eq_right (by simpa using ht), ite_eq_right ht]

/-- The history a scroll up that pushes nothing leaves: at the main screen's top its newest row
ends hard. -/
theorem historyOf_scrollUpIn_false (u : Vt) (top bot : Nat) :
    historyOf (u.scrollUpIn top bot false).sb =
      if top = 0 ∧ u.altGrid.isNone then Ref.hardenNewest (historyOf u.sb) else historyOf u.sb := by
  show
    historyOf
        (if top == 0 && u.altGrid.isNone then
          if false then u.sb.push (u.getRow top) (u.rowEnd top) else u.sb.hardenNewest
        else u.sb) =
      _
  by_cases ht : top = 0 ∧ u.altGrid.isNone
  · rw [ite_eq_left (by simp [ht.1, ht.2]), ite_eq_right (by simp), ite_eq_left ht,
      historyOf_hardenNewest]
  · rw [ite_eq_right (by simpa using ht), ite_eq_right ht]

/-- A scroll keeps the history within its cap. -/
theorem sbLe_scrollUpPush (u : Vt) (top bot : Nat) (a : Bool) (e : End)
    (h : u.sb.data.size ≤ sbCap) : (u.scrollUpPush top bot a e).sb.data.size ≤ sbCap := by
  show
    (if top == 0 && u.altGrid.isNone then
          if a then u.sb.push (u.getRow top) e else u.sb.hardenNewest
        else u.sb).data.size ≤
      sbCap
  split
  · split
    · exact ring_push_le _ _ h
    · exact h
  · exact h

/-- A terminal read against a screen with its cells, row ends and history replaced, when its
screen is that screen with the terminal's own. -/
theorem same_on_all (B : Ref.Screen) (u : Vt) (c : Ref.Grid) (e : Nat → End) (l : List (Row × End))
    (hf :
      screenOf u =
        { B with
          cell := gridOf u.grid u.cols u.pen, ends := fun y => endOf u.ends u.rows y,
          history := historyOf u.sb })
    (hcell : ∀ y < B.rows, ∀ x < B.cols, (u.getRow y).getD x default = c x y)
    (hend : ∀ y < B.rows, u.rowEnd y = e y) (hl : historyOf u.sb = l) :
    Ref.Same (screenOf u)
      { B with
        cell := c, ends := e, history := l } := by
  rw [hf]
  exact same_with_history B _ c _ e _ l hcell hend hl

theorem repeat_scrollDown {v : Vt} (hs : Shape v) (y bot : Nat) (hyb : y ≤ bot) (hb : bot < v.rows)
    (k : Nat) :
    (List.range k).foldl (fun w _ => w.scrollDownIn y bot) v =
        { v with
          grid := ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).grid,
          ends := ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).ends,
          sb := ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).sb } ∧
      Shape ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v) ∧
      (∀ x < v.cols,
        ∀ j < v.rows,
          (((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).getRow j).getD x default =
            if y ≤ j ∧ j ≤ bot then
              if j < y + k then Cell.erased v.pen else (v.getRow (j - k)).getD x default
            else (v.getRow j).getD x default) ∧
      (0 < k →
        (∀ j,
            ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).rowEnd j =
              if y ≤ j ∧ j ≤ bot then if y + k ≤ j ∧ j < bot then v.rowEnd (j - k) else .hard
              else if j + 1 = y then .hard else v.rowEnd j) ∧
          historyOf ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).sb =
            if y = 0 ∧ v.altGrid.isNone then Ref.hardenNewest (historyOf v.sb)
            else historyOf v.sb) := by
  induction k with
  | zero =>
    refine ⟨rfl, hs, fun x _ j _ => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    simp only [List.range_zero, List.foldl_nil]
    split
    · rw [ite_eq_right (by omega), Nat.sub_zero]
    · rfl
  | succ k ih =>
    obtain ⟨e, hs', hc, hE⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hu : (List.range k).foldl (fun w _ => w.scrollDownIn y bot) v = u at e hs' hc hE
    have ha : u.altGrid = v.altGrid := by rw [e]
    have hb' : bot < u.rows := by
      rw [e]; exact hb
    refine
      ⟨by rw [scrollDownIn_fields, e], shape_scrollDownIn hs' _ _, fun x hx j hj => ?_, fun _ =>
        ⟨fun j => ?_, ?_⟩⟩
    · have hx' : x < u.cols := by
        rw [e]; exact hx
      have hj' : j < u.rows := by
        rw [e]; exact hj
      rw [cell_scrollDownIn hs' _ _ hyb hb' x j hx' hj']
      rw [show u.pen = v.pen by rw [e], hc x hx j hj]
      by_cases h0 : j = 0
      · subst h0
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
      · rw [hc x hx (j - 1) (by omega)]
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
          | (congr 2; omega)
    · rw [rowEnd_scrollDownIn u _ _ hb' j]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp only [List.range_zero, List.foldl_nil] at hu
        subst hu
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
      · rw [(hE hk).1 (j - 1), (hE hk).1 j]
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
          | (congr 1; omega)
    · rw [historyOf_scrollDownIn, ha]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp only [List.range_zero, List.foldl_nil] at hu
        subst hu
        rfl
      · rw [(hE hk).2]
        by_cases hC : y = 0 ∧ v.altGrid.isNone = true
        · rw [ite_eq_left hC, ite_eq_left hC, hardenNewest_hardenNewest]
        · rw [ite_eq_right hC, ite_eq_right hC]

theorem repeat_scrollUp {v : Vt} (hs : Shape v) (y bot : Nat) (hyb : y ≤ bot) (hb : bot < v.rows)
    (k : Nat) :
    (List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v =
        { v with
          grid := ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).grid,
          ends := ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).ends,
          sb := ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).sb } ∧
      Shape ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v) ∧
      (∀ x < v.cols,
        ∀ j < v.rows,
          (((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).getRow j).getD x default =
            if y ≤ j ∧ j ≤ bot then
              if j + k ≤ bot then (v.getRow (j + k)).getD x default else Cell.erased v.pen
            else (v.getRow j).getD x default) ∧
      (0 < k →
        (∀ j,
            ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).rowEnd j =
              if y ≤ j ∧ j ≤ bot then if j + k < bot then v.rowEnd (j + k) else .hard
              else if j + 1 = y then .hard else v.rowEnd j) ∧
          historyOf ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).sb =
            if y = 0 ∧ v.altGrid.isNone then Ref.hardenNewest (historyOf v.sb)
            else historyOf v.sb) := by
  induction k with
  | zero =>
    refine ⟨rfl, hs, fun x _ j _ => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    simp only [List.range_zero, List.foldl_nil]
    split
    · rw [ite_eq_left (by omega), Nat.add_zero]
    · rfl
  | succ k ih =>
    obtain ⟨e, hs', hc, hE⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hu : (List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v = u at e hs' hc hE
    have ha : u.altGrid = v.altGrid := by rw [e]
    have hb' : bot < u.rows := by
      rw [e]; exact hb
    refine
      ⟨by rw [scrollUpIn_fields, e], shape_scrollUpIn hs' _ _ _, fun x hx j hj => ?_, fun _ =>
        ⟨fun j => ?_, ?_⟩⟩
    · have hx' : x < u.cols := by
        rw [e]; exact hx
      have hj' : j < u.rows := by
        rw [e]; exact hj
      rw [cell_scrollUpIn hs' _ _ _ hyb hb' x j hx' hj']
      rw [show u.pen = v.pen by rw [e], hc x hx j hj]
      by_cases h0 : j + 1 < v.rows
      · rw [hc x hx (j + 1) h0]
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
          | (congr 2; omega)
      · repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
    · show (u.scrollUpPush y bot false (u.rowEnd y)).rowEnd j = _
      rw [rowEnd_scrollUpPush u _ _ _ _ hyb hb' j]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp only [List.range_zero, List.foldl_nil] at hu
        subst hu
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
      · simp only [(hE hk).1]
        repeat' split
        all_goals
          first
          | rfl
          | (exfalso; omega)
          | (congr 1; omega)
    · rw [historyOf_scrollUpIn_false, ha]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp only [List.range_zero, List.foldl_nil] at hu
        subst hu
        rfl
      · rw [(hE hk).2]
        by_cases hC : y = 0 ∧ v.altGrid.isNone = true
        · rw [ite_eq_left hC, ite_eq_left hC, hardenNewest_hardenNewest]
        · rw [ite_eq_right hC, ite_eq_right hC]

theorem insertLines_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.insertLines (Ref.count n))) (Ref.Seq.act (screenOf w) (.il n)) := by
  unfold Vt.insertLines Vt.repeatAtMost
  simp only [Ref.Seq.act]
  by_cases hout : w.cursor.y < w.top ∨ w.bot < w.cursor.y
  · rw [ite_eq_left
        (by
          simp; omega),
      ite_eq_left hout];
    exact same_refl _
  · rw [ite_eq_right
        (by
          simp; omega),
      ite_eq_right hout]
    have hyb : w.cursor.y ≤ w.bot := by omega
    have hp := count_pos n
    obtain ⟨e, hs', hc, hE⟩ :=
      repeat_scrollDown h.shape w.cursor.y w.bot hyb h.botLt
        (min (Ref.count n) (w.bot - w.cursor.y + 1))
    obtain ⟨hEnd, hH⟩ := hE (by omega)
    generalize
      (List.range (min (Ref.count n) (w.bot - w.cursor.y + 1))).foldl
        (fun w' _ => w'.scrollDownIn w.cursor.y w.bot) w =
      u at e hs' hc hEnd hH
    refine
      same_on_all
        { screenOf w with
          x := 0, pending := false }
        u.carriageReturn _ _ _
        (by
          rw [e]; rfl)
        (fun j hj x hx => ?_) (fun j _ => ?_) ?_
    · rw [show u.carriageReturn.getRow j = u.getRow j from rfl, hc x hx j hj]
      by_cases h1 : w.cursor.y ≤ j ∧ j ≤ w.bot
      · rw [ite_eq_left h1, ite_eq_left h1]
        by_cases h2 : j < w.cursor.y + Ref.count n
        · rw [ite_eq_left (by omega), ite_eq_left h2]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h2,
            show min (Ref.count n) (w.bot - w.cursor.y + 1) = Ref.count n by omega]
          rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        rfl
    · show u.rowEnd j = _
      rw [hEnd j]
      by_cases h1 : w.cursor.y ≤ j ∧ j ≤ w.bot
      · rw [ite_eq_left h1, ite_eq_left h1]
        by_cases h2 : w.cursor.y + Ref.count n ≤ j ∧ j < w.bot
        · rw [ite_eq_left (by omega), ite_eq_left h2,
            show min (Ref.count n) (w.bot - w.cursor.y + 1) = Ref.count n by omega]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_right h1]
        rfl
    · show
        historyOf u.sb =
          if w.cursor.y = 0 ∧ (screenOf w).main.isNone = true then Ref.hardenNewest (historyOf w.sb)
          else historyOf w.sb
      rw [hH, main_isNone]

theorem deleteLines_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.deleteLines (Ref.count n))) (Ref.Seq.act (screenOf w) (.dl n)) := by
  unfold Vt.deleteLines Vt.repeatAtMost
  simp only [Ref.Seq.act]
  by_cases hout : w.cursor.y < w.top ∨ w.bot < w.cursor.y
  · rw [ite_eq_left
        (by
          simp; omega),
      ite_eq_left hout];
    exact same_refl _
  · rw [ite_eq_right
        (by
          simp; omega),
      ite_eq_right hout]
    have hyb : w.cursor.y ≤ w.bot := by omega
    have hp := count_pos n
    obtain ⟨e, hs', hc, hE⟩ :=
      repeat_scrollUp h.shape w.cursor.y w.bot hyb h.botLt
        (min (Ref.count n) (w.bot - w.cursor.y + 1))
    obtain ⟨hEnd, hH⟩ := hE (by omega)
    generalize
      (List.range (min (Ref.count n) (w.bot - w.cursor.y + 1))).foldl
        (fun w' _ => w'.scrollUpIn w.cursor.y w.bot false) w =
      u at e hs' hc hEnd hH
    refine
      same_on_all
        { screenOf w with
          x := 0, pending := false }
        u.carriageReturn _ _ _
        (by
          rw [e]; rfl)
        (fun j hj x hx => ?_) (fun j _ => ?_) ?_
    · rw [show u.carriageReturn.getRow j = u.getRow j from rfl, hc x hx j hj]
      by_cases h1 : w.cursor.y ≤ j ∧ j ≤ w.bot
      · rw [ite_eq_left h1, ite_eq_left h1]
        by_cases h2 : j + Ref.count n ≤ w.bot
        · rw [ite_eq_left (by omega), ite_eq_left h2,
            show min (Ref.count n) (w.bot - w.cursor.y + 1) = Ref.count n by omega];
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h2]; rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        rfl
    · show u.rowEnd j = _
      rw [hEnd j]
      by_cases h1 : w.cursor.y ≤ j ∧ j ≤ w.bot
      · rw [ite_eq_left h1, ite_eq_left h1]
        by_cases h2 : j + Ref.count n < w.bot
        · rw [ite_eq_left (by omega), ite_eq_left h2,
            show min (Ref.count n) (w.bot - w.cursor.y + 1) = Ref.count n by omega]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_right h1]
        rfl
    · show
        historyOf u.sb =
          if w.cursor.y = 0 ∧ (screenOf w).main.isNone = true then Ref.hardenNewest (historyOf w.sb)
          else historyOf w.sb
      rw [hH, main_isNone]

/-! ## Scrolling the region -/

theorem same_scrollDown {a b : Ref.Screen} (h : Ref.Same a b) :
    Ref.Same a.scrollDown b.scrollDown := by
  obtain ⟨-, -, -, -, -, -, -, hn, -, -⟩ := Same.parts h
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27⟩ :=
    h
  refine
    ⟨h1, h2, fun y (hy : y < a.rows) x hx => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21, h22, h23, fun y (hy : y < a.rows) => ?_, h25, h26, ?_⟩
  · show
      (if a.top < y ∧ y ≤ a.bot then a.cell x (y - 1)
        else if y = a.top then Ref.blank a.pen else a.cell x y) =
        if b.top < y ∧ y ≤ b.bot then b.cell x (y - 1)
        else if y = b.top then Ref.blank b.pen else b.cell x y
    rw [← h9, ← h10, ← h7]
    by_cases e1 : a.top < y ∧ y ≤ a.bot
    · rw [ite_eq_left e1, ite_eq_left e1]; exact h3 (y - 1) (by omega) x hx
    · rw [ite_eq_right e1, ite_eq_right e1]
      by_cases e2 : y = a.top
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2]; exact h3 y hy x hx
  · show
      (if a.top < y ∧ y < a.bot then a.ends (y - 1)
        else if y + 1 = a.top ∨ a.top ≤ y ∧ y ≤ a.bot then End.hard else a.ends y) =
        if b.top < y ∧ y < b.bot then b.ends (y - 1)
        else if y + 1 = b.top ∨ b.top ≤ y ∧ y ≤ b.bot then End.hard else b.ends y
    rw [← h9, ← h10]
    by_cases e1 : a.top < y ∧ y < a.bot
    · rw [ite_eq_left e1, ite_eq_left e1]; exact h24 (y - 1) (by omega)
    · rw [ite_eq_right e1, ite_eq_right e1]
      by_cases e2 : y + 1 = a.top ∨ a.top ≤ y ∧ y ≤ a.bot
      · rw [ite_eq_left e2, ite_eq_left e2]
      · rw [ite_eq_right e2, ite_eq_right e2]; exact h24 y hy
  · show
      (if a.top = 0 ∧ a.main.isNone = true then Ref.hardenNewest a.history else a.history) =
        if b.top = 0 ∧ b.main.isNone = true then Ref.hardenNewest b.history else b.history
    rw [← h9, ← hn, ← h27]

/-- SU's scrolls, one at a time, as the reference repeats them. -/
theorem repeat_scrollUp_ok {w : Vt} (hs : Shape w) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows)
    (hle : w.sb.data.size ≤ sbCap) (k : Nat) :
    Ref.Same (screenOf ((List.range k).foldl (fun v _ => v.scrollUp) w))
        (Nat.repeat Ref.Screen.scrollUp k (screenOf w)) ∧
      (List.range k).foldl (fun v _ => v.scrollUp) w =
        { w with
          grid := ((List.range k).foldl (fun v _ => v.scrollUp) w).grid,
          ends := ((List.range k).foldl (fun v _ => v.scrollUp) w).ends,
          sb := ((List.range k).foldl (fun v _ => v.scrollUp) w).sb } ∧
      Shape ((List.range k).foldl (fun v _ => v.scrollUp) w) ∧
      ((List.range k).foldl (fun v _ => v.scrollUp) w).sb.data.size ≤ sbCap := by
  induction k with
  | zero => exact ⟨same_refl _, rfl, hs, hle⟩
  | succ k ih =>
    obtain ⟨hS, e, hs', hle'⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun v _ => v.scrollUp) w = u at hS e hs' hle'
    have htb' : u.top ≤ u.bot := by
      rw [e]; exact htb
    have hb' : u.bot < u.rows := by
      rw [e]; exact hb
    exact
      ⟨same_trans (scrollUp_ok hs' htb' hb' hle') (same_scrollUp hS hb'), by
        rw [Vt.scrollUp, scrollUpIn_fields, e], shape_scrollUpIn hs' _ _ _,
        sbLe_scrollUpPush _ _ _ _ _ hle'⟩

/-- SD's scrolls, one at a time, as the reference repeats them. -/
theorem repeat_scrollDown_ok {w : Vt} (hs : Shape w) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows)
    (k : Nat) :
    Ref.Same (screenOf ((List.range k).foldl (fun v _ => v.scrollDown) w))
        (Nat.repeat Ref.Screen.scrollDown k (screenOf w)) ∧
      (List.range k).foldl (fun v _ => v.scrollDown) w =
        { w with
          grid := ((List.range k).foldl (fun v _ => v.scrollDown) w).grid,
          ends := ((List.range k).foldl (fun v _ => v.scrollDown) w).ends,
          sb := ((List.range k).foldl (fun v _ => v.scrollDown) w).sb } ∧
      Shape ((List.range k).foldl (fun v _ => v.scrollDown) w) := by
  induction k with
  | zero => exact ⟨same_refl _, rfl, hs⟩
  | succ k ih =>
    obtain ⟨hS, e, hs'⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun v _ => v.scrollDown) w = u at hS e hs'
    have htb' : u.top ≤ u.bot := by
      rw [e]; exact htb
    have hb' : u.bot < u.rows := by
      rw [e]; exact hb
    exact
      ⟨same_trans (scrollDown_ok hs' htb' hb') (same_scrollDown hS), by
        rw [Vt.scrollDown, scrollDownIn_fields, e], shape_scrollDownIn hs' _ _⟩

/-! ## Inserting and deleting characters -/

theorem cell_setRow {v : Vt} (hs : Shape v) (R : Row) (hR : Narrow R) (es : Array End) (x j : Nat)
    (hj : j < v.rows) :
    (Vt.getRow
            ({ v with
              grid := v.grid.setIfInBounds v.cursor.y R.mend, ends := es })
            j).getD
        x default =
      if j = v.cursor.y then R.getD x default else (v.getRow j).getD x default := by
  show ((v.grid.setIfInBounds v.cursor.y R.mend).getD j (blankRow v.cols v.pen)).getD x default = _
  rw [getD_setIfInBounds', mend_narrow hR]
  by_cases hjy : j = v.cursor.y
  · rw [ite_eq_left
        ⟨hjy, by
          rw [hs.size]; omega⟩,
      ite_eq_left hjy]
  · rw [ite_eq_right (fun h => hjy h.1), ite_eq_right hjy]; rfl

/-- A terminal read against a screen with its cells replaced, when its screen is that screen with
the terminal's own. -/
theorem same_on (B : Ref.Screen) (u : Vt) (c : Ref.Grid)
    (hf : screenOf u = { B with cell := gridOf u.grid u.cols u.pen })
    (hcell : ∀ y < B.rows, ∀ x < B.cols, (u.getRow y).getD x default = c x y) :
    Ref.Same (screenOf u) { B with cell := c } := by
  rw [hf]
  exact same_cells B (gridOf u.grid u.cols u.pen) c hcell

/-- A terminal read against a screen with its cells and row ends replaced, when its screen is
that screen with the terminal's own. -/
theorem same_on_ends (B : Ref.Screen) (u : Vt) (c : Ref.Grid) (e : Nat → End)
    (hf :
      screenOf u =
        { B with
          cell := gridOf u.grid u.cols u.pen, ends := fun y => endOf u.ends u.rows y })
    (hcell : ∀ y < B.rows, ∀ x < B.cols, (u.getRow y).getD x default = c x y)
    (hend : ∀ y < B.rows, u.rowEnd y = e y) :
    Ref.Same (screenOf u)
      { B with
        cell := c, ends := e } := by
  rw [hf]
  exact same_with B _ c _ e hcell hend

/-- A row that ends padded is above the last. -/
theorem lt_of_rowEnd_padded {v : Vt} {y : Nat} (h : v.rowEnd y = .padded) : y + 1 < v.rows := by
  by_cases hy : y + 1 < v.rows
  · exact hy
  · have he : v.rowEnd y = .hard := endOf_of_not_lt hy
    rw [he] at h
    cases h

/-- How the rows end after ICH: the cursor's row hard when every cell from the cursor is blank,
and soft when it ended with a pad. -/
theorem rowEnd_insertChars (w : Vt) (c j : Nat) :
    (w.insertChars c).rowEnd j =
      if j = w.cursor.y then
        if w.cols ≤ w.cursor.x + c then .hard
        else if w.rowEnd j = .padded then .soft else w.rowEnd j
      else w.rowEnd j := by
  show
    endOf
        (if w.cols ≤ w.cursor.x + min c (w.cols - w.cursor.x) then setEndAt w.ends w.cursor.y .hard
        else if w.rowEnd w.cursor.y = .padded then setEndAt w.ends w.cursor.y .soft else w.ends)
        w.rows j =
      _
  by_cases hj : j = w.cursor.y
  · rw [ite_eq_left hj]
    by_cases hc : w.cols ≤ w.cursor.x + c
    · rw [ite_eq_left (show w.cols ≤ w.cursor.x + min c (w.cols - w.cursor.x) by omega),
        ite_eq_left hc, endOf_setEndAt]
      by_cases hr : j + 1 < w.rows
      · rw [ite_eq_left ⟨hj, hr⟩]
      · rw [ite_eq_right (fun h => hr h.2)]; exact endOf_of_not_lt hr
    · rw [ite_eq_right (show ¬w.cols ≤ w.cursor.x + min c (w.cols - w.cursor.x) by omega),
        ite_eq_right hc]
      by_cases hp : w.rowEnd w.cursor.y = .padded
      · have hp' : w.rowEnd j = .padded := by
          rw [hj]; exact hp
        have hr : j + 1 < w.rows := lt_of_rowEnd_padded hp'
        rw [ite_eq_left hp, ite_eq_left hp', endOf_setEndAt, ite_eq_left ⟨hj, hr⟩]
      · have hp' : ¬w.rowEnd j = .padded := by
          rw [hj]; exact hp
        rw [ite_eq_right hp, ite_eq_right hp']; rfl
  · rw [ite_eq_right hj]
    split
    · rw [endOf_setEndAt, ite_eq_right (fun h => hj h.1)]; rfl
    · split
      · rw [endOf_setEndAt, ite_eq_right (fun h => hj h.1)]; rfl
      · rfl

/-- How the rows end after DCH: the cursor's row hard. -/
theorem rowEnd_deleteChars (w : Vt) (c j : Nat) :
    (w.deleteChars c).rowEnd j = if j = w.cursor.y then .hard else w.rowEnd j := by
  show endOf (setEndAt w.ends w.cursor.y .hard) w.rows j = _
  rw [endOf_setEndAt]
  by_cases hj : j = w.cursor.y
  · by_cases hr : j + 1 < w.rows
    · rw [ite_eq_left ⟨hj, hr⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hr h.2), ite_eq_left hj]; exact endOf_of_not_lt hr
  · rw [ite_eq_right (fun h => hj h.1), ite_eq_right hj]; rfl

theorem insertChars_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.insertChars (Ref.count n)).clearPending)
      (Ref.Seq.act (screenOf w) (.ich n)) := by
  have hs := h.shape
  have hx := h.curX
  have hy := h.curY
  have hp := count_pos n
  simp only [Ref.Seq.act]
  refine
    same_on_ends { screenOf w with pending := false } _ _ _ rfl (fun j hj x' hx' => ?_) fun j _ =>
      ?ends
  case ends => exact (rowEnd_insertChars w (Ref.count n) j).trans rfl
  change ((w.insertChars (Ref.count n)).getRow j).getD x' default = _
  unfold Vt.insertChars
  change j < w.rows at hj
  change x' < w.cols at hx'
  rw [cell_setRow hs _
      (narrow_foldl_set (hs.narrow _) _ _ _
        (fun i => by
          split; exact hs.narrow _ _; rfl))
      _ x' j hj]
  rw [foldl_set_bwd (w.getRow w.cursor.y) (w.cols - 1) (w.cols - w.cursor.x) (by omega)
      (fun i =>
        if i ≥ w.cursor.x + min (Ref.count n) (w.cols - w.cursor.x) then
          (w.getRow w.cursor.y).getD (i - min (Ref.count n) (w.cols - w.cursor.x)) default
        else Cell.erased w.pen),
    hs.rowSize _ hy]
  by_cases hjy : j = w.cursor.y
  · subst hjy
    repeat' split
    all_goals
      first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
  · rw [ite_eq_right hjy, ite_eq_right (fun h => hjy h.1)]; rfl

theorem deleteChars_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.deleteChars (Ref.count n)).clearPending)
      (Ref.Seq.act (screenOf w) (.dch n)) := by
  have hs := h.shape
  have hx := h.curX
  have hy := h.curY
  have hp := count_pos n
  simp only [Ref.Seq.act]
  refine
    same_on_ends { screenOf w with pending := false } _ _ _ rfl (fun j hj x' hx' => ?_) fun j _ =>
      ?ends
  case ends => exact (rowEnd_deleteChars w (Ref.count n) j).trans rfl
  change ((w.deleteChars (Ref.count n)).getRow j).getD x' default = _
  unfold Vt.deleteChars
  change j < w.rows at hj
  change x' < w.cols at hx'
  rw [cell_setRow hs _
      (narrow_foldl_set (hs.narrow _) _ _ _
        (fun i => by
          split; exact hs.narrow _ _; rfl))
      _ x' j hj]
  rw [foldl_set_fwd (w.getRow w.cursor.y) w.cursor.x (w.cols - w.cursor.x)
      (fun i =>
        if w.cursor.x + i + min (Ref.count n) (w.cols - w.cursor.x) < w.cols then
          (w.getRow w.cursor.y).getD (w.cursor.x + i + min (Ref.count n) (w.cols - w.cursor.x))
            default
        else Cell.erased w.pen),
    hs.rowSize _ hy]
  by_cases hjy : j = w.cursor.y
  · subst hjy
    repeat' split
    all_goals
      first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
  · rw [ite_eq_right hjy, ite_eq_right (fun h => hjy h.1)]; rfl

/-! ## Printing -/

theorem Facts.cr {w : Vt} (h : Facts w) : Facts w.carriageReturn :=
  { h with
    curX := h.colsPos, pendX := fun hp => absurd hp (by simp [Vt.carriageReturn]),
    originIn := h.originIn, curY := h.curY }

theorem shape_lineFeed {w : Vt} (hs : Shape w) : Shape w.lineFeed := by
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact shape_scrollUpIn (hs.cursor _) _ _ _
  · split
    · exact hs.cursor _
    · exact hs.cursor _

theorem lineFeed_frame (w : Vt) :
    w.lineFeed.cols = w.cols ∧
      w.lineFeed.rows = w.rows ∧ w.lineFeed.pen = w.pen ∧ w.lineFeed.modes = w.modes := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · rw [scrollUpIn_fields]; exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem lineFeed_cursor {w : Vt} (h : Facts w) : w.lineFeed.cursor.y < w.rows := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · rw [scrollUpIn_fields]; exact h.curY
  · split
    · dsimp only; omega
    · exact h.curY

theorem lineFeed_x (w : Vt) : w.lineFeed.cursor.x = w.cursor.x := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · rw [scrollUpIn_fields]
  · split <;> rfl

theorem lineFeed_pending (w : Vt) : w.lineFeed.cursor.pending = false := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · rw [scrollUpIn_fields]
  · split <;> rfl

theorem lineFeed_origin {w : Vt} (h : Facts w) (ho : w.modes.origin = true) :
    w.top ≤ w.lineFeed.cursor.y ∧ w.lineFeed.cursor.y ≤ w.bot := by
  obtain ⟨o1, o2⟩ := h.originIn ho
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  by_cases hy : w.cursor.y = w.bot
  · rw [ite_eq_left (by simpa using hy)]
    rw [scrollUpIn_fields]
    exact ⟨o1, o2⟩
  · rw [ite_eq_right (by simpa using hy)]
    split
    · show w.top ≤ w.cursor.y + 1 ∧ w.cursor.y + 1 ≤ w.bot
      exact ⟨by omega, by omega⟩
    · exact ⟨o1, o2⟩

theorem lineFeed_sbLe {w : Vt} (h : w.sb.data.size ≤ sbCap) : w.lineFeed.sb.data.size ≤ sbCap := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp Vt.scrollUpIn
  dsimp only
  split
  · exact sbLe_scrollUpPush _ _ _ _ _ h
  · split
    · exact h
    · exact h

theorem Facts.lineFeed {w : Vt} (h : Facts w) : Facts w.lineFeed := by
  have hs := shape_lineFeed h.shape
  have hy := lineFeed_cursor h
  have hx := lineFeed_x w
  have hp := lineFeed_pending w
  have ho := lineFeed_origin h
  have hl := lineFeed_sbLe h.sbLe
  have := h.curX
  rw [frame_lineFeed] at hs ⊢
  exact
    { h with
      curX :=
        (by
          show w.lineFeed.cursor.x < w.cols; omega)
      curY := hy
      originIn := ho
      pendX := fun hq => absurd (hp.symm.trans hq) (by decide)
      gridSize := hs.size
      rowSize := hs.rowSize
      narrow := fun y x => hs.narrow y x
      sbLe := hl }

theorem Facts.clearPending {w : Vt} (h : Facts w) : Facts w.clearPending :=
  { h with pendX := fun hp => absurd hp (by simp [Vt.clearPending]) }

theorem Facts.setEnd {u : Vt} (h : Facts u) (y : Nat) (e : End) : Facts (u.setEnd y e) := { h with }

theorem Facts.scrollUpPush {u : Vt} (h : Facts u) (top bot : Nat) (e : End) :
    Facts (u.scrollUpPush top bot true e) :=
  have hs := shape_scrollUpPush h.shape top bot true e
  { h with
    gridSize := hs.size, rowSize := hs.rowSize, narrow := fun y x => hs.narrow y x,
    sbLe := sbLe_scrollUpPush u top bot true e h.sbLe }

theorem Facts.wrapEnding {w : Vt} (h : Facts w) (e : End) : Facts (w.wrapEnding e) := by
  unfold Vt.wrapEnding
  split
  · split
    · exact h.cr.lineFeed.setEnd _ _
    · exact h.cr.scrollUpPush _ _ _
  · split
    · exact h.cr.lineFeed.setEnd _ _
    · exact h.cr.lineFeed

theorem screen_lineFeed_pending (s : Ref.Screen) : s.lineFeed.pending = false := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split
    · rfl
    · rfl

/-- A wrap leaves no wrap pending. -/
theorem wrapEnding_pending (s : Ref.Screen) (e : End) : (s.wrapEnding e).pending = false := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · exact screen_lineFeed_pending s.cr
    · exact screen_lineFeed_pending _
  · split
    · exact screen_lineFeed_pending s.cr
    · exact screen_lineFeed_pending s.cr

/-- **A wrap as the reference wraps**: CR and LF, the row the cursor leaves ending `e`, or, in a
region of one row, the row the scroll pushes. -/
theorem wrapEnding_ok {w : Vt} (h : Facts w) (e : End) :
    Ref.Same (screenOf (w.wrapEnding e)) ((screenOf w).wrapEnding e) := by
  have hc := h.cr
  have hl : Ref.Same (screenOf w.carriageReturn.lineFeed) (screenOf w).cr.lineFeed := lineFeed_ok hc
  have hrows : w.carriageReturn.lineFeed.rows = w.rows := (lineFeed_frame _).2.1
  have hb := h.botLt
  have htb := h.topLe
  unfold Vt.wrapEnding Ref.Screen.wrapEnding
  by_cases hy : w.cursor.y = w.bot
  · rw [ite_eq_left (show (w.cursor.y == w.bot) = true by simp [hy]),
      ite_eq_left (show (screenOf w).y = (screenOf w).bot from hy)]
    by_cases ht : w.top < w.bot
    · rw [ite_eq_left ht, ite_eq_left (show (screenOf w).top < (screenOf w).bot from ht),
        setEnd_ok w.carriageReturn.lineFeed (w.bot - 1) e (by omega)]
      exact same_setEnd hl (w.bot - 1) e
    · rw [ite_eq_right ht, ite_eq_right (show ¬(screenOf w).top < (screenOf w).bot from ht)]
      have hyt : w.cursor.y = w.top := by omega
      have he :
        ((screenOf w).setEnd (screenOf w).y e).cr.lineFeed =
          ((screenOf w.carriageReturn).setEnd w.carriageReturn.top e).scrollUp := by
        unfold Ref.Screen.lineFeed
        rw [ite_eq_left
            (show
              ((screenOf w).setEnd (screenOf w).y e).cr.y =
                ((screenOf w).setEnd (screenOf w).y e).cr.bot
              from hy)]
        show
          { ((screenOf w.carriageReturn).setEnd w.cursor.y e).scrollUp with pending := false } = _
        rw [hyt]; rfl
      rw [he]
      exact scrollUpPush_ok hc.shape hc.topLe hc.botLt hc.sbLe e
  · rw [ite_eq_right (show ¬(w.cursor.y == w.bot) = true by simp [hy]),
      ite_eq_right (show ¬(screenOf w).y = (screenOf w).bot from hy)]
    by_cases hr : w.cursor.y + 1 < w.rows
    · rw [ite_eq_left hr, ite_eq_left (show (screenOf w).y + 1 < (screenOf w).rows from hr),
        setEnd_ok w.carriageReturn.lineFeed w.cursor.y e (by omega)]
      exact same_setEnd hl w.cursor.y e
    · rw [ite_eq_right hr, ite_eq_right (show ¬(screenOf w).y + 1 < (screenOf w).rows from hr)]
      exact hl

/-- Two screens that are the same wrap alike. -/
theorem same_wrapEnding {a b : Ref.Screen} (h : Ref.Same a b) (hb : a.bot < a.rows) (e : End) :
    Ref.Same (a.wrapEnding e) (b.wrapEnding e) := by
  obtain ⟨h1, h2, -, -, h5, -, -, -, h9, h10, -⟩ := id h
  have hl : Ref.Same a.cr.lineFeed b.cr.lineFeed := same_lineFeed (same_cr h) hb
  unfold Ref.Screen.wrapEnding
  by_cases hy : a.y = a.bot
  · rw [ite_eq_left hy,
      ite_eq_left
        (show b.y = b.bot by
          rw [← h5, ← h10]; exact hy)]
    by_cases ht : a.top < a.bot
    · rw [ite_eq_left ht,
        ite_eq_left
          (show b.top < b.bot by
            rw [← h9, ← h10]; exact ht),
        ← h10]
      exact same_setEnd hl _ _
    · rw [ite_eq_right ht,
        ite_eq_right
          (show ¬b.top < b.bot by
            rw [← h9, ← h10]; exact ht),
        ← h5]
      exact same_lineFeed (same_cr (same_setEnd h _ _)) hb
  · rw [ite_eq_right hy,
      ite_eq_right
        (show ¬b.y = b.bot by
          rw [← h5, ← h10]; exact hy)]
    by_cases hr : a.y + 1 < a.rows
    · rw [ite_eq_left hr,
        ite_eq_left
          (show b.y + 1 < b.rows by
            rw [← h5, ← h2]; exact hr),
        ← h5]
      exact same_setEnd hl _ _
    · rw [ite_eq_right hr,
        ite_eq_right
          (show ¬b.y + 1 < b.rows by
            rw [← h5, ← h2]; exact hr)]
      exact hl

/-- A put and its mend write only the grid. -/
theorem frame_put (v : Vt) (x y : Nat) (c : Cell) :
    (v.putCell x y c).mendRow x y =
      { v with grid := (v.grid.modify y (·.setIfInBounds x c)).modify y (·.mendNear x) } := rfl

theorem getRow_withGrid (v : Vt) (g : Array Row) (j : Nat) :
    Vt.getRow { v with grid := g } j = g.getD j (blankRow v.cols v.pen) := rfl

theorem shape_put {v : Vt} (hs : Shape v) (hy : v.cursor.y < v.rows) (c : Cell) (hc : c.width = 1) :
    Shape ((v.putCell v.cursor.x v.cursor.y c).mendRow v.cursor.x v.cursor.y) := by
  have hsz := hs.size
  have e :
    ∀ j,
      ((v.grid.modify v.cursor.y (·.setIfInBounds v.cursor.x c)).modify v.cursor.y
              (·.mendNear v.cursor.x)).getD
          j (blankRow v.cols v.pen) =
        if j = v.cursor.y then (v.getRow v.cursor.y).setIfInBounds v.cursor.x c
        else v.getRow j := by
    intro j
    simp only [getD_modify', Array.size_modify]
    by_cases hjy : j = v.cursor.y
    · subst hjy
      rw [ite_eq_left
          (by
            simp; omega),
        ite_eq_left
          (by
            simp; omega),
        show (v.grid.getD v.cursor.y (blankRow v.cols v.pen)) = v.getRow v.cursor.y from rfl,
        mendNear_narrow (narrow_set (hs.narrow v.cursor.y) v.cursor.x hc) v.cursor.x,
        ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hjy h.1), ite_eq_right (fun h => hjy h.1), ite_eq_right hjy]; rfl
  rw [frame_put]
  refine ⟨by simp [hsz], fun j hj => ?_, fun j => ?_⟩
  · rw [getRow_withGrid, e j]
    split
    · rw [Array.size_setIfInBounds]; exact hs.rowSize _ hy
    · exact hs.rowSize j hj
  · rw [getRow_withGrid, e j]
    split
    · exact narrow_set (hs.narrow _) _ hc
    · exact hs.narrow j

theorem Facts.put {u : Vt} (h : Facts u) (d : Char) :
    Facts
      ((u.putCell u.cursor.x u.cursor.y
            { base := d, marks := [], width := 1, pen := u.pen }).mendRow
        u.cursor.x u.cursor.y) := by
  have hs := shape_put h.shape h.curY { base := d, marks := [], width := 1, pen := u.pen } rfl
  exact
    { h with
      gridSize := hs.size, rowSize := hs.rowSize, narrow := fun y x => hs.narrow y x }

theorem Facts.advance {u : Vt} (h : Facts u) : Facts (u.printAdvance 1) := by
  have := h.curX
  have := h.colsPos
  unfold Vt.printAdvance
  dsimp only
  split
  · exact
      { h with
        curX :=
          (by
            show u.cols - 1 < u.cols; omega)
        pendX := fun _ =>
          (by
            show u.cols - 1 + 1 = u.cols; omega) }
  · exact
      { h with
        curX :=
          (by
            show u.cursor.x + 1 < u.cols; omega)
        pendX := fun hq => absurd hq (by simp) }

theorem Facts.withLast {w : Vt} (h : Facts w) (l : Option Char) : Facts { w with last := l } :=
  { h with }

theorem printWideWrap_one (v : Vt) : v.printWideWrap 1 = v := by
  unfold Vt.printWideWrap; simp

theorem printShift_off {v : Vt} (hi : v.modes.insert = false) (w : Nat) : v.printShift w = v := by
  unfold Vt.printShift; rw [ite_eq_right (by simp [hi])]

theorem printWrap_modes (v : Vt) : v.printWrap.modes = v.modes :=
  congrArg OffScreen.modes (off_printWrap v)

theorem cell_put_at {v : Vt} (hs : Shape v) (c : Cell) (hc : c.width = 1) (cx x' j : Nat)
    (hj : j < v.rows) :
    (((v.putCell cx v.cursor.y c).mendRow cx v.cursor.y).getRow j).getD x' default =
      if x' = cx ∧ j = v.cursor.y ∧ cx < v.cols ∧ v.cursor.y < v.rows then c
      else (v.getRow j).getD x' default := by
  show
    ((((v.grid.modify v.cursor.y (·.setIfInBounds cx c)).modify v.cursor.y (·.mendNear cx))).getD j
            (blankRow v.cols v.pen)).getD
        x' default =
      _
  simp only [getD_modify', Array.size_modify]
  have hsz := hs.size
  by_cases hjy : j = v.cursor.y
  · subst hjy
    rw [ite_eq_left
        (by
          simp; omega),
      ite_eq_left
        (by
          simp; omega),
      show (v.grid.getD v.cursor.y (blankRow v.cols v.pen)) = v.getRow v.cursor.y from rfl,
      mendNear_narrow (narrow_set (hs.narrow _) _ hc), getD_setIfInBounds', hs.rowSize _ hj]
    by_cases hx : x' = cx ∧ cx < v.cols
    · rw [ite_eq_left hx, ite_eq_left ⟨hx.1, rfl, hx.2, hj⟩]
    · rw [ite_eq_right hx, ite_eq_right (by omega)]
  · rw [ite_eq_right (fun h => hjy h.1), ite_eq_right (fun h => hjy h.1), ite_eq_right (by omega)]
    rfl

theorem cell_put {v : Vt} (hs : Shape v) (c : Cell) (hc : c.width = 1) (x' j : Nat)
    (hj : j < v.rows) :
    (((v.putCell v.cursor.x v.cursor.y c).mendRow v.cursor.x v.cursor.y).getRow j).getD x' default =
      if x' = v.cursor.x ∧ j = v.cursor.y ∧ v.cursor.x < v.cols ∧ v.cursor.y < v.rows then c
      else (v.getRow j).getD x' default := cell_put_at hs c hc v.cursor.x x' j hj

/-- The put of a narrow character at the cursor, and REP's character, as the reference puts them. -/
theorem put_ok {u : Vt} (hs : Shape u) (hx : u.cursor.x < u.cols) (hy : u.cursor.y < u.rows)
    (d c : Char) {R : Ref.Screen} (hR : Ref.Same (screenOf u) R) :
    Ref.Same
      (screenOf
        {
          (u.putCell u.cursor.x u.cursor.y
                { base := d, marks := [], width := 1, pen := u.pen }).mendRow
            u.cursor.x u.cursor.y with
          last := some c })
      { R.put R.x R.y { base := d, pen := R.pen } with last := some c } := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, h18, h19, h20⟩ := hR
  dsimp only at h4 h5 h7
  refine
    ⟨h1, h2, fun j hj x' hx' => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl,
      h18, h19, h20⟩
  show
    (((u.putCell u.cursor.x u.cursor.y { base := d, marks := [], width := 1, pen := u.pen }).mendRow
                u.cursor.x u.cursor.y).getRow
            j).getD
        x' default =
      if x' = R.x ∧ j = R.y then ({ base := d, pen := R.pen } : Cell) else R.cell x' j
  rw [cell_put hs _ rfl x' j hj, ← h4, ← h5, ← h7]
  by_cases hc : x' = u.cursor.x ∧ j = u.cursor.y
  · rw [ite_eq_left ⟨hc.1, hc.2, hx, hy⟩, ite_eq_left hc]
  · rw [ite_eq_right (by omega), ite_eq_right hc]; exact h3 j hj x' hx'

/-- How a narrow character's print ends the cursor's row when insert mode is off: soft when it
ended with a pad and the print covers its last column. -/
theorem printEnds_one (u : Vt) (hi : u.modes.insert = false) :
    u.printEnds 1 =
      if u.cols ≤ u.cursor.x + 1 ∧ u.rowEnd u.cursor.y = .padded then
        { u with ends := setEndAt u.ends u.cursor.y .soft }
      else u := by
  unfold Vt.printEnds
  rw [hi]
  by_cases hm : u.cols ≤ u.cursor.x + 1 ∧ u.rowEnd u.cursor.y = .padded
  · rw [ite_eq_left hm, ite_eq_left (by simp [hm.1, hm.2])]
  · rw [ite_eq_right hm, ite_eq_right (by simpa using hm)]

/-- The advance by one column: how the row ends, then the cursor. -/
theorem printAdvance_one (u : Vt) :
    u.printAdvance 1 =
      if (u.printEnds 1).cols ≤ (u.printEnds 1).cursor.x + 1 then
        { u.printEnds 1 with
          cursor := { (u.printEnds 1).cursor with x := (u.printEnds 1).cols - 1, pending := true } }
      else
        { u.printEnds 1 with
          cursor :=
            { (u.printEnds 1).cursor with x := (u.printEnds 1).cursor.x + 1, pending := false } } :=
  rfl

/-- The advance keeps REP's character. -/
theorem printAdvance_last (v : Vt) (w : Nat) (l : Option Char) :
    { v.printAdvance w with last := l } = Vt.printAdvance { v with last := l } w := by
  unfold Vt.printAdvance
  dsimp only
  by_cases hm : v.cursor.x + w ≥ v.cols
  · rw [ite_eq_left hm, ite_eq_left hm]; rfl
  · rw [ite_eq_right hm, ite_eq_right hm]; rfl

/-- Two screens that are the same advance the cursor alike, holding at the last column with a wrap
pending. -/
theorem same_advance {T : Vt} {S : Ref.Screen} (hT : Ref.Same (screenOf T) S)
    (hp : S.pending = false) :
    Ref.Same
      (screenOf
        (if T.cols ≤ T.cursor.x + 1 then
          { T with cursor := { T.cursor with x := T.cols - 1, pending := true } }
        else { T with cursor := { T.cursor with x := T.cursor.x + 1, pending := false } }))
      (if S.cols ≤ S.x + 1 then
        { S with
          x := S.cols - 1, pending := true }
      else { S with x := S.x + 1 }) := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hT
  dsimp only at h1 h4
  have hm2 : (T.cols ≤ T.cursor.x + 1) = (S.cols ≤ S.x + 1) := by rw [← h1, ← h4]
  by_cases hm : T.cols ≤ T.cursor.x + 1
  · rw [ite_eq_left hm, ite_eq_left (hm2 ▸ hm)]
    exact
      ⟨h1, h2, h3,
        (by
          show T.cols - 1 = S.cols - 1; rw [h1]),
        h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · rw [ite_eq_right hm, ite_eq_right (hm2 ▸ hm)]
    exact
      ⟨h1, h2, h3,
        (by
          show T.cursor.x + 1 = S.x + 1; rw [h4]),
        h5, hp.symm, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- **The advance after a put, as the reference makes it**, insert mode off: a row that ends with a
pad ends soft once the print covers its last column, and the cursor advances. -/
theorem advance_ok {u : Vt} (hi : u.modes.insert = false) (hy : u.cursor.y < u.rows)
    {S : Ref.Screen} (hS : Ref.Same (screenOf u) S) (hp : S.pending = false) :
    Ref.Same (screenOf (u.printAdvance 1))
      (let s := if S.cols ≤ S.x + 1 ∧ S.ends S.y = .padded then S.setEnd S.y .soft else S
       if s.cols ≤ s.x + 1 then
        { s with
          x := s.cols - 1, pending := true }
      else { s with x := s.x + 1 }) := by
  obtain
    ⟨h1, -, -, h4, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24, -⟩ := id hS
  dsimp only at h1 h4 h5 h24
  have he : u.rowEnd u.cursor.y = S.ends S.y := by
    rw [← h5]; exact h24 _ hy
  have hc :
      (u.cols ≤ u.cursor.x + 1 ∧ u.rowEnd u.cursor.y = .padded) ↔
        (S.cols ≤ S.x + 1 ∧ S.ends S.y = .padded) := by
    rw [he, ← h1, ← h4]
  rw [printAdvance_one, printEnds_one u hi]
  by_cases hP : u.cols ≤ u.cursor.x + 1 ∧ u.rowEnd u.cursor.y = .padded
  · rw [ite_eq_left hP, ite_eq_left (hc.1 hP)]
    have hr : u.cursor.y + 1 < u.rows := lt_of_rowEnd_padded hP.2
    have hT : Ref.Same (screenOf (u.setEnd u.cursor.y .soft)) (S.setEnd S.y .soft) := by
      rw [setEnd_ok u _ _ hr, ← h5]
      exact same_setEnd hS _ _
    exact same_advance hT hp
  · rw [ite_eq_right hP, ite_eq_right (fun h => hP (hc.2 h))]
    exact same_advance hS hp

/-- A put, then the pad's end and the advance, as the reference prints a narrow character. -/
theorem putAdvance_ok {u : Vt} (hs : Shape u) (hx : u.cursor.x < u.cols) (hy : u.cursor.y < u.rows)
    (hi : u.modes.insert = false) (d c : Char) {R : Ref.Screen} (hR : Ref.Same (screenOf u) R)
    (hp : R.pending = false) :
    Ref.Same
      (screenOf
        {
          ((u.putCell u.cursor.x u.cursor.y
                    { base := d, marks := [], width := 1, pen := u.pen }).mendRow
                u.cursor.x u.cursor.y).printAdvance
            1 with
          last := some c })
      (let s : Ref.Screen := { R.put R.x R.y { base := d, pen := R.pen } with last := some c }
       let s := if s.cols ≤ s.x + 1 ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s
       if s.cols ≤ s.x + 1 then
        { s with
          x := s.cols - 1, pending := true }
      else { s with x := s.x + 1 }) := by
  rw [printAdvance_last]
  refine advance_ok ?_ ?_ (put_ok hs hx hy d c hR) hp
  · exact hi
  · exact hy

/-- On a terminal of narrow cells a mark attaches to the cell before the cursor, or the cursor's
own with a wrap pending: there is no wide character's shadow to step over. -/
theorem printMark_narrow {w : Vt} (h : Facts w) (c : Char) :
    w.printMark c =
      if
          (w.getCell (if w.cursor.pending then w.cursor.x else w.cursor.x - 1)
                w.cursor.y).marks.length ≥
            8 then
        w
      else
        (w.putCell (if w.cursor.pending then w.cursor.x else w.cursor.x - 1) w.cursor.y
              { w.getCell (if w.cursor.pending then w.cursor.x else w.cursor.x - 1) w.cursor.y with
                marks :=
                  (w.getCell (if w.cursor.pending then w.cursor.x else w.cursor.x - 1)
                        w.cursor.y).marks ++
                    [c] }).mendRow
          (if w.cursor.pending then w.cursor.x else w.cursor.x - 1) w.cursor.y := by
  have hw :
    (w.getCell (if w.cursor.pending then w.cursor.x else w.cursor.x - 1) w.cursor.y).width = 1 :=
    h.narrow _ _
  unfold Vt.printMark
  simp only [hw, show (1 == 0) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- **A mark the emulator attaches is the one the reference attaches**, on a terminal of narrow
cells. -/
theorem printMark_ok {w : Vt} (h : Facts w) (c : Char) {R : Ref.Screen}
    (hR : Ref.Same (screenOf w) R) : Ref.Same (screenOf (w.printMark c)) (R.attach c) := by
  rw [printMark_narrow h c]
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ :=
    id hR
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  unfold Ref.Screen.attach
  dsimp only
  have hx :
    (if R.pending = true then R.x else R.x - 1) =
      (if w.cursor.pending = true then w.cursor.x else w.cursor.x - 1) := by
    rw [← h4, ← h6]
  rw [hx]
  have hXlt : (if w.cursor.pending = true then w.cursor.x else w.cursor.x - 1) < w.cols := by
    have := h.curX
    split <;> omega
  generalize (if w.cursor.pending = true then w.cursor.x else w.cursor.x - 1) = X at hXlt ⊢
  have hcell : R.cell X R.y = w.getCell X w.cursor.y := by
    rw [← h5]; exact (h3 w.cursor.y h.curY X hXlt).symm
  rw [hcell]
  by_cases hm : 8 ≤ (w.getCell X w.cursor.y).marks.length
  · rw [ite_eq_left hm, ite_eq_left hm]; exact hR
  · rw [ite_eq_right hm, ite_eq_right hm]
    have hcw :
      ({ w.getCell X w.cursor.y with marks := (w.getCell X w.cursor.y).marks ++ [c] } :
            Cell).width =
        1 :=
      h.narrow _ _
    refine
      ⟨h1, h2, fun j hj x' hx' => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
        h17, h18, h19, h20⟩
    show (((w.putCell X w.cursor.y _).mendRow X w.cursor.y).getRow j).getD x' default = _
    rw [cell_put_at h.shape _ hcw X x' j hj]
    dsimp only [Ref.Screen.put]
    by_cases hc : x' = X ∧ j = w.cursor.y
    · rw [ite_eq_left ⟨hc.1, hc.2, hXlt, h.curY⟩, ite_eq_left ⟨hc.1, by rw [hc.2, h5]⟩]
    · rw [ite_eq_right (by omega),
        ite_eq_right
          (by
            rw [← h5]; exact hc)]
      exact h3 j hj x' hx'

theorem printableChar_of (d : Char) (h : Render.Printable d) : printableChar d = d := by
  unfold printableChar Render.scrub
  rw [ite_eq_left h]

/-- A printable character one column wide is one REP may repeat. -/
theorem repeatable_one {c : Char} (hc : Render.Printable c) (hw : Ref.width c = 1) :
    Vt.repeatable c = true := (repeatable_iff c).mpr
    ⟨hc, by
      unfold charWidth; omega⟩

theorem printChar_charset (w : Vt) (c : Char) (hc : Render.Printable c) :
    w.printChar c =
      if (w.shiftOut && w.g1Line) || (!w.shiftOut && w.g0Line) then Ref.decGraphic c else c := by
  unfold Vt.printChar
  by_cases hs : ((w.shiftOut && w.g1Line) || (!w.shiftOut && w.g0Line)) = true
  · rw [ite_eq_left hs]
    exact printableChar_of _ (decGraphic_ok c hc)
  · rw [ite_eq_right hs]; exact printableChar_of c hc

/-- A printable character of one column takes one in either character set. -/
theorem printChar_width (w : Vt) (c : Char) (hc : Render.Printable c) (hw : Ref.width c = 1) :
    charWidth (w.printChar c) = 1 := by
  rw [printChar_charset w c hc]
  split
  · rw [charWidth_decGraphic]; exact hw
  · exact hw

/-- Whether a character lies in the intervals of a table is kept by a table whose intervals hold
each of its. -/
theorem inRanges_mono {t u : List (Nat × Nat)} (htu : ∀ p ∈ t, ∃ q ∈ u, q.1 ≤ p.1 ∧ p.2 ≤ q.2)
    {n : Nat} (h : Ref.inRanges t n = true) : Ref.inRanges u n = true := by
  unfold Ref.inRanges at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨p, hp, hn⟩ := h
  obtain ⟨q, hq, h1, h2⟩ := htu p hp
  refine ⟨q, hq, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn ⊢
  omega

/-- A format character lies above U+0890. -/
theorem format_ge {c : Char} (h : Ref.Format c) : 0x890 ≤ c.toNat := by
  unfold Ref.Format Ref.inRanges at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hc⟩ := h
  have hlo : ∀ q ∈ Ref.formatting, 0x890 ≤ q.1 := by decide
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have := hlo p hp
  omega

/-- A format character is printable. -/
theorem format_printable {c : Char} (h : Ref.Format c) : Render.Printable c := by
  have := format_ge h
  exact ⟨by omega, by omega, by omega⟩

/-- A format character takes no column. -/
theorem format_width {c : Char} (h : Ref.Format c) : Ref.width c = 0 := by
  have hge := format_ge h
  have hz : Ref.inRanges Ref.zeroWidth c.toNat = true := inRanges_mono (by decide +kernel) h
  unfold Ref.width
  rw [ite_eq_right (by omega), ite_eq_left hz]

/-- A character above ASCII is drawn as itself in either character set. -/
theorem printChar_high (w : Vt) (c : Char) (hc : Render.Printable c) (h : 0x7F ≤ c.toNat) :
    w.printChar c = c := by
  rw [printChar_charset w c hc, decGraphic_high c h]
  split <;> rfl

/-- A format character marks the cell before the cursor and leaves REP nothing to repeat. -/
theorem print_format {u : Vt} {c : Char} (h : Ref.Format c) :
    u.print c = { u.printMark c with last := none } := by
  have hp := format_printable h
  unfold Vt.print
  dsimp only
  rw [printChar_high u c hp
      (by
        have := format_ge h; omega),
    show charWidth c = 0 from format_width h]
  rw [ite_eq_left (by rfl), ite_eq_left (show isFormatter c.toNat = true from h)]

theorem print_ok {w : Vt} (h : Facts w) (c : Char) (hc : Render.Printable c) (hw : Ref.width c = 1)
    {R : Ref.Screen} (hR : Ref.Same (screenOf w) R) :
    Ref.Same (screenOf (w.print c)) (R.print c) := by
  obtain ⟨-, -, -, -, -, e6, -, e8, -, -, -, -, -, -, -, -, -, e18, e19, e20, -⟩ := id hR
  replace e6 : w.cursor.pending = R.pending := e6
  replace e8 : w.modes = R.modes := e8
  replace e18 : w.g0Line = R.g0 := e18
  replace e19 : w.g1Line = R.g1 := e19
  replace e20 : w.shiftOut = R.so := e20
  have hd : w.printChar c = if (R.so && R.g1) || (!R.so && R.g0) then Ref.decGraphic c else c := by
    rw [printChar_charset w c hc, e18, e19, e20]
  unfold Vt.print
  dsimp only
  rw [printChar_width w c hc hw]
  simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [printableChar_of c hc, ite_eq_left (repeatable_one hc hw), printWideWrap_one,
    printShift_off (v := w.printWrap)
      (by
        rw [printWrap_modes]; exact h.insertOff)]
  unfold Vt.printPut
  simp only [show (1 == 2) = false from rfl, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  rw [hd]
  unfold Ref.Screen.print
  dsimp only
  unfold Vt.printWrap
  by_cases hp : w.cursor.pending = true ∧ w.modes.wrap = true
  · rw [ite_eq_left (by simp [hp]),
      ite_eq_left
        (show R.pending = true ∧ R.modes.wrap = true by
          rw [← e6, ← e8]; exact hp)]
    have hu := h.wrapEnding .soft
    exact
      putAdvance_ok hu.shape hu.curX hu.curY hu.insertOff _ c
        (same_trans (wrapEnding_ok h .soft) (same_wrapEnding hR h.botLt .soft))
        (wrapEnding_pending R .soft)
  · rw [ite_eq_right (by simpa using hp),
      ite_eq_right
        (show ¬(R.pending = true ∧ R.modes.wrap = true) by
          rw [← e6, ← e8]; exact hp)]
    exact
      putAdvance_ok (h.shape.cursor { w.cursor with pending := false }) h.curX h.curY h.insertOff _
        c (same_pending hR false) rfl

theorem Facts.print {w : Vt} (h : Facts w) (c : Char) (hc : Render.Printable c)
    (hw : Ref.width c = 1) : Facts (w.print c) := by
  have hu : Facts w.printWrap := by
    unfold Vt.printWrap
    split
    · exact h.wrapEnding .soft
    · exact h.clearPending
  unfold Vt.print
  dsimp only
  rw [printChar_width w c hc hw]
  simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [printableChar_of c hc, ite_eq_left (repeatable_one hc hw), printWideWrap_one,
    printShift_off (v := w.printWrap)
      (by
        rw [printWrap_modes]; exact h.insertOff)]
  unfold Vt.printPut
  simp only [show (1 == 2) = false from rfl, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  exact ((hu.put _).advance).withLast (some c)

theorem repeat_succ {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := rfl

/-- Printing a character again and again, as REP does. -/
theorem repeat_ok {w : Vt} (h : Facts w) (c : Char) (hc : Render.Printable c) (hw : Ref.width c = 1)
    {R : Ref.Screen} (hR : Ref.Same (screenOf w) R) (k : Nat) :
    Facts (Nat.repeat (fun t : Vt => t.print c) k w) ∧
      Ref.Same (screenOf (Nat.repeat (fun t : Vt => t.print c) k w))
        (Nat.repeat (fun t : Ref.Screen => t.print c) k R) := by
  induction k with
  | zero => exact ⟨h, hR⟩
  | succ k ih =>
    obtain ⟨hf, hs⟩ := ih
    rw [repeat_succ, repeat_succ]
    exact ⟨hf.print c hc hw, print_ok hf c hc hw hs⟩

theorem act_rep_none (s : Ref.Screen) (n : Nat) (h : s.last = none) :
    Ref.Seq.act s (.rep n) = s := by simp only [Ref.Seq.act, h]

theorem act_rep_some (s : Ref.Screen) (n : Nat) (c : Char) (h : s.last = some c) :
    Ref.Seq.act s (.rep n) =
      Nat.repeat (fun t : Ref.Screen => t.print c) (min (Ref.count n) (s.cols * s.rows)) s := by
  simp only [Ref.Seq.act, h]

theorem rep_ok {w : Vt} (h : Facts w)
    (hl : ∀ c, w.last = some c → Render.Printable c ∧ Ref.width c = 1) (n : Nat) (t : CsiState)
    (hi : t.ignore = false) (hp : t.priv = 0) (ha : ∀ d, t.arg 0 d = if n = 0 then d else n) :
    Ref.Same (screenOf (Vt.csiDispatch w t 0x62)) (Ref.Seq.act (screenOf w) (.rep n)) := by
  have hd :
    Vt.csiDispatch w t 0x62 =
      match w.last with
      | some c => w.repeatAtMost (w.cols * w.rows) (Ref.count n) (·.print c)
      | none => w := by
    unfold Vt.csiDispatch
    rw [ite_eq_right (by simp [hi, CsiState.takes, hp]), ha 1]
    rfl
  rw [hd]
  cases hw : w.last with
  | none =>
    rw [act_rep_none (screenOf w) n hw]; exact same_refl _
  | some c =>
    have hc := hl c hw
    rw [act_rep_some (screenOf w) n c hw]
    show Ref.Same (screenOf (w.repeatAtMost (w.cols * w.rows) (Ref.count n) (·.print c))) _
    rw [repeatAtMost_eq_repeat]
    exact (repeat_ok h c hc.1 hc.2 (same_refl _) _).2

/-! ## The cursor, the pen, the modes and the title -/

theorem backspace_ok (w : Vt) : screenOf w.backspace = (screenOf w).backspace := rfl

theorem nextStop_eq (tabs : Array Bool) (cols i : Nat) :
    Ref.nextStop (fun j => tabs.getD j false) cols i = nextTabStop tabs cols i := by
  fun_induction nextTabStop tabs cols i with
  | case1 i hi ht =>
    unfold Ref.nextStop
    rw [show cols - i = (cols - i - 1) + 1 by omega, List.range'_succ, List.find?_cons, ht]
    rfl
  | case2 i hi ht ih =>
    unfold Ref.nextStop at ih ⊢
    rw [show cols - i = (cols - (i + 1)) + 1 by omega, List.range'_succ, List.find?_cons,
      show tabs.getD i false = false by simpa using ht]
    exact ih
  | case3 i hi =>
    unfold Ref.nextStop
    by_cases hc : i < cols
    · rw [show cols - i = 1 by omega, show i = cols - 1 by omega]
      simp only [List.range'_one, List.find?_cons, List.find?_nil]
      split <;> rfl
    · rw [show cols - i = 0 by omega]; rfl

theorem tab_ok (w : Vt) : screenOf w.tab = (screenOf w).tab := by
  unfold Vt.tab Ref.Screen.tab
  simp only [screenOf, nextStop_eq]

theorem saveCursor_ok (w : Vt) : screenOf w.saveCursor = Ref.Seq.act (screenOf w) .decsc := rfl

/-- A screen differing from another only in the pen its rows past the screen read in. -/
theorem same_pen {w : Vt} (h : Facts w) (u : Vt) (B : Ref.Screen) (hg : u.grid = w.grid)
    (hf : screenOf u = { B with cell := gridOf u.grid u.cols u.pen })
    (hB : B.cell = (screenOf w).cell) (hr : B.rows = w.rows) : Ref.Same (screenOf u) B := by
  have :=
    same_on B u B.cell hf fun y hy x _ => by
      rw [hB]
      show gridOf u.grid u.cols u.pen x y = gridOf w.grid w.cols w.pen x y
      rw [hg]
      exact
        gridOf_inb _ _ _ _ _ x y
          (by
            rw [h.gridSize]; omega)
  exact this

theorem restoreCursor_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.restoreCursor) (Ref.Seq.act (screenOf w) .decrc) := by
  refine same_pen h _ _ rfl ?_ rfl rfl
  unfold Vt.restoreCursor Vt.restoreFrom
  simp only [Ref.Seq.act, Ref.Screen.restore]
  by_cases ho : w.saved.origin = true
  · rw [ite_eq_left ho]; simp [ho]
  · rw [ite_eq_right ho]; simp [ho]

theorem bell_ok (w : Vt) : screenOf { w with bell := true } = Ref.Seq.act (screenOf w) .bel := rfl

theorem ris_ok {w : Vt} (h : Facts w) :
    Ref.Same
      (screenOf
        { Vt.init w.cols w.rows with
          title := w.title, bell := w.bell, slots := w.slots })
      (Ref.Seq.act (screenOf w) .ris) := by
  have hc : clampDim w.cols = w.cols := (clampDim_eq_self_iff _).2 ⟨h.colsPos, h.colsLe⟩
  have hr : clampDim w.rows = w.rows := (clampDim_eq_self_iff _).2 ⟨h.rowsPos, h.rowsLe⟩
  refine
    ⟨hc, hr, fun y hy x hx => ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun x hx => ?_, rfl,
      fun _ _ _ hg => ?_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy x hx => ?_, rfl,
      fun y _ => endOf_empty _ y, fun y _ => endOf_empty _ y, rfl, rfl⟩
  · change y < clampDim w.rows at hy
    change x < clampDim w.cols at hx
    show
      ((Array.replicate (clampDim w.rows) (blankRow (clampDim w.cols) {})).getD y
              (blankRow (clampDim w.cols) {})).getD
          x default =
        {}
    rw [show
        (Array.replicate (clampDim w.rows) (blankRow (clampDim w.cols) {})).getD y
            (blankRow (clampDim w.cols) {}) =
          blankRow (clampDim w.cols) {}
        from by simp [Array.getD, hy],
      getD_blankRow, ite_eq_left hx]
    rfl
  · show clampDim w.rows - 1 = w.rows - 1
    rw [hr]
  · change x < clampDim w.cols at hx
    show (defaultTabs (clampDim w.cols)).getD x false = (x % 8 == 0 && x != 0)
    unfold defaultTabs
    simp [Array.getD, hx]
  · cases hg
  · change y < clampDim w.rows at hy
    change x < clampDim w.cols at hx
    show
      ((Array.replicate (clampDim w.rows) (blankRow (clampDim w.cols) {})).getD y
              (blankRow (clampDim w.cols) {})).getD
          x default =
        {}
    rw [show
        (Array.replicate (clampDim w.rows) (blankRow (clampDim w.cols) {})).getD y
            (blankRow (clampDim w.cols) {}) =
          blankRow (clampDim w.cols) {}
        from by simp [Array.getD, hy],
      getD_blankRow, ite_eq_left hx]
    rfl

theorem memLock_ok (w : Vt) :
    screenOf
        { w with
          top := if w.cursor.y < w.bot then w.cursor.y else w.top, pstate := .ground } =
      Ref.Seq.act (screenOf w) .memLock := by
  show _ = if w.cursor.y < w.bot then { screenOf w with top := w.cursor.y } else screenOf w
  split <;> rfl

/-! ## SGR -/

theorem u8_min (i : UInt8) : UInt8.ofNat (min i.toNat 255) = i := by
  have h := i.toNat_lt
  rw [Nat.min_eq_left (by omega), UInt8.ofNat_toNat]

theorem sgrSub_four (p : Pen) (k : Nat) :
    Vt.sgrSub p 4 k =
      if k = 0 then
        { p with
          underline := false, doubleUnderline := false }
      else
        if k = 2 then
          { p with
            underline := false, doubleUnderline := true }
        else
          if k ≤ 5 then
            { p with
              underline := true, doubleUnderline := false }
          else p := by
  unfold Vt.sgrSub
  rw [ite_eq_left (show ((4 : Nat) == 4) = true from rfl)]
  by_cases h0 : k = 0
  · rw [ite_eq_left (by simpa using h0), ite_eq_left h0]
  · rw [ite_eq_right (by simpa using h0), ite_eq_right h0]
    by_cases h2 : k = 2
    · rw [ite_eq_left (by simpa using h2), ite_eq_left h2]
    · rw [ite_eq_right (by simpa using h2), ite_eq_right h2]

theorem go_attr (p : Pen) (a : Ref.Sgr) (rest : List Nat) :
    Vt.applySgr.go p ((a.params.map fun n => (n, false)) ++ rest.map fun n => (n, false)) =
      Vt.applySgr.go (a.apply p) (rest.map fun n => (n, false)) := by
  cases a with
  | fg8 i =>
    rcases i with ⟨i, hi⟩
    simp only [Ref.Sgr.params, Ref.Sgr.apply, List.map, List.cons_append, List.nil_append]
    rw [Vt.applySgr.go]
    case x_2 =>
      intro _ _ h; cases rest <;> simp at h
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => cases rest <;> rfl
  | bg8 i =>
    rcases i with ⟨i, hi⟩
    simp only [Ref.Sgr.params, Ref.Sgr.apply, List.map, List.cons_append, List.nil_append]
    rw [Vt.applySgr.go]
    case x_2 =>
      intro _ _ h; cases rest <;> simp at h
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => cases rest <;> rfl
  | fg256 i
  | bg256
    i =>
    simp only [Ref.Sgr.params, Ref.Sgr.apply, List.map, List.cons_append, List.nil_append]
    rw [Vt.applySgr.go]
    case x_2 =>
      intro _ _ h; simp at h
    simp [color256, u8_min]
  | fgRgb r g b
  | bgRgb r g
    b =>
    simp only [Ref.Sgr.params, Ref.Sgr.apply, List.map, List.cons_append, List.nil_append]
    rw [Vt.applySgr.go]
    case x_2 =>
      intro _ _ h; simp at h
    simp [u8_min]
  | _ =>
    simp only [Ref.Sgr.params, Ref.Sgr.apply, List.map, List.cons_append, List.nil_append]
    rw [Vt.applySgr.go]
    case x_2 =>
      intro _ _ h; cases rest <;> simp at h
    cases rest <;> rfl

theorem go_attrs (p : Pen) (attrs : List Ref.Sgr) :
    Vt.applySgr.go p ((attrs.flatMap Ref.Sgr.params).map fun n => (n, false)) =
      attrs.foldl Ref.Sgr.apply p := by
  induction attrs generalizing p with
  | nil => simp [Vt.applySgr.go]
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_append, go_attr, ih]; rfl

/-! ## The alternate screen -/

/-- What the alternate screen holds while it is shown, read as a kept grid: a blank of the default
pen on every cell of the screen, as the reference holds none. -/
theorem gridOf_kept_none (cols : Nat) (x y : Nat) (hx : x < cols) :
    gridOf #[] cols {} x y = ({} : Cell) := by
  show ((#[] : Array Row).getD y (blankRow cols {})).getD x default = {}
  rw [show (#[] : Array Row).getD y (blankRow cols {}) = blankRow cols {} from by simp [Array.getD],
    getD_blankRow, ite_eq_left hx]
  rfl

/-- The main screen a terminal stashes, as the reference reads it. -/
theorem screenOf_main (w : Vt) :
    (screenOf w).main =
      w.altGrid.map fun gs =>
        (gridOf gs.1 w.cols {}, fun y => endOf w.stashEnds w.rows y, savedOf gs.2) :=
  rfl

theorem toAlt_ok {w : Vt} (h : Facts w) : Ref.Same (screenOf w.toAlt) (screenOf w).toAlt := by
  unfold Vt.toAlt Ref.Screen.toAlt
  rw [screenOf_main]
  cases ha : w.altGrid with
  | some gs =>
    rw [ite_eq_left (by simp)]
    simp only [Option.map_some]
    exact same_refl _
  | none =>
    rw [ite_eq_right (by simp)]
    simp only [Option.map_none]
    have hk := h.keptSize ha
    refine
      ⟨rfl, rfl, fun y hy x _ => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl,
        fun g e c hgc => ?_, fun hn => by simp at hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun y _ x hx => gridOf_kept_none _ x y hx, rfl, fun _ _ => rfl,
        fun y _ => endOf_empty _ y, rfl, rfl⟩
    · exact
        gridOf_inb _ _ _ _ _ x y
          (by
            rw [hk]; exact hy)
    · simp at hgc
      obtain ⟨rfl, rfl, rfl⟩ := hgc
      exact
        ⟨_, _, rfl,
          fun y hy x _ =>
          gridOf_inb _ _ _ _ _ x y
            (by
              rw [h.gridSize]; exact hy),
          fun _ _ => rfl⟩

/-- `toMain_ok` from the two sizes it reads. -/
theorem toMain_same {w : Vt} (hgs : w.grid.size = w.rows)
    (has : ∀ g s, w.altGrid = some (g, s) → g.size = w.rows) :
    Ref.Same (screenOf w.toMain) (screenOf w).toMain := by
  unfold Vt.toMain Ref.Screen.toMain
  rw [screenOf_main]
  cases ha : w.altGrid with
  | none =>
    simp only [Option.map_none]
    exact same_refl _
  | some gs =>
    obtain ⟨g, sv⟩ := gs
    have hg := has g sv ha
    simp only [Option.map_some]
    exact
      ⟨rfl, rfl, fun y hy x _ =>
        gridOf_inb _ _ _ _ _ x y
          (by
            rw [hg]; exact hy),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g e c hgc => by simp at hgc,
        fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy x _ =>
        gridOf_inb _ _ _ _ _ x y
          (by
            rw [hgs]; exact hy),
        rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem toMain_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.toMain) (screenOf w).toMain := toMain_same h.gridSize h.altSize

/-- Showing the main screen keeps two screens the same. -/
theorem same_toMain {a b : Ref.Screen} (h : Ref.Same a b) : Ref.Same a.toMain b.toMain := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27⟩ :=
    h
  unfold Ref.Screen.toMain
  cases ha : a.main with
  | none =>
    rw [h14 ha]
    exact
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, (fun g e c hgc => by simp [ha] at hgc),
        fun _ => h14 ha, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
  | some m =>
    obtain ⟨g, e, c⟩ := m
    obtain ⟨g', e', hb, hgg, hee⟩ := h13 g e c ha
    rw [hb]
    exact
      ⟨h1, h2, hgg, h4, h5, h6, h7, h8, h9, h10, h11, rfl, (fun _ _ _ hn => by simp at hn),
        fun _ => rfl, h15, h16, h17, h18, h19, h20, h21, h3, h12, hee, h24, h26, h27⟩

/-- A screen cleared as `Vt.cleared` clears it, in the background of its pen `p`, every row
ending hard, with no wrap pending, the other fields as they were. -/
theorem same_cleared {u : Vt} {B : Ref.Screen} {p : Pen} (h : Ref.Same (screenOf u) B)
    (hp : u.pen = p) :
    Ref.Same (screenOf u.cleared)
      { B with
        cell := fun _ _ => Ref.blank p, ends := fun _ => .hard, pending := false } := by
  obtain
    ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, _, h25, h26, h27⟩ :=
    h
  refine
    ⟨h1, h2, fun y hy x hx => ?_, h4, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, fun y _ => endOf_empty _ y, h25, h26, h27⟩
  change y < u.rows at hy
  change x < u.cols at hx
  show
    ((Array.replicate u.rows (blankRow u.cols u.pen)).getD y (blankRow u.cols u.pen)).getD x
        default =
      Ref.blank p
  rw [show
      (Array.replicate u.rows (blankRow u.cols u.pen)).getD y (blankRow u.cols u.pen) =
        blankRow u.cols u.pen
      from by simp [Array.getD, hy],
    getD_blankRow, ite_eq_left hx, ← hp]
  rfl

/-- Facts of a terminal hold once DECSC saved its cursor. -/
theorem Facts.saveCursor {w : Vt} (h : Facts w) : Facts w.saveCursor :=
  { h with
    savX := h.curX, savY := h.curY }

theorem enterAlt_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.enterAlt) (screenOf w).enterAlt := by
  have hs := toAlt_ok h.saveCursor
  rw [saveCursor_ok] at hs
  exact
    same_cleared hs
      (show w.saveCursor.toAlt.pen = w.pen by
        unfold Vt.toAlt; split <;> rfl)

theorem leaveAltClear_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.leaveAltClear) (screenOf w).leaveAltClear := by
  unfold Vt.leaveAltClear Ref.Screen.leaveAltClear
  cases ha : w.altGrid with
  | none =>
    have hm : (screenOf w).main = none := by
      show w.altGrid.map _ = _
      rw [ha]; rfl
    rw [ite_eq_right (by simp), hm]
    exact toMain_ok h
  | some
    gs =>
    have hm :
        (screenOf w).main =
          some (gridOf gs.1 w.cols {}, fun y => endOf w.stashEnds w.rows y, savedOf gs.2) := by
      show w.altGrid.map _ = _
      rw [ha]; rfl
    have hc := same_toMain (same_cleared (same_refl (screenOf w)) rfl)
    rw [hm] at hc
    rw [ite_eq_left (by simp), hm]
    exact same_trans (toMain_same (w := w.cleared) (by simp [Vt.cleared]) h.altSize) hc

theorem leaveAlt_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.leaveAlt) (screenOf w).leaveAlt := by
  unfold Vt.leaveAlt Ref.Screen.leaveAlt Vt.toMain Ref.Screen.toMain
  rw [screenOf_main]
  cases ha : w.altGrid with
  | none =>
    simp only [Option.map_none]
    exact restoreCursor_ok h
  | some gs =>
    obtain ⟨g, sv⟩ := gs
    have hg := h.altSize g sv ha
    simp only [screenOf, Option.map_some, Vt.restoreCursor, Vt.restoreFrom, Ref.Screen.restore]
    refine
        ⟨rfl, rfl, fun y hy x _ =>
          gridOf_inb _ _ _ _ _ x y
            (by
              rw [hg]; exact hy),
          ?_, ?_, ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g e c hgc => by simp at hgc,
          fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy x _ =>
          gridOf_inb _ _ _ _ _ x y
            (by
              rw [h.gridSize]; exact hy),
          rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ <;>
      cases sv.origin <;>
      rfl

end Terminal.Vt.Conform
