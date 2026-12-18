module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable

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
  { cols := v.cols, rows := v.rows, cell := gridOf v.grid v.cols v.pen, x := v.cursor.x,
    y := v.cursor.y, pending := v.cursor.pending, pen := v.pen, modes := v.modes, top := v.top,
    bot := v.bot, tabs := fun i => v.tabs.getD i false, saved := savedOf v.saved,
    main := v.altGrid.map fun gs => (gridOf gs.1 v.cols {}, savedOf gs.2), title := v.title,
    bell := v.bell, last := v.last, g0 := v.g0Line, g1 := v.g1Line, so := v.shiftOut,
    slots := v.slots, altCell := gridOf v.altKept v.cols {}, altSaved := savedOf v.altSaved }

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
      keptSize := fun hn => (hr.kept hn).1 }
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

theorem same_refl (a : Ref.Screen) : Ref.Same a a := by
  unfold Ref.Same
  refine
    ⟨rfl, rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl,
      fun g c h => ⟨g, h, fun _ _ _ _ => rfl⟩, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ =>
      rfl, rfl⟩

theorem same_of_eq {a b : Ref.Screen} (h : a = b) : Ref.Same a b := h ▸ same_refl a

/-- A screen whose cells agree with another's on the screen, and which is otherwise the same. -/
theorem same_cell (b : Ref.Screen) (c : Ref.Grid)
    (h : ∀ y < b.rows, ∀ x < b.cols, c x y = b.cell x y) : Ref.Same { b with cell := c } b := by
  unfold Ref.Same
  refine
    ⟨rfl, rfl, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g c h =>
      ⟨g, h, fun _ _ _ _ => rfl⟩, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩

/-! ## Cursor motion -/

theorem count_pos (n : Nat) : 0 < Ref.count n := by
  unfold Ref.count; split <;> omega

theorem moveRel_up {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel 0 (-(Int.ofNat c))) =
      { screenOf w with
        y := max (w.cursor.y - c) (if w.top ≤ w.cursor.y then w.top else 0),
        pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveRel_down {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel 0 (Int.ofNat c)) =
      { screenOf w with
        y := min (w.cursor.y + c) (if w.cursor.y ≤ w.bot then w.bot else w.rows - 1),
        pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveRel_right {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel (Int.ofNat c) 0) =
      { screenOf w with
        x := min (w.cursor.x + c) (w.cols - 1), pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveRel_left {w : Vt} (h : Facts w) (c : Nat) :
    screenOf (w.moveRel (-(Int.ofNat c)) 0) =
      { screenOf w with
        x := w.cursor.x - c, pending := false } := by
  have := h.curX; have := h.curY; have := h.topLe; have := h.botLt
  simp only [screenOf, Vt.moveRel, Ref.Screen.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  all_goals simp
  all_goals (try split) <;> (try split) <;> omega

theorem moveTo_eq (w : Vt) (x y : Nat) :
    screenOf (w.moveTo x y) =
      { screenOf w with
        x := min x (w.cols - 1),
        y := if w.modes.origin then min (w.top + y) w.bot else min y (w.rows - 1),
        pending := false } := by
  simp only [screenOf, Vt.moveTo, Ref.Screen.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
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
    v.eraseRowSpan y a b = { v with grid := (v.eraseRowSpan y a b).grid } := rfl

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
    eraseRows v b k = { v with grid := (eraseRows v b k).grid } := by
  unfold eraseRows
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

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

theorem eraseRows_cell {v : Vt} (hs : Shape v) (b k : Nat) :
    Shape (eraseRows v b k) ∧
      ∀ x < v.cols,
        ∀ j < v.rows,
          ((eraseRows v b k).getRow j).getD x default =
            if b ≤ j ∧ j < b + k then Cell.erased v.pen else (v.getRow j).getD x default := by
  induction k with
  | zero =>
    exact
      ⟨hs, fun x _ j _ => by
        simp [eraseRows]; omega⟩
  | succ k ih =>
    obtain ⟨hs', hc⟩ := ih
    have hf := eraseRows_fields v b k
    rw [eraseRows_succ]
    refine ⟨shape_eraseRowSpan hs' _ _ _, fun x hx j hj => ?_⟩
    have hx' : x < (eraseRows v b k).cols := by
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

theorem same_cells (b : Ref.Screen) (c c' : Ref.Grid)
    (h : ∀ y < b.rows, ∀ x < b.cols, c x y = c' x y) :
    Ref.Same { b with cell := c } { b with cell := c' } := by
  unfold Ref.Same
  refine
    ⟨rfl, rfl, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g c h =>
      ⟨g, h, fun _ _ _ _ => rfl⟩, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩

theorem screenOf_grid (v : Vt) (g : Array Row) :
    screenOf { v with grid := g } = { screenOf v with cell := gridOf g v.cols v.pen } := rfl

theorem same_pending {a b : Ref.Screen} (h : Ref.Same a b) (p : Bool) :
    Ref.Same { a with pending := p } { b with pending := p } := by
  obtain
    ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- An erase as the emulator does it: the cells it erases, then the pending wrap it drops. -/
theorem same_erase {u : Vt} {s : Ref.Screen} {f : Nat → Nat → Bool}
    (h :
      Ref.Same (screenOf u)
        { s with cell := fun x y => if f x y then Ref.blank s.pen else s.cell x y }) :
    Ref.Same (screenOf u.clearPending) (s.erase f) := same_pending h false

theorem span_ok {w : Vt} (h : Facts w) (a b : Nat) (f : Nat → Nat → Bool)
    (hf :
      ∀ x < w.cols, ∀ y < w.rows, f x y = (y == w.cursor.y && decide (a ≤ x) && decide (x < b))) :
    Ref.Same (screenOf (w.eraseRowSpan w.cursor.y a b).clearPending) ((screenOf w).erase f) := by
  refine same_erase ?_
  rw [eraseRowSpan_fields, screenOf_grid]
  refine same_cells _ _ _ fun y hy x hx => ?_
  show ((w.eraseRowSpan _ a b).getRow y).getD x default = _
  rw [cell_eraseRowSpan h.shape _ _ _ x y hx hy, hf x hx y hy]
  by_cases hc : y = w.cursor.y ∧ a ≤ x ∧ x < b
  · rw [ite_eq_left hc, ite_eq_left (by simp [hc])]; rfl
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

theorem rows_ok {w : Vt} (g : Array Row) (hsu : Shape { w with grid := g }) (base k : Nat)
    (f : Nat → Nat → Bool)
    (hf :
      ∀ x < w.cols,
        ∀ y < w.rows,
          (g.getD y (blankRow w.cols w.pen)).getD x default =
            (if f x y && !(decide (base ≤ y) && decide (y < base + k)) then Cell.erased w.pen
            else (w.getRow y).getD x default))
    (hf' : ∀ x < w.cols, ∀ y < w.rows, decide (base ≤ y) && decide (y < base + k) → f x y) :
    Ref.Same (screenOf (eraseRows { w with grid := g } base k).clearPending)
      ((screenOf w).erase f) := by
  refine same_erase ?_
  have hsh := (eraseRows_cell hsu base k).1
  have hfr := eraseRows_fields { w with grid := g } base k
  refine same_of_frame _ hfr (by rw [hsh.size, hfr]) fun y hy x hx => ?_
  rw [(eraseRows_cell hsu base k).2 x hx y hy]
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

theorem eraseScreen_ok {w : Vt} (h : Facts w) (m : Fin 3) :
    Ref.Same (screenOf (w.eraseScreen m.val).clearPending) (Ref.Seq.act (screenOf w) (.ed m)) := by
  have hs := h.shape
  have hx := h.curX
  rcases m with ⟨_ | _ | _ | m, hm⟩
  · show
      Ref.Same
        (screenOf
          (eraseRows (w.eraseRowSpan w.cursor.y w.cursor.x w.cols) (w.cursor.y + 1)
              (w.rows - w.cursor.y - 1)).clearPending)
        _
    refine
      rows_ok (w.eraseRowSpan w.cursor.y w.cursor.x w.cols).grid (shape_eraseRowSpan hs _ _ _) _ _ _
        (fun x hx' y hy => ?_)
        (fun x _ y _ hb => by
          revert hb; bool_omega)
    show ((w.eraseRowSpan w.cursor.y w.cursor.x w.cols).getRow y).getD x default = _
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
    refine
      rows_ok (w.eraseRowSpan w.cursor.y 0 (w.cursor.x + 1)).grid (shape_eraseRowSpan hs _ _ _) 0
        w.cursor.y _ (fun x hx' y hy => ?_)
        (fun x _ y _ hb => by
          revert hb; bool_omega)
    show ((w.eraseRowSpan w.cursor.y 0 (w.cursor.x + 1)).getRow y).getD x default = _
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
      rows_ok w.grid hs 0 w.rows _ (fun x _ y hy => ?_)
        (fun x _ y _ hb => by
          revert hb; bool_omega)
    rw [ite_eq_right
        (by
          simp; omega)]
    rfl
  · omega

theorem eraseChars_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.eraseChars (Ref.count n)).clearPending)
      (Ref.Seq.act (screenOf w) (.ech n)) := span_ok h _ _ _ fun x hx y _ => by bool_omega

/-! ## Scrolling -/

theorem getRow_scrollUpIn (v : Vt) (top bot : Nat) (a : Bool) (j : Nat) :
    (v.scrollUpIn top bot a).getRow j =
      if j = bot ∧ bot < v.grid.size then blankRow v.cols v.pen
      else
        if top ≤ j ∧ j < top + (bot - top) ∧ j < v.grid.size then v.getRow (top + (j - top) + 1)
        else v.getRow j := by
  have e :
    (v.scrollUpIn top bot a).getRow j =
      (((List.range (bot - top)).foldl
                (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
                v.grid).setIfInBounds
            bot (blankRow v.cols v.pen)).getD
        j (blankRow v.cols v.pen) := by
    unfold Vt.scrollUpIn; split <;> rfl
  rw [e, getD_setIfInBounds', size_foldl_set, foldl_set_fwd]
  rfl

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

theorem scrollUpIn_fields (v : Vt) (top bot : Nat) (a : Bool) :
    ∃ sb,
      v.scrollUpIn top bot a =
        { v with
          grid := (v.scrollUpIn top bot a).grid, sb } := by
  unfold Vt.scrollUpIn; split
  · exact ⟨_, rfl⟩
  · exact ⟨v.sb, rfl⟩

theorem scrollDownIn_fields (v : Vt) (top bot : Nat) :
    v.scrollDownIn top bot = { v with grid := (v.scrollDownIn top bot).grid } := rfl

theorem shape_scrollUpIn {v : Vt} (hs : Shape v) (top bot : Nat) (a : Bool) :
    Shape (v.scrollUpIn top bot a) := by
  obtain ⟨sb, e⟩ := scrollUpIn_fields v top bot a
  have hc : (v.scrollUpIn top bot a).cols = v.cols := by rw [e]
  have hr : (v.scrollUpIn top bot a).rows = v.rows := by rw [e]
  refine ⟨?_, fun j _ => ?_, fun j => ?_⟩
  · have :
      (v.scrollUpIn top bot a).grid =
        ((List.range (bot - top)).foldl
              (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1))) v.grid).setIfInBounds
          bot (blankRow v.cols v.pen) := by
      unfold Vt.scrollUpIn; split <;> rfl
    rw [hr, this]
    simp [size_foldl_set, hs.size]
  · rw [getRow_scrollUpIn, hc]
    split
    · simp [blankRow]
    · split
      · exact hs.size_getRow _
      · exact hs.size_getRow _
  · rw [getRow_scrollUpIn]
    split
    · exact narrow_blankRow _ _
    · split
      · exact hs.narrow _
      · exact hs.narrow _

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

theorem cell_scrollUpIn {v : Vt} (hs : Shape v) (top bot : Nat) (a : Bool) (htb : top ≤ bot)
    (hb : bot < v.rows) (x j : Nat) (hx : x < v.cols) (hj : j < v.rows) :
    ((v.scrollUpIn top bot a).getRow j).getD x default =
      if top ≤ j ∧ j < bot then (v.getRow (j + 1)).getD x default
      else if j = bot then Cell.erased v.pen else (v.getRow j).getD x default := by
  rw [getRow_scrollUpIn, hs.size]
  by_cases h1 : j = bot
  · rw [ite_eq_left ⟨h1, hb⟩, ite_eq_right (by omega), ite_eq_left h1, getD_blankRow,
      ite_eq_left hx]
  · rw [ite_eq_right (fun h => h1 h.1)]
    by_cases h2 : top ≤ j ∧ j < bot
    · rw [ite_eq_left ⟨h2.1, by omega, hj⟩, ite_eq_left h2,
        show top + (j - top) + 1 = j + 1 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1]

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

theorem same_of_cells {v u : Vt} (c : Ref.Grid)
    (hf : screenOf u = { screenOf v with cell := gridOf u.grid v.cols v.pen })
    (hsize : u.grid.size = v.rows)
    (hcell : ∀ y < v.rows, ∀ x < v.cols, (u.getRow y).getD x default = c x y) :
    Ref.Same (screenOf u) { screenOf v with cell := c } := by
  rw [hf]
  refine same_cells (screenOf v) (gridOf u.grid v.cols v.pen) c fun y hy x hx => ?_
  rw [← hcell y hy x hx]
  exact
    gridOf_inb _ _ _ _ _ x y
      (by
        rw [hsize]; exact hy)

theorem same_on (B : Ref.Screen) (u : Vt) (c : Ref.Grid)
    (hf : screenOf u = { B with cell := gridOf u.grid u.cols u.pen })
    (hcell : ∀ y < B.rows, ∀ x < B.cols, (u.getRow y).getD x default = c x y) :
    Ref.Same (screenOf u) { B with cell := c } := by
  rw [hf]
  exact same_cells B (gridOf u.grid u.cols u.pen) c hcell

theorem scrollUp_ok {w : Vt} (hs : Shape w) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows) :
    Ref.Same (screenOf w.scrollUp) (screenOf w).scrollUp := by
  obtain ⟨sb, e⟩ := scrollUpIn_fields w w.top w.bot true
  have hsz := (shape_scrollUpIn hs w.top w.bot true).size
  rw [e] at hsz
  refine same_of_cells _ (by rw [Vt.scrollUp, e]) hsz fun y hy x hx => ?_
  rw [Vt.scrollUp, cell_scrollUpIn hs _ _ _ htb hb x y hx hy]
  rfl

theorem scrollDown_ok {w : Vt} (hs : Shape w) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows) :
    Ref.Same (screenOf w.scrollDown) (screenOf w).scrollDown := by
  have hsz := (shape_scrollDownIn hs w.top w.bot).size
  refine same_of_cells _ rfl hsz fun y hy x hx => ?_
  rw [Vt.scrollDown, cell_scrollDownIn hs _ _ htb hb x y hx hy]
  rfl

theorem same_trans {a b d : Ref.Screen} (h : Ref.Same a b) (h' : Ref.Same b d) : Ref.Same a d := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23⟩ :=
    h
  obtain
    ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21,
      k22, k23⟩ :=
    h'
  refine
    ⟨h1.trans k1, h2.trans k2, fun y hy x hx => (h3 y hy x hx).trans (k3 y (by omega) x (by omega)),
      h4.trans k4, h5.trans k5, h6.trans k6, h7.trans k7, h8.trans k8, h9.trans k9, h10.trans k10,
      fun x hx => (h11 x hx).trans (k11 x (by omega)), h12.trans k12, fun g c hg => ?_, fun hn =>
      k14 (h14 hn), h15.trans k15, h16.trans k16, h17.trans k17, h18.trans k18, h19.trans k19,
      h20.trans k20, h21.trans k21, fun y hy x hx =>
      (h22 y hy x hx).trans (k22 y (by omega) x (by omega)), h23.trans k23⟩
  obtain ⟨g', hg', hgg⟩ := h13 g c hg
  obtain ⟨g'', hg'', hgg'⟩ := k13 g' c hg'
  exact ⟨g'', hg'', fun y hy x hx => (hgg y hy x hx).trans (hgg' y (by omega) x (by omega))⟩

theorem same_cr {a b : Ref.Screen} (h : Ref.Same a b) : Ref.Same a.cr b.cr := by
  obtain
    ⟨h1, h2, h3, -, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact
    ⟨h1, h2, h3, rfl, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem same_scrollUp {a b : Ref.Screen} (h : Ref.Same a b) (hb : a.bot < a.rows) :
    Ref.Same a.scrollUp b.scrollUp := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  refine
    ⟨h1, h2, fun y hy x hx => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20⟩
  show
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
    exact scrollUp_ok (h.shape.cursor _) h.topLe h.botLt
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

theorem repeat_scrollDown {v : Vt} (hs : Shape v) (y bot : Nat) (hyb : y ≤ bot) (hb : bot < v.rows)
    (k : Nat) :
    (List.range k).foldl (fun w _ => w.scrollDownIn y bot) v =
        { v with grid := ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).grid } ∧
      Shape ((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v) ∧
      ∀ x < v.cols,
        ∀ j < v.rows,
          (((List.range k).foldl (fun w _ => w.scrollDownIn y bot) v).getRow j).getD x default =
            if y ≤ j ∧ j ≤ bot then
              if j < y + k then Cell.erased v.pen else (v.getRow (j - k)).getD x default
            else (v.getRow j).getD x default := by
  induction k with
  | zero =>
    refine ⟨rfl, hs, fun x _ j _ => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    split
    · rw [ite_eq_right (by omega), Nat.sub_zero]
    · rfl
  | succ k ih =>
    obtain ⟨e, hs', hc⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hu : (List.range k).foldl (fun w _ => w.scrollDownIn y bot) v = u at e hs' hc
    refine ⟨by rw [scrollDownIn_fields, e], shape_scrollDownIn hs' _ _, fun x hx j hj => ?_⟩
    have hx' : x < u.cols := by
      rw [e]; exact hx
    have hj' : j < u.rows := by
      rw [e]; exact hj
    rw [cell_scrollDownIn hs' _ _ hyb
        (by
          rw [e]; exact hb)
        x j hx' hj']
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

theorem repeat_scrollUp {v : Vt} (hs : Shape v) (y bot : Nat) (hyb : y ≤ bot) (hb : bot < v.rows)
    (k : Nat) :
    (∃ sb,
        (List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v =
          { v with
            grid := ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).grid, sb }) ∧
      Shape ((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v) ∧
      ∀ x < v.cols,
        ∀ j < v.rows,
          (((List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v).getRow j).getD x default =
            if y ≤ j ∧ j ≤ bot then
              if j + k ≤ bot then (v.getRow (j + k)).getD x default else Cell.erased v.pen
            else (v.getRow j).getD x default := by
  induction k with
  | zero =>
    refine ⟨⟨v.sb, rfl⟩, hs, fun x _ j _ => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    split
    · rw [ite_eq_left (by omega), Nat.add_zero]
    · rfl
  | succ k ih =>
    obtain ⟨⟨sb, e⟩, hs', hc⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hu : (List.range k).foldl (fun w _ => w.scrollUpIn y bot false) v = u at e hs' hc
    obtain ⟨sb', e'⟩ := scrollUpIn_fields u y bot false
    refine ⟨⟨sb', by rw [e', e]⟩, shape_scrollUpIn hs' _ _ _, fun x hx j hj => ?_⟩
    have hx' : x < u.cols := by
      rw [e]; exact hx
    have hj' : j < u.rows := by
      rw [e]; exact hj
    rw [cell_scrollUpIn hs' _ _ _ hyb
        (by
          rw [e]; exact hb)
        x j hx' hj']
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
    obtain ⟨e, hs', hc⟩ :=
      repeat_scrollDown h.shape w.cursor.y w.bot hyb h.botLt
        (min (Ref.count n) (w.bot - w.cursor.y + 1))
    generalize
      (List.range (min (Ref.count n) (w.bot - w.cursor.y + 1))).foldl
        (fun w' _ => w'.scrollDownIn w.cursor.y w.bot) w =
      u at e hs' hc
    refine
      same_on
        { screenOf w with
          x := 0, pending := false }
        u.carriageReturn _
        (by
          rw [e]; rfl)
        fun j hj x hx => ?_
    rw [show u.carriageReturn.getRow j = u.getRow j from rfl, hc x hx j hj]
    have := count_pos n
    by_cases h1 : w.cursor.y ≤ j ∧ j ≤ w.bot
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : j < w.cursor.y + Ref.count n
      · rw [ite_eq_left (by omega), ite_eq_left h2]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h2,
          show min (Ref.count n) (w.bot - w.cursor.y + 1) = Ref.count n by omega]
        rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      rfl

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
    obtain ⟨⟨sb, e⟩, hs', hc⟩ :=
      repeat_scrollUp h.shape w.cursor.y w.bot hyb h.botLt
        (min (Ref.count n) (w.bot - w.cursor.y + 1))
    generalize
      (List.range (min (Ref.count n) (w.bot - w.cursor.y + 1))).foldl
        (fun w' _ => w'.scrollUpIn w.cursor.y w.bot false) w =
      u at e hs' hc
    refine
      same_on
        { screenOf w with
          x := 0, pending := false }
        u.carriageReturn _
        (by
          rw [e]; rfl)
        fun j hj x hx => ?_
    rw [show u.carriageReturn.getRow j = u.getRow j from rfl, hc x hx j hj]
    have := count_pos n
    by_cases h1 : w.cursor.y ≤ j ∧ j ≤ w.bot
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : j + Ref.count n ≤ w.bot
      · rw [ite_eq_left (by omega), ite_eq_left h2,
          show min (Ref.count n) (w.bot - w.cursor.y + 1) = Ref.count n by omega];
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right h2]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      rfl

/-! ## Inserting and deleting characters -/

theorem cell_setRow {v : Vt} (hs : Shape v) (R : Row) (hR : Narrow R) (x j : Nat)
    (hj : j < v.rows) :
    (Vt.getRow ({ v with grid := v.grid.setIfInBounds v.cursor.y R.mend }) j).getD x default =
      if j = v.cursor.y then R.getD x default else (v.getRow j).getD x default := by
  show ((v.grid.setIfInBounds v.cursor.y R.mend).getD j (blankRow v.cols v.pen)).getD x default = _
  rw [getD_setIfInBounds', mend_narrow hR]
  by_cases hjy : j = v.cursor.y
  · rw [ite_eq_left
        ⟨hjy, by
          rw [hs.size]; omega⟩,
      ite_eq_left hjy]
  · rw [ite_eq_right (fun h => hjy h.1), ite_eq_right hjy]; rfl

theorem insertChars_ok {w : Vt} (h : Facts w) (n : Nat) :
    Ref.Same (screenOf (w.insertChars (Ref.count n)).clearPending)
      (Ref.Seq.act (screenOf w) (.ich n)) := by
  have hs := h.shape
  have hx := h.curX
  have hy := h.curY
  have hp := count_pos n
  simp only [Ref.Seq.act]
  refine same_on { screenOf w with pending := false } _ _ rfl fun j hj x' hx' => ?_
  change ((w.insertChars (Ref.count n)).getRow j).getD x' default = _
  unfold Vt.insertChars
  change j < w.rows at hj
  change x' < w.cols at hx'
  rw [cell_setRow hs _
      (narrow_foldl_set (hs.narrow _) _ _ _
        (fun i => by
          split; exact hs.narrow _ _; rfl))
      x' j hj]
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
  refine same_on { screenOf w with pending := false } _ _ rfl fun j hj x' hx' => ?_
  change ((w.deleteChars (Ref.count n)).getRow j).getD x' default = _
  unfold Vt.deleteChars
  change j < w.rows at hj
  change x' < w.cols at hx'
  rw [cell_setRow hs _
      (narrow_foldl_set (hs.narrow _) _ _ _
        (fun i => by
          split; exact hs.narrow _ _; rfl))
      x' j hj]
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
  · obtain ⟨sb, e⟩ :=
      scrollUpIn_fields { w with cursor := { w.cursor with pending := false } } w.top w.bot true
    rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem lineFeed_cursor {w : Vt} (h : Facts w) : w.lineFeed.cursor.y < w.rows := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · obtain ⟨sb, e⟩ :=
      scrollUpIn_fields { w with cursor := { w.cursor with pending := false } } w.top w.bot true
    rw [e]; exact h.curY
  · split
    · dsimp only; omega
    · exact h.curY

theorem lineFeed_x (w : Vt) : w.lineFeed.cursor.x = w.cursor.x := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · obtain ⟨sb, e⟩ :=
      scrollUpIn_fields { w with cursor := { w.cursor with pending := false } } w.top w.bot true
    rw [e]
  · split <;> rfl

theorem lineFeed_pending (w : Vt) : w.lineFeed.cursor.pending = false := by
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  split
  · obtain ⟨sb, e⟩ :=
      scrollUpIn_fields { w with cursor := { w.cursor with pending := false } } w.top w.bot true
    rw [e]
  · split <;> rfl

theorem lineFeed_origin {w : Vt} (h : Facts w) (ho : w.modes.origin = true) :
    w.top ≤ w.lineFeed.cursor.y ∧ w.lineFeed.cursor.y ≤ w.bot := by
  obtain ⟨o1, o2⟩ := h.originIn ho
  unfold Vt.lineFeed Vt.clearPending Vt.scrollUp
  dsimp only
  by_cases hy : w.cursor.y = w.bot
  · rw [ite_eq_left (by simpa using hy)]
    obtain ⟨sb, e⟩ :=
      scrollUpIn_fields { w with cursor := { w.cursor with pending := false } } w.top w.bot true
    rw [e]
    exact ⟨o1, o2⟩
  · rw [ite_eq_right (by simpa using hy)]
    split
    · show w.top ≤ w.cursor.y + 1 ∧ w.cursor.y + 1 ≤ w.bot
      exact ⟨by omega, by omega⟩
    · exact ⟨o1, o2⟩

theorem Facts.lineFeed {w : Vt} (h : Facts w) : Facts w.lineFeed := by
  have hs := shape_lineFeed h.shape
  have hy := lineFeed_cursor h
  have hx := lineFeed_x w
  have hp := lineFeed_pending w
  have ho := lineFeed_origin h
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
      narrow := fun y x => hs.narrow y x }

theorem Facts.clearPending {w : Vt} (h : Facts w) : Facts w.clearPending :=
  { h with pendX := fun hp => absurd hp (by simp [Vt.clearPending]) }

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

theorem putAdvance_ok {u : Vt} (hs : Shape u) (hx : u.cursor.x < u.cols) (hy : u.cursor.y < u.rows)
    (d c : Char) {R : Ref.Screen} (hR : Ref.Same (screenOf u) R) (hp : R.pending = false) :
    Ref.Same
      (screenOf
        {
          ((u.putCell u.cursor.x u.cursor.y
                    { base := d, marks := [], width := 1, pen := u.pen }).mendRow
                u.cursor.x u.cursor.y).printAdvance
            1 with
          last := some c })
      (let s : Ref.Screen := { R.put R.x R.y { base := d, pen := R.pen } with last := some c }
       if s.cols ≤ s.x + 1 then
        { s with
          x := s.cols - 1, pending := true }
      else { s with x := s.x + 1 }) := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, h18, h19, h20⟩ := hR
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h18 h19 h20
  unfold Vt.printAdvance
  dsimp only
  dsimp only [Ref.Screen.put]
  have hcells :
    ∀ j < u.rows,
      ∀ x' < u.cols,
        (((u.putCell u.cursor.x u.cursor.y
                        { base := d, marks := [], width := 1, pen := u.pen }).mendRow
                    u.cursor.x u.cursor.y).getRow
                j).getD
            x' default =
          (if x' = R.x ∧ j = R.y then ({ base := d, pen := R.pen } : Cell) else R.cell x' j) := by
    intro j hj x' hx'
    rw [cell_put hs _ rfl x' j hj, ← h4, ← h5, ← h7]
    by_cases hc : x' = u.cursor.x ∧ j = u.cursor.y
    · rw [ite_eq_left ⟨hc.1, hc.2, hx, hy⟩, ite_eq_left hc]
    · rw [ite_eq_right (by omega), ite_eq_right hc]; exact h3 j hj x' hx'
  have hm2 : (u.cursor.x + 1 ≥ u.cols) = (R.cols ≤ R.x + 1) := by rw [← h1, ← h4]
  by_cases hm : u.cursor.x + 1 ≥ u.cols
  · have hm' : R.cols ≤ R.x + 1 := hm2 ▸ hm
    simp only [hm', ↓reduceIte, Vt.putCell, Vt.mendRow, hm]
    exact
      ⟨h1, h2, fun j hj x' hx' => hcells j hj x' hx', by rw [h1], h5, rfl, h7, h8, h9, h10, h11,
        h12, h13, h14, h15, h16, rfl, h18, h19, h20⟩
  · have hm' : ¬R.cols ≤ R.x + 1 := hm2 ▸ hm
    simp only [hm', ↓reduceIte, Vt.putCell, Vt.mendRow, hm]
    exact
      ⟨h1, h2, fun j hj x' hx' => hcells j hj x' hx', by rw [h4], h5, hp.symm, h7, h8, h9, h10, h11,
        h12, h13, h14, h15, h16, rfl, h18, h19, h20⟩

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
    have hc := h.cr
    have hs := shape_lineFeed hc.shape
    have hf := lineFeed_frame w.carriageReturn
    refine
      putAdvance_ok hs ?_ ?_ _ c (same_trans (lineFeed_ok hc) (same_lineFeed (same_cr hR) h.botLt))
        ?_
    · rw [hf.1, lineFeed_x]; exact hc.curX
    · rw [hf.2.1]; exact lineFeed_cursor hc
    · unfold Ref.Screen.lineFeed; split
      · rfl
      · split <;> rfl
  · rw [ite_eq_right (by simpa using hp),
      ite_eq_right
        (show ¬(R.pending = true ∧ R.modes.wrap = true) by
          rw [← e6, ← e8]; exact hp)]
    exact
      putAdvance_ok (h.shape.cursor { w.cursor with pending := false }) h.curX h.curY _ c
        (same_pending hR false) rfl

theorem Facts.print {w : Vt} (h : Facts w) (c : Char) (hc : Render.Printable c)
    (hw : Ref.width c = 1) : Facts (w.print c) := by
  have hu : Facts w.printWrap := by
    unfold Vt.printWrap
    split
    · exact h.cr.lineFeed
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
      fun _ _ hg => ?_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy x hx => ?_, rfl⟩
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

theorem toAlt_ok {w : Vt} (h : Facts w) : Ref.Same (screenOf w.toAlt) (screenOf w).toAlt := by
  unfold Vt.toAlt Ref.Screen.toAlt
  rw [show (screenOf w).main = w.altGrid.map (fun gs => (gridOf gs.1 w.cols {}, savedOf gs.2)) from
      rfl]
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
        fun g c hgc => ?_, fun hn => by simp at hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun y _ x hx => gridOf_kept_none _ x y hx, rfl⟩
    · exact
        gridOf_inb _ _ _ _ _ x y
          (by
            rw [hk]; exact hy)
    · simp at hgc
      obtain ⟨rfl, rfl⟩ := hgc
      exact
        ⟨_, rfl, fun y hy x _ =>
          gridOf_inb _ _ _ _ _ x y
            (by
              rw [h.gridSize]; exact hy)⟩

/-- `toMain_ok` from the two sizes it reads. -/
theorem toMain_same {w : Vt} (hgs : w.grid.size = w.rows)
    (has : ∀ g s, w.altGrid = some (g, s) → g.size = w.rows) :
    Ref.Same (screenOf w.toMain) (screenOf w).toMain := by
  unfold Vt.toMain Ref.Screen.toMain
  rw [show (screenOf w).main = w.altGrid.map (fun gs => (gridOf gs.1 w.cols {}, savedOf gs.2)) from
      rfl]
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
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g c hgc => by simp at hgc,
        fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy x _ =>
        gridOf_inb _ _ _ _ _ x y
          (by
            rw [hgs]; exact hy),
        rfl⟩

theorem toMain_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.toMain) (screenOf w).toMain := toMain_same h.gridSize h.altSize

/-- Showing the main screen keeps two screens the same. -/
theorem same_toMain {a b : Ref.Screen} (h : Ref.Same a b) : Ref.Same a.toMain b.toMain := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23⟩ :=
    h
  unfold Ref.Screen.toMain
  cases ha : a.main with
  | none =>
    rw [h14 ha]
    exact
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, (fun g c hgc => by simp [ha] at hgc),
        fun _ => h14 ha, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  | some m =>
    obtain ⟨g, c⟩ := m
    obtain ⟨g', hb, hgg⟩ := h13 g c ha
    rw [hb]
    exact
      ⟨h1, h2, hgg, h4, h5, h6, h7, h8, h9, h10, h11, rfl, (fun _ _ hn => by simp at hn), fun _ =>
        rfl, h15, h16, h17, h18, h19, h20, h21, h3, h12⟩

/-- A screen cleared as `Vt.cleared` clears it, in the background of its pen `p` with no wrap
pending, the other fields as they were. -/
theorem same_cleared {u : Vt} {B : Ref.Screen} {p : Pen} (h : Ref.Same (screenOf u) B)
    (hp : u.pen = p) :
    Ref.Same (screenOf u.cleared)
      { B with
        cell := fun _ _ => Ref.blank p, pending := false } := by
  obtain
    ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  refine
    ⟨h1, h2, fun y hy x hx => ?_, h4, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20⟩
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
    have hm : (screenOf w).main = some (gridOf gs.1 w.cols {}, savedOf gs.2) := by
      show w.altGrid.map _ = _
      rw [ha]; rfl
    have hc := same_toMain (same_cleared (same_refl (screenOf w)) rfl)
    rw [hm] at hc
    rw [ite_eq_left (by simp), hm]
    exact same_trans (toMain_same (w := w.cleared) (by simp [Vt.cleared]) h.altSize) hc

theorem leaveAlt_ok {w : Vt} (h : Facts w) :
    Ref.Same (screenOf w.leaveAlt) (screenOf w).leaveAlt := by
  unfold Vt.leaveAlt Ref.Screen.leaveAlt Vt.toMain Ref.Screen.toMain
  rw [show (screenOf w).main = w.altGrid.map (fun gs => (gridOf gs.1 w.cols {}, savedOf gs.2)) from
      rfl]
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
          ?_, ?_, ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun g c hgc => by simp at hgc,
          fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy x _ =>
          gridOf_inb _ _ _ _ _ x y
            (by
              rw [h.gridSize]; exact hy),
          rfl⟩ <;>
      cases sv.origin <;>
      rfl

end Terminal.Vt.Conform
