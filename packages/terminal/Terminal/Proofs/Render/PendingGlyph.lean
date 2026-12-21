module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt

/-! Reprinting a canonical margin glyph restores its complete state while arming
pending wrap. This layer works on characters and is independent of the byte emitter. -/

namespace Terminal.Render

open Terminal.Vt

/-- How the rows of a screen `rows` high, which end as `es` records, end once a print covers the
last column of row `y`: a row that ended with a pad ends soft (`Vt.printEnds`), and every other
row as it did. -/
def marginEnds (es : Array End) (rows y : Nat) : Array End :=
  if endOf es rows y = .padded then setEndAt es y .soft else es

/-- A print in replacement mode that reaches the last column ends the rows as `marginEnds`
says. -/
theorem printEnds_margin {u : Vt} {n : Nat} (hins : u.modes.insert = false)
    (h : u.cols ≤ u.cursor.x + n) : (u.printEnds n).ends = marginEnds u.ends u.rows u.cursor.y := by
  unfold Vt.printEnds marginEnds Vt.rowEnd
  simp [hins, h]

namespace PendingGlyph

theorem pairs_congr {r s : Row} (h : ∀ j, PairOk r j) (hw : ∀ j, (s.at j).width = (r.at j).width)
    (hp : ∀ j, (s.at j).pen = (r.at j).pen) (hz : ∀ j, (r.at j).width = 0 → s.at j = r.at j) :
    ∀ j, PairOk s j := by
  intro j
  refine ⟨fun h2 => ?_, fun h0 => ?_⟩
  · have hcan := (h j).1 ((hw j) ▸ h2)
    have hnext : (r.at (j + 1)).width = 0 := by
      rw [hcan]; rfl
    rw [hz (j + 1) hnext, hcan]
    simp only [Cell.shadow, hp]
  · obtain ⟨hne, hbase⟩ := (h j).2 ((hw j) ▸ h0)
    exact ⟨hne, (hw (j - 1)).trans hbase⟩

/-- A base cell may change its text without changing the canonical pair layout,
provided its width and pen stay the same. Shadows cannot be edited this way. -/
theorem pairs_set {row : Row} (h : ∀ j, PairOk row j) (x : Nat) (c : Cell) (hx : x < row.size)
    (hw : c.width = (row.at x).width) (hp : c.pen = (row.at x).pen) (hn : c.width ≠ 0) :
    ∀ j, PairOk (row.setIfInBounds x c) j := by
  have hat : (Row.at (row.setIfInBounds x c) x) = c := getD_set_self row x c default hx
  have hne : ∀ j, j ≠ x → Row.at (row.setIfInBounds x c) j = row.at j := by
    intro j hj
    exact getD_set_ne row x j c default hj
  apply pairs_congr h
  · intro j
    by_cases hj : j = x
    · subst j; rw [hat]; exact hw
    · rw [hne j hj]
  · intro j
    by_cases hj : j = x
    · subst j; rw [hat]; exact hp
    · rw [hne j hj]
  · intro j h0
    apply hne j
    intro hj
    subst j
    exact hn (hw.trans h0)

theorem put_self (v : Vt) (x y : Nat) : v.putCell x y (v.getCell x y) = v := by
  rw [putCell_eq]
  unfold Vt.getCell
  rw [setIfInBounds_getD_self]
  unfold Vt.getRow
  rw [setIfInBounds_getD_self]

theorem put_twice (v : Vt) (x y : Nat) (a b : Cell) (hy : y < v.grid.size) :
    (v.putCell x y a).putCell x y b = v.putCell x y b := by
  simp only [putCell_eq, Vt.getRow]
  rw [getD_set_self _ _ _ _ hy]
  simp only [Array.setIfInBounds_setIfInBounds]

theorem mendRow_fixed {v : Vt} {x y : Nat} (h : ∀ j, PairOk (v.getRow y) j) :
    v.mendRow x y = v := by
  rw [mendRow_eq, Row.mendNear, mendAt_of_pairOk h, mendAt_of_pairOk h, mendAt_of_pairOk h,
    mendAt_of_pairOk h]
  unfold Vt.getRow
  rw [setIfInBounds_getD_self]

def markState (v : Vt) (x y : Nat) (ms : List Char) : Vt :=
  v.putCell x y { v.getCell x y with marks := ms }

theorem markState_self (v : Vt) (x y : Nat) : markState v x y (v.getCell x y).marks = v := by
  unfold markState
  rw [show { v.getCell x y with marks := (v.getCell x y).marks } = v.getCell x y from rfl, put_self]

theorem markState_at (v : Vt) (x y : Nat) (ms : List Char) (hy : y < v.grid.size)
    (hx : x < (v.getRow y).size) :
    (markState v x y ms).getCell x y = { v.getCell x y with marks := ms } :=
  getRow_putCell_self v x y _ hy hx

theorem markState_ne (v : Vt) (x y j : Nat) (ms : List Char) (hy : y < v.grid.size) (hj : j ≠ x) :
    (markState v x y ms).getCell j y = v.getCell j y := by
  change Row.at ((v.putCell x y _).getRow y) j = _
  rw [getRow_putCell_same _ _ _ _ hy]
  exact getD_set_ne _ x j _ default hj

theorem markState_width (v : Vt) (x y j : Nat) (ms : List Char) (hy : y < v.grid.size)
    (hx : x < (v.getRow y).size) :
    ((markState v x y ms).getCell j y).width = (v.getCell j y).width := by
  by_cases hj : j = x
  · subst j; rw [markState_at v x y ms hy hx]
  · rw [markState_ne v x y j ms hy hj]

theorem markState_mend {v : Vt} {x y : Nat} (ms : List Char) (hy : y < v.grid.size)
    (hx : x < (v.getRow y).size) (hpair : ∀ j, PairOk (v.getRow y) j)
    (hn : (v.getCell x y).width ≠ 0) {x0 : Nat} :
    (markState v x y ms).mendRow x0 y = markState v x y ms := by
  apply mendRow_fixed
  unfold markState
  rw [getRow_putCell_same _ _ _ _ hy]
  exact pairs_set hpair x _ hx rfl rfl hn

theorem markState_last (v : Vt) (x y : Nat) (ms : List Char) (l : Option Char) :
    { markState v x y ms with last := l } = markState { v with last := l } x y ms := rfl

theorem markState_row_ne (v : Vt) (x y z : Nat) (ms : List Char) (hz : z ≠ y) :
    (markState v x y ms).getRow z = v.getRow z := by
  unfold markState
  rw [putCell_eq]
  unfold Vt.getRow
  dsimp only
  rw [getD_set_ne _ _ _ _ _ hz]

/-- Whether a row keeps its pad before row `y` is the same before and after a mark joins a cell of
row `y`. -/
theorem padsBefore_markState (v : Vt) (x y : Nat) (ms : List Char) (r : Row) (hy : y < v.grid.size)
    (hx : x < (v.getRow y).size) :
    Ref.padsBefore r ((markState v x y ms).getRow y) = Ref.padsBefore r (v.getRow y) := by
  have h := markState_width v x y 0 ms hy hx
  unfold Vt.getCell at h
  unfold Ref.padsBefore
  rw [h]

/-- Rule A at row `y` commutes with a mark that joins a cell of row `y`. -/
theorem unpadAbove_markState (v : Vt) (x y : Nat) (ms : List Char) (on : Bool)
    (hy : y < v.grid.size) (hx : x < (v.getRow y).size) :
    Vt.unpadAbove (markState v x y ms) y on = markState (Vt.unpadAbove v y on) x y ms := by
  have he : (Vt.unpadAbove (markState v x y ms) y on).ends = (Vt.unpadAbove v y on).ends := by
    by_cases hy0 : y = 0
    · subst hy0
      show
        (if
              on && (0 : Nat) != 0 && v.rowEnd (0 - 1) == .padded &&
                !Ref.padsBefore ((markState v x 0 ms).getRow (0 - 1))
                    ((markState v x 0 ms).getRow 0) then
            setEndAt v.ends (0 - 1) .soft
          else v.ends) =
          if
              on && (0 : Nat) != 0 && v.rowEnd (0 - 1) == .padded &&
                !Ref.padsBefore (v.getRow (0 - 1)) (v.getRow 0) then
            setEndAt v.ends (0 - 1) .soft
          else v.ends
      simp only [bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · show
        (if
              on && y != 0 && v.rowEnd (y - 1) == .padded &&
                !Ref.padsBefore ((markState v x y ms).getRow (y - 1))
                    ((markState v x y ms).getRow y) then
            setEndAt v.ends (y - 1) .soft
          else v.ends) =
          if
              on && y != 0 && v.rowEnd (y - 1) == .padded &&
                !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) then
            setEndAt v.ends (y - 1) .soft
          else v.ends
      rw [markState_row_ne v x y (y - 1) ms (by omega), padsBefore_markState v x y ms _ hy hx]
  have hs : (Vt.unpadAbove (markState v x y ms) y on).sb = (Vt.unpadAbove v y on).sb := by
    by_cases hy0 : y = 0
    · subst hy0
      show
        v.sb.softenNewest
            (on && (0 : Nat) == 0 && v.altGrid.isNone && v.sb.newestPadded &&
              !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) ((markState v x 0 ms).getRow 0)) =
          v.sb.softenNewest
            (on && (0 : Nat) == 0 && v.altGrid.isNone && v.sb.newestPadded &&
              !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0))
      rw [padsBefore_markState v x 0 ms _ hy hx]
    · rw [sb_unpadAbove_ne _ _ _ hy0, sb_unpadAbove_ne _ _ _ hy0]
      rfl
  calc
    Vt.unpadAbove (markState v x y ms) y on =
        { markState v x y ms with
          ends := (Vt.unpadAbove (markState v x y ms) y on).ends,
          sb := (Vt.unpadAbove (markState v x y ms) y on).sb } :=
      rfl
    _ =
        { markState v x y ms with
          ends := (Vt.unpadAbove v y on).ends, sb := (Vt.unpadAbove v y on).sb } :=
      by rw [he, hs]
    _ = markState (Vt.unpadAbove v y on) x y ms := rfl

/-- A print that covers the last column of row `y` leaves the row ending soft or hard, never
padded. -/
theorem endOf_marginEnds (es : Array End) (rows y : Nat) :
    (endOf (marginEnds es rows y) rows y == .padded) = false := by
  unfold marginEnds
  split
  · rename_i h
    rw [endOf_setEndAt]
    by_cases h1 : y + 1 < rows
    · rw [ite_eq_left ⟨rfl, h1⟩]
      decide
    · rw [ite_eq_right (fun h' => h1 h'.2)]
      unfold endOf at h
      rw [ite_eq_right h1] at h
      exact absurd h (by decide)
  · rename_i h
    revert h
    cases endOf es rows y <;> decide

/-- A cell a repaint reproduces that takes columns takes one or two (`glyphWidth_le`). -/
theorem base_width {c : Cell} (hc : CellOk c) (hn : c.width ≠ 0) : c.width = 1 ∨ c.width = 2 := by
  have h := glyphWidth_le c.base c.marks
  rw [hc.width hn] at h
  omega

/-- A mark that joins the glyph at column `cx` (`Vt.markCol`) without widening it, below the cap,
adds itself to the glyph's marks and ends the rows as `Vt.markEnds` says. -/
theorem print_markCol {v : Vt} {m : Char} {cx : Nat} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false) (hcol : v.markCol = cx)
    (hcap : (v.getCell cx v.cursor.y).marks.length < 8) :
    v.print m =
      {
        (v.putCell cx v.cursor.y
              { v.getCell cx v.cursor.y with
                marks := (v.getCell cx v.cursor.y).marks ++ [m] }).mendRow
          cx v.cursor.y with
        last := if isFormatter m.toNat then none else v.last
        ends := v.markEnds cx } := by
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left
      (show (charWidth m == 0 || v.joinsFlag m) = true by rcases hw with h | h <;> simp [h]),
    ite_eq_right (show ¬(v.widens m = true) by simp [hwd])]
  unfold Vt.printMark
  simp only [hcol]
  rw [ite_eq_right (show ¬((v.getCell cx v.cursor.y).marks.length ≥ 8) from by omega)]
  split <;> rfl

/-- The column a mark joins (`Vt.markCol`) stays put when a mark joins a cell of the cursor's
row. -/
theorem markCol_markState (v : Vt) (x : Nat) (ms : List Char) (hy : v.cursor.y < v.grid.size)
    (hx : x < (v.getRow v.cursor.y).size) : (markState v x v.cursor.y ms).markCol = v.markCol := by
  have hcur : (markState v x v.cursor.y ms).cursor = v.cursor := rfl
  unfold Vt.markCol
  simp only [hcur, markState_width v x v.cursor.y _ ms hy hx]

/-- A mark added to the cell at column `x` of a marked state, with the row's repair, is the marked
state with one more mark. -/
theorem markState_mark (v : Vt) (x y : Nat) (ms : List Char) (m : Char) (hy : y < v.grid.size)
    (hx : x < (v.getRow y).size) (hpair : ∀ j, PairOk (v.getRow y) j)
    (hn : (v.getCell x y).width ≠ 0) :
    ((markState v x y ms).putCell x y
            { (markState v x y ms).getCell x y with
              marks := ((markState v x y ms).getCell x y).marks ++ [m] }).mendRow
        x y =
      markState v x y (ms ++ [m]) := by
  rw [markState_at v x y ms hy hx]
  change
    ((v.putCell x y { v.getCell x y with marks := ms }).putCell x y
            { v.getCell x y with marks := ms ++ [m] }).mendRow
        x y =
      _
  rw [put_twice v x y _ _ hy]
  exact markState_mend _ hy hx hpair hn

/-- A mark that joins the glyph at column `x` of a marked state, emittable, of no width or a flag's
second half, below the cap and without widening the glyph, joins the glyph's marks. -/
theorem print_mark_state (v : Vt) (x : Nat) (ms : List Char) (m : Char)
    (hy : v.cursor.y < v.grid.size) (hx : x < (v.getRow v.cursor.y).size)
    (hpair : ∀ j, PairOk (v.getRow v.cursor.y) j) (hn : (v.getCell x v.cursor.y).width ≠ 0)
    (h0 : v.g0Line = false) (h1 : v.g1Line = false) (hcol : v.markCol = x)
    (hw :
      charWidth m = 0 ∨
        Ref.regional m = true ∧
          (v.cursor.pending || v.cursor.x != 0) = true ∧
          Ref.regional (v.getCell x v.cursor.y).base = true ∧ ms = [])
    (hwd :
      ¬((v.getCell x v.cursor.y).width = 1 ∧
          Ref.glyphWidth (v.getCell x v.cursor.y).base (ms ++ [m]) = 2))
    (hem : Emittable m) (hcap : ms.length < 8) :
    (markState v x v.cursor.y ms).print m =
      markState
        { v with
          last := if isFormatter m.toNat then none else v.last, ends := v.markEnds x }
        x v.cursor.y (ms ++ [m]) := by
  have hcur : (markState v x v.cursor.y ms).cursor = v.cursor := rfl
  have hat := markState_at v x v.cursor.y ms hy hx
  have hcol' : (markState v x v.cursor.y ms).markCol = x :=
    (markCol_markState v x ms hy hx).trans hcol
  have hpc : (markState v x v.cursor.y ms).printChar m = m := printChar_id_of_ascii h0 h1 hem
  have hw' : charWidth m = 0 ∨ (markState v x v.cursor.y ms).joinsFlag m = true := by
    rcases hw with h | ⟨hr, hpx, hb, hms⟩
    · exact Or.inl h
    · right
      subst hms
      unfold Vt.joinsFlag
      simp only [hcur, hcol', hat, hr, hpx, hb, List.isEmpty_nil, Bool.and_self]
  have hwd' : (markState v x v.cursor.y ms).widens m = false := by
    unfold Vt.widens
    simp only [hcur, hcol', hat]
    apply Bool.eq_false_iff.mpr
    intro hne
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hne
    exact hwd ⟨hne.1.2, hne.2⟩
  have hcap' : ((markState v x v.cursor.y ms).getCell x v.cursor.y).marks.length < 8 := by
    rw [hat]; exact hcap
  rw [print_markCol hpc hw' hwd' hcol' hcap', hcur,
    markState_mark v x v.cursor.y ms m hy hx hpair hn]
  rfl

/-- The states a marked state of `v` at column `x` of row `y` with marks `ms` stands for: they
differ from it only in the character REP repeats and in how the rows and the history's rows
end. -/
def Marked (v : Vt) (x y : Nat) (ms : List Char) (u : Vt) : Prop :=
  ∃ (l : Option Char) (es se : Array End),
    u =
      markState
        { v with
          last := l, ends := es, sb := { v.sb with ends := se } }
        x y ms

/-- A state with a marked state's grid, otherwise the source state but for the character REP
repeats and how its rows and the history's rows end, is marked. -/
theorem marked_grid {V : Vt} {x y : Nat} {ms : List Char} {u : Vt}
    (hgrid : u.grid = (markState V x y ms).grid)
    (hrest :
      { u with grid := V.grid } =
        { V with
          last := u.last, ends := u.ends, sb := { V.sb with ends := u.sb.ends } }) :
    Marked V x y ms u :=
  ⟨u.last, u.ends, u.sb.ends,
    (congrArg (fun g => { u with grid := g }) hgrid).trans
      (congrArg (fun s : Vt => { s with grid := (markState V x y ms).grid }) hrest)⟩

/-- A state whose cell holds no marks is its own marked state with none. -/
theorem markState_nil (v : Vt) (x y : Nat) (h : (v.getCell x y).marks = []) :
    markState v x y [] = v := by
  have e := markState_self v x y
  rwa [h] at e

/-- The source state but for the character REP repeats and how its rows and the history's rows
end is marked with no marks when its cell holds none. -/
theorem marked_nil {V : Vt} {x y : Nat} {u : Vt} (hm : (V.getCell x y).marks = [])
    (hu :
      u =
        { V with
          last := u.last, ends := u.ends, sb := { V.sb with ends := u.sb.ends } }) :
    Marked V x y [] u :=
  ⟨u.last, u.ends, u.sb.ends,
    hu.trans
      (markState_nil
          { V with
            last := u.last, ends := u.ends, sb := { V.sb with ends := u.sb.ends } }
          x y hm).symm⟩

/-- A mark that joins the glyph at column `x` of a marked state, emittable, of no width or a flag's
second half, below the cap and without widening the glyph, keeps the state marked, with itself
among the marks. -/
theorem print_mark {V : Vt} {x : Nat} {ms : List Char} {m : Char} {u : Vt}
    (hy : V.cursor.y < V.grid.size) (hx : x < (V.getRow V.cursor.y).size)
    (hpair : ∀ j, PairOk (V.getRow V.cursor.y) j) (hn : (V.getCell x V.cursor.y).width ≠ 0)
    (h0 : V.g0Line = false) (h1 : V.g1Line = false) (hcol : V.markCol = x)
    (hw :
      charWidth m = 0 ∨
        Ref.regional m = true ∧
          (V.cursor.pending || V.cursor.x != 0) = true ∧
          Ref.regional (V.getCell x V.cursor.y).base = true ∧ ms = [])
    (hwd :
      ¬((V.getCell x V.cursor.y).width = 1 ∧
          Ref.glyphWidth (V.getCell x V.cursor.y).base (ms ++ [m]) = 2))
    (hem : Emittable m) (hcap : ms.length < 8) (hu : Marked V x V.cursor.y ms u) :
    Marked V x V.cursor.y (ms ++ [m]) (u.print m) := by
  obtain ⟨l, es, se, rfl⟩ := hu
  exact
    ⟨_, _, se,
      print_mark_state
        { V with
          last := l, ends := es, sb := { V.sb with ends := se } }
        x ms m hy hx hpair hn h0 h1 hcol hw hwd hem hcap⟩

/-- Marks that each keep a marked state marked, with themselves among the marks, keep it marked,
with all of them among the marks. -/
theorem print_marks (v : Vt) (x y : Nat) :
    ∀ (rest ms : List Char) (u : Vt),
      (∀ (pre post : List Char) (m : Char) (u' : Vt),
          pre ++ m :: post = rest →
            Marked v x y (ms ++ pre) u' → Marked v x y (ms ++ pre ++ [m]) (u'.print m)) →
        Marked v x y ms u → Marked v x y (ms ++ rest) (rest.foldl (fun u m => u.print m) u) := by
  intro rest
  induction rest with
  | nil =>
    intro ms u _ hu
    simpa using hu
  | cons m rest ih =>
    intro ms u hstep hu
    have h1 := hstep [] rest m u rfl (by simpa using hu)
    have h2 :=
      ih (ms ++ [m]) (u.print m)
        (fun pre post m' u' he hu' => by
          have := hstep (m :: pre) post m' u' (by rw [List.cons_append, he]) (by simpa using hu')
          simpa using this)
        (by simpa using h1)
    simpa using h2

/-- A mark among the marks a glyph keeps is emittable, and of no width but as the first of them
after a regional base. -/
theorem marksOk_split {b m : Char} {pre post : List Char} (h : MarksOk b (pre ++ m :: post)) :
    Emittable m ∧ (charWidth m = 0 ∨ Ref.regional b = true ∧ Ref.regional m = true ∧ pre = []) := by
  cases pre with
  | nil => exact ⟨h.1, h.2.1.elim Or.inl (fun h' => Or.inr ⟨h'.1, h'.2, rfl⟩)⟩
  | cons _ pre =>
    have hm := h.2.2 m (List.mem_append_right pre List.mem_cons_self)
    exact ⟨hm.2, Or.inl hm.1⟩

/-- A character in a list splits it at its first occurrence. -/
theorem split_first (a : Char) : ∀ l : List Char, a ∈ l → ∃ s t, l = s ++ a :: t ∧ a ∉ s
  | [], h => nomatch h
  | b :: l, h => by
    by_cases hb : b = a
    · exact ⟨[], l, by rw [hb, List.nil_append], fun h' => nomatch h'⟩
    · obtain ⟨s, t, hl, hs⟩ := split_first a l ((List.mem_cons.1 h).resolve_left (Ne.symm hb))
      refine ⟨b :: s, t, by rw [hl, List.cons_append], fun h' => ?_⟩
      rcases List.mem_cons.1 h' with e | e
      · exact hb e.symm
      · exact hs e

/-- A run of the marks a glyph keeps, printed in turn after the marks before it, keeps the state
marked, with the run among the marks, when the glyph does not widen. -/
theorem print_phase (V : Vt) (x : Nat) (b : Char) (full ms rest tail : List Char) (u : Vt)
    (hfull : MarksOk b full) (hlen : full.length ≤ 8) (hsplit : full = ms ++ rest ++ tail)
    (hy : V.cursor.y < V.grid.size) (hx : x < (V.getRow V.cursor.y).size)
    (hpair : ∀ j, PairOk (V.getRow V.cursor.y) j) (hn : (V.getCell x V.cursor.y).width ≠ 0)
    (hb : (V.getCell x V.cursor.y).base = b) (h0 : V.g0Line = false) (h1 : V.g1Line = false)
    (hcol : V.markCol = x) (hpx : (V.cursor.pending || V.cursor.x != 0) = true)
    (hnarrow : (V.getCell x V.cursor.y).width = 1 → Ref.width b ≠ 2 ∧ '\uFE0F' ∉ ms ++ rest)
    (hu : Marked V x V.cursor.y ms u) :
    Marked V x V.cursor.y (ms ++ rest) (rest.foldl (fun v m => v.print m) u) := by
  subst hsplit
  subst hb
  refine print_marks V x V.cursor.y rest ms u (fun pre post m u' he hu' => ?_) hu
  have hs : ms ++ rest ++ tail = (ms ++ pre) ++ m :: (post ++ tail) := by
    rw [← he]; simp
  rw [hs] at hfull hlen
  obtain ⟨hem, hw⟩ := marksOk_split hfull
  refine print_mark hy hx hpair hn h0 h1 hcol ?_ ?_ hem ?_ hu'
  · rcases hw with hw | ⟨hr, hm, hpre⟩
    · exact Or.inl hw
    · exact Or.inr ⟨hm, hpx, hr, hpre⟩
  · rintro ⟨hw1, hg2⟩
    obtain ⟨hw2, hv⟩ := hnarrow hw1
    have hv' : '\uFE0F' ∉ ms ++ pre ++ [m] := fun hin =>
      hv
        (by
          rw [← he, show ms ++ (pre ++ m :: post) = ms ++ pre ++ [m] ++ post by simp]
          exact List.mem_append_left post hin)
    have hg :
      Ref.glyphWidth (V.getCell x V.cursor.y).base (ms ++ pre ++ [m]) =
        Ref.width (V.getCell x V.cursor.y).base := by
      unfold Ref.glyphWidth
      exact ite_eq_right (fun h => hv' h.2)
    exact hw2 (hg.symm.trans hg2)
  · simp only [List.length_append, List.length_cons] at hlen ⊢
    omega

/-- Reprinting the base of a margin glyph that does not join a flag holds the cursor at the margin,
arming the wrap under autowrap, leaves REP its character, and ends a row that ended with a pad soft
(`marginEnds`). -/
theorem print_base (w : Vt) (hg : Good w) (hr : Renderable w) (h0 : w.g0Line = false)
    (h1 : w.g1Line = false) (hins : w.modes.insert = false) (hpend : w.cursor.pending = false)
    (hp : (w.getCell w.cursor.x w.cursor.y).pen = w.pen)
    (hwidth : (w.getCell w.cursor.x w.cursor.y).width ≠ 0)
    (hmargin : w.cursor.x + (w.getCell w.cursor.x w.cursor.y).width = w.cols)
    (hcw :
      charWidth (w.getCell w.cursor.x w.cursor.y).base = (w.getCell w.cursor.x w.cursor.y).width)
    (hj : w.joinsFlag (w.getCell w.cursor.x w.cursor.y).base = false) :
    w.print (w.getCell w.cursor.x w.cursor.y).base =
      Vt.unpadAbove
        (markState
          { w with
            cursor :=
              { w.cursor with
                x := w.cols - 1, pending := true, armed := w.modes.wrap },
            last := some (printableChar (w.getCell w.cursor.x w.cursor.y).base),
            ends := marginEnds w.ends w.rows w.cursor.y }
          w.cursor.x w.cursor.y [])
        w.cursor.y := by
  let c := w.getCell w.cursor.x w.cursor.y
  have hc := cellOk_getCell hr w.cursor.x w.cursor.y
  have hpc : w.printChar c.base = c.base := printChar_id_of_ascii h0 h1 hc.base
  have hy : w.cursor.y < w.grid.size := by
    rw [hr.main.1]; exact hg.curY
  have hx : w.cursor.x < (w.getRow w.cursor.y).size := by
    rw [(rowOk_getRow hr w.cursor.y).size]
    exact hg.curX
  have hpair := (rowOk_getRow hr w.cursor.y).pairs
  have harm : w.cursor.armed = false := by
    cases e : w.cursor.armed
    · rfl
    · simp [hg.armHeld e] at hpend
  have hclear : w.clearPending = w := by
    have hc :
      ({ w.cursor with
            pending := false, armed := false } :
          Cursor) =
        w.cursor := by
      show
        Cursor.mk w.cursor.x w.cursor.y false false =
          Cursor.mk w.cursor.x w.cursor.y w.cursor.pending w.cursor.armed
      rw [hpend, harm]
    unfold Vt.clearPending
    rw [hc]
  have hmar : w.cols ≤ w.cursor.x + c.width := Nat.le_of_eq hmargin.symm
  have hadv :
    (markState w w.cursor.x w.cursor.y []).printAdvance c.width =
      markState
        { w with
          cursor :=
            { w.cursor with
              x := w.cols - 1, pending := true, armed := w.modes.wrap },
          ends := marginEnds w.ends w.rows w.cursor.y }
        w.cursor.x w.cursor.y [] := by
    have he :
      ((markState w w.cursor.x w.cursor.y []).printEnds c.width).ends =
        marginEnds w.ends w.rows w.cursor.y :=
      printEnds_margin (u := markState w w.cursor.x w.cursor.y []) hins hmar
    have hm' :
      (markState w w.cursor.x w.cursor.y []).cursor.x + c.width ≥
        (markState w w.cursor.x w.cursor.y []).cols :=
      hmar
    unfold Vt.printAdvance
    dsimp only
    rw [ite_eq_left hm', he]
    have ha : (markState w w.cursor.x w.cursor.y []).cursor.armed = false := harm
    rw [ha, Bool.or_false]
    rfl
  rcases base_width hc hwidth with hw | hw
  · have hcell :
      ({ base := c.base, marks := [], width := 1, pen := w.pen } : Cell) = { c with marks := [] } :=
      Cell.ext rfl rfl hw.symm hp.symm
    rw [print_narrow_eq hpc (hcw.trans hw) hins harm, hclear, hcell]
    change
      {
          Vt.unpadAbove
            (((markState w w.cursor.x w.cursor.y []).mendRow w.cursor.x w.cursor.y).printAdvance 1)
            w.cursor.y with
          last := some (printableChar c.base) } =
        _
    rw [markState_mend [] hy hx hpair hwidth]
    rw [hw] at hadv
    rw [hadv]
    rfl
  · have hfit : w.cursor.x + 1 < w.cols := by omega
    have hcell :
      ({ base := c.base, marks := [], width := 2, pen := w.pen } : Cell) = { c with marks := [] } :=
      Cell.ext rfl rfl hw.symm hp.symm
    have hshadow :
      (markState w w.cursor.x w.cursor.y []).getCell (w.cursor.x + 1) w.cursor.y =
        Cell.shadow c := by
      rw [markState_ne w w.cursor.x w.cursor.y (w.cursor.x + 1) [] hy (by omega)]
      exact (hpair w.cursor.x).1 hw
    rw [print_wide_eq hpc (hcw.trans hw) hins harm hfit hj, hclear, hcell]
    change
      {
          Vt.unpadAbove
            ((((markState w w.cursor.x w.cursor.y []).putCell (w.cursor.x + 1) w.cursor.y
                      (Cell.shadow c)).mendRow
                  w.cursor.x w.cursor.y).printAdvance
              2)
            w.cursor.y with
          last := some (printableChar c.base) } =
        _
    rw [← hshadow, put_self, markState_mend [] hy hx hpair hwidth]
    rw [hw] at hadv
    rw [hadv]
    rfl

/-- Two rows of one size that agree at every column are equal. -/
theorem row_ext {r s : Row} (hs : r.size = s.size) (h : ∀ j, r.at j = s.at j) : r = s := by
  refine Array.ext hs (fun j h1 h2 => ?_)
  have g1 : r.getD j default = r[j] := by
    rw [Array.getD, dite_eq_left h1]
    rfl
  have g2 : s.getD j default = s[j] := by
    rw [Array.getD, dite_eq_left h2]
    rfl
  exact g1.symm.trans ((h j).trans g2)

/-- A print's repair after a write at column `x` of a row whose pairs are whole, where column `x`
holds no shadow, leaves every column but `x` and `x + 1` as the row held it. -/
theorem mendNear_far (row : Row) (x : Nat) (n : Cell) (hpair : ∀ j, PairOk row j)
    (hcells : ∀ j, CellOk (row.at j)) (hx0 : (row.at x).width ≠ 0) :
    ∀ j, j ≠ x → j ≠ x + 1 → Row.at (Row.mendNear (row.setIfInBounds x n) x) j = row.at j := by
  intro j hj hj1
  have hne : ∀ k, k ≠ x → Row.at (row.setIfInBounds x n) k = row.at k := fun k hk =>
    getD_set_ne row x k n default hk
  have hle : (row.at j).width ≤ 2 := by
    by_cases h0 : (row.at j).width = 0
    · omega
    · have h := glyphWidth_le (row.at j).base (row.at j).marks
      rw [(hcells j).width h0] at h
      exact h
  rcases Nat.lt_or_ge (row.at j).width 1 with hw | hw
  · have h0 : (row.at j).width = 0 := by omega
    obtain ⟨hj0, hw2⟩ := (hpair j).2 h0
    have hjm : j - 1 ≠ x := by omega
    have hk :=
      (mend_keeps_wide (x0 := x) (row.setIfInBounds x n) (j - 1)
          (by
            rw [hne _ hjm]; exact hw2)
          (by
            rw [hne (j - 1 + 1) (by omega), hne _ hjm]; exact (hpair (j - 1)).1 hw2)).2
    rw [show j - 1 + 1 = j by omega] at hk
    rw [hk, hne j hj]
  · rcases Nat.lt_or_ge (row.at j).width 2 with hw' | hw'
    · rw [mend_keeps_narrow (row.setIfInBounds x n) j
          (by
            rw [hne j hj]; omega),
        hne j hj]
    · have h2 : (row.at j).width = 2 := by omega
      have hs := (hpair j).1 h2
      have hj1' : j + 1 ≠ x := by
        intro e
        subst e
        exact hx0 (congrArg Cell.width hs)
      rw [(mend_keeps_wide (x0 := x) (row.setIfInBounds x n) j
            (by
              rw [hne j hj]; exact h2)
            (by
              rw [hne _ hj1', hne j hj]; exact hs)).1,
        hne j hj]

/-- A write at column `x` of a row that differs from `row` at most at columns `x` and `x + 1`,
overwritten by the glyph `g` with its shadow after it, is `row` with `g` at `x`, when `row` holds
there a wide glyph in `g`'s pen. -/
theorem widen_row_core (row M : Row) (x : Nat) (n1 g : Cell) (hMs : M.size = row.size)
    (hMf : ∀ j, j ≠ x → j ≠ x + 1 → M.at j = row.at j) (hpair : ∀ j, PairOk row j)
    (h2 : (row.at x).width = 2) (hx1 : x + 1 < row.size) (hgp : g.pen = (row.at x).pen) :
    ((M.setIfInBounds x n1).setIfInBounds x g).setIfInBounds (x + 1) (Cell.shadow g) =
      row.setIfInBounds x g := by
  rw [Array.setIfInBounds_setIfInBounds]
  refine row_ext (by simp [hMs]) (fun j => ?_)
  by_cases hj1 : j = x + 1
  · rw [hj1]
    have e1 :
      Row.at ((M.setIfInBounds x g).setIfInBounds (x + 1) (Cell.shadow g)) (x + 1) =
        Cell.shadow g :=
      getD_set_self _ _ _ _
        (by
          simp [hMs]; omega)
    have e2 : Row.at (row.setIfInBounds x g) (x + 1) = row.at (x + 1) :=
      getD_set_ne _ _ _ _ _ (by omega)
    rw [e1, e2, (hpair x).1 h2]
    exact shadow_congr hgp
  · by_cases hj : j = x
    · rw [hj]
      have e1 :
        Row.at ((M.setIfInBounds x g).setIfInBounds (x + 1) (Cell.shadow g)) x =
          Row.at (M.setIfInBounds x g) x :=
        getD_set_ne _ _ _ _ _ (by omega)
      have e2 : Row.at (M.setIfInBounds x g) x = g := getD_set_self _ _ _ _ (by omega)
      have e3 : Row.at (row.setIfInBounds x g) x = g := getD_set_self _ _ _ _ (by omega)
      rw [e1, e2, e3]
    · have e1 :
        Row.at ((M.setIfInBounds x g).setIfInBounds (x + 1) (Cell.shadow g)) j =
          Row.at (M.setIfInBounds x g) j :=
        getD_set_ne _ _ _ _ _ hj1
      have e2 : Row.at (M.setIfInBounds x g) j = M.at j := getD_set_ne _ _ _ _ _ hj
      have e3 : Row.at (row.setIfInBounds x g) j = row.at j := getD_set_ne _ _ _ _ _ hj
      rw [e1, e2, e3]
      exact hMf j hj hj1

/-- A narrow write at column `x` of a row whose pairs are whole and whose column `x` holds a wide
glyph, its repair, two writes at `x` and the shadow of the second after it, with the repair, give
the row with that second write at `x`, when it is wide in the glyph's pen. -/
theorem widen_row (row : Row) (x : Nat) (n0 n1 g : Cell) (hpair : ∀ j, PairOk row j)
    (hcells : ∀ j, CellOk (row.at j)) (h2 : (row.at x).width = 2) (hx1 : x + 1 < row.size)
    (hg2 : g.width = 2) (hgp : g.pen = (row.at x).pen) :
    Row.mendNear
        ((((Row.mendNear (row.setIfInBounds x n0) x).setIfInBounds x n1).setIfInBounds x
              g).setIfInBounds
          (x + 1) (Cell.shadow g))
        x =
      row.setIfInBounds x g := by
  have hT := pairs_set hpair x g (by omega) (hg2.trans h2.symm) hgp (by omega)
  rw [widen_row_core row (Row.mendNear (row.setIfInBounds x n0) x) x n1 g
      (by rw [size_mendNear, Array.size_setIfInBounds])
      (mendNear_far row x n0 hpair hcells (by omega)) hpair h2 hx1 hgp,
    Row.mendNear, mendAt_of_pairOk hT, mendAt_of_pairOk hT, mendAt_of_pairOk hT,
    mendAt_of_pairOk hT]

/-- Row `y` of a state whose grid is `G` with row `y`, inside `G`, set to `r` is `r`. -/
theorem getRow_of_grid {a : Vt} {G : Array Row} {y : Nat} {r : Row}
    (ha : a.grid = G.setIfInBounds y r) (hy : y < G.size) : a.getRow y = r := by
  unfold Vt.getRow
  rw [ha]
  exact getD_set_self _ _ _ _ hy

/-- A cell written to row `y` of such a state is written to `r`. -/
theorem grid_putCell_of {a : Vt} {G : Array Row} {y : Nat} {r : Row} (x : Nat) (c : Cell)
    (ha : a.grid = G.setIfInBounds y r) (hy : y < G.size) :
    (a.putCell x y c).grid = G.setIfInBounds y (r.setIfInBounds x c) := by
  rw [putCell_eq]
  show a.grid.setIfInBounds y ((a.getRow y).setIfInBounds x c) = _
  rw [getRow_of_grid ha hy, ha, Array.setIfInBounds_setIfInBounds]

/-- A print's repair of row `y` of such a state repairs `r`. -/
theorem grid_mendRow_of {a : Vt} {G : Array Row} {y : Nat} {r : Row} (x : Nat)
    (ha : a.grid = G.setIfInBounds y r) (hy : y < G.size) :
    (a.mendRow x y).grid = G.setIfInBounds y (r.mendNear x) := by
  rw [mendRow_eq]
  show a.grid.setIfInBounds y ((a.getRow y).mendNear x) = _
  rw [getRow_of_grid ha hy, ha, Array.setIfInBounds_setIfInBounds]

/-- A marked state of such a state writes its cell to `r`. -/
theorem grid_markState_of {a : Vt} {G : Array Row} {y : Nat} {r : Row} (x : Nat) (ms : List Char)
    (ha : a.grid = G.setIfInBounds y r) (hy : y < G.size) :
    (markState a x y ms).grid =
      G.setIfInBounds y (r.setIfInBounds x { a.getCell x y with marks := ms }) :=
  grid_putCell_of x _ ha hy

/-- A glyph and its shadow written to row `y` of such a state, with the row's repair, are written
to `r`, which is repaired. -/
theorem grid_widen {a : Vt} {G : Array Row} {y : Nat} {r : Row} (x : Nat) (g : Cell)
    (ha : a.grid = G.setIfInBounds y r) (hy : y < G.size) :
    (((a.putCell x y g).putCell (x + 1) y (Cell.shadow g)).mendRow x y).grid =
      G.setIfInBounds y
        (Row.mendNear ((r.setIfInBounds x g).setIfInBounds (x + 1) (Cell.shadow g)) x) :=
  grid_mendRow_of x (grid_putCell_of (x + 1) _ (grid_putCell_of x g ha hy) hy) hy

/-- With no wrap pending, one column past a glyph that takes columns at column `t`, a mark joins
column `t`. -/
theorem markCol_settled {v : Vt} {t : Nat} (hp : v.cursor.pending = false) (ht : v.cursor.x = t + 1)
    (hw : (v.getCell t v.cursor.y).width ≠ 0) : v.markCol = t := by
  unfold Vt.markCol
  simp only [hp, ht, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact absurd h.1 hw
  · rfl

/-- The cell a narrow reprint writes for the glyph at the cursor: its base alone, one column wide,
in the cursor's pen. -/
def narrowCell (w : Vt) : Cell :=
  { base := (w.getCell w.cursor.x w.cursor.y).base, marks := [], width := 1, pen := w.pen }

/-- The state a narrow reprint of the glyph at the cursor reaches before the margin: its base alone
there (`narrowCell`), the row repaired, and the cursor past it. -/
def narrowState (w : Vt) : Vt :=
  { (w.putCell w.cursor.x w.cursor.y (narrowCell w)).mendRow w.cursor.x w.cursor.y with
    cursor :=
      { w.cursor with
        x := w.cursor.x + 1, pending := false, armed := false } }

/-- The narrow state but for the character REP repeats and how its rows and the history's rows
end. -/
def narrowAs (w : Vt) (l : Option Char) (es se : Array End) : Vt :=
  { narrowState w with
    last := l, ends := es, sb := { (narrowState w).sb with ends := se } }

/-- The state with the cursor held at the margin, its wrap armed under autowrap. -/
def marginState (w : Vt) : Vt :=
  { w with
    cursor :=
      { w.cursor with
        x := w.cols - 1, pending := true, armed := w.modes.wrap } }

/-- A narrow reprint of the base of the glyph at the cursor, before the margin, reaches the narrow
state with no marks. -/
theorem print_narrow_base (w : Vt) (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hins : w.modes.insert = false) (hpend : w.cursor.pending = false)
    (harm : w.cursor.armed = false) (hem : Emittable (w.getCell w.cursor.x w.cursor.y).base)
    (hw1 : charWidth (w.getCell w.cursor.x w.cursor.y).base = 1) (hfit : w.cursor.x + 1 < w.cols)
    (hy : w.cursor.y < w.grid.size) (hx : w.cursor.x < (w.getRow w.cursor.y).size) :
    Marked (narrowState w) w.cursor.x w.cursor.y []
      (w.print (w.getCell w.cursor.x w.cursor.y).base) := by
  have hpc := printChar_id_of_ascii (v := w) h0 h1 hem
  have hclear : w.clearPending = w := by
    have hc :
      ({ w.cursor with
            pending := false, armed := false } :
          Cursor) =
        w.cursor := by
      show
        Cursor.mk w.cursor.x w.cursor.y false false =
          Cursor.mk w.cursor.x w.cursor.y w.cursor.pending w.cursor.armed
      rw [hpend, harm]
    unfold Vt.clearPending
    rw [hc]
  have hn : (narrowState w).getCell w.cursor.x w.cursor.y = narrowCell w :=
    getCell_write_mendRow_narrow w w.cursor.x w.cursor.y (narrowCell w) rfl hy hx
  rw [print_narrow_eq hpc hw1 hins harm, hclear, frame_printAdvance,
    cursor_printAdvance_lt _ _ (by exact hfit)]
  exact marked_nil (congrArg Cell.marks hn) rfl

/-- The states that agree with `V` but in their grid, their cursor, the character REP repeats, and
how their rows and the history's rows end. -/
def Framed (V u : Vt) : Prop :=
  ∃ (g : Array Row) (c : Cursor) (l : Option Char) (e se : Array End),
    u =
      { V with
        grid := g, cursor := c, last := l, ends := e, sb := { V.sb with ends := se } }

/-- A framed state's screen is as wide as its frame's. -/
theorem framed_cols {V u : Vt} (h : Framed V u) : u.cols = V.cols := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  rfl

/-- A framed state has its frame's modes. -/
theorem framed_modes {V u : Vt} (h : Framed V u) : u.modes = V.modes := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  rfl

/-- A framed state reads G0 as its frame does. -/
theorem framed_g0Line {V u : Vt} (h : Framed V u) : u.g0Line = V.g0Line := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  rfl

/-- A framed state reads G1 as its frame does. -/
theorem framed_g1Line {V u : Vt} (h : Framed V u) : u.g1Line = V.g1Line := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  rfl

/-- Writing a cell keeps a state framed. -/
theorem framed_putCell {V u : Vt} (x y : Nat) (c : Cell) (h : Framed V u) :
    Framed V (u.putCell x y c) := by
  obtain ⟨g, c', l, e, se, rfl⟩ := h
  exact ⟨_, c', l, e, se, rfl⟩

/-- Repairing a row keeps a state framed. -/
theorem framed_mendRow {V u : Vt} (x y : Nat) (h : Framed V u) : Framed V (u.mendRow x y) := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  exact ⟨_, c, l, e, se, rfl⟩

/-- Moving the cursor and setting how the rows end keeps a state framed. -/
theorem framed_cursorEnds {V u : Vt} (c : Cursor) (e : Array End) (h : Framed V u) :
    Framed V
      { u with
        cursor := c, ends := e } := by
  obtain ⟨g, c', l, e', se, rfl⟩ := h
  exact ⟨g, c, l, e, se, rfl⟩

/-- Softening the row above keeps a state framed. -/
theorem framed_unpadAbove {V u : Vt} (y : Nat) (on : Bool) (h : Framed V u) :
    Framed V (u.unpadAbove y on) := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  exact ⟨g, c, l, _, _, rfl⟩

/-- A state framed by `w` is framed by `w` with the cursor at the margin. -/
theorem framed_margin {w u : Vt} (h : Framed w u) : Framed (marginState w) u := by
  obtain ⟨g, c, l, e, se, rfl⟩ := h
  exact ⟨g, c, l, e, se, rfl⟩

/-- A marked state of a framed state is framed. -/
theorem framed_markState {V u : Vt} (x y : Nat) (ms : List Char) (h : Framed V u) :
    Framed V (markState u x y ms) := framed_putCell x y _ h

/-- The narrow state, as it may differ, is framed by the state it reprints. -/
theorem framed_narrowAs (w : Vt) (l : Option Char) (es se : Array End) :
    Framed w (narrowAs w l es se) :=
  ⟨(narrowAs w l es se).grid, (narrowAs w l es se).cursor, l, es, se, rfl⟩

/-- A state framed by `V`, with `V`'s cursor and the grid of the marked state of `V` with marks
`ms`, is marked. -/
theorem marked_of_framed {V : Vt} {x y : Nat} {ms : List Char} {u : Vt} (hf : Framed V u)
    (hg : u.grid = (markState V x y ms).grid) (hc : u.cursor = V.cursor) : Marked V x y ms u := by
  obtain ⟨g, c, l, e, se, rfl⟩ := hf
  have hg' : g = (markState V x y ms).grid := hg
  have hc' : c = V.cursor := hc
  subst hg' hc'
  exact ⟨l, e, se, rfl⟩

/-- A marked state stays marked when REP is left nothing to repeat. -/
theorem marked_lastNone {V : Vt} {x y : Nat} {ms : List Char} {u : Vt} (h : Marked V x y ms u) :
    Marked V x y ms { u with last := none } := by
  obtain ⟨l, es, se, rfl⟩ := h
  exact ⟨none, es, se, rfl⟩

/-- A mark of no width that widens the glyph it joins (`Vt.widens`) prints as `Vt.printWiden`
does, and leaves REP nothing to repeat when it is a format character. -/
theorem print_widens {v : Vt} {c : Char} (hpc : v.printChar c = c) (hz : charWidth c = 0)
    (hwid : v.widens c = true) :
    v.print c =
      if isFormatter c.toNat then { v.printWiden c with last := none } else v.printWiden c := by
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left (show (charWidth c == 0 || v.joinsFlag c) = true by simp [hz]), ite_eq_left hwid]

/-- A mark that widens the glyph at column `t` (`Vt.markCol`) of a screen too narrow to hold it
before the last column lays the glyph two columns wide with the mark among its marks, at the
margin with a wrap pending. -/
theorem printWiden_eq {v : Vt} {c : Char} {t y : Nat} (hcol : v.markCol = t) (hyc : v.cursor.y = y)
    (hfit : t + 1 < v.cols) (hge : v.cols ≤ t + 2) :
    v.printWiden c =
      Vt.unpadAbove
        {
          ((v.putCell t y
                    { v.getCell t y with
                      marks := (v.getCell t y).marks ++ [c], width := 2 }).putCell
                (t + 1) y
                (Cell.shadow
                  { v.getCell t y with
                    marks := (v.getCell t y).marks ++ [c], width := 2 })).mendRow
            t y with
          cursor :=
            { v.cursor with
              x := v.cols - 1, pending := true, armed := v.modes.wrap },
          ends := if v.rowEnd y == .padded then setEndAt v.ends y .soft else v.ends }
        y := by
  subst hyc
  unfold Vt.printWiden
  simp only [hcol]
  rw [ite_eq_left hfit]
  unfold Vt.layWide
  dsimp only
  rw [ite_eq_left (show t + 2 ≥ v.cols by omega)]
  rw [Bool.or_false]
  rfl

/-- The cursor at the margin with a wrap pending, set from a state whose cursor stands one column
past `w`'s and whose screen is as wide as `w`'s, is `w`'s cursor at the margin. -/
theorem cursor_margin {U w : Vt}
    (hU :
      U.cursor =
        { w.cursor with
          x := w.cursor.x + 1, pending := false, armed := false })
    (hc : U.cols = w.cols) (hm : U.modes = w.modes) :
    ({ U.cursor with
          x := U.cols - 1, pending := true, armed := U.modes.wrap } :
        Cursor) =
      { w.cursor with
        x := w.cols - 1, pending := true, armed := w.modes.wrap } := by
  rw [hU, hc, hm]

/-- VS16 printed on a state framed by `w`, whose cursor stands one column past the narrow reprint
of the glyph at `w`'s cursor with the marks `pre`, lays the glyph two columns wide again, at the
margin with a wrap pending. -/
theorem vs16_core (w U : Vt) (m : Char) (pre : List Char) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hp : (w.getCell w.cursor.x w.cursor.y).pen = w.pen)
    (h2 : (w.getCell w.cursor.x w.cursor.y).width = 2) (hmargin : w.cursor.x + 2 = w.cols)
    (hz : charWidth m = 0) (hem : Emittable m) (hpre : pre.length < 8)
    (hwg : Ref.glyphWidth (w.getCell w.cursor.x w.cursor.y).base (pre ++ [m]) = 2) (hF : Framed w U)
    (hUcur :
      U.cursor =
        { w.cursor with
          x := w.cursor.x + 1, pending := false, armed := false })
    (hUg :
      U.grid =
        w.grid.setIfInBounds w.cursor.y
          ((Row.mendNear ((w.getRow w.cursor.y).setIfInBounds w.cursor.x (narrowCell w))
                w.cursor.x).setIfInBounds
            w.cursor.x { narrowCell w with marks := pre }))
    (hUc : U.getCell w.cursor.x w.cursor.y = { narrowCell w with marks := pre }) :
    Marked (marginState w) w.cursor.x w.cursor.y (pre ++ [m]) (U.print m) := by
  have hy : w.cursor.y < w.grid.size := by
    rw [hr.main.1]; exact hg.curY
  have hrow := rowOk_getRow hr w.cursor.y
  have hx1 : w.cursor.x + 1 < (w.getRow w.cursor.y).size := by
    rw [hrow.size]; omega
  have hw0 : w.grid = w.grid.setIfInBounds w.cursor.y (w.getRow w.cursor.y) :=
    (setIfInBounds_getD_self w.grid w.cursor.y (blankRow w.cols w.pen)).symm
  have hcols : U.cols = w.cols := framed_cols hF
  have hUx : U.cursor.x = w.cursor.x + 1 := (congrArg Cursor.x hUcur).trans rfl
  have hUp : U.cursor.pending = false := (congrArg Cursor.pending hUcur).trans rfl
  have hUy : U.cursor.y = w.cursor.y := (congrArg Cursor.y hUcur).trans rfl
  have hUw : (U.getCell w.cursor.x w.cursor.y).width = 1 := (congrArg Cell.width hUc).trans rfl
  have hUm : (U.getCell w.cursor.x w.cursor.y).marks = pre := (congrArg Cell.marks hUc).trans rfl
  have hUb : (U.getCell w.cursor.x w.cursor.y).base = (w.getCell w.cursor.x w.cursor.y).base :=
    (congrArg Cell.base hUc).trans rfl
  have hUpen : (U.getCell w.cursor.x w.cursor.y).pen = w.pen := (congrArg Cell.pen hUc).trans rfl
  have hcol : U.markCol = w.cursor.x :=
    markCol_settled hUp hUx
      (by
        rw [hUy, hUw]; exact Nat.one_ne_zero)
  have hwid : U.widens m = true := by
    unfold Vt.widens
    simp only [hcol, hUy, hUw, hUm, hUb, hwg]
    simp [hpre]
  have hpc : U.printChar m = m :=
    printChar_id_of_ascii ((framed_g0Line hF).trans h0) ((framed_g1Line hF).trans h1) hem
  have hR : Marked (marginState w) w.cursor.x w.cursor.y (pre ++ [m]) (U.printWiden m) := by
    rw [printWiden_eq hcol hUy
        (by
          rw [hcols]; omega)
        (by
          rw [hcols]; omega)]
    refine marked_of_framed ?_ ?_ ?_
    · exact
        framed_margin
          (framed_unpadAbove _ _
            (framed_cursorEnds _ _
              (framed_mendRow _ _ (framed_putCell _ _ _ (framed_putCell _ _ _ hF)))))
    · rw [grid_unpadAbove]
      dsimp only
      rw [grid_widen w.cursor.x _ hUg hy,
        widen_row (w.getRow w.cursor.y) w.cursor.x _ _ _ hrow.pairs hrow.cells h2 hx1 (by rfl)
          (by exact hUpen.trans hp.symm),
        grid_markState_of (a := marginState w) w.cursor.x (pre ++ [m]) hw0 hy]
      refine
        congrArg
          (fun c =>
            w.grid.setIfInBounds w.cursor.y ((w.getRow w.cursor.y).setIfInBounds w.cursor.x c))
          ?_
      exact Cell.ext hUb (congrArg (· ++ [m]) hUm) h2.symm (hUpen.trans hp.symm)
    · exact (cursor_margin hUcur hcols (framed_modes hF)).trans rfl
  rw [print_widens hpc hz hwid]
  split
  · exact marked_lastNone hR
  · exact hR

/-- VS16 printed after the narrow reprint of the base of a glyph it widened, and after the marks
before it, lays the glyph two columns wide again, at the margin with a wrap pending. -/
theorem print_vs16 (w : Vt) (m : Char) (pre : List Char) (u : Vt) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hp : (w.getCell w.cursor.x w.cursor.y).pen = w.pen)
    (h2 : (w.getCell w.cursor.x w.cursor.y).width = 2) (hmargin : w.cursor.x + 2 = w.cols)
    (hz : charWidth m = 0) (hem : Emittable m) (hpre : pre.length < 8)
    (hwg : Ref.glyphWidth (w.getCell w.cursor.x w.cursor.y).base (pre ++ [m]) = 2)
    (hu : Marked (narrowState w) w.cursor.x w.cursor.y pre u) :
    Marked (marginState w) w.cursor.x w.cursor.y (pre ++ [m]) (u.print m) := by
  have hy : w.cursor.y < w.grid.size := by
    rw [hr.main.1]; exact hg.curY
  have hrow := rowOk_getRow hr w.cursor.y
  have hx : w.cursor.x < (w.getRow w.cursor.y).size := by
    rw [hrow.size]; omega
  have hw0 : w.grid = w.grid.setIfInBounds w.cursor.y (w.getRow w.cursor.y) :=
    (setIfInBounds_getD_self w.grid w.cursor.y (blankRow w.cols w.pen)).symm
  obtain ⟨l, es, se, rfl⟩ := hu
  have hAg :
    (narrowAs w l es se).grid =
      w.grid.setIfInBounds w.cursor.y
        (Row.mendNear ((w.getRow w.cursor.y).setIfInBounds w.cursor.x (narrowCell w)) w.cursor.x) :=
    grid_mendRow_of (a := w.putCell w.cursor.x w.cursor.y (narrowCell w)) w.cursor.x
      (grid_putCell_of w.cursor.x (narrowCell w) hw0 hy) hy
  have hAc : (narrowAs w l es se).getCell w.cursor.x w.cursor.y = narrowCell w :=
    getCell_write_mendRow_narrow w w.cursor.x w.cursor.y (narrowCell w) rfl hy hx
  have hAy : w.cursor.y < (narrowAs w l es se).grid.size := by
    rw [hAg, Array.size_setIfInBounds]; exact hy
  have hAx : w.cursor.x < ((narrowAs w l es se).getRow w.cursor.y).size := by
    rw [getRow_of_grid hAg hy, size_mendNear, Array.size_setIfInBounds]; exact hx
  have hUg := grid_markState_of w.cursor.x pre hAg hy
  rw [hAc] at hUg
  exact
    vs16_core w (markState (narrowAs w l es se) w.cursor.x w.cursor.y pre) m pre hg hr h0 h1 hp h2
      hmargin hz hem hpre hwg (framed_markState _ _ _ (framed_narrowAs w l es se)) rfl hUg
      ((markState_at (narrowAs w l es se) w.cursor.x w.cursor.y pre hAy hAx).trans
        (congrArg (fun c => { c with marks := pre }) hAc))

/-- The narrow reprint of the base of a glyph that VS16 widened, before the margin, and the marks
before its first VS16 reach the narrow state with those marks. -/
theorem print_narrow_marks (w : Vt) (pre post : List Char) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hpend : w.cursor.pending = false) (hb1 : Ref.width (w.getCell w.cursor.x w.cursor.y).base = 1)
    (hmargin : w.cursor.x + 2 = w.cols)
    (hs : (w.getCell w.cursor.x w.cursor.y).marks = pre ++ '\uFE0F' :: post)
    (hpre : '\uFE0F' ∉ pre) :
    Marked (narrowState w) w.cursor.x w.cursor.y pre
      (pre.foldl (fun v m => v.print m) (w.print (w.getCell w.cursor.x w.cursor.y).base)) := by
  have hc := cellOk_getCell hr w.cursor.x w.cursor.y
  have hy : w.cursor.y < w.grid.size := by
    rw [hr.main.1]; exact hg.curY
  have hrow := rowOk_getRow hr w.cursor.y
  have hx : w.cursor.x < (w.getRow w.cursor.y).size := by
    rw [hrow.size]; omega
  have harm : w.cursor.armed = false := by
    cases e : w.cursor.armed
    · rfl
    · simp [hg.armHeld e] at hpend
  have hm0 := print_narrow_base w h0 h1 hins hpend harm hc.base hb1 (by omega) hy hx
  have hw0 : w.grid = w.grid.setIfInBounds w.cursor.y (w.getRow w.cursor.y) :=
    (setIfInBounds_getD_self w.grid w.cursor.y (blankRow w.cols w.pen)).symm
  have hNg :
    (narrowState w).grid =
      w.grid.setIfInBounds w.cursor.y
        (Row.mendNear ((w.getRow w.cursor.y).setIfInBounds w.cursor.x (narrowCell w)) w.cursor.x) :=
    grid_mendRow_of (a := w.putCell w.cursor.x w.cursor.y (narrowCell w)) w.cursor.x
      (grid_putCell_of w.cursor.x (narrowCell w) hw0 hy) hy
  have hNc : (narrowState w).getCell w.cursor.x w.cursor.y = narrowCell w :=
    getCell_write_mendRow_narrow w w.cursor.x w.cursor.y (narrowCell w) rfl hy hx
  have hNy : (narrowState w).cursor.y < (narrowState w).grid.size := by
    show w.cursor.y < (narrowState w).grid.size
    rw [hNg, Array.size_setIfInBounds]; exact hy
  have hNr := getRow_of_grid hNg hy
  have hNx : w.cursor.x < ((narrowState w).getRow (narrowState w).cursor.y).size := by
    show w.cursor.x < ((narrowState w).getRow w.cursor.y).size
    rw [hNr, size_mendNear, Array.size_setIfInBounds]; exact hx
  have hn0 : CellOk (narrowCell w) :=
    ⟨hc.base, fun _ => (glyphWidth_nil _).trans hb1, Nat.zero_le _, trivial⟩
  have hNpair : ∀ j, PairOk ((narrowState w).getRow (narrowState w).cursor.y) j := by
    show ∀ j, PairOk ((narrowState w).getRow w.cursor.y) j
    rw [hNr]
    refine
      (rowOk_mendNear (row' := (w.getRow w.cursor.y).setIfInBounds w.cursor.x (narrowCell w))
          w.cursor.x hrow (by rw [Array.size_setIfInBounds, hrow.size]) (fun j => ?_)
          (fun j hj _ => getD_set_ne _ _ _ _ _ hj)).pairs
    by_cases hj : j = w.cursor.x
    · have e :
        Row.at ((w.getRow w.cursor.y).setIfInBounds w.cursor.x (narrowCell w)) w.cursor.x =
          narrowCell w :=
        getD_set_self _ _ _ _ hx
      rw [hj, e]
      exact hn0
    · have e :
        Row.at ((w.getRow w.cursor.y).setIfInBounds w.cursor.x (narrowCell w)) j =
          (w.getRow w.cursor.y).at j :=
        getD_set_ne _ _ _ _ _ hj
      rw [e]
      exact hrow.cells j
  have hNw : ((narrowState w).getCell w.cursor.x (narrowState w).cursor.y).width ≠ 0 := by
    show ((narrowState w).getCell w.cursor.x w.cursor.y).width ≠ 0
    rw [hNc]
    exact Nat.one_ne_zero
  have hNcol : (narrowState w).markCol = w.cursor.x :=
    markCol_settled (v := narrowState w) (t := w.cursor.x) rfl rfl hNw
  exact
    print_phase (narrowState w) w.cursor.x (w.getCell w.cursor.x w.cursor.y).base
      (w.getCell w.cursor.x w.cursor.y).marks [] pre ('\uFE0F' :: post) _ hc.marks hc.marksLe
      (by simpa using hs) hNy hNx hNpair hNw ((congrArg Cell.base hNc).trans rfl) h0 h1 hNcol
      (by
        show (false || (w.cursor.x + 1 != 0)) = true; simp)
      (fun _ => ⟨by omega, hpre⟩) hm0

end PendingGlyph

open PendingGlyph in
/-- Replaying the base and all stored marks of a canonical margin glyph that does not join a flag
changes only the cursor, to the margin with wrap pending, the character REP repeats, and how the
rows and the history's rows end. The equation preserves every other field, including both grids,
saved state, parser state and the history's rows. -/
theorem reprint_margin (w : Vt) (hg : Good w) (hr : Renderable w) (h0 : w.g0Line = false)
    (h1 : w.g1Line = false) (hins : w.modes.insert = false) (hpend : w.cursor.pending = false)
    (hp : (w.getCell w.cursor.x w.cursor.y).pen = w.pen)
    (hwidth : (w.getCell w.cursor.x w.cursor.y).width ≠ 0)
    (hmargin : w.cursor.x + (w.getCell w.cursor.x w.cursor.y).width = w.cols)
    (hj : w.joinsFlag (w.getCell w.cursor.x w.cursor.y).base = false) :
    ∃ (l : Option Char) (es se : Array End),
      ((w.getCell w.cursor.x w.cursor.y).marks.foldl (fun v m => v.print m)
          (w.print (w.getCell w.cursor.x w.cursor.y).base)) =
        { w with
          cursor :=
            { w.cursor with
              x := w.cols - 1, pending := true, armed := w.modes.wrap },
          last := l, ends := es, sb := { w.sb with ends := se } } := by
  have hc := cellOk_getCell hr w.cursor.x w.cursor.y
  have hy : w.cursor.y < w.grid.size := by
    rw [hr.main.1]; exact hg.curY
  have hrow := rowOk_getRow hr w.cursor.y
  have hx : w.cursor.x < (w.getRow w.cursor.y).size := by
    rw [hrow.size]; exact hg.curX
  have hfin :
    ∀ u,
      Marked (marginState w) w.cursor.x w.cursor.y (w.getCell w.cursor.x w.cursor.y).marks u →
        ∃ (l : Option Char) (es se : Array End),
          u =
            { w with
              cursor :=
                { w.cursor with
                  x := w.cols - 1, pending := true, armed := w.modes.wrap },
              last := l, ends := es, sb := { w.sb with ends := se } } := by
    rintro u ⟨l, es, se, rfl⟩
    exact ⟨l, es, se, markState_self _ _ _⟩
  have hcolW : (marginState w).markCol = w.cursor.x := by
    unfold Vt.markCol
    show
      (if (w.getCell (w.cols - 1) w.cursor.y).width == 0 && w.cols - 1 != 0 then w.cols - 1 - 1
        else w.cols - 1) =
        w.cursor.x
    rcases base_width hc hwidth with hw | hw
    · have hm : w.cols - 1 = w.cursor.x := by omega
      rw [hm, hw]
      simp
    · have hm : w.cols - 1 = w.cursor.x + 1 := by omega
      have hshadow :
        w.getCell (w.cursor.x + 1) w.cursor.y = Cell.shadow (w.getCell w.cursor.x w.cursor.y) :=
        (hrow.pairs w.cursor.x).1 hw
      rw [hm, hshadow]
      simp [Cell.shadow]
  have hgw := hc.width hwidth
  by_cases hB :
    Ref.width (w.getCell w.cursor.x w.cursor.y).base = 1 ∧
      '\uFE0F' ∈ (w.getCell w.cursor.x w.cursor.y).marks
  · obtain ⟨hb1, hin⟩ := hB
    have h2 : (w.getCell w.cursor.x w.cursor.y).width = 2 := by
      rw [← hgw]
      unfold Ref.glyphWidth
      exact ite_eq_left ⟨hb1, hin⟩
    have hm2 : w.cursor.x + 2 = w.cols := by omega
    obtain ⟨pre, post, hs, hpre⟩ := PendingGlyph.split_first '\uFE0F' _ hin
    have hmk : MarksOk (w.getCell w.cursor.x w.cursor.y).base (pre ++ '\uFE0F' :: post) := by
      rw [← hs]; exact hc.marks
    obtain ⟨hem, hz'⟩ := marksOk_split hmk
    have hz : charWidth '\uFE0F' = 0 :=
      hz'.resolve_right
        (fun h => by
          have := width_regional h.1; omega)
    have hlen : pre.length < 8 := by
      have := hc.marksLe
      rw [hs, List.length_append, List.length_cons] at this
      omega
    have hwg : Ref.glyphWidth (w.getCell w.cursor.x w.cursor.y).base (pre ++ ['\uFE0F']) = 2 := by
      unfold Ref.glyphWidth
      exact ite_eq_left ⟨hb1, List.mem_append_right pre List.mem_cons_self⟩
    have hm1 := print_narrow_marks w pre post hg hr h0 h1 hins hpend hb1 hm2 hs hpre
    have hm2' := print_vs16 w '\uFE0F' pre _ hg hr h0 h1 hp h2 hm2 hz hem hlen hwg hm1
    have hm3 :=
      print_phase (marginState w) w.cursor.x (w.getCell w.cursor.x w.cursor.y).base
        (w.getCell w.cursor.x w.cursor.y).marks (pre ++ ['\uFE0F']) post [] _ hc.marks hc.marksLe
        (by
          rw [hs]; simp)
        hy hx hrow.pairs hwidth rfl h0 h1 hcolW rfl (fun h => absurd (h2.symm.trans h) (by decide))
        hm2'
    have e2 : pre ++ ['\uFE0F'] ++ post = (w.getCell w.cursor.x w.cursor.y).marks := by
      rw [hs]; simp
    rw [e2] at hm3
    have e1 :
      (w.getCell w.cursor.x w.cursor.y).marks.foldl (fun v m => v.print m)
          (w.print (w.getCell w.cursor.x w.cursor.y).base) =
        post.foldl (fun v m => v.print m)
          ((pre.foldl (fun v m => v.print m) (w.print (w.getCell w.cursor.x w.cursor.y).base)).print
            '\uFE0F') := by
      rw [hs, List.foldl_append, List.foldl_cons]
    rw [e1]
    exact hfin _ hm3
  · have hcw :
      charWidth (w.getCell w.cursor.x w.cursor.y).base =
        (w.getCell w.cursor.x w.cursor.y).width := by
      rw [← hgw]
      unfold Ref.glyphWidth
      exact (ite_eq_right hB).symm
    have hbase := print_base w hg hr h0 h1 hins hpend hp hwidth hmargin hcw hj
    have hm0 :
      Marked (marginState w) w.cursor.x w.cursor.y []
        (w.print (w.getCell w.cursor.x w.cursor.y).base) := by
      rw [hbase,
        unpadAbove_markState
          { w with
            cursor :=
              { w.cursor with
                x := w.cols - 1, pending := true, armed := w.modes.wrap },
            last := some (printableChar (w.getCell w.cursor.x w.cursor.y).base),
            ends := marginEnds w.ends w.rows w.cursor.y }
          w.cursor.x w.cursor.y [] true hy hx]
      exact
        ⟨_, _, _, congrArg (fun v => markState v w.cursor.x w.cursor.y []) (frame_unpadAbove _ _ _)⟩
    have hnar :
      ((marginState w).getCell w.cursor.x (marginState w).cursor.y).width = 1 →
        Ref.width (w.getCell w.cursor.x w.cursor.y).base ≠ 2 ∧
          '\uFE0F' ∉ [] ++ (w.getCell w.cursor.x w.cursor.y).marks := by
      intro h
      have e :
        Ref.glyphWidth (w.getCell w.cursor.x w.cursor.y).base
            (w.getCell w.cursor.x w.cursor.y).marks =
          Ref.width (w.getCell w.cursor.x w.cursor.y).base := by
        unfold Ref.glyphWidth
        exact ite_eq_right hB
      have hb1 : Ref.width (w.getCell w.cursor.x w.cursor.y).base = 1 := e.symm.trans (hgw.trans h)
      exact ⟨by omega, fun hin => hB ⟨hb1, hin⟩⟩
    exact
      hfin _
        (print_phase (marginState w) w.cursor.x (w.getCell w.cursor.x w.cursor.y).base
          (w.getCell w.cursor.x w.cursor.y).marks [] (w.getCell w.cursor.x w.cursor.y).marks [] _
          hc.marks hc.marksLe (by simp) hy hx hrow.pairs hwidth rfl h0 h1 hcolW rfl hnar hm0)

end Terminal.Render
