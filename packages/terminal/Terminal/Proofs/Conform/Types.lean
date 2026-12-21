module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Conform.Screen

/-! # Typing, as the reference types

Printable text fed to a live terminal between sequences and characters leaves its screen as the
reference's `Vt.Ref.Screen.type` leaves a screen the same (`types_feed`): each character is one
print (`feed_char`), and a print types it as the reference does on every screen the terminal's is
the same as (`step_ok`), placing a glyph (`place_rel`) or joining a mark to the glyph before it,
which it may widen (`mark_rel`).

What the reference's type does to the cursor: a glyph that joins nothing at the first column
moves it by its columns, a regional indicator that joins the first half of a flag leaves it, and a
mark that widens a glyph of one column lays the glyph two columns wide. The kills of the typing
headline read these on a screen that reads as a fresh terminal of eight columns and one row. -/

namespace Terminal.Vt.Conform

open Terminal.Vt

/-! ## The reference's mend, column by column -/

/-- The cell the reference's mend leaves at column `x` of row `r` (`Ref.Screen.mend`): half of a
glyph of two columns erased in its pen's background, another shadow the shadow of the glyph on its
left, and else the cell itself. -/
def refMend (r : Row) (x : Nat) : Cell :=
  if r.halfPair x = true then Cell.erased (r.at x).pen
  else if (r.at x).width = 0 then Cell.shadow (r.at (x - 1)) else r.at x

/-- A column's own repair step leaves it as the reference's mend does. -/
theorem mendAt_at_self (r : Row) {x : Nat} (hx : x < r.size) : (r.mendAt x).at x = refMend r x := by
  unfold refMend
  by_cases hp : r.halfPair x = true
  · rw [ite_eq_left hp]
    exact mendAt_self_blank r x hx hp
  · have hp' : r.halfPair x = false := by simpa using hp
    rw [ite_eq_right hp]
    by_cases hw : (r.at x).width = 0
    · rw [ite_eq_left hw]
      exact mendAt_self_shadow r x hx hp' hw
    · rw [ite_eq_right hw]
      exact mendAt_self_id r x hp' hw

/-- The reference's mend of a column reads the column and its two neighbours. -/
theorem refMend_congr {r r' : Row} (x : Nat) (h0 : r'.at (x - 1) = r.at (x - 1))
    (h1 : r'.at x = r.at x) (h2 : r'.at (x + 1) = r.at (x + 1)) : refMend r' x = refMend r x := by
  unfold refMend
  rw [halfPair_congr x (congrArg Cell.width h0) (congrArg Cell.width h1) (congrArg Cell.width h2),
    h0, h1]

/-- A row whose pairs are whole is as the reference's mend leaves it. -/
theorem refMend_of_pairOk {r : Row} (h : ∀ j, PairOk r j) {x : Nat} (hx : x < r.size) :
    refMend r x = r.at x := by rw [← mendAt_at_self r hx, mendAt_of_pairOk h]

/-- The reference's mend of a column reads the column on its left as mended. -/
theorem refMend_left {r r' : Row} (x : Nat) (h0 : x ≠ 0 → r'.at (x - 1) = refMend r (x - 1))
    (h1 : r'.at x = r.at x) (h2 : r'.at (x + 1) = r.at (x + 1)) : refMend r' x = refMend r x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact refMend_congr 0 h1 h1 h2
  · have hl := h0 hx0
    by_cases hw : (r.at x).width = 0
    · by_cases h2' : (r.at (x - 1)).width = 2
      · have hp : r.halfPair (x - 1) = false := by
          rw [halfPair_eq_false_iff]
          refine ⟨fun _ => ?_, fun h => absurd (h2'.symm.trans h) (by decide)⟩
          rw [show x - 1 + 1 = x by omega]
          exact hw
        have hm : refMend r (x - 1) = r.at (x - 1) := by
          unfold refMend
          rw [hp, ite_eq_right Bool.false_ne_true,
            ite_eq_right
              (show ¬(r.at (x - 1)).width = 0 by
                rw [h2']; decide)]
        exact refMend_congr x (hl.trans hm) h1 h2
      · have hmw : (refMend r (x - 1)).width ≠ 2 := by
          unfold refMend
          split
          · show (1 : Nat) ≠ 2
            decide
          · split
            · show (0 : Nat) ≠ 2
              decide
            · exact h2'
        have hp : r.halfPair x = true := by
          cases hq : r.halfPair x
          · exact absurd (((halfPair_eq_false_iff r x).mp hq).2 hw).2 h2'
          · rfl
        have hp' : r'.halfPair x = true := by
          cases hq : r'.halfPair x
          · have hk := (((halfPair_eq_false_iff r' x).mp hq).2 (h1 ▸ hw)).2
            rw [hl] at hk
            exact absurd hk hmw
          · rfl
        unfold refMend
        rw [ite_eq_left hp, ite_eq_left hp', h1]
    · have hq : r'.halfPair x = r.halfPair x := by
        have hb : ((r.at x).width == 0) = false := by simpa using hw
        simp only [Row.halfPair, h1, h2, hb, Bool.false_and, Bool.or_false]
      unfold refMend
      rw [hq, h1, ite_eq_right hw, ite_eq_right hw]

/-- Repairing `n` columns from `a`, left to right, leaves each as the reference's mend leaves it,
when the column before them is as it leaves it. -/
theorem mendSpan_at {r : Row} {a : Nat} (ha : a ≠ 0 → refMend r (a - 1) = r.at (a - 1)) :
    ∀ n j, j < r.size → a ≤ j → j < a + n → (r.mendSpan a n).at j = refMend r j
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | n + 1, j, hj, h1, h2 => by
    rw [mendSpan_succ]
    by_cases he : j = a + n
    · subst he
      rw [mendAt_at_self _
          (by
            rw [size_mendSpan]; exact hj)]
      refine
        refMend_left (a + n) (fun hz => ?_) (mendSpan_ne r a n _ (by omega))
          (mendSpan_ne r a n _ (by omega))
      by_cases hn : n = 0
      · subst hn
        rw [mendSpan_ne r a 0 _ (by omega)]
        exact (ha (by omega)).symm
      · exact mendSpan_at ha n (a + n - 1) (by omega) (by omega) (by omega)
    · rw [mendAt_ne _ _ _ he]
      exact mendSpan_at ha n j hj h1 (by omega)

/-- A row after the full repair (`Row.mend`) holds in each column what the reference's mend leaves
there. -/
theorem mend_at (r : Row) {j : Nat} (hj : j < r.size) : r.mend.at j = refMend r j := by
  have hm : r.mend = r.mendSpan 0 r.size := by
    unfold Row.mend Row.mendSpan
    simp only [Nat.zero_add]
  rw [hm]
  exact mendSpan_at (fun h => absurd rfl h) r.size j hj (Nat.zero_le _) (by omega)

/-- A print's repair (`Row.mendNear`) of a row whose pairs were whole before the print wrote at
most its columns `x` and `x + 1` leaves each column as the reference's mend does. -/
theorem mendNear_at {r r' : Row} (h : ∀ j, PairOk r j) (hs : r'.size = r.size) {x : Nat}
    (hk : ∀ j, j ≠ x → j ≠ x + 1 → r'.at j = r.at j) {j : Nat} (hj : j < r'.size) :
    (r'.mendNear x).at j = refMend r' j := by
  have far : ∀ i, i < r'.size → i + 1 < x ∨ x + 2 < i → refMend r' i = r'.at i := by
    intro i hi hf
    rw [refMend_congr i (hk _ (by omega) (by omega)) (hk _ (by omega) (by omega))
        (hk _ (by omega) (by omega)),
      refMend_of_pairOk h (by omega), hk i (by omega) (by omega)]
  rw [mendNear_eq_mendSpan]
  by_cases hw : x - 1 ≤ j ∧ j < x - 1 + 4
  · exact mendSpan_at (fun _ => far _ (by omega) (by omega)) 4 j hj hw.1 hw.2
  · rw [mendSpan_ne _ _ _ _ (by omega), far j hj (by omega)]

/-- The reference's mend of a row its screen holds, in its columns, as `R`. -/
theorem mend_cell {s : Ref.Screen} {y : Nat} {R : Row} (hR : R.size = s.cols)
    (hc : ∀ j < s.cols, s.cell j y = R.at j) {j : Nat} (hj : j < s.cols) :
    (s.mend y).cell j y = refMend R j := by
  have h1 :
    (decide (s.cols ≤ j + 1) || (s.cell (j + 1) y).width != 0) = ((R.at (j + 1)).width != 0) := by
    by_cases hj1 : j + 1 < s.cols
    · rw [hc (j + 1) hj1, decide_eq_false (by omega), Bool.false_or]
    · rw [decide_eq_true (by omega), Bool.true_or, at_of_size_le R (j + 1) (by omega)]
      rfl
  have hhalf : s.half j y = R.halfPair j := by
    simp only [Ref.Screen.half, Row.halfPair]
    rw [hc j hj, hc (j - 1) (by omega), h1]
  show
    (if y = y ∧ j < s.cols then
        if s.half j y then Ref.blank (s.cell j y).pen
        else if (s.cell j y).width = 0 then Ref.shadowOf (s.cell (j - 1) y) else s.cell j y
      else s.cell j y) =
      _
  rw [ite_eq_left ⟨rfl, hj⟩, hhalf, hc j hj, hc (j - 1) (by omega)]
  rfl

/-! ## Arrays, rows and cells -/

/-- An array modified at an index it holds reads there as the modification of what it held. -/
theorem getD_modify_self {α : Type} (g : Array α) {y : Nat} (hy : y < g.size) (f : α → α) (d : α) :
    (g.modify y f).getD y d = f (g.getD y d) := by rw [getD_modify', ite_eq_left ⟨rfl, hy⟩]

/-- An array modified at one index reads as it did at any other. -/
theorem getD_modify_ne {α : Type} (g : Array α) {y j : Nat} (h : j ≠ y) (f : α → α) (d : α) :
    (g.modify y f).getD j d = g.getD j d := by rw [getD_modify', ite_eq_right (fun h' => h h'.1)]

/-- The reference's mend of a row leaves the other rows as they are. -/
theorem mend_cell_ne (s : Ref.Screen) {y j : Nat} (h : j ≠ y) (i : Nat) :
    (s.mend y).cell i j = s.cell i j := by
  show (if j = y ∧ i < s.cols then _ else s.cell i j) = s.cell i j
  exact ite_eq_right (fun h' => h h'.1)

/-- A cell of a screen the same as a terminal's is the terminal's. -/
theorem cell_of_same {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) {j : Nat}
    (hj : j < u.rows) {k : Nat} (hk : k < u.cols) : R.cell k j = (u.getRow j).getD k default :=
  (hS.2.2.1 j hj k hk).symm

/-- A row of `n` cells read as the function its cells are. -/
theorem ofFn_eq_row {r : Row} {n : Nat} (hs : r.size = n) (f : Nat → Cell)
    (h : ∀ x < n, r.getD x default = f x) : (Array.ofFn (n := n) fun x => f x.val) = r := by
  rw [← ofFn_getD r n hs]
  congr 1
  funext x
  exact (h x.val x.isLt).symm

/-! ## The history's newest row -/

/-- The newest row of a ring is the one stored at `newestAt`. -/
theorem toList_getLast?_ring (r : Ring) (h : r.data.size ≠ 0) :
    r.toList.getLast? = some (r.data.getD r.newestAt #[]) := by
  have hk : r.newestAt < r.data.size := by
    unfold Ring.newestAt
    split <;> omega
  have key : r.toList.getLast? = r.data[r.newestAt]? := by
    unfold Ring.toList Ring.newestAt
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_append, List.length_drop, List.length_take, Array.length_toList]
    split
    · rename_i hs
      rw [List.getElem?_append_right
          (by
            simp only [List.length_drop, Array.length_toList]; omega)]
      simp only [List.length_drop, Array.length_toList, List.getElem?_take, Array.getElem?_toList]
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    · rename_i hs
      by_cases h0 : r.start = 0
      · simp only [h0, List.drop_zero, List.take_zero, List.append_nil, Array.getElem?_toList]
        congr 1
      · rw [List.drop_eq_nil_of_le
            (by
              simp only [Array.length_toList]; omega),
          List.take_of_length_le
            (by
              simp only [Array.length_toList]; omega)]
        simp only [List.nil_append, Array.getElem?_toList]
        congr 1
        omega
  rw [key, Array.getElem?_eq_getElem hk]
  simp [Array.getD, hk]

/-- The newest row of a ring's history is the one stored at `newestAt`. -/
theorem historyOf_newest_fst (r : Ring) :
    ∀ p ∈ (historyOf r).getLast?, p.1 = r.data.getD r.newestAt #[] := by
  intro p hp
  have hsome : (historyOf r).getLast? = some p := hp
  have h0 : r.data.size ≠ 0 := by
    intro h0
    have hnil : historyOf r = [] := List.eq_nil_of_length_eq_zero (by rw [historyOf_length, h0])
    rw [hnil] at hsome
    exact absurd hsome (by simp)
  have hm := congrArg (Option.map Prod.fst) hsome
  rw [← List.getLast?_map, historyOf_fst, toList_getLast?_ring r h0] at hm
  simpa using hm.symm

/-- A ring whose newest row does not end padded (`Ring.newestPadded`) has a history whose newest
row does not. -/
theorem historyOf_newest_not_padded {r : Ring} (h : r.newestPadded = false) :
    ∀ p ∈ (historyOf r).getLast?, p.2 ≠ .padded := by
  intro p hp
  rw [historyOf_getLast?_snd r p hp]
  unfold Ring.newestPadded at h
  unfold Ring.endsArr
  split
  · rename_i hsz
    simpa [hsz] using h
  · simp [Array.getD]

/-! ## Rule A on rows of any width -/

/-- How the rows end after rule A at row `y`, whatever its head: the row above it keeps its end as
`Ref.unpadded` keeps it, when `on` and that row keeps no pad before row `y`. -/
theorem rowEnd_unpadAbove_of (v : Vt) (y : Nat) (on : Bool) (j : Nat) :
    (v.unpadAbove y on).rowEnd j =
      if on = true ∧ y ≠ 0 ∧ j + 1 = y ∧ Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) = false then
        Ref.unpadded (v.rowEnd j)
      else v.rowEnd j := by
  have hr : endOf v.ends v.rows j = v.rowEnd j := rfl
  have hu : Ref.unpadded End.padded = .soft := rfl
  show
    endOf
        (if
            on && y != 0 && v.rowEnd (y - 1) == .padded &&
              !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) then
          setEndAt v.ends (y - 1) .soft
        else v.ends)
        v.rows j =
      _
  by_cases hc :
    on = true ∧ y ≠ 0 ∧ j + 1 = y ∧ Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) = false
  · obtain ⟨ho, hy0, hj, hp⟩ := hc
    have hj' : y - 1 = j := by omega
    rw [ite_eq_left
        (show on = true ∧ y ≠ 0 ∧ j + 1 = y ∧ Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) = false
          from ⟨ho, hy0, hj, hp⟩),
      hp, Bool.not_false, Bool.and_true, hj', ho]
    by_cases hpad : v.rowEnd j = .padded
    · rw [ite_eq_left (show (true && y != 0 && v.rowEnd j == .padded) = true by simp [hy0, hpad]),
        endOf_setEndAt,
        ite_eq_left (show j = j ∧ j + 1 < v.rows from ⟨rfl, lt_of_rowEnd_padded hpad⟩), hpad, hu]
    · rw [ite_eq_right (show ¬(true && y != 0 && v.rowEnd j == .padded) = true by simp [hpad]),
        unpadded_of_ne hpad, hr]
  · rw [ite_eq_right hc]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨ho, hy0⟩, -⟩, hp⟩ := hcond
      rw [endOf_setEndAt,
        ite_eq_right
          (fun h' =>
            hc
              ⟨ho, hy0, by
                have := h'.1; omega, hp⟩),
        hr]
    · exact hr

/-- The history after rule A at the main screen's row 0, whatever its head: its newest row keeps
its end as `Ref.unpadNewest` keeps it, while the main screen is shown, unless it keeps its pad
before row 0. -/
theorem historyOf_unpadAbove_zero (u : Vt) :
    historyOf (u.unpadAbove 0).sb =
      if
          (u.altGrid.isNone &&
              (historyOf u.sb).getLast?.all fun p => !Ref.padsBefore p.1 (u.getRow 0)) =
            true then
        Ref.unpadNewest (historyOf u.sb)
      else historyOf u.sb := by
  show
    historyOf
        (u.sb.softenNewest
          (u.altGrid.isNone && u.sb.newestPadded &&
            !Ref.padsBefore (u.sb.data.getD u.sb.newestAt #[]) (u.getRow 0))) =
      _
  cases ha : u.altGrid.isNone
  · rfl
  · cases hn : u.sb.newestPadded
    · have hb :
        (true && false && !Ref.padsBefore (u.sb.data.getD u.sb.newestAt #[]) (u.getRow 0)) =
          false :=
        rfl
      rw [hb, Ring.softenNewest_false]
      split
      · exact (unpadNewest_of_not_padded _ (historyOf_newest_not_padded hn)).symm
      · rfl
    · cases hp : Ref.padsBefore (u.sb.data.getD u.sb.newestAt #[]) (u.getRow 0)
      · have hb : (true && true && !false) = u.sb.newestPadded := hn.symm
        rw [hb, historyOf_softenNewest]
        cases hl : (historyOf u.sb).getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff.mp hl]
          rfl
        | some
          p =>
          have hp1 : p.1 = u.sb.data.getD u.sb.newestAt #[] :=
            historyOf_newest_fst u.sb p (Option.mem_def.mpr hl)
          show
            Ref.unpadNewest (historyOf u.sb) =
              if (!Ref.padsBefore p.1 (u.getRow 0)) = true then _ else _
          rw [hp1, hp]
          rfl
      · have hb : (true && true && !true) = false := rfl
        rw [hb, Ring.softenNewest_false]
        cases hl : (historyOf u.sb).getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff.mp hl]
          split <;> rfl
        | some
          p =>
          have hp1 : p.1 = u.sb.data.getD u.sb.newestAt #[] :=
            historyOf_newest_fst u.sb p (Option.mem_def.mpr hl)
          show historyOf u.sb = if (!Ref.padsBefore p.1 (u.getRow 0)) = true then _ else _
          rw [hp1, hp]
          rfl

/-! ## Scrolls of rows of any width -/

/-- A cell of a region scrolled up, its grid holding each of its rows. -/
theorem cell_scrollUpPush_of {v : Vt} (hsz : v.grid.size = v.rows) (top bot : Nat) (a : Bool)
    (e : End) (htb : top ≤ bot) (hb : bot < v.rows) (x j : Nat) (hx : x < v.cols)
    (hj : j < v.rows) :
    ((v.scrollUpPush top bot a e).getRow j).getD x default =
      if top ≤ j ∧ j < bot then (v.getRow (j + 1)).getD x default
      else if j = bot then Cell.erased v.pen else (v.getRow j).getD x default := by
  rw [getRow_scrollUpPush, hsz]
  by_cases h1 : j = bot
  · rw [ite_eq_left ⟨h1, hb⟩, ite_eq_right (by omega), ite_eq_left h1, getD_blankRow,
      ite_eq_left hx]
  · rw [ite_eq_right (fun h => h1 h.1)]
    by_cases h2 : top ≤ j ∧ j < bot
    · rw [ite_eq_left ⟨h2.1, by omega, hj⟩, ite_eq_left h2,
        show top + (j - top) + 1 = j + 1 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1]

/-- How the rows of a region scrolled up end, whatever their widths: as `rowEnd_scrollUpPush` has
them, but for the row above the region, which keeps its end before a glyph of two columns. -/
theorem rowEnd_scrollUpPush_of (v : Vt) (top bot : Nat) (a : Bool) (e : End) (htb : top ≤ bot)
    (hb : bot < v.rows) (y : Nat) :
    (v.scrollUpPush top bot a e).rowEnd y =
      if top ≤ y ∧ y < bot then
        if y + 1 < bot then v.rowEnd (y + 1) else if a then Ref.unpadded (v.rowEnd bot) else .hard
      else
        if y = bot then .hard
        else
          if y + 1 = top then
            if Ref.padsBefore (v.getRow y) ((v.scrollUpPush top bot a e).getRow top) then v.rowEnd y
            else Ref.unpadded (v.rowEnd y)
          else v.rowEnd y := by
  have hprev : top ≠ 0 → (v.scrollUpPush top bot a e).getRow (top - 1) = v.getRow (top - 1) := by
    intro ht
    rw [getRow_scrollUpPush, ite_eq_right (by omega), ite_eq_right (by omega)]
  generalize hT : (v.scrollUpPush top bot a e).getRow top = T
  unfold Vt.scrollUpPush at hprev hT ⊢
  dsimp only at hprev hT ⊢
  rw [getRow_unpadAbove] at hprev hT
  rw [rowEnd_unpadAbove_of, hT]
  by_cases h1 : y + 1 = top
  · have ht : top ≠ 0 := by omega
    rw [hprev ht, show top - 1 = y by omega]
    cases hp : Ref.padsBefore (v.getRow y) T
    · rw [ite_eq_left ⟨by simp [ht], ht, h1, rfl⟩]
      unfold Vt.rowEnd
      dsimp only
      rw [endOf_endsBy]
      repeat' split
      all_goals
        first
        | rfl
        | (exfalso; omega)
        | contradiction
    · rw [ite_eq_right (fun h => Bool.false_ne_true h.2.2.2.symm)]
      unfold Vt.rowEnd
      dsimp only
      rw [endOf_endsBy]
      repeat' split
      all_goals
        first
        | rfl
        | (exfalso; omega)
        | contradiction
  · rw [ite_eq_right (fun h => h1 h.2.2.1)]
    unfold Vt.rowEnd
    dsimp only
    rw [endOf_endsBy]
    repeat' split
    all_goals
      first
      | rfl
      | (exfalso; omega)
      | contradiction
      | exact (endOf_of_not_lt (by omega)).symm

/-- A scroll up, the evicted row ending `e`, as the reference scrolls once the region's top row
ends `e`, the rows of any width. -/
theorem scrollUpPush_full {u : Vt} (hsz : u.grid.size = u.rows)
    (hrow : ∀ j, (u.getRow j).size = u.cols) (htb : u.top ≤ u.bot) (hb : u.bot < u.rows)
    (hle : u.sb.data.size ≤ sbCap) (e : End) :
    Ref.Same (screenOf (u.scrollUpPush u.top u.bot true e))
      ((screenOf u).setEnd u.top e).scrollUp := by
  have hcell :
    ∀ y < u.rows,
      ∀ x < u.cols,
        ((u.scrollUpPush u.top u.bot true e).getRow y).getD x default =
          ((screenOf u).setEnd u.top e).scrollUp.cell x y := by
    intro y hy x hx
    rw [cell_scrollUpPush_of hsz _ _ _ _ htb hb x y hx hy]
    rfl
  have hsize : ((u.scrollUpPush u.top u.bot true e).getRow u.top).size = u.cols := by
    rw [getRow_scrollUpPush]
    split
    · simp [blankRow]
    · split
      · exact hrow _
      · exact hrow _
  have hnext :
    ((screenOf u).setEnd u.top e).scrollUp.rowOf u.top =
      (u.scrollUpPush u.top u.bot true e).getRow u.top :=
    ofFn_eq_row hsize _ (fun x hx => hcell u.top (by omega) x hx)
  refine same_of_frameAll (v := u) _ _ _ (scrollUpPush_fields u _ _ _ _) ?_ hcell (fun y _ => ?_) ?_
  · show (((List.range (u.bot - u.top)).foldl _ u.grid).setIfInBounds u.bot _).size = u.rows
    simp [size_foldl_set, hsz]
  · rw [rowEnd_scrollUpPush_of u _ _ true e htb hb y, ite_eq_left (show true = true from rfl)]
    show _ = ((screenOf u).setEnd u.top e).scrollUp.ends y
    show
      _ =
        if u.top ≤ y ∧ y < u.bot then
          if y + 1 < u.bot then if y + 1 = u.top then e else endOf u.ends u.rows (y + 1)
          else Ref.unpadded (if u.bot = u.top then e else endOf u.ends u.rows u.bot)
        else
          if y = u.bot then .hard
          else
            if y + 1 = u.top then
              if
                  Ref.padsBefore (((screenOf u).setEnd u.top e).rowOf y)
                    (((screenOf u).setEnd u.top e).scrollUp.rowOf u.top) then
                if y = u.top then e else endOf u.ends u.rows y
              else Ref.unpadded (if y = u.top then e else endOf u.ends u.rows y)
            else if y = u.top then e else endOf u.ends u.rows y
    rw [hnext, show ((screenOf u).setEnd u.top e).rowOf y = u.getRow y from ofFn_getD _ _ (hrow y)]
    repeat' split
    all_goals
      first
      | rfl
      | (exfalso; omega)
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
        show (screenOf u).rowOf 0 = u.getRow 0 from ofFn_getD _ _ (hrow 0)]
    · rw [ite_eq_right ht, ite_eq_right ht]

/-- A scroll up as the reference scrolls, the rows of any width. -/
theorem scrollUp_full {w : Vt} (hsz : w.grid.size = w.rows) (hrow : ∀ j, (w.getRow j).size = w.cols)
    (htb : w.top ≤ w.bot) (hb : w.bot < w.rows) (hle : w.sb.data.size ≤ sbCap) :
    Ref.Same (screenOf w.scrollUp) (screenOf w).scrollUp := by
  have h := scrollUpPush_full hsz hrow htb hb hle (w.rowEnd w.top)
  rw [show (screenOf w).setEnd w.top (w.rowEnd w.top) = screenOf w from
      setEnd_self (screenOf w) w.top] at h
  exact h

/-- LF as the reference moves down a row, the rows of any width. -/
theorem lineFeed_full {w : Vt} (hsz : w.grid.size = w.rows) (hrow : ∀ j, (w.getRow j).size = w.cols)
    (htb : w.top ≤ w.bot) (hb : w.bot < w.rows) (hle : w.sb.data.size ≤ sbCap) :
    Ref.Same (screenOf w.lineFeed) (screenOf w).lineFeed := by
  unfold Vt.lineFeed Vt.clearPending Ref.Screen.lineFeed
  dsimp only
  by_cases hy : w.cursor.y = w.bot
  · rw [ite_eq_left (by simp [hy]), ite_eq_left hy]
    exact
      scrollUp_full (w :=
        { w with
          cursor :=
            { w.cursor with
              pending := false, armed := false } })
        hsz hrow htb hb hle
  · rw [ite_eq_right (by simp [hy]), ite_eq_right hy]
    by_cases hr : w.cursor.y + 1 < w.rows
    · rw [ite_eq_left hr, ite_eq_left hr]; exact same_refl _
    · rw [ite_eq_right hr, ite_eq_right hr]; exact same_refl _

/-- A wrap as the reference wraps, the rows of any width. -/
theorem wrapEnding_full {w : Vt} (hsz : w.grid.size = w.rows)
    (hrow : ∀ j, (w.getRow j).size = w.cols) (htb : w.top ≤ w.bot) (hb : w.bot < w.rows)
    (hle : w.sb.data.size ≤ sbCap) (e : End) :
    Ref.Same (screenOf (w.wrapEnding e)) ((screenOf w).wrapEnding e) := by
  have hl : Ref.Same (screenOf w.carriageReturn.lineFeed) (screenOf w).cr.lineFeed :=
    lineFeed_full (w := w.carriageReturn) hsz hrow htb hb hle
  have hrows : w.carriageReturn.lineFeed.rows = w.rows := (lineFeed_frame _).2.1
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
      exact scrollUpPush_full (u := w.carriageReturn) hsz hrow htb hb hle e
  · rw [ite_eq_right (show ¬(w.cursor.y == w.bot) = true by simp [hy]),
      ite_eq_right (show ¬(screenOf w).y = (screenOf w).bot from hy)]
    by_cases hr : w.cursor.y + 1 < w.rows
    · rw [ite_eq_left hr, ite_eq_left (show (screenOf w).y + 1 < (screenOf w).rows from hr),
        setEnd_ok w.carriageReturn.lineFeed w.cursor.y e (by omega)]
      exact same_setEnd hl w.cursor.y e
    · rw [ite_eq_right hr, ite_eq_right (show ¬(screenOf w).y + 1 < (screenOf w).rows from hr)]
      exact hl

/-- A wrap of a renderable terminal as the reference wraps a screen the same as its. -/
theorem wrapEnding_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) (e : End) : Ref.Same (screenOf (u.wrapEnding e)) (R.wrapEnding e) :=
  same_trans
    (wrapEnding_full hr.main.1 (fun j => (rowOk_getRow hr j).size) hg.topLe hg.botLt hg.sbLe e)
    (same_wrapEnding hS hg.topLe hg.botLt e)

/-! ## Writing a row -/

/-- A terminal whose grid changes only in row `y`, to the mend `M` of the row `W`, read against a
screen whose cells `C` are `W` in row `y` and as they were elsewhere, then mended there. -/
theorem same_rowMend {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) {y : Nat} {W M : Row}
    {C : Ref.Grid} {G : Array Row} (hs : W.size = u.cols) (hM : ∀ i < u.cols, M.at i = refMend W i)
    (hC : ∀ i < u.cols, C i y = W.at i)
    (hC' : ∀ j < u.rows, j ≠ y → ∀ i < u.cols, C i j = R.cell i j)
    (hG : ∀ i < u.cols, (G.getD y (blankRow u.cols u.pen)).getD i default = M.at i)
    (hG' :
      ∀ j < u.rows,
        j ≠ y →
          ∀ i < u.cols,
            (G.getD j (blankRow u.cols u.pen)).getD i default = (u.getRow j).getD i default) :
    Ref.Same (screenOf { u with grid := G }) ({ R with cell := C }.mend y) := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ :=
    hS
  dsimp only at h1
  refine
    ⟨h1, h2, fun j hj i hi => ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20⟩
  show (G.getD j (blankRow u.cols u.pen)).getD i default = ({ R with cell := C }.mend y).cell i j
  by_cases hjy : j = y
  · subst hjy
    rw [hG i hi,
      mend_cell (s := { R with cell := C }) (R := W) (hs.trans h1)
        (fun k hk => hC k (Nat.lt_of_lt_of_eq hk h1.symm)) (Nat.lt_of_lt_of_eq hi h1)]
    exact hM i hi
  · rw [hG' j hj hjy i hi, mend_cell_ne _ hjy]
    exact (h3 j hj i hi).trans (hC' j hj hjy i hi).symm

/-- A cell written in the cursor's row and the row mended, as the reference puts it and mends. -/
theorem same_put {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (hy : u.cursor.y < u.rows) (x : Nat) (c : Cell) :
    Ref.Same (screenOf ((u.putCell x u.cursor.y c).mendRow x u.cursor.y))
      ((R.put x R.y c).mend R.y) := by
  have hrow := rowOk_getRow hr u.cursor.y
  have hsz : u.grid.size = u.rows := hr.main.1
  rw [frame_put, ← (show u.cursor.y = R.y from hS.2.2.2.2.1)]
  refine
    same_rowMend hS (y := u.cursor.y) (W := (u.getRow u.cursor.y).setIfInBounds x c) (M :=
      Row.mendNear ((u.getRow u.cursor.y).setIfInBounds x c) x) (C := fun x' y' =>
      if x' = x ∧ y' = u.cursor.y then c else R.cell x' y')
      (by
        rw [Array.size_setIfInBounds]; exact hrow.size)
      (fun i hi =>
        mendNear_at hrow.pairs Array.size_setIfInBounds (fun j hj _ => getD_set_ne _ _ _ _ _ hj)
          (by
            rw [Array.size_setIfInBounds, hrow.size]; exact hi))
      (fun i hi => ?_) (fun j _ hj i _ => ite_eq_right (fun h => hj h.2)) (fun i _ => ?_)
      (fun j _ hj i _ => ?_)
  · show
      (if i = x ∧ u.cursor.y = u.cursor.y then c else R.cell i u.cursor.y) = Array.getD _ i default
    by_cases hix : i = x
    · subst hix
      rw [ite_eq_left ⟨rfl, rfl⟩,
        getD_set_self _ _ _ _
          (by
            rw [hrow.size]; exact hi)]
    · rw [ite_eq_right (fun h => hix h.1), getD_set_ne _ _ _ _ _ hix]
      exact cell_of_same hS hy hi
  · rw [getD_modify_self _
        (by
          rw [Array.size_modify, hsz]; exact hy),
      getD_modify_self _
        (by
          rw [hsz]; exact hy)]
    rfl
  · rw [getD_modify_ne _ hj, getD_modify_ne _ hj]
    rfl

/-- Two cells written side by side in the cursor's row and the row mended, as the reference puts
them and mends. -/
theorem same_put2 {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (hy : u.cursor.y < u.rows) (x : Nat) (c c' : Cell) (hx : x + 1 < u.cols) :
    Ref.Same
      (screenOf (((u.putCell x u.cursor.y c).putCell (x + 1) u.cursor.y c').mendRow x u.cursor.y))
      (((R.put x R.y c).put (x + 1) R.y c').mend R.y) := by
  have hrow := rowOk_getRow hr u.cursor.y
  have hsz : u.grid.size = u.rows := hr.main.1
  have hf :
    ((u.putCell x u.cursor.y c).putCell (x + 1) u.cursor.y c').mendRow x u.cursor.y =
      { u with
        grid :=
          ((u.grid.modify u.cursor.y (·.setIfInBounds x c)).modify u.cursor.y
                (·.setIfInBounds (x + 1) c')).modify
            u.cursor.y (·.mendNear x) } :=
    rfl
  rw [hf, ← (show u.cursor.y = R.y from hS.2.2.2.2.1)]
  have hs1 : ((u.getRow u.cursor.y).setIfInBounds x c).size = u.cols := by
    rw [Array.size_setIfInBounds]; exact hrow.size
  refine
    same_rowMend hS (y := u.cursor.y) (W :=
      ((u.getRow u.cursor.y).setIfInBounds x c).setIfInBounds (x + 1) c') (M :=
      Row.mendNear (((u.getRow u.cursor.y).setIfInBounds x c).setIfInBounds (x + 1) c') x) (C :=
      fun x' y' =>
      if x' = x + 1 ∧ y' = u.cursor.y then c'
      else if x' = x ∧ y' = u.cursor.y then c else R.cell x' y')
      (by
        rw [Array.size_setIfInBounds]; exact hs1)
      (fun i hi =>
        mendNear_at hrow.pairs (by rw [Array.size_setIfInBounds, Array.size_setIfInBounds])
          (fun j hj hj' => by
            rw [Row.at, Row.at, getD_set_ne _ _ _ _ _ hj', getD_set_ne _ _ _ _ _ hj])
          (by
            rw [Array.size_setIfInBounds, hs1]; exact hi))
      (fun i hi => ?_)
      (fun j _ hj i _ => (ite_eq_right (fun h => hj h.2)).trans (ite_eq_right (fun h => hj h.2)))
      (fun i _ => ?_) (fun j _ hj i _ => ?_)
  · show
      (if i = x + 1 ∧ u.cursor.y = u.cursor.y then c'
        else if i = x ∧ u.cursor.y = u.cursor.y then c else R.cell i u.cursor.y) =
        Array.getD _ i default
    by_cases h1 : i = x + 1
    · subst h1
      rw [ite_eq_left ⟨rfl, rfl⟩,
        getD_set_self _ _ _ _
          (by
            rw [hs1]; exact hi)]
    · rw [ite_eq_right (fun h => h1 h.1), getD_set_ne _ _ _ _ _ h1]
      by_cases h0 : i = x
      · subst h0
        rw [ite_eq_left ⟨rfl, rfl⟩,
          getD_set_self _ _ _ _
            (by
              rw [hrow.size]; exact hi)]
      · rw [ite_eq_right (fun h => h0 h.1), getD_set_ne _ _ _ _ _ h0]
        exact cell_of_same hS hy hi
  · rw [getD_modify_self _
        (by
          rw [Array.size_modify, Array.size_modify, hsz]; exact hy),
      getD_modify_self _
        (by
          rw [Array.size_modify, hsz]; exact hy),
      getD_modify_self _
        (by
          rw [hsz]; exact hy)]
    rfl
  · rw [getD_modify_ne _ hj, getD_modify_ne _ hj, getD_modify_ne _ hj]
    rfl

/-! ## How rows end, and rule A -/

/-- A terminal whose row ends and history alone change, read against a screen with its row ends
and history replaced, when they agree. -/
theorem same_endsHist {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (E : Array End)
    (S : Ring) {e : Nat → End} (he : ∀ j < u.rows, endOf E u.rows j = e j) {l : List (Row × End)}
    (hl : historyOf S = l) :
    Ref.Same
      (screenOf
        { u with
          ends := E, sb := S })
      { R with
        ends := e, history := l } := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, -, h25, h26, -, h28⟩ :=
    hS
  exact
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, he, h25, h26, hl, h28⟩

/-- Rule A at a row of a terminal as the reference unpads above it, the rows of any width. -/
theorem same_unpadAbove {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R)
    (hrow : ∀ j, (u.getRow j).size = u.cols) {y : Nat} (hy : y < u.rows) :
    Ref.Same (screenOf (u.unpadAbove y)) (R.unpadAbove y) := by
  have hmain : R.main.isNone = u.altGrid.isNone :=
    (Same.parts hS).2.2.2.2.2.2.2.1.symm.trans (main_isNone u)
  obtain
    ⟨h1, -, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24, -, -, h27, -⟩ :=
    id hS
  dsimp only at h1 h27
  have hro : ∀ j < u.rows, R.rowOf j = u.getRow j := fun j hj =>
    (rowOf_same h1 (fun x hx => h3 j hj x hx)).symm.trans (ofFn_getD _ _ (hrow j))
  by_cases hy0 : y = 0
  · subst hy0
    unfold Ref.Screen.unpadAbove
    rw [ite_eq_left (rfl : (0 : Nat) = 0), hmain, ← h27, hro 0 hy]
    by_cases hc :
      (u.altGrid.isNone &&
          (historyOf u.sb).getLast?.all fun p => !Ref.padsBefore p.1 (u.getRow 0)) =
        true
    · rw [ite_eq_left hc]
      exact
        same_endsHist hS (u.unpadAbove 0).ends (u.unpadAbove 0).sb (e := R.ends)
          (fun j hj => h24 j hj) ((historyOf_unpadAbove_zero u).trans (ite_eq_left hc))
    · rw [ite_eq_right hc]
      exact
        same_endsHist hS (u.unpadAbove 0).ends (u.unpadAbove 0).sb (e := R.ends)
          (fun j hj => h24 j hj) (((historyOf_unpadAbove_zero u).trans (ite_eq_right hc)).trans h27)
  · unfold Ref.Screen.unpadAbove
    rw [ite_eq_right hy0, hro (y - 1) (by omega), hro y hy]
    have hl : historyOf (u.unpadAbove y).sb = R.history :=
      (congrArg historyOf (sb_unpadAbove_ne u y true hy0)).trans h27
    by_cases pb : Ref.padsBefore (u.getRow (y - 1)) (u.getRow y) = true
    · rw [ite_eq_left pb]
      refine
        same_endsHist hS (u.unpadAbove y).ends (u.unpadAbove y).sb (e := R.ends) (fun j hj => ?_) hl
      show (u.unpadAbove y).rowEnd j = R.ends j
      rw [rowEnd_unpadAbove_of, ite_eq_right (fun h => Bool.false_ne_true (h.2.2.2.symm.trans pb))]
      exact h24 j hj
    · rw [ite_eq_right pb]
      have pb' : Ref.padsBefore (u.getRow (y - 1)) (u.getRow y) = false := by simpa using pb
      refine
        same_endsHist hS (u.unpadAbove y).ends (u.unpadAbove y).sb (e := fun j =>
          if j = y - 1 then Ref.unpadded (R.ends (y - 1)) else R.ends j) (fun j hj => ?_) hl
      show (u.unpadAbove y).rowEnd j = if j = y - 1 then Ref.unpadded (R.ends (y - 1)) else R.ends j
      rw [rowEnd_unpadAbove_of]
      by_cases hj1 : j + 1 = y
      · rw [ite_eq_left ⟨rfl, hy0, hj1, pb'⟩, ite_eq_left (show j = y - 1 by omega),
          show y - 1 = j by omega]
        exact congrArg Ref.unpadded (h24 j hj)
      · rw [ite_eq_right (fun h => hj1 h.2.2.1), ite_eq_right (show ¬j = y - 1 by omega)]
        exact h24 j hj

/-- Rule A at the cursor's row as the reference unpads above it. -/
theorem same_unpadAbove_cur {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R)
    (hrow : ∀ j, (u.getRow j).size = u.cols) (hy : u.cursor.y < u.rows) :
    Ref.Same (screenOf (u.unpadAbove u.cursor.y)) (R.unpadAbove R.y) := by
  rw [← (show u.cursor.y = R.y from hS.2.2.2.2.1)]
  exact same_unpadAbove hS hrow hy

/-! ## Insert mode's shift -/

/-- Insert mode's shift of a renderable terminal's cursor row as the reference shifts it. -/
theorem printShift_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (hg : Good u) (w : Nat) :
    Ref.Same (screenOf (u.printShift w)) (if R.modes.insert then R.shift w else R) := by
  obtain ⟨-, -, -, h4, h5, -, -, h8, -⟩ := id hS
  dsimp only at h4 h5 h8
  unfold Vt.printShift
  rw [← h8]
  by_cases hi : u.modes.insert = true
  · rw [ite_eq_left hi, ite_eq_left hi]
    dsimp only
    unfold Ref.Screen.shift
    have hrow := rowOk_getRow hr u.cursor.y
    have hsz : u.grid.size = u.rows := hr.main.1
    refine
      same_rowMend hS (y := R.y) (W :=
        (List.range (u.cols - u.cursor.x - w)).foldl
          (fun (r : Row) iRev =>
            r.setIfInBounds (u.cols - 1 - iRev)
              ((u.getRow u.cursor.y).getD (u.cols - 1 - iRev - w) default))
          (u.getRow u.cursor.y))
        (M :=
        Row.mend
          ((List.range (u.cols - u.cursor.x - w)).foldl
            (fun (r : Row) iRev =>
              r.setIfInBounds (u.cols - 1 - iRev)
                ((u.getRow u.cursor.y).getD (u.cols - 1 - iRev - w) default))
            (u.getRow u.cursor.y)))
        (C := fun x y => if y = R.y ∧ R.x + w ≤ x then R.cell (x - w) y else R.cell x y)
        (by
          rw [size_foldl_set]; exact hrow.size)
        (fun i hi =>
          mend_at _
            (by
              rw [size_foldl_set, hrow.size]; exact hi))
        (fun i hi => ?_) (fun j _ hj i _ => ite_eq_right (fun h => hj h.1)) (fun i _ => ?_)
        (fun j _ hj i _ => ?_)
    · show
        (if R.y = R.y ∧ R.x + w ≤ i then R.cell (i - w) R.y else R.cell i R.y) =
          Array.getD _ i default
      rw [← h4, ← h5]
      rw [foldl_set_bwd (u.getRow u.cursor.y) (u.cols - 1) (u.cols - u.cursor.x - w) (by omega)
          (fun i => (u.getRow u.cursor.y).getD (i - w) default),
        hrow.size]
      by_cases hxi : u.cursor.x + w ≤ i
      · rw [ite_eq_left ⟨rfl, hxi⟩, ite_eq_left ⟨by omega, by omega, by omega⟩]
        exact cell_of_same hS hg.curY (by omega)
      · rw [ite_eq_right (fun h => hxi h.2), ite_eq_right (by omega)]
        exact cell_of_same hS hg.curY hi
    · rw [← h5,
        getD_set_self _ _ _ _
          (by
            rw [hsz]; exact hg.curY)]
      rfl
    · rw [getD_set_ne _ _ _ _ _ (fun h => hj (h.trans h5))]
      rfl
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact hS

/-! ## The place branch of a print -/

/-- Screens the same stay the same with one character for REP to repeat. -/
theorem same_setLast {a b : Ref.Screen} (h : Ref.Same a b) (l : Option Char) :
    Ref.Same { a with last := l } { b with last := l } := by
  obtain
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl, h18, h19, h20⟩

/-- A terminal and a screen the same stay the same with their cursors moved to equal columns. -/
theorem same_moveX {T : Vt} {S : Ref.Screen} (h : Ref.Same (screenOf T) S) {a b : Nat}
    (hx : a = b) :
    Ref.Same (screenOf { T with cursor := { T.cursor with x := a } }) { S with x := b } := by
  obtain
    ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, hx, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- A terminal and a screen the same stay the same with their cursors held at the last column, the
wrap armed under autowrap or where it was armed. -/
theorem same_hold {T : Vt} {S : Ref.Screen} (h : Ref.Same (screenOf T) S) :
    Ref.Same
      (screenOf
        { T with
          cursor :=
            { T.cursor with
              x := T.cols - 1, pending := true, armed := T.modes.wrap || T.cursor.armed } })
      { S with
        x := S.cols - 1, pending := true, armed := S.modes.wrap || S.armed } := by
  obtain
    ⟨h1, h2, h3, -, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27, h28⟩ :=
    h
  have hx : T.cols - 1 = S.cols - 1 := by rw [show T.cols = S.cols from h1]
  have ha : (T.modes.wrap || T.cursor.armed) = (S.modes.wrap || S.armed) := by
    rw [show T.modes = S.modes from h8, show T.cursor.armed = S.armed from h28]
  exact
    ⟨h1, h2, h3, hx, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26, h27, ha⟩

/-- A terminal and a screen the same stay the same with their cursors moved `w` columns right, no
hold and no wrap armed. -/
theorem same_step {T : Vt} {S : Ref.Screen} (h : Ref.Same (screenOf T) S) (w : Nat) :
    Ref.Same
      (screenOf
        { T with
          cursor :=
            { T.cursor with
              x := T.cursor.x + w, pending := false, armed := false } })
      { S with
        x := S.x + w, pending := false, armed := false } := by
  obtain
    ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27, -⟩ :=
    h
  have hx : T.cursor.x + w = S.x + w := by rw [show T.cursor.x = S.x from h4]
  exact
    ⟨h1, h2, h3, hx, h5, rfl, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26, h27, rfl⟩

/-- A terminal and a screen the same stay the same with the same row ending `e`. -/
theorem same_setEnd_rel {T : Vt} {S : Ref.Screen} (h : Ref.Same (screenOf T) S) {y y' : Nat}
    (hyy : y = y') (hy : y + 1 < T.rows) (e : End) :
    Ref.Same (screenOf (T.setEnd y e)) (S.setEnd y' e) := by
  subst hyy
  rw [setEnd_ok T _ e hy]
  exact same_setEnd h _ e

/-- How the cursor's row of a terminal ends is how the cursor's row of a screen the same ends. -/
theorem rowEnd_of_same {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R)
    (hy : u.cursor.y < u.rows) : u.rowEnd u.cursor.y = R.ends R.y := by
  obtain ⟨-, -, -, -, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24, -⟩ := id hS
  dsimp only at h5 h24
  rw [← h5]
  exact h24 _ hy

/-- A row set to end `e` ends `e`. -/
theorem rowEnd_setEnd_self (v : Vt) {y : Nat} (hy : y + 1 < v.rows) (e : End) :
    (v.setEnd y e).rowEnd y = e := by
  show endOf (setEndAt v.ends y e) v.rows y = e
  rw [endOf_setEndAt, ite_eq_left ⟨rfl, hy⟩]

/-- A write at the cursor of a terminal, mended, is the same write at the cursor of a screen the
same, mended. -/
theorem same_put_cur {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (hy : u.cursor.y < u.rows) (c : Cell) :
    Ref.Same (screenOf ((u.putCell u.cursor.x u.cursor.y c).mendRow u.cursor.x u.cursor.y))
      ((R.put R.x R.y c).mend R.y) := by
  rw [← (show u.cursor.x = R.x from hS.2.2.2.1)]
  exact same_put hS hr hy u.cursor.x c

/-- A glyph and its shadow written at the cursor of a terminal, mended, are the same writes at the
cursor of a screen the same, mended. -/
theorem same_put2_cur {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (hy : u.cursor.y < u.rows) (c c' : Cell) (hx : u.cursor.x + 1 < u.cols) :
    Ref.Same
      (screenOf
        (((u.putCell u.cursor.x u.cursor.y c).putCell (u.cursor.x + 1) u.cursor.y c').mendRow
          u.cursor.x u.cursor.y))
      (((R.put R.x R.y c).put (R.x + 1) R.y c').mend R.y) := by
  rw [← (show u.cursor.x = R.x from hS.2.2.2.1)]
  exact same_put2 hS hr hy u.cursor.x c c' hx

/-- A wrap of a renderable terminal is the same wrap of a screen the same. -/
theorem wrapEnding_same {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (htb : u.top ≤ u.bot) (hb : u.bot < u.rows) (hle : u.sb.data.size ≤ sbCap) (e : End) :
    Ref.Same (screenOf (u.wrapEnding e)) (R.wrapEnding e) :=
  same_trans (wrapEnding_full hr.main.1 (fun j => (rowOk_getRow hr j).size) htb hb hle e)
    (same_wrapEnding hS htb hb e)

/-- An early wrap of a renderable terminal is the same early wrap of a screen the same. -/
theorem wrapEarly_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hr : Renderable u)
    (hy : u.cursor.y < u.rows) (htb : u.top ≤ u.bot) (hb : u.bot < u.rows)
    (hle : u.sb.data.size ≤ sbCap) (p : Pen) :
    Ref.Same (screenOf (u.wrapEarly p)) (R.wrapEarly p) := by
  have h4 : u.cursor.x = R.x := hS.2.2.2.1
  have hr1 :
    Renderable ((u.putCell u.cursor.x u.cursor.y (Cell.erased p)).mendRow u.cursor.x u.cursor.y) :=
    renderable_write_mend hr u.cursor.x u.cursor.y
      (fun v => v.putCell u.cursor.x u.cursor.y (Cell.erased p))
      (gridOkExcept_putCell (gridOkExcept_of_gridOk _ hr.main) _ _ (cellOk_erased p))
      (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  have h2 :=
    same_unpadAbove_cur (same_put hS hr hy u.cursor.x (Cell.erased p))
      (fun j => (rowOk_getRow hr1 j).size) hy
  have h3 := wrapEnding_same h2 (renderable_unpadAbove hr1 _ _) htb hb hle .padded
  unfold Vt.wrapEarly Ref.Screen.wrapEarly
  rw [← h4]
  exact h3

/-- A wrap's resolution in a terminal that keeps its invariants, unless the wrap is armed with
autowrap off, is the reference's. -/
theorem printWrap_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) (hn : ¬(u.cursor.armed = true ∧ u.modes.wrap = false)) :
    Ref.Same (screenOf u.printWrap)
      (if R.armed ∧ R.modes.wrap then R.wrapEnding .soft else { R with pending := false }) := by
  have h8 : u.modes = R.modes := hS.2.2.2.2.2.2.2.1
  have h28 : u.cursor.armed = R.armed := same_armed_eq hS
  unfold Vt.printWrap
  by_cases ha : u.cursor.armed = true
  · have hw : u.modes.wrap = true := by
      cases hwv : u.modes.wrap
      · exact absurd ⟨ha, hwv⟩ hn
      · rfl
    rw [ite_eq_left ha, ite_eq_left hw,
      ite_eq_left
        (show R.armed = true ∧ R.modes.wrap = true by
          rw [← h28, ← h8]; exact ⟨ha, hw⟩)]
    exact wrapEnding_rel hS hg hr .soft
  · rw [ite_eq_right ha,
      ite_eq_right
        (show ¬(R.armed = true ∧ R.modes.wrap = true) by
          rw [← h28]; exact fun hb => ha hb.1)]
    have hRa : ({ R with pending := false } : Ref.Screen).armed = false := by
      show R.armed = false
      rw [← h28]; simpa using ha
    exact same_armed_left (same_pending hS false) hRa

/-- The early wrap of a wide character in a terminal that keeps its invariants is the
reference's. -/
theorem printWideWrap_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) (w : Nat) {p : Pen} (hp : u.pen = p) :
    Ref.Same (screenOf (u.printWideWrap w))
      (if w = 2 ∧ 2 ≤ R.cols ∧ R.cols ≤ R.x + 1 ∧ R.modes.wrap = true then R.wrapEarly p
      else R) := by
  have h1 : u.cols = R.cols := hS.1
  have h4 : u.cursor.x = R.x := hS.2.2.2.1
  have h8 : u.modes = R.modes := hS.2.2.2.2.2.2.2.1
  subst hp
  unfold Vt.printWideWrap
  split
  · rename_i hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨hw, hc2⟩, hcx⟩, hwr⟩ := hb
    have hc : w = 2 ∧ 2 ≤ R.cols ∧ R.cols ≤ R.x + 1 ∧ R.modes.wrap = true := by
      rw [← h1, ← h4, ← h8]
      exact ⟨hw, hc2, hcx, hwr⟩
    rw [ite_eq_left hc]
    exact wrapEarly_rel hS hr hg.curY hg.topLe hg.botLt hg.sbLe u.pen
  · rename_i hb
    have hc : ¬(w = 2 ∧ 2 ≤ R.cols ∧ R.cols ≤ R.x + 1 ∧ R.modes.wrap = true) := by
      rw [← h1, ← h4, ← h8]
      rintro ⟨hw, hc2, hcx, hwr⟩
      apply hb
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨hw, hc2⟩, hcx⟩, hwr⟩
    rw [ite_eq_right hc]
    exact hS

/-- A print of two columns at the last column stores a blank in the pen. -/
theorem printPut_blank (u : Vt) (c : Char) {w : Nat} (h : w = 2 ∧ u.cols ≤ u.cursor.x + 1) :
    u.printPut c w =
      Vt.mendRow
        (u.putCell u.cursor.x u.cursor.y { base := ' ', marks := [], width := 1, pen := u.pen })
        u.cursor.x u.cursor.y := by
  unfold Vt.printPut
  dsimp only
  exact ite_eq_left (by simp [h.1, h.2])

/-- A print of two columns with room for both stores the glyph and its shadow. -/
theorem printPut_wide (u : Vt) (c : Char) {w : Nat} (hw : w = 2) (h : u.cursor.x + 1 < u.cols) :
    u.printPut c w =
      Vt.mendRow
        (Vt.putCell
          (u.putCell u.cursor.x u.cursor.y { base := c, marks := [], width := w, pen := u.pen })
          (u.cursor.x + 1) u.cursor.y { base := ' ', marks := [], width := 0, pen := u.pen })
        u.cursor.x u.cursor.y := by
  unfold Vt.printPut
  dsimp only
  rw [ite_eq_right
      (by
        simp [hw]; omega)]
  exact ite_eq_left (by simp [hw])

/-- A print of other than two columns stores the glyph. -/
theorem printPut_narrow (u : Vt) (c : Char) {w : Nat} (hw : w ≠ 2) :
    u.printPut c w =
      Vt.mendRow
        (u.putCell u.cursor.x u.cursor.y { base := c, marks := [], width := w, pen := u.pen })
        u.cursor.x u.cursor.y := by
  unfold Vt.printPut
  dsimp only
  rw [ite_eq_right (by simp [hw])]
  exact ite_eq_right (by simp [hw])

/-- The cursor's advance past a print and the row above unpadded, from a terminal and a screen the
same, as the reference's. -/
theorem advance_tail_rel {U : Vt} {S : Ref.Screen} (hS : Ref.Same (screenOf U) S)
    (hrow : ∀ j, (U.getRow j).size = U.cols) (hy : U.cursor.y < U.rows)
    (hi : U.modes.insert = true → U.rowEnd U.cursor.y ≠ .padded) (w : Nat) :
    Ref.Same (screenOf ((U.printAdvance w).unpadAbove (U.printAdvance w).cursor.y))
      (let s := if S.cols ≤ S.x + w ∧ S.ends S.y = .padded then S.setEnd S.y .soft else S
        let s :=
        if s.cols ≤ s.x + w then
          { s with
            x := s.cols - 1, pending := true, armed := s.modes.wrap || s.armed }
        else
          { s with
            x := s.x + w, pending := false, armed := false }
        s.unpadAbove s.y) := by
  have h1 : U.cols = S.cols := hS.1
  have h4 : U.cursor.x = S.x := hS.2.2.2.1
  have h5 : U.cursor.y = S.y := hS.2.2.2.2.1
  have he : U.rowEnd U.cursor.y = S.ends S.y := rowEnd_of_same hS hy
  unfold Vt.printAdvance Vt.printEnds
  dsimp only
  split
  · rename_i hc
    have hc' : S.cols ≤ S.x + w := by
      rw [← h1, ← h4]; exact hc
    split
    · rename_i hb
      have hp : U.rowEnd U.cursor.y = .padded := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact hb.2
      have hq : S.cols ≤ S.x + w ∧ S.ends S.y = .padded := ⟨hc', he.symm.trans hp⟩
      rw [ite_eq_left hq,
        ite_eq_left (show (S.setEnd S.y .soft).cols ≤ (S.setEnd S.y .soft).x + w from hc')]
      exact
        same_unpadAbove_cur (same_hold (same_setEnd_rel hS h5 (lt_of_rowEnd_padded hp) .soft)) hrow
          hy
    · rename_i hb
      have hp : U.rowEnd U.cursor.y ≠ .padded := by
        intro h
        apply hb
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨Or.inr hc, h⟩
      have hq : ¬(S.cols ≤ S.x + w ∧ S.ends S.y = .padded) := fun h => hp (he.trans h.2)
      rw [ite_eq_right hq, ite_eq_left hc']
      exact same_unpadAbove_cur (same_hold hS) hrow hy
  · rename_i hc
    have hc' : ¬S.cols ≤ S.x + w := by
      rw [← h1, ← h4]; exact hc
    split
    · rename_i hb
      exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      rcases hb with ⟨hb | hb, hp⟩
      · exact hi hb hp
      · exact hc hb
    · have hq : ¬(S.cols ≤ S.x + w ∧ S.ends S.y = .padded) := fun h => hc' h.1
      rw [ite_eq_right hq, ite_eq_right hc']
      exact same_unpadAbove_cur (same_step hS w) hrow hy

/-- A glyph laid at the cursor of a terminal that keeps its invariants, with its advance and the
row above unpadded, as the reference lays it on a screen the same. -/
theorem lay_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) {D : Char} (hD : Emittable D) {k : Nat} (hk : charWidth D = k) {p : Pen}
    (hp : u.pen = p) {g : Cell} (hgc : g = { base := D, width := k, pen := p })
    (hi : u.modes.insert = true → u.rowEnd u.cursor.y ≠ .padded) :
    Ref.Same
      (screenOf
        (((u.printPut D k).printAdvance k).unpadAbove ((u.printPut D k).printAdvance k).cursor.y))
      (R.lay g) := by
  have h1 : u.cols = R.cols := hS.1
  have h4 : u.cursor.x = R.x := hS.2.2.2.1
  have hgw : g.width = k := by rw [hgc]
  have hr4 := renderable_printPut hr D k hD hk
  unfold Ref.Screen.lay
  subst hp
  by_cases hb : g.width = 2 ∧ R.cols ≤ R.x + 1
  · have he :=
      printPut_blank u D (w := k)
        ⟨hgw.symm.trans hb.1, by
          rw [h1, h4]; exact hb.2⟩
    rw [ite_eq_left hb]
    rw [he] at hr4 ⊢
    subst hgc
    exact
      advance_tail_rel
        (same_put_cur hS hr hg.curY { base := ' ', marks := [], width := 1, pen := u.pen })
        (fun j => (rowOk_getRow hr4 j).size) hg.curY hi k
  · rw [ite_eq_right hb]
    by_cases h2 : g.width = 2
    · have hx : u.cursor.x + 1 < u.cols := by
        have : ¬R.cols ≤ R.x + 1 := fun h => hb ⟨h2, h⟩
        omega
      have he := printPut_wide u D (hgw.symm.trans h2) hx
      rw [ite_eq_left h2]
      rw [he] at hr4 ⊢
      subst hgc
      exact
        advance_tail_rel
          (same_put2_cur hS hr hg.curY { base := D, marks := [], width := k, pen := u.pen }
            { base := ' ', marks := [], width := 0, pen := u.pen } hx)
          (fun j => (rowOk_getRow hr4 j).size) hg.curY hi k
    · have he := printPut_narrow u D (fun h => h2 (hgw.trans h))
      rw [ite_eq_right h2]
      rw [he] at hr4 ⊢
      subst hgc
      exact
        advance_tail_rel
          (same_put_cur hS hr hg.curY { base := D, marks := [], width := k, pen := u.pen })
          (fun j => (rowOk_getRow hr4 j).size) hg.curY hi k

/-- In insert mode a print into a row that ends padded ends the row soft. -/
theorem printEnds_padded (v : Vt) (w : Nat) (hi : v.modes.insert = true)
    (hp : v.rowEnd v.cursor.y = .padded) : v.printEnds w = v.setEnd v.cursor.y .soft := by
  unfold Vt.printEnds
  rw [ite_eq_left (by simp [hi, hp])]
  rfl

/-- A row set to end soft before a print in insert mode, as the print would end it, leaves the
print's advance as it is. -/
theorem printAdvance_soft {v : Vt} {y : Nat} (hyc : v.cursor.y = y) (hi : v.modes.insert = true)
    (hp : v.rowEnd y = .padded) (w : Nat) :
    (v.setEnd y .soft).printAdvance w = v.printAdvance w := by
  subst hyc
  have hs := rowEnd_setEnd_self v (lt_of_rowEnd_padded hp) .soft
  have E1 : ((v.setEnd v.cursor.y .soft).printEnds w).ends = (v.printEnds w).ends := by
    rw [printEnds_padded v w hi hp]
    unfold Vt.printEnds
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact absurd (hs.symm.trans h.2) (by decide)
    · rfl
  unfold Vt.printAdvance
  rw [E1]
  rfl

/-- A write commutes with a row set to end `e`. -/
theorem printPut_setEnd (u : Vt) (y : Nat) (e : End) (c : Char) (w : Nat) :
    (u.setEnd y e).printPut c w = (u.printPut c w).setEnd y e := by
  unfold Vt.printPut Vt.setEnd
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- A row of a terminal in insert mode that ends padded, set to end soft before a write, leaves the
write's advance as it is. -/
theorem putAdvance_soft {u : Vt} (hi : u.modes.insert = true) (hp : u.rowEnd u.cursor.y = .padded)
    (c : Char) (w : Nat) :
    ((u.setEnd u.cursor.y .soft).printPut c w).printAdvance w =
      (u.printPut c w).printAdvance w := by
  have hyc : (u.printPut c w).cursor.y = u.cursor.y :=
    (congrArg (fun v : Vt => v.cursor.y) (frame_printPut u c w) :)
  have hi' : (u.printPut c w).modes.insert = true :=
    (congrArg (fun v : Vt => v.modes.insert) (frame_printPut u c w) :).trans hi
  have hp' : (u.printPut c w).rowEnd u.cursor.y = .padded :=
    (congrArg (fun v : Vt => v.rowEnd u.cursor.y) (frame_printPut u c w) :).trans hp
  rw [printPut_setEnd]
  exact printAdvance_soft hyc hi' hp' w

/-- Insert mode's shift and the glyph laid after it, from a terminal that keeps its invariants, as
the reference shifts and lays it on a screen the same. -/
theorem shift_lay_rel {u : Vt} {S : Ref.Screen} (hS : Ref.Same (screenOf u) S) (hg : Good u)
    (hr : Renderable u) {D : Char} (hD : Emittable D) {k : Nat} (hk : charWidth D = k) {p : Pen}
    (hp : u.pen = p) {g : Cell} (hgc : g = { base := D, width := k, pen := p }) :
    Ref.Same
      (screenOf
        ((((u.printShift k).printPut D k).printAdvance k).unpadAbove
          (((u.printShift k).printPut D k).printAdvance k).cursor.y))
      ((if S.modes.insert then
            if (S.shift k).ends (S.shift k).y = .padded then (S.shift k).setEnd (S.shift k).y .soft
            else S.shift k
          else S).lay
        g) := by
  have hS3 := printShift_rel hS hr hg k
  have hg3 := Good.printShift k hg
  have hr3 := renderable_printShift hr k
  have hm3 : (u.printShift k).modes = u.modes :=
    (congrArg (fun v : Vt => v.modes) (frame_printShift u k) :)
  have hp3 : (u.printShift k).pen = u.pen :=
    (congrArg (fun v : Vt => v.pen) (frame_printShift u k) :)
  have h8 : u.modes = S.modes := hS.2.2.2.2.2.2.2.1
  by_cases hins : S.modes.insert = true
  · rw [ite_eq_left hins] at hS3 ⊢
    by_cases hpad : (S.shift k).ends (S.shift k).y = .padded
    · rw [ite_eq_left hpad]
      have hins3 : (u.printShift k).modes.insert = true := by
        rw [hm3, h8]; exact hins
      have hpad3 : (u.printShift k).rowEnd (u.printShift k).cursor.y = .padded :=
        (rowEnd_of_same hS3 hg3.curY).trans hpad
      have hr1 := lt_of_rowEnd_padded hpad3
      rw [← putAdvance_soft hins3 hpad3 D k]
      have hs := rowEnd_setEnd_self (u.printShift k) hr1 .soft
      have hy3 : (u.printShift k).cursor.y = (S.shift k).y := hS3.2.2.2.2.1
      exact
        lay_rel (same_setEnd_rel hS3 hy3 hr1 .soft) (Good.setEnd _ _ hg3)
          (renderable_setEnd hr3 _ _) hD hk (hp3.trans hp) hgc
          (fun _ h => absurd (hs.symm.trans h) (by decide))
    · rw [ite_eq_right hpad]
      exact
        lay_rel hS3 hg3 hr3 hD hk (hp3.trans hp) hgc
          (fun _ => by
            rw [rowEnd_of_same hS3 hg3.curY]; exact hpad)
  · rw [ite_eq_right hins] at hS3 ⊢
    exact
      lay_rel hS3 hg3 hr3 hD hk (hp3.trans hp) hgc
        (fun h =>
          absurd
            (by
              rw [hm3, h8] at h; exact h)
            hins)

/-- The reference lays a glyph as it would with any hold. -/
theorem lay_pending (t : Ref.Screen) (p : Bool) (g : Cell) :
    ({ t with pending := p } : Ref.Screen).lay g = t.lay g := by
  unfold Ref.Screen.lay
  dsimp only
  repeat' split
  all_goals
    first
    | rfl
    | (exfalso; contradiction)

/-- The reference's insert shift keeps the hold. -/
theorem shift_pending (s : Ref.Screen) (p : Bool) (n : Nat) :
    ({ s with pending := p } : Ref.Screen).shift n = { s.shift n with pending := p } := rfl

/-- With autowrap off the reference places a glyph as insert mode shifts the row and the glyph is
laid, from the screen with its hold. -/
theorem place_nowrap {s : Ref.Screen} (hw : s.modes.wrap = false) (g : Cell) :
    s.place g =
      (if s.modes.insert then
            if (s.shift g.width).ends (s.shift g.width).y = .padded then
              (s.shift g.width).setEnd (s.shift g.width).y .soft
            else s.shift g.width
          else s).lay
        g := by
  unfold Ref.Screen.place
  dsimp only
  rw [ite_eq_right (show ¬(s.armed = true ∧ s.modes.wrap = true) by simp [hw])]
  dsimp only
  rw [ite_eq_right
      (show ¬(g.width = 2 ∧ 2 ≤ s.cols ∧ s.cols ≤ s.x + 1 ∧ s.modes.wrap = true) by simp [hw]),
    shift_pending]
  dsimp only
  split
  · split
    · exact lay_pending ((s.shift g.width).setEnd (s.shift g.width).y .soft) false g
    · exact lay_pending (s.shift g.width) false g
  · exact lay_pending s false g

/-- A glyph placed at the cursor of a terminal that keeps its invariants, as the reference places
it on a screen the same. -/
theorem place_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) {D : Char} (hD : Emittable D) {k : Nat} (hk : charWidth D = k) :
    Ref.Same
      (screenOf
        (((((u.printWrap.printWideWrap k).printShift k).printPut D k).printAdvance k).unpadAbove
          ((((u.printWrap.printWideWrap k).printShift k).printPut D k).printAdvance k).cursor.y))
      (R.place { base := D, width := k, pen := R.pen }) := by
  have h7 : u.pen = R.pen := hS.2.2.2.2.2.2.1
  have hp1 : u.printWrap.pen = u.pen := (congrArg (fun v : Vt => v.pen) (frame_printWrap u) :)
  have hg1 := Good.printWrap hg
  have hr1 := renderable_printWrap hr
  have hp2 : (u.printWrap.printWideWrap k).pen = u.printWrap.pen :=
    (congrArg (fun v : Vt => v.pen) (frame_printWideWrap u.printWrap k) :)
  by_cases hn : u.cursor.armed = true ∧ u.modes.wrap = false
  · have h8 : u.modes = R.modes := hS.2.2.2.2.2.2.2.1
    have hwR : R.modes.wrap = false := by
      rw [← h8]; exact hn.2
    have e : u.printWrap = u := by
      unfold Vt.printWrap
      rw [ite_eq_left hn.1, ite_eq_right (show ¬u.modes.wrap = true by simp [hn.2])]
    have hS1 : Ref.Same (screenOf u.printWrap) R := by
      rw [e]; exact hS
    have hW := printWideWrap_rel hS1 hg1 hr1 k (hp1.trans h7)
    rw [ite_eq_right
        (show ¬(k = 2 ∧ 2 ≤ R.cols ∧ R.cols ≤ R.x + 1 ∧ R.modes.wrap = true) by simp [hwR])] at hW
    rw [place_nowrap hwR]
    exact
      shift_lay_rel hW (Good.printWideWrap k hg1) (renderable_printWideWrap hr1 k) hD hk
        ((hp2.trans hp1).trans h7) rfl
  · exact
      shift_lay_rel (printWideWrap_rel (printWrap_rel hS hg hr hn) hg1 hr1 k (hp1.trans h7))
        (Good.printWideWrap k hg1) (renderable_printWideWrap hr1 k) hD hk ((hp2.trans hp1).trans h7)
        rfl

/-! ## The mark branch of a print -/

/-- The column a mark joins in a terminal that keeps its invariants is the reference's on a screen
the same. -/
theorem markCol_target {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u) :
    u.markCol = R.target := by
  have h4 : u.cursor.x = R.x := hS.2.2.2.1
  have h5 : u.cursor.y = R.y := hS.2.2.2.2.1
  have h6 : u.cursor.pending = R.pending := hS.2.2.2.2.2.1
  have hx :
    (if u.cursor.pending = true then u.cursor.x else u.cursor.x - 1) =
      if R.pending = true then R.x else R.x - 1 := by
    rw [h4, h6]
  have hlt : (if u.cursor.pending = true then u.cursor.x else u.cursor.x - 1) < u.cols := by
    have := hg.curX
    split <;> omega
  have hc :
    u.getCell (if u.cursor.pending = true then u.cursor.x else u.cursor.x - 1) u.cursor.y =
      R.cell (if R.pending = true then R.x else R.x - 1) R.y := by
    rw [← hx, ← h5]
    exact (cell_of_same hS hg.curY hlt).symm
  unfold Vt.markCol Ref.Screen.target
  dsimp only
  rw [hc, hx]
  generalize (if R.pending = true then R.x else R.x - 1) = X
  by_cases hb : (R.cell X R.y).width = 0 ∧ X ≠ 0
  · rw [ite_eq_left hb, ite_eq_left (by simp [hb.1, hb.2])]
  · rw [ite_eq_right hb, ite_eq_right (by simpa using hb)]

/-- The glyph a mark joins in a terminal that keeps its invariants is the reference's on a screen
the same. -/
theorem getCell_markCol {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u) :
    u.getCell u.markCol u.cursor.y = R.cell R.target R.y := by
  rw [← markCol_target hS hg, ← (show u.cursor.y = R.y from hS.2.2.2.2.1)]
  exact (cell_of_same hS hg.curY (Good.markCol_lt hg)).symm

/-- A regional indicator joins the glyph a mark joins in a terminal that keeps its invariants
exactly when the reference joins it on a screen the same. -/
theorem joinsFlag_iff {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (c : Char) :
    u.joinsFlag c = true ↔
      Ref.regional c = true ∧
        (R.pending = true ∨ R.x ≠ 0) ∧
        Ref.regional (R.cell R.target R.y).base = true ∧ (R.cell R.target R.y).marks = [] := by
  have h4 : u.cursor.x = R.x := hS.2.2.2.1
  have h6 : u.cursor.pending = R.pending := hS.2.2.2.2.2.1
  unfold Vt.joinsFlag
  dsimp only
  rw [getCell_markCol hS hg, ← h4, ← h6]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff, and_assoc]

/-- A mark widens the glyph it joins in a terminal that keeps its invariants exactly when the
reference widens it on a screen the same. -/
theorem widens_iff {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (c : Char) :
    u.widens c = true ↔
      ¬8 ≤ (R.cell R.target R.y).marks.length ∧
        (R.cell R.target R.y).width = 1 ∧
        Ref.glyphWidth (R.cell R.target R.y).base ((R.cell R.target R.y).marks ++ [c]) = 2 := by
  unfold Vt.widens
  dsimp only
  rw [getCell_markCol hS hg]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.not_le, and_assoc]

/-- A mark on a glyph that holds eight marks leaves the terminal as it is. -/
theorem printMark_full {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (c : Char) (h : 8 ≤ (R.cell R.target R.y).marks.length) : u.printMark c = u := by
  have h' : (u.getCell u.markCol u.cursor.y).marks.length ≥ 8 := by
    rw [getCell_markCol hS hg]
    exact h
  unfold Vt.printMark
  dsimp only
  rw [ite_eq_left h']

/-- A mark on a glyph with room for it joins it, the row ending soft when the glyph is at the last
column of a row that ends padded. -/
theorem printMark_open (u : Vt) (c : Char)
    (h : ¬8 ≤ (u.getCell u.markCol u.cursor.y).marks.length) :
    u.printMark c =
      if u.cols ≤ u.markCol + 1 ∧ u.rowEnd u.cursor.y = .padded then
        ((u.putCell u.markCol u.cursor.y
                  { u.getCell u.markCol u.cursor.y with
                    marks := (u.getCell u.markCol u.cursor.y).marks ++ [c] }).mendRow
              u.markCol u.cursor.y).setEnd
          u.cursor.y .soft
      else
        (u.putCell u.markCol u.cursor.y
              { u.getCell u.markCol u.cursor.y with
                marks := (u.getCell u.markCol u.cursor.y).marks ++ [c] }).mendRow
          u.markCol u.cursor.y := by
  unfold Vt.printMark
  dsimp only
  rw [ite_eq_right (show ¬(u.getCell u.markCol u.cursor.y).marks.length ≥ 8 from h)]
  by_cases hb : u.cols ≤ u.markCol + 1 ∧ u.rowEnd u.cursor.y = .padded
  · rw [ite_eq_left hb, ite_eq_left (by simp [hb.1, hb.2])]
    rfl
  · rw [ite_eq_right hb, ite_eq_right (by simpa using hb)]
    rfl

/-- The reference's join of the mark `m` to the glyph at column `t`, its row ending soft when that
is the last column of a row that ends padded. -/
theorem join_eq (s : Ref.Screen) (t : Nat) (m : Char) :
    s.join t m =
      if s.cols ≤ t + 1 ∧ s.ends s.y = .padded then
        ((s.put t s.y { s.cell t s.y with marks := (s.cell t s.y).marks ++ [m] }).mend s.y).setEnd
          s.y .soft
      else (s.put t s.y { s.cell t s.y with marks := (s.cell t s.y).marks ++ [m] }).mend s.y := rfl

/-- The reference's join leaves the character REP repeats as it is. -/
theorem join_last (s : Ref.Screen) (t : Nat) (m : Char) (l : Option Char) :
    ({ s with last := l } : Ref.Screen).join t m = { s.join t m with last := l } := by
  rw [join_eq, join_eq]
  dsimp only
  split <;> rfl

/-- A mark joined to its glyph in a terminal that keeps its invariants, as the reference joins it
on a screen the same. -/
theorem join_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) (c : Char) (h8 : ¬8 ≤ (R.cell R.target R.y).marks.length) :
    Ref.Same (screenOf (u.printMark c)) (R.join R.target c) := by
  have ht := markCol_target hS hg
  have hcell := getCell_markCol hS hg
  have h1 : u.cols = R.cols := hS.1
  have h5 : u.cursor.y = R.y := hS.2.2.2.2.1
  have he := rowEnd_of_same hS hg.curY
  have hP0 :
    Ref.Same
      (screenOf
        ((u.putCell u.markCol u.cursor.y
              { u.getCell u.markCol u.cursor.y with
                marks := (u.getCell u.markCol u.cursor.y).marks ++ [c] }).mendRow
          u.markCol u.cursor.y))
      ((R.put R.target R.y
            { R.cell R.target R.y with marks := (R.cell R.target R.y).marks ++ [c] }).mend
        R.y) := by
    rw [hcell, ← ht]
    exact same_put hS hr hg.curY u.markCol _
  have hm : ¬8 ≤ (u.getCell u.markCol u.cursor.y).marks.length := by
    rw [hcell]
    exact h8
  rw [printMark_open u c hm, join_eq]
  by_cases hc : R.cols ≤ R.target + 1 ∧ R.ends R.y = .padded
  · have hcu : u.cols ≤ u.markCol + 1 ∧ u.rowEnd u.cursor.y = .padded := by
      rw [h1, ht, he]
      exact hc
    rw [ite_eq_left hcu, ite_eq_left hc]
    exact same_setEnd_rel hP0 h5 (lt_of_rowEnd_padded hcu.2) .soft
  · have hcu : ¬(u.cols ≤ u.markCol + 1 ∧ u.rowEnd u.cursor.y = .padded) := by
      rw [h1, ht, he]
      exact hc
    rw [ite_eq_right hcu, ite_eq_right hc]
    exact hP0

/-- A wide glyph's lay from a cursor with no wrap armed reads no hold. -/
theorem layWide_pending (v : Vt) (a : Nat) (b : Bool) (g : Cell) (ha : v.cursor.armed = false) :
    Vt.layWide
        { v with
          cursor :=
            { v.cursor with
              x := a, pending := b, armed := false } }
        g =
      Vt.layWide { v with cursor := { v.cursor with x := a } } g := by
  rw [← ha]
  rfl

/-- An early wrap reads no hold and no armed wrap. -/
theorem wrapEarly_pending (v : Vt) (a : Nat) (b e : Bool) (p : Pen) :
    Vt.wrapEarly
        { v with
          cursor :=
            { v.cursor with
              x := a, pending := b, armed := e } }
        p =
      Vt.wrapEarly { v with cursor := { v.cursor with x := a } } p := rfl

/-- An early wrap keeps the screen's width. -/
theorem cols_wrapEarly (v : Vt) (p : Pen) : (v.wrapEarly p).cols = v.cols := by
  unfold Vt.wrapEarly
  rw [frame_wrapEnding]
  rfl

/-- A wide glyph laid at the cursor of a terminal, with its advance and the row above unpadded, as
the reference advances on a screen the same as the terminal with the glyph written. -/
theorem layWide_tail {u B : Vt} {g : Cell} {S : Ref.Screen}
    (hB :
      ((u.putCell u.cursor.x u.cursor.y g).putCell (u.cursor.x + 1) u.cursor.y
              (Cell.shadow g)).mendRow
          u.cursor.x u.cursor.y =
        B)
    (hS : Ref.Same (screenOf B) S) (hrow : ∀ j, (B.getRow j).size = B.cols)
    (hy : u.cursor.y < u.rows) :
    Ref.Same (screenOf (u.layWide g))
      (let s := if S.cols ≤ S.x + 2 ∧ S.ends S.y = .padded then S.setEnd S.y .soft else S
        let s :=
        if s.cols ≤ s.x + 2 then
          { s with
            x := s.cols - 1, pending := true, armed := s.modes.wrap || s.armed }
        else
          { s with
            x := s.x + 2, pending := false, armed := false }
        s.unpadAbove s.y) := by
  subst hB
  have h1 : u.cols = S.cols := hS.1
  have h4 : u.cursor.x = S.x := hS.2.2.2.1
  have h5 : u.cursor.y = S.y := hS.2.2.2.2.1
  have he : u.rowEnd u.cursor.y = S.ends S.y := (rowEnd_of_same hS hy :)
  unfold Vt.layWide
  dsimp only
  split
  · rename_i hc
    have hc' : S.cols ≤ S.x + 2 := by
      rw [← h1, ← h4]; exact hc
    split
    · rename_i hp
      have hp' : u.rowEnd u.cursor.y = .padded := by simpa using hp
      have hq : S.cols ≤ S.x + 2 ∧ S.ends S.y = .padded := ⟨hc', he.symm.trans hp'⟩
      rw [ite_eq_left hq,
        ite_eq_left (show (S.setEnd S.y .soft).cols ≤ (S.setEnd S.y .soft).x + 2 from hc')]
      exact
        same_unpadAbove_cur (same_hold (same_setEnd_rel hS h5 (lt_of_rowEnd_padded hp') .soft)) hrow
          hy
    · rename_i hp
      have hp' : u.rowEnd u.cursor.y ≠ .padded := by simpa using hp
      have hq : ¬(S.cols ≤ S.x + 2 ∧ S.ends S.y = .padded) := fun h => hp' (he.trans h.2)
      rw [ite_eq_right hq, ite_eq_left hc']
      exact same_unpadAbove_cur (same_hold hS) hrow hy
  · rename_i hc
    have hc' : ¬S.cols ≤ S.x + 2 := by
      rw [← h1, ← h4]; exact hc
    have hq : ¬(S.cols ≤ S.x + 2 ∧ S.ends S.y = .padded) := fun h => hc' h.1
    rw [ite_eq_right hq, ite_eq_right hc']
    exact same_unpadAbove_cur (same_step hS 2) hrow hy

/-- A wide glyph laid at the cursor of a renderable terminal, with a column after the cursor, as
the reference lays it on a screen the same. -/
theorem layWide_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R)
    (hy : u.cursor.y < u.rows) (hr : Renderable u) {g : Cell} (hgok : CellOk g) (hw : g.width = 2)
    (hx : u.cursor.x + 1 < u.cols) : Ref.Same (screenOf (u.layWide g)) (R.lay g) := by
  have h1 : u.cols = R.cols := hS.1
  have h4 : u.cursor.x = R.x := hS.2.2.2.1
  have hrm :
    Renderable
      (((u.putCell u.cursor.x u.cursor.y g).putCell (u.cursor.x + 1) u.cursor.y
            (Cell.shadow g)).mendRow
        u.cursor.x u.cursor.y) :=
    renderable_write_mend hr _ _
      (fun v => (v.putCell u.cursor.x u.cursor.y g).putCell (u.cursor.x + 1) u.cursor.y _)
      (gridOkExcept_putCell (gridOkExcept_putCell (gridOkExcept_of_gridOk _ hr.main) _ _ hgok) _ _
        (cellOk_shadow g))
      (fun j hj hj1 => (at_write_ne _ _ _ _ _ hj1 _).trans (at_write_ne _ _ _ _ _ hj _)) rfl rfl rfl
      rfl
  have hn : ¬(g.width = 2 ∧ R.cols ≤ R.x + 1) := fun h => by
    have := h.2; omega
  unfold Ref.Screen.lay
  rw [ite_eq_right hn, ite_eq_left hw, hw]
  exact
    layWide_tail rfl (same_put2_cur hS hr hy g (Cell.shadow g) hx)
      (fun j => (rowOk_getRow hrm j).size) hy

/-- While the wrap is armed a mark widens no glyph short of the last column: the cursor holds
there, and the glyph a mark joins is that column's or the wide one a shadow there belongs to. -/
theorem armed_widens {u : Vt} (hg : Good u) (hr : Renderable u) (ha : u.cursor.armed = true)
    (hx : u.markCol + 1 < u.cols) (h1 : (u.getCell u.markCol u.cursor.y).width = 1) : False := by
  have hp : u.cursor.pending = true := hg.armHeld ha
  have hcx : u.cursor.x + 1 = u.cols := hg.pendX hp
  have hpairs := (rowOk_getRow hr u.cursor.y).pairs
  unfold Vt.markCol at hx h1
  simp only [hp, ↓reduceIte] at hx h1
  by_cases hs : (u.getCell u.cursor.x u.cursor.y).width = 0 ∧ u.cursor.x ≠ 0
  · rw [ite_eq_left (by simp [hs.1, hs.2])] at h1
    have e : (u.getCell (u.cursor.x - 1) u.cursor.y).width = 2 := ((hpairs u.cursor.x).2 hs.1).2
    omega
  · rw [ite_eq_right (by simpa using hs)] at hx
    omega

/-- A mark that widens the glyph it joins in a terminal that keeps its invariants, as the
reference widens it on a screen the same. -/
theorem widen_rel {u : Vt} {R : Ref.Screen} (hS : Ref.Same (screenOf u) R) (hg : Good u)
    (hr : Renderable u) {c : Char} (hc : Emittable c) (hw : charWidth c = 0 ∨ u.joinsFlag c = true)
    (hwd : u.widens c = true) :
    Ref.Same (screenOf (u.printWiden c))
      (R.widen R.target
        { R.cell R.target R.y with marks := (R.cell R.target R.y).marks ++ [c] }) := by
  have h1 : u.cols = R.cols := hS.1
  have h8 : u.modes = R.modes := hS.2.2.2.2.2.2.2.1
  have ht := markCol_target hS hg
  have hcell := getCell_markCol hS hg
  have hold := cellOk_getCell hr u.markCol u.cursor.y
  have hwd' := hwd
  unfold Vt.widens at hwd'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwd'
  obtain ⟨⟨hcap, h1'⟩, h2⟩ := hwd'
  have hw0 : charWidth c = 0 := by
    rcases hw with hw | hj
    · exact hw
    · obtain ⟨-, hb, hn⟩ := joined_of_joinsFlag hj
      have hgw := hold.width (by omega)
      rw [hn, glyphWidth_nil, width_regional hb, h1'] at hgw
      exact absurd hgw (by decide)
  have hgok :
    CellOk
      { u.getCell u.markCol u.cursor.y with
        marks := (u.getCell u.markCol u.cursor.y).marks ++ [c], width := 2 } :=
    ⟨hold.base, fun _ => h2, by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      MarksOk.append hold.marks hw0 hc⟩
  have hm : Renderable { u with cursor := { u.cursor with x := u.markCol } } :=
    renderable_congr hr rfl rfl rfl rfl rfl
  have hM := same_moveX hS (rfl : u.markCol = u.markCol)
  rw [← hcell, ← ht]
  unfold Vt.printWiden Ref.Screen.widen
  dsimp only
  by_cases hx : u.markCol + 1 < u.cols
  · have hxR : u.markCol + 1 < R.cols := by
      rw [← h1]; exact hx
    have hna : u.cursor.armed = false := by
      cases ha : u.cursor.armed
      · rfl
      · exact (armed_widens hg hr ha hx h1').elim
    rw [ite_eq_left hx, ite_eq_left hxR, layWide_pending u u.markCol false _ hna]
    exact layWide_rel hM hg.curY hm hgok rfl hx
  · have hxR : ¬u.markCol + 1 < R.cols := by
      rw [← h1]; exact hx
    rw [ite_eq_right hx, ite_eq_right hxR]
    split
    · rename_i hw2
      have hw2' : 2 ≤ R.cols ∧ R.modes.wrap = true := by
        rw [← h1, ← h8]
        simpa using hw2
      rw [ite_eq_left hw2', wrapEarly_pending u u.markCol false false]
      have hgW :=
        Good.wrapEarly (u.getCell u.markCol u.cursor.y).pen
          (Good.set_cursor u
            { u.cursor with
              x := u.markCol, pending := false, armed := false }
            (Good.markCol_lt hg) hg.curY hg.originIn (Good.pend_of_false rfl)
            (Good.arm_of_false rfl) hg)
      rw [wrapEarly_pending u u.markCol false false] at hgW
      have hW :=
        wrapEarly_rel hM hm hg.curY hg.topLe hg.botLt hg.sbLe (u.getCell u.markCol u.cursor.y).pen
      have hx0 :=
        (wrapEarly_cursor { u with cursor := { u.cursor with x := u.markCol } }
            (u.getCell u.markCol u.cursor.y).pen).1
      have hcols :=
        cols_wrapEarly { u with cursor := { u.cursor with x := u.markCol } }
          (u.getCell u.markCol u.cursor.y).pen
      exact
        layWide_rel hW hgW.curY (renderable_wrapEarly hm _) hgok rfl
          (by
            rw [hx0, hcols]; show 0 + 1 < u.cols; have := hw2'.1; omega)
    · rename_i hw2
      have hw2' : ¬(2 ≤ R.cols ∧ R.modes.wrap = true) := by
        rw [← h1, ← h8]
        simpa using hw2
      rw [ite_eq_right hw2']
      exact hS

/-! ## A printable character, typed -/

/-- A terminal and a screen the same stay the same with one character for REP to repeat. -/
theorem same_vtLast {u : Vt} {R : Ref.Screen} (h : Ref.Same (screenOf u) R) (l : Option Char) :
    Ref.Same (screenOf { u with last := l }) { R with last := l } := same_setLast h l

/-- A mark typed into a terminal that keeps its invariants, as the reference types it on a screen
the same: dropped on a glyph that holds eight marks, else joined to it or widening it, with the
character REP repeats dropped after a format character. -/
theorem mark_rel {w : Vt} {s : Ref.Screen} (hS : Ref.Same (screenOf w) s) (hg : Good w)
    (hr : Renderable w) {d : Char} (hD : Emittable d)
    (hw : charWidth d = 0 ∨ w.joinsFlag d = true) :
    Ref.Same
      (screenOf
        (if isFormatter d.toNat then
          { (if w.widens d then w.printWiden d else w.printMark d) with last := none }
        else if w.widens d then w.printWiden d else w.printMark d))
      (if 8 ≤ (s.cell s.target s.y).marks.length then
        { s with last := if Ref.Format d then none else s.last }
      else
        if
            (s.cell s.target s.y).width = 1 ∧
              Ref.glyphWidth (s.cell s.target s.y).base ((s.cell s.target s.y).marks ++ [d]) =
                2 then
          ({ s with last := if Ref.Format d then none else s.last } : Ref.Screen).widen s.target
            { s.cell s.target s.y with marks := (s.cell s.target s.y).marks ++ [d] }
        else
          ({ s with last := if Ref.Format d then none else s.last } : Ref.Screen).join s.target
            d) := by
  have hwid := widens_iff hS hg d
  by_cases hF : isFormatter d.toNat = true
  · have hF' : Ref.Format d := hF
    have hnw : ¬w.widens d = true := by
      rw [widens_of_ne hr (format_ne_vs16 hF')]
      decide
    rw [ite_eq_left hF, ite_eq_left hF', ite_eq_right hnw]
    by_cases h8 : 8 ≤ (s.cell s.target s.y).marks.length
    · rw [ite_eq_left h8, printMark_full hS hg d h8]
      exact same_noLast hS
    · have hW :
        ¬((s.cell s.target s.y).width = 1 ∧
            Ref.glyphWidth (s.cell s.target s.y).base ((s.cell s.target s.y).marks ++ [d]) = 2) :=
        fun h => hnw (hwid.2 ⟨h8, h.1, h.2⟩)
      rw [ite_eq_right h8, ite_eq_right hW, join_last s s.target d none]
      exact (same_vtLast (join_rel hS hg hr d h8) none :)
  · have hF' : ¬Ref.Format d := hF
    rw [ite_eq_right hF, ite_eq_right hF',
      show ({ s with last := s.last } : Ref.Screen) = s from rfl]
    by_cases h8 : 8 ≤ (s.cell s.target s.y).marks.length
    · have hnw : ¬w.widens d = true := fun h => (hwid.1 h).1 h8
      rw [ite_eq_right hnw, ite_eq_left h8, printMark_full hS hg d h8]
      exact hS
    · by_cases hW :
        (s.cell s.target s.y).width = 1 ∧
          Ref.glyphWidth (s.cell s.target s.y).base ((s.cell s.target s.y).marks ++ [d]) = 2
      · have hwd := hwid.2 ⟨h8, hW.1, hW.2⟩
        rw [ite_eq_left hwd, ite_eq_right h8, ite_eq_left hW]
        exact widen_rel hS hg hr hD hw hwd
      · have hnw : ¬w.widens d = true := fun h => hW (hwid.1 h).2
        rw [ite_eq_right hnw, ite_eq_right h8, ite_eq_right hW]
        exact join_rel hS hg hr d h8

/-- One printable character typed into a live terminal as the reference types it, on every screen
the terminal's is the same as. -/
theorem step_ok {w : Vt} (hv : LiveReachableVt w) {c : Char} (hc : Render.Printable c)
    {s : Ref.Screen} (hS : Ref.Same (screenOf w) s) :
    Ref.Same (screenOf (w.print c)) (s.type c) := by
  have hg := good_of_liveReachable hv
  have hr := renderable_of_liveReachable hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e18, e19, e20, -⟩ := id hS
  replace e18 : w.g0Line = s.g0 := e18
  replace e19 : w.g1Line = s.g1 := e19
  replace e20 : w.shiftOut = s.so := e20
  have hd : w.printChar c = if (s.so && s.g1) || (!s.so && s.g0) then Ref.decGraphic c else c := by
    rw [printChar_charset w c hc, e18, e19, e20]
  have hD : Emittable (w.printChar c) := by
    unfold Vt.printChar
    exact printableChar_emittable _
  have hj := joinsFlag_iff hS hg (w.printChar c)
  unfold Vt.print Ref.Screen.type
  dsimp only
  rw [← hd]
  split
  · rename_i hm
    have hw : charWidth (w.printChar c) = 0 ∨ w.joinsFlag (w.printChar c) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      exact hm
    have hmR :
      Ref.width (w.printChar c) = 0 ∨
        Ref.regional (w.printChar c) = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = [] := by
      rcases hw with h | h
      · exact Or.inl h
      · exact Or.inr (hj.1 h)
    rw [ite_eq_left hmR]
    exact (mark_rel hS hg hr hD hw :)
  · rename_i hm
    have hw0 : charWidth (w.printChar c) ≠ 0 := fun h => hm (by simp [h])
    have hmR :
      ¬(Ref.width (w.printChar c) = 0 ∨
          Ref.regional (w.printChar c) = true ∧
            (s.pending = true ∨ s.x ≠ 0) ∧
            Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = []) := by
      rintro (h | h)
      · exact hw0 h
      · exact hm (by simp [hj.2 h])
    rw [ite_eq_right hmR, ite_eq_left (repeatable_print w c hw0), printableChar_of c hc,
      show Ref.width (w.printChar c) = charWidth (w.printChar c) from rfl]
    exact (same_vtLast (place_rel hS hg hr hD rfl) (some c) :)

/-- A printable character's UTF-8, fed to a live terminal between sequences and characters, is one
print, which leaves it live and between sequences and characters. -/
theorem feed_char {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) {c : Char}
    (hc : Render.Printable c) :
    v.feed (String.utf8EncodeChar c) = v.print c ∧
      LiveReachableVt (v.print c) ∧ (v.print c).atBoundary = true := by
  have hg : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.atBoundary] using hb
  have he : v.feed (String.utf8EncodeChar c) = v.print c := by
    rw [← Render.utf8_eq_utf8EncodeChar]
    exact Render.utf8_feed c hc hg.1 hg.2 (u8Ok_of_liveReachable hv hg.2)
  refine ⟨he, he ▸ Live.feed hv _, ?_⟩
  simp [Vt.atBoundary, ps_print, un_print, hg.1, hg.2]

/-- Typing as the reference types, from a step that prints one character as it does on every
screen the terminal's is the same as. -/
theorem types_from
    (step :
      ∀ {w : Vt},
        LiveReachableVt w →
          ∀ {c : Char},
            Render.Printable c →
              ∀ {s : Ref.Screen},
                Ref.Same (screenOf w) s → Ref.Same (screenOf (w.print c)) (s.type c))
    {text : List Char} :
    ∀ {v : Vt} {s : Ref.Screen},
      LiveReachableVt v →
        v.atBoundary = true →
        (∀ c ∈ text, Render.Printable c) →
        Ref.Same (screenOf v) s →
        Ref.Same (screenOf (v.feed (text.flatMap String.utf8EncodeChar)))
          (text.foldl Ref.Screen.type s) := by
  induction text with
  | nil =>
    intro v s _ _ _ h
    exact h
  | cons c rest ih =>
    intro v s hv hb hp h
    have hc : Render.Printable c := hp c List.mem_cons_self
    obtain ⟨he, hl, hb'⟩ := feed_char hv hb hc
    rw [List.flatMap_cons, feed_append, he, List.foldl_cons]
    exact ih hl hb' (fun d hd => hp d (List.mem_cons_of_mem c hd)) (step hv hc h)

/-- Printable text fed to a live terminal between sequences and characters leaves its screen the
same as the reference's with the text typed. -/
theorem types_feed {v : Vt} {text : List Char} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    (hp : ∀ c ∈ text, Render.Printable c) :
    Ref.Same (screenOf (v.feed (text.flatMap String.utf8EncodeChar)))
      (text.foldl Ref.Screen.type (screenOf v)) := types_from step_ok hv hb hp (same_refl _)

/-! ## What typing does to the cursor -/

/-- Unpadding the row above keeps the cursor's column. -/
theorem screen_unpadAbove_x (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).x = s.x := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps the cursor's row. -/
theorem screen_unpadAbove_y (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).y = s.y := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps the width. -/
theorem screen_unpadAbove_cols (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).cols = s.cols := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps a pending wrap. -/
theorem screen_unpadAbove_pending (s : Ref.Screen) (y : Nat) :
    (s.unpadAbove y).pending = s.pending := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps every cell. -/
theorem screen_unpadAbove_cell (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).cell = s.cell := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps Shift Out. -/
theorem screen_unpadAbove_so (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).so = s.so := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps G0. -/
theorem screen_unpadAbove_g0 (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).g0 = s.g0 := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Unpadding the row above keeps G1. -/
theorem screen_unpadAbove_g1 (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).g1 = s.g1 := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- The reference's line feed keeps the cursor's column. -/
theorem screen_lineFeed_x (s : Ref.Screen) : s.lineFeed.x = s.x := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split <;> rfl

/-- The reference's line feed keeps the width. -/
theorem screen_lineFeed_cols (s : Ref.Screen) : s.lineFeed.cols = s.cols := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split <;> rfl

/-- The reference's line feed keeps the modes. -/
theorem screen_lineFeed_modes (s : Ref.Screen) : s.lineFeed.modes = s.modes := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split <;> rfl

/-- The reference's line feed keeps Shift Out. -/
theorem screen_lineFeed_so (s : Ref.Screen) : s.lineFeed.so = s.so := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split <;> rfl

/-- The reference's line feed keeps G0. -/
theorem screen_lineFeed_g0 (s : Ref.Screen) : s.lineFeed.g0 = s.g0 := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split <;> rfl

/-- The reference's line feed keeps G1. -/
theorem screen_lineFeed_g1 (s : Ref.Screen) : s.lineFeed.g1 = s.g1 := by
  unfold Ref.Screen.lineFeed
  split
  · rfl
  · split <;> rfl

/-- A wrap leaves the cursor in the first column. -/
theorem screen_wrapEnding_x (s : Ref.Screen) (e : End) : (s.wrapEnding e).x = 0 := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_x, Ref.Screen.cr]
    · simp only [screen_lineFeed_x, Ref.Screen.cr]
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_x, Ref.Screen.cr]
    · simp only [screen_lineFeed_x, Ref.Screen.cr]

/-- A wrap keeps the width. -/
theorem screen_wrapEnding_cols (s : Ref.Screen) (e : End) : (s.wrapEnding e).cols = s.cols := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_cols, Ref.Screen.cr]
    · simp only [screen_lineFeed_cols, Ref.Screen.cr, Ref.Screen.setEnd]
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_cols, Ref.Screen.cr]
    · simp only [screen_lineFeed_cols, Ref.Screen.cr]

/-- A wrap keeps the modes. -/
theorem screen_wrapEnding_modes (s : Ref.Screen) (e : End) : (s.wrapEnding e).modes = s.modes := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_modes, Ref.Screen.cr]
    · simp only [screen_lineFeed_modes, Ref.Screen.cr, Ref.Screen.setEnd]
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_modes, Ref.Screen.cr]
    · simp only [screen_lineFeed_modes, Ref.Screen.cr]

/-- A wrap keeps Shift Out. -/
theorem screen_wrapEnding_so (s : Ref.Screen) (e : End) : (s.wrapEnding e).so = s.so := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_so, Ref.Screen.cr]
    · simp only [screen_lineFeed_so, Ref.Screen.cr, Ref.Screen.setEnd]
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_so, Ref.Screen.cr]
    · simp only [screen_lineFeed_so, Ref.Screen.cr]

/-- A wrap keeps G0. -/
theorem screen_wrapEnding_g0 (s : Ref.Screen) (e : End) : (s.wrapEnding e).g0 = s.g0 := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_g0, Ref.Screen.cr]
    · simp only [screen_lineFeed_g0, Ref.Screen.cr, Ref.Screen.setEnd]
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_g0, Ref.Screen.cr]
    · simp only [screen_lineFeed_g0, Ref.Screen.cr]

/-- A wrap keeps G1. -/
theorem screen_wrapEnding_g1 (s : Ref.Screen) (e : End) : (s.wrapEnding e).g1 = s.g1 := by
  unfold Ref.Screen.wrapEnding
  split
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_g1, Ref.Screen.cr]
    · simp only [screen_lineFeed_g1, Ref.Screen.cr, Ref.Screen.setEnd]
  · split
    · simp only [Ref.Screen.setEnd, screen_lineFeed_g1, Ref.Screen.cr]
    · simp only [screen_lineFeed_g1, Ref.Screen.cr]

/-- Where laying a glyph leaves the cursor's column: past the glyph, or in the last column. -/
theorem screen_lay_x (s : Ref.Screen) (g : Cell) :
    (s.lay g).x = if s.cols ≤ s.x + g.width then s.cols - 1 else s.x + g.width := by
  simp only [Ref.Screen.lay, screen_unpadAbove_x, apply_ite (f := Ref.Screen.x),
    apply_ite (f := Ref.Screen.cols), Ref.Screen.mend, Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- Laying a glyph keeps the cursor's row. -/
theorem screen_lay_y (s : Ref.Screen) (g : Cell) : (s.lay g).y = s.y := by
  simp only [Ref.Screen.lay, screen_unpadAbove_y, apply_ite (f := Ref.Screen.y), Ref.Screen.mend,
    Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- Laying a glyph keeps the width. -/
theorem screen_lay_cols (s : Ref.Screen) (g : Cell) : (s.lay g).cols = s.cols := by
  simp only [Ref.Screen.lay, screen_unpadAbove_cols, apply_ite (f := Ref.Screen.cols),
    Ref.Screen.mend, Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- Laying a glyph keeps Shift Out. -/
theorem screen_lay_so (s : Ref.Screen) (g : Cell) : (s.lay g).so = s.so := by
  simp only [Ref.Screen.lay, screen_unpadAbove_so, apply_ite (f := Ref.Screen.so), Ref.Screen.mend,
    Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- Laying a glyph keeps G0. -/
theorem screen_lay_g0 (s : Ref.Screen) (g : Cell) : (s.lay g).g0 = s.g0 := by
  simp only [Ref.Screen.lay, screen_unpadAbove_g0, apply_ite (f := Ref.Screen.g0), Ref.Screen.mend,
    Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- Laying a glyph keeps G1. -/
theorem screen_lay_g1 (s : Ref.Screen) (g : Cell) : (s.lay g).g1 = s.g1 := by
  simp only [Ref.Screen.lay, screen_unpadAbove_g1, apply_ite (f := Ref.Screen.g1), Ref.Screen.mend,
    Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- A glyph laid short of the last column leaves no wrap pending. -/
theorem screen_lay_pending {s : Ref.Screen} {g : Cell} (h : ¬s.cols ≤ s.x + g.width) :
    (s.lay g).pending = false := by
  simp only [Ref.Screen.lay, screen_unpadAbove_pending, apply_ite (f := Ref.Screen.pending),
    apply_ite (f := Ref.Screen.cols), apply_ite (f := Ref.Screen.x), Ref.Screen.mend,
    Ref.Screen.put, Ref.Screen.setEnd, ite_self, h, ↓reduceIte]

/-- A glyph of two columns laid where both fit takes the cursor's cell, its shadow the next. -/
theorem screen_lay_wide {s : Ref.Screen} {g : Cell} (hw : g.width = 2) (hx : s.x + 1 < s.cols) :
    (s.lay g).cell s.x s.y = g ∧ (s.lay g).cell (s.x + 1) s.y = Ref.shadowOf g := by
  have h1 : ¬s.cols ≤ s.x + 1 := Nat.not_le.mpr hx
  have h0 : s.x < s.cols := by omega
  have h2 : s.x ≠ s.x + 1 := (Nat.add_one_ne_self s.x).symm
  have h3 : (s.x + 1 == 0) = false := rfl
  simp only [Ref.Screen.lay, screen_unpadAbove_cell, apply_ite (f := Ref.Screen.cell),
    apply_ite (f := Ref.Screen.cols), apply_ite (f := Ref.Screen.x), apply_ite (f := Ref.Screen.y),
    Ref.Screen.mend, Ref.Screen.put, Ref.Screen.setEnd, Ref.Screen.half, Ref.shadowOf, hw, h1, h0,
    hx, h2, h3, ite_self, and_self, and_false, and_true, Nat.reduceBEq, Nat.reduceBNe,
    Nat.reduceEqDiff, ↓reduceIte, decide_false, Bool.or_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, Nat.add_one_sub_one]

/-- A glyph of one column laid on the screen takes the cursor's cell. -/
theorem screen_lay_narrow {s : Ref.Screen} {g : Cell} (hw : g.width = 1) (hx : s.x < s.cols) :
    (s.lay g).cell s.x s.y = g := by
  simp only [Ref.Screen.lay, screen_unpadAbove_cell, apply_ite (f := Ref.Screen.cell),
    apply_ite (f := Ref.Screen.cols), apply_ite (f := Ref.Screen.x), apply_ite (f := Ref.Screen.y),
    Ref.Screen.mend, Ref.Screen.put, Ref.Screen.setEnd, Ref.Screen.half, hw, hx, ite_self, and_self,
    false_and, ↓reduceIte, Nat.reduceBEq, Nat.reduceEqDiff, Bool.or_false, Bool.false_and,
    Bool.false_eq_true]

/-- At the first column, with insert mode off, on a screen of two columns or more, placing a glyph
lays it on the screen a pending wrap leaves, which is in the first column too. -/
theorem screen_place_lay {s : Ref.Screen} (g : Cell) (hx : s.x = 0) (hi : s.modes.insert = false)
    (h1 : ¬s.cols ≤ 1) :
    ∃ u : Ref.Screen,
      u.x = 0 ∧
        u.cols = s.cols ∧ u.so = s.so ∧ u.g0 = s.g0 ∧ u.g1 = s.g1 ∧ s.place g = u.lay g := by
  refine
    ⟨if s.armed ∧ s.modes.wrap then s.wrapEnding .soft else { s with pending := false }, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
  · split
    · exact screen_wrapEnding_x s _
    · exact hx
  · split
    · exact screen_wrapEnding_cols s _
    · rfl
  · split
    · exact screen_wrapEnding_so s _
    · rfl
  · split
    · exact screen_wrapEnding_g0 s _
    · rfl
  · split
    · exact screen_wrapEnding_g1 s _
    · rfl
  · simp only [Ref.Screen.place, apply_ite (f := Ref.Screen.x), apply_ite (f := Ref.Screen.cols),
      apply_ite (f := Ref.Screen.modes), screen_wrapEnding_x, screen_wrapEnding_cols,
      screen_wrapEnding_modes, hx, hi, ite_self, Nat.zero_add, h1, and_false, false_and,
      Bool.false_eq_true, ↓reduceIte]

/-- A character typed in G0 and G1 as ASCII that joins nothing is placed as a glyph of its
columns, and becomes the character REP repeats. -/
theorem screen_type_place {s : Ref.Screen} {c : Char}
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false)
    (hj :
      ¬(Ref.width c = 0 ∨
          Ref.regional c = true ∧
            (s.pending = true ∨ s.x ≠ 0) ∧
            Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = [])) :
    s.type c =
      { s.place { base := c, width := Ref.width c, pen := s.pen } with last := some c } := by
  unfold Ref.Screen.type
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  exact ite_eq_right hj

/-- At the first column a mark joins the glyph there. -/
theorem screen_target_zero {s : Ref.Screen} (hx : s.x = 0) : s.target = 0 := by
  simp only [Ref.Screen.target, hx, Nat.zero_sub, ite_self, ne_eq, not_true_eq_false, and_false,
    ↓reduceIte]

/-- In the second column, with no wrap pending, a mark joins the glyph in the first. -/
theorem screen_target_one {s : Ref.Screen} (hp : s.pending = false) (hx : s.x = 1) :
    s.target = 0 := by
  simp only [Ref.Screen.target, hp, hx, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, ne_eq,
    not_true_eq_false, and_false]

/-- Past a shadow, with no wrap pending, a mark joins the glyph of two columns the shadow is
half of. -/
theorem screen_target_shadow {s : Ref.Screen} {t : Nat} (hp : s.pending = false) (hx : s.x = t + 2)
    (hw : (s.cell (t + 1) s.y).width = 0) : s.target = t := by
  have h1 : s.x - 1 = t + 1 := by omega
  simp only [Ref.Screen.target, hp, h1, hw, Bool.false_eq_true, ↓reduceIte, ne_eq,
    Nat.add_one_ne_zero, not_false_eq_true, and_self, Nat.add_one_sub_one]

/-- A character of one column or more typed at the first column, before a glyph that is not a
regional indicator, joins nothing. -/
theorem screen_not_joins {s : Ref.Screen} {c : Char} (hw : Ref.width c ≠ 0) (hx : s.x = 0)
    (hb : Ref.regional (s.cell 0 s.y).base = false) :
    ¬(Ref.width c = 0 ∨
        Ref.regional c = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = []) := by
  rw [screen_target_zero hx, hb]
  rintro (h | ⟨-, -, h, -⟩)
  · exact hw h
  · exact Bool.false_ne_true h

/-- Joining a mark keeps the cursor's column. -/
theorem screen_join_x (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).x = s.x := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.x), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- A glyph widened at column `t`, two columns short of the last, leaves the cursor past it. -/
theorem screen_widen_x (s : Ref.Screen) {t : Nat} (g : Cell) (ht : t + 2 < s.cols) :
    (s.widen t g).x = t + 2 := by
  unfold Ref.Screen.widen
  rw [ite_eq_left (by omega), screen_lay_x]
  show (if s.cols ≤ t + 2 then s.cols - 1 else t + 2) = t + 2
  exact ite_eq_right (by omega)

/-- A character that joins a glyph of other than one column keeps the cursor's column. -/
theorem screen_type_join_x {s : Ref.Screen} {c : Char}
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false)
    (hj :
      Ref.width c = 0 ∨
        Ref.regional c = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = [])
    (hn : (s.cell s.target s.y).width ≠ 1) : (s.type c).x = s.x := by
  unfold Ref.Screen.type
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left hj]
  simp only [apply_ite (f := Ref.Screen.x), screen_join_x, hn, false_and, ↓reduceIte, ite_self]

/-- A mark that makes a glyph of one column two columns wide leaves the cursor past the widened
glyph, when it fits. -/
theorem screen_type_widen_x {s : Ref.Screen} {c : Char}
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false) (hc : Ref.width c = 0)
    (hm : ¬8 ≤ (s.cell s.target s.y).marks.length)
    (hw :
      (s.cell s.target s.y).width = 1 ∧
        Ref.glyphWidth (s.cell s.target s.y).base ((s.cell s.target s.y).marks ++ [c]) = 2)
    (ht : s.target + 2 < s.cols) : (s.type c).x = s.target + 2 := by
  unfold Ref.Screen.type
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (Or.inl hc), ite_eq_right hm, ite_eq_left hw]
  exact screen_widen_x _ _ ht

/-- A regional indicator typed past the first half of a flag in the first two columns joins it,
and the cursor stays in the third column. -/
theorem screen_type_joins_x {w : Ref.Screen} {c : Char}
    (hd : ((w.so && w.g1) || (!w.so && w.g0)) = false) (hp : w.pending = false) (hx : w.x = 2)
    (h1 : (w.cell 1 w.y).width = 0) (hb : Ref.regional (w.cell 0 w.y).base = true)
    (hm : (w.cell 0 w.y).marks = []) (hw : (w.cell 0 w.y).width ≠ 1) (hr : Ref.regional c = true) :
    (w.type c).x = 2 := by
  have ht : w.target = 0 := screen_target_shadow hp hx h1
  rw [screen_type_join_x hd
      (.inr
        ⟨hr,
          .inr
            (by
              rw [hx]; decide),
          by
          rw [ht]; exact hb, by
          rw [ht]; exact hm⟩)
      (by
        rw [ht]; exact hw)]
  exact hx

/-- A mark typed past a glyph of one column in the first column, which it makes two columns wide,
leaves the cursor in the third column. -/
theorem screen_type_widens_x {w : Ref.Screen} {c : Char}
    (hd : ((w.so && w.g1) || (!w.so && w.g0)) = false) (hp : w.pending = false) (hx : w.x = 1)
    (hc : Ref.width c = 0) (hw : (w.cell 0 w.y).width = 1) (hm : (w.cell 0 w.y).marks = [])
    (hg : Ref.glyphWidth (w.cell 0 w.y).base [c] = 2) (hcols : 2 < w.cols) : (w.type c).x = 2 := by
  have ht : w.target = 0 := screen_target_one hp hx
  rw [screen_type_widen_x hd hc
      (by
        rw [ht, hm]; decide)
      ⟨by
        rw [ht]; exact hw, by
        rw [ht, hm, List.nil_append]; exact hg⟩
      (by
        rw [ht]; exact hcols),
    ht]

/-- What a screen that reads as a fresh terminal of eight columns and one row holds: its width,
the cursor in the first column, insert mode off, G0 and G1 as ASCII, and a blank first cell. -/
theorem types_init_reads {s : Ref.Screen}
    (h :
      Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
        Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds Vt.savedCursor
        Vt.stashedCursor sbCap (Vt.init 8 1) s) :
    s.cols = 8 ∧
      s.x = 0 ∧
      s.modes.insert = false ∧
      ((s.so && s.g1) || (!s.so && s.g0)) = false ∧ s.cell 0 s.y = default := by
  obtain ⟨hc, hr, hcell, hx, hy, -, hm, -, -, -, -, -, h0, h1, hso, -⟩ := h
  have hy0 : s.y = 0 := hy.trans (by decide +kernel)
  refine ⟨hc.trans (by decide +kernel), hx.trans (by decide +kernel), ?_, ?_, ?_⟩
  · rw [hm]
    decide +kernel
  · rw [hso, h0, h1]
    decide +kernel
  · rw [hy0,
      hcell 0
        (by
          rw [hr]; decide +kernel)
        0
        (by
          rw [hc]; decide +kernel)]
    decide +kernel

/-- A character of one to seven columns typed on a screen that reads as a fresh terminal of
eight columns and one row moves the cursor by its columns. -/
theorem types_init_x {s : Ref.Screen} {c : Char}
    (h :
      Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
        Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds Vt.savedCursor
        Vt.stashedCursor sbCap (Vt.init 8 1) s)
    (hw : Ref.width c ≠ 0) (hc : Ref.width c < 8) : (s.type c).x = Ref.width c := by
  obtain ⟨hcols, hx, hi, hd, hb⟩ := types_init_reads h
  obtain ⟨u, hux, hucols, -, -, -, hu⟩ :=
    screen_place_lay { base := c, width := Ref.width c, pen := s.pen } hx hi (by omega)
  rw [screen_type_place hd
      (screen_not_joins hw hx
        (by
          rw [hb]; decide))]
  show (s.place _).x = _
  rw [hu, screen_lay_x, hux, hucols, hcols]
  show (if 8 ≤ 0 + Ref.width c then 8 - 1 else 0 + Ref.width c) = Ref.width c
  rw [Nat.zero_add]
  exact ite_eq_right (by omega)

/-- The flag of France's two regional indicators typed on a screen that reads as a fresh terminal
of eight columns and one row leave the cursor in the third column, the second joining the first. -/
theorem types_flag_x {s : Ref.Screen}
    (h :
      Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
        Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds Vt.savedCursor
        Vt.stashedCursor sbCap (Vt.init 8 1) s) :
    ((s.type (Char.ofNat 0x1F1EB)).type (Char.ofNat 0x1F1F7)).x = 2 := by
  obtain ⟨hcols, hx, hi, hd, hb⟩ := types_init_reads h
  have hw : Ref.width (Char.ofNat 0x1F1EB) = 2 := by decide +kernel
  rw [screen_type_place hd
      (screen_not_joins
        (by
          rw [hw]; decide)
        hx
        (by
          rw [hb]; decide)),
    hw]
  obtain ⟨u, hux, hucols, huso, hug0, hug1, hu⟩ :=
    screen_place_lay { base := Char.ofNat 0x1F1EB, width := 2, pen := s.pen } hx hi (by omega)
  rw [hu]
  have hcell :=
    screen_lay_wide (s := u) (g := { base := Char.ofNat 0x1F1EB, width := 2, pen := s.pen }) rfl
      (by
        rw [hux, hucols, hcols]; decide)
  rw [hux, Nat.zero_add] at hcell
  refine screen_type_joins_x ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by decide +kernel)
  · show (((u.lay _).so && (u.lay _).g1) || (!(u.lay _).so && (u.lay _).g0)) = false
    rw [screen_lay_so, screen_lay_g0, screen_lay_g1, huso, hug0, hug1]
    exact hd
  · exact
      screen_lay_pending
        (by
          rw [hux, hucols, hcols]; show ¬8 ≤ 0 + 2; decide)
  · show (u.lay _).x = 2
    rw [screen_lay_x, hux, hucols, hcols]
    rfl
  · show ((u.lay _).cell 1 (u.lay _).y).width = 0
    rw [screen_lay_y, hcell.2]
    rfl
  · show Ref.regional ((u.lay _).cell 0 (u.lay _).y).base = true
    rw [screen_lay_y, hcell.1]
    show Ref.regional (Char.ofNat 0x1F1EB) = true
    decide +kernel
  · show ((u.lay _).cell 0 (u.lay _).y).marks = []
    rw [screen_lay_y, hcell.1]
  · show ((u.lay _).cell 0 (u.lay _).y).width ≠ 1
    rw [screen_lay_y, hcell.1]
    show (2 : Nat) ≠ 1
    decide

/-- A heavy black heart and VARIATION SELECTOR-16 typed on a screen that reads as a fresh
terminal of eight columns and one row leave the cursor in the third column, the selector widening
the heart. -/
theorem types_vs16_x {s : Ref.Screen}
    (h :
      Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
        Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds Vt.savedCursor
        Vt.stashedCursor sbCap (Vt.init 8 1) s) :
    ((s.type (Char.ofNat 0x2764)).type (Char.ofNat 0xFE0F)).x = 2 := by
  obtain ⟨hcols, hx, hi, hd, hb⟩ := types_init_reads h
  have hw : Ref.width (Char.ofNat 0x2764) = 1 := by decide +kernel
  rw [screen_type_place hd
      (screen_not_joins
        (by
          rw [hw]; decide)
        hx
        (by
          rw [hb]; decide)),
    hw]
  obtain ⟨u, hux, hucols, huso, hug0, hug1, hu⟩ :=
    screen_place_lay { base := Char.ofNat 0x2764, width := 1, pen := s.pen } hx hi (by omega)
  rw [hu]
  have hcell :=
    screen_lay_narrow (s := u) (g := { base := Char.ofNat 0x2764, width := 1, pen := s.pen }) rfl
      (by
        rw [hux, hucols, hcols]; decide)
  rw [hux] at hcell
  refine screen_type_widens_x ?_ ?_ ?_ (by decide +kernel) ?_ ?_ ?_ ?_
  · show (((u.lay _).so && (u.lay _).g1) || (!(u.lay _).so && (u.lay _).g0)) = false
    rw [screen_lay_so, screen_lay_g0, screen_lay_g1, huso, hug0, hug1]
    exact hd
  · exact
      screen_lay_pending
        (by
          rw [hux, hucols, hcols]; show ¬8 ≤ 0 + 1; decide)
  · show (u.lay _).x = 1
    rw [screen_lay_x, hux, hucols, hcols]
    rfl
  · show ((u.lay _).cell 0 (u.lay _).y).width = 1
    rw [screen_lay_y, hcell]
  · show ((u.lay _).cell 0 (u.lay _).y).marks = []
    rw [screen_lay_y, hcell]
  · show Ref.glyphWidth ((u.lay _).cell 0 (u.lay _).y).base [Char.ofNat 0xFE0F] = 2
    rw [screen_lay_y, hcell]
    show Ref.glyphWidth (Char.ofNat 0x2764) [Char.ofNat 0xFE0F] = 2
    decide +kernel
  · show 2 < (u.lay _).cols
    rw [screen_lay_cols, hucols, hcols]
    decide

end Terminal.Vt.Conform
