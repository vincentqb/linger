module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Pads

/-! # What a resize keeps

`Vt.resize` keeps what xterm 414's `ScreenResize` and tmux 3.8's `screen_resize_y` keep of the
main screen: a shrink drops the rows below the cursor and moves the rows above it that leave the
top into history, and a grow takes the history's newest rows back onto the top. `resized_resize`
states it as `Resized`, of every terminal the emulator can reach, `resizedEnds_resize` how each
row of the screen and of the history ends after it as `ResizedEnds`, and `resize_margin` where a
resize leaves a cursor whose wrap is pending. -/

namespace Terminal.Vt

/-! ## Rows -/

/-- Each row of a laid-out history is laid out, past its end too. -/
theorem laid_getD {H : List Row} (hl : ∀ r ∈ H, Ref.laid r = true) (j : Nat) :
    Ref.laid (H.getD j #[]) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases h : H[j]? with
  | none => rfl
  | some r => exact hl r (List.mem_of_getElem? h)

theorem getD_eq_at (row : Row) (x : Nat) : row.getD x default = row.at x := rfl

/-- The mend keeps a cell one column wide. -/
theorem mend_keeps_plain (row : Row) (x : Nat) (h : (row.at x).width = 1) :
    (Row.mend row).at x = row.at x := keeps_narrow_foldl x _ row h

/-- A row cut or padded to the width keeps the old row. -/
theorem rowKept_resizeRow (row : Row) (c : Nat) : RowKept c row (resizeRow row c {}) := by
  refine ⟨by simp [resizeRow, size_mend], fun x hx => ⟨fun hlt hpl => ?_, fun hge => ?_⟩⟩
  · rw [getD_eq_at, getD_eq_at]
    unfold resizeRow
    have hat :
      Row.at
          ((Array.range c).map
            (fun i => if i < row.size then row.getD i default else Cell.erased ({} : Pen)))
          x =
        row.at x := by
      unfold Row.at; rw [getD_map_range, ite_eq_left hx, ite_eq_left hlt]
    rw [mend_keeps_plain _ _
        (by
          rw [hat]; exact hpl.1),
      hat]
  · rw [getD_eq_at]
    unfold resizeRow
    have hat :
      Row.at
          ((Array.range c).map
            (fun i => if i < row.size then row.getD i default else Cell.erased ({} : Pen)))
          x =
        {} := by
      unfold Row.at; rw [getD_map_range, ite_eq_left hx, ite_eq_right (by omega)]; rfl
    rw [mend_keeps_plain _ _ (by rw [hat]), hat]

/-- A laid-out row of history fitted to the width keeps it. -/
theorem rowKept_fitRow (row : Row) (c : Nat) (hl : Ref.laid row = true) :
    RowKept c row (fitRow row c) := by
  refine ⟨by simp [fitRow, size_mend], fun x hx => ⟨fun hlt hpl => ?_, fun hge => ?_⟩⟩
  · rw [getD_eq_at, getD_eq_at]
    unfold fitRow
    have hat : Row.at ((Array.range c).map (fun i => cellFit (row.at i))) x = row.at x := by
      unfold Row.at; rw [getD_map_range, ite_eq_left hx]
      exact Render.cellFit_id (cellOk_of_laid hl x)
    rw [mend_keeps_plain _ _
        (by
          rw [hat]; exact hpl.1),
      hat]
  · rw [getD_eq_at]
    unfold fitRow
    have hat : Row.at ((Array.range c).map (fun i => cellFit (row.at i))) x = {} := by
      unfold Row.at
      rw [getD_map_range, ite_eq_left hx]
      show cellFit (row.getD x default) = {}
      rw [show row.getD x default = default from by simp [Array.getD, show ¬x < row.size by omega]]
      rfl
    rw [mend_keeps_plain _ _ (by rw [hat]), hat]

/-- A blank row keeps an empty one. -/
theorem rowKept_blank (c : Nat) : RowKept c #[] (blankRow c {}) := by
  refine ⟨by simp [blankRow], fun x hx => ⟨fun hlt => absurd hlt (by simp), fun _ => ?_⟩⟩
  rw [getD_eq_at, at_blankRow, ite_eq_left hx]; rfl

theorem rowKept_refl {cols : Nat} {row : Row} (h : row.size = cols) : RowKept cols row row :=
  ⟨h, fun _ hx => ⟨fun _ _ => rfl, fun hge => absurd hx (by omega)⟩⟩

theorem pairsKept_refl (cols : Nat) (row : Row) : PairsKept cols row row := fun _ _ _ _ =>
  ⟨rfl, rfl⟩

/-- A row cut or padded to the width keeps each whole wide character of a row a repaint can
reproduce that fits. -/
theorem pairsKept_resizeRow {c0 : Nat} (row : Row) (c : Nat) (h : RowOk c0 row) :
    PairsKept c row (resizeRow row c {}) := by
  intro x hx h2 h0
  rw [getD_eq_at] at h2 h0 ⊢
  rw [getD_eq_at, getD_eq_at, getD_eq_at]
  have hsz : x + 1 < row.size := by
    by_cases hn : x + 1 < row.size
    · exact hn
    · have : row.at (x + 1) = default := by simp [Row.at, Array.getD, hn]
      rw [this] at h0; exact absurd h0 (by decide)
  have hshadow : row.at (x + 1) = Cell.shadow (row.at x) := (h.pairs x).1 h2
  unfold resizeRow
  have hat :
    ∀ j,
      j < c →
        j < row.size →
        Row.at
            ((Array.range c).map
              (fun i => if i < row.size then row.getD i default else Cell.erased ({} : Pen)))
            j =
          row.at j := by
    intro j hj hjs
    unfold Row.at; rw [getD_map_range, ite_eq_left hj, ite_eq_left hjs]
  have hx0 := hat x (by omega) (by omega)
  have hx1 := hat (x + 1) hx hsz
  obtain ⟨k0, k1⟩ :=
    keeps_wide_foldl x (List.range _) _
      (by
        rw [hx0]; exact h2)
      (by
        rw [hx1, hx0]; exact hshadow)
  exact ⟨k0.trans hx0, k1.trans hx1⟩

/-! ## The screen and the history -/

theorem dropNewest_toList (rg : Ring) (p : Nat) :
    (rg.dropNewest p).toList = rg.toList.take (rg.toList.length - p) := by
  unfold Ring.dropNewest
  split
  · subst_vars; simp
  · simp [Ring.toList]

theorem map_getD_range (g : Array Row) (d : Row) (k : Nat) (hk : k ≤ g.size) :
    (List.range k).map (fun i => g.getD i d) = g.toList.take k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, Array.getElem_toList]
    simp only [List.length_map, List.length_range] at h1
    simp [Array.getD, show i < g.size by omega]

theorem getD_back (H : List Row) (p i c : Nat) (hp : p ≤ H.length) (hi : i < p) :
    ((H.drop (H.length - p)).map (fitRow · c)).getD i #[] =
      fitRow (H.getD (H.length - p + i) #[]) c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, show H.length - p + i < H.length by omega]

theorem length_back (H : List Row) (p c : Nat) (hp : p ≤ H.length) :
    ((H.drop (H.length - p)).map (fitRow · c)).length = p := by
  simp; omega

theorem getRow_of_lt {v : Vt} (hr : Renderable v) {i : Nat} (hi : i < v.rows) (d : Row) :
    v.getRow i = v.grid.getD i d := by
  unfold Vt.getRow
  exact
    getD_of_lt v.grid i _ d
      (by
        rw [hr.main.1]; exact hi)

theorem rowOk_grid {v : Vt} (hr : Renderable v) {i : Nat} (hi : i < v.rows) :
    RowOk v.cols (v.grid.getD i #[]) := by
  have := hr.main.2 i
  rwa [getD_of_lt v.grid i (blankRow v.cols {}) #[]
      (by
        rw [hr.main.1]; exact hi)] at
    this

/-- Each row of a reshaped screen keeps the history row or the old row it shows. -/
theorem rowKept_reshape {v : Vt} (hr : Renderable v) (back H : List Row) (p k r c i : Nat) (d : Row)
    (hback : back.length = p)
    (hbk : ∀ j < p, back.getD j #[] = fitRow (H.getD (H.length - p + j) #[]) c)
    (hl : ∀ r ∈ H, Ref.laid r = true) (hi : i < r) :
    RowKept c
      (if i < p then H.getD (H.length - p + i) #[]
      else if i - p + k < v.rows then v.getRow (i - p + k) else #[])
      ((reshape v.grid back k r c).getD i d) := by
  rw [getD_reshape, ite_eq_left hi, hback]
  by_cases h1 : i < p
  · rw [ite_eq_left h1, ite_eq_left h1, hbk i h1]
    exact rowKept_fitRow _ _ (laid_getD hl _)
  · rw [ite_eq_right h1, ite_eq_right h1, hr.main.1]
    by_cases h2 : i - p + k < v.rows
    · rw [ite_eq_left h2, ite_eq_left h2, getRow_of_lt hr h2 #[]]
      exact rowKept_resizeRow _ _
    · rw [ite_eq_right h2, ite_eq_right h2]
      exact rowKept_blank _

/-- Each old row of a reshaped screen keeps its whole wide characters that fit. -/
theorem pairsKept_reshape {v : Vt} (hr : Renderable v) (back : List Row) (p k r c i : Nat) (d : Row)
    (hback : back.length = p) (hi : i < r) (hpi : p ≤ i) (hs : i - p + k < v.rows) :
    PairsKept c (v.getRow (i - p + k)) ((reshape v.grid back k r c).getD i d) := by
  rw [getD_reshape, ite_eq_left hi, hback, ite_eq_right (by omega),
    ite_eq_left
      (by
        rw [hr.main.1]; exact hs),
    getRow_of_lt hr hs #[]]
  exact pairsKept_resizeRow _ _ (rowOk_grid hr hs)

/-- The rows `topRows` takes, without how they end, are the top `k` rows. -/
theorem topRows_fst (g : Array Row) (es : Array End) (rows0 k : Nat) :
    (topRows g es rows0 k).map Prod.fst = g.toList.take k := by
  unfold topRows
  rw [List.map_fst_zip]
  simp only [List.length_take, List.length_map, List.length_range]
  omega

theorem toList_pushAll_dropNewest {v : Vt} (h : Good v) (rows' : List (Row × End)) (p : Nat) :
    ((v.sb.dropNewest p).pushAll rows').toList =
      newest sbCap (v.sb.toList.take (v.sb.toList.length - p) ++ rows'.map Prod.fst) := by
  rw [ring_toList_pushAll _ _ (dropNewest_size _ _ h.sbLe), dropNewest_toList]

/-- The ends a resize leaves the history change none of its rows. -/
theorem toList_resized (r : Ring) (c : Nat) (same taken : Bool) :
    (r.resized c same taken).toList = r.toList := rfl

/-! ## The claim -/

/-- **A resize to the same size changes nothing.** -/
theorem resize_same {v : Vt} {cols rows : Nat}
    (hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows) : v.resize cols rows = v := by
  unfold Vt.resize
  dsimp only
  rw [ite_eq_left hsame]

/-- **A resize keeps the history, then the rows through the cursor's row**, of every terminal a
repaint can reproduce whose history is laid out, as xterm 414 and tmux 3.8 keep them of the main
screen: a shrink drops the rows below the cursor first and moves the rows above it that leave the
top into history, a grow takes the history's newest rows back onto the top, and the cursor stays
on its row. -/
theorem resized_resize {v : Vt} (hg : Good v) (hr : Renderable v)
    (hl : ∀ r ∈ v.sb.toList, Ref.laid r = true) (cols rows : Nat) :
    Resized sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.scrollback stick v
      (v.resize cols rows) := by
  have hgs : v.grid.size = v.rows := hr.main.1
  have hy := hg.curY
  have hH : v.sb.toList.length ≤ sbCap := by
    rw [ring_toList_length]; exact hg.sbLe
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [resize_same hsame]
    unfold Resized
    dsimp only
    have hk : (Vt.cursorPos v).2 + 1 - Vt.rowCount v = 0 := by
      simp only [Vt.cursorPos, Vt.rowCount]; omega
    have hp :
      (if (stick v).alt = true then 0
        else min (Vt.rowCount v - Vt.rowCount v) (Vt.scrollback v).length) =
        0 := by
      split <;> simp
    rw [hk, hp]
    refine
      ⟨rfl, fun i hi => ?_, fun i _ _ _ => pairsKept_refl _ _, fun _ => ?_, fun _ =>
        ⟨0, [], Nat.zero_le _, ?_⟩⟩
    · rw [ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero, Nat.add_zero, ite_eq_left hi]
      exact
        rowKept_refl
          (by
            rw [getRow_of_lt hr hi (blankRow v.cols {})]; exact (hr.main.2 i).size)
    · simp only [Nat.sub_zero, List.take_length, List.range_zero, List.map_nil, List.append_nil]
      exact (newest_of_le hH).symm
    · simp only [Nat.sub_zero, List.take_length, List.append_nil]
      exact (newest_of_le hH).symm
  · obtain ⟨hc1, -, -⟩ := clampDim_range cols
    obtain ⟨hr1, -, -⟩ := clampDim_range rows
    have hpH := Nat.min_le_right (clampDim rows - v.rows) v.sb.toList.length
    have key :
      ∀ u,
        u = v.resize cols rows →
          Resized sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.scrollback stick v u := by
      intro u hu
      unfold Vt.resize at hu
      dsimp only at hu
      rw [ite_eq_right hsame] at hu
      split at hu
      · next hv =>
          subst hu
          have halt : (stick v).alt = false := by simp [stick, hv]
          unfold Resized
          dsimp only [Vt.colCount, Vt.rowCount, Vt.cursorPos, Vt.scrollback]
          rw [halt, ite_eq_right Bool.false_ne_true]
          refine ⟨?_, fun i hi => ?_, fun i hi hpi hs => ?_, fun _ => ?_, fun h => nomatch h⟩
          · simp only [refit_y]; omega
          · exact
              rowKept_reshape hr _ _ _ _ _ _ i _ (length_back _ _ _ hpH)
                (fun j hj => getD_back _ _ j _ hpH hj) hl hi
          · exact pairsKept_reshape hr _ _ _ _ _ i _ (length_back _ _ _ hpH) hi hpi hs
          · rw [toList_resized, toList_pushAll_dropNewest hg, topRows_fst, ←
              map_getD_range v.grid (blankRow v.cols v.pen) _ (by omega)]
            rfl
      · next g s hv =>
          subst hu
          have halt : (stick v).alt = true := by simp [stick, hv]
          unfold Resized
          dsimp only [Vt.colCount, Vt.rowCount, Vt.cursorPos, Vt.scrollback]
          rw [halt, ite_eq_left rfl]
          refine ⟨?_, fun i hi => ?_, fun i hi hpi hs => ?_, (fun h => nomatch h), fun _ => ?_⟩
          · simp only [refit_y]; omega
          · exact
              rowKept_reshape hr [] _ 0 _ _ _ i _ rfl (fun j hj => absurd hj (Nat.not_lt_zero j)) hl
                hi
          · exact pairsKept_reshape hr [] 0 _ _ _ i _ rfl hi hpi hs
          · exact
              ⟨_, _, Nat.le_refl _,
                (toList_resized _ _ _ _).trans (toList_pushAll_dropNewest hg _ _)⟩
    exact key _ rfl

/-! ## How each row ends -/

/-- A terminal's history, each row with how it ends, is its ring's. -/
theorem ended_history (v : Vt) : ended (Vt.scrollback v) (Vt.historyEnds v) = historyOf v.sb :=
  ended_eq_zip _ _ ((ring_toList_length v.sb).trans (ring_endsList_length v.sb).symm)

theorem historyOf_length_toList (r : Ring) : (historyOf r).length = r.toList.length := by
  rw [historyOf_length, ring_toList_length]

theorem beq_eq_decide_nat (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b
  · rw [decide_eq_true h, beq_iff_eq.mpr h]
  · rw [decide_eq_false h, beq_eq_false_iff_ne.mpr h]

/-- `hardenNewest` ends the last entry of a history as it says and leaves the others. -/
theorem hardenNewest_concat (a t : Bool) (c : Nat) (row : Row) (e : End) :
    ∀ L : List (Row × End),
      hardenNewest a t c (L ++ [(row, e)]) =
        L ++ [(row, if a || (t && row.size != c) then End.hard else e)]
  | [] => rfl
  | [_] => rfl
  | x :: y :: L => congrArg (x :: ·) (hardenNewest_concat a t c row e (y :: L))

theorem hardenNewest_false (c : Nat) : ∀ L : List (Row × End), hardenNewest false false c L = L
  | [] => rfl
  | [(_, _)] => rfl
  | x :: y :: L => congrArg (x :: ·) (hardenNewest_false c (y :: L))

/-- Keeping a history's newest `n` entries, `n` at least one, commutes with `hardenNewest`. -/
theorem newest_hardenNewest {n : Nat} (hn : 0 < n) (a t : Bool) (c : Nat) (L : List (Row × End)) :
    newest n (hardenNewest a t c L) = hardenNewest a t c (newest n L) := by
  rcases List.eq_nil_or_concat L with hL | ⟨L', ⟨row, e⟩, hL⟩
  · subst hL
    have h0 : newest n ([] : List (Row × End)) = [] := List.drop_nil
    show newest n [] = hardenNewest a t c (newest n [])
    rw [h0]
    rfl
  · rw [hL, List.concat_eq_append, hardenNewest_concat]
    unfold newest
    simp only [List.length_append, List.length_singleton]
    rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      hardenNewest_concat]

/-- The ends a resize leaves a ring end its history's newest row as `hardenNewest` says. -/
theorem historyOf_resized (r : Ring) (c : Nat) (same taken : Bool) :
    historyOf (r.resized c same taken) = hardenNewest (!same) taken c (historyOf r) := by
  rcases List.eq_nil_or_concat (historyOf r) with hL | ⟨L, ⟨row, e⟩, hL⟩
  · have h0 : r.data.size = 0 := by rw [← historyOf_length r, hL, List.length_nil]
    have h1 : historyOf (r.resized c same taken) = [] :=
      List.eq_nil_of_length_eq_zero
        (by
          rw [historyOf_length]; exact h0)
    rw [hL, h1]
    rfl
  · rw [List.concat_eq_append] at hL
    have h0 : r.data.size ≠ 0 := by
      intro h0
      have hl := historyOf_length r
      rw [hL, h0] at hl
      simp at hl
    have hrow : r.data.getD r.newestAt #[] = row := by
      have hm := congrArg List.getLast? (historyOf_fst r)
      rw [ring_toList_getLast? r h0, hL] at hm
      simpa using hm.symm
    subst hrow
    rw [hL, hardenNewest_concat]
    cases hC : (!same || (taken && (r.data.getD r.newestAt #[]).size != c))
    · rw [resized_keep hC]
      exact hL.trans rfl
    · rw [resized_harden hC, historyOf_hardenNewest, hL]
      simp

/-- The history a resize leaves, each row with how it ends: the old one less the newest `p` rows a
grow takes back, then the screen's top `k` rows, of which it keeps the newest `sbCap`, its newest
ending as `resizedHistory` says. -/
theorem historyOf_resize {sb : Ring} (hsb : sb.data.size ≤ sbCap) {g : Array Row} (es : Array End)
    (rows0 : Nat) {k : Nat} (hk : k ≤ g.size) (d : Row) (c p : Nat) (same : Bool) :
    historyOf (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c same (decide (0 < p))) =
      resizedHistory sbCap c same (decide (0 < p)) ((historyOf sb).take (sb.toList.length - p))
        ((List.range k).map fun i => (g.getD i d, endOf es rows0 i)) := by
  have hm :
    ((List.range k).map fun i => (g.getD i d, endOf es rows0 i)) =
      (List.range k).map fun i => (g.getD i #[], endOf es rows0 i) := by
    apply List.map_congr_left
    intro i hi
    show (g.getD i d, endOf es rows0 i) = (g.getD i #[], endOf es rows0 i)
    rw [getD_in d #[] (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk)]
  rw [historyOf_resized, historyOf_pushAll _ _ (dropNewest_size sb p hsb), historyOf_dropNewest,
    topRows_eq g es rows0 hk, ring_toList_length, hm]
  exact (newest_hardenNewest (by decide) _ _ _ _).symm

/-- How a row of a reshaped screen ends: hard at another width and on the last row, else as the
row it shows ended, a row taken back from the history as `backEnds` lists it. -/
theorem endOf_reshapeEnds (es : Array End) (rows0 : Nat) (backEnds : List End) (k r c c0 i : Nat) :
    endOf (reshapeEnds es rows0 backEnds k r (decide (c = c0))) r i =
      if !(c == c0) || decide (r ≤ i + 1) then End.hard
      else
        if i < backEnds.length then backEnds.getD i .hard
        else
          if i - backEnds.length + k < rows0 then endOf es rows0 (i - backEnds.length + k)
          else .hard := by
  unfold reshapeEnds
  by_cases hc : c = c0
  · rw [ite_eq_left (decide_eq_true hc), endOf_endsBy, beq_iff_eq.mpr hc, Bool.not_true,
      Bool.false_or]
    by_cases hl : r ≤ i + 1
    · rw [ite_eq_right (by omega), ite_eq_left (decide_eq_true hl)]
    · rw [ite_eq_left (by omega), ite_eq_right (fun h => hl (of_decide_eq_true h))]
      by_cases hb : i < backEnds.length
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
        by_cases hs : i - backEnds.length + k < rows0
        · rw [ite_eq_left hs]
        · rw [ite_eq_right hs]
          unfold endOf
          rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (fun h => hc (of_decide_eq_true h)), endOf_empty, beq_eq_false_iff_ne.mpr hc,
      Bool.not_false, Bool.true_or, ite_eq_left rfl]

/-- How a row of the screen a resize reshapes ends, the screen taking back the rows `back` of the
history `sb`: a row taken back as `takenEnd` says of the end the history gave it. -/
theorem endOf_reshaped {sb : Ring} {g : Array Row} {es : Array End} {c c0 r rows0 k p i : Nat}
    {back : List Row} {backEnds : List End} (d : Row) (hp : p ≤ sb.toList.length) (hi : i < r)
    (hback : back = (sb.toList.drop (sb.toList.length - p)).map (fitRow · c))
    (hends :
      backEnds =
        (back.zip (sb.endsList.drop (sb.endsList.length - p))).map fun re => takenEnd c re.1 re.2) :
    endOf (reshapeEnds es rows0 backEnds k r (decide (c = c0))) r i =
      if !(c == c0) || decide (r ≤ i + 1) then End.hard
      else
        if i < p then
          takenEnd c ((reshape g back k r c).getD i d)
            ((historyOf sb).getD (sb.toList.length - p + i) (#[], .hard)).2
        else if i - p + k < rows0 then endOf es rows0 (i - p + k) else .hard := by
  have hn : sb.toList.length = sb.data.size := ring_toList_length sb
  have hne : sb.endsList.length = sb.data.size := ring_endsList_length sb
  have hlen : back.length = p := by
    rw [hback, List.length_map, List.length_drop]; omega
  have hlenE : backEnds.length = p := by
    rw [hends, List.length_map, List.length_zip, List.length_drop, hlen]; omega
  rw [endOf_reshapeEnds, hlenE]
  by_cases hip : i < p
  · have hE :
      backEnds.getD i .hard =
        takenEnd c ((reshape g back k r c).getD i d)
          ((historyOf sb).getD (sb.toList.length - p + i) (#[], .hard)).2 := by
      have hb : (reshape g back k r c).getD i d = back.getD i #[] := by
        rw [getD_reshape, ite_eq_left hi, ite_eq_left (by omega)]
      have hh :
        ((historyOf sb).getD (sb.toList.length - p + i) (#[], .hard)).2 =
          sb.endsList.getD (sb.endsList.length - p + i) .hard := by
        rw [show ((#[] : Row), End.hard) = default from rfl, getD_historyOf sb (by omega), hn, hne]
      rw [hb, hh, hends,
        getD_backEnds (by omega)
          (by
            rw [List.length_drop]; omega),
        getD_drop_eq]
    rw [ite_eq_left hip, ite_eq_left hip, hE]
  · rw [ite_eq_right hip, ite_eq_right hip]

theorem resizedHistory_same {sb : Ring} (hsb : sb.data.size ≤ sbCap) (c : Nat) :
    resizedHistory sbCap c true (decide (0 < 0)) (historyOf sb) [] = historyOf sb := by
  unfold resizedHistory
  rw [List.append_nil, Bool.not_true, show decide (0 < 0) = false by decide, hardenNewest_false,
    newest_of_le
      (by
        rw [historyOf_length]; exact hsb)]

/-- **A resize leaves each row's end as `ResizedEnds` says**, of every terminal a repaint can
reproduce. -/
theorem resizedEnds_resize {v : Vt} (hg : Good v) (hr : Renderable v) (cols rows : Nat) :
    ResizedEnds sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.rowEnd Vt.scrollback
      Vt.historyEnds stick v (v.resize cols rows) := by
  have hgs : v.grid.size = v.rows := hr.main.1
  have hy := hg.curY
  have hsb : v.sb.data.size ≤ sbCap := hg.sbLe
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [resize_same hsame]
    unfold ResizedEnds
    dsimp only
    rw [ended_history]
    have hk : (Vt.cursorPos v).2 + 1 - Vt.rowCount v = 0 := by
      simp only [Vt.cursorPos, Vt.rowCount]; omega
    have hp :
      (if (stick v).alt = true then 0
        else min (Vt.rowCount v - Vt.rowCount v) (historyOf v.sb).length) =
        0 := by
      split <;> simp
    rw [hk, hp]
    refine ⟨fun i hi => ?_, fun _ => ?_, fun _ => ⟨0, [], Nat.zero_le _, ?_⟩⟩
    · rw [beq_self_eq_true, Bool.not_true, Bool.false_or]
      by_cases hl : Vt.rowCount v ≤ i + 1
      · rw [ite_eq_left (decide_eq_true hl)]
        unfold Vt.rowEnd endOf
        rw [ite_eq_right
            (by
              simp only [Vt.rowCount] at hl; omega)]
      · rw [ite_eq_right (fun h => hl (of_decide_eq_true h)), ite_eq_right (Nat.not_lt_zero i),
          Nat.sub_zero, Nat.add_zero, ite_eq_left hi]
    · rw [beq_self_eq_true, Nat.sub_zero, List.take_length, List.range_zero, List.map_nil]
      exact (resizedHistory_same hsb _).symm
    · rw [beq_self_eq_true, Nat.sub_zero, List.take_length]
      exact (resizedHistory_same hsb _).symm
  · have key :
      ∀ u,
        u = v.resize cols rows →
          ResizedEnds sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.rowEnd Vt.scrollback
            Vt.historyEnds stick v u := by
      intro u hu
      unfold Vt.resize at hu
      dsimp only at hu
      rw [ite_eq_right hsame] at hu
      split at hu
      · next hv =>
          subst hu
          have halt : (stick v).alt = false := by simp [stick, hv]
          unfold ResizedEnds
          dsimp only
          rw [ended_history, ended_history, halt, ite_eq_right Bool.false_ne_true,
            historyOf_length_toList]
          dsimp only [Vt.colCount, Vt.rowCount, Vt.cursorPos, Vt.rowEnd, Vt.getRow]
          refine
            ⟨fun i hi => endOf_reshaped _ (by omega) hi rfl rfl, fun _ => ?_, fun h => nomatch h⟩
          rw [beq_eq_decide_nat]
          exact historyOf_resize hsb v.ends v.rows (by omega) _ _ _ _
      · next g s hv =>
          subst hu
          have halt : (stick v).alt = true := by simp [stick, hv]
          have hgs' : g.size = v.rows := (hr.alt g s hv).1
          have hy' := (hg.altCur g s hv).2
          unfold ResizedEnds
          dsimp only
          rw [ended_history, ended_history, halt, ite_eq_left (rfl : true = true),
            historyOf_length_toList]
          dsimp only [Vt.colCount, Vt.rowCount, Vt.cursorPos, Vt.rowEnd, Vt.getRow]
          refine ⟨fun i _ => ?_, (fun h => nomatch h), fun _ => ?_⟩
          · rw [endOf_reshapeEnds, List.length_nil, ite_eq_right (Nat.not_lt_zero i),
              ite_eq_right (Nat.not_lt_zero i)]
            rfl
          · rw [beq_eq_decide_nat]
            exact
              ⟨_, _, Nat.le_refl _, historyOf_resize hsb v.stashEnds v.rows (by omega) #[] _ _ _⟩
    exact key _ rfl

/-! ## A pending wrap -/

theorem refit_margin (cur : Cursor) (c0 c y : Nat) (hx : cur.x = c0 - 1) (hp : cur.pending = true)
    (hc0 : 1 ≤ c0) (hc : 1 ≤ c) : (cur.refit c0 c y).x = if c0 < c then c0 else c - 1 := by
  unfold Cursor.refit
  dsimp only
  rw [hp, hx]
  by_cases h : c0 < c
  · rw [ite_eq_left (by simp [h]), ite_eq_left h]; omega
  · rw [ite_eq_right (by simp [h]), ite_eq_right h]; omega

theorem margin_boundary {v : Vt} (hb : v.atBoundary = true) :
    v.pstate = .ground ∧ v.u8need = 0 := by
  unfold Vt.atBoundary at hb
  simpa using hb

theorem margin_wideWrap (v : Vt) : v.printWideWrap 1 = v := by
  unfold Vt.printWideWrap
  simp

/-- A character of one column printed into the last column, with no wrap armed, stays there, holds
the cursor and arms the wrap under autowrap. -/
theorem print_margin {w : Vt} {ch : Char} (hw : charWidth (w.printChar ch) = 1)
    (harm : w.cursor.armed = false) (hmar : w.cols ≤ w.cursor.x + 1) :
    (w.print ch).cursor =
      { w.cursor with
        x := w.cols - 1, pending := true, armed := w.modes.wrap } := by
  have hpw : w.printWrap = w.clearPending := by
    unfold Vt.printWrap; rw [harm]; rfl
  unfold Vt.print
  dsimp only
  rw [hw, margin_wideWrap, hpw,
    ite_eq_right
      (by
        rw [joinsFlag_of_regional
            (regional_of_width
              (by
                rw [hw]; decide))];
        decide)]
  dsimp only
  have ho :
    offScreen ((w.clearPending.printShift 1).printPut (w.printChar ch) 1) =
      offScreen w.clearPending :=
    (off_printPut _ _ _).trans (off_printShift _ _)
  have hcols : ((w.clearPending.printShift 1).printPut (w.printChar ch) 1).cols = w.cols :=
    congrArg OffScreen.cols ho
  have hmodes : ((w.clearPending.printShift 1).printPut (w.printChar ch) 1).modes = w.modes :=
    congrArg OffScreen.modes ho
  have hcur :
    ((w.clearPending.printShift 1).printPut (w.printChar ch) 1).cursor =
      { w.cursor with
        pending := false, armed := false } := by
    rw [Pushes.cursor_printPut, Pushes.cursor_printShift]; rfl
  rw [cursor_unpadAbove,
    cursor_printAdvance_ge _ 1
      (by
        rw [hcur, hcols]; exact hmar),
    hcur, hcols, hmodes, Bool.or_false]

theorem width_printChar (w : Vt) {c : Char} (hc : Render.Printable c) (hw : Ref.width c = 1) :
    charWidth (w.printChar c) = 1 := by
  unfold Vt.printChar printableChar Render.scrub
  split
  · rw [ite_eq_left (decGraphic_ok c hc), charWidth_decGraphic]; exact hw
  · exact hw

/-- `CUP` to the last column of the top row, then a printable character of one column, leaves the
cursor on the last column with its wrap pending. -/
theorem margin_feed {v : Vt} (hg : Good v) (hb : v.atBoundary = true) (c : Char)
    (hc : Render.Printable c) (hw : Ref.width c = 1) :
    (v.feed (Ref.Seq.bytes (.cup 1 v.colCount) ++ Ref.Seq.bytes (.print c))).cols = v.cols ∧
      (v.feed (Ref.Seq.bytes (.cup 1 v.colCount) ++ Ref.Seq.bytes (.print c))).cursor.x =
        v.cols - 1 ∧
      (v.feed (Ref.Seq.bytes (.cup 1 v.colCount) ++ Ref.Seq.bytes (.print c))).cursor.pending =
        true := by
  obtain ⟨hg0, hu0⟩ := margin_boundary hb
  have hc1 := hg.colsPos
  have hc2 := hg.colsLe
  have hcup : Ref.Seq.bytes (.cup 1 v.colCount) = Render.csiNum2 1 v.colCount 0x48 := by
    simp [Ref.Seq.bytes, Ref.csi, Ref.params, Render.csiNum2, Render.csiB, Conform.dec_eq_digits]
  rw [feed_append, hcup,
    Render.cup_feed_eq 1 v.colCount (by decide) hc1 (by decide)
      (by
        simp only [Vt.colCount]; omega)
      hg0 hu0]
  have key :
    ∀ w : Vt,
      w.cols = v.cols →
        w.cursor.x = v.cols - 1 →
        w.cursor.armed = false →
        (w.print c).cols = v.cols ∧
          (w.print c).cursor.x = v.cols - 1 ∧ (w.print c).cursor.pending = true := by
    intro w h1 h2 h3
    rw [print_margin (width_printChar w hc hw) h3 (by omega), cols_print]
    exact ⟨h1, h1 ▸ rfl, rfl⟩
  have key2 :
    ∀ U : Vt,
      U.pstate = .ground →
        U.u8need = 0 →
        U.cols = v.cols →
        U.cursor.x = v.cols - 1 →
        U.cursor.armed = false →
        (U.feed (Ref.Seq.bytes (.print c))).cols = v.cols ∧
          (U.feed (Ref.Seq.bytes (.print c))).cursor.x = v.cols - 1 ∧
          (U.feed (Ref.Seq.bytes (.print c))).cursor.pending = true := by
    intro U h1 h2 h3 h4 h5
    rw [Ref.Seq.bytes, ← Render.utf8_eq_utf8EncodeChar, Render.utf8_feed_any_acc c hc h1 h2]
    split
    · exact key _ h3 h4 h5
    · exact key _ h3 h4 h5
  exact
    key2 _ hg0 hu0 rfl
      (by
        simp only [Vt.moveTo, Vt.colCount]; omega)
      rfl

/-- A resize moves a cursor on the last column with its wrap pending past it on a wider screen, and
leaves it on the last column of any other. -/
theorem resize_pending_x {u : Vt} (hx : u.cursor.x = u.cols - 1) (hp : u.cursor.pending = true)
    (hc1 : 1 ≤ u.cols) (cols rows : Nat) :
    (u.resize cols rows).cursorPos.1 =
      if u.cols < clampDim cols then u.cols else clampDim cols - 1 := by
  obtain ⟨hk1, -, -⟩ := clampDim_range cols
  unfold Vt.resize
  dsimp only
  by_cases hsame : clampDim cols = u.cols ∧ clampDim rows = u.rows
  · rw [ite_eq_left hsame]
    obtain ⟨hs1, -⟩ := hsame
    rw [ite_eq_right (by omega)]
    simp only [Vt.cursorPos]
    omega
  · rw [ite_eq_right hsame]
    split
    · simp only [Vt.cursorPos]
      rw [refit_margin _ _ _ _ hx hp hc1 hk1]
    · simp only [Vt.cursorPos]
      rw [refit_margin _ _ _ _ hx hp hc1 hk1]

/-- **A resize loses no character whose wrap is pending.** After a printable character of one
column is printed into the last column, which arms the wrap, a wider screen moves the cursor past
it, as tmux places it, and any other leaves it on the last column, as xterm does, where the wrap
stays pending: the next character lands after it in both. -/
theorem resize_margin {v : Vt} (hg : Good v) (hb : v.atBoundary = true) (c : Char) (cols rows : Nat)
    (hc : Render.Printable c) (hw : Ref.width c = 1) :
    ((v.feed (Ref.Seq.bytes (.cup 1 v.colCount) ++ Ref.Seq.bytes (.print c))).resize cols
          rows).cursorPos.1 =
      if v.colCount < clampDim cols then v.colCount else clampDim cols - 1 := by
  obtain ⟨hcols, hx, hp⟩ := margin_feed hg hb c hc hw
  have hc1 := hg.colsPos
  show _ = if v.cols < clampDim cols then v.cols else clampDim cols - 1
  rw [resize_pending_x (by rw [hx, hcols]) hp (by omega) cols rows, hcols]

end Terminal.Vt
