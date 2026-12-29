module

public import Terminal.CoreSpec
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Relaid

namespace Terminal.Vt

theorem getD_set_self {α} [Inhabited α] (r : Array α) (x : Nat) (c d : α) (h : x < r.size) :
    (r.setIfInBounds x c).getD x d = c := by simp [h]

theorem getD_set_ne {α} [Inhabited α] (r : Array α) (x j : Nat) (c d : α) (h : j ≠ x) :
    (r.setIfInBounds x c).getD j d = r.getD j d := by simp [Ne.symm h]

theorem at_of_size_le (row : Row) (x : Nat) (h : row.size ≤ x) : row.at x = default := by
  unfold Row.at
  simp [Array.getD, Nat.not_lt.mpr h]

def PairOk (row : Row) (x : Nat) : Prop :=
  ((row.at x).width = 2 → row.at (x + 1) = Cell.shadow (row.at x)) ∧
    ((row.at x).width = 0 → x ≠ 0 ∧ (row.at (x - 1)).width = 2)

theorem halfPair_congr {row row' : Row} (x : Nat)
    (h0 : (row'.at (x - 1)).width = (row.at (x - 1)).width)
    (h1 : (row'.at x).width = (row.at x).width)
    (h2 : (row'.at (x + 1)).width = (row.at (x + 1)).width) : row'.halfPair x = row.halfPair x := by
  simp only [Row.halfPair]
  rw [h0, h1, h2]

theorem halfPair_eq_false_iff (row : Row) (x : Nat) :
    row.halfPair x = false ↔
      ((row.at x).width = 2 → (row.at (x + 1)).width = 0) ∧
        ((row.at x).width = 0 → x ≠ 0 ∧ (row.at (x - 1)).width = 2) := by
  unfold Row.halfPair
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
    ne_eq]
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h0 => ?_⟩
    · rcases h.1 with hc | hs
      · exact absurd h2 hc
      · exact hs
    · rcases h.2 with hc | hs
      · exact absurd h0 hc
      · exact ⟨hs.1, hs.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · by_cases h2 : (row.at x).width = 2
      · exact Or.inr (h.1 h2)
      · exact Or.inl h2
    · by_cases h0 : (row.at x).width = 0
      · exact Or.inr ⟨(h.2 h0).1, (h.2 h0).2⟩
      · exact Or.inl h0

theorem halfPair_of_width_one (row : Row) (x : Nat) (h : (row.at x).width = 1) :
    row.halfPair x = false := by
  rw [halfPair_eq_false_iff]
  exact
    ⟨fun h2 => absurd (h.symm.trans h2) (by decide), fun h0 => absurd (h.symm.trans h0) (by decide)⟩

theorem size_mendAt (row : Row) (x : Nat) : (Row.mendAt row x).size = row.size := by
  unfold Row.mendAt
  repeat' split
  all_goals with_reducible simp

theorem mendAt_ne (row : Row) (x j : Nat) (h : j ≠ x) : (Row.mendAt row x).at j = row.at j := by
  unfold Row.mendAt Row.at
  repeat' split
  all_goals
    with_reducible
      first
      | exact getD_set_ne _ _ _ _ _ h
      | rfl

theorem mendAt_self_blank (row : Row) (x : Nat) (hx : x < row.size) (h : row.halfPair x = true) :
    (Row.mendAt row x).at x = Cell.erased (row.at x).pen := by
  unfold Row.mendAt Row.at
  rw [ite_eq_left h]
  exact getD_set_self _ _ _ _ hx

theorem mendAt_self_shadow (row : Row) (x : Nat) (hx : x < row.size) (h : row.halfPair x = false)
    (hw : (row.at x).width = 0) : (Row.mendAt row x).at x = Cell.shadow (row.at (x - 1)) := by
  unfold Row.mendAt Row.at
  rw [ite_eq_right (by simp [h]),
    ite_eq_left
      (by
        simp [Row.at] at hw ⊢; exact hw)]
  exact getD_set_self _ _ _ _ hx

theorem mendAt_self_id (row : Row) (x : Nat) (h : row.halfPair x = false)
    (hw : (row.at x).width ≠ 0) : (Row.mendAt row x).at x = row.at x := by
  unfold Row.mendAt Row.at
  rw [ite_eq_right (by simp [h]),
    ite_eq_right
      (by
        simp only [Row.at] at hw ⊢; simpa using hw)]

theorem width_mendAt_of_whole (row : Row) (x j : Nat) (h : row.halfPair x = false) :
    ((Row.mendAt row x).at j).width = (row.at j).width := by
  by_cases hj : j = x
  · subst hj
    by_cases hw : (row.at j).width = 0
    · by_cases hb : j < row.size
      · rw [mendAt_self_shadow row j hb h hw]; rw [hw]; rfl
      · rw [at_of_size_le row j (by omega)] at hw
        exact absurd hw (by decide)
    · rw [mendAt_self_id row j h hw]
  · rw [mendAt_ne row x j hj]

theorem halfPair_mendAt_self (row : Row) (n : Nat) (hn : n < row.size) :
    (Row.mendAt row n).halfPair n = false := by
  by_cases h : row.halfPair n = true
  · refine halfPair_of_width_one _ _ ?_
    rw [mendAt_self_blank row n hn h]
    rfl
  · have h' : row.halfPair n = false := by simpa using h
    rw [halfPair_congr n (width_mendAt_of_whole row n _ h') (width_mendAt_of_whole row n _ h')
        (width_mendAt_of_whole row n _ h')]
    exact h'

theorem shadow_mendAt_self (row : Row) (n : Nat) (hn : n < row.size)
    (hw : ((Row.mendAt row n).at n).width = 0) :
    n ≠ 0 ∧ (Row.mendAt row n).at n = Cell.shadow ((Row.mendAt row n).at (n - 1)) := by
  by_cases h : row.halfPair n = true
  · rw [mendAt_self_blank row n hn h] at hw
    simp [Cell.erased] at hw
  · have h' : row.halfPair n = false := by simpa using h
    have hw0 : (row.at n).width = 0 := by
      rw [width_mendAt_of_whole row n n h'] at hw; exact hw
    have hne : n ≠ 0 := ((halfPair_eq_false_iff row n).mp h').2 hw0 |>.1
    refine ⟨hne, ?_⟩
    rw [mendAt_self_shadow row n hn h' hw0, mendAt_ne row n (n - 1) (by omega)]

theorem halfPair_mendAt_lt (row : Row) (n j : Nat) (hj : j < n) (h : row.halfPair j = false) :
    (Row.mendAt row n).halfPair j = false := by
  rw [halfPair_eq_false_iff] at h ⊢
  have hj0 : (Row.mendAt row n).at j = row.at j := mendAt_ne row n j (by omega)
  have hjm : (Row.mendAt row n).at (j - 1) = row.at (j - 1) := mendAt_ne row n (j - 1) (by omega)
  refine ⟨fun h2 => ?_, fun h0 => ?_⟩
  · rw [hj0] at h2
    by_cases hn : j + 1 = n
    · subst hn
      have hshadow : row.halfPair (j + 1) = false := by
        rw [halfPair_eq_false_iff]
        have hw : (row.at (j + 1)).width = 0 := h.1 h2
        exact ⟨fun hc => absurd (hw.symm.trans hc) (by decide), fun _ => ⟨by omega, h2⟩⟩
      rw [width_mendAt_of_whole row (j + 1) (j + 1) hshadow]
      exact h.1 h2
    · rw [mendAt_ne row n (j + 1) (by omega)]
      exact h.1 h2
  · rw [hj0] at h0
    exact
      ⟨(h.2 h0).1, by
        rw [hjm]; exact (h.2 h0).2⟩

theorem shadow_mendAt_lt (row : Row) (n j : Nat) (hj : j < n)
    (h : (row.at j).width = 0 → j ≠ 0 ∧ row.at j = Cell.shadow (row.at (j - 1))) :
    ((Row.mendAt row n).at j).width = 0 →
      j ≠ 0 ∧ (Row.mendAt row n).at j = Cell.shadow ((Row.mendAt row n).at (j - 1)) := by
  intro hw
  have hj0 : (Row.mendAt row n).at j = row.at j := mendAt_ne row n j (by omega)
  have hjm : (Row.mendAt row n).at (j - 1) = row.at (j - 1) := mendAt_ne row n (j - 1) (by omega)
  rw [hj0] at hw
  exact
    ⟨(h hw).1, by
      rw [hj0, hjm]; exact (h hw).2⟩

theorem mendUpto_spec (row : Row) :
    ∀ n,
      ((List.range n).foldl (fun r x => Row.mendAt r x) row).size = row.size ∧
        ∀ j,
          j < n →
            n ≤ row.size →
            (((List.range n).foldl (fun r x => Row.mendAt r x) row).halfPair j = false ∧
              ((((List.range n).foldl (fun r x => Row.mendAt r x) row).at j).width = 0 →
                j ≠ 0 ∧
                  ((List.range n).foldl (fun r x => Row.mendAt r x) row).at j =
                    Cell.shadow
                      (((List.range n).foldl (fun r x => Row.mendAt r x) row).at (j - 1))))
  | 0 => ⟨rfl, fun _ hj => absurd hj (by omega)⟩
  | n + 1 => by
    have ih := mendUpto_spec row n
    have hstep :
      (List.range (n + 1)).foldl (fun r x => Row.mendAt r x) row =
        Row.mendAt ((List.range n).foldl (fun r x => Row.mendAt r x) row) n := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine
      ⟨by
        rw [hstep, size_mendAt]; exact ih.1, fun j hj hn => ?_⟩
    rw [hstep]
    by_cases hje : j = n
    · subst hje
      have hlt : j < ((List.range j).foldl (fun r x => Row.mendAt r x) row).size := by
        rw [ih.1]; omega
      exact ⟨halfPair_mendAt_self _ _ hlt, fun hw => shadow_mendAt_self _ _ hlt hw⟩
    · have hprev := ih.2 j (by omega) (by omega)
      exact ⟨halfPair_mendAt_lt _ _ _ (by omega) hprev.1, shadow_mendAt_lt _ _ _ (by omega) hprev.2⟩

theorem size_mend (row : Row) : (Row.mend row).size = row.size := by
  unfold Row.mend
  exact (mendUpto_spec row row.size).1

theorem mend_halfPair (row : Row) (x : Nat) (hx : x < row.size) :
    (Row.mend row).halfPair x = false := by
  unfold Row.mend
  exact ((mendUpto_spec row row.size).2 x hx (by omega)).1

theorem mend_shadow (row : Row) (x : Nat) (hx : x < row.size)
    (hw : ((Row.mend row).at x).width = 0) :
    x ≠ 0 ∧ (Row.mend row).at x = Cell.shadow ((Row.mend row).at (x - 1)) := by
  unfold Row.mend at hw ⊢
  exact ((mendUpto_spec row row.size).2 x hx (by omega)).2 hw

theorem mend_pairOk (row : Row) (x : Nat) (hx : x < row.size) : PairOk (Row.mend row) x := by
  have hsz : (Row.mend row).size = row.size := size_mend row
  refine ⟨fun h2 => ?_, fun h0 => ?_⟩
  · have hhp := (halfPair_eq_false_iff (Row.mend row) x).mp (mend_halfPair row x hx)
    have hw : ((Row.mend row).at (x + 1)).width = 0 := hhp.1 h2
    have hb : x + 1 < (Row.mend row).size := by
      rcases Nat.lt_or_ge (x + 1) (Row.mend row).size with h | h
      · exact h
      · rw [at_of_size_le _ _ h] at hw
        exact absurd hw (by decide)
    have hsh :=
      mend_shadow row (x + 1)
        (by
          rw [hsz] at hb; exact hb)
        hw
    have hx1 : x + 1 - 1 = x := by omega
    rw [hx1] at hsh
    exact hsh.2
  · have hhp := (halfPair_eq_false_iff (Row.mend row) x).mp (mend_halfPair row x hx)
    exact hhp.2 h0

theorem setIfInBounds_getD_self {α : Type} (r : Array α) (x : Nat) (d : α) :
    r.setIfInBounds x (r.getD x d) = r := by
  by_cases h : x < r.size <;> simp [Array.setIfInBounds, Array.getD, h]

theorem mendAt_of_pairOk {row : Row} {x : Nat} (h : ∀ j, PairOk row j) :
    Row.mendAt row x = row := by
  have hhp : row.halfPair x = false :=
    (halfPair_eq_false_iff row x).mpr
      ⟨fun h2 => by
        rw [(h x).1 h2]; rfl, (h x).2⟩
  unfold Row.mendAt
  rw [hhp, ite_eq_right (by decide)]
  split
  · rename_i h0
    have hw0 : (row.at x).width = 0 := by
      simp only [beq_iff_eq] at h0; exact h0
    obtain ⟨hne, hbase⟩ := (h x).2 hw0
    have hcan : row.at x = Cell.shadow (row.at (x - 1)) := by
      have hp := (h (x - 1)).1 hbase
      rw [show x - 1 + 1 = x from by omega] at hp
      exact hp
    rw [← hcan]
    exact setIfInBounds_getD_self row x default
  · rfl

theorem mend_of_pairOk {row : Row} (h : ∀ j, PairOk row j) : Row.mend row = row := by
  unfold Row.mend
  have key : ∀ (l : List Nat), l.foldl (fun (r : Row) x => r.mendAt x) row = row := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      rw [List.foldl_cons, mendAt_of_pairOk h]; exact ih
  exact key _

theorem keeps_narrow_foldl (x : Nat) :
    ∀ (l : List Nat) (row : Row),
      (row.at x).width = 1 → (l.foldl (fun r j => Row.mendAt r j) row).at x = row.at x
  | [], _, _ => rfl
  | j :: l, row, h => by
    rw [List.foldl_cons]
    have hstep : (Row.mendAt row j).at x = row.at x := by
      by_cases hj : j = x
      · subst hj
        exact
          mendAt_self_id _ _ (halfPair_of_width_one _ _ h)
            (by
              rw [h]; decide)
      · exact mendAt_ne _ _ _ (fun hc => hj hc.symm)
    rw [keeps_narrow_foldl x l _
        (by
          rw [hstep]; exact h),
      hstep]

theorem keeps_wide_foldl (x : Nat) :
    ∀ (l : List Nat) (row : Row),
      (row.at x).width = 2 →
        row.at (x + 1) = Cell.shadow (row.at x) →
        (l.foldl (fun r j => Row.mendAt r j) row).at x = row.at x ∧
          (l.foldl (fun r j => Row.mendAt r j) row).at (x + 1) = row.at (x + 1)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | j :: l, row, h2, hs => by
    rw [List.foldl_cons]
    have hsh : (row.at (x + 1)).width = 0 := by
      rw [hs]; rfl
    have hwhole : row.halfPair x = false := by
      rw [halfPair_eq_false_iff]
      exact ⟨fun _ => hsh, fun h0 => absurd (h2.symm.trans h0) (by decide)⟩
    have hwhole1 : row.halfPair (x + 1) = false := by
      rw [halfPair_eq_false_iff]
      refine ⟨fun hc => absurd (hsh.symm.trans hc) (by decide), fun _ => ⟨by omega, ?_⟩⟩
      simpa using h2
    have h0 : (Row.mendAt row j).at x = row.at x := by
      by_cases hj : j = x
      · subst hj
        exact
          mendAt_self_id _ _ hwhole
            (by
              rw [h2]; decide)
      · exact mendAt_ne _ _ _ (fun hc => hj hc.symm)
    have h1 : (Row.mendAt row j).at (x + 1) = row.at (x + 1) := by
      by_cases hj : j = x + 1
      · subst hj
        have hb : x + 1 < row.size := by
          rcases Nat.lt_or_ge (x + 1) row.size with hlt | hge
          · exact hlt
          · rw [at_of_size_le _ _ hge] at hsh; exact absurd hsh (by decide)
        rw [mendAt_self_shadow _ _ hb hwhole1 hsh, show x + 1 - 1 = x from by omega, hs]
      · exact mendAt_ne _ _ _ (fun hc => hj hc.symm)
    obtain ⟨k0, k1⟩ :=
      keeps_wide_foldl x l _
        (by
          rw [h0]; exact h2)
        (by
          rw [h1, h0]; exact hs)
    exact ⟨k0.trans h0, k1.trans h1⟩

theorem mendNear_eq_foldl (row : Row) (x0 : Nat) :
    row.mendNear x0 =
      [x0 - 1, x0 - 1 + 1, x0 - 1 + 2, x0 - 1 + 3].foldl (fun r j => Row.mendAt r j) row := by
  simp only [Row.mendNear, List.foldl_cons, List.foldl_nil]

theorem size_mendNear (row : Row) (x0 : Nat) : (row.mendNear x0).size = row.size := by
  simp only [Row.mendNear, size_mendAt]

theorem mend_keeps_narrow (row : Row) (x : Nat) {x0 : Nat} (h : (row.at x).width = 1) :
    (row.mendNear x0).at x = row.at x := by
  rw [mendNear_eq_foldl]; exact keeps_narrow_foldl x _ row h

theorem mend_keeps_wide (row : Row) (x : Nat) {x0 : Nat} (h2 : (row.at x).width = 2)
    (hs : row.at (x + 1) = Cell.shadow (row.at x)) :
    (row.mendNear x0).at x = row.at x ∧ (row.mendNear x0).at (x + 1) = row.at (x + 1) := by
  rw [mendNear_eq_foldl]; exact keeps_wide_foldl x _ row h2 hs

def Row.mendSpan (row : Row) (a n : Nat) : Row :=
  (List.range n).foldl (fun r i => r.mendAt (a + i)) row

theorem mendSpan_succ (row : Row) (a n : Nat) :
    Row.mendSpan row a (n + 1) = (Row.mendSpan row a n).mendAt (a + n) := by
  simp [Row.mendSpan, List.range_succ, List.foldl_append]

theorem size_mendSpan (row : Row) (a n : Nat) : (Row.mendSpan row a n).size = row.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mendSpan_succ, size_mendAt, ih]

theorem mendSpan_ne (row : Row) (a n j : Nat) (h : j < a ∨ a + n ≤ j) :
    (Row.mendSpan row a n).at j = row.at j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mendSpan_succ, mendAt_ne _ _ _ (by omega), ih (by omega)]

theorem mendSpan_at_self (row : Row) (a n j : Nat) (hj : a ≤ j) (hjn : j < a + n) :
    (Row.mendSpan row a n).at j = (Row.mendAt (Row.mendSpan row a (j - a)) j).at j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mendSpan_succ]
    by_cases he : j = a + n
    · subst he
      rw [show a + n - a = n from by omega]
    · rw [mendAt_ne _ _ _ he, ih (by omega)]

theorem mendSpan_spec (row : Row) (a : Nat) :
    ∀ n j,
      a ≤ j →
        j < a + n →
        (Row.mendSpan row a n).halfPair j = false ∧
          (((Row.mendSpan row a n).at j).width = 0 →
            j ≠ 0 ∧ (Row.mendSpan row a n).at j = Cell.shadow ((Row.mendSpan row a n).at (j - 1)))
  | 0, _, _, h => absurd h (by omega)
  | n + 1, j, hj, hjn => by
    rw [mendSpan_succ]
    by_cases he : j = a + n
    · subst he
      by_cases hb : a + n < (Row.mendSpan row a n).size
      · exact ⟨halfPair_mendAt_self _ _ hb, shadow_mendAt_self _ _ hb⟩
      · have hd :
          ∀ i,
            (Row.mendSpan row a n).size ≤ i →
              (Row.mendAt (Row.mendSpan row a n) (a + n)).at i = default :=
          fun i hi =>
          at_of_size_le _ _
            (by
              rw [size_mendAt]; exact hi)
        refine
          ⟨halfPair_of_width_one _ _
              (by
                rw [hd _ (by omega)]; rfl),
            fun hw => ?_⟩
        rw [hd _ (by omega)] at hw
        exact absurd hw (by decide)
    · have ih := mendSpan_spec row a n j hj (by omega)
      exact ⟨halfPair_mendAt_lt _ _ _ (by omega) ih.1, shadow_mendAt_lt _ _ _ (by omega) ih.2⟩

theorem pairOk_congr {r r' : Row} (j : Nat) (h0 : r'.at (j - 1) = r.at (j - 1))
    (h1 : r'.at j = r.at j) (h2 : r'.at (j + 1) = r.at (j + 1)) : PairOk r' j ↔ PairOk r j := by
  unfold PairOk
  rw [h0, h1, h2]

theorem mendAt_self_of_two (row : Row) (x : Nat) (h : ((Row.mendAt row x).at x).width = 2) :
    (Row.mendAt row x).at x = row.at x := by
  by_cases hp : row.halfPair x = true
  · by_cases hb : x < row.size
    · rw [mendAt_self_blank row x hb hp] at h
      simp [Cell.erased] at h
    · rw [at_of_size_le _ _
          (by
            rw [size_mendAt]; omega),
        at_of_size_le _ _ (by omega)]
  · have hp' : row.halfPair x = false := by simpa using hp
    by_cases hw : (row.at x).width = 0
    · rw [width_mendAt_of_whole row x x hp', hw] at h
      exact absurd h (by decide)
    · exact mendAt_self_id row x hp' hw

theorem pairOk_mendSpan (row : Row) (a n : Nat) (hn : 0 < n)
    (hout : ∀ j, j < a ∨ a + n ≤ j → PairOk row j)
    (hedge : (row.at (a + n - 1)).width = 2 → row.at (a + n) = Cell.shadow (row.at (a + n - 1))) :
    ∀ j, PairOk (Row.mendSpan row a n) j := by
  intro j
  have hsp := mendSpan_spec row a n
  have hne := mendSpan_ne row a n
  rcases Nat.lt_or_ge j a with hja | hja
  · by_cases hj1 : j + 1 < a
    · exact
        (pairOk_congr j (hne _ (by omega)) (hne _ (by omega)) (hne _ (by omega))).2
          (hout j (by omega))
    · have hjeq : j + 1 = a := by omega
      have hpj := hout j (Or.inl hja)
      refine ⟨fun h2 => ?_, fun h0 => ?_⟩
      · rw [hne j (by omega)] at h2 ⊢
        have hsh := hpj.1 h2
        have hwa : (row.at a).width = 0 := by
          rw [← hjeq, hsh]; rfl
        have hhalf : row.halfPair a = false := by
          rw [halfPair_eq_false_iff]
          exact
            ⟨fun hc => absurd (hwa.symm.trans hc) (by decide), fun _ =>
              ⟨by omega, by
                rw [show a - 1 = j from by omega]; exact h2⟩⟩
        have hba : a < row.size := by
          rcases Nat.lt_or_ge a row.size with h | h
          · exact h
          · rw [at_of_size_le _ _ h] at hwa; exact absurd hwa (by decide)
        rw [hjeq, mendSpan_at_self row a n a (Nat.le_refl a) (by omega), Nat.sub_self]
        show (Row.mendAt row a).at a = _
        rw [mendAt_self_shadow row a hba hhalf hwa, show a - 1 = j from by omega]
      · rw [hne j (by omega)] at h0
        rw [hne (j - 1) (by omega)]
        exact hpj.2 h0
  · rcases Nat.lt_or_ge j (a + n) with hjn | hjn
    · obtain ⟨hhalf, hshadow⟩ := hsp j hja hjn
      have hhf := (halfPair_eq_false_iff _ j).mp hhalf
      refine ⟨fun h2 => ?_, hhf.2⟩
      have hw1 := hhf.1 h2
      by_cases hin : j + 1 < a + n
      · have := (hsp (j + 1) (by omega) hin).2 hw1
        rw [Nat.add_sub_cancel] at this
        exact this.2
      · have hjl : j = a + n - 1 := by omega
        have hkeep : (Row.mendSpan row a n).at j = row.at j := by
          rw [mendSpan_at_self row a n j hja hjn] at h2 ⊢
          rw [mendAt_self_of_two _ _ h2, mendSpan_ne row a (j - a) j (by omega)]
        rw [hkeep] at h2 ⊢
        rw [hne (j + 1) (by omega)]
        rw [hjl] at h2 ⊢
        rw [show a + n - 1 + 1 = a + n from by omega]
        exact hedge h2
    · by_cases hjr : a + n < j
      · exact
          (pairOk_congr j (hne _ (by omega)) (hne _ (by omega)) (hne _ (by omega))).2
            (hout j (by omega))
      · have hjeq : j = a + n := by omega
        have hpj := hout j (Or.inr hjn)
        refine ⟨fun h2 => ?_, fun h0 => ?_⟩
        · rw [hne j (by omega)] at h2 ⊢
          rw [hne (j + 1) (by omega)]
          exact hpj.1 h2
        · rw [hne j (by omega)] at h0
          obtain ⟨hj0, hb2⟩ := hpj.2 h0
          refine ⟨hj0, ?_⟩
          have hl : a ≤ j - 1 := by omega
          rw [mendSpan_at_self row a n (j - 1) hl (by omega)]
          have hcur : (Row.mendSpan row a (j - 1 - a)).at (j - 1) = row.at (j - 1) :=
            mendSpan_ne row a _ (j - 1) (by omega)
          have hnext : (Row.mendSpan row a (j - 1 - a)).at (j - 1 + 1) = row.at j := by
            rw [show j - 1 + 1 = j from by omega]
            exact mendSpan_ne row a _ j (by omega)
          have hwhole : (Row.mendSpan row a (j - 1 - a)).halfPair (j - 1) = false := by
            rw [halfPair_eq_false_iff, hcur, hnext]
            exact ⟨fun _ => h0, fun hz => absurd (hb2.symm.trans hz) (by decide)⟩
          rw [width_mendAt_of_whole _ _ _ hwhole, hcur]
          exact hb2

theorem mendNear_eq_mendSpan (row : Row) (x : Nat) : row.mendNear x = row.mendSpan (x - 1) 4 := by
  rw [mendSpan_succ, mendSpan_succ, mendSpan_succ, mendSpan_succ]
  simp only [Row.mendSpan, List.range_zero, List.foldl_nil, Nat.add_zero, Row.mendNear]

theorem getCell_mendRow_same (v : Vt) (y x : Nat) {x0 : Nat} (hy : y < v.grid.size) :
    (v.mendRow x0 y).getCell x y = ((v.getRow y).mendNear x0).at x := by
  rw [mendRow_eq]
  unfold Vt.getCell Vt.getRow Row.at
  dsimp only
  rw [getD_set_self _ _ _ _ hy]

theorem getCell_mendRow_other (v : Vt) (y y' x : Nat) {x0 : Nat} (h : y' ≠ y) :
    (v.mendRow x0 y).getCell x y' = v.getCell x y' := by
  rw [mendRow_eq]
  unfold Vt.getCell Vt.getRow
  dsimp only
  rw [getD_set_ne _ _ _ _ _ h]

theorem grid_size_putCell (u : Vt) (x y : Nat) (c : Cell) :
    (u.putCell x y c).grid.size = u.grid.size := by
  unfold Vt.putCell
  simp

theorem getRow_putCell_same (u : Vt) (x y : Nat) (c : Cell) (hy : y < u.grid.size) :
    (u.putCell x y c).getRow y = (u.getRow y).setIfInBounds x c := by
  rw [putCell_eq]
  unfold Vt.getRow
  dsimp only
  rw [getD_set_self _ _ _ _ hy]

theorem size_getRow_putCell (u : Vt) (x y : Nat) (c : Cell) (hy : y < u.grid.size) :
    ((u.putCell x y c).getRow y).size = (u.getRow y).size := by
  rw [getRow_putCell_same u x y c hy]
  simp

theorem getRow_putCell_self (u : Vt) (x y : Nat) (c : Cell) (hy : y < u.grid.size)
    (hx : x < (u.getRow y).size) : ((u.putCell x y c).getRow y).at x = c := by
  rw [getRow_putCell_same u x y c hy]
  unfold Row.at
  exact getD_set_self _ _ _ _ hx

theorem getCell_write_mendRow_narrow (u : Vt) (x y : Nat) (c : Cell) (hc : c.width = 1)
    (hy : y < u.grid.size) (hx : x < (u.getRow y).size) :
    ((u.putCell x y c).mendRow x y).getCell x y = c := by
  have hcell := getRow_putCell_self u x y c hy hx
  rw [getCell_mendRow_same _ _ _
      (by
        rw [grid_size_putCell]; exact hy)]
  rw [mend_keeps_narrow _ _
      (by
        rw [hcell]; exact hc)]
  exact hcell

theorem getCell_write_mendRow_wide (u : Vt) (x y : Nat) (cb : Cell) (h2 : cb.width = 2)
    (hy : y < u.grid.size) (hx : x + 1 < (u.getRow y).size) :
    (((u.putCell x y cb).putCell (x + 1) y (Cell.shadow cb)).mendRow x y).getCell x y = cb ∧
      (((u.putCell x y cb).putCell (x + 1) y (Cell.shadow cb)).mendRow x y).getCell (x + 1) y =
        Cell.shadow cb := by
  have hy' : y < (u.putCell x y cb).grid.size := by
    rw [grid_size_putCell]; exact hy
  have hrow' : ((u.putCell x y cb).getRow y).size = (u.getRow y).size :=
    size_getRow_putCell u x y cb hy
  have hshadow :=
    getRow_putCell_self (u.putCell x y cb) (x + 1) y (Cell.shadow cb) hy'
      (by
        rw [hrow']; exact hx)
  have hbase : (((u.putCell x y cb).putCell (x + 1) y (Cell.shadow cb)).getRow y).at x = cb := by
    rw [getRow_putCell_same _ (x + 1) y _ hy']
    unfold Row.at
    rw [getD_set_ne _ _ _ _ _ (by omega)]
    have := getRow_putCell_self u x y cb hy (by omega)
    unfold Row.at at this
    exact this
  have hkeep :=
    mend_keeps_wide (x0 := x) (((u.putCell x y cb).putCell (x + 1) y (Cell.shadow cb)).getRow y) x
      (by
        rw [hbase]; exact h2)
      (by rw [hbase, hshadow])
  have hgs : y < ((u.putCell x y cb).putCell (x + 1) y (Cell.shadow cb)).grid.size := by
    rw [grid_size_putCell]; exact hy'
  rw [getCell_mendRow_same _ _ _ hgs, getCell_mendRow_same _ _ _ hgs]
  exact
    ⟨by
      rw [hkeep.1]; exact hbase, by
      rw [hkeep.2]; exact hshadow⟩

theorem size_getRow_putCell_any (u : Vt) (x y : Nat) (c : Cell) (hy : y < u.grid.size) (y' : Nat) :
    ((u.putCell x y c).getRow y').size = (u.getRow y').size := by
  by_cases h : y' = y
  · subst h; exact size_getRow_putCell _ _ _ _ hy
  · rw [putCell_eq]
    unfold Vt.getRow
    dsimp only
    rw [getD_set_ne _ _ _ _ _ h]

attribute [ext] Cell

theorem grid_size_mendRow (u : Vt) (y : Nat) {x0 : Nat} :
    (u.mendRow x0 y).grid.size = u.grid.size := by
  unfold Vt.mendRow
  simp

theorem size_getRow_mendRow (u : Vt) (y : Nat) {x0 : Nat} (hy : y < u.grid.size) (y' : Nat) :
    ((u.mendRow x0 y).getRow y').size = (u.getRow y').size := by
  by_cases h : y' = y
  · subst h
    rw [mendRow_eq]
    unfold Vt.getRow
    dsimp only
    rw [getD_set_self _ _ _ _ hy, size_mendNear]
  · rw [mendRow_eq]
    unfold Vt.getRow
    dsimp only
    rw [getD_set_ne _ _ _ _ _ h]

theorem write_shape (u : Vt) (x y : Nat) (c : Cell) (n : Nat) {x0 : Nat} (hy : y < u.grid.size) :
    (((u.putCell x y c).mendRow x0 y).printAdvance n).cols = u.cols ∧
      (((u.putCell x y c).mendRow x0 y).printAdvance n).grid.size = u.grid.size ∧
      ∀ y',
        ((((u.putCell x y c).mendRow x0 y).printAdvance n).getRow y').size =
          (u.getRow y').size := by
  have hgs : y < (u.putCell x y c).grid.size := by
    rw [grid_size_putCell]; exact hy
  refine ⟨?_, ?_, ?_⟩
  · rw [frame_printAdvance, frame_mendRow, frame_putCell]
  · rw [frame_printAdvance, grid_size_mendRow, grid_size_putCell]
  · intro y'
    rw [show
        (((u.putCell x y c).mendRow x0 y).printAdvance n).getRow y' =
          ((u.putCell x y c).mendRow x0 y).getRow y'
        from by
        unfold Vt.getRow
        rw [frame_printAdvance]]
    rw [size_getRow_mendRow _ y hgs y', size_getRow_putCell_any u x y c hy y']

theorem write_shape2 (u : Vt) (x y : Nat) (c1 c2 : Cell) (n : Nat) (hy : y < u.grid.size) :
    ((((u.putCell x y c1).putCell (x + 1) y c2).mendRow x y).printAdvance n).cols = u.cols ∧
      ((((u.putCell x y c1).putCell (x + 1) y c2).mendRow x y).printAdvance n).grid.size =
        u.grid.size ∧
      ∀ y',
        (((((u.putCell x y c1).putCell (x + 1) y c2).mendRow x y).printAdvance n).getRow y').size =
          (u.getRow y').size := by
  have h1 : y < (u.putCell x y c1).grid.size := by
    rw [grid_size_putCell]; exact hy
  obtain ⟨hc, hg, hr⟩ := write_shape (x0 := x) (u.putCell x y c1) (x + 1) y c2 n h1
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, frame_putCell]
  · rw [hg, grid_size_putCell]
  · intro y'
    rw [hr y', size_getRow_putCell_any u x y c1 hy y']

theorem shadow_congr {a b : Cell} (h : a.pen = b.pen) : Cell.shadow a = Cell.shadow b := by
  unfold Cell.shadow
  rw [h]

theorem at_putCell_ne (u : Vt) (x y : Nat) (c : Cell) (x' : Nat) (hne : x' ≠ x)
    (hy : y < u.grid.size) : ((u.putCell x y c).getRow y).at x' = (u.getRow y).at x' := by
  rw [getRow_putCell_same u x y c hy]
  unfold Row.at
  exact getD_set_ne _ _ _ _ _ hne

theorem getCell_write_mendRow_other (u : Vt) (x y : Nat) (c : Cell) (x' y' : Nat) {x0 : Nat}
    (h : y' ≠ y) : ((u.putCell x y c).mendRow x0 y).getCell x' y' = u.getCell x' y' := by
  rw [getCell_mendRow_other _ _ _ _ h, putCell_eq]
  unfold Vt.getCell Vt.getRow
  dsimp only
  exact congrArg (fun r => Array.getD r x' default) (getD_set_ne _ _ _ _ _ h)

theorem getCell_printAdvance (v : Vt) (n x y : Nat) :
    (v.printAdvance n).getCell x y = v.getCell x y := by
  unfold Vt.getCell Vt.getRow
  rw [frame_printAdvance]

theorem grid_clearPending (u : Vt) : u.clearPending.grid = u.grid := by rw [frame_clearPending]

theorem getCell_clearPending (u : Vt) (x y : Nat) : u.clearPending.getCell x y = u.getCell x y := by
  unfold Vt.getCell Vt.getRow
  rw [frame_clearPending]

theorem getCell_write_off (u : Vt) (x y : Nat) (c : Cell) (n : Nat) (x' y' : Nat) (hne : y' ≠ y) :
    ((((u.putCell x y c).mendRow x y).printAdvance n).getCell x' y') = u.getCell x' y' := by
  rw [getCell_printAdvance]
  exact getCell_write_mendRow_other u x y c x' y' hne

theorem getCell_write2_off (u : Vt) (x y : Nat) (c1 c2 : Cell) (n : Nat) (x' y' : Nat)
    (hne : y' ≠ y) :
    (((((u.putCell x y c1).putCell (x + 1) y c2).mendRow x y).printAdvance n).getCell x' y') =
      u.getCell x' y' := by
  rw [getCell_printAdvance, getCell_write_mendRow_other (u.putCell x y c1) (x + 1) y c2 x' y' hne,
    putCell_eq]
  unfold Vt.getCell Vt.getRow
  dsimp only
  exact congrArg (fun r => Array.getD r x' default) (getD_set_ne _ _ _ _ _ hne)

theorem getCell_mark_off (u : Vt) (x y : Nat) (c : Cell) (x' y' : Nat) (hne : y' ≠ y) :
    (((u.putCell x y c).mendRow x y).getCell x' y') = u.getCell x' y' :=
  getCell_write_mendRow_other u x y c x' y' hne

theorem charWidth_decGraphic (c : Char) : charWidth (Ref.decGraphic c) = charWidth c := by
  unfold Ref.decGraphic
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | (subst_vars; decide +kernel)

theorem decGraphic_ok (c : Char) (h : Render.Printable c) :
    Render.Printable (Ref.decGraphic c) := by
  unfold Ref.decGraphic
  repeat' split
  all_goals
    first
    | decide
    | (subst_vars; decide)
    | exact h

theorem decGraphic_high (c : Char) (h : 0x7F ≤ c.toNat) : Ref.decGraphic c = c := by
  unfold Ref.decGraphic
  repeat' split
  all_goals
    first
    | rfl
    | (subst_vars; revert h; decide)

theorem repeatable_iff (c : Char) :
    Vt.repeatable c = true ↔ Render.Printable c ∧ charWidth c ≠ 0 := by
  unfold Vt.repeatable
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]

theorem repeatable_print (v : Vt) (ch : Char) (hw : charWidth (v.printChar ch) ≠ 0) :
    Vt.repeatable (printableChar ch) = true := by
  rw [repeatable_iff]
  unfold Vt.printChar at hw
  by_cases hp : Render.Printable ch
  · have e : printableChar ch = ch := by
      unfold printableChar Render.scrub
      rw [ite_eq_left hp]
    rw [e]
    refine ⟨hp, ?_⟩
    split at hw
    · have e' : printableChar (Ref.decGraphic ch) = Ref.decGraphic ch := by
        unfold printableChar Render.scrub
        rw [ite_eq_left (decGraphic_ok ch hp)]
      rwa [e', charWidth_decGraphic] at hw
    · rwa [e] at hw
  · have e : printableChar ch = '\uFFFD' := by
      unfold printableChar Render.scrub
      rw [ite_eq_right hp]
    rw [e]
    refine ⟨by decide, ?_⟩
    unfold charWidth
    decide +kernel

theorem print_narrow_eq {v : Vt} {ch : Char} (hpc : v.printChar ch = ch) (hw : charWidth ch = 1)
    (hins : v.modes.insert = false) (harm : v.cursor.armed = false) :
    v.print ch =
      {
        Vt.unpadAbove
          (((v.clearPending.putCell v.cursor.x v.cursor.y
                    { base := ch, marks := [], width := 1, pen := v.pen }).mendRow
                v.cursor.x v.cursor.y).printAdvance
            1)
          v.cursor.y with
        last := some (printableChar ch) } := by
  have hj : v.joinsFlag ch = false := joinsFlag_of_regional (regional_of_width (by omega))
  unfold Vt.print
  simp only [hpc, hw]
  rw [ite_eq_right (by simp [hj])]
  have h1 : v.printWrap = v.clearPending := by
    unfold Vt.printWrap; rw [ite_eq_right (by simp [harm])]
  have h2 : ∀ (w : Vt), w.printWideWrap 1 = w := by
    intro w; unfold Vt.printWideWrap; rw [ite_eq_right (by simp)]
  have h3 : ∀ (w : Vt), w.modes.insert = false → w.printShift 1 = w := by
    intro w hw'; unfold Vt.printShift; rw [ite_eq_right (by simp [hw'])]
  have h4 :
    ∀ (w : Vt) (c : Char),
      w.printPut c 1 =
        (w.putCell w.cursor.x w.cursor.y
              { base := c, marks := [], width := 1, pen := w.pen }).mendRow
          w.cursor.x w.cursor.y := by
    intro w c
    unfold Vt.printPut
    dsimp only
    rw [ite_eq_right (by simp), ite_eq_right (by decide)]
  rw [h1, h2,
    h3 _
      (by
        rw [frame_clearPending]; exact hins),
    h4,
    ite_eq_left
      (repeatable_print v ch
        (by
          rw [hpc, hw]; decide))]
  rw [cursorY_printAdvance]
  rfl

theorem print_wide_eq {v : Vt} {ch : Char} (hpc : v.printChar ch = ch) (hw : charWidth ch = 2)
    (hins : v.modes.insert = false) (harm : v.cursor.armed = false) (hfit : v.cursor.x + 1 < v.cols)
    (hj : v.joinsFlag ch = false) :
    v.print ch =
      {
        Vt.unpadAbove
          ((((v.clearPending.putCell v.cursor.x v.cursor.y
                        { base := ch, marks := [], width := 2, pen := v.pen }).putCell
                    (v.cursor.x + 1) v.cursor.y
                    (Cell.shadow { base := ch, marks := [], width := 2, pen := v.pen })).mendRow
                v.cursor.x v.cursor.y).printAdvance
            2)
          v.cursor.y with
        last := some (printableChar ch) } := by
  unfold Vt.print
  simp only [hpc, hw]
  rw [ite_eq_right (by simp [hj])]
  have hcp :
    v.clearPending =
      { v with
        cursor :=
          { v.cursor with
            pending := false, armed := false } } := by
    rfl
  have h1 : v.printWrap = v.clearPending := by
    unfold Vt.printWrap; rw [ite_eq_right (by simp [harm])]
  have h2 : v.clearPending.printWideWrap 2 = v.clearPending := by
    unfold Vt.printWideWrap
    rw [ite_eq_right
        (by
          with_reducible
            first
            | (simp [hcp]; done)
            | (simp [hcp]; omega))]
  have h3 : ∀ (w : Vt), w.modes.insert = false → w.printShift 2 = w := by
    intro w hw'; unfold Vt.printShift; rw [ite_eq_right (by simp [hw'])]
  have h4 :
    ∀ (w : Vt) (c : Char),
      w.cursor.x + 1 < w.cols →
        w.printPut c 2 =
          ((w.putCell w.cursor.x w.cursor.y
                    { base := c, marks := [], width := 2, pen := w.pen }).putCell
                (w.cursor.x + 1) w.cursor.y
                (Cell.shadow { base := c, marks := [], width := 2, pen := w.pen })).mendRow
            w.cursor.x w.cursor.y := by
    intro w c hf
    unfold Vt.printPut
    dsimp only
    rw [ite_eq_right
        (by
          with_reducible
            first
            | (simp; done)
            | (simp; omega)),
      ite_eq_left (by decide)]
    rfl
  rw [h1, h2,
    h3 _
      (by
        rw [frame_clearPending]; exact hins),
    h4 _ ch
      (by
        with_reducible
          first
          | (simp [hcp]; done)
          | (simp [hcp]; omega)),
    ite_eq_left
      (repeatable_print v ch
        (by
          rw [hpc, hw]; decide))]
  rw [cursorY_printAdvance]
  rfl

theorem print_mark_eq {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = false) (hnw : (v.getCell (v.cursor.x - 1) v.cursor.y).width ≠ 0)
    (hcap : (v.getCell (v.cursor.x - 1) v.cursor.y).marks.length < 8) :
    v.print m =
      {
        (v.putCell (v.cursor.x - 1) v.cursor.y
              { v.getCell (v.cursor.x - 1) v.cursor.y with
                marks := (v.getCell (v.cursor.x - 1) v.cursor.y).marks ++ [m] }).mendRow
          (v.cursor.x - 1)
          v.cursor.y with
        last := if isFormatter m.toNat then none else v.last
        ends := v.markEnds (v.cursor.x - 1) } := by
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left (by rcases hw with h | h <;> simp [h]),
    ite_eq_right (show ¬(v.widens m = true) by simp [hwd])]
  unfold Vt.printMark Vt.markCol
  simp only [hpend, ite_false, Bool.false_eq_true]
  rw [ite_eq_right
      (show ¬(((v.getCell (v.cursor.x - 1) v.cursor.y).width == 0 && v.cursor.x - 1 != 0) = true)
        from by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact fun h => hnw h.1)]
  rw [ite_eq_right (show ¬((v.getCell (v.cursor.x - 1) v.cursor.y).marks.length ≥ 8) from by omega)]
  split <;> rfl

theorem print_mark_pending_eq {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = true) (hnw : (v.getCell v.cursor.x v.cursor.y).width ≠ 0)
    (hcap : (v.getCell v.cursor.x v.cursor.y).marks.length < 8) :
    v.print m =
      {
        (v.putCell v.cursor.x v.cursor.y
              { v.getCell v.cursor.x v.cursor.y with
                marks := (v.getCell v.cursor.x v.cursor.y).marks ++ [m] }).mendRow
          v.cursor.x v.cursor.y with
        last := if isFormatter m.toNat then none else v.last
        ends := v.markEnds v.cursor.x } := by
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left (by rcases hw with h | h <;> simp [h]),
    ite_eq_right (show ¬(v.widens m = true) by simp [hwd])]
  unfold Vt.printMark Vt.markCol
  simp only [hpend, ite_true]
  rw [ite_eq_right
      (show ¬(((v.getCell v.cursor.x v.cursor.y).width == 0 && v.cursor.x != 0) = true) from by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact fun h => hnw h.1)]
  rw [ite_eq_right (show ¬((v.getCell v.cursor.x v.cursor.y).marks.length ≥ 8) from by omega)]
  split <;> rfl

theorem print_mark_shadow_eq {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = false) (hsh : (v.getCell (v.cursor.x - 1) v.cursor.y).width = 0)
    (hne : v.cursor.x - 1 ≠ 0)
    (hcap : (v.getCell (v.cursor.x - 1 - 1) v.cursor.y).marks.length < 8) :
    v.print m =
      {
        (v.putCell (v.cursor.x - 1 - 1) v.cursor.y
              { v.getCell (v.cursor.x - 1 - 1) v.cursor.y with
                marks := (v.getCell (v.cursor.x - 1 - 1) v.cursor.y).marks ++ [m] }).mendRow
          (v.cursor.x - 1 - 1)
          v.cursor.y with
        last := if isFormatter m.toNat then none else v.last
        ends := v.markEnds (v.cursor.x - 1 - 1) } := by
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left (by rcases hw with h | h <;> simp [h]),
    ite_eq_right (show ¬(v.widens m = true) by simp [hwd])]
  unfold Vt.printMark Vt.markCol
  simp only [hpend, ite_false, Bool.false_eq_true]
  rw [ite_eq_left
      (show ((v.getCell (v.cursor.x - 1) v.cursor.y).width == 0 && v.cursor.x - 1 != 0) = true from
        by
        rw [hsh]
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨rfl, hne⟩)]
  rw [ite_eq_right
      (show ¬((v.getCell (v.cursor.x - 1 - 1) v.cursor.y).marks.length ≥ 8) from by omega)]
  split <;> rfl

theorem print_mark_pending_shadow_eq {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = true) (hsh : (v.getCell v.cursor.x v.cursor.y).width = 0)
    (hne : v.cursor.x ≠ 0) (hcap : (v.getCell (v.cursor.x - 1) v.cursor.y).marks.length < 8) :
    v.print m =
      {
        (v.putCell (v.cursor.x - 1) v.cursor.y
              { v.getCell (v.cursor.x - 1) v.cursor.y with
                marks := (v.getCell (v.cursor.x - 1) v.cursor.y).marks ++ [m] }).mendRow
          (v.cursor.x - 1)
          v.cursor.y with
        last := if isFormatter m.toNat then none else v.last
        ends := v.markEnds (v.cursor.x - 1) } := by
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left (by rcases hw with h | h <;> simp [h]),
    ite_eq_right (show ¬(v.widens m = true) by simp [hwd])]
  unfold Vt.printMark Vt.markCol
  simp only [hpend, ite_true]
  rw [ite_eq_left
      (show ((v.getCell v.cursor.x v.cursor.y).width == 0 && v.cursor.x != 0) = true from by
        rw [hsh]
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨rfl, hne⟩)]
  rw [ite_eq_right (show ¬((v.getCell (v.cursor.x - 1) v.cursor.y).marks.length ≥ 8) from by omega)]
  split <;> rfl

def Emittable (c : Char) : Prop := Render.Printable c

theorem printableChar_emittable (c : Char) : Emittable (printableChar c) := by
  unfold Emittable printableChar Render.scrub
  split
  · assumption
  · decide

theorem emittable_space : Emittable ' ' := by
  unfold Emittable; decide

theorem charWidth_low (c : Char) (h : c.toNat < 0x0300) : charWidth c = 1 := by
  unfold charWidth Ref.width
  simp only [h, ↓reduceIte]

def MarksOk (base : Char) : List Char → Prop
  | [] => True
  | m :: rest =>
    Emittable m ∧
      (charWidth m = 0 ∨ Ref.regional base = true ∧ Ref.regional m = true) ∧
      ∀ m' ∈ rest, charWidth m' = 0 ∧ Emittable m'

structure CellOk (c : Cell) : Prop where
  base : Emittable c.base
  width : c.width ≠ 0 → Ref.glyphWidth c.base c.marks = c.width
  marksLe : c.marks.length ≤ 8
  marks : MarksOk c.base c.marks

theorem marksOk_of_all {b : Char} :
    ∀ {ms : List Char}, (∀ m ∈ ms, charWidth m = 0 ∧ Emittable m) → MarksOk b ms
  | [], _ => trivial
  | m :: _, h =>
    ⟨(h m List.mem_cons_self).2, .inl (h m List.mem_cons_self).1, fun m' hm' =>
      h m' (List.mem_cons_of_mem _ hm')⟩

theorem MarksOk.emittable {b : Char} : ∀ {ms : List Char}, MarksOk b ms → ∀ m ∈ ms, Emittable m
  | [], _, _, hm => nomatch hm
  | _ :: _, h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact (h.2.2 m hm).2

theorem MarksOk.tail {b m : Char} {rest : List Char} (h : MarksOk b (m :: rest)) :
    ∀ m' ∈ rest, charWidth m' = 0 ∧ Emittable m' := h.2.2

theorem MarksOk.append {b m : Char} :
    ∀ {ms : List Char}, MarksOk b ms → charWidth m = 0 → Emittable m → MarksOk b (ms ++ [m])
  | [], _, hw, he => ⟨he, .inl hw, fun _ hm => nomatch hm⟩
  | _ :: _, h, hw, he =>
    ⟨h.1, h.2.1, fun m' hm' => by
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact h.2.2 m' hm'
      · rw [List.mem_singleton.1 hm']; exact ⟨hw, he⟩⟩

theorem marksOk_nil (b : Char) : MarksOk b [] := trivial

theorem cellOk_erased (p : Pen) : CellOk (Cell.erased p) :=
  ⟨emittable_space, fun _ => rfl, Nat.zero_le _, trivial⟩

theorem cellOk_shadow (c : Cell) : CellOk (Cell.shadow c) :=
  ⟨emittable_space, fun h => absurd rfl h, Nat.zero_le _, trivial⟩

theorem cellOk_default : CellOk (default : Cell) :=
  ⟨emittable_space, fun _ => rfl, Nat.zero_le _, trivial⟩

theorem glyphWidth_nil (b : Char) : Ref.glyphWidth b [] = Ref.width b := by
  unfold Ref.glyphWidth
  exact ite_eq_right (fun h => nomatch h.2)

theorem glyphWidth_append_ne {b m : Char} {ms : List Char} (h : m ≠ '\uFE0F') :
    Ref.glyphWidth b (ms ++ [m]) = Ref.glyphWidth b ms := by
  have hm : '\uFE0F' ∈ ms ++ [m] ↔ '\uFE0F' ∈ ms := by
    rw [List.mem_append, List.mem_singleton]
    exact ⟨fun h' => h'.resolve_right (fun e => h e.symm), Or.inl⟩
  unfold Ref.glyphWidth
  by_cases hv : Ref.width b = 1 ∧ '\uFE0F' ∈ ms
  · rw [ite_eq_left hv, ite_eq_left ⟨hv.1, hm.2 hv.2⟩]
  · rw [ite_eq_right hv, ite_eq_right (fun h' => hv ⟨h'.1, hm.1 h'.2⟩)]

theorem glyphWidth_le (b : Char) (ms : List Char) : Ref.glyphWidth b ms ≤ 2 := by
  unfold Ref.glyphWidth Ref.width
  repeat' split
  all_goals omega

theorem marked_ok {c : Cell} {ch : Char} (hc : CellOk c) (hpc : Emittable ch)
    (hw : charWidth ch = 0 ∨ (Ref.regional ch = true ∧ Ref.regional c.base = true ∧ c.marks = []))
    (hwd : ¬(c.marks.length < 8 ∧ c.width = 1 ∧ Ref.glyphWidth c.base (c.marks ++ [ch]) = 2))
    (hcap : c.marks.length < 8) :
    MarksOk c.base (c.marks ++ [ch]) ∧
      (c.width ≠ 0 → Ref.glyphWidth c.base (c.marks ++ [ch]) = c.width) := by
  refine ⟨?_, fun h0 => ?_⟩
  · rcases hw with hw | ⟨hr, hb, hn⟩
    · exact MarksOk.append hc.marks hw hpc
    · rw [hn]
      exact ⟨hpc, .inr ⟨hb, hr⟩, fun _ hm => nomatch hm⟩
  · have hg := hc.width h0
    by_cases hv : ch = '\uFE0F'
    · subst hv
      have hin : '\uFE0F' ∈ c.marks ++ ['\uFE0F'] := List.mem_append_right _ (List.mem_cons_self)
      by_cases h1 : Ref.width c.base = 1
      · by_cases hm : '\uFE0F' ∈ c.marks
        · unfold Ref.glyphWidth at hg ⊢
          rw [ite_eq_left ⟨h1, hm⟩] at hg
          rw [ite_eq_left ⟨h1, hin⟩]
          exact hg
        · have h2 : Ref.glyphWidth c.base (c.marks ++ ['\uFE0F']) = 2 := by
            unfold Ref.glyphWidth
            exact ite_eq_left ⟨h1, hin⟩
          unfold Ref.glyphWidth at hg
          rw [ite_eq_right (fun h => hm h.2), h1] at hg
          exact absurd ⟨hcap, hg.symm, h2⟩ hwd
      · unfold Ref.glyphWidth at hg ⊢
        rw [ite_eq_right (fun h => h1 h.1)] at hg
        rw [ite_eq_right (fun h => h1 h.1)]
        exact hg
    · rw [glyphWidth_append_ne hv]
      exact hg

structure RowOk (cols : Nat) (row : Row) : Prop where
  size : row.size = cols
  cells : ∀ x, CellOk (row.at x)
  pairs : ∀ x, PairOk row x

theorem pairOk_of_width_one {row : Row} (h : ∀ x, (row.at x).width = 1) (x : Nat) : PairOk row x :=
  ⟨fun h2 => absurd ((h x).symm.trans h2) (by decide), fun h0 =>
    absurd ((h x).symm.trans h0) (by decide)⟩

theorem at_blankRow (cols : Nat) (p : Pen) (x : Nat) :
    (blankRow cols p).at x = if x < cols then Cell.erased p else default := by
  unfold Row.at blankRow
  by_cases h : x < cols
  · rw [ite_eq_left h]
    simp [Array.getD, h]
  · rw [ite_eq_right h]
    simp [Array.getD, h]

theorem rowOk_blankRow (cols : Nat) (p : Pen) : RowOk cols (blankRow cols p) := by
  refine ⟨by simp [blankRow], fun x => ?_, pairOk_of_width_one (fun x => ?_)⟩
  · rw [at_blankRow]
    split
    · exact cellOk_erased p
    · exact cellOk_default
  · rw [at_blankRow]
    split <;> rfl

def GridOk (cols rows : Nat) (g : Array Row) : Prop :=
  g.size = rows ∧ ∀ y, RowOk cols (g.getD y (blankRow cols {}))

structure Renderable (v : Vt) : Prop where
  main : GridOk v.cols v.rows v.grid
  alt : ∀ g s, v.altGrid = some (g, s) → GridOk v.cols v.rows g
  kept : v.altGrid = none → GridOk v.cols v.rows v.altKept
  keptEmpty : ∀ g s, v.altGrid = some (g, s) → v.altKept = #[]

theorem gridOk_replicate (cols rows : Nat) (p : Pen) :
    GridOk cols rows (Array.replicate rows (blankRow cols p)) := by
  refine ⟨by simp, fun y => ?_⟩
  by_cases h : y < rows
  · rw [show (Array.replicate rows (blankRow cols p)).getD y (blankRow cols {}) = blankRow cols p
        from by simp [Array.getD, h]]
    exact rowOk_blankRow cols p
  · rw [show (Array.replicate rows (blankRow cols p)).getD y (blankRow cols {}) = blankRow cols {}
        from by simp [Array.getD, h]]
    exact rowOk_blankRow cols {}

theorem renderable_init (cols rows : Nat) : Renderable (Vt.init cols rows) :=
  ⟨gridOk_replicate _ _ _, fun _ _ h => (nomatch h), fun _ => gridOk_replicate _ _ _, fun _ _ h =>
    (nomatch h)⟩

theorem ring_mem_toList {r : Ring} {x : Row} : x ∈ r.toList ↔ x ∈ r.data.toList := by
  unfold Ring.toList
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    rw [← List.take_append_drop r.start r.data.toList] at h
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h

theorem isMark_of {m : Char} (hw : charWidth m = 0) (he : Emittable m) : Ref.isMark m = true := by
  have hw' : Ref.width m = 0 := hw
  have he' : Render.Printable m := he
  simp [Ref.isMark, hw', he']

theorem isMark_spec {m : Char} (h : Ref.isMark m = true) : charWidth m = 0 ∧ Emittable m := by
  unfold Ref.isMark at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.2, h.1⟩

theorem emittable_regional {c : Char} (h : Ref.regional c = true) : Emittable c := by
  have hr : 0x1F1E6 ≤ c.toNat ∧ c.toNat ≤ 0x1F1FF := by
    unfold Ref.regional at h
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  show 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)
  omega

theorem marksOk_keptMarks (b : Char) (ms : List Char) : MarksOk b (Ref.keptMarks b ms) := by
  cases ms with
  | nil => trivial
  | cons m rest =>
    rw [Ref.keptMarks]
    split
    · rename_i hr
      simp only [Bool.and_eq_true] at hr
      show MarksOk b (m :: (rest.filter Ref.isMark).take 7)
      exact
        ⟨emittable_regional hr.2, .inr hr, fun m' hm' =>
          isMark_spec (List.mem_filter.1 (List.mem_of_mem_take hm')).2⟩
    · exact
        marksOk_of_all fun m' hm' => isMark_spec (List.mem_filter.1 (List.mem_of_mem_take hm')).2

theorem filter_isMark_of {ms : List Char} (h : ∀ m ∈ ms, charWidth m = 0 ∧ Emittable m) :
    ms.filter Ref.isMark = ms := List.filter_eq_self.2 fun m hm => isMark_of (h m hm).1 (h m hm).2

theorem keptMarks_of_marksOk {b : Char} {ms : List Char} (h : MarksOk b ms) (hl : ms.length ≤ 8) :
    Ref.keptMarks b ms = ms := by
  cases ms with
  | nil => rfl
  | cons m rest =>
    rw [Ref.keptMarks]
    by_cases hr : (Ref.regional b && Ref.regional m) = true
    · rw [ite_eq_left hr, filter_isMark_of h.2.2]
      exact List.take_of_length_le hl
    · have hw : charWidth m = 0 := by
        rcases h.2.1 with hw | ⟨h1, h2⟩
        · exact hw
        · exact absurd (by simp [h1, h2]) hr
      rw [ite_eq_right hr, filter_isMark_of (fun m' hm' => ?_)]
      · exact List.take_of_length_le hl
      · rcases List.mem_cons.1 hm' with rfl | hm'
        · exact ⟨hw, h.1⟩
        · exact h.2.2 m' hm'

theorem glyphOf_of_cellOk {c : Cell} (hc : CellOk c) (h0 : c.width ≠ 0) : Ref.glyphOf c = c := by
  have hw : Ref.glyphWidth c.base c.marks = c.width := hc.width h0
  have hk : Ref.keptMarks c.base c.marks = c.marks := keptMarks_of_marksOk hc.marks hc.marksLe
  have hpr : Render.Printable c.base := hc.base
  have hw' : Ref.width c.base ≠ 0 := by
    intro hz
    have h00 : Ref.glyphWidth c.base c.marks = 0 := by
      unfold Ref.glyphWidth
      rw [ite_eq_right (fun h => absurd (hz.symm.trans h.1) (by decide)), hz]
    exact h0 (hw.symm.trans h00)
  unfold Ref.glyphOf
  rw [ite_eq_left ⟨hpr, hw'⟩, hk, hw]

theorem laid_of_rowOk {cols : Nat} {row : Row} (h : RowOk cols row) : Ref.laid row = true := by
  unfold Ref.laid
  rw [List.all_eq_true]
  intro x _
  have hc : CellOk (row.getD x default) := h.cells x
  have hp : PairOk row x := h.pairs x
  dsimp only
  by_cases h0 : (row.getD x default).width = 0
  · rw [ite_eq_left h0]
    obtain ⟨hx0, h2⟩ := hp.2 h0
    have hs := (h.pairs (x - 1)).1 h2
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)] at hs
    have h2' : (row.getD (x - 1) default).width = 2 := h2
    have hs' : row.getD x default = Cell.shadow (row.getD (x - 1) default) := hs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hx0, not_false_eq_true, beq_iff_eq, h2',
      decide_eq_true_eq, true_and]
    rw [hs']
    rfl
  · rw [ite_eq_right h0]
    have hg : Ref.glyphOf (row.getD x default) = row.getD x default := glyphOf_of_cellOk hc h0
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, hg,
      true_and, beq_iff_eq]
    by_cases h2 : (row.getD x default).width = 2
    · right
      have hs : row.getD (x + 1) default = Cell.shadow (row.getD x default) := hp.1 h2
      have hw0 : (row.getD (x + 1) default).width = 0 := by
        rw [hs]; rfl
      refine ⟨Classical.byContradiction fun hlt => ?_, hw0⟩
      have hd : row.getD (x + 1) default = default := by simp [Array.getD, hlt]
      rw [hd] at hw0
      exact absurd hw0 (by decide)
    · exact .inl h2

theorem rowOk_of_mem {cols rows : Nat} {g : Array Row} (h : GridOk cols rows g) {x : Row}
    (hx : x ∈ g.toList) : RowOk cols x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hr := h.2 i
  have hi' : i < g.size := by simpa using hi
  simp only [Array.getD, hi', ↓reduceDIte] at hr
  simpa using hr

theorem all_laid_of_gridOk {cols rows : Nat} {g : Array Row} (h : GridOk cols rows g) :
    g.toList.all Ref.laid = true := by
  rw [List.all_eq_true]
  intro x hx
  exact laid_of_rowOk (rowOk_of_mem h hx)

theorem laid_at {row : Row} (h : Ref.laid row = true) {x : Nat} (hx : x < row.size) :
    if (row.at x).width = 0 then
      x ≠ 0 ∧ (row.at (x - 1)).width = 2 ∧ row.at x = Ref.shadowOf (row.at (x - 1))
    else
      row.at x = Ref.glyphOf (row.at x) ∧
        ((row.at x).width = 2 → x + 1 < row.size ∧ (row.at (x + 1)).width = 0) := by
  unfold Ref.laid at h
  have hc := List.all_eq_true.1 h x (List.mem_range.2 hx)
  dsimp only at hc
  by_cases h0 : (row.at x).width = 0
  · rw [ite_eq_left h0]
    rw [ite_eq_left (show (row.getD x default).width = 0 from h0)] at hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · rw [ite_eq_right h0]
    rw [ite_eq_right (show ¬(row.getD x default).width = 0 from h0)] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      decide_eq_true_eq] at hc
    exact ⟨hc.1, fun h2 => hc.2.resolve_left (· h2)⟩

theorem cellOk_glyphOf (c : Cell) : CellOk (Ref.glyphOf c) := by
  unfold Ref.glyphOf
  split
  · rename_i h
    exact ⟨h.1, fun _ => rfl, length_keptMarks _ _, marksOk_keptMarks _ _⟩
  · exact ⟨emittable_space, fun _ => rfl, Nat.zero_le _, marksOk_nil _⟩

theorem cellOk_of_laid {row : Row} (h : Ref.laid row = true) (x : Nat) : CellOk (row.at x) := by
  by_cases hx : x < row.size
  · have hl := laid_at h hx
    by_cases h0 : (row.at x).width = 0
    · rw [ite_eq_left h0] at hl
      rw [hl.2.2]
      exact cellOk_shadow (row.at (x - 1))
    · rw [ite_eq_right h0] at hl
      rw [hl.1]
      exact cellOk_glyphOf _
  · rw [at_of_size_le row x (by omega)]
    exact cellOk_default

theorem pairOk_of_size_le {row : Row} {x : Nat} (h : row.size ≤ x) : PairOk row x := by
  unfold PairOk
  rw [at_of_size_le row x h]
  exact ⟨fun h2 => absurd h2 (by decide), fun h0 => absurd h0 (by decide)⟩

theorem pairOk_of_laid {row : Row} (h : Ref.laid row = true) (x : Nat) : PairOk row x := by
  by_cases hx : x < row.size
  · have hl := laid_at h hx
    by_cases h0 : (row.at x).width = 0
    · rw [ite_eq_left h0] at hl
      exact ⟨fun h2 => absurd (h0.symm.trans h2) (by decide), fun _ => ⟨hl.1, hl.2.1⟩⟩
    · rw [ite_eq_right h0] at hl
      refine ⟨fun h2 => ?_, fun h0' => absurd h0' h0⟩
      obtain ⟨hlt, hw0⟩ := hl.2 h2
      have hn := laid_at h hlt
      rw [ite_eq_left hw0, Nat.add_sub_cancel] at hn
      exact hn.2.2
  · exact pairOk_of_size_le (by omega)

theorem rowOk_of_laid {cols : Nat} {row : Row} (h : Ref.laid row = true) (hs : row.size = cols) :
    RowOk cols row := ⟨hs, cellOk_of_laid h, pairOk_of_laid h⟩

theorem gridOk_of_laid {cols rows : Nat} {g : Array Row} (hs : g.size = rows)
    (hl : g.toList.all Ref.laid = true) (hw : ∀ r ∈ g.toList, r.size = cols) :
    GridOk cols rows g := by
  refine ⟨hs, fun y => ?_⟩
  by_cases hy : y < g.size
  · have hm := Array.getElem_mem_toList hy
    simp only [Array.getD, hy, ↓reduceDIte]
    exact rowOk_of_laid (List.all_eq_true.1 hl _ hm) (hw _ hm)
  · rw [show g.getD y (blankRow cols {}) = blankRow cols {} from by simp [Array.getD, hy]]
    exact rowOk_blankRow cols {}

theorem laidOut_of {v : Vt} (h : Renderable v) (hg : Good v)
    (hh : ∀ r ∈ v.sb.toList, Ref.laid r = true) (hj : v.endsJudged = true) : v.laidOut = true := by
  unfold Vt.laidOut
  have hsb : v.sb.data.toList.all Ref.laid = true :=
    List.all_eq_true.2 fun x hx => hh x (ring_mem_toList.2 hx)
  have halt :
    (match v.altGrid with
      | none => v.altKept.size == v.rows && v.altKept.toList.all Ref.laid
      | some (g, _) => g.size == v.rows && g.toList.all Ref.laid) =
      true := by
    cases hv : v.altGrid with
    | none =>
      have hk := h.kept hv
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hk.1, all_laid_of_gridOk hk⟩
    | some p =>
      obtain ⟨g, s⟩ := p
      have ha := h.alt g s hv
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨ha.1, all_laid_of_gridOk ha⟩
  have hle : v.sb.data.size ≤ sbCap := hg.sbLe
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨h.main.1, all_laid_of_gridOk h.main⟩, halt⟩, hsb⟩, hle⟩, hj⟩

theorem fit_of_laidOut {v : Vt} (h : v.laidOut = true) : v.fit = v.settleCursors := by
  simp [Vt.fit, h]

theorem sb_laid_of_laidOut {v : Vt} (h : v.laidOut = true) :
    ∀ r ∈ v.sb.toList, Ref.laid r = true := by
  unfold Vt.laidOut at h
  simp only [Bool.and_eq_true] at h
  have hsb : v.sb.data.toList.all Ref.laid = true := h.1.1.2
  intro r hr
  exact List.all_eq_true.1 hsb r (ring_mem_toList.1 hr)

theorem fit_of_renderable {v : Vt} (h : Renderable v) (hg : Good v)
    (hh : ∀ r ∈ v.sb.toList, Ref.laid r = true) (hj : v.endsJudged = true) : v.fit = v :=
  (fit_of_laidOut (laidOut_of h hg hh hj)).trans
    (settleCursors_eq_self hg.armHeld hg.savArmHeld hg.altArmHeld hg.keptArmHeld)

theorem decodedRenderable_iff {cols : Nat} {grid : Array Row} {tabs : Array Bool}
    {altGrid : Option (Array Row × Saved)} {altKept : Array Row} :
    Vt.decodedRenderable cols grid tabs altGrid altKept = true ↔
      (∀ r ∈ grid.toList, r.size = cols) ∧
        tabs.size = cols ∧
        (∀ g s, altGrid = some (g, s) → ∀ r ∈ g.toList, r.size = cols) ∧
        (altGrid = none → ∀ r ∈ altKept.toList, r.size = cols) ∧
        ∀ g s, altGrid = some (g, s) → altKept = #[] := by
  unfold Vt.decodedRenderable Vt.decodedWide
  cases altGrid with
  | none =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    simp [and_assoc]
  | some x =>
    obtain ⟨g₀, s₀⟩ := x
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.some.injEq, Prod.mk.injEq,
      Array.isEmpty_iff, reduceCtorEq, false_implies, true_and]
    constructor
    · rintro ⟨⟨hg, ht⟩, ha, hk⟩
      refine ⟨hg, ht, ?_, ?_⟩
      · rintro g s ⟨rfl, rfl⟩
        exact ha
      · rintro g s ⟨rfl, rfl⟩
        exact hk
    · rintro ⟨hg, ht, ha, hk⟩
      exact ⟨⟨hg, ht⟩, ha g₀ s₀ ⟨rfl, rfl⟩, hk g₀ s₀ ⟨rfl, rfl⟩⟩

theorem renderable_of_laidOut {v : Vt} (hl : v.laidOut = true)
    (hw : Vt.decodedRenderable v.cols v.grid v.tabs v.altGrid v.altKept = true) :
    Renderable v ∧ TabsOk v := by
  obtain ⟨hg, ht, ha, hk, he⟩ := decodedRenderable_iff.mp hw
  unfold Vt.laidOut at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨hgs, hgl⟩, halt⟩, -⟩, -⟩, -⟩ := hl
  refine ⟨⟨gridOk_of_laid hgs hgl hg, fun g s e => ?_, fun e => ?_, he⟩, ht⟩
  · rw [e] at halt
    simp only [Bool.and_eq_true, beq_iff_eq] at halt
    exact gridOk_of_laid halt.1 halt.2 (ha g s e)
  · rw [e] at halt
    simp only [Bool.and_eq_true, beq_iff_eq] at halt
    exact gridOk_of_laid halt.1 halt.2 (hk e)

theorem ofDecoded_renderable {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    Renderable v := by
  obtain ⟨-, hv, hg, -⟩ := ofDecoded_eq_some h
  simp only [Bool.and_eq_true] at hg
  exact
    (renderable_of_laidOut
        (by
          rw [hv, laidOut_confine]; exact laidOut_fit _)
        hg.2).1

theorem ofDecoded_tabsOk {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    TabsOk v := by
  obtain ⟨-, -, hg, -⟩ := ofDecoded_eq_some h
  simp only [Bool.and_eq_true] at hg
  exact (decodedRenderable_iff.mp hg.2).2.1

theorem ofDecoded_narrow {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    ∀ r ∈ v.sb.toList, r.size ≤ 1000 := by
  obtain ⟨-, -, hg, -⟩ := ofDecoded_eq_some h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := decodedOk_iff.mp hg.1
  exact fun r hr => hn r (Array.mem_toList_iff.1 (ring_mem_toList.1 hr))

theorem ofDecoded_of_good {v : Vt} (h : Good v) (hren : Renderable v) (htabs : TabsOk v)
    (hh : ∀ r ∈ v.sb.toList, Ref.laid r = true) (hn : ∀ r ∈ v.sb.toList, r.size ≤ 1000)
    (hj : v.endsJudged = true) :
    Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
        v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
        v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased =
      some v.quiesce := by
  have hl : v.last.filter Vt.repeatable = v.last := by
    cases e : v.last with
    | none => rfl
    | some c => exact Option.filter_some_pos (h.lastOk c e)
  have hd : Vt.dimsOk v.cols v.rows = true := by
    simp only [Vt.dimsOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.colsPos, h.colsLe⟩, h.rowsPos⟩, h.rowsLe⟩
  have hq :
    Vt.fit
        { v with
          pstate := .ground, u8need := 0, u8acc := 0 } =
      v.quiesce :=
    Eq.trans (fit_of_laidOut (laidOut_of hren h hh hj : v.laidOut = true))
      (settleCursors_eq_self h.armHeld h.savArmHeld h.altArmHeld h.keptArmHeld)
  unfold Vt.ofDecoded Vt.fitWithin
  simp only [hd, ↓reduceDIte]
  rw [hl, hq,
    confine_eq_self (v := v.quiesce) h.originIn h.armHeld h.savArmHeld h.altArmHeld h.keptArmHeld]
  rw [ite_eq_left
      (by
        simp only [Bool.and_eq_true]
        exact
          ⟨titled_iff.mpr h.titleOk,
            decodedOk_iff.mpr
              ⟨h.curX, h.curY, h.savX, h.savY, h.topLe, h.botLt, fun r hr =>
                hn r (ring_mem_toList.2 (Array.mem_toList_iff.2 hr)), h.originIn, h.pendX,
                h.savPendX, h.region, h.keptX, h.keptY, h.keptPendX, h.mouseOk, h.x10Ok, h.slotOk,
                fun g s e =>
                ⟨(h.altCur g s e).1, (h.altCur g s e).2, h.altPendX g s e, h.keptBlank g s e⟩⟩,
            decodedRenderable_iff.mpr
              ⟨fun r hr => (rowOk_of_mem hren.main hr).size, htabs, fun g s e r hr =>
                (rowOk_of_mem (hren.alt g s e) hr).size, fun e r hr =>
                (rowOk_of_mem (hren.kept e) hr).size, hren.keptEmpty⟩⟩)]

theorem ofDecoded_rows_mismatch {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (hne : grid.size ≠ rows)
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    v =
      (Vt.relayout
          { cols, rows, grid, cursor, pen, modes, top, bot, tabs, sb, altGrid, saved, title, g0Line,
            g1Line, shiftOut, bell, last := last.filter Vt.repeatable, slots, altKept, altSaved,
            pstate := .ground, u8need := 0, u8acc := 0, ends, stashEnds, keptEnds, pushed, taken,
            erased }).confine := by
  obtain ⟨-, rfl, -⟩ := ofDecoded_eq_some h
  have hno :
    Vt.laidOut
        { cols, rows, grid, cursor, pen, modes, top, bot, tabs, sb, altGrid, saved, title, g0Line,
          g1Line, shiftOut, bell, last := last.filter Vt.repeatable, slots, altKept, altSaved,
          pstate := .ground, u8need := 0, u8acc := 0, ends, stashEnds, keptEnds, pushed, taken,
          erased } ≠
      true := by
    unfold Vt.laidOut
    simp [hne]
  unfold Vt.fit
  simp only [hno, Bool.false_eq_true, reduceIte]

theorem renderable_of_kept {v w : Vt} (h : Renderable v) (hc : w.cols = v.cols)
    (hr : w.rows = v.rows) (ha : w.altGrid = v.altGrid) (hk : w.altKept = v.altKept)
    (hg : GridOk w.cols w.rows w.grid) : Renderable w := by
  refine ⟨hg, fun g s hs => ?_, fun hn => ?_, fun g s hs => ?_⟩
  · rw [hc, hr];
    exact
      h.alt g s
        (by
          rw [← ha]; exact hs)
  · rw [hc, hr, hk];
    exact
      h.kept
        (by
          rw [← ha]; exact hn)
  · rw [hk];
    exact
      h.keptEmpty g s
        (by
          rw [← ha]; exact hs)

theorem renderable_congr {v w : Vt} (h : Renderable v) (hg : w.grid = v.grid) (hc : w.cols = v.cols)
    (hr : w.rows = v.rows) (ha : w.altGrid = v.altGrid) (hk : w.altKept = v.altKept) :
    Renderable w := renderable_of_kept h hc hr ha hk
    (by
      rw [hg, hc, hr]; exact h.main)

theorem renderable_set_last {v : Vt} (h : Renderable v) (l : Option Char) :
    Renderable { v with last := l } := renderable_congr h rfl rfl rfl rfl rfl

theorem cells_set {row : Row} (i : Nat) (c : Cell) (hrow : ∀ x, CellOk (row.at x)) (hc : CellOk c) :
    ∀ x, CellOk (Row.at (row.setIfInBounds i c) x) := by
  intro x
  unfold Row.at
  unfold Row.at at hrow
  by_cases hx : x = i
  · subst hx
    by_cases hb : x < row.size
    · rw [getD_set_self _ _ _ _ hb]; exact hc
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
      exact hrow x
  · rw [getD_set_ne _ _ _ _ _ hx]; exact hrow x

theorem cells_foldl {β : Type} {f : Row → β → Row}
    (hf : ∀ (r : Row) (b : β), (∀ x, CellOk (r.at x)) → ∀ x, CellOk ((f r b).at x)) :
    ∀ (l : List β) (row : Row),
      (∀ x, CellOk (row.at x)) →
        ∀ x, CellOk ((l.foldl f row).at x) := invariant_foldl (fun r => ∀ x, CellOk (r.at x)) f hf

theorem cells_mendAt {row : Row} (i : Nat) (hrow : ∀ x, CellOk (row.at x)) :
    ∀ x, CellOk ((Row.mendAt row i).at x) := by
  unfold Row.mendAt
  repeat' split
  all_goals
    with_reducible
      first
      | exact cells_set _ _ hrow (cellOk_erased _)
      | exact cells_set _ _ hrow (cellOk_shadow _)
      | exact hrow

theorem rowOk_mendNear {cols : Nat} {row row' : Row} (x : Nat) (hrow : RowOk cols row)
    (hsize : row'.size = cols) (hcells : ∀ j, CellOk (row'.at j))
    (hsame : ∀ j, j ≠ x → j ≠ x + 1 → row'.at j = row.at j) : RowOk cols (row'.mendNear x) := by
  rw [mendNear_eq_mendSpan]
  refine
    ⟨by
      rw [size_mendSpan]; exact hsize, cells_foldl (fun r b h => cells_mendAt _ h) _ row' hcells,
      ?_⟩
  refine pairOk_mendSpan row' (x - 1) 4 (by decide) (fun j hj => ?_) ?_
  · exact
      (pairOk_congr j (hsame _ (by omega) (by omega)) (hsame _ (by omega) (by omega))
            (hsame _ (by omega) (by omega))).2
        (hrow.pairs j)
  · rw [hsame _ (by omega) (by omega), hsame _ (by omega) (by omega)]
    exact (hrow.pairs _).1

theorem cells_mend {row : Row} (hrow : ∀ x, CellOk (row.at x)) :
    ∀ x, CellOk ((Row.mend row).at x) := by
  unfold Row.mend
  exact cells_foldl (fun r b h => cells_mendAt b h) _ row hrow

theorem rowOk_mend {cols : Nat} {row : Row} (hsize : row.size = cols)
    (hcells : ∀ x, CellOk (row.at x)) : RowOk cols (Row.mend row) := by
  refine
    ⟨by
      rw [size_mend]; exact hsize, cells_mend hcells, fun x => ?_⟩
  by_cases hx : x < row.size
  · exact mend_pairOk row x hx
  · have hz : ∀ j, row.size ≤ j → (Row.mend row).at j = default := by
      intro j hj
      exact
        at_of_size_le _ _
          (by
            rw [size_mend]; exact hj)
    refine
      ⟨fun h2 =>
        absurd ((by rw [hz x (by omega)] : (Row.mend row).at x = default) ▸ h2) (by decide),
        fun h0 => ?_⟩
    exact absurd ((by rw [hz x (by omega)] : (Row.mend row).at x = default) ▸ h0) (by decide)

theorem getD_of_lt {α} (g : Array α) (y : Nat) (d d' : α) (h : y < g.size) :
    g.getD y d = g.getD y d' := by simp [Array.getD, h]

def GridOkExcept (cols rows y : Nat) (g : Array Row) : Prop :=
  g.size = rows ∧
    (∀ y', y' ≠ y → RowOk cols (g.getD y' (blankRow cols {}))) ∧
    (g.getD y (blankRow cols {})).size = cols ∧ (∀ x, CellOk ((g.getD y (blankRow cols {})).at x))

theorem gridOkExcept_of_gridOk {cols rows : Nat} {g : Array Row} (y : Nat)
    (h : GridOk cols rows g) : GridOkExcept cols rows y g :=
  ⟨h.1, fun y' _ => h.2 y', (h.2 y).size, (h.2 y).cells⟩

theorem gridOkExcept_set {cols rows y : Nat} {g : Array Row} (h : GridOkExcept cols rows y g)
    (x : Nat) (c : Cell) (hc : CellOk c) (d : Row)
    (hd : y < g.size → g.getD y d = g.getD y (blankRow cols {})) :
    GridOkExcept cols rows y (g.setIfInBounds y ((g.getD y d).setIfInBounds x c)) := by
  obtain ⟨hsz, hother, hrsz, hcells⟩ := h
  refine ⟨by simp [hsz], fun y' hy' => ?_, ?_, ?_⟩
  · rw [getD_set_ne _ _ _ _ _ hy']; exact hother y' hy'
  · by_cases hb : y < g.size
    · rw [getD_set_self _ _ _ _ hb, Array.size_setIfInBounds, hd hb]; exact hrsz
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
      exact hrsz
  · by_cases hb : y < g.size
    · rw [getD_set_self _ _ _ _ hb, hd hb]
      exact cells_set _ _ hcells hc
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
      exact hcells

theorem gridOk_of_except {cols rows y : Nat} {g : Array Row} (h : GridOkExcept cols rows y g) :
    GridOk cols rows (g.setIfInBounds y (Row.mend (g.getD y (blankRow cols {})))) := by
  obtain ⟨hsz, hother, hrsz, hcells⟩ := h
  refine ⟨by simp [hsz], fun y' => ?_⟩
  by_cases hy' : y' = y
  · subst hy'
    by_cases hb : y' < g.size
    · rw [getD_set_self _ _ _ _ hb]
      exact rowOk_mend hrsz hcells
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
      rw [show g.getD y' (blankRow cols {}) = blankRow cols {} from by simp [Array.getD, hb]]
      exact rowOk_blankRow cols {}
  · rw [getD_set_ne _ _ _ _ _ hy']
    exact hother y' hy'

theorem size_foldl {β : Type} {f : Row → β → Row}
    (hf : ∀ (r : Row) (b : β), (f r b).size = r.size) :
    ∀ (l : List β) (row : Row), (l.foldl f row).size = row.size
  | [], _ => rfl
  | b :: l, row => by rw [List.foldl_cons, size_foldl hf l (f row b), hf row b]

theorem renderable_of_gridOk {v w : Vt} (h : Renderable v)
    (hc : w.cols = v.cols) (hr : w.rows = v.rows) (ha : w.altGrid = v.altGrid)
    (hk : w.altKept = v.altKept) (hg : GridOk w.cols w.rows w.grid) : Renderable w :=
  renderable_of_kept h hc hr ha hk hg

theorem gridOkExcept_putCell {v : Vt} {y : Nat}
    (h : GridOkExcept v.cols v.rows y v.grid) (x : Nat) (c : Cell) (hc : CellOk c) :
    GridOkExcept v.cols v.rows y (v.putCell x y c).grid := by
  rw [putCell_eq]
  unfold Vt.getRow
  dsimp only
  exact gridOkExcept_set h x c hc _ (fun hb => getD_of_lt _ _ _ _ hb)

theorem gridOk_of_except_near {cols rows y x : Nat} {g g0 : Array Row}
    (h : GridOkExcept cols rows y g) (h0 : RowOk cols (g0.getD y (blankRow cols {})))
    (hsame : ∀ j, j ≠ x → j ≠ x + 1 →
      (g.getD y (blankRow cols {})).at j = (g0.getD y (blankRow cols {})).at j) :
    GridOk cols rows (g.setIfInBounds y ((g.getD y (blankRow cols {})).mendNear x)) := by
  obtain ⟨hsz, hother, hrsz, hcells⟩ := h
  refine ⟨by simp [hsz], fun y' => ?_⟩
  by_cases hy' : y' = y
  · subst hy'
    by_cases hb : y' < g.size
    · rw [getD_set_self _ _ _ _ hb]
      exact rowOk_mendNear x h0 hrsz hcells hsame
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
      rw [show g.getD y' (blankRow cols {}) = blankRow cols {} from by simp [Array.getD, hb]]
      exact rowOk_blankRow cols {}
  · rw [getD_set_ne _ _ _ _ _ hy']
    exact hother y' hy'

theorem gridOk_mendRow {v : Vt} {x y : Nat} {g0 : Array Row}
    (h : GridOkExcept v.cols v.rows y v.grid) (h0 : RowOk v.cols (g0.getD y (blankRow v.cols {})))
    (hsame : ∀ j, j ≠ x → j ≠ x + 1 →
      (v.grid.getD y (blankRow v.cols {})).at j = (g0.getD y (blankRow v.cols {})).at j) :
    GridOk v.cols v.rows (v.mendRow x y).grid := by
  have hkey : (v.mendRow x y).grid
      = v.grid.setIfInBounds y ((v.grid.getD y (blankRow v.cols {})).mendNear x) := by
    rw [mendRow_eq]
    unfold Vt.getRow
    dsimp only
    by_cases hb : y < v.grid.size
    · rw [getD_of_lt v.grid y (blankRow v.cols v.pen) (blankRow v.cols {}) hb]
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb),
        Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
  rw [hkey]
  exact gridOk_of_except_near h h0 hsame

theorem renderable_write_mend {v : Vt} (h : Renderable v) (x y : Nat)
    (f : Vt → Vt) (hf : GridOkExcept v.cols v.rows y (f v).grid)
    (hsame : ∀ j, j ≠ x → j ≠ x + 1 →
      ((f v).grid.getD y (blankRow v.cols {})).at j = (v.grid.getD y (blankRow v.cols {})).at j)
    (hc : (f v).cols = v.cols) (hr : (f v).rows = v.rows)
    (ha : (f v).altGrid = v.altGrid) (hk : (f v).altKept = v.altKept) :
    Renderable ((f v).mendRow x y) := by
  refine renderable_of_gridOk h (by rw [Vt.mendRow]; exact hc) (by rw [Vt.mendRow]; exact hr)
    (by rw [Vt.mendRow]; exact ha) (by rw [Vt.mendRow]; exact hk) ?_
  have := gridOk_mendRow (v := f v) (x := x) (y := y) (g0 := v.grid) (by rw [hc, hr]; exact hf)
    (by rw [hc]; exact h.main.2 y) (by rw [hc]; exact hsame)
  rw [hc, hr] at this
  show GridOk ((f v).mendRow x y).cols ((f v).mendRow x y).rows ((f v).mendRow x y).grid
  rw [show ((f v).mendRow x y).cols = v.cols from by rw [Vt.mendRow]; exact hc,
    show ((f v).mendRow x y).rows = v.rows from by rw [Vt.mendRow]; exact hr]
  exact this

theorem at_write_ne (v : Vt) (x y : Nat) (c : Cell) (j : Nat) (hj : j ≠ x) (d : Row) :
    ((v.putCell x y c).grid.getD y d).at j = (v.grid.getD y d).at j := by
  rw [putCell_eq]
  dsimp only
  by_cases hy : y < v.grid.size
  · rw [getD_set_self _ _ _ _ hy]
    unfold Row.at
    rw [getD_set_ne _ _ _ _ _ hj]
    unfold Vt.getRow
    rw [getD_of_lt v.grid y _ d hy]
  · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hy)]

theorem renderable_printPut {v : Vt} (h : Renderable v) (ch : Char) (w : Nat)
    (hpc : Emittable ch) (hw : charWidth ch = w) :
    Renderable (v.printPut ch w) := by
  have hbase : CellOk { base := ch, marks := [], width := w, pen := v.pen } :=
    ⟨hpc, fun _ => (glyphWidth_nil ch).trans hw, Nat.zero_le _, trivial⟩
  have hblank : CellOk { base := ' ', marks := [], width := 1, pen := v.pen } :=
    ⟨emittable_space, fun _ => rfl, Nat.zero_le _, trivial⟩
  have hshadow : CellOk { base := ' ', marks := [], width := 0, pen := v.pen } :=
    ⟨emittable_space, fun hz => absurd rfl hz, Nat.zero_le _, trivial⟩
  unfold Vt.printPut
  dsimp only
  split
  · exact renderable_write_mend h _ _ (fun u => u.putCell v.cursor.x v.cursor.y _)
      (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ hblank)
      (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  · split
    · exact renderable_write_mend h _ _
        (fun u => (u.putCell v.cursor.x v.cursor.y _).putCell (v.cursor.x + 1) v.cursor.y _)
        (gridOkExcept_putCell (gridOkExcept_putCell
          (gridOkExcept_of_gridOk _ h.main) _ _ hbase) _ _ hshadow)
        (fun j hj hj1 => (at_write_ne _ _ _ _ _ hj1 _).trans (at_write_ne _ _ _ _ _ hj _))
        rfl rfl rfl rfl
    · exact renderable_write_mend h _ _ (fun u => u.putCell v.cursor.x v.cursor.y _)
        (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ hbase)
        (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl

theorem cellOk_getCell {v : Vt} (h : Renderable v) (x y : Nat) : CellOk (v.getCell x y) := by
  unfold Vt.getCell Vt.getRow
  by_cases hb : y < v.grid.size
  · rw [getD_of_lt v.grid y (blankRow v.cols v.pen) (blankRow v.cols {}) hb]
    exact (h.main.2 y).cells _
  · rw [show v.grid.getD y (blankRow v.cols v.pen) = blankRow v.cols v.pen from by
      simp [Array.getD, hb]]
    exact (rowOk_blankRow v.cols v.pen).cells _

theorem renderable_addMark {v : Vt} (h : Renderable v) (cx y : Nat) (ch : Char)
    (hmk : MarksOk (v.getCell cx y).base ((v.getCell cx y).marks ++ [ch]))
    (hgw :
      (v.getCell cx y).width ≠ 0 →
        Ref.glyphWidth (v.getCell cx y).base ((v.getCell cx y).marks ++ [ch]) =
          (v.getCell cx y).width)
    (hcap : (v.getCell cx y).marks.length < 8) :
    Renderable ((v.putCell cx y { v.getCell cx y with
      marks := (v.getCell cx y).marks ++ [ch] }).mendRow cx y) := by
  have hold := cellOk_getCell h cx y
  refine renderable_write_mend h cx y (fun u => u.putCell cx y _)
    (gridOkExcept_putCell (gridOkExcept_of_gridOk y h.main) cx _ ?_)
    (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  refine ⟨hold.base, hgw, ?_, hmk⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem joined_of_joinsFlag {v : Vt} {ch : Char} (hj : v.joinsFlag ch = true) :
    Ref.regional ch = true ∧ Ref.regional (v.getCell v.markCol v.cursor.y).base = true ∧
      (v.getCell v.markCol v.cursor.y).marks = [] := by
  unfold Vt.joinsFlag at hj
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hj
  exact ⟨hj.1.1.1, hj.1.2, hj.2⟩

theorem not_widened {v : Vt} {ch : Char} (hwd : v.widens ch = false) :
    ¬((v.getCell v.markCol v.cursor.y).marks.length < 8 ∧
        (v.getCell v.markCol v.cursor.y).width = 1 ∧
          Ref.glyphWidth (v.getCell v.markCol v.cursor.y).base
              ((v.getCell v.markCol v.cursor.y).marks ++ [ch]) =
            2) := by
  intro ⟨h1, h2, h3⟩
  unfold Vt.widens at hwd
  simp [h1, h2, h3] at hwd

theorem renderable_printMark {v : Vt} (h : Renderable v) (ch : Char)
    (hpc : Emittable ch) (hw : charWidth ch = 0 ∨ v.joinsFlag ch = true)
    (hwd : v.widens ch = false) :
    Renderable (v.printMark ch) := by
  have hold := cellOk_getCell h v.markCol v.cursor.y
  have hw' := hw.imp_right joined_of_joinsFlag
  unfold Vt.printMark
  dsimp only
  split
  · exact h
  · rename_i hcap
    have hok := marked_ok hold hpc hw' (not_widened hwd) (by omega)
    split <;>
      exact renderable_congr (renderable_addMark h _ _ _ hok.1 hok.2 (by omega)) rfl rfl rfl rfl rfl

theorem rowOk_getRow {v : Vt} (h : Renderable v) (y : Nat) : RowOk v.cols (v.getRow y) := by
  unfold Vt.getRow
  by_cases hb : y < v.grid.size
  · rw [getD_of_lt v.grid y (blankRow v.cols v.pen) (blankRow v.cols {}) hb]
    exact h.main.2 y
  · rw [show v.grid.getD y (blankRow v.cols v.pen) = blankRow v.cols v.pen from by
      simp [Array.getD, hb]]
    exact rowOk_blankRow v.cols v.pen

theorem gridOk_set_row {cols rows : Nat} {g : Array Row} (h : GridOk cols rows g)
    (y : Nat) (r : Row) (hr : RowOk cols r) : GridOk cols rows (g.setIfInBounds y r) := by
  refine ⟨by simp [h.1], fun y' => ?_⟩
  by_cases hy' : y' = y
  · subst hy'
    by_cases hb : y' < g.size
    · rw [getD_set_self _ _ _ _ hb]; exact hr
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hb)]
      exact h.2 y'
  · rw [getD_set_ne _ _ _ _ _ hy']; exact h.2 y'

theorem gridOk_foldl {cols rows : Nat} {β : Type} {f : Array Row → β → Array Row}
    (hf : ∀ (g : Array Row) (b : β), GridOk cols rows g → GridOk cols rows (f g b)) :
    ∀ (l : List β) (g : Array Row), GridOk cols rows g → GridOk cols rows (l.foldl f g) :=
  invariant_foldl (GridOk cols rows) f hf

theorem renderable_scrollUpPush {v : Vt} (h : Renderable v) (t b : Nat) (a : Bool) (e : End) :
    Renderable (v.scrollUpPush t b a e) := by
  have hstep : GridOk v.cols v.rows
      ((List.range (b - t)).foldl
        (fun g i => g.setIfInBounds (t + i) (v.getRow (t + i + 1))) v.grid) :=
    gridOk_foldl (fun g i hg => gridOk_set_row hg _ _ (rowOk_getRow h _)) _ _ h.main
  exact
    renderable_of_gridOk h rfl rfl rfl rfl
      (gridOk_set_row hstep b (blankRow v.cols v.pen) (rowOk_blankRow _ _))

theorem renderable_scrollUpIn {v : Vt} (h : Renderable v) (t b : Nat) (a : Bool) :
    Renderable (v.scrollUpIn t b a) := renderable_scrollUpPush h t b a _

theorem renderable_scrollDownIn {v : Vt} (h : Renderable v) (t b : Nat) :
    Renderable (v.scrollDownIn t b) := by
  have hgrid : GridOk v.cols v.rows (v.scrollDownIn t b).grid := by
    have hstep : GridOk v.cols v.rows
        ((List.range (b - t)).foldl
          (fun g i => g.setIfInBounds (b - i) (v.getRow (b - i - 1))) v.grid) :=
      gridOk_foldl (fun g i hg => gridOk_set_row hg _ _ (rowOk_getRow h _)) _ _ h.main
    exact gridOk_set_row hstep t (blankRow v.cols v.pen) (rowOk_blankRow _ _)
  refine renderable_of_gridOk h ?_ ?_ ?_ ?_ ?_
  · rw [frame_scrollDownIn]
  · rw [frame_scrollDownIn]
  · rw [frame_scrollDownIn]
  · rw [frame_scrollDownIn]
  · rw [show (v.scrollDownIn t b).cols = v.cols from by rw [frame_scrollDownIn],
      show (v.scrollDownIn t b).rows = v.rows from by rw [frame_scrollDownIn]]
    exact hgrid

theorem renderable_scrollUp {v : Vt} (h : Renderable v) : Renderable v.scrollUp :=
  renderable_scrollUpIn h _ _ _

theorem renderable_scrollDown {v : Vt} (h : Renderable v) : Renderable v.scrollDown :=
  renderable_scrollDownIn h _ _

theorem renderable_clearPending {v : Vt} (h : Renderable v) : Renderable v.clearPending :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_carriageReturn {v : Vt} (h : Renderable v) : Renderable v.carriageReturn :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_printAdvance {v : Vt} (h : Renderable v) (w : Nat) :
    Renderable (v.printAdvance w) := by
  refine renderable_congr h ?_ ?_ ?_ ?_ ?_ <;> rw [frame_printAdvance]

theorem renderable_lineFeed {v : Vt} (h : Renderable v) : Renderable v.lineFeed := by
  have h' := renderable_clearPending h
  unfold Vt.lineFeed
  dsimp only
  split
  · exact renderable_scrollUp h'
  · split
    · exact renderable_congr h' rfl rfl rfl rfl rfl
    · exact h'

theorem renderable_reverseIndex {v : Vt} (h : Renderable v) : Renderable v.reverseIndex := by
  have h' := renderable_clearPending h
  unfold Vt.reverseIndex
  dsimp only
  split
  · exact renderable_scrollDown h'
  · exact renderable_congr h' rfl rfl rfl rfl rfl

theorem renderable_setEnd {v : Vt} (h : Renderable v) (y : Nat) (e : End) :
    Renderable (v.setEnd y e) :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_unpadAbove {v : Vt} (h : Renderable v) (y : Nat) (on : Bool) :
    Renderable (v.unpadAbove y on) :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_printEnds {v : Vt} (h : Renderable v) (w : Nat) :
    Renderable (v.printEnds w) :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_wrapEnding {v : Vt} (h : Renderable v) (e : End) :
    Renderable (v.wrapEnding e) := by
  have hlf := renderable_lineFeed (renderable_carriageReturn h)
  unfold Vt.wrapEnding
  split
  · split
    · exact renderable_setEnd hlf _ _
    · exact renderable_scrollUpPush (renderable_carriageReturn h) _ _ _ _
  · split
    · exact renderable_setEnd hlf _ _
    · exact hlf

theorem renderable_printWrap {v : Vt} (h : Renderable v) : Renderable v.printWrap := by
  unfold Vt.printWrap
  split
  · split
    · exact renderable_wrapEnding h _
    · exact h
  · exact renderable_clearPending h

theorem renderable_printWideWrap {v : Vt} (h : Renderable v) (w : Nat) :
    Renderable (v.printWideWrap w) := by
  unfold Vt.printWideWrap
  split
  · have hm :
        Renderable
          ((v.putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).mendRow v.cursor.x v.cursor.y) :=
      renderable_write_mend h v.cursor.x v.cursor.y
        (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased v.pen))
        (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ (cellOk_erased v.pen))
        (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
    exact renderable_wrapEnding (renderable_unpadAbove hm _ _) _
  · exact h

theorem renderable_printShift {v : Vt} (h : Renderable v) (w : Nat) :
    Renderable (v.printShift w) := by
  unfold Vt.printShift
  dsimp only
  split
  · rename_i hins
    refine renderable_of_gridOk h rfl rfl rfl rfl ?_
    show GridOk v.cols v.rows (v.grid.setIfInBounds v.cursor.y (Row.mend _))
    refine gridOk_set_row h.main _ _ (rowOk_mend ?_ ?_)
    · exact size_foldl (fun r b => by simp) _ _ |>.trans (rowOk_getRow h v.cursor.y).size
    · exact cells_foldl (fun r b hr =>
        cells_set _ _ hr ((rowOk_getRow h v.cursor.y).cells _)) _ _
        (rowOk_getRow h v.cursor.y).cells
  · exact h

theorem renderable_layWide {v : Vt} (h : Renderable v) (g : Cell) (hg : CellOk g) :
    Renderable (v.layWide g) := by
  have hm :
      Renderable
        (((v.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y
              (Cell.shadow g)).mendRow
          v.cursor.x v.cursor.y) :=
    renderable_write_mend h _ _
      (fun u => (u.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y _)
      (gridOkExcept_putCell
        (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ hg) _ _ (cellOk_shadow g))
      (fun j hj hj1 => (at_write_ne _ _ _ _ _ hj1 _).trans (at_write_ne _ _ _ _ _ hj _))
      rfl rfl rfl rfl
  unfold Vt.layWide
  dsimp only
  split
  · refine renderable_unpadAbove ?_ _ _
    exact renderable_congr hm rfl rfl rfl rfl rfl
  · refine renderable_unpadAbove ?_ _ _
    exact renderable_congr hm rfl rfl rfl rfl rfl

theorem renderable_wrapEarly {v : Vt} (h : Renderable v) (p : Pen) :
    Renderable (v.wrapEarly p) := by
  have hm :
      Renderable
        ((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y) :=
    renderable_write_mend h v.cursor.x v.cursor.y
      (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased p))
      (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ (cellOk_erased p))
      (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  exact renderable_wrapEnding (renderable_unpadAbove hm _ _) _

theorem widens_of_ne {v : Vt} (h : Renderable v) {c : Char} (hc : c ≠ '\uFE0F') :
    v.widens c = false := by
  have hold := cellOk_getCell h v.markCol v.cursor.y
  unfold Vt.widens
  dsimp only
  by_cases h1 : (v.getCell v.markCol v.cursor.y).width = 1
  · have hg := hold.width (by omega)
    rw [h1] at hg
    rw [glyphWidth_append_ne hc, hg]
    simp
  · have h1' : ((v.getCell v.markCol v.cursor.y).width == 1) = false := by simpa using h1
    rw [h1']
    simp

theorem renderable_printWiden {v : Vt} (h : Renderable v) (ch : Char) (hpc : Emittable ch)
    (hw : charWidth ch = 0 ∨ v.joinsFlag ch = true) (hwd : v.widens ch = true) :
    Renderable (v.printWiden ch) := by
  have hold := cellOk_getCell h v.markCol v.cursor.y
  have hwd' := hwd
  unfold Vt.widens at hwd'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwd'
  obtain ⟨⟨hcap, h1⟩, h2⟩ := hwd'
  have hw0 : charWidth ch = 0 := by
    rcases hw with hw | hj
    · exact hw
    · obtain ⟨-, hb, hn⟩ := joined_of_joinsFlag hj
      have hg := hold.width (by omega)
      rw [hn, glyphWidth_nil, width_regional hb, h1] at hg
      exact absurd hg (by decide)
  have hg :
      CellOk
        { v.getCell v.markCol v.cursor.y with
          marks := (v.getCell v.markCol v.cursor.y).marks ++ [ch], width := 2 } :=
    ⟨hold.base, fun _ => h2,
      by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      MarksOk.append hold.marks hw0 hpc⟩
  have hc :
      Renderable
        { v with
          cursor :=
            { v.cursor with
              x := v.markCol, pending := false, armed := false } } :=
    renderable_congr h rfl rfl rfl rfl rfl
  unfold Vt.printWiden
  dsimp only
  split
  · exact renderable_layWide hc _ hg
  · split
    · exact renderable_layWide (renderable_wrapEarly hc _) _ hg
    · exact h

theorem renderable_print {v : Vt} (h : Renderable v) (ch : Char) :
    Renderable (v.print ch) := by
  have hpc' : ∀ (u : Vt) (c : Char), Emittable (u.printChar c) := by
    intro u c
    unfold Vt.printChar
    exact printableChar_emittable _
  unfold Vt.print
  dsimp only
  split
  · rename_i h0
    have h0' : charWidth (v.printChar ch) = 0 ∨ v.joinsFlag (v.printChar ch) = true := by
      simpa using h0
    have hm :
        Renderable
          (if v.widens (v.printChar ch) = true then v.printWiden (v.printChar ch)
          else v.printMark (v.printChar ch)) := by
      split
      · exact renderable_printWiden h _ (hpc' v ch) h0' (by assumption)
      · rename_i hwd
        exact renderable_printMark h _ (hpc' v ch) h0' (by simpa using hwd)
    split
    · exact renderable_set_last hm _
    · exact hm
  · exact
      renderable_set_last
        (renderable_unpadAbove
          (renderable_printAdvance
            (renderable_printPut
              (renderable_printShift (renderable_printWideWrap (renderable_printWrap h) _) _) _ _
              (hpc' v ch) rfl)
            _)
          _ _)
        _

theorem renderable_row_mutation {v : Vt} (h : Renderable v) {β : Type}
    (y : Nat) (f : Row → β → Row) (l : List β)
    (hsz : ∀ (r : Row) (b : β), (f r b).size = r.size)
    (hc : ∀ (r : Row) (b : β), (∀ x, CellOk (r.at x)) → ∀ x, CellOk ((f r b).at x)) :
    GridOk v.cols v.rows
      (v.grid.setIfInBounds y (Row.mend (l.foldl f (v.getRow y)))) := by
  refine gridOk_set_row h.main _ _ (rowOk_mend ?_ ?_)
  · exact (size_foldl hsz l (v.getRow y)).trans (rowOk_getRow h y).size
  · exact cells_foldl hc l (v.getRow y) (rowOk_getRow h y).cells

theorem renderable_eraseRowSpan {v : Vt} (h : Renderable v) (y a b : Nat) :
    Renderable (v.eraseRowSpan y a b) := by
  rw [eraseRowSpan_eq]
  refine renderable_of_gridOk h rfl rfl rfl rfl ?_
  exact renderable_row_mutation h y _ _ (fun r b => by simp)
    (fun r b hr => cells_set _ _ hr (cellOk_erased _))

theorem renderable_eraseChars {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.eraseChars n) := renderable_eraseRowSpan h _ _ _

theorem renderable_eraseLine {v : Vt} (h : Renderable v) (m : Nat) :
    Renderable (v.eraseLine m) := by
  unfold Vt.eraseLine
  split
  iterate 3 exact renderable_eraseRowSpan h _ _ _
  exact h

theorem renderable_foldl {β : Type} {f : Vt → β → Vt}
    (hf : ∀ (u : Vt) (b : β), Renderable u → Renderable (f u b)) :
    ∀ (l : List β) (v : Vt), Renderable v → Renderable (l.foldl f v) :=
  invariant_foldl Renderable f hf

theorem renderable_eraseScreen {v : Vt} (h : Renderable v) (m : Nat) :
    Renderable (v.eraseScreen m) := by
  unfold Vt.eraseScreen
  split
  · exact renderable_foldl (fun u i hu => renderable_eraseRowSpan hu _ _ _) _ _
      (renderable_eraseLine h _)
  · exact renderable_foldl (fun u i hu => renderable_eraseRowSpan hu _ _ _) _ _
      (renderable_eraseLine h _)
  · exact renderable_foldl (fun u i hu => renderable_eraseRowSpan hu _ _ _) _ _ h
  ·
    exact renderable_congr h rfl rfl rfl rfl rfl
  · exact h

theorem renderable_deleteChars {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.deleteChars n) := by
  refine renderable_of_gridOk h rfl rfl rfl rfl ?_
  exact renderable_row_mutation h _ _ _ (fun r b => by simp)
    (fun r b hr => cells_set _ _ hr (by
      split
      · exact (rowOk_getRow h v.cursor.y).cells _
      · exact cellOk_erased _))

theorem renderable_insertChars {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.insertChars n) := by
  refine renderable_of_gridOk h rfl rfl rfl rfl ?_
  exact renderable_row_mutation h _ _ _ (fun r b => by simp)
    (fun r b hr => cells_set _ _ hr (by
      split
      · exact (rowOk_getRow h v.cursor.y).cells _
      · exact cellOk_erased _))

theorem renderable_insertLines {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.insertLines n) := by
  unfold Vt.insertLines Vt.repeatAtMost
  split
  · exact h
  · exact renderable_carriageReturn
      (renderable_foldl (fun u i hu => renderable_scrollDownIn hu _ _) _ _ h)

theorem renderable_deleteLines {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.deleteLines n) := by
  unfold Vt.deleteLines Vt.repeatAtMost
  split
  · exact h
  · exact renderable_carriageReturn
      (renderable_foldl (fun u i hu => renderable_scrollUpIn hu _ _ _) _ _ h)

theorem renderable_moveTo {v : Vt} (h : Renderable v) (x y : Nat) :
    Renderable (v.moveTo x y) := renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_applySgr {v : Vt} (h : Renderable v) (ps : List (Nat × Bool)) :
    Renderable (v.applySgr ps) := renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_backspace {v : Vt} (h : Renderable v) : Renderable v.backspace := by
  refine renderable_congr h ?_ ?_ ?_ ?_ ?_ <;> rw [frame_backspace]

theorem renderable_tab {v : Vt} (h : Renderable v) : Renderable v.tab := by
  refine renderable_congr h ?_ ?_ ?_ ?_ ?_ <;> rw [frame_tab]

theorem renderable_backTab {v : Vt} (h : Renderable v) : Renderable v.backTab := by
  refine renderable_congr h ?_ ?_ ?_ ?_ ?_ <;> rw [frame_backTab]

theorem renderable_toAlt {v : Vt} (h : Renderable v) : Renderable v.toAlt := by
  unfold Vt.toAlt
  split
  · exact h
  · rename_i hn
    have hv : v.altGrid = none := Option.not_isSome_iff_eq_none.mp hn
    refine ⟨h.kept hv, fun g s hs => ?_, fun hs => (nomatch hs), fun _ _ _ => rfl⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact h.main

theorem renderable_toMain {v : Vt} (h : Renderable v) : Renderable v.toMain := by
  unfold Vt.toMain
  split
  · exact h
  · rename_i g s heq
    exact ⟨h.alt g s heq, fun _ _ hs => (nomatch hs), fun _ => h.main, fun _ _ hs => (nomatch hs)⟩

theorem renderable_cleared {v : Vt} (h : Renderable v) : Renderable v.cleared :=
  renderable_of_gridOk h rfl rfl rfl rfl (gridOk_replicate _ _ _)

theorem renderable_enterAlt {v : Vt} (h : Renderable v) : Renderable v.enterAlt :=
  renderable_cleared (renderable_toAlt (renderable_congr (w := v.saveCursor) h rfl rfl rfl rfl rfl))

theorem renderable_leaveAltClear {v : Vt} (h : Renderable v) : Renderable v.leaveAltClear := by
  unfold Vt.leaveAltClear
  split
  · exact renderable_toMain (renderable_cleared h)
  · exact renderable_toMain h

theorem renderable_leaveAlt {v : Vt} (h : Renderable v) : Renderable v.leaveAlt :=
  renderable_congr (v := v.toMain) (renderable_toMain h) rfl rfl rfl rfl rfl

theorem renderable_setMode {v : Vt} (h : Renderable v) (priv : Bool) (n : Nat) (on : Bool) :
    Renderable (v.setMode priv n on) := by
  unfold Vt.setMode
  split <;> split
  all_goals with_reducible first
    | exact h
    | exact renderable_congr h rfl rfl rfl rfl rfl
    | (split <;> with_reducible first
        | exact renderable_toAlt h
        | exact renderable_toMain h
        | exact renderable_enterAlt h
        | exact renderable_leaveAltClear h
        | exact renderable_leaveAlt h
        | exact renderable_congr h rfl rfl rfl rfl rfl)

theorem renderable_restoreMode {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.restoreMode n) := by
  unfold Vt.restoreMode
  split
  all_goals with_reducible first
    | exact renderable_setMode h _ _ _
    | exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_setModes {v : Vt} (h : Renderable v) (priv : Bool)
    (ps : List (Nat × Bool)) (on : Bool) : Renderable (v.setModes priv ps on) :=
  setModes_invariant Renderable priv on ps
    (fun _ p _ hh => renderable_setMode hh priv p.1 on) v h

theorem renderable_saveMode {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.saveMode n) :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_csiDispatch {v : Vt} (h : Renderable v) (s : CsiState) (final : UInt8) :
    Renderable (v.csiDispatch s final) := by
  unfold Vt.csiDispatch Vt.repeatAtMost
  split
  · exact h
  · split
    all_goals with_reducible first
      | exact h
      | exact renderable_foldl (fun u i hu => renderable_tab hu) _ _ h
      | exact renderable_foldl (fun u i hu => renderable_scrollUp hu) _ _ h
      | exact renderable_foldl (fun u i hu => renderable_scrollDown hu) _ _ h
      | exact renderable_foldl (fun u i hu => renderable_backTab hu) _ _ h
      | exact renderable_congr h rfl rfl rfl rfl rfl
      | exact renderable_insertChars h _
      | exact renderable_moveTo h _ _
      | exact renderable_eraseScreen h _
      | exact renderable_eraseLine h _
      | exact renderable_insertLines h _
      | exact renderable_deleteLines h _
      | exact renderable_deleteChars h _
      | exact renderable_eraseChars h _
      | exact renderable_clearPending (renderable_insertChars h _)
      | exact renderable_clearPending (renderable_deleteChars h _)
      | exact renderable_clearPending (renderable_eraseChars h _)
      |
        (split <;>
          with_reducible
            first
            | exact renderable_clearPending (renderable_eraseScreen h _)
            | exact renderable_eraseScreen h _
            | exact renderable_clearPending (renderable_eraseLine h _)
            | exact renderable_eraseLine h _)
      | exact renderable_setModes h _ _ _
      | exact renderable_applySgr h _
      | (split <;> with_reducible first
          | exact renderable_congr h rfl rfl rfl rfl rfl
          | exact h
          | exact renderable_foldl (fun u i hu => renderable_print hu _) _ _ h)
      | (dsimp only
         split
         · exact renderable_foldl (fun u p hu => renderable_restoreMode hu p.1) _ _ h
         · split
           · exact renderable_congr h rfl rfl rfl rfl rfl
           · exact h)
      | (dsimp only
         split
         · exact renderable_foldl (fun u (p : Nat × Bool) hu => renderable_saveMode hu p.1) _ _ h
         · split
           · exact renderable_congr h rfl rfl rfl rfl rfl
           · exact h)
      | (dsimp only
         split <;> with_reducible first
          | exact renderable_congr h rfl rfl rfl rfl rfl
          | exact h
          | exact renderable_foldl (fun u i hu => renderable_scrollDown hu) _ _ h)

theorem renderable_acceptChar {v : Vt} (h : Renderable v) (n : Nat) :
    Renderable (v.acceptChar n) := by
  unfold Vt.acceptChar
  split
  · exact h
  · split <;> exact renderable_print h _

theorem renderable_ctl {v : Vt} (h : Renderable v) (b : UInt8) : Renderable (v.ctl b) := by
  unfold Vt.ctl
  split
  all_goals with_reducible first
    | exact renderable_congr h rfl rfl rfl rfl rfl
    | exact renderable_backspace h
    | exact renderable_tab h
    | exact renderable_lineFeed h
    | exact renderable_print h _

theorem renderable_cancel {v : Vt} (h : Renderable v) (b : UInt8) : Renderable (v.cancel b) := by
  unfold Vt.cancel
  refine renderable_ctl ?_ b
  exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_high {v : Vt} (h : Renderable v) (p : PState) (b : UInt8) :
    Renderable (v.high p b) := by
  unfold Vt.high
  exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_resume {v : Vt} (h : Renderable v) (b : UInt8) : Renderable (v.resume b) := by
  unfold Vt.resume
  split
  · exact renderable_congr h rfl rfl rfl rfl rfl
  · exact h

theorem renderable_abortUtf8 {v : Vt} (h : Renderable v) (b : UInt8) :
    Renderable (v.abortUtf8 b) := by
  unfold Vt.abortUtf8
  split
  · refine renderable_print ?_ _
    exact renderable_congr h rfl rfl rfl rfl rfl
  · exact h

theorem renderable_oscFinish {v : Vt} (h : Renderable v) (acc : Array UInt8) :
    Renderable (v.oscFinish acc) := by
  unfold Vt.oscFinish
  dsimp only
  repeat' split
  all_goals exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_csiFinish {v : Vt} (h : Renderable v) (s : CsiState) (final : UInt8) :
    Renderable (v.csiFinish s final) := by
  unfold Vt.csiFinish
  exact renderable_congr (renderable_csiDispatch h _ _) rfl rfl rfl rfl rfl

theorem renderable_stepGround {v : Vt} (h : Renderable v) (b : UInt8) :
    Renderable (v.stepGround b) := by
  unfold Vt.stepGround
  split
  · exact renderable_congr h rfl rfl rfl rfl rfl
  split
  · exact renderable_ctl h _
  split
  · exact h
  split
  · exact renderable_acceptChar h _
  split
  · dsimp only
    split
    · refine renderable_acceptChar ?_ _
      exact renderable_congr h rfl rfl rfl rfl rfl
    · exact renderable_congr h rfl rfl rfl rfl rfl
  split
  · exact renderable_print h _
  split
  · exact renderable_congr h rfl rfl rfl rfl rfl
  split
  · exact renderable_congr h rfl rfl rfl rfl rfl
  split
  · exact renderable_congr h rfl rfl rfl rfl rfl
  · exact renderable_print h _

theorem renderable_stepEsc {v : Vt} (h : Renderable v) (b : UInt8) :
    Renderable (v.stepEsc b) := by
  unfold Vt.stepEsc
  dsimp only
  split
  · exact renderable_cancel h _
  split
  · exact renderable_high h _ _
  split
  all_goals with_reducible first
    | exact h
    | exact renderable_congr h rfl rfl rfl rfl rfl
    | exact renderable_congr (renderable_lineFeed h) rfl rfl rfl rfl rfl
    | exact renderable_congr (renderable_lineFeed (renderable_carriageReturn h)) rfl rfl rfl rfl rfl
    | exact renderable_congr (renderable_reverseIndex h) rfl rfl rfl rfl rfl
    |
      exact renderable_congr (renderable_init v.cols v.rows) rfl rfl rfl rfl rfl
    | (repeat' split
       all_goals first
        | exact renderable_congr h rfl rfl rfl rfl rfl
        | exact renderable_ctl h _)

theorem renderable_stepEscInter {v : Vt} (h : Renderable v) (i b : UInt8) :
    Renderable (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals first
    | exact renderable_congr h rfl rfl rfl rfl rfl
    | exact renderable_cancel h _
    | exact renderable_high h _ _
    | exact renderable_ctl h _

theorem renderable_csiInterEnd {v : Vt} (h : Renderable v) (s : CsiState) (final : UInt8) :
    Renderable (v.csiInterEnd s final) := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_stepCsi {v : Vt} (h : Renderable v) (s : CsiState) (b : UInt8) :
    Renderable (v.stepCsi s b) := by
  fun_cases Vt.stepCsi v s b
  all_goals with_reducible first
    | exact renderable_congr h rfl rfl rfl rfl rfl
    | exact renderable_csiFinish h _ _
    | exact renderable_csiInterEnd h _ _
    | exact renderable_ctl h _
    | exact renderable_cancel h _

theorem renderable_oscEscape {v : Vt} (h : Renderable v) (acc : Array UInt8) (b : UInt8) :
    Renderable (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact renderable_high h _ _
  split
  · exact renderable_oscFinish h _
  split
  · exact h
  split
  · exact renderable_ctl h _
  · refine renderable_stepEsc ?_ _
    exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_stepOsc {v : Vt} (h : Renderable v) (acc : Array UInt8) (e : Bool)
    (b : UInt8) : Renderable (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact renderable_cancel h _
  split
  · exact renderable_oscEscape h _ _
  repeat' split
  all_goals with_reducible first
    | exact renderable_oscFinish h _
    | exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_strEscape {v : Vt} (h : Renderable v) (sos : Bool) (b : UInt8) :
    Renderable (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact renderable_high h _ _
  split
  · exact renderable_congr h rfl rfl rfl rfl rfl
  split
  · exact h
  split
  · exact renderable_ctl h _
  · refine renderable_stepEsc ?_ _
    exact renderable_congr h rfl rfl rfl rfl rfl

theorem renderable_stepStr {v : Vt} (h : Renderable v) (sos e : Bool) (b : UInt8) :
    Renderable (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact renderable_cancel h _
  split
  · exact renderable_strEscape h _ _
  repeat' split
  all_goals first
    | exact renderable_congr h rfl rfl rfl rfl rfl
    | exact renderable_ctl h _

theorem renderable_step {v : Vt} (h : Renderable v) (b : UInt8) : Renderable (v.step b) := by
  have h' : Renderable ((v.resume b).abortUtf8 b) :=
    renderable_abortUtf8 (renderable_resume h b) b
  unfold Vt.step
  dsimp only
  apply renderable_set_last
  split
  all_goals with_reducible first
    | exact renderable_stepGround h' _
    | exact renderable_stepEsc h' _
    | exact renderable_stepEscInter h' _ _
    | exact renderable_stepCsi h' _ _
    | exact renderable_stepOsc h' _ _ _
    | exact renderable_stepStr h' _ _ _
    | exact renderable_congr h' rfl rfl rfl rfl rfl

theorem renderable_feed {v : Vt} (h : Renderable v) (bytes : List UInt8) :
    Renderable (v.feed bytes) :=
  renderable_foldl (fun _ b hu => renderable_step hu b) bytes v h

theorem renderable_quiesce {v : Vt} (h : Renderable v) : Renderable v.quiesce :=
  renderable_congr h rfl rfl rfl rfl rfl

theorem getD_map_range {α : Type} (f : Nat → α) (n x : Nat) (d : α) :
    ((Array.range n).map f).getD x d = if x < n then f x else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split <;> simp

theorem cells_map_range (f : Nat → Cell) (n : Nat) (hf : ∀ i, CellOk (f i)) :
    ∀ x, CellOk (Row.at ((Array.range n).map f) x) := by
  intro x
  unfold Row.at
  rw [getD_map_range]
  split
  · exact hf x
  · exact cellOk_default

theorem rowOk_resizeRow (row : Row) (c : Nat) (p : Pen) (h : ∀ x, CellOk (row.at x)) :
    RowOk c (resizeRow row c p) := by
  unfold resizeRow
  refine rowOk_mend (by simp) (cells_map_range _ _ (fun i => ?_))
  by_cases hi : i < row.size
  · rw [ite_eq_left hi]
    exact h i
  · rw [ite_eq_right hi]
    exact cellOk_erased p

theorem cellOk_cellFit (c : Cell) : CellOk (cellFit c) := by
  refine
    ⟨printableChar_emittable _, fun hw => ?_, length_keptMarks _ _, marksOk_keptMarks _ _⟩
  show
    Ref.glyphWidth (printableChar c.base) (Ref.keptMarks (printableChar c.base) c.marks) =
      if c.width == 0 then 0
      else Ref.glyphWidth (printableChar c.base) (Ref.keptMarks (printableChar c.base) c.marks)
  by_cases hz : c.width = 0
  · exact
      absurd
        (by
          show
            (if c.width == 0 then 0
              else
                Ref.glyphWidth (printableChar c.base)
                  (Ref.keptMarks (printableChar c.base) c.marks)) =
              0
          rw [ite_eq_left (by simp [hz])])
        hw
  · rw [ite_eq_right (by simp [hz])]

theorem rowOk_fitRow (row : Row) (cols : Nat) : RowOk cols (fitRow row cols) := by
  unfold fitRow
  exact rowOk_mend (by simp) (cells_map_range _ _ (fun i => cellOk_cellFit _))

theorem getD_reshape (g : Array Row) (back : List Row) (k r c i : Nat) (d : Row) :
    (reshape g back k r c).getD i d =
      if i < r then
        (if i < back.length then back.getD i #[]
        else if i - back.length + k < g.size then resizeRow (g.getD (i - back.length + k) #[]) c {}
        else blankRow c {})
      else d := by
  unfold reshape
  rw [getD_map_range]

theorem size_reshape (g : Array Row) (back : List Row) (k r c : Nat) :
    (reshape g back k r c).size = r := by
  simp [reshape]

theorem gridOk_reshape {cols : Nat} {g : Array Row} (back : List Row) (k r c : Nat)
    (h : ∀ y, RowOk cols (g.getD y (blankRow cols {}))) (hb : ∀ row ∈ back, RowOk c row) :
    GridOk c r (reshape g back k r c) := by
  have hsrc : ∀ (j : Nat), j < g.size → ∀ x, CellOk (Row.at (g.getD j (#[] : Row)) x) := by
    intro j hj x
    have hc := (h j).cells x
    unfold Row.at at hc ⊢
    rw [getD_of_lt g j (blankRow cols {}) (#[] : Row) hj] at hc
    exact hc
  refine ⟨size_reshape .., fun y => ?_⟩
  rw [getD_reshape]
  by_cases hy : y < r
  · rw [ite_eq_left hy]
    by_cases hb' : y < back.length
    · rw [ite_eq_left hb']
      have : back.getD y #[] = back[y] := by simp [hb']
      rw [this]
      exact hb _ (List.getElem_mem hb')
    · rw [ite_eq_right hb']
      by_cases hs : y - back.length + k < g.size
      · rw [ite_eq_left hs]
        exact rowOk_resizeRow _ _ _ (hsrc _ hs)
      · rw [ite_eq_right hs]
        exact rowOk_blankRow c {}
  · rw [ite_eq_right hy]
    exact rowOk_blankRow c {}

theorem renderable_resize {v : Vt} (h : Renderable v) (cols rows : Nat) :
    Renderable (v.resize cols rows) := by
  unfold Vt.resize
  dsimp only
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [ite_eq_left hsame]; exact h
  rw [ite_eq_right hsame]
  have hb :
      ∀ row ∈ ((v.sb.toList.drop
            (v.sb.toList.length - min (clampDim rows - v.rows) v.sb.toList.length)).map
          (fitRow · (clampDim cols))), RowOk (clampDim cols) row := by
    intro row hrow
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hrow
    exact rowOk_fitRow w _
  split
  · next hv =>
    refine
      ⟨gridOk_reshape _ _ _ _ h.main.2 hb, fun g s hs => ?_,
        fun _ => gridOk_reshape _ _ _ _ (h.kept hv).2 (fun _ hm => nomatch hm), fun g s hs => ?_⟩
    all_goals
      have hs' : v.altGrid = some (g, s) := hs
      rw [hv] at hs'
      exact nomatch hs'
  · next g s hv =>
    refine
      ⟨gridOk_reshape _ _ _ _ h.main.2 (fun _ hm => nomatch hm), fun g' s' hs => ?_,
        fun hn => (nomatch hn), fun _ _ _ => h.keptEmpty g s hv⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact gridOk_reshape _ _ _ _ (h.alt g s hv).2 hb

end Terminal.Vt
