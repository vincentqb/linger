module

import all Terminal.CoreCode.Vt

/-! # Rows, read one cell at a time

What a blank row holds at each column, what setting cells of an array leaves there, and that a
row of narrow cells needs no mending. -/

namespace Terminal.Vt

theorem getD_blankRow (cols : Nat) (p : Pen) (x : Nat) :
    (blankRow cols p).getD x default = if x < cols then Cell.erased p else default := by
  unfold blankRow
  by_cases hx : x < cols <;> simp [Array.getD, hx]

/-! ## Arrays -/

theorem getD_setIfInBounds' {α : Type} (g : Array α) (i j : Nat) (x d : α) :
    (g.setIfInBounds i x).getD j d = if j = i ∧ i < g.size then x else g.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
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

theorem narrow_blankRow (cols : Nat) (p : Pen) : Narrow (blankRow cols p) := by
  intro x
  rw [getD_blankRow]
  split <;> rfl

end Terminal.Vt
