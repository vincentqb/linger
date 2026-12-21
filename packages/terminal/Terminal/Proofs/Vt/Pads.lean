module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Rows

/-! # A row ends padded only where its pad is kept

`PadsOk`, the form of `PadsKept` each operation keeps, and its proof for every state a live
session reaches (`padsOk_of_liveReachable`). -/

namespace Terminal.Vt

/-! ## Histories whose padded rows are linked -/

/-- Each entry of `L` that ends padded stands in `R` to the entry after it. -/
def Linked (R : Row → Row → Prop) (L : List (Row × End)) : Prop :=
  ∀ i,
    i + 1 < L.length →
      (L.getD i default).2 = .padded → R (L.getD i default).1 (L.getD (i + 1) default).1

/-- A row whose first cell is a glyph of two columns keeps it through a fit (`fitRow`): its
glyph is two columns wide as the fit draws it, and the cell after it is its shadow's. -/
def FitHead (row : Row) : Prop :=
  (row.at 0).width = 2 →
    Ref.glyphWidth (printableChar (row.at 0).base)
          (Ref.keptMarks (printableChar (row.at 0).base) (row.at 0).marks) =
        2 ∧
      (row.at 1).width = 0

/-- Each row of a history after one that ends padded keeps its head through a fit. -/
def Heads (H : List (Row × End)) : Prop := Linked (fun _ b => FitHead b) H

/-- The newest row of history `H`, ending padded, keeps its pad before `row`. -/
def Joins (H : List (Row × End)) (row : Row) : Prop :=
  ∀ p ∈ H.getLast?, p.2 = .padded → Ref.padsBefore p.1 row = true

/-- Each row of a screen `rows` high, its rows `g` ending as `es` records, that ends padded keeps
its pad before the row after it. -/
def ChainOk (rows : Nat) (g : Array Row) (es : Array End) : Prop :=
  ∀ y, endOf es rows y = .padded → Ref.padsBefore (g.getD y #[]) (g.getD (y + 1) #[]) = true

/-- `ChainOk` but for the row above row `y`. -/
def ChainBut (rows : Nat) (g : Array Row) (es : Array End) (y : Nat) : Prop :=
  ∀ i,
    i + 1 ≠ y →
      endOf es rows i = .padded → Ref.padsBefore (g.getD i #[]) (g.getD (i + 1) #[]) = true

/-- Every padded end of `v` is kept: the history's rows, linked (`PadsBefore`) and keeping their
heads (`Heads`); the screen shown; its newest row before the main screen's first; and the screen
stashed or kept behind the one shown. -/
structure PadsOk (v : Vt) : Prop where
  hist : PadsBefore (historyOf v.sb)
  heads : Heads (historyOf v.sb)
  shown : ChainOk v.rows v.grid v.ends
  joint : v.altGrid = none → Joins (historyOf v.sb) (v.grid.getD 0 #[])
  stash :
    ∀ g s,
      v.altGrid = some (g, s) → ChainOk v.rows g v.stashEnds ∧ Joins (historyOf v.sb) (g.getD 0 #[])
  kept : v.altGrid = none → ChainOk v.rows v.altKept v.keptEnds

/-- `PadsOk` but for the row above row `y` of the screen shown, or, when `y` is 0, the history's
newest row before it. -/
structure PadsBut (y : Nat) (v : Vt) : Prop where
  hist : PadsBefore (historyOf v.sb)
  heads : Heads (historyOf v.sb)
  shown : ChainBut v.rows v.grid v.ends y
  joint : y ≠ 0 → v.altGrid = none → Joins (historyOf v.sb) (v.grid.getD 0 #[])
  stash :
    ∀ g s,
      v.altGrid = some (g, s) → ChainOk v.rows g v.stashEnds ∧ Joins (historyOf v.sb) (g.getD 0 #[])
  kept : v.altGrid = none → ChainOk v.rows v.altKept v.keptEnds

/-! ### Linked lists -/

theorem linked_nil (R : Row → Row → Prop) : Linked R [] := fun _ h => absurd h (by simp)

theorem linked_single (R : Row → Row → Prop) (a : Row × End) : Linked R [a] := fun _ h =>
  absurd h (by simp)

theorem linked_cons_cons {R : Row → Row → Prop} {a b : Row × End} {l : List (Row × End)} :
    Linked R (a :: b :: l) ↔ (a.2 = .padded → R a.1 b.1) ∧ Linked R (b :: l) := by
  constructor
  · intro h
    refine ⟨fun hp => h 0 (by simp) hp, fun i hi hp => h (i + 1) ?_ hp⟩
    simp only [List.length_cons] at hi ⊢
    omega
  · rintro ⟨h0, h1⟩ i hi hp
    cases i with
    | zero => exact h0 hp
    | succ j =>
      refine h1 j ?_ hp
      simp only [List.length_cons] at hi ⊢
      omega

theorem Linked.tail {R : Row → Row → Prop} {a : Row × End} {l : List (Row × End)}
    (h : Linked R (a :: l)) : Linked R l := by
  cases l with
  | nil => exact linked_nil R
  | cons b l => exact (linked_cons_cons.mp h).2

theorem Linked.mono {R S : Row → Row → Prop} {L : List (Row × End)} (h : Linked R L)
    (hRS : ∀ a b, R a b → S a b) : Linked S L := fun i hi hp => hRS _ _ (h i hi hp)

/-- Two linked lists, the first's last linked to the second's first, link. -/
theorem Linked.append {R : Row → Row → Prop} :
    ∀ {A B : List (Row × End)},
      Linked R A →
        Linked R B →
        (∀ p ∈ A.getLast?, p.2 = .padded → ∀ q ∈ B.head?, R p.1 q.1) → Linked R (A ++ B)
  | [], _, _, hB, _ => hB
  | [a], B, _, hB, hj => by
    cases B with
    | nil => exact linked_single R a
    | cons b B => exact linked_cons_cons.mpr ⟨fun hp => hj a (by simp) hp b (by simp), hB⟩
  | a :: a' :: A, B, hA, hB, hj => by
    have hA' := linked_cons_cons.mp hA
    have ih :=
      Linked.append (A := a' :: A) (B := B) hA'.2 hB
        (fun p hp => hj p (by simpa [List.getLast?_cons_cons] using hp))
    exact linked_cons_cons.mpr ⟨hA'.1, ih⟩

theorem Linked.drop {R : Row → Row → Prop} :
    ∀ (n : Nat) {L : List (Row × End)}, Linked R L → Linked R (L.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => linked_nil R
  | n + 1, _ :: _, h => Linked.drop n h.tail

theorem Linked.take {R : Row → Row → Prop} :
    ∀ (n : Nat) {L : List (Row × End)}, Linked R L → Linked R (L.take n)
  | 0, _, _ => linked_nil R
  | _ + 1, [], _ => linked_nil R
  | n + 1, a :: l, h => by
    have ih := Linked.take n h.tail
    cases n with
    | zero => exact linked_single R a
    | succ m =>
      cases l with
      | nil => exact linked_single R a
      | cons b l =>
        have h' := linked_cons_cons.mp h
        rw [List.take_succ_cons, List.take_succ_cons]
        rw [List.take_succ_cons] at ih
        exact linked_cons_cons.mpr ⟨h'.1, ih⟩

theorem Linked.left {R : Row → Row → Prop} {A B : List (Row × End)} (h : Linked R (A ++ B)) :
    Linked R A := by
  have := Linked.take A.length h
  rwa [List.take_left] at this

theorem Linked.right {R : Row → Row → Prop} {A B : List (Row × End)} (h : Linked R (A ++ B)) :
    Linked R B := by
  have := Linked.drop A.length h
  rwa [List.drop_left] at this

/-- The newest entry of a linked list, ending padded, stands in `R` to the entry pushed after it. -/
theorem Linked.joint {R : Row → Row → Prop} {A : List (Row × End)} {q : Row × End}
    (h : Linked R (A ++ [q])) : ∀ p ∈ A.getLast?, p.2 = .padded → R p.1 q.1 := by
  intro p hp hpad
  rcases List.eq_nil_or_concat A with hA | ⟨A', a, hA⟩
  · subst hA; simp at hp
  · subst hA
    have hp' : p = a := by simpa using hp.symm
    subst hp'
    have h2 : Linked R [p, q] := by
      have := Linked.drop A'.length h
      simpa [List.drop_left'] using this
    exact (linked_cons_cons.mp h2).1 hpad

/-- A linked list keeps its links once its last entry ends otherwise. -/
theorem Linked.setLast {R : Row → Row → Prop} {L : List (Row × End)} (h : Linked R L)
    (f : End → End) : Linked R (L.dropLast ++ L.getLast?.toList.map fun p => (p.1, f p.2)) := by
  rcases List.eq_nil_or_concat L with hL | ⟨L', q, hL⟩
  · subst hL; exact linked_nil R
  · subst hL
    simp only [List.concat_eq_append] at h
    simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat,
      Option.toList_some, List.map_cons, List.map_nil]
    refine Linked.append h.left (linked_single R _) fun p hp hpad r hr => ?_
    have hr' : r = (q.1, f q.2) := by simpa using hr.symm
    subst hr'
    exact h.joint p hp hpad

/-- A history keeps its links once its newest row's padded end turns soft. -/
theorem Linked.unpadNewest {R : Row → Row → Prop} {L : List (Row × End)} (h : Linked R L) :
    Linked R (Ref.unpadNewest L) := h.setLast Ref.unpadded

/-- A history whose newest row no longer ends padded joins every row. -/
theorem joins_unpadNewest (L : List (Row × End)) (row : Row) : Joins (Ref.unpadNewest L) row := by
  intro p hp hpad
  unfold Ref.unpadNewest at hp
  rcases List.eq_nil_or_concat L with hL | ⟨L', q, hL⟩
  · subst hL; simp at hp
  · subst hL
    simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat,
      Option.toList_some, List.map_cons, List.map_nil, List.getLast?_concat] at hp
    have hp' : p = (q.1, Ref.unpadded q.2) := by simpa using hp.symm
    subst hp'
    cases hq : q.2 <;> simp [hq, Ref.unpadded] at hpad

/-! ### The history a ring holds -/

/-- The newest row of a ring is the one stored at `newestAt`. -/
theorem ring_toList_getLast? (r : Ring) (h : r.data.size ≠ 0) :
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
theorem historyOf_getLast?_fst (r : Ring) :
    ∀ p ∈ (historyOf r).getLast?, p.1 = r.data.getD r.newestAt #[] := by
  intro p hp
  have hsome : (historyOf r).getLast? = some p := hp
  have h0 : r.data.size ≠ 0 := by
    intro h0
    have hnil : historyOf r = [] := List.eq_nil_of_length_eq_zero (by rw [historyOf_length, h0])
    rw [hnil] at hsome
    exact absurd hsome (by simp)
  have hm := congrArg (Option.map Prod.fst) hsome
  rw [← List.getLast?_map, historyOf_fst, ring_toList_getLast? r h0] at hm
  simpa using hm.symm

/-- A ring whose newest row does not end padded (`newestPadded`) has a history whose newest row
does not. -/
theorem historyOf_last_not_padded {r : Ring} (h : r.newestPadded = false) :
    ∀ p ∈ (historyOf r).getLast?, p.2 ≠ .padded := by
  intro p hp
  rw [historyOf_getLast?_snd r p hp]
  unfold Ring.newestPadded at h
  unfold Ring.endsArr
  split
  · rename_i hsz
    simpa [hsz] using h
  · simp [Array.getD]

/-! ### Reading a padded end -/

theorem padsBefore_iff (row next : Row) :
    Ref.padsBefore row next = true ↔
      2 ≤ row.size ∧
        row.getD (row.size - 1) default = Ref.blank (row.getD (row.size - 1) default).pen ∧
        (next.getD 0 default).width = 2 := by
  unfold Ref.padsBefore
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Whether a row keeps its pad before another reads only its size and last cell, and the other's
first cell's width. -/
theorem padsBefore_congr {row row' next next' : Row} (hs : row'.size = row.size)
    (hl : row'.getD (row.size - 1) default = row.getD (row.size - 1) default)
    (hn : (next'.getD 0 default).width = (next.getD 0 default).width) :
    Ref.padsBefore row' next' = Ref.padsBefore row next := by
  unfold Ref.padsBefore
  rw [hs, hl, hn]

/-- A row read in range is the same row whatever the default. -/
theorem getD_in {g : Array Row} {y : Nat} (d d' : Row) (h : y < g.size) :
    g.getD y d = g.getD y d' := by simp [Array.getD, h]

theorem endOf_empty (rows y : Nat) : endOf #[] rows y = .hard := by
  unfold endOf; split <;> rfl

theorem endOf_lt {es : Array End} {rows y : Nat} (h : endOf es rows y = .padded) :
    y + 1 < rows := by
  unfold endOf at h
  split at h
  · assumption
  · exact absurd h (by decide)

/-! ### What reads the padded ends -/

/-- The fields `PadsOk` reads. -/
abbrev padsView (v : Vt) :=
  (v.rows, v.grid, v.ends, v.sb, v.altGrid, v.altKept, v.stashEnds, v.keptEnds)

/-- An operation that writes none of the fields `PadsOk` reads keeps it. -/
theorem PadsOk.of_view {v w : Vt} (h : PadsOk v) (e : padsView w = padsView v) : PadsOk w := by
  simp only [padsView, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e4]; exact h.hist
  · rw [e4]; exact h.heads
  · rw [e1, e2, e3]; exact h.shown
  · rw [e5, e4, e2]; exact h.joint
  · rw [e5, e4, e1, e7]; exact h.stash
  · rw [e5, e1, e6, e8]; exact h.kept

theorem PadsBut.of_view {y : Nat} {v w : Vt} (h : PadsBut y v) (e : padsView w = padsView v) :
    PadsBut y w := by
  simp only [padsView, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e4]; exact h.hist
  · rw [e4]; exact h.heads
  · rw [e1, e2, e3]; exact h.shown
  · rw [e5, e4, e2]; exact h.joint
  · rw [e5, e4, e1, e7]; exact h.stash
  · rw [e5, e1, e6, e8]; exact h.kept

theorem PadsOk.but {v : Vt} (h : PadsOk v) (y : Nat) : PadsBut y v :=
  ⟨h.hist, h.heads, fun i _ hp => h.shown i hp, fun _ => h.joint, h.stash, h.kept⟩

/-- `PadsOk` holds of a fresh terminal. -/
theorem padsOk_init (cols rows : Nat) : PadsOk (Vt.init cols rows) := by
  have hH : historyOf (Vt.init cols rows).sb = [] := rfl
  refine ⟨?_, ?_, fun y hp => ?_, fun _ => ?_, fun _ _ hs => (nomatch hs), fun _ y hp => ?_⟩
  · rw [hH]; exact linked_nil (fun a b => Ref.padsBefore a b = true)
  · rw [hH]; exact linked_nil _
  · exact absurd ((endOf_empty _ _).symm.trans hp) (by decide)
  · rw [hH]; intro p hp; simp at hp
  · exact absurd ((endOf_empty _ _).symm.trans hp) (by decide)

theorem PadsBefore.linked {L : List (Row × End)} (h : PadsBefore L) :
    Linked (fun a b => Ref.padsBefore a b = true) L := h

theorem Linked.padsBefore {L : List (Row × End)}
    (h : Linked (fun a b => Ref.padsBefore a b = true) L) : PadsBefore L := h

/-! ### Rule A restores what a change of one row's head broke -/

/-- `unpadAbove y` leaves every padded end kept once only the end above row `y` may not be. -/
theorem PadsBut.unpad {v : Vt} {y : Nat} (h : PadsBut y v) (hs : v.grid.size = v.rows)
    (hr0 : 0 < v.rows) : PadsOk (v.unpadAbove y) := by
  by_cases hy : y = 0
  · subst hy
    have hends : (v.unpadAbove 0).ends = v.ends := rfl
    have hrow0 : v.getRow 0 = v.grid.getD 0 #[] := getD_in _ _ (by omega)
    have hshown : ChainOk v.rows v.grid v.ends := fun i hp => h.shown i (by omega) hp
    have hsb0 :
      (v.unpadAbove 0).sb =
        v.sb.softenNewest
          (v.altGrid.isNone && v.sb.newestPadded &&
            !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0)) :=
      rfl
    cases hb :
      (v.altGrid.isNone && v.sb.newestPadded &&
        !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0))
    · rw [hb, Ring.softenNewest_false] at hsb0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsb0]; exact h.hist
      · rw [hsb0]; exact h.heads
      · rw [hends]; exact hshown
      · intro hn p hp hpad
        have hn' : v.altGrid = none := hn
        rw [hsb0] at hp
        rw [hn'] at hb
        cases hnp : v.sb.newestPadded
        · exact absurd hpad (historyOf_last_not_padded hnp p hp)
        · cases hpb : Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0)
          · rw [hnp, hpb] at hb; exact absurd hb (by decide)
          · show Ref.padsBefore p.1 (v.grid.getD 0 #[]) = true
            rw [historyOf_getLast?_fst v.sb p hp, ← hrow0]; exact hpb
      · intro g s hgs; rw [hsb0]; exact h.stash g s hgs
      · exact h.kept
    · rw [hb] at hsb0
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨hnone, hnp⟩, -⟩ := hb
      have hsoft := historyOf_softenNewest v.sb
      rw [hnp] at hsoft
      have hH : historyOf (v.unpadAbove 0).sb = Ref.unpadNewest (historyOf v.sb) := by
        rw [hsb0, hsoft]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hH]; exact (h.hist.linked.unpadNewest).padsBefore
      · rw [hH]; exact h.heads.unpadNewest
      · rw [hends]; exact hshown
      · intro _; rw [hH]; exact joins_unpadNewest _ _
      · intro g s hgs
        have hgs' : v.altGrid = some (g, s) := hgs
        rw [hgs'] at hnone; simp at hnone
      · exact h.kept
  · have hsb : (v.unpadAbove y).sb = v.sb := sb_unpadAbove_ne v y true hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsb]; exact h.hist
    · rw [hsb]; exact h.heads
    · intro i hp
      replace hp : endOf (v.unpadAbove y).ends v.rows i = .padded := hp
      show Ref.padsBefore (v.grid.getD i #[]) (v.grid.getD (i + 1) #[]) = true
      by_cases hc :
        (true && y != 0 && v.rowEnd (y - 1) == .padded &&
            !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y)) =
          true
      · have he : (v.unpadAbove y).ends = setEndAt v.ends (y - 1) .soft := by
          show (if _ then _ else _) = _
          rw [ite_eq_left hc]
        have hi := endOf_lt hp
        rw [he, endOf_setEndAt] at hp
        split at hp
        · exact absurd hp (by decide)
        · rename_i hne
          exact h.shown i (fun he' => hne ⟨by omega, hi⟩) hp
      · have he : (v.unpadAbove y).ends = v.ends := by
          show (if _ then _ else _) = _
          rw [ite_eq_right hc]
        rw [he] at hp
        by_cases hiy : i + 1 = y
        · have hi := endOf_lt hp
          have hi' : i = y - 1 := by omega
          subst hi'
          have h1 : (y != 0) = true := by simp [hy]
          have h2 : (v.rowEnd (y - 1) == .padded) = true := by
            show (endOf v.ends v.rows (y - 1) == .padded) = true
            rw [hp]; rfl
          cases hpb : Ref.padsBefore (v.getRow (y - 1)) (v.getRow y)
          · exfalso; apply hc; rw [h1, h2, hpb]; rfl
          · have e1 : v.grid.getD (y - 1) #[] = v.getRow (y - 1) := getD_in _ _ (by omega)
            have e2 : v.grid.getD (y - 1 + 1) #[] = v.getRow y := by
              rw [show y - 1 + 1 = y by omega]; exact getD_in _ _ (by omega)
            rw [e1, e2]; exact hpb
        · exact h.shown i hiy hp
    · intro hn; rw [hsb]; exact h.joint hy hn
    · intro g s hgs; rw [hsb]; exact h.stash g s hgs
    · exact h.kept

/-! ## What `PadsKept` reads -/

theorem ended_eq_zip : ∀ (l : List Row) (m : List End), l.length = m.length → ended l m = l.zip m
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => absurd h (by simp)
  | _ :: l, _ :: m, h => by
    simp only [ended, List.zip_cons_cons]
    rw [ended_eq_zip l m (by simpa using h)]

theorem endsInPad_of {row next : Row} (h : Ref.padsBefore row next = true) :
    EndsInPad row.size row := by
  obtain ⟨h2, hb, -⟩ := (padsBefore_iff row next).mp h
  exact ⟨h2, _, hb⟩

theorem getD_list_map_range {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f).getD i default = f i := by simp [List.getElem?_range h]

/-- `PadsOk` is what `PadsKept` reads of a terminal whose grids are as wide and high as it. -/
theorem PadsOk.padsKept {v : Vt} (h : PadsOk v) (hr : Renderable v) :
    PadsKept Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds stick v := by
  have hgs : v.grid.size = v.rows := hr.main.1
  have hrow : ∀ y, y < v.rows → v.getRow y = v.grid.getD y #[] := fun y hy => getD_in _ _ (by omega)
  have hsz : ∀ y, y < v.rows → (v.grid.getD y #[]).size = v.cols := fun y hy => by
    rw [getD_in #[] (blankRow v.cols {}) (by omega)]
    exact (hr.main.2 y).size
  have hS : PadsBefore ((List.range v.rows).map fun y => (v.getRow y, v.rowEnd y)) := by
    intro i hi hp
    simp only [List.length_map, List.length_range] at hi
    rw [getD_list_map_range _ (by omega)] at hp
    rw [getD_list_map_range _ (by omega), getD_list_map_range _ hi]
    have := h.shown i hp
    rw [hrow i (by omega), hrow (i + 1) hi]
    exact this
  have hlast : ∀ p ∈ (historyOf v.sb).getLast?, p.2 = .padded → EndsInPad p.1.size p.1 := by
    intro p hp hpad
    cases hag : v.altGrid with
    | none => exact endsInPad_of (h.joint hag p hp hpad)
    | some gs => exact endsInPad_of ((h.stash gs.1 gs.2 hag).2 p hp hpad)
  refine ⟨fun y hy hp => ?_, fun row e hmem hp => ?_, hS, ?_⟩
  · have hpb := h.shown y hp
    obtain ⟨h2, hb, -⟩ := (padsBefore_iff _ _).mp hpb
    show EndsInPad v.cols (v.getRow y)
    rw [hrow y hy]
    rw [hsz y hy] at h2 hb
    exact ⟨h2, _, hb⟩
  · have hmem' : (row, e) ∈ historyOf v.sb := hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem'
    by_cases hlt : i + 1 < (historyOf v.sb).length
    · have hgi : (historyOf v.sb).getD i default = (row, e) := by
        simp [List.getElem?_eq_getElem hi, hget]
      have :=
        h.hist i hlt
          (by
            rw [hgi]; exact hp)
      rw [hgi] at this
      exact endsInPad_of this
    · have hl : (historyOf v.sb).getLast? = some (row, e) := by
        rw [List.getLast?_eq_getElem?, show (historyOf v.sb).length - 1 = i by omega,
          List.getElem?_eq_getElem hi, hget]
      exact hlast (row, e) hl hp
  · have hlen : (Vt.scrollback v).length = (Vt.historyEnds v).length := by
      show v.sb.toList.length = v.sb.endsList.length
      rw [ring_toList_length, ring_endsList_length]
    rw [ended_eq_zip _ _ hlen]
    show PadsBefore (historyOf v.sb ++ _)
    cases hag : v.altGrid with
    | some gs =>
      have : (stick v).alt = true := by simp [stick, hag]
      rw [this, ite_eq_left rfl, List.append_nil]
      exact h.hist
    | none =>
      have : (stick v).alt = false := by simp [stick, hag]
      rw [this, ite_eq_right (by decide)]
      refine (Linked.append h.hist.linked hS.linked fun p hp hpad q hq => ?_).padsBefore
      have hr0 : 0 < v.rows := by
        rcases Nat.eq_zero_or_pos v.rows with h0 | h0
        · rw [h0] at hq; simp at hq
        · exact h0
      have hq' : q = (v.getRow 0, v.rowEnd 0) := by
        rw [List.head?_eq_getElem?] at hq
        simp [List.getElem?_range hr0] at hq
        exact hq.symm
      rw [hq', hrow 0 hr0]
      exact h.joint hag p hp hpad

/-! ## Tools -/

/-- A codepoint a repaint may emit is stored as itself. -/
theorem printable_of_emittable {c : Char} (h : Emittable c) : printableChar c = c := by
  unfold printableChar Render.scrub
  rw [ite_eq_left (show Render.Printable c from h)]

/-- A row a repaint reproduces keeps its head through a fit. -/
theorem fitHead_of_rowOk {cols : Nat} {row : Row} (h : RowOk cols row) : FitHead row := by
  intro h2
  have hc := h.cells 0
  have hs : row.at 1 = Cell.shadow (row.at 0) := (h.pairs 0).1 h2
  refine ⟨?_, ?_⟩
  · rw [printable_of_emittable hc.base, keptMarks_of_marksOk hc.marks hc.marksLe,
      hc.width (by omega), h2]
  · rw [hs]; rfl

theorem unpadded_ne (e : End) : Ref.unpadded e ≠ .padded := by cases e <;> simp [Ref.unpadded]

/-- A row keeps its pad before every row whose head is as wide as before. -/
theorem padsBefore_of_head {row next next' : Row} (h : Ref.padsBefore row next = true)
    (hn : (next.getD 0 default).width = 2 → (next'.getD 0 default).width = 2) :
    Ref.padsBefore row next' = true := by
  obtain ⟨h1, h2, h3⟩ := (padsBefore_iff _ _).mp h
  exact (padsBefore_iff _ _).mpr ⟨h1, h2, hn h3⟩

theorem endOf_endsBy (rows : Nat) (f : Nat → End) (y : Nat) :
    endOf (endsBy rows f) rows y = if y + 1 < rows then f y else .hard := by
  unfold endOf endsBy
  split
  · rename_i h
    simp [Array.getD, show y < rows by omega]
  · rfl

/-- The newest of a list a row was pushed onto is that row. -/
theorem getLast?_newest_push {α : Type} (L : List α) (q : α) {n : Nat} (hn : 0 < n) :
    (newest n (L ++ [q])).getLast? = some q := by
  unfold newest
  rw [List.getLast?_drop,
    ite_eq_right
      (show ¬((L ++ [q]).length ≤ (L ++ [q]).length - n) by
        simp; omega)]
  simp

theorem mem_head_single {α : Type} {q r : α} (h : r ∈ [q].head?) : r = q := (Option.some.inj h).symm

/-- A linked history keeps its links once a row joined to its newest is pushed. -/
theorem Linked.push {R : Row → Row → Prop} {H : List (Row × End)} (hH : Linked R H) (q : Row × End)
    (hj : ∀ p ∈ H.getLast?, p.2 = .padded → R p.1 q.1) : Linked R (newest sbCap (H ++ [q])) := by
  unfold newest
  refine Linked.drop _ (Linked.append hH (linked_single R q) fun p hp hpad r hr => ?_)
  rw [mem_head_single hr]
  exact hj p hp hpad

/-! ## Changes of one row -/

/-- `w` is `v` with at most row `y` of the screen shown, and how row `y` ends, rewritten: row `y`
ends padded only where it did, keeping every pad it kept before a row. -/
structure RowOnly (y : Nat) (v w : Vt) : Prop where
  rows : w.rows = v.rows
  sb : w.sb = v.sb
  alt : w.altGrid = v.altGrid
  altKept : w.altKept = v.altKept
  stashEnds : w.stashEnds = v.stashEnds
  keptEnds : w.keptEnds = v.keptEnds
  grid : ∀ i, i ≠ y → w.grid.getD i #[] = v.grid.getD i #[]
  ends : ∀ i, i ≠ y → endOf w.ends v.rows i = endOf v.ends v.rows i
  tail :
    endOf w.ends v.rows y = .padded →
      endOf v.ends v.rows y = .padded ∧
        ∀ next,
          Ref.padsBefore (v.grid.getD y #[]) next = true →
            Ref.padsBefore (w.grid.getD y #[]) next = true

theorem RowOnly.refl (y : Nat) (v : Vt) : RowOnly y v v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun hp => ⟨hp, fun _ h => h⟩⟩

theorem RowOnly.trans {y : Nat} {u v w : Vt} (h1 : RowOnly y u v) (h2 : RowOnly y v w) :
    RowOnly y u w := by
  refine
    ⟨h2.rows.trans h1.rows, h2.sb.trans h1.sb, h2.alt.trans h1.alt, h2.altKept.trans h1.altKept,
      h2.stashEnds.trans h1.stashEnds, h2.keptEnds.trans h1.keptEnds, fun i hi =>
      (h2.grid i hi).trans (h1.grid i hi), fun i hi => ?_, fun hp => ?_⟩
  · have e2 := h2.ends i hi
    rw [h1.rows] at e2
    exact e2.trans (h1.ends i hi)
  · have t2 :=
      h2.tail
        (by
          rw [h1.rows]; exact hp)
    rw [h1.rows] at t2
    have t1 := h1.tail t2.1
    exact ⟨t1.1, fun next hn => t2.2 next (t1.2 next hn)⟩

/-- An operation that writes none of the fields `PadsOk` reads changes no row. -/
theorem RowOnly.of_view {y : Nat} {v w : Vt} (e : padsView w = padsView v) : RowOnly y v w := by
  simp only [padsView, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  refine ⟨e1, e4, e5, e6, e7, e8, fun i _ => by rw [e2], fun i _ => by rw [e3], fun hp => ?_⟩
  rw [e3] at hp
  exact
    ⟨hp, fun next hn => by
      rw [e2]; exact hn⟩

theorem PadsBut.rowOnly {y : Nat} {v w : Vt} (h : PadsBut y v) (m : RowOnly y v w) :
    PadsBut y w := by
  refine ⟨?_, ?_, fun i hi hp => ?_, fun hy hn => ?_, fun g s hs => ?_, fun hn => ?_⟩
  · rw [m.sb]; exact h.hist
  · rw [m.sb]; exact h.heads
  · rw [m.rows] at hp
    by_cases hiy : i = y
    · rw [hiy] at hp hi ⊢
      obtain ⟨hp', hk⟩ := m.tail hp
      rw [m.grid (y + 1) hi]
      exact hk _ (h.shown y hi hp')
    · rw [m.ends i hiy] at hp
      rw [m.grid i hiy, m.grid (i + 1) hi]
      exact h.shown i hi hp
  · rw [m.sb, m.grid 0 (fun h0 => hy h0.symm)]
    exact
      h.joint hy
        (by
          rw [← m.alt]; exact hn)
  · rw [m.sb, m.rows, m.stashEnds]
    exact
      h.stash g s
        (by
          rw [← m.alt]; exact hs)
  · rw [m.rows, m.altKept, m.keptEnds]
    exact
      h.kept
        (by
          rw [← m.alt]; exact hn)

/-- `PadsBut` with the end above row `y`, or the history's joint at row 0, kept is `PadsOk`. -/
theorem PadsBut.ok {y : Nat} {v : Vt} (h : PadsBut y v)
    (hl :
      y ≠ 0 →
        endOf v.ends v.rows (y - 1) = .padded →
        Ref.padsBefore (v.grid.getD (y - 1) #[]) (v.grid.getD y #[]) = true)
    (hj : y = 0 → v.altGrid = none → Joins (historyOf v.sb) (v.grid.getD 0 #[])) : PadsOk v := by
  refine ⟨h.hist, h.heads, fun i hp => ?_, fun hn => ?_, h.stash, h.kept⟩
  · by_cases hi : i + 1 = y
    · have hl' :=
        hl (by omega)
          (by
            rw [show y - 1 = i by omega]; exact hp)
      rw [show y - 1 = i by omega] at hl'
      rw [hi]
      exact hl'
    · exact h.shown i hi hp
  · by_cases hy : y = 0
    · exact hj hy hn
    · exact h.joint hy hn

/-- A change of row `y` that keeps a head of two columns keeps every padded end. -/
theorem PadsOk.rowOnly {y : Nat} {v w : Vt} (h : PadsOk v) (m : RowOnly y v w)
    (hhead :
      ((v.grid.getD y #[]).getD 0 default).width = 2 →
        ((w.grid.getD y #[]).getD 0 default).width = 2) :
    PadsOk w := by
  refine ((h.but y).rowOnly m).ok (fun hy hp => ?_) (fun hy hn p hp hpad => ?_)
  · rw [m.rows, m.ends (y - 1) (by omega)] at hp
    rw [m.grid (y - 1) (by omega)]
    exact
      padsBefore_of_head
        (h.shown (y - 1) hp |> fun t => by
          rw [show y - 1 + 1 = y by omega] at t; exact t)
        hhead
  · rw [hy] at hhead
    rw [m.sb] at hp
    exact
      padsBefore_of_head
        (h.joint
          (by
            rw [← m.alt]; exact hn)
          p hp hpad)
        hhead

/-! ## How rows end -/

theorem PadsOk.setEnd {v : Vt} (h : PadsOk v) (y : Nat) {e : End} (he : e ≠ .padded) :
    PadsOk (v.setEnd y e) := by
  refine ⟨h.hist, h.heads, fun i hp => ?_, h.joint, h.stash, h.kept⟩
  have hp' : endOf (setEndAt v.ends y e) v.rows i = .padded := hp
  rw [endOf_setEndAt] at hp'
  split at hp'
  · exact absurd hp' he
  · exact h.shown i hp'

/-- A row set to end padded leaves every end kept but its own. -/
theorem PadsOk.setEnd_but {v : Vt} (h : PadsOk v) (y : Nat) (e : End) :
    PadsBut (y + 1) (v.setEnd y e) := by
  refine ⟨h.hist, h.heads, fun i hi hp => ?_, fun _ => h.joint, h.stash, h.kept⟩
  have hp' : endOf (setEndAt v.ends y e) v.rows i = .padded := hp
  rw [endOf_setEndAt] at hp'
  split at hp'
  · rename_i hc
    exact absurd (by omega) hi
  · exact h.shown i hp'

theorem unpadAbove_false (v : Vt) (y : Nat) : v.unpadAbove y false = v := rfl

/-- Rule A keeps every padded end it does not soften. -/
theorem PadsOk.unpadAbove {v : Vt} (h : PadsOk v) (hs : v.grid.size = v.rows) (hr0 : 0 < v.rows)
    (y : Nat) (on : Bool) : PadsOk (v.unpadAbove y on) := by
  cases on
  · rw [unpadAbove_false]; exact h
  · exact (h.but y).unpad hs hr0

/-! ## Scrolling -/

/-- `scrollUpPush` before its rule A. -/
def scrollRaw (v : Vt) (top bot : Nat) (allowSb : Bool) (e : End) : Vt :=
  { v with
    grid :=
      ((List.range (bot - top)).foldl
            (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1))) v.grid).setIfInBounds
        bot (blankRow v.cols v.pen),
    ends :=
      endsBy v.rows fun y =>
        if top ≤ y ∧ y < bot then
          if y + 1 < bot then v.rowEnd (y + 1)
          else if allowSb then Ref.unpadded (v.rowEnd bot) else .hard
        else if y = bot then .hard else v.rowEnd y,
    sb := if top == 0 && v.altGrid.isNone && allowSb then v.sb.push (v.getRow top) e else v.sb,
    pushed := if top == 0 && v.altGrid.isNone && allowSb then v.pushed + 1 else v.pushed }

theorem scrollUpPush_eq (v : Vt) (top bot : Nat) (a : Bool) (e : End) :
    v.scrollUpPush top bot a e = (scrollRaw v top bot a e).unpadAbove top (!(top == 0 && a)) := rfl

theorem scrollRaw_size (v : Vt) (top bot : Nat) (a : Bool) (e : End) :
    (scrollRaw v top bot a e).grid.size = v.grid.size := by
  show
    (((List.range (bot - top)).foldl (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
              v.grid).setIfInBounds
          bot (blankRow v.cols v.pen)).size =
      _
  rw [Array.size_setIfInBounds]
  exact size_foldl_setRange (fun i => v.getRow (top + i + 1)) top _ _

theorem scrollRaw_grid (v : Vt) (top bot : Nat) (a : Bool) (e : End) (htb : top ≤ bot)
    (hbot : bot < v.grid.size) (j : Nat) :
    (scrollRaw v top bot a e).grid.getD j #[] =
      if top ≤ j ∧ j < bot then v.grid.getD (j + 1) #[]
      else if j = bot then blankRow v.cols v.pen else v.grid.getD j #[] := by
  have hg :
    (scrollRaw v top bot a e).grid =
      ((List.range (bot - top)).foldl
            (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1))) v.grid).setIfInBounds
        bot (blankRow v.cols v.pen) :=
    rfl
  have hsz :
    ((List.range (bot - top)).foldl (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
          v.grid).size =
      v.grid.size :=
    size_foldl_setRange (fun i => v.getRow (top + i + 1)) top _ _
  rw [hg]
  by_cases h1 : top ≤ j ∧ j < bot
  · rw [ite_eq_left h1, getD_set_ne _ _ _ _ _ (by omega)]
    have hf :=
      getD_foldl_setRange (fun k => v.getRow (top + k + 1)) top #[] (bot - top) v.grid (j - top)
        (by omega) (by omega)
    rw [show top + (j - top) = j by omega] at hf
    exact hf.trans (getD_in _ _ (by omega))
  · rw [ite_eq_right h1]
    by_cases h2 : j = bot
    · rw [ite_eq_left h2, h2, getD_set_self _ _ _ _ (by omega)]
    · rw [ite_eq_right h2, getD_set_ne _ _ _ _ _ h2]
      exact getD_foldl_setRange_of_ne _ _ _ _ _ _ (fun i hi => by omega)

/-- A scroll up, before rule A, keeps every padded end but the one above the region's top, or,
at the main screen's top, the history's joint with it. -/
theorem PadsOk.raw_but {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) {top bot : Nat}
    (htb : top ≤ bot) (hbot : bot < v.rows) (a : Bool) (e : End) :
    PadsBut top (scrollRaw v top bot a e) := by
  have hs : v.grid.size = v.rows := hr.main.1
  have hgrid := scrollRaw_grid v top bot a e htb (by omega)
  have hrow0 : v.getRow 0 = v.grid.getD 0 #[] :=
    getD_in _ _
      (by
        have := hg.rowsPos; omega)
  have hsbLe : v.sb.data.size ≤ sbCap := hg.sbLe
  have hH :
    historyOf (scrollRaw v top bot a e).sb =
      if top == 0 && v.altGrid.isNone && a then newest sbCap (historyOf v.sb ++ [(v.getRow top, e)])
      else historyOf v.sb := by
    show historyOf (if top == 0 && v.altGrid.isNone && a then _ else _) = _
    split
    · rw [historyOf_push _ _ _ hsbLe]
    · rfl
  refine ⟨?_, ?_, fun i hi hp => ?_, fun hy hn => ?_, fun g s hgs => ?_, h.kept⟩
  · rw [hH]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨ht, hn⟩, -⟩ := hc
      refine (h.hist.linked.push _ fun p hp hpad => ?_).padsBefore
      rw [ht, hrow0]
      exact h.joint hn p hp hpad
    · exact h.hist
  · rw [hH]
    split
    · exact h.heads.push _ fun _ _ _ => fitHead_of_rowOk (rowOk_getRow hr _)
    · exact h.heads
  · have hp' : endOf (endsBy v.rows _) v.rows i = .padded := hp
    rw [endOf_endsBy] at hp'
    split at hp'
    · rw [hgrid i, hgrid (i + 1)]
      by_cases h1 : top ≤ i ∧ i < bot
      · rw [ite_eq_left h1] at hp'
        by_cases h2 : i + 1 < bot
        · rw [ite_eq_left h2] at hp'
          rw [ite_eq_left h1, ite_eq_left ⟨by omega, h2⟩]
          exact h.shown (i + 1) hp'
        · rw [ite_eq_right h2] at hp'
          split at hp'
          · exact absurd hp' (unpadded_ne _)
          · exact absurd hp' (by decide)
      · rw [ite_eq_right h1] at hp'
        by_cases h3 : i = bot
        · rw [ite_eq_left h3] at hp'
          exact absurd hp' (by decide)
        · rw [ite_eq_right h3] at hp'
          have h4 : ¬(top ≤ i + 1 ∧ i + 1 < bot) := by omega
          have h5 : i + 1 ≠ bot := by omega
          rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
          exact h.shown i hp'
    · exact absurd hp' (by decide)
  · have hc : (top == 0 && v.altGrid.isNone && a) = false := by simp [hy]
    rw [hH, hc]
    rw [hgrid 0, ite_eq_right (show ¬(top ≤ 0 ∧ 0 < bot) by omega),
      ite_eq_right (show ¬(0 = bot) by omega)]
    exact h.joint hn
  · have hgs' : v.altGrid = some (g, s) := hgs
    have hc : (top == 0 && v.altGrid.isNone && a) = false := by simp [hgs']
    rw [hH, hc]
    exact h.stash g s hgs'

/-- A scroll up, at the region's top, keeps every padded end but the one above it. -/
theorem PadsOk.scrollUpPush_but {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    {top bot : Nat} (htb : top ≤ bot) (hbot : bot < v.rows) (a : Bool) (e : End) :
    PadsBut top (v.scrollUpPush top bot a e) := by
  have hb := h.raw_but hg hr htb hbot a e
  have hs : (scrollRaw v top bot a e).grid.size = (scrollRaw v top bot a e).rows := by
    rw [scrollRaw_size]; exact hr.main.1
  rw [scrollUpPush_eq]
  cases hc : (top == 0 && a)
  · exact
      (hb.unpad hs
            (by
              have := hg.rowsPos; exact this)).but
        top
  · exact hb

/-- A scroll up that pushes a row ending otherwise than padded keeps every padded end. -/
theorem PadsOk.scrollUpPush_soft {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    {top bot : Nat} (htb : top ≤ bot) (hbot : bot < v.rows) (a : Bool) {e : End}
    (he : e ≠ .padded) : PadsOk (v.scrollUpPush top bot a e) := by
  have hb := h.raw_but hg hr htb hbot a e
  have hs : (scrollRaw v top bot a e).grid.size = (scrollRaw v top bot a e).rows := by
    rw [scrollRaw_size]; exact hr.main.1
  rw [scrollUpPush_eq]
  cases hc : (top == 0 && a)
  · exact hb.unpad hs hg.rowsPos
  · refine
      hb.ok
        (fun hy =>
          absurd
            (by
              simp at hc; exact hc.1)
            hy)
        (fun _ hn p hp hpad => ?_)
    have hn' : v.altGrid = none := hn
    have hc' : (top == 0 && v.altGrid.isNone && a) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc ⊢
      exact ⟨⟨hc.1, by simp [hn']⟩, hc.2⟩
    have hsb : (scrollRaw v top bot a e).sb = v.sb.push (v.getRow top) e := by
      show (if top == 0 && v.altGrid.isNone && a then _ else _) = _
      rw [hc']; rfl
    rw [hsb, historyOf_push _ _ _ hg.sbLe, getLast?_newest_push _ _ (by decide)] at hp
    rw [mem_head_single (show p ∈ [(v.getRow top, e)].head? from hp)] at hpad
    exact absurd hpad he

/-- A scroll up of a region, the cursor's scroll, keeps every padded end. -/
theorem PadsOk.scrollUpIn {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) {top bot : Nat}
    (htb : top ≤ bot) (hbot : bot < v.rows) (a : Bool)
    (hreg : a = true → top = 0 → top < bot ∨ v.rows = 1) : PadsOk (v.scrollUpIn top bot a) := by
  have hb := h.raw_but hg hr htb hbot a (v.rowEnd top)
  have hs :
    (scrollRaw v top bot a (v.rowEnd top)).grid.size =
      (scrollRaw v top bot a (v.rowEnd top)).rows := by
    rw [scrollRaw_size]; exact hr.main.1
  show PadsOk (v.scrollUpPush top bot a (v.rowEnd top))
  rw [scrollUpPush_eq]
  cases hc : (top == 0 && a)
  · exact hb.unpad hs hg.rowsPos
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨ht, ha⟩ := hc
    refine hb.ok (fun hy => absurd ht hy) (fun _ hn p hp hpad => ?_)
    have hn' : v.altGrid = none := hn
    have hc' : (top == 0 && v.altGrid.isNone && a) = true := by simp [ht, ha, hn']
    have hsb :
      (scrollRaw v top bot a (v.rowEnd top)).sb = v.sb.push (v.getRow top) (v.rowEnd top) := by
      show (if top == 0 && v.altGrid.isNone && a then _ else _) = _
      rw [hc']; rfl
    rw [hsb, historyOf_push _ _ _ hg.sbLe, getLast?_newest_push _ _ (by decide)] at hp
    have hp' := mem_head_single (show p ∈ [(v.getRow top, v.rowEnd top)].head? from hp)
    rw [hp'] at hpad ⊢
    rw [ht] at hpad ⊢
    have hlt := endOf_lt hpad
    have hb0 : 0 < bot := by
      rcases hreg ha ht with h0 | h0
      · omega
      · omega
    rw [scrollRaw_grid v 0 bot a _ (by omega)
        (by
          rw [hr.main.1]; omega)
        0,
      ite_eq_left ⟨Nat.le_refl 0, hb0⟩]
    have := h.shown 0 hpad
    rw [←
      getD_in (blankRow v.cols v.pen) #[]
        (by
          rw [hr.main.1]; omega)] at this
    exact this

/-! ### Scrolling down -/

theorem scrollDown_grid (v : Vt) (top bot : Nat) (htb : top ≤ bot) (hbot : bot < v.grid.size)
    (j : Nat) :
    (v.scrollDownIn top bot).grid.getD j #[] =
      if j = top then blankRow v.cols v.pen
      else if top < j ∧ j ≤ bot then v.grid.getD (j - 1) #[] else v.grid.getD j #[] := by
  have hg :
    (v.scrollDownIn top bot).grid =
      ((List.range (bot - top)).foldl
            (fun g i => g.setIfInBounds (bot - i) (v.getRow (bot - i - 1))) v.grid).setIfInBounds
        top (blankRow v.cols v.pen) :=
    rfl
  rw [hg, getD_setIfInBounds', size_foldl_set,
    foldl_set_bwd v.grid bot (bot - top) (by omega) (fun j => v.getRow (j - 1))]
  by_cases h1 : j = top
  · rw [ite_eq_left (show j = top ∧ top < v.grid.size from ⟨h1, by omega⟩), ite_eq_left h1]
  · rw [ite_eq_right (show ¬(j = top ∧ top < v.grid.size) from fun h => h1 h.1), ite_eq_right h1]
    by_cases h2 : top < j ∧ j ≤ bot
    · rw [ite_eq_left (show bot + 1 - (bot - top) ≤ j ∧ j ≤ bot ∧ j < v.grid.size by omega),
        ite_eq_left h2]
      exact getD_in _ _ (by omega)
    · rw [ite_eq_right (show ¬(bot + 1 - (bot - top) ≤ j ∧ j ≤ bot ∧ j < v.grid.size) by omega),
        ite_eq_right h2]

theorem historyOf_soften_and (r : Ring) (c : Bool) :
    historyOf (r.softenNewest (c && r.newestPadded)) =
      if c then Ref.unpadNewest (historyOf r) else historyOf r := by
  cases c
  · rfl
  · exact historyOf_softenNewest r

/-- A scroll down keeps every padded end. -/
theorem PadsOk.scrollDownIn {v : Vt} (h : PadsOk v) (hr : Renderable v) {top bot : Nat}
    (htb : top ≤ bot) (hbot : bot < v.rows) : PadsOk (v.scrollDownIn top bot) := by
  have hs : v.grid.size = v.rows := hr.main.1
  have hgrid := scrollDown_grid v top bot htb (by omega)
  have hH :
    historyOf (v.scrollDownIn top bot).sb =
      if top == 0 && v.altGrid.isNone then Ref.unpadNewest (historyOf v.sb) else historyOf v.sb :=
    historyOf_soften_and v.sb _
  refine ⟨?_, ?_, fun i hp => ?_, fun hn => ?_, fun g s hgs => ?_, h.kept⟩
  · rw [hH]
    split
    · exact h.hist.linked.unpadNewest.padsBefore
    · exact h.hist
  · rw [hH]
    split
    · exact h.heads.unpadNewest
    · exact h.heads
  · have hp' : endOf (endsBy v.rows _) v.rows i = .padded := hp
    rw [endOf_endsBy] at hp'
    split at hp'
    · rw [hgrid i, hgrid (i + 1)]
      by_cases h1 : top < i ∧ i < bot
      · rw [ite_eq_left h1] at hp'
        rw [ite_eq_right (show ¬(i = top) by omega), ite_eq_left (show top < i ∧ i ≤ bot by omega),
          ite_eq_right (show ¬(i + 1 = top) by omega),
          ite_eq_left (show top < i + 1 ∧ i + 1 ≤ bot by omega)]
        have hsh := h.shown (i - 1) hp'
        rw [show i - 1 + 1 = i by omega] at hsh
        rw [show i + 1 - 1 = i by omega]
        exact hsh
      · rw [ite_eq_right h1] at hp'
        by_cases h2 : top ≤ i ∧ i ≤ bot
        · rw [ite_eq_left h2] at hp'
          exact absurd hp' (by decide)
        · rw [ite_eq_right h2] at hp'
          by_cases h3 : i + 1 = top
          · rw [ite_eq_left h3] at hp'
            exact absurd hp' (unpadded_ne _)
          · rw [ite_eq_right h3] at hp'
            rw [ite_eq_right (show ¬(i = top) by omega),
              ite_eq_right (show ¬(top < i ∧ i ≤ bot) by omega), ite_eq_right h3,
              ite_eq_right (show ¬(top < i + 1 ∧ i + 1 ≤ bot) by omega)]
            exact h.shown i hp'
    · exact absurd hp' (by decide)
  · have hn' : v.altGrid = none := hn
    rw [hH]
    by_cases ht : top = 0
    · rw [ite_eq_left (show (top == 0 && v.altGrid.isNone) = true by simp [ht, hn'])]
      exact joins_unpadNewest _ _
    · rw [ite_eq_right (show ¬((top == 0 && v.altGrid.isNone) = true) by simp [ht])]
      rw [hgrid 0, ite_eq_right (show ¬(0 = top) by omega),
        ite_eq_right (show ¬(top < 0 ∧ 0 ≤ bot) by omega)]
      exact h.joint hn'
  · have hgs' : v.altGrid = some (g, s) := hgs
    rw [hH, ite_eq_right (show ¬((top == 0 && v.altGrid.isNone) = true) by simp [hgs'])]
    exact h.stash g s hgs'

/-! ### Line feeds -/

theorem PadsOk.lineFeed {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) :
    PadsOk v.lineFeed := by
  have h1 : PadsOk v.clearPending := h.of_view rfl
  unfold Vt.lineFeed
  dsimp only
  split
  · exact
      h1.scrollUpIn (Good.clearPending hg) (renderable_clearPending hr) hg.topLe hg.botLt true
        fun _ _ => hg.region
  · split
    · exact h1.of_view rfl
    · exact h1

theorem PadsOk.reverseIndex {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) :
    PadsOk v.reverseIndex := by
  have h1 : PadsOk v.clearPending := h.of_view rfl
  unfold Vt.reverseIndex
  dsimp only
  split
  · exact h1.scrollDownIn (renderable_clearPending hr) hg.topLe hg.botLt
  · exact h1.of_view rfl

theorem cursor_lineFeed_y (v : Vt) :
    v.lineFeed.cursor.y =
      if v.cursor.y = v.bot then v.cursor.y
      else if v.cursor.y + 1 < v.rows then v.cursor.y + 1 else v.cursor.y := by
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  by_cases h1 : v.cursor.y = v.bot
  · rw [ite_eq_left (show (v.cursor.y == v.bot) = true by simp [h1]), ite_eq_left h1]
    rfl
  · rw [ite_eq_right (show ¬((v.cursor.y == v.bot) = true) by simp [h1]), ite_eq_right h1]
    split <;> rfl

/-- A wrap ending its row otherwise than padded keeps every padded end. -/
theorem PadsOk.wrapEnding {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) {e : End}
    (he : e ≠ .padded) : PadsOk (v.wrapEnding e) := by
  have hc : PadsOk v.carriageReturn := h.of_view rfl
  have hcg := Good.carriageReturn hg
  have hcr := renderable_carriageReturn hr
  have hl := hc.lineFeed hcg hcr
  unfold Vt.wrapEnding
  split
  · split
    · exact hl.setEnd _ he
    · exact hc.scrollUpPush_soft hcg hcr hg.topLe hg.botLt true he
  · split
    · exact hl.setEnd _ he
    · exact hl

/-- A wrap keeps every padded end but the one above the row it moves to, or, at the main screen's
top, the history's joint with it. -/
theorem PadsOk.wrapEnding_but {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (e : End) :
    PadsBut (v.wrapEnding e).cursor.y (v.wrapEnding e) := by
  have hc : PadsOk v.carriageReturn := h.of_view rfl
  have hcg := Good.carriageReturn hg
  have hcr := renderable_carriageReturn hr
  have hl := hc.lineFeed hcg hcr
  unfold Vt.wrapEnding
  split
  · rename_i hy
    have hy' : v.cursor.y = v.bot := by simpa using hy
    split
    · have hcy : (v.carriageReturn.lineFeed.setEnd (v.bot - 1) e).cursor.y = v.bot - 1 + 1 := by
        show v.carriageReturn.lineFeed.cursor.y = _
        rw [cursor_lineFeed_y]
        show (if v.cursor.y = v.bot then v.cursor.y else _) = _
        rw [ite_eq_left hy']
        omega
      rw [hcy]
      exact hl.setEnd_but _ _
    · rename_i htb
      have hcy : (v.carriageReturn.scrollUpPush v.top v.bot true e).cursor.y = v.top := by
        show v.cursor.y = v.top
        have := hg.topLe
        omega
      rw [hcy]
      exact hc.scrollUpPush_but hcg hcr hg.topLe hg.botLt true e
  · split
    · rename_i hy hlt
      have hy' : v.cursor.y ≠ v.bot := by simpa using hy
      have hcy : (v.carriageReturn.lineFeed.setEnd v.cursor.y e).cursor.y = v.cursor.y + 1 := by
        show v.carriageReturn.lineFeed.cursor.y = _
        rw [cursor_lineFeed_y]
        show
          (if v.cursor.y = v.bot then v.cursor.y
            else if v.cursor.y + 1 < v.rows then v.cursor.y + 1 else v.cursor.y) =
            _
        rw [ite_eq_right hy', ite_eq_left hlt]
      rw [hcy]
      exact hl.setEnd_but _ _
    · exact hl.but _

theorem PadsOk.printWrap {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) :
    PadsOk v.printWrap := by
  unfold Vt.printWrap
  split
  · split
    · exact h.wrapEnding hg hr (by decide)
    · exact h
  · exact h.of_view rfl

/-! ### Writing cells -/

theorem erased_pad (p : Pen) : Cell.erased p = Ref.blank (Cell.erased p).pen := rfl

/-- A row keeps a pad before a row once it keeps its width and its last cell, or once its last
cell is a pad. -/
theorem padsBefore_of_last {row row' next : Row} (h : Ref.padsBefore row next = true)
    (hs : row'.size = row.size)
    (hl :
      row'.getD (row.size - 1) default = row.getD (row.size - 1) default ∨
        row'.getD (row.size - 1) default = Ref.blank (row'.getD (row.size - 1) default).pen) :
    Ref.padsBefore row' next = true := by
  obtain ⟨h1, h2, h3⟩ := (padsBefore_iff _ _).mp h
  refine (padsBefore_iff _ _).mpr ⟨by omega, ?_, h3⟩
  rw [hs]
  rcases hl with hl | hl
  · rw [hl]; exact h2
  · exact hl

/-- The pad of a row that keeps one is one column wide. -/
theorem pad_width {row next : Row} (h : Ref.padsBefore row next = true) :
    (row.at (row.size - 1)).width = 1 := by
  obtain ⟨-, h2, -⟩ := (padsBefore_iff _ _).mp h
  show (row.getD (row.size - 1) default).width = 1
  rw [h2]
  rfl

theorem size_putCell (v : Vt) (x y : Nat) (c : Cell) :
    (v.putCell x y c).grid.size = v.grid.size := by
  rw [putCell_eq]
  exact Array.size_setIfInBounds

theorem size_mendRow (v : Vt) (x y : Nat) : (v.mendRow x y).grid.size = v.grid.size := by
  rw [mendRow_eq]
  exact Array.size_setIfInBounds

theorem getD_putCell (v : Vt) (x y : Nat) (c : Cell) (hy : y < v.grid.size) (i : Nat) :
    (v.putCell x y c).grid.getD i #[] =
      if i = y then (v.grid.getD y #[]).setIfInBounds x c else v.grid.getD i #[] := by
  rw [putCell_eq]
  show
    (v.grid.setIfInBounds y ((v.grid.getD y (blankRow v.cols v.pen)).setIfInBounds x c)).getD i
        #[] =
      _
  rw [getD_setIfInBounds', getD_in (blankRow v.cols v.pen) #[] hy]
  by_cases hi : i = y
  · rw [ite_eq_left (show i = y ∧ y < v.grid.size from ⟨hi, hy⟩), ite_eq_left hi]
  · rw [ite_eq_right (show ¬(i = y ∧ y < v.grid.size) from fun h => hi h.1), ite_eq_right hi]

theorem getD_mendRow (v : Vt) (x y : Nat) (hy : y < v.grid.size) (i : Nat) :
    (v.mendRow x y).grid.getD i #[] =
      if i = y then (v.grid.getD y #[]).mendNear x else v.grid.getD i #[] := by
  rw [mendRow_eq]
  show (v.grid.setIfInBounds y ((v.grid.getD y (blankRow v.cols v.pen)).mendNear x)).getD i #[] = _
  rw [getD_setIfInBounds', getD_in (blankRow v.cols v.pen) #[] hy]
  by_cases hi : i = y
  · rw [ite_eq_left (show i = y ∧ y < v.grid.size from ⟨hi, hy⟩), ite_eq_left hi]
  · rw [ite_eq_right (show ¬(i = y ∧ y < v.grid.size) from fun h => hi h.1), ite_eq_right hi]

theorem getD_putMend (v : Vt) (x y x0 : Nat) (c : Cell) (hy : y < v.grid.size) (i : Nat) :
    ((v.putCell x y c).mendRow x0 y).grid.getD i #[] =
      if i = y then Row.mendNear ((v.grid.getD y #[]).setIfInBounds x c) x0
      else v.grid.getD i #[] := by
  rw [getD_mendRow _ _ _
      (by
        rw [size_putCell]; exact hy),
    getD_putCell _ _ _ _ hy, getD_putCell _ _ _ _ hy, ite_eq_left rfl]
  by_cases hi : i = y
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]

theorem at_set_ne (row : Row) (x j : Nat) (c : Cell) (h : j ≠ x) :
    Row.at (row.setIfInBounds x c) j = row.at j := getD_set_ne _ _ _ _ _ h

/-- A row keeps its pad through a write to another cell. -/
theorem padsBefore_set {row next : Row} (h : Ref.padsBefore row next = true) {x : Nat} (c : Cell)
    (hx : x ≠ row.size - 1) : Ref.padsBefore (row.setIfInBounds x c) next = true :=
  padsBefore_of_last h (by rw [Array.size_setIfInBounds]) (.inl (at_set_ne _ _ _ _ (Ne.symm hx)))

/-- A row keeps its pad through a print's repair. -/
theorem padsBefore_mend {row next : Row} (h : Ref.padsBefore row next = true) (x0 : Nat) :
    Ref.padsBefore (Row.mendNear row x0) next = true := by
  have e : Row.at (Row.mendNear row x0) (row.size - 1) = Row.at row (row.size - 1) :=
    mend_keeps_narrow row (row.size - 1) (pad_width h)
  exact padsBefore_of_last h (size_mendNear _ _) (.inl e)

/-- Erasing a row's last cell keeps its pad. -/
theorem padsBefore_eraseLast {cols : Nat} {row next : Row} (hrow : row.size = cols)
    (h : Ref.padsBefore row next = true) {x : Nat} (hx : x + 1 = cols) (p : Pen) :
    Ref.padsBefore (Row.mendNear (row.setIfInBounds x (Cell.erased p)) x) next = true := by
  have hset : Row.at (row.setIfInBounds x (Cell.erased p)) x = Cell.erased p :=
    getD_set_self _ _ _ _ (by omega)
  have h1 : (Row.at (row.setIfInBounds x (Cell.erased p)) x).width = 1 := by
    rw [hset]
    rfl
  have hlast : Row.at (Row.mendNear (row.setIfInBounds x (Cell.erased p)) x) x = Cell.erased p := by
    rw [mend_keeps_narrow _ _ h1, hset]
  refine padsBefore_of_last h (by rw [size_mendNear, Array.size_setIfInBounds]) (.inr ?_)
  rw [show row.size - 1 = x by omega]
  show
    Row.at (Row.mendNear (row.setIfInBounds x (Cell.erased p)) x) x =
      Ref.blank (Row.at (Row.mendNear (row.setIfInBounds x (Cell.erased p)) x) x).pen
  rw [hlast]
  exact erased_pad p

/-- A row whose pairs are whole has no half pair. -/
theorem whole_of_rowOk {cols : Nat} {row : Row} (h : RowOk cols row) (x : Nat) :
    row.halfPair x = false :=
  (halfPair_eq_false_iff row x).mpr
    ⟨fun h2 => by
      rw [(h.pairs x).1 h2]; rfl, (h.pairs x).2⟩

theorem whole_of_widths {row row' : Row} (hw : ∀ x, (row'.at x).width = (row.at x).width)
    (h : ∀ x, row.halfPair x = false) (x : Nat) : row'.halfPair x = false := by
  rw [halfPair_congr x (hw (x - 1)) (hw x) (hw (x + 1))]
  exact h x

/-- A repair of a row without half pairs keeps every width. -/
theorem widths_foldl_mendAt :
    ∀ (l : List Nat) (row : Row),
      (∀ x, row.halfPair x = false) →
        ∀ x, ((l.foldl (fun r j => Row.mendAt r j) row).at x).width = (row.at x).width
  | [], _, _, _ => rfl
  | j :: l, row, h, x => by
    rw [List.foldl_cons]
    have hw : ∀ x, ((Row.mendAt row j).at x).width = (row.at x).width := fun x =>
      width_mendAt_of_whole row j x (h j)
    rw [widths_foldl_mendAt l _ (whole_of_widths hw h) x, hw x]

theorem widths_set_same (row : Row) (i : Nat) (c : Cell) (hc : c.width = (row.at i).width)
    (x : Nat) : (Row.at (row.setIfInBounds i c) x).width = (row.at x).width := by
  by_cases hx : x = i
  · rw [hx]
    by_cases hi : i < row.size
    · rw [show Row.at (row.setIfInBounds i c) i = c from getD_set_self _ _ _ _ hi]
      exact hc
    · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]
  · rw [at_set_ne _ _ _ _ hx]

/-- A mark that keeps the width of the cell it marks, and the repair after it, keep the width of
the row's head. -/
theorem head_mark {cols : Nat} (row : Row) (hrow : RowOk cols row) (cx : Nat) (C : Cell)
    (hC : C.width = (row.at cx).width) (x0 : Nat) :
    ((Row.mendNear (row.setIfInBounds cx C) x0).at 0).width = (row.at 0).width := by
  have hw := widths_set_same row cx C hC
  rw [mendNear_eq_foldl, widths_foldl_mendAt _ _ (whole_of_widths hw (whole_of_rowOk hrow)) 0, hw 0]

/-- The fields `PadsOk` reads but the grid and how its rows end. -/
abbrev restView (v : Vt) := (v.rows, v.sb, v.altGrid, v.altKept, v.stashEnds, v.keptEnds)

theorem RowOnly.of_rest {y : Nat} {v w : Vt} (e : restView w = restView v)
    (hg : ∀ i, i ≠ y → w.grid.getD i #[] = v.grid.getD i #[])
    (he : ∀ i, i ≠ y → endOf w.ends v.rows i = endOf v.ends v.rows i)
    (ht :
      endOf w.ends v.rows y = .padded →
        endOf v.ends v.rows y = .padded ∧
          ∀ next,
            Ref.padsBefore (v.grid.getD y #[]) next = true →
              Ref.padsBefore (w.grid.getD y #[]) next = true) :
    RowOnly y v w := by
  simp only [restView, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  exact ⟨e1, e2, e3, e4, e5, e6, hg, he, ht⟩

theorem rest_printShift (v : Vt) (w : Nat) : restView (v.printShift w) = restView v := by
  unfold Vt.printShift
  dsimp only
  split <;> rfl

theorem rest_printPut (v : Vt) (c : Char) (w : Nat) : restView (v.printPut c w) = restView v := by
  unfold Vt.printPut
  dsimp only
  repeat' split
  all_goals rfl

theorem rest_printAdvance (v : Vt) (w : Nat) : restView (v.printAdvance w) = restView v := by
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

theorem cursorOf_printShift (v : Vt) (w : Nat) : (v.printShift w).cursor = v.cursor := by
  unfold Vt.printShift
  dsimp only
  split <;> rfl

theorem cursorOf_printPut (v : Vt) (c : Char) (w : Nat) : (v.printPut c w).cursor = v.cursor := by
  unfold Vt.printPut
  dsimp only
  repeat' split
  all_goals rfl

theorem grid_printAdvance (v : Vt) (w : Nat) : (v.printAdvance w).grid = v.grid := by
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

theorem ends_printAdvance (v : Vt) (w : Nat) : (v.printAdvance w).ends = (v.printEnds w).ends := by
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

theorem size_printShift (v : Vt) (w : Nat) : (v.printShift w).grid.size = v.grid.size := by
  unfold Vt.printShift
  dsimp only
  split
  · show (v.grid.setIfInBounds v.cursor.y _).size = _
    rw [Array.size_setIfInBounds]
  · rfl

theorem size_printPut (v : Vt) (c : Char) (w : Nat) : (v.printPut c w).grid.size = v.grid.size := by
  unfold Vt.printPut
  dsimp only
  split
  · rw [size_mendRow, size_putCell]
  · split
    · rw [size_mendRow, size_putCell, size_putCell]
    · rw [size_mendRow, size_putCell]

theorem grid_printShift_ne (v : Vt) (w i : Nat) (hi : i ≠ v.cursor.y) :
    (v.printShift w).grid.getD i #[] = v.grid.getD i #[] := by
  unfold Vt.printShift
  dsimp only
  split
  · exact getD_set_ne _ _ _ _ _ hi
  · rfl

theorem grid_printPut_ne (v : Vt) (c : Char) (w i : Nat) (hy : v.cursor.y < v.grid.size)
    (hi : i ≠ v.cursor.y) : (v.printPut c w).grid.getD i #[] = v.grid.getD i #[] := by
  unfold Vt.printPut
  dsimp only
  split
  · rw [getD_putMend _ _ _ _ _ hy, ite_eq_right hi]
  · split
    · have h1 :
        v.cursor.y <
          (v.putCell v.cursor.x v.cursor.y
              { base := c, marks := [], width := w, pen := v.pen }).grid.size := by
        rw [size_putCell]
        exact hy
      rw [getD_putMend _ _ _ _ _ h1, ite_eq_right hi, getD_putCell _ _ _ _ hy, ite_eq_right hi]
    · rw [getD_putMend _ _ _ _ _ hy, ite_eq_right hi]

/-- How the rows end after a print's stages is how `printEnds` ends them. -/
theorem ends_stages (v : Vt) (c : Char) (w : Nat) :
    (((v.printShift w).printPut c w).printAdvance w).ends = (v.printEnds w).ends := by
  rw [ends_printAdvance, frame_printPut, frame_printShift]
  rfl

/-- A print's write, after its wraps, changes only the cursor's row, which keeps a pad it ends
with. -/
theorem rowOnly_printStages {v : Vt} (hg : Good v) (hr : Renderable v) (c : Char) {w : Nat}
    (hw : 0 < w) : RowOnly v.cursor.y v (((v.printShift w).printPut c w).printAdvance w) := by
  have hy : v.cursor.y < v.grid.size := by
    rw [hr.main.1]
    exact hg.curY
  have hrow : RowOk v.cols (v.grid.getD v.cursor.y #[]) := by
    rw [getD_in #[] (blankRow v.cols {}) hy]
    exact hr.main.2 _
  have hcs := cursorOf_printShift v w
  have hss := size_printShift v w
  refine
    RowOnly.of_rest
      ((rest_printAdvance _ _).trans ((rest_printPut _ _ _).trans (rest_printShift _ _)))
      (fun i hi => ?_) (fun i hi => ?_) (fun hp => ?_)
  · rw [grid_printAdvance,
      grid_printPut_ne _ _ _ _
        (by
          rw [hcs, hss]; exact hy)
        (by
          rw [hcs]; exact hi),
      grid_printShift_ne _ _ _ hi]
  · rw [ends_stages]
    show endOf (if _ then _ else _) v.rows i = _
    split
    · rw [endOf_setEndAt, ite_eq_right (fun h => hi h.1)]
    · rfl
  · rw [ends_stages] at hp
    have hp' :
      endOf
          (if (v.modes.insert || v.cursor.x + w ≥ v.cols) && v.rowEnd v.cursor.y == .padded then
            setEndAt v.ends v.cursor.y .soft
          else v.ends)
          v.rows v.cursor.y =
        .padded :=
      hp
    split at hp'
    · rw [endOf_setEndAt] at hp'
      split at hp'
      · exact absurd hp' (by decide)
      · rename_i hc
        exact absurd ⟨rfl, endOf_lt hp'⟩ hc
    · rename_i hc
      refine ⟨hp', fun next hn => ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      have hb : (v.rowEnd v.cursor.y == End.padded) = true := by
        rw [show v.rowEnd v.cursor.y = .padded from hp']
        rfl
      have hins : v.modes.insert = false := by
        cases hi : v.modes.insert
        · rfl
        · exact absurd ⟨.inl hi, hb⟩ hc
      have hx : v.cursor.x + w < v.cols := Nat.lt_of_not_le fun hle => hc ⟨.inr hle, hb⟩
      have hsh : v.printShift w = v := by
        unfold Vt.printShift
        simp only [hins, Bool.false_eq_true, ↓reduceIte]
      rw [grid_printAdvance, hsh]
      unfold Vt.printPut
      dsimp only
      split
      · rename_i hc2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
        obtain ⟨hw2, hx1⟩ := hc2
        omega
      · split
        · rename_i hw2
          have hw2' : w = 2 := by simpa using hw2
          have h1 :
            v.cursor.y <
              (v.putCell v.cursor.x v.cursor.y
                  { base := c, marks := [], width := w, pen := v.pen }).grid.size := by
            rw [size_putCell]
            exact hy
          rw [getD_putMend _ _ _ _ _ h1, ite_eq_left rfl, getD_putCell _ _ _ _ hy, ite_eq_left rfl]
          exact
            padsBefore_mend
              (padsBefore_set
                (padsBefore_set hn _
                  (by
                    rw [hrow.size]; omega))
                _
                (by
                  rw [Array.size_setIfInBounds, hrow.size]; omega))
              _
        · rw [getD_putMend _ _ _ _ _ hy, ite_eq_left rfl]
          exact
            padsBefore_mend
              (padsBefore_set hn _
                (by
                  rw [hrow.size]; omega))
              _

/-- An early wrap's write changes only the cursor's row, whose last cell it erases into a pad in
pen `p`. -/
theorem rowOnly_eraseLast {v : Vt} (hg : Good v) (hr : Renderable v) (hx : v.cursor.x + 1 ≥ v.cols)
    (p : Pen) :
    RowOnly v.cursor.y v
      ((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y) := by
  have hy : v.cursor.y < v.grid.size := by
    rw [hr.main.1]
    exact hg.curY
  have hrow : RowOk v.cols (v.grid.getD v.cursor.y #[]) := by
    rw [getD_in #[] (blankRow v.cols {}) hy]
    exact hr.main.2 _
  refine
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ?_, fun _ _ => rfl, fun hp =>
      ⟨hp, fun next hn => ?_⟩⟩
  · rw [getD_putMend _ _ _ _ _ hy, ite_eq_right hi]
  · rw [getD_putMend _ _ _ _ _ hy, ite_eq_left rfl]
    have := hg.curX
    exact padsBefore_eraseLast hrow.size hn (by omega) p

/-- An early wrap from the last column (`Vt.wrapEarly`) keeps every padded end but the one above
the row it moves to, or, at the main screen's top, the history's joint with it. -/
theorem PadsOk.wrapEarly_but {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (p : Pen)
    (hx1 : v.cursor.x + 1 ≥ v.cols) : PadsBut (v.wrapEarly p).cursor.y (v.wrapEarly p) := by
  have hm :
    Renderable ((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y) :=
    renderable_write_mend hr v.cursor.x v.cursor.y
      (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased p))
      (gridOkExcept_putCell (gridOkExcept_of_gridOk _ hr.main) _ _ (cellOk_erased p))
      (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  have hu :=
    ((h.but v.cursor.y).rowOnly (rowOnly_eraseLast hg hr hx1 p)).unpad
      (by
        rw [size_mendRow, size_putCell]; exact hr.main.1)
      hg.rowsPos
  exact
    hu.wrapEnding_but (Good.unpadAbove _ _ (Good.mendRow _ _ (Good.putCell _ _ _ hg)))
      (renderable_unpadAbove hm _ _) .padded

/-- The early wide wrap keeps every padded end but the one above the row it moves to, or, at the
main screen's top, the history's joint with it. -/
theorem PadsOk.printWideWrap_but {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (w : Nat) : PadsBut (v.printWideWrap w).cursor.y (v.printWideWrap w) := by
  unfold Vt.printWideWrap
  split
  · rename_i hc
    have hx1 : v.cursor.x + 1 ≥ v.cols := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.2
    exact h.wrapEarly_but hg hr v.pen hx1
  · exact h.but _

/-- A print's stages after its wraps keep every padded end, once the row above the cursor's, or the
history's newest row, ends padded only before a glyph of two columns (`unpadAbove`). -/
theorem PadsBut.printStages {u : Vt} (h : PadsBut u.cursor.y u) (hg : Good u) (hr : Renderable u)
    (c : Char) {w : Nat} (hw : 0 < w) :
    PadsOk
      ((((u.printShift w).printPut c w).printAdvance w).unpadAbove
        (((u.printShift w).printPut c w).printAdvance w).cursor.y) := by
  have m := rowOnly_printStages hg hr c hw
  have hcy : (((u.printShift w).printPut c w).printAdvance w).cursor.y = u.cursor.y := by
    rw [cursorY_printAdvance, cursorOf_printPut, cursorOf_printShift]
  rw [hcy]
  refine (h.rowOnly m).unpad ?_ ?_
  · rw [grid_printAdvance, size_printPut, size_printShift, m.rows]
    exact hr.main.1
  · rw [m.rows]
    exact hg.rowsPos

/-- A glyph of two columns laid at the cursor (`Vt.layWide`) keeps every padded end, once the row
above the cursor's, or the history's newest row, ends padded only before a glyph of two columns
(`unpadAbove`). -/
theorem PadsBut.layWide {v : Vt} (h : PadsBut v.cursor.y v) (hg : Good v) (hr : Renderable v)
    (g : Cell) : PadsOk (v.layWide g) := by
  have hy : v.cursor.y < v.grid.size := by
    rw [hr.main.1]
    exact hg.curY
  have hrow : RowOk v.cols (v.grid.getD v.cursor.y #[]) := by
    rw [getD_in #[] (blankRow v.cols {}) hy]
    exact hr.main.2 _
  have h1 : v.cursor.y < (v.putCell v.cursor.x v.cursor.y g).grid.size := by
    rw [size_putCell]
    exact hy
  have hgr :
    ∀ i,
      i ≠ v.cursor.y →
        (((v.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y
                    (Cell.shadow g)).mendRow
                v.cursor.x v.cursor.y).grid.getD
            i #[] =
          v.grid.getD i #[] :=
    fun i hi => by
    rw [getD_putMend _ _ _ _ _ h1, ite_eq_right hi, getD_putCell _ _ _ _ hy, ite_eq_right hi]
  have hs :
    (((v.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y
              (Cell.shadow g)).mendRow
          v.cursor.x v.cursor.y).grid.size =
      v.rows := by
    rw [size_mendRow, size_putCell, size_putCell]
    exact hr.main.1
  unfold Vt.layWide
  dsimp only
  split
  · refine
      PadsBut.unpad (h.rowOnly (RowOnly.of_rest (by rfl) hgr (fun i hi => ?_) fun hp => ?_)) hs
        hg.rowsPos
    · show endOf (if _ then _ else _) v.rows i = _
      split
      · rw [endOf_setEndAt, ite_eq_right (fun h => hi h.1)]
      · rfl
    · exfalso
      have hp' :
        endOf (if v.rowEnd v.cursor.y == .padded then setEndAt v.ends v.cursor.y .soft else v.ends)
            v.rows v.cursor.y =
          .padded :=
        hp
      split at hp'
      · rw [endOf_setEndAt] at hp'
        split at hp'
        · exact absurd hp' (by decide)
        · rename_i hc
          exact absurd ⟨rfl, endOf_lt hp'⟩ hc
      · rename_i hc
        exact
          hc
            (by
              rw [show v.rowEnd v.cursor.y = .padded from hp']; rfl)
  · rename_i hlt
    refine
      PadsBut.unpad
        (h.rowOnly
          (RowOnly.of_rest (by rfl) hgr (fun _ _ => rfl) fun hp => ⟨hp, fun next hn => ?_⟩))
        hs hg.rowsPos
    show
      Ref.padsBefore
          ((((v.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y
                    (Cell.shadow g)).mendRow
                v.cursor.x v.cursor.y).grid.getD
            v.cursor.y #[])
          next =
        true
    rw [getD_putMend _ _ _ _ _ h1, ite_eq_left rfl, getD_putCell _ _ _ _ hy, ite_eq_left rfl]
    exact
      padsBefore_mend
        (padsBefore_set
          (padsBefore_set hn _
            (by
              rw [hrow.size]; omega))
          _
          (by
            rw [Array.size_setIfInBounds, hrow.size]; omega))
        _

/-- A mark that widens its glyph (`Vt.printWiden`) keeps every padded end. -/
theorem PadsOk.printWiden {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (c : Char) :
    PadsOk (v.printWiden c) := by
  have hw :
    PadsOk
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    h.of_view rfl
  have gw :
    Good
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    Good.set_cursor v _ (Good.markCol_lt hg) hg.curY hg.originIn (Good.pend_of_false rfl)
      (Good.arm_of_false rfl) hg
  have rw' :
    Renderable
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    renderable_congr hr rfl rfl rfl rfl rfl
  unfold Vt.printWiden
  dsimp only
  split
  · exact (hw.but _).layWide gw rw' _
  · split
    · rename_i h1 _
      exact
        (hw.wrapEarly_but gw rw' _
              (by
                show v.markCol + 1 ≥ v.cols
                omega)).layWide
          (Good.wrapEarly _ gw) (renderable_wrapEarly rw' _) _
    · exact h

/-- The column a mark attaches to (`Vt.printMark`). -/
def markColOf (v : Vt) : Nat :=
  let cx0 := if v.cursor.pending then v.cursor.x else v.cursor.x - 1
  if (v.getCell cx0 v.cursor.y).width == 0 && cx0 != 0 then cx0 - 1 else cx0

/-- A mark on column `cx` (`Vt.printMark`). -/
def markAtCol (v : Vt) (cx : Nat) (ch : Char) : Vt :=
  if (v.getCell cx v.cursor.y).marks.length ≥ 8 then v
  else
    {
      (v.putCell cx v.cursor.y
            { v.getCell cx v.cursor.y with
              marks := (v.getCell cx v.cursor.y).marks ++ [ch] }).mendRow
        cx v.cursor.y with
      ends :=
        if cx + 1 ≥ v.cols && v.rowEnd v.cursor.y == .padded then setEndAt v.ends v.cursor.y .soft
        else v.ends }

theorem printMark_eq (v : Vt) (ch : Char) : v.printMark ch = markAtCol v (markColOf v) ch := rfl

/-- A mark keeps every padded end. -/
theorem PadsOk.addMark {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (cx : Nat)
    (C : Cell) (hC : C.width = (v.getCell cx v.cursor.y).width) :
    PadsOk
      { (v.putCell cx v.cursor.y C).mendRow cx v.cursor.y with
        ends :=
          if cx + 1 ≥ v.cols && v.rowEnd v.cursor.y == .padded then setEndAt v.ends v.cursor.y .soft
          else v.ends } := by
  have hy : v.cursor.y < v.grid.size := by
    rw [hr.main.1]
    exact hg.curY
  have hrow : RowOk v.cols (v.grid.getD v.cursor.y #[]) := by
    rw [getD_in #[] (blankRow v.cols {}) hy]
    exact hr.main.2 _
  have hcell : v.getCell cx v.cursor.y = (v.grid.getD v.cursor.y #[]).getD cx default := by
    show (v.grid.getD v.cursor.y (blankRow v.cols v.pen)).getD cx default = _
    rw [getD_in (blankRow v.cols v.pen) #[] hy]
  refine
    h.rowOnly (y := v.cursor.y)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ?_, fun i hi => ?_, fun hp => ?_⟩ ?_
  · show ((v.putCell cx v.cursor.y C).mendRow cx v.cursor.y).grid.getD i #[] = _
    rw [getD_putMend _ _ _ _ _ hy, ite_eq_right hi]
  · show endOf (if _ then _ else _) v.rows i = _
    split
    · rw [endOf_setEndAt, ite_eq_right (fun h => hi h.1)]
    · rfl
  · have hp' :
      endOf
          (if cx + 1 ≥ v.cols && v.rowEnd v.cursor.y == .padded then
            setEndAt v.ends v.cursor.y .soft
          else v.ends)
          v.rows v.cursor.y =
        .padded :=
      hp
    split at hp'
    · rw [endOf_setEndAt] at hp'
      split at hp'
      · exact absurd hp' (by decide)
      · rename_i hc
        exact absurd ⟨rfl, endOf_lt hp'⟩ hc
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hb : (v.rowEnd v.cursor.y == End.padded) = true := by
        rw [show v.rowEnd v.cursor.y = .padded from hp']
        rfl
      have hcx : cx + 1 < v.cols := Nat.lt_of_not_le fun hle => hc ⟨hle, hb⟩
      refine ⟨hp', fun next hn => ?_⟩
      show
        Ref.padsBefore
            (((v.putCell cx v.cursor.y C).mendRow cx v.cursor.y).grid.getD v.cursor.y #[]) next =
          true
      rw [getD_putMend _ _ _ _ _ hy, ite_eq_left rfl]
      exact
        padsBefore_mend
          (padsBefore_set hn C
            (by
              rw [hrow.size]; omega))
          cx
  · intro hh
    show
      ((((v.putCell cx v.cursor.y C).mendRow cx v.cursor.y).grid.getD v.cursor.y #[]).getD 0
            default).width =
        2
    rw [getD_putMend _ _ _ _ _ hy, ite_eq_left rfl]
    exact (head_mark _ hrow cx C (hC.trans (congrArg Cell.width hcell)) cx).trans hh

theorem PadsOk.mark {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (cx : Nat)
    (ch : Char) : PadsOk (markAtCol v cx ch) := by
  unfold markAtCol
  by_cases hm : (v.getCell cx v.cursor.y).marks.length ≥ 8
  · rw [ite_eq_left hm]
    exact h
  · rw [ite_eq_right hm]
    exact h.addMark hg hr cx _ rfl

theorem PadsOk.printMark {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (ch : Char) :
    PadsOk (v.printMark ch) := by
  rw [printMark_eq]
  exact h.mark hg hr _ ch

/-- **A print keeps every padded end.** -/
theorem PadsOk.print {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (ch : Char) :
    PadsOk (v.print ch) := by
  have hm :
    PadsOk
      (if v.widens (v.printChar ch) = true then v.printWiden (v.printChar ch)
      else v.printMark (v.printChar ch)) := by
    split
    · exact h.printWiden hg hr _
    · exact h.printMark hg hr _
  unfold Vt.print
  dsimp only
  split
  · split
    · exact hm.of_view rfl
    · exact hm
  · rename_i hw0
    have hw : 0 < charWidth (v.printChar ch) := by
      have h0 : charWidth (v.printChar ch) ≠ 0 := fun e =>
        hw0
          (by
            rw [e]; rfl)
      omega
    have g1 := Good.printWrap hg
    have r1 := renderable_printWrap hr
    have h2 := (h.printWrap hg hr).printWideWrap_but g1 r1 (charWidth (v.printChar ch))
    exact
      (h2.printStages (Good.printWideWrap _ g1) (renderable_printWideWrap r1 _) (v.printChar ch)
            hw).of_view
        rfl

/-! ### Erasing, inserting and deleting -/

theorem endOf_setEndAt_ne (es : Array End) (rows y i : Nat) (e : End) (hi : i ≠ y) :
    endOf (setEndAt es y e) rows i = endOf es rows i := by
  rw [endOf_setEndAt, ite_eq_right (fun h => hi h.1)]

theorem endOf_setEndAt_self {es : Array End} {rows y : Nat} {e : End} (he : e ≠ .padded) :
    endOf (setEndAt es y e) rows y ≠ .padded := by
  intro hp
  rw [endOf_setEndAt] at hp
  split at hp
  · exact he hp
  · rename_i hc
    exact hc ⟨rfl, endOf_lt hp⟩

/-- A row set, its end set otherwise than padded, changes only that row. -/
theorem rowOnly_of_ends (v : Vt) (y : Nat) (row : Row) (es : Array End)
    (he : ∀ i, i ≠ y → endOf es v.rows i = endOf v.ends v.rows i)
    (hp : endOf es v.rows y ≠ .padded) :
    RowOnly y v
      { v with
        grid := v.grid.setIfInBounds y row, ends := es } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hi => getD_set_ne _ _ _ _ _ hi, he, fun h => (hp h).elim⟩

/-- A row set, ending padded only where it did and keeping each pad it kept. -/
theorem rowOnly_of_tail (v : Vt) (y : Nat) (row : Row) (es : Array End)
    (he : ∀ i, i ≠ y → endOf es v.rows i = endOf v.ends v.rows i) (hy : y < v.grid.size)
    (ht :
      endOf es v.rows y = .padded →
        endOf v.ends v.rows y = .padded ∧
          ∀ next, Ref.padsBefore (v.grid.getD y #[]) next = true → Ref.padsBefore row next = true) :
    RowOnly y v
      { v with
        grid := v.grid.setIfInBounds y row, ends := es } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hi => getD_set_ne _ _ _ _ _ hi, he, fun hp => ?_⟩
  obtain ⟨h1, h2⟩ := ht hp
  refine ⟨h1, fun next hn => ?_⟩
  show Ref.padsBefore ((v.grid.setIfInBounds y row).getD y #[]) next = true
  rw [getD_set_self _ _ _ _ hy]
  exact h2 next hn

theorem size_setRow {v : Vt} (hr : Renderable v) (y : Nat) (row : Row) (es : Array End) :
    ({ v with
            grid := v.grid.setIfInBounds y row, ends := es } :
          Vt).grid.size =
      ({ v with
            grid := v.grid.setIfInBounds y row, ends := es } :
          Vt).rows := by
  show (v.grid.setIfInBounds y row).size = v.rows
  rw [Array.size_setIfInBounds]
  exact hr.main.1

/-- A change of one row, then rule A at it, keeps every padded end. -/
theorem PadsOk.setRowUnpad {v : Vt} (h : PadsOk v) (hr : Renderable v) {y : Nat} {row : Row}
    {es : Array End} (hy : y < v.rows)
    (m : RowOnly y v { v with grid := v.grid.setIfInBounds y row, ends := es }) :
    PadsOk (Vt.unpadAbove { v with grid := v.grid.setIfInBounds y row, ends := es } y) :=
  ((h.but y).rowOnly m).unpad (size_setRow hr y row es) (show 0 < v.rows by omega)

/-- A whole row's repair keeps its pad. -/
theorem padsBefore_wholeMend {row next : Row} (h : Ref.padsBefore row next = true) :
    Ref.padsBefore (Row.mend row) next = true := by
  have e : Row.at (Row.mend row) (row.size - 1) = Row.at row (row.size - 1) :=
    keeps_narrow_foldl (row.size - 1) _ row (pad_width h)
  exact padsBefore_of_last h (size_mend _) (.inl e)

/-- An erase of columns `[a, b)` that leaves the last keeps the row's pad. -/
theorem padsBefore_eraseFold {row next : Row} (h : Ref.padsBefore row next = true) (a b : Nat)
    (c : Cell) (hL : ¬(a ≤ row.size - 1 ∧ row.size - 1 < b)) :
    Ref.padsBefore ((List.range (b - a)).foldl (fun (r : Row) i => r.setIfInBounds (a + i) c) row)
        next =
      true := by
  have e :
      ((List.range (b - a)).foldl (fun (r : Row) i => r.setIfInBounds (a + i) c) row).getD
          (row.size - 1) default =
        row.getD (row.size - 1) default :=
    getD_foldl_setRange_of_ne (fun _ => c) a default (b - a) row (row.size - 1)
      (fun i hi => by omega)
  exact padsBefore_of_last h (size_foldl_setRange (fun _ => c) a (b - a) row) (.inl e)

/-- **An erase keeps every padded end.** -/
theorem PadsOk.eraseRowSpan {v : Vt} (h : PadsOk v) (hr : Renderable v) {y : Nat} (hy : y < v.rows)
    (a b : Nat) : PadsOk (v.eraseRowSpan y a b) := by
  have hyg : y < v.grid.size := by
    rw [hr.main.1]
    exact hy
  have hrow : RowOk v.cols (v.grid.getD y #[]) := by
    rw [getD_in #[] (blankRow v.cols {}) hyg]
    exact hr.main.2 _
  rw [eraseRowSpan_eq]
  refine h.setRowUnpad hr hy (rowOnly_of_tail v y _ _ (fun i hi => ?_) hyg (fun hp => ?_))
  · split
    · exact endOf_setEndAt_ne _ _ _ _ _ hi
    · rfl
  · split at hp
    · exact absurd hp (endOf_setEndAt_self (by decide))
    · rename_i hc
      refine ⟨hp, fun next hn => ?_⟩
      have hgr : v.getRow y = v.grid.getD y #[] := getD_in _ _ hyg
      rw [hgr]
      exact padsBefore_wholeMend (padsBefore_eraseFold hn a b _ (by rw [hrow.size]; exact hc))

theorem PadsOk.eraseChars {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (n : Nat) :
    PadsOk (v.eraseChars n) := by
  unfold Vt.eraseChars
  exact h.eraseRowSpan hr hg.curY _ _

theorem PadsOk.eraseLine {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (m : Nat) :
    PadsOk (v.eraseLine m) := by
  unfold Vt.eraseLine
  split
  iterate 3 exact h.eraseRowSpan hr hg.curY _ _
  exact h

theorem eraseLine_rows (v : Vt) (m : Nat) : (v.eraseLine m).rows = v.rows := by
  unfold Vt.eraseLine
  split <;> rfl

theorem eraseLine_cursor (v : Vt) (m : Nat) : (v.eraseLine m).cursor = v.cursor := by
  unfold Vt.eraseLine
  split <;> rfl

theorem pads_erase_foldl (f : Nat → Nat) (rows0 : Nat) :
    ∀ (l : List Nat) (u : Vt), (∀ i ∈ l, f i < rows0) → PadsOk u → Renderable u →
      u.rows = rows0 → PadsOk (l.foldl (fun v' i => v'.eraseRowSpan (f i) 0 v'.cols) u)
  | [], _, _, h, _, _ => h
  | i :: l, u, hl, h, hr, hrows =>
    pads_erase_foldl f rows0 l _ (fun j hj => hl j (List.mem_cons.mpr (.inr hj)))
      (h.eraseRowSpan hr (by rw [hrows]; exact hl i (List.mem_cons.mpr (.inl rfl))) _ _)
      (renderable_eraseRowSpan hr _ _ _) hrows

theorem PadsOk.eraseScreen {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (m : Nat) :
    PadsOk (v.eraseScreen m) := by
  unfold Vt.eraseScreen
  split
  · dsimp only
    refine
      pads_erase_foldl (fun i => (v.eraseLine 0).cursor.y + 1 + i) v.rows _ _ (fun i hi => ?_)
        (h.eraseLine hg hr 0) (renderable_eraseLine hr 0) (eraseLine_rows v 0)
    rw [List.mem_range, eraseLine_rows, eraseLine_cursor] at hi
    show (v.eraseLine 0).cursor.y + 1 + i < v.rows
    rw [eraseLine_cursor]
    omega
  · dsimp only
    refine
      pads_erase_foldl (fun y => y) v.rows _ _ (fun i hi => ?_) (h.eraseLine hg hr 1)
        (renderable_eraseLine hr 1) (eraseLine_rows v 1)
    rw [List.mem_range, eraseLine_cursor] at hi
    have := hg.curY
    show i < v.rows
    omega
  · exact pads_erase_foldl (fun y => y) v.rows _ _ (fun i hi => List.mem_range.mp hi) h hr rfl
  · have hH : historyOf ({ v with sb := {} } : Vt).sb = [] := rfl
    refine ⟨?_, ?_, h.shown, fun _ => ?_, fun g s hs => ⟨(h.stash g s hs).1, ?_⟩, h.kept⟩
    · rw [hH]
      exact linked_nil (fun a b => Ref.padsBefore a b = true)
    · rw [hH]
      exact linked_nil _
    · rw [hH]
      intro p hp
      simp at hp
    · rw [hH]
      intro p hp
      simp at hp
  · exact h

theorem PadsOk.deleteChars {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (n : Nat) :
    PadsOk (v.deleteChars n) := by
  unfold Vt.deleteChars
  dsimp only
  exact
    h.setRowUnpad hr hg.curY
      (rowOnly_of_ends _ _ _ _ (fun i hi => endOf_setEndAt_ne _ _ _ _ _ hi)
        (endOf_setEndAt_self (by decide)))

theorem PadsOk.insertChars {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (n : Nat) :
    PadsOk (v.insertChars n) := by
  unfold Vt.insertChars
  dsimp only
  refine h.setRowUnpad hr hg.curY (rowOnly_of_ends _ _ _ _ (fun i hi => ?_) ?_)
  · split
    · exact endOf_setEndAt_ne _ _ _ _ _ hi
    · split
      · exact endOf_setEndAt_ne _ _ _ _ _ hi
      · rfl
  · split
    · exact endOf_setEndAt_self (by decide)
    · split
      · exact endOf_setEndAt_self (by decide)
      · rename_i _ hc
        exact hc

theorem PadsOk.insertLines {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (n : Nat) :
    PadsOk (v.insertLines n) := by
  unfold Vt.insertLines Vt.repeatAtMost
  split
  · exact h
  · rename_i hc
    have hy : v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      omega
    have hb := hg.botLt
    have hf :=
      invariant_foldl (fun u : Vt => PadsOk u ∧ Renderable u ∧ u.rows = v.rows)
        (fun w _ => w.scrollDownIn v.cursor.y v.bot)
        (fun u _ ⟨hu, hru, hrows⟩ =>
          ⟨hu.scrollDownIn hru hy.2 (by omega), renderable_scrollDownIn hru _ _, hrows⟩)
        (List.range (min n (v.bot - v.cursor.y + 1))) v ⟨h, hr, rfl⟩
    exact hf.1.of_view rfl

theorem PadsOk.deleteLines {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (n : Nat) :
    PadsOk (v.deleteLines n) := by
  unfold Vt.deleteLines Vt.repeatAtMost
  split
  · exact h
  · rename_i hc
    have hy : v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      omega
    have hb := hg.botLt
    have hf :=
      invariant_foldl (fun u : Vt => PadsOk u ∧ Good u ∧ Renderable u ∧ u.rows = v.rows)
        (fun w _ => w.scrollUpIn v.cursor.y v.bot false)
        (fun u _ ⟨hu, hgu, hru, hrows⟩ =>
          ⟨hu.scrollUpIn hgu hru hy.2 (by omega) false (fun h => absurd h (by decide)),
            Good.scrollUpIn _ _ _ hgu, renderable_scrollUpIn hru _ _ _, hrows⟩)
        (List.range (min n (v.bot - v.cursor.y + 1))) v ⟨h, hg, hr, rfl⟩
    exact hf.1.of_view rfl

/-! ### The alternate screen and the modes -/

theorem PadsOk.toAlt {v : Vt} (h : PadsOk v) : PadsOk v.toAlt := by
  unfold Vt.toAlt
  split
  · exact h
  · rename_i hn
    have hv : v.altGrid = none := Option.not_isSome_iff_eq_none.mp hn
    refine
      ⟨h.hist, h.heads, h.kept hv, fun hs => (nomatch hs), fun g s hs => ?_, fun hs => (nomatch hs)⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ⟨h.shown, h.joint hv⟩

theorem PadsOk.toMain {v : Vt} (h : PadsOk v) : PadsOk v.toMain := by
  unfold Vt.toMain
  split
  · exact h
  · rename_i g s heq
    exact
      ⟨h.hist, h.heads, (h.stash g s heq).1, fun _ => (h.stash g s heq).2,
        fun _ _ hs => (nomatch hs), fun _ => h.shown⟩

/-- A clear of the alternate screen, the one shown, keeps every padded end. -/
theorem PadsOk.cleared {v : Vt} (h : PadsOk v) (ha : v.altGrid ≠ none) : PadsOk v.cleared :=
  ⟨h.hist, h.heads, fun _ hp => absurd ((endOf_empty _ _).symm.trans hp) (by decide),
    fun hn => absurd hn ha, h.stash, fun hn => absurd hn ha⟩

theorem toAlt_altGrid (v : Vt) : v.toAlt.altGrid ≠ none := by
  unfold Vt.toAlt
  split
  · rename_i hs
    intro hn
    simp [hn] at hs
  · intro hn
    exact nomatch hn

theorem PadsOk.enterAlt {v : Vt} (h : PadsOk v) : PadsOk v.enterAlt :=
  ((h.of_view rfl : PadsOk v.saveCursor).toAlt).cleared (toAlt_altGrid _)

theorem PadsOk.leaveAltClear {v : Vt} (h : PadsOk v) : PadsOk v.leaveAltClear := by
  unfold Vt.leaveAltClear
  split
  · rename_i hs
    exact (h.cleared (by intro hn; simp [hn] at hs)).toMain
  · exact h.toMain

theorem PadsOk.leaveAlt {v : Vt} (h : PadsOk v) : PadsOk v.leaveAlt := h.toMain.of_view rfl

theorem PadsOk.setMode {v : Vt} (h : PadsOk v) (priv : Bool) (n : Nat) (on : Bool) :
    PadsOk (v.setMode priv n on) := by
  unfold Vt.setMode
  split <;> split
  all_goals
    first
    | exact h
    | exact h.of_view rfl
    | (split <;>
        first
        | exact h.toAlt
        | exact h.toMain
        | exact h.enterAlt
        | exact h.leaveAltClear
        | exact h.leaveAlt
        | exact h
        | exact h.of_view rfl)

theorem PadsOk.restoreMode {v : Vt} (h : PadsOk v) (n : Nat) : PadsOk (v.restoreMode n) := by
  unfold Vt.restoreMode
  split
  all_goals
    first
    | exact h.setMode _ _ _
    | exact h.of_view rfl

theorem PadsOk.setModes {v : Vt} (h : PadsOk v) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    PadsOk (v.setModes priv ps on) :=
  setModes_invariant PadsOk priv on ps (fun _ p _ hw => hw.setMode priv p.1 on) v h

/-- `PadsOk` holds of the state RIS leaves. -/
theorem padsOk_reset (v : Vt) :
    PadsOk
      { Vt.init v.cols v.rows with
        title := v.title, bell := v.bell, pushed := v.pushed, taken := v.taken,
        erased := v.erased + 1 } :=
  (padsOk_init v.cols v.rows).of_view rfl

/-! ### Dispatch and the parser -/

/-- The three invariants a byte keeps together: the pads, `Good` and `Renderable`. -/
structure PadsInv (v : Vt) : Prop where
  /-- Every padded end is laid out. -/
  pads : PadsOk v
  /-- The bounds. -/
  good : Good v
  /-- The rows the painter can express. -/
  rend : Renderable v

theorem PadsOk.tab {v : Vt} (h : PadsOk v) : PadsOk v.tab := h.of_view rfl

theorem PadsOk.backTab {v : Vt} (h : PadsOk v) : PadsOk v.backTab := h.of_view rfl

theorem PadsOk.saveMode {v : Vt} (h : PadsOk v) (n : Nat) : PadsOk (v.saveMode n) := h.of_view rfl

theorem PadsInv.scrollUp {v : Vt} (h : PadsInv v) : PadsInv v.scrollUp :=
  ⟨h.pads.scrollUpIn h.good h.rend h.good.topLe h.good.botLt true (fun _ _ => h.good.region),
    Good.scrollUp h.good, renderable_scrollUp h.rend⟩

theorem PadsInv.scrollDown {v : Vt} (h : PadsInv v) : PadsInv v.scrollDown :=
  ⟨h.pads.scrollDownIn h.rend h.good.topLe h.good.botLt, Good.scrollDown h.good,
    renderable_scrollDown h.rend⟩

theorem PadsInv.print {v : Vt} (h : PadsInv v) (c : Char) : PadsInv (v.print c) :=
  ⟨h.pads.print h.good h.rend c, Good.print c h.good, renderable_print h.rend c⟩

theorem PadsOk.clearPending {v : Vt} (h : PadsOk v) : PadsOk v.clearPending := h.of_view rfl

theorem PadsOk.csiDispatch {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (s : CsiState) (final : UInt8) : PadsOk (v.csiDispatch s final) := by
  have hi : PadsInv v := ⟨h, hg, hr⟩
  unfold Vt.csiDispatch Vt.repeatAtMost
  split
  · exact h
  · split
    -- ICH, then the moves CUU, CUD, CUF, CUB, CNL, CPL, CHA and CUP
    next => exact (h.insertChars hg hr _).clearPending
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    -- CHT
    next => exact invariant_foldl PadsOk _ (fun _ _ hu => hu.tab) _ _ h
    -- ED and EL
    next =>
      split
      · exact (h.eraseScreen hg hr _).clearPending
      · exact h.eraseScreen hg hr _
    next =>
      split
      · exact (h.eraseLine hg hr _).clearPending
      · exact h.eraseLine hg hr _
    -- IL, DL and DCH
    next => exact h.insertLines hg hr _
    next => exact h.deleteLines hg hr _
    next => exact (h.deleteChars hg hr _).clearPending
    -- SU and SD
    next => exact PadsInv.pads (invariant_foldl PadsInv _ (fun _ _ hu => hu.scrollUp) _ _ hi)
    next =>
      split
      · exact PadsInv.pads (invariant_foldl PadsInv _ (fun _ _ hu => hu.scrollDown) _ _ hi)
      · exact h
    -- ECH and CBT
    next => exact (h.eraseChars hg hr _).clearPending
    next => exact invariant_foldl PadsOk _ (fun _ _ hu => hu.backTab) _ _ h
    -- HPA and HPR
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    -- REP
    next =>
      split
      · exact PadsInv.pads (invariant_foldl PadsInv _ (fun _ _ hu => hu.print _) _ _ hi)
      · exact h
    -- VPA, VPR and HVP
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    next => exact h.of_view rfl
    -- TBC
    next =>
      split
      · exact h.of_view rfl
      · exact h.of_view rfl
      · exact h
    -- SM, RM and SGR
    next => exact h.setModes _ _ _
    next => exact h.setModes _ _ _
    next => exact h.of_view rfl
    -- XTRESTORE or DECSTBM
    next =>
      dsimp only
      split
      · exact invariant_foldl PadsOk _ (fun _ p hu => hu.restoreMode p.1) _ _ h
      · split
        · exact h.of_view rfl
        · exact h
    -- XTSAVE or SCOSC
    next =>
      dsimp only
      split
      · exact invariant_foldl PadsOk _ (fun _ p hu => hu.saveMode p.1) _ _ h
      · split
        · exact h.of_view rfl
        · exact h
    -- SCORC, and every other final byte
    next => exact h.of_view rfl
    next => exact h

theorem PadsOk.acceptChar {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (n : Nat) :
    PadsOk (v.acceptChar n) := by
  unfold Vt.acceptChar
  split
  · exact h
  · split <;> exact h.print hg hr _

theorem PadsOk.ctl {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (b : UInt8) :
    PadsOk (v.ctl b) := by
  unfold Vt.ctl
  split
  all_goals
    first
    | exact h
    | exact h.of_view rfl
    | exact h.lineFeed hg hr
    | exact h.print hg hr _

theorem PadsOk.cancel {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (b : UInt8) :
    PadsOk (v.cancel b) := by
  unfold Vt.cancel
  refine PadsOk.ctl ?_ (Good.set_ground hg) (renderable_congr hr rfl rfl rfl rfl rfl) b
  exact h.of_view rfl

theorem PadsOk.oscFinish {v : Vt} (h : PadsOk v) (acc : Array UInt8) :
    PadsOk (v.oscFinish acc) := by
  unfold Vt.oscFinish
  dsimp only
  repeat' split
  all_goals exact h.of_view rfl

theorem PadsOk.csiFinish {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (s : CsiState) (final : UInt8) : PadsOk (v.csiFinish s final) := by
  unfold Vt.csiFinish
  dsimp only
  exact (h.csiDispatch hg hr _ _).of_view rfl

theorem PadsOk.stepGround {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (b : UInt8) : PadsOk (v.stepGround b) := by
  unfold Vt.stepGround
  split
  · exact h.of_view rfl
  split
  · exact h.ctl hg hr _
  split
  · exact h
  split
  · exact h.acceptChar hg hr _
  split
  · dsimp only
    split
    · refine PadsOk.acceptChar ?_ (Good.set_u8 0 0 (by omega) hg)
        (renderable_congr hr rfl rfl rfl rfl rfl) _
      exact h.of_view rfl
    · exact h.of_view rfl
  split
  · exact h.print hg hr _
  split
  · exact h.of_view rfl
  split
  · exact h.of_view rfl
  split
  · exact h.of_view rfl
  · exact h.print hg hr _

theorem PadsOk.stepEsc {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (b : UInt8) :
    PadsOk (v.stepEsc b) := by
  unfold Vt.stepEsc
  dsimp only
  split
  · exact h.cancel hg hr _
  split
  · exact h.of_view rfl
  split
  all_goals
    first
    | exact h
    | exact h.of_view rfl
    | exact (h.lineFeed hg hr).of_view rfl
    | exact
        ((h.of_view rfl : PadsOk v.carriageReturn).lineFeed (Good.carriageReturn hg)
          (renderable_carriageReturn hr)).of_view rfl
    | exact (h.reverseIndex hg hr).of_view rfl
    | exact padsOk_reset v
    | (repeat' split
       all_goals
         first
         | exact h.of_view rfl
         | exact h.ctl hg hr _)

theorem PadsOk.stepEscInter {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (i b : UInt8) : PadsOk (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals
    first
    | exact h.of_view rfl
    | exact h.cancel hg hr _
    | exact h.ctl hg hr _

theorem PadsOk.csiInterEnd {v : Vt} (h : PadsOk v) (s : CsiState) (final : UInt8) :
    PadsOk (v.csiInterEnd s final) := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> exact h.of_view rfl

theorem PadsOk.stepCsi {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (s : CsiState) (b : UInt8) : PadsOk (v.stepCsi s b) := by
  fun_cases Vt.stepCsi v s b
  all_goals
    first
    | exact h
    | exact h.of_view rfl
    | exact h.csiFinish hg hr _ _
    | exact h.csiInterEnd _ _
    | exact h.ctl hg hr _
    | exact h.cancel hg hr _

theorem PadsOk.oscEscape {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (acc : Array UInt8) (b : UInt8) : PadsOk (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact h.of_view rfl
  split
  · exact h.oscFinish _
  split
  · exact h
  split
  · exact h.ctl hg hr _
  · refine PadsOk.stepEsc ?_ (Good.set_pstate_esc hg) (renderable_congr hr rfl rfl rfl rfl rfl) _
    exact h.of_view rfl

theorem PadsOk.stepOsc {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (acc : Array UInt8) (e : Bool) (b : UInt8) : PadsOk (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact h.cancel hg hr _
  split
  · exact h.oscEscape hg hr _ _
  repeat' split
  all_goals
    first
    | exact h.of_view rfl
    | exact h.oscFinish _

theorem PadsOk.strEscape {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (sos : Bool)
    (b : UInt8) : PadsOk (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact h.of_view rfl
  split
  · exact h.of_view rfl
  split
  · exact h
  split
  · exact h.ctl hg hr _
  · refine PadsOk.stepEsc ?_ (Good.set_pstate_esc hg) (renderable_congr hr rfl rfl rfl rfl rfl) _
    exact h.of_view rfl

theorem PadsOk.stepStr {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (sos e : Bool)
    (b : UInt8) : PadsOk (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact h.cancel hg hr _
  split
  · exact h.strEscape hg hr _ _
  repeat' split
  all_goals
    first
    | exact h.of_view rfl
    | exact h.ctl hg hr _

theorem PadsOk.resume {v : Vt} (h : PadsOk v) (b : UInt8) : PadsOk (v.resume b) := by
  unfold Vt.resume
  split
  · exact h.of_view rfl
  · exact h

theorem PadsOk.abortUtf8 {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (b : UInt8) :
    PadsOk (v.abortUtf8 b) := by
  unfold Vt.abortUtf8
  split
  · refine PadsOk.print ?_ (Good.set_u8 0 0 (by omega) hg)
      (renderable_congr hr rfl rfl rfl rfl rfl) _
    exact h.of_view rfl
  · exact h

theorem PadsOk.settle {w : Vt} (h : PadsOk w) (p : Bool) : PadsOk (Vt.settle p w) :=
  h.of_view rfl

/-- **Every byte keeps every padded end laid out**, where the bounds and the painter's rows
hold. -/
theorem PadsOk.step {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v) (b : UInt8) :
    PadsOk (v.step b) := by
  have h' : PadsOk ((v.resume b).abortUtf8 b) :=
    (h.resume b).abortUtf8 (Good.resume b hg) (renderable_resume hr b) b
  have hg' : Good ((v.resume b).abortUtf8 b) := Good.abortUtf8 b (Good.resume b hg)
  have hr' : Renderable ((v.resume b).abortUtf8 b) :=
    renderable_abortUtf8 (renderable_resume hr b) b
  unfold Vt.step
  dsimp only
  apply PadsOk.settle
  split
  all_goals
    first
    | exact h'.stepGround hg' hr' _
    | exact h'.stepEsc hg' hr' _
    | exact h'.stepEscInter hg' hr' _ _
    | exact h'.stepCsi hg' hr' _ _
    | exact h'.stepOsc hg' hr' _ _ _
    | exact h'.stepStr hg' hr' _ _ _
    | exact h'.of_view rfl

theorem PadsInv.step {v : Vt} (h : PadsInv v) (b : UInt8) : PadsInv (v.step b) :=
  ⟨h.pads.step h.good h.rend b, Good.step b h.good, renderable_step h.rend b⟩

theorem PadsInv.feed {v : Vt} (h : PadsInv v) (bytes : List UInt8) : PadsInv (v.feed bytes) :=
  invariant_foldl PadsInv Vt.step (fun _ b hu => hu.step b) bytes v h

/-- The stream form. -/
theorem PadsOk.feed {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (bytes : List UInt8) : PadsOk (v.feed bytes) :=
  (PadsInv.feed ⟨h, hg, hr⟩ bytes).pads

/-- Forgetting partial parser state keeps every end. -/
theorem PadsOk.quiesce {v : Vt} (h : PadsOk v) : PadsOk v.quiesce := h.of_view rfl

/-! ## A resize keeps every padded end -/

/-! ### Rows a resize cuts, pads or fits -/

/-- A row of a grid a repaint reproduces, read in range, is one it reproduces. -/
theorem rowOk_of_gridOk {c r : Nat} {g : Array Row} (h : GridOk c r g) {y : Nat} (hy : y < r) :
    RowOk c (g.getD y #[]) := by
  rw [getD_in #[] (blankRow c {}) (by rw [h.1]; exact hy)]
  exact h.2 y

/-- Cutting or padding a row a repaint reproduces to its own width leaves it as it was. -/
theorem resizeRow_id {c : Nat} {row : Row} (h : RowOk c row) (p : Pen) :
    resizeRow row c p = row := by
  have hcells :
      (Array.range c).map (fun i => if i < row.size then row.getD i default else Cell.erased p) =
        row := by
    refine Array.ext (by simp [h.size]) (fun i _ hi2 => ?_)
    simp only [Array.getElem_map, Array.getElem_range]
    rw [ite_eq_left hi2]
    simp [Array.getD, hi2]
  unfold resizeRow
  rw [hcells]
  exact mend_of_pairOk h.pairs

/-- Mending a row at one column leaves every other column's cell. -/
theorem at_mendAt_ne (row : Row) {x j : Nat} (h : x ≠ j) :
    (Row.mendAt row j).at x = row.at x := by
  unfold Row.mendAt
  split
  · exact at_set_ne _ _ _ _ h
  · split
    · exact at_set_ne _ _ _ _ h
    · rfl

theorem at_foldl_mendAt_ne (x : Nat) :
    ∀ (l : List Nat) (row : Row), (∀ j ∈ l, j ≠ x) →
      (l.foldl (fun r j => Row.mendAt r j) row).at x = row.at x
  | [], _, _ => rfl
  | j :: l, row, h => by
    rw [List.foldl_cons, at_foldl_mendAt_ne x l _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    exact at_mendAt_ne row (fun e => h j List.mem_cons_self e.symm)

/-- Mending a row whose first cell is a whole glyph of two columns keeps that cell. -/
theorem mend_head {row : Row} (h2 : (row.at 0).width = 2) (h1 : (row.at 1).width = 0) :
    (Row.mend row).at 0 = row.at 0 := by
  have hh : row.halfPair 0 = false :=
    (halfPair_eq_false_iff row 0).mpr
      ⟨fun _ => h1, fun h0 => absurd (h2.symm.trans h0) (by decide)⟩
  have h0 : Row.mendAt row 0 = row := by
    unfold Row.mendAt
    rw [hh]
    simp [h2]
  unfold Row.mend
  rcases Nat.eq_zero_or_pos row.size with hn | hn
  · rw [hn]; rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [hm, List.range_succ_eq_map, List.foldl_cons, h0]
    refine at_foldl_mendAt_ne 0 _ _ (fun j hj => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hj
    exact Nat.succ_ne_zero i

/-- A row whose head keeps through a fit keeps it through `fitRow` at a width of two columns or
more. -/
theorem fitRow_head {row : Row} {c : Nat} (hf : FitHead row) (h2 : (row.at 0).width = 2)
    (hc : 2 ≤ c) : ((fitRow row c).at 0).width = 2 := by
  have hm : ∀ i, i < c →
      Row.at ((Array.range c).map fun i => cellFit (row.at i)) i = cellFit (row.at i) := by
    intro i hi
    show ((Array.range c).map fun i => cellFit (row.at i)).getD i default = _
    rw [getD_map_range, ite_eq_left hi]
  obtain ⟨hw, hs⟩ := hf h2
  have e0 : (cellFit (row.at 0)).width = 2 := by simp [cellFit, h2, hw]
  have e1 : (cellFit (row.at 1)).width = 0 := by simp [cellFit, hs]
  have a0 : (Row.at ((Array.range c).map fun i => cellFit (row.at i)) 0).width = 2 := by
    rw [hm 0 (by omega)]; exact e0
  have a1 : (Row.at ((Array.range c).map fun i => cellFit (row.at i)) 1).width = 0 := by
    rw [hm 1 (by omega)]; exact e1
  unfold fitRow
  rw [mend_head a0 a1, hm 0 (by omega)]
  exact e0

theorem size_fitRow (row : Row) (c : Nat) : (fitRow row c).size = c := (rowOk_fitRow row c).size

/-- A row a grow takes back ends padded only where its history row did and the fit left a pad
in the screen's last column. -/
theorem takenEnd_padded {c : Nat} {row : Row} {e : End} (h : takenEnd c row e = .padded) :
    e = .padded ∧ 2 ≤ c ∧
      row.getD (c - 1) default = Ref.blank (row.getD (c - 1) default).pen := by
  unfold takenEnd at h
  split at h
  · exact absurd h (by decide)
  · rename_i hn
    exact ⟨h, Classical.byContradiction fun hc => hn ⟨h, hc⟩⟩

/-! ### The history a resize leaves -/

theorem ring_toList_dropNewest (rg : Ring) (p : Nat) :
    (rg.dropNewest p).toList = rg.toList.take (rg.toList.length - p) := by
  unfold Ring.dropNewest
  split
  · subst_vars; simp
  · simp [Ring.toList]

theorem endsList_of_start {r : Ring} (h0 : r.start = 0) (hs : r.ends.size = r.data.size) :
    r.endsList = r.ends.toList := by
  unfold Ring.endsList Ring.endsArr
  rw [ite_eq_left hs, h0]
  simp

theorem ring_endsList_dropNewest (rg : Ring) (p : Nat) :
    (rg.dropNewest p).endsList = rg.endsList.take (rg.endsList.length - p) := by
  unfold Ring.dropNewest
  split
  · subst_vars; simp
  · refine (endsList_of_start rfl ?_).trans ?_
    · simp [ring_toList_length, ring_endsList_length]
    · simp

/-- Dropping a ring's newest rows drops them from its history. -/
theorem historyOf_dropNewest (rg : Ring) (p : Nat) :
    historyOf (rg.dropNewest p) = (historyOf rg).take (rg.data.size - p) := by
  unfold historyOf
  rw [ring_toList_dropNewest, ring_endsList_dropNewest, ring_toList_length, ring_endsList_length,
    List.zip_eq_zipWith, List.zip_eq_zipWith, List.take_zipWith]

theorem resized_harden {r : Ring} {c : Nat} {same taken : Bool}
    (h : (!same || (taken && (r.data.getD r.newestAt #[]).size != c)) = true) :
    r.resized c same taken = r.hardenNewest := by
  unfold Ring.resized
  rw [ite_eq_left h]
  rfl

theorem resized_keep {r : Ring} {c : Nat} {same taken : Bool}
    (h : (!same || (taken && (r.data.getD r.newestAt #[]).size != c)) = false) :
    r.resized c same taken = r := by
  unfold Ring.resized
  rw [ite_eq_right (by rw [h]; decide)]

/-- A history keeps its links through the ends a resize leaves it. -/
theorem linked_resized {R : Row → Row → Prop} {X : Ring} (h : Linked R (historyOf X)) (c : Nat)
    (same taken : Bool) : Linked R (historyOf (X.resized c same taken)) := by
  cases hC : (!same || (taken && (X.data.getD X.newestAt #[]).size != c))
  · rw [resized_keep hC]; exact h
  · rw [resized_harden hC, historyOf_hardenNewest]; exact h.setLast fun _ => .hard

/-- A history whose newest row a resize hardened joins every row. -/
theorem joins_hardenNewest (r : Ring) (row : Row) : Joins (historyOf r.hardenNewest) row := by
  intro p hp hpad
  rw [historyOf_hardenNewest] at hp
  rcases List.eq_nil_or_concat (historyOf r) with hL | ⟨L', q, hL⟩
  · rw [hL] at hp; simp at hp
  · rw [hL] at hp
    simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat,
      Option.toList_some, List.map_cons, List.map_nil] at hp
    have hp' : p = (q.1, End.hard) := by simpa using hp.symm
    rw [hp'] at hpad
    simp at hpad

/-- A history that joins a row still does once only its newest rows are kept. -/
theorem joins_newest {L : List (Row × End)} {row : Row} (h : Joins L row) (n : Nat) :
    Joins (newest n L) row := by
  intro p hp hpad
  unfold newest at hp
  rw [List.getLast?_drop] at hp
  split at hp
  · simp at hp
  · exact h p hp hpad

theorem getD_historyOf (r : Ring) {i : Nat} (hi : i < r.data.size) :
    (historyOf r).getD i default = (r.toList.getD i #[], r.endsList.getD i .hard) := by
  have h1 : i < r.toList.length := by rw [ring_toList_length]; exact hi
  have h2 : i < r.endsList.length := by rw [ring_endsList_length]; exact hi
  have h3 : i < (r.toList.zip r.endsList).length := by
    rw [List.length_zip]; exact Nat.lt_min.mpr ⟨h1, h2⟩
  unfold historyOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some, List.getElem_zip,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem getD_takenBack (H : List Row) (p i c : Nat) (hp : p ≤ H.length) (hi : i < p) :
    ((H.drop (H.length - p)).map (fitRow · c)).getD i #[] =
      fitRow (H.getD (H.length - p + i) #[]) c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, show H.length - p + i < H.length by omega]

theorem getD_drop_eq {α : Type} (l : List α) (i j : Nat) (d : α) :
    (l.drop i).getD j d = l.getD (i + j) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_backEnds {back : List Row} {E : List End} {c j : Nat} (hb : j < back.length)
    (he : j < E.length) :
    ((back.zip E).map fun re => takenEnd c re.1 re.2).getD j .hard =
      takenEnd c (back.getD j #[]) (E.getD j .hard) := by
  have hz : j < (back.zip E).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hb, he⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hz, Option.map_some,
    Option.getD_some, List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]

/-- The screen's top rows a resize moves into the history, each with how it ends. -/
theorem topRows_eq (g : Array Row) (es : Array End) (rows0 : Nat) {k : Nat} (hk : k ≤ g.size) :
    topRows g es rows0 k = (List.range k).map fun i => (g.getD i #[], endOf es rows0 i) := by
  unfold topRows
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_take, Array.length_toList, List.length_map,
      List.length_range]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_zip, List.getElem_take, Array.getElem_toList, List.getElem_map,
      List.getElem_range]
    simp [Array.getD, show i < g.size by omega]

theorem linked_map_range {R : Row → Row → Prop} (F : Nat → Row × End) (k : Nat)
    (h : ∀ i, i + 1 < k → (F i).2 = .padded → R (F i).1 (F (i + 1)).1) :
    Linked R ((List.range k).map F) := by
  intro i hi hp
  simp only [List.length_map, List.length_range] at hi
  rw [getD_list_map_range (i := i) F (by omega)] at hp
  rw [getD_list_map_range (i := i) F (by omega), getD_list_map_range F hi]
  exact h i hi hp

theorem head?_map_range (F : Nat → Row × End) {k : Nat} (hk : 0 < k) :
    ((List.range k).map F).head? = some (F 0) := by
  rw [List.head?_map, List.head?_range, ite_eq_right (by omega), Option.map_some]

/-- The newest row of a history with rows pushed after it is the newest pushed. -/
theorem getLast?_newest_append {α : Type} (L B : List α) {n : Nat} (hn : 0 < n)
    (hB : 0 < B.length) : (newest n (L ++ B)).getLast? = B.getLast? := by
  unfold newest
  rw [List.getLast?_drop,
    ite_eq_right (show ¬((L ++ B).length ≤ (L ++ B).length - n) by simp; omega)]
  rcases List.eq_nil_or_concat B with hb | ⟨B', b, hb⟩
  · subst hb; simp at hB
  · subst hb; simp

/-- The newest row of a history cut to its first `m` rows is its `m`-th. -/
theorem mem_getLast?_newest_take {L : List (Row × End)} {m : Nat} {q : Row × End}
    (hm : m ≤ L.length) (hq : q ∈ (newest sbCap (L.take m)).getLast?) :
    0 < m ∧ q = L.getD (m - 1) default := by
  unfold newest at hq
  rw [List.getLast?_drop] at hq
  split at hq
  · simp at hq
  · rw [List.getLast?_take] at hq
    split at hq
    · simp at hq
    · rename_i hm0
      rw [List.getElem?_eq_getElem (by omega), Option.some_or] at hq
      refine ⟨by omega, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact (Option.some.inj hq).symm

/-- A history whose newest `p` rows a grow took back, with the screen's top `k` rows pushed after
it, links its rows: those the history kept, the pushed ones, and, when it took none back, its
newest before the screen's first. -/
theorem linked_pushed {R : Row → Row → Prop} {sb : Ring} {g : Array Row} {es : Array End}
    {rows0 k p : Nat} (hR : Linked R (historyOf sb))
    (hB : ∀ i, i + 1 < k → endOf es rows0 i = .padded → R (g.getD i #[]) (g.getD (i + 1) #[]))
    (hJ : ∀ q ∈ (historyOf sb).getLast?, q.2 = .padded → 0 < k → R q.1 (g.getD 0 #[]))
    (hpk : 0 < p → k = 0) :
    Linked R (newest sbCap ((historyOf sb).take (sb.data.size - p) ++
      (List.range k).map fun i => (g.getD i #[], endOf es rows0 i))) := by
  unfold newest
  refine Linked.drop _ (Linked.append (Linked.take _ hR)
    (linked_map_range (fun i => (g.getD i #[], endOf es rows0 i)) k hB) ?_)
  intro q hq hpad q' hq'
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp at hq'
  · have hp0 : p = 0 := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · exact h0
      · exact absurd (hpk h0) (by omega)
    rw [hp0, Nat.sub_zero, List.take_of_length_le (Nat.le_of_eq (historyOf_length sb))] at hq
    rw [head?_map_range _ hk0] at hq'
    rw [← Option.some.inj hq']
    exact hJ q hq hpad hk0

/-! ### The screens a resize leaves -/

/-- A screen reshaped with no rows taken back keeps every padded end while its width stays, and
ends every row hard at another. -/
theorem chainOk_reshape_nil {g : Array Row} {es : Array End} {cols0 rows0 c r k : Nat}
    (hgrid : GridOk cols0 rows0 g) (hc : ChainOk rows0 g es) :
    ChainOk r (reshape g [] k r c) (reshapeEnds es rows0 [] k r (decide (c = cols0))) := by
  intro y hy
  by_cases hs : c = cols0
  · subst cols0
    have hRE : reshapeEnds es rows0 [] k r (decide (c = c)) =
        endsBy r fun j => endOf es rows0 (j + k) := by
      simp [reshapeEnds]
    rw [hRE, endOf_endsBy] at hy
    split at hy
    · rename_i hy1
      have hlt := endOf_lt hy
      have hgs : g.size = rows0 := hgrid.1
      have e0 : (reshape g [] k r c).getD y #[] = g.getD (y + k) #[] := by
        rw [getD_reshape, ite_eq_left (by omega), ite_eq_right (by simp), List.length_nil,
          Nat.sub_zero, ite_eq_left (by omega), resizeRow_id (rowOk_of_gridOk hgrid (by omega))]
      have e1 : (reshape g [] k r c).getD (y + 1) #[] = g.getD (y + k + 1) #[] := by
        rw [getD_reshape, ite_eq_left hy1, ite_eq_right (by simp), List.length_nil, Nat.sub_zero,
          show y + 1 + k = y + k + 1 by omega, ite_eq_left (by omega),
          resizeRow_id (rowOk_of_gridOk hgrid (by omega))]
      rw [e0, e1]
      exact hc (y + k) hy
    · exact absurd hy (by decide)
  · have hRE : reshapeEnds es rows0 [] k r (decide (c = cols0)) = #[] := by
      simp [reshapeEnds, hs]
    rw [hRE, endOf_empty] at hy
    exact absurd hy (by decide)

/-- A screen a grow takes history rows back onto keeps every padded end. -/
theorem chainOk_reshape {sb : Ring} {g : Array Row} {es : Array End} {cols0 rows0 c r k p : Nat}
    {back : List Row} {backEnds : List End}
    (hH : PadsBefore (historyOf sb)) (hh : Heads (historyOf sb))
    (hgrid : GridOk cols0 rows0 g) (hc : ChainOk rows0 g es)
    (hj : Joins (historyOf sb) (g.getD 0 #[])) (hk : k < rows0)
    (hpn : p ≤ sb.data.size) (hpk : 0 < p → k = 0) (hlen : back.length = p)
    (hlenE : backEnds.length = p)
    (hgetB : ∀ j, j < p → back.getD j #[] = fitRow (sb.toList.getD (sb.data.size - p + j) #[]) c)
    (hgetE : ∀ j, j < p → backEnds.getD j .hard =
      takenEnd c (back.getD j #[]) (sb.endsList.getD (sb.data.size - p + j) .hard)) :
    ChainOk r (reshape g back k r c) (reshapeEnds es rows0 backEnds k r (decide (c = cols0))) := by
  have hgs : g.size = rows0 := hgrid.1
  intro y hy
  by_cases hs : c = cols0
  · subst cols0
    have hRE : reshapeEnds es rows0 backEnds k r (decide (c = c)) =
        endsBy r fun j => if j < p then backEnds.getD j .hard else endOf es rows0 (j - p + k) := by
      simp [reshapeEnds, hlenE]
    rw [hRE, endOf_endsBy] at hy
    split at hy
    · rename_i hy1
      by_cases hyp : y < p
      · rw [ite_eq_left hyp, hgetE y hyp] at hy
        obtain ⟨hE, hc2, hpad⟩ := takenEnd_padded hy
        have hsz : (back.getD y #[]).size = c := by rw [hgetB y hyp]; exact size_fitRow _ _
        rw [getD_reshape, ite_eq_left (by omega), ite_eq_left (by omega)]
        refine (padsBefore_iff _ _).mpr ⟨by rw [hsz]; exact hc2, by rw [hsz]; exact hpad, ?_⟩
        rw [getD_reshape, ite_eq_left hy1]
        have hiy : sb.data.size - p + y < sb.data.size := by omega
        have hEy : ((historyOf sb).getD (sb.data.size - p + y) default).2 = .padded := by
          rw [getD_historyOf sb hiy]; exact hE
        by_cases hyp1 : y + 1 < p
        · rw [ite_eq_left (by omega), hgetB (y + 1) hyp1]
          have hlt : sb.data.size - p + y + 1 < (historyOf sb).length := by
            rw [historyOf_length]; omega
          have hlink := hH _ hlt hEy
          have hhead : FitHead ((historyOf sb).getD (sb.data.size - p + y + 1) default).1 :=
            hh _ hlt hEy
          rw [getD_historyOf sb hiy, getD_historyOf sb (i := sb.data.size - p + y + 1) (by omega)]
            at hlink
          rw [getD_historyOf sb (i := sb.data.size - p + y + 1) (by omega)] at hhead
          dsimp only at hlink hhead
          obtain ⟨-, -, hw⟩ := (padsBefore_iff _ _).mp hlink
          rw [show sb.data.size - p + (y + 1) = sb.data.size - p + y + 1 by omega]
          exact fitRow_head hhead hw hc2
        · have hp1 : y + 1 = p := by omega
          have hk0 : k = 0 := hpk (by omega)
          rw [ite_eq_right (by omega), hlen, hp1, Nat.sub_self, hk0, Nat.zero_add,
            ite_eq_left (by omega), resizeRow_id (rowOk_of_gridOk hgrid (by omega))]
          have hlast :
              (historyOf sb).getLast? =
                some ((historyOf sb).getD (sb.data.size - p + y) default) := by
            rw [List.getLast?_eq_getElem?, historyOf_length,
              show sb.data.size - 1 = sb.data.size - p + y by omega, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [historyOf_length]; omega), Option.getD_some]
          exact ((padsBefore_iff _ _).mp (hj _ hlast hEy)).2.2
      · rw [ite_eq_right hyp] at hy
        have hlt := endOf_lt hy
        have e0 : (reshape g back k r c).getD y #[] = g.getD (y - p + k) #[] := by
          rw [getD_reshape, ite_eq_left (by omega), hlen, ite_eq_right hyp, ite_eq_left (by omega),
            resizeRow_id (rowOk_of_gridOk hgrid (by omega))]
        have e1 : (reshape g back k r c).getD (y + 1) #[] = g.getD (y - p + k + 1) #[] := by
          rw [getD_reshape, ite_eq_left hy1, hlen, ite_eq_right (by omega),
            show y + 1 - p + k = y - p + k + 1 by omega, ite_eq_left (by omega),
            resizeRow_id (rowOk_of_gridOk hgrid (by omega))]
        rw [e0, e1]
        exact hc _ hy
    · exact absurd hy (by decide)
  · have hRE : reshapeEnds es rows0 backEnds k r (decide (c = cols0)) = #[] := by
      simp [reshapeEnds, hs]
    rw [hRE, endOf_empty] at hy
    exact absurd hy (by decide)

/-- The history a resize leaves joins the screen's first row. -/
theorem joins_resized {sb P : Ring} {g : Array Row} {es : Array End} {cols0 rows0 c r k p : Nat}
    {back : List Row} (hH : PadsBefore (historyOf sb)) (hh : Heads (historyOf sb))
    (hgrid : GridOk cols0 rows0 g) (hc : ChainOk rows0 g es)
    (hj : Joins (historyOf sb) (g.getD 0 #[])) (hk : k < rows0) (hr1 : 0 < r)
    (hpn : p ≤ sb.data.size) (hpk : 0 < p → k = 0) (hlen : back.length = p)
    (hgetB : ∀ j, j < p → back.getD j #[] = fitRow (sb.toList.getD (sb.data.size - p + j) #[]) c)
    (hP : historyOf P = newest sbCap ((historyOf sb).take (sb.data.size - p) ++
      (List.range k).map fun i => (g.getD i #[], endOf es rows0 i))) :
    Joins (historyOf (P.resized c (decide (c = cols0)) (decide (0 < p))))
      ((reshape g back k r c).getD 0 #[]) := by
  have hgs : g.size = rows0 := hgrid.1
  by_cases hs : c = cols0
  · subst cols0
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0
      rw [resized_keep (by simp), hP, Nat.sub_zero,
        List.take_of_length_le (Nat.le_of_eq (historyOf_length sb)), getD_reshape,
        ite_eq_left hr1, ite_eq_right (by omega), hlen, Nat.sub_zero, Nat.zero_add,
        ite_eq_left (by omega), resizeRow_id (rowOk_of_gridOk hgrid hk)]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simp only [List.range_zero, List.map_nil, List.append_nil]
        exact joins_newest hj sbCap
      · intro q hq hpad
        rw [getLast?_newest_append _ _ (by decide) (by simp; omega), List.getLast?_map,
          List.getLast?_range, ite_eq_right (by omega), Option.map_some] at hq
        rw [← Option.some.inj hq] at hpad ⊢
        have hlink := hc (k - 1) hpad
        rwa [show k - 1 + 1 = k by omega] at hlink
    · have hk0 : k = 0 := hpk hp0
      subst hk0
      rw [getD_reshape, ite_eq_left hr1, ite_eq_left (by omega), hgetB 0 hp0, Nat.add_zero]
      cases hC : (!decide (c = c) || (decide (0 < p) && (P.data.getD P.newestAt #[]).size != c))
      · have hsize : (P.data.getD P.newestAt #[]).size = c := by simpa [hp0] using hC
        rw [resized_keep hC]
        intro q hq hpad
        have hq1 : q.1 = P.data.getD P.newestAt #[] := historyOf_getLast?_fst P q hq
        rw [hP] at hq
        simp only [List.range_zero, List.map_nil, List.append_nil] at hq
        obtain ⟨hm0, hqe⟩ := mem_getLast?_newest_take (by rw [historyOf_length]; omega) hq
        have hlt : sb.data.size - p - 1 + 1 < (historyOf sb).length := by
          rw [historyOf_length]; omega
        have hpad' : ((historyOf sb).getD (sb.data.size - p - 1) default).2 = .padded := by
          rw [← hqe]; exact hpad
        have hlink := hH _ hlt hpad'
        have hhead : FitHead ((historyOf sb).getD (sb.data.size - p - 1 + 1) default).1 :=
          hh _ hlt hpad'
        rw [← hqe, show sb.data.size - p - 1 + 1 = sb.data.size - p by omega,
          getD_historyOf sb (i := sb.data.size - p) (by omega)] at hlink
        rw [show sb.data.size - p - 1 + 1 = sb.data.size - p by omega,
          getD_historyOf sb (i := sb.data.size - p) (by omega)] at hhead
        dsimp only at hlink hhead
        have hc2 : 2 ≤ c := by
          have := ((padsBefore_iff _ _).mp hlink).1
          rwa [hq1, hsize] at this
        exact padsBefore_of_head hlink fun hw => fitRow_head hhead hw hc2
      · rw [resized_harden hC]
        exact joins_hardenNewest _ _
  · rw [resized_harden (by simp [hs])]
    exact joins_hardenNewest _ _

/-- What a resize leaves of the history and of the screen it takes rows back onto, from the
screen `g`, `rows0` high, its rows ending as `es` records. -/
theorem pads_reshape {sb : Ring} {g : Array Row} {es : Array End} {cols0 rows0 c r k p : Nat}
    {back : List Row} {backEnds : List End}
    (hH : PadsBefore (historyOf sb)) (hh : Heads (historyOf sb)) (hsb : sb.data.size ≤ sbCap)
    (hgrid : GridOk cols0 rows0 g) (hc : ChainOk rows0 g es)
    (hj : Joins (historyOf sb) (g.getD 0 #[])) (hk : k < rows0) (hr1 : 0 < r)
    (hp : p = min (r - rows0) sb.toList.length) (hpk : 0 < p → k = 0)
    (hback : back = (sb.toList.drop (sb.toList.length - p)).map (fitRow · c))
    (hends : backEnds =
      (back.zip (sb.endsList.drop (sb.endsList.length - p))).map fun re => takenEnd c re.1 re.2) :
    PadsBefore (historyOf (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c
        (decide (c = cols0)) (decide (0 < p)))) ∧
      Heads (historyOf (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c
        (decide (c = cols0)) (decide (0 < p)))) ∧
      ChainOk r (reshape g back k r c) (reshapeEnds es rows0 backEnds k r (decide (c = cols0))) ∧
      Joins (historyOf (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c
        (decide (c = cols0)) (decide (0 < p)))) ((reshape g back k r c).getD 0 #[]) := by
  have hgs : g.size = rows0 := hgrid.1
  have hn : sb.toList.length = sb.data.size := ring_toList_length sb
  have hne : sb.endsList.length = sb.data.size := ring_endsList_length sb
  have hpn : p ≤ sb.data.size := by rw [hp, ← hn]; exact Nat.min_le_right _ _
  have hlen : back.length = p := by
    rw [hback, List.length_map, List.length_drop]; omega
  have hlenE : backEnds.length = p := by
    rw [hends, List.length_map, List.length_zip, List.length_drop, hlen]; omega
  have hgetB : ∀ j, j < p →
      back.getD j #[] = fitRow (sb.toList.getD (sb.data.size - p + j) #[]) c := by
    intro j hj'
    rw [hback, getD_takenBack _ _ _ _ (by omega) hj', hn]
  have hgetE : ∀ j, j < p → backEnds.getD j .hard =
      takenEnd c (back.getD j #[]) (sb.endsList.getD (sb.data.size - p + j) .hard) := by
    intro j hj'
    rw [hends, getD_backEnds (by omega) (by rw [List.length_drop]; omega), getD_drop_eq, hne]
  have hP : historyOf ((sb.dropNewest p).pushAll (topRows g es rows0 k)) =
      newest sbCap ((historyOf sb).take (sb.data.size - p) ++
        (List.range k).map fun i => (g.getD i #[], endOf es rows0 i)) := by
    rw [historyOf_pushAll _ _ (dropNewest_size sb p hsb), historyOf_dropNewest,
      topRows_eq g es rows0 (by omega)]
  refine ⟨?_, ?_, chainOk_reshape hH hh hgrid hc hj hk hpn hpk hlen hlenE hgetB hgetE,
    joins_resized hH hh hgrid hc hj hk hr1 hpn hpk hlen hgetB hP⟩
  · refine (linked_resized ?_ c _ _).padsBefore
    rw [hP]
    exact linked_pushed hH.linked (fun i _ hp' => hc i hp') (fun q hq hpad _ => hj q hq hpad) hpk
  · refine linked_resized ?_ c _ _
    rw [hP]
    exact linked_pushed hh (fun i hi _ => fitHead_of_rowOk (rowOk_of_gridOk hgrid (by omega)))
      (fun _ _ _ _ => fitHead_of_rowOk (rowOk_of_gridOk hgrid (by omega))) hpk

/-- **A resize keeps every padded end.** -/
theorem PadsOk.resize {v : Vt} (h : PadsOk v) (hg : Good v) (hr : Renderable v)
    (cols rows : Nat) : PadsOk (v.resize cols rows) := by
  unfold Vt.resize
  dsimp only
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [ite_eq_left hsame]; exact h
  rw [ite_eq_right hsame]
  have hr1 : 0 < clampDim rows := (clampDim_range rows).1
  have hmin := Nat.min_le_left (clampDim rows - v.rows) v.sb.toList.length
  split
  · next hv =>
    have hy := hg.curY
    have key :=
      pads_reshape (sb := v.sb) (g := v.grid) (es := v.ends) (cols0 := v.cols) (rows0 := v.rows)
        (c := clampDim cols) (r := clampDim rows) (k := v.cursor.y + 1 - clampDim rows)
        h.hist h.heads hg.sbLe hr.main h.shown (h.joint hv) (by omega) hr1 rfl
        (fun _ => by omega) rfl rfl
    refine ⟨key.1, key.2.1, key.2.2.1, fun _ => key.2.2.2, fun g s hs => ?_,
      fun _ => chainOk_reshape_nil (hr.kept hv) (h.kept hv)⟩
    have hs' : v.altGrid = some (g, s) := hs
    rw [hv] at hs'
    exact nomatch hs'
  · next g s hv =>
    have hy := (hg.altCur g s hv).2
    have key :=
      pads_reshape (sb := v.sb) (g := g) (es := v.stashEnds) (cols0 := v.cols) (rows0 := v.rows)
        (c := clampDim cols) (r := clampDim rows) (k := s.cur.y + 1 - clampDim rows)
        h.hist h.heads hg.sbLe (hr.alt g s hv) (h.stash g s hv).1 (h.stash g s hv).2 (by omega)
        hr1 rfl (fun _ => by omega) rfl rfl
    refine ⟨key.1, key.2.1, chainOk_reshape_nil hr.main h.shown, fun hn => (nomatch hn),
      fun g' s' hs => ?_, fun hn => (nomatch hn)⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ⟨key.2.2.1, key.2.2.2⟩

/-! ## Every state a live session holds -/

/-- **Every state a live session can hold keeps every padded end**, given that every state the
decoder's door admits does. -/
theorem padsOk_of_liveReachable (dec : ∀ v, Vt.Decodable v → PadsOk v) {v : Vt}
    (h : LiveReachableVt v) : PadsOk v := by
  induction h with
  | init c r => exact padsOk_init c r
  | feed hv bytes ih =>
    exact ih.feed (good_of_liveReachable hv) (renderable_of_liveReachable hv) bytes
  | resize hv c r ih =>
    exact ih.resize (good_of_liveReachable hv) (renderable_of_liveReachable hv) c r
  | quiesce _ ih => exact ih.quiesce
  | ofDecoded hd => exact dec _ hd

end Terminal.Vt
