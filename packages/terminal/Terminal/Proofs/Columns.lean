module

import all Terminal.Proofs.Conform.Types

/-! # The columns a text takes, as the reference types it

The reference types a text after a blank, along a row with room for it, as `Ref.Typing.type`
follows it (`Tracks`): the cursor `1 + columns` columns in, and the glyph before it the typing's,
of its character, marks and columns, so that each character joins that glyph on the screen exactly
when it joins the typing's (`tracks_joins`), and leaves the screen tracking the typing after it
(`tracks_type`): dropped by a glyph that holds eight marks, joined to it, widening it when it makes
it two columns, or laid as a glyph of its own. So a blank and then a text leave the cursor
`1 + Ref.columns text` columns in (`typed_x`). -/

namespace Terminal.Vt.Conform

open Terminal.Vt

/-! ## Typing -/

/-- A character takes at most two columns. -/
theorem width_le_two (c : Char) : Ref.width c ≤ 2 := by
  unfold Ref.width
  repeat' split
  all_goals omega

/-- A character typed takes no column back. -/
theorem typing_type_columns (t : Ref.Typing) (c : Char) : t.columns ≤ (t.type c).columns := by
  unfold Ref.Typing.type
  split
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

/-- A text typed takes no column back. -/
theorem typing_foldl_columns :
    ∀ (cs : List Char) (t : Ref.Typing), t.columns ≤ (cs.foldl Ref.Typing.type t).columns
  | [], _ => Nat.le_refl _
  | c :: cs, t => Nat.le_trans (typing_type_columns t c) (typing_foldl_columns cs (t.type c))

/-- A character that joins a glyph holding eight marks leaves the typing as it is. -/
theorem typing_type_drop {t : Ref.Typing} {c : Char} (hj : t.joins c = true)
    (hm : 8 ≤ t.marks.length) : t.type c = t := by
  unfold Ref.Typing.type
  rw [ite_eq_left hj, ite_eq_left hm]

/-- A character that makes a glyph of one column two columns wide widens it, a column more. -/
theorem typing_type_widen {t : Ref.Typing} {c : Char} (hj : t.joins c = true)
    (hm : ¬8 ≤ t.marks.length) (hw : t.width = 1 ∧ Ref.glyphWidth t.base (t.marks ++ [c]) = 2) :
    t.type c =
      { t with
        columns := t.columns + 1, marks := t.marks ++ [c], width := 2 } := by
  unfold Ref.Typing.type
  rw [ite_eq_left hj, ite_eq_right hm, ite_eq_left hw]

/-- Any other character that joins a glyph becomes one of its marks. -/
theorem typing_type_join {t : Ref.Typing} {c : Char} (hj : t.joins c = true)
    (hm : ¬8 ≤ t.marks.length) (hw : ¬(t.width = 1 ∧ Ref.glyphWidth t.base (t.marks ++ [c]) = 2)) :
    t.type c = { t with marks := t.marks ++ [c] } := by
  unfold Ref.Typing.type
  rw [ite_eq_left hj, ite_eq_right hm, ite_eq_right hw]

/-- A character that joins no glyph takes a glyph of its own, of its columns. -/
theorem typing_type_place {t : Ref.Typing} {c : Char} (hj : ¬t.joins c = true) :
    t.type c =
      { columns := t.columns + Ref.width c, base := c, marks := [], width := Ref.width c } := by
  unfold Ref.Typing.type
  rw [ite_eq_right hj]

/-- A character that joins no glyph takes a column or more. -/
theorem typing_place_width {t : Ref.Typing} {c : Char} (hj : ¬t.joins c = true) : Ref.width c ≠ 0 :=
  fun h0 => hj (by simp only [Ref.Typing.joins, h0, beq_self_eq_true, Bool.true_or])

/-! ## The reference's screen, cell by cell -/

/-- Unpadding the row above keeps the modes. -/
theorem screen_unpadAbove_modes (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).modes = s.modes := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- Laying a glyph keeps the modes. -/
theorem screen_lay_modes (s : Ref.Screen) (g : Cell) : (s.lay g).modes = s.modes := by
  simp only [Ref.Screen.lay, screen_unpadAbove_modes, apply_ite (f := Ref.Screen.modes),
    Ref.Screen.mend, Ref.Screen.put, Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps the cursor's row. -/
theorem screen_join_y (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).y = s.y := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.y), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps the width. -/
theorem screen_join_cols (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).cols = s.cols := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.cols), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps the hold. -/
theorem screen_join_pending (s : Ref.Screen) (t : Nat) (m : Char) :
    (s.join t m).pending = s.pending := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.pending), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps an armed wrap. -/
theorem screen_join_armed (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).armed = s.armed := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.armed), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Unpadding the row above keeps an armed wrap. -/
theorem screen_unpadAbove_armed (s : Ref.Screen) (y : Nat) : (s.unpadAbove y).armed = s.armed := by
  unfold Ref.Screen.unpadAbove
  split <;> split <;> rfl

/-- A glyph laid short of the last column leaves no wrap armed. -/
theorem screen_lay_armed {s : Ref.Screen} {g : Cell} (h : ¬s.cols ≤ s.x + g.width) :
    (s.lay g).armed = false := by
  simp only [Ref.Screen.lay, screen_unpadAbove_armed, apply_ite (f := Ref.Screen.armed),
    apply_ite (f := Ref.Screen.cols), apply_ite (f := Ref.Screen.x), Ref.Screen.mend,
    Ref.Screen.put, Ref.Screen.setEnd, ite_self, h, ↓reduceIte]

/-- Joining a mark keeps the modes. -/
theorem screen_join_modes (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).modes = s.modes := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.modes), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps Shift Out. -/
theorem screen_join_so (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).so = s.so := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.so), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps G0. -/
theorem screen_join_g0 (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).g0 = s.g0 := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.g0), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark keeps G1. -/
theorem screen_join_g1 (s : Ref.Screen) (t : Nat) (m : Char) : (s.join t m).g1 = s.g1 := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.g1), Ref.Screen.mend, Ref.Screen.put,
    Ref.Screen.setEnd, ite_self]

/-- Joining a mark leaves the cells the mended row with the mark in its glyph's cell. -/
theorem screen_join_cell_eq (s : Ref.Screen) (t : Nat) (m : Char) :
    (s.join t m).cell =
      ((s.put t s.y { s.cell t s.y with marks := (s.cell t s.y).marks ++ [m] }).mend s.y).cell := by
  simp only [Ref.Screen.join, apply_ite (f := Ref.Screen.cell), Ref.Screen.setEnd, ite_self]

/-- The reference's mend keeps a cell of a column or two that is not half a glyph. -/
theorem screen_mend_keep {s : Ref.Screen} {x y : Nat} (hh : s.half x y = false)
    (hw : (s.cell x y).width ≠ 0) : (s.mend y).cell x y = s.cell x y := by
  show
    (if y = y ∧ x < s.cols then
        if s.half x y then Ref.blank (s.cell x y).pen
        else if (s.cell x y).width = 0 then Ref.shadowOf (s.cell (x - 1) y) else s.cell x y
      else s.cell x y) =
      s.cell x y
  rw [hh, ite_eq_right Bool.false_ne_true, ite_eq_right hw, ite_self]

/-- The reference's mend leaves the shadow after a glyph of two columns a shadow. -/
theorem screen_mend_shadow {s : Ref.Screen} {x y : Nat} (hx : x + 1 < s.cols)
    (h2 : (s.cell x y).width = 2) (h0 : (s.cell (x + 1) y).width = 0) :
    ((s.mend y).cell (x + 1) y).width = 0 := by
  have hh : s.half (x + 1) y = false := by
    unfold Ref.Screen.half
    rw [h0, Nat.add_sub_cancel, h2]
    rfl
  show
    (if y = y ∧ x + 1 < s.cols then
          if s.half (x + 1) y then Ref.blank (s.cell (x + 1) y).pen
          else
            if (s.cell (x + 1) y).width = 0 then Ref.shadowOf (s.cell (x + 1 - 1) y)
            else s.cell (x + 1) y
        else s.cell (x + 1) y).width =
      0
  rw [ite_eq_left ⟨rfl, hx⟩, hh, ite_eq_right Bool.false_ne_true, ite_eq_left h0]
  rfl

/-- The reference's mend keeps a glyph of one column, or of two followed by its shadow, and the
shadow. -/
theorem screen_mend_glyph {s : Ref.Screen} {p y : Nat}
    (hw :
      (s.cell p y).width = 1 ∨
        (s.cell p y).width = 2 ∧ p + 1 < s.cols ∧ (s.cell (p + 1) y).width = 0) :
    (s.mend y).cell p y = s.cell p y ∧
      ((s.cell p y).width = 2 → ((s.mend y).cell (p + 1) y).width = 0) := by
  rcases hw with hw | ⟨hw, hp1, h0⟩
  · have hh : s.half p y = false := by
      unfold Ref.Screen.half
      rw [hw]
      rfl
    exact
      ⟨screen_mend_keep hh
          (by
            rw [hw]; decide),
        fun h => absurd (hw.symm.trans h) (by decide)⟩
  · have hh : s.half p y = false := by
      unfold Ref.Screen.half
      rw [hw, h0, decide_eq_false (show ¬s.cols ≤ p + 1 by omega)]
      rfl
    exact
      ⟨screen_mend_keep hh
          (by
            rw [hw]; decide),
        fun _ => screen_mend_shadow hp1 hw h0⟩

/-- A mark joined to a glyph of one column, or of two followed by its shadow, joins the glyph's
cell and keeps its shadow. -/
theorem screen_join_cell {s : Ref.Screen} {p : Nat} (m : Char)
    (hw :
      (s.cell p s.y).width = 1 ∨
        (s.cell p s.y).width = 2 ∧ p + 1 < s.cols ∧ (s.cell (p + 1) s.y).width = 0) :
    (s.join p m).cell p s.y = { s.cell p s.y with marks := (s.cell p s.y).marks ++ [m] } ∧
      ((s.cell p s.y).width = 2 → ((s.join p m).cell (p + 1) s.y).width = 0) := by
  rw [screen_join_cell_eq]
  have hput :
    (s.put p s.y { s.cell p s.y with marks := (s.cell p s.y).marks ++ [m] }).cell p s.y =
      { s.cell p s.y with marks := (s.cell p s.y).marks ++ [m] } :=
    ite_eq_left ⟨rfl, rfl⟩
  have hnext :
    (s.put p s.y { s.cell p s.y with marks := (s.cell p s.y).marks ++ [m] }).cell (p + 1) s.y =
      s.cell (p + 1) s.y :=
    ite_eq_right fun h => absurd h.1 (Nat.succ_ne_self p)
  have key :=
    screen_mend_glyph (s := s.put p s.y { s.cell p s.y with marks := (s.cell p s.y).marks ++ [m] })
      (y := s.y)
      (by
        rw [hput, hnext]; exact hw)
  exact
    ⟨key.1.trans hput, fun h2 =>
      key.2
        (by
          rw [hput]; exact h2)⟩

/-- With the cursor not held, no wrap armed and insert mode off, a glyph placed where a column
follows the cursor is laid there. -/
theorem screen_place_plain {s : Ref.Screen} (g : Cell) (hp : s.pending = false)
    (ha : s.armed = false) (hi : s.modes.insert = false) (hx : ¬s.cols ≤ s.x + 1) :
    s.place g = s.lay g := by
  have he :
    ({ s with
          pending := false, armed := false } :
        Ref.Screen) =
      s := by
    cases s
    simp_all
  simp only [Ref.Screen.place, ha, hi, hx, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
  rw [he]

/-- A glyph widened at column `t`, a column short of the last, is laid two columns wide from `t`. -/
theorem screen_widen_lay (s : Ref.Screen) {t : Nat} (g : Cell) (ht : t + 1 < s.cols) :
    s.widen t g = ({ s with x := t } : Ref.Screen).lay { g with width := 2 } := by
  unfold Ref.Screen.widen
  exact ite_eq_left ht

/-- With the cursor not held, past a cell that takes a column or two, a mark joins the glyph in the
column before the cursor. -/
theorem screen_target_before {s : Ref.Screen} (hp : s.pending = false)
    (hw : (s.cell (s.x - 1) s.y).width ≠ 0) : s.target = s.x - 1 := by
  simp only [Ref.Screen.target, hp, hw, false_and, Bool.false_eq_true, ↓reduceIte]

/-- A character typed in G0 and G1 as ASCII that joins a glyph holding eight marks is dropped: the
screen keeps all but the character REP repeats. -/
theorem screen_type_drop {s : Ref.Screen} {c : Char}
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false)
    (hj :
      Ref.width c = 0 ∨
        Ref.regional c = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = [])
    (hm : 8 ≤ (s.cell s.target s.y).marks.length) :
    s.type c = { s with last := if Ref.Format c then none else s.last } := by
  unfold Ref.Screen.type
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left hj, ite_eq_left hm]

/-- A character typed in G0 and G1 as ASCII that makes the glyph it joins, of one column, two
columns wide widens it. -/
theorem screen_type_widen {s : Ref.Screen} {c : Char}
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false)
    (hj :
      Ref.width c = 0 ∨
        Ref.regional c = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = [])
    (hm : ¬8 ≤ (s.cell s.target s.y).marks.length)
    (hw :
      (s.cell s.target s.y).width = 1 ∧
        Ref.glyphWidth (s.cell s.target s.y).base ((s.cell s.target s.y).marks ++ [c]) = 2) :
    s.type c =
      ({ s with last := if Ref.Format c then none else s.last } : Ref.Screen).widen s.target
        { s.cell s.target s.y with marks := (s.cell s.target s.y).marks ++ [c] } := by
  unfold Ref.Screen.type
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left hj, ite_eq_right hm, ite_eq_left hw]

/-- Any other character typed in G0 and G1 as ASCII that joins a glyph becomes one of its marks. -/
theorem screen_type_join {s : Ref.Screen} {c : Char}
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false)
    (hj :
      Ref.width c = 0 ∨
        Ref.regional c = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = [])
    (hm : ¬8 ≤ (s.cell s.target s.y).marks.length)
    (hw :
      ¬((s.cell s.target s.y).width = 1 ∧
          Ref.glyphWidth (s.cell s.target s.y).base ((s.cell s.target s.y).marks ++ [c]) = 2)) :
    s.type c =
      ({ s with last := if Ref.Format c then none else s.last } : Ref.Screen).join s.target c := by
  unfold Ref.Screen.type
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left hj, ite_eq_right hm, ite_eq_right hw]

/-! ## A screen that tracks a typing -/

/-- What a screen holds as it types a text along its cursor's row after a blank, as the reference
types it from `t` (`Ref.Typing`): `C` columns, the cursor not held and no wrap armed, insert mode
off, G0 and G1 as ASCII, the cursor `1 + t.columns` columns in, and the glyph before it, `t.width`
columns back, of `t`'s character, marks and columns, one or two, with its shadow after it when it
takes two. -/
structure Tracks (C : Nat) (s : Ref.Screen) (t : Ref.Typing) : Prop where
  /-- The screen is `C` columns wide. -/
  cols : s.cols = C
  /-- The cursor does not hold. -/
  idle : s.pending = false
  /-- No wrap is armed. -/
  unarmed : s.armed = false
  /-- G0 and G1 are ASCII. -/
  ascii : ((s.so && s.g1) || (!s.so && s.g0)) = false
  /-- Insert mode is off. -/
  replace : s.modes.insert = false
  /-- The cursor stands `1 + t.columns` columns in. -/
  col : s.x = 1 + t.columns
  /-- The glyph takes one column or two. -/
  sized : t.width = 1 ∨ t.width = 2
  /-- The glyph lies before the cursor. -/
  fits : t.width ≤ s.x
  /-- The glyph's character is the typing's. -/
  base : (s.cell (s.x - t.width) s.y).base = t.base
  /-- Its marks are the typing's. -/
  marks : (s.cell (s.x - t.width) s.y).marks = t.marks
  /-- Its columns are the typing's. -/
  wide : (s.cell (s.x - t.width) s.y).width = t.width
  /-- Its shadow follows it when it takes two columns. -/
  shadow : t.width = 2 → (s.cell (s.x - 1) s.y).width = 0

/-- A screen tracks a typing whatever character REP repeats. -/
theorem tracks_last {C : Nat} {s : Ref.Screen} {t : Ref.Typing} (h : Tracks C s t)
    (l : Option Char) : Tracks C { s with last := l } t :=
  ⟨h.cols, h.idle, h.unarmed, h.ascii, h.replace, h.col, h.sized, h.fits, h.base, h.marks, h.wide,
    h.shadow⟩

/-- Where a screen tracks a typing, a mark joins the typing's glyph. -/
theorem tracks_target {C : Nat} {s : Ref.Screen} {t : Ref.Typing} (h : Tracks C s t) :
    s.target = s.x - t.width := by
  rcases h.sized with hw | hw
  · rw [hw]
    have h1 := h.wide
    rw [hw] at h1
    exact screen_target_before h.idle (by omega)
  · rw [hw]
    have h2 := h.fits
    rw [hw] at h2
    have e : s.x - 2 + 1 = s.x - 1 := by omega
    exact
      screen_target_shadow (t := s.x - 2) h.idle (by omega)
        (by
          rw [e]; exact h.shadow hw)

/-- Where a screen tracks a typing, a character joins the glyph before the cursor on the screen
exactly when it joins the typing's (`Ref.Typing.joins`). -/
theorem tracks_joins {C : Nat} {s : Ref.Screen} {t : Ref.Typing} (h : Tracks C s t) (c : Char) :
    (Ref.width c = 0 ∨
        Ref.regional c = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = []) ↔
      t.joins c = true := by
  have hx : s.x ≠ 0 := by
    rw [h.col]; omega
  rw [tracks_target h, h.base, h.marks]
  simp only [Ref.Typing.joins, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.isEmpty_iff, hx,
    ne_eq, not_false_eq_true, or_true, true_and, and_assoc]

/-- A glyph of one or two columns laid where the cursor stands, with room for it, leaves the screen
tracking a typing of that glyph whose columns end where it does. -/
theorem tracks_lay {C k w : Nat} {u : Ref.Screen} {g : Cell} {b : Char} {ms : List Char}
    (hc : u.cols = C) (hd : ((u.so && u.g1) || (!u.so && u.g0)) = false)
    (hi : u.modes.insert = false) (hgw : g.width = w) (hx : u.x + w = 1 + k) (room : 1 + k < C)
    (hw : w = 1 ∨ w = 2) (hb : g.base = b) (hm : g.marks = ms) :
    Tracks C (u.lay g) { columns := k, base := b, marks := ms, width := w } := by
  have hlt : ¬u.cols ≤ u.x + g.width := by omega
  have hX : (u.lay g).x = u.x + w := by rw [screen_lay_x, ite_eq_right hlt, hgw]
  have hY : (u.lay g).y = u.y := screen_lay_y u g
  have hcell : (u.lay g).cell u.x u.y = g := by
    rcases hw with hw | hw
    · exact screen_lay_narrow (s := u) (hgw.trans hw) (by omega)
    · exact (screen_lay_wide (s := u) (hgw.trans hw) (by omega)).1
  have hsub : (u.lay g).x - w = u.x := by omega
  refine
    ⟨by rw [screen_lay_cols, hc], screen_lay_pending hlt, screen_lay_armed hlt, ?_, by
      rw [screen_lay_modes]; exact hi, by rw [hX, hx], hw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [screen_lay_so, screen_lay_g0, screen_lay_g1]
    exact hd
  · show w ≤ (u.lay g).x
    omega
  · show ((u.lay g).cell ((u.lay g).x - w) (u.lay g).y).base = b
    rw [hsub, hY, hcell, hb]
  · show ((u.lay g).cell ((u.lay g).x - w) (u.lay g).y).marks = ms
    rw [hsub, hY, hcell, hm]
  · show ((u.lay g).cell ((u.lay g).x - w) (u.lay g).y).width = w
    rw [hsub, hY, hcell, hgw]
  · intro h2
    have h2w : w = 2 := h2
    have e : (u.lay g).x - 1 = u.x + 1 := by omega
    rw [e, hY, (screen_lay_wide (s := u) (hgw.trans h2w) (by omega)).2]
    rfl

/-- A mark that makes the glyph of one column before the cursor two columns wide, with room for
it, leaves the screen tracking the typing widened. -/
theorem tracks_widen {C : Nat} {s : Ref.Screen} {t : Ref.Typing} (h : Tracks C s t) (c : Char)
    (hw : t.width = 1) (room : 1 + (t.columns + 1) < C) :
    Tracks C
      (s.widen (s.x - 1) { s.cell (s.x - 1) s.y with marks := (s.cell (s.x - 1) s.y).marks ++ [c] })
      { t with
        columns := t.columns + 1, marks := t.marks ++ [c], width := 2 } := by
  have hcols := h.cols
  have hcol := h.col
  have hb := h.base
  have hm := h.marks
  rw [hw] at hb hm
  rw [screen_widen_lay _ _ (show s.x - 1 + 1 < s.cols by omega)]
  exact
    tracks_lay (k := t.columns + 1) (b := t.base) (ms := t.marks ++ [c]) hcols h.ascii h.replace rfl
      (by
        show s.x - 1 + 2 = 1 + (t.columns + 1)
        omega)
      room (Or.inr rfl) hb
      (by
        show (s.cell (s.x - 1) s.y).marks ++ [c] = t.marks ++ [c]
        rw [hm])

/-- Any other mark that joins the glyph before the cursor, with room for the text so far, leaves
the screen tracking the typing with the mark among the glyph's. -/
theorem tracks_join {C : Nat} {s : Ref.Screen} {t : Ref.Typing} (h : Tracks C s t) (c : Char)
    (room : 1 + t.columns < C) :
    Tracks C (s.join (s.x - t.width) c) { t with marks := t.marks ++ [c] } := by
  have hcols := h.cols
  have hcol := h.col
  have hf := h.fits
  have hglyph :
    (s.cell (s.x - t.width) s.y).width = 1 ∨
      (s.cell (s.x - t.width) s.y).width = 2 ∧
        s.x - t.width + 1 < s.cols ∧ (s.cell (s.x - t.width + 1) s.y).width = 0 := by
    rcases h.sized with h1 | h2
    · exact Or.inl (h.wide.trans h1)
    · have e : s.x - t.width + 1 = s.x - 1 := by omega
      refine Or.inr ⟨h.wide.trans h2, by omega, ?_⟩
      rw [e]
      exact h.shadow h2
  have hjc := screen_join_cell c hglyph
  have hX : (s.join (s.x - t.width) c).x = s.x := screen_join_x _ _ _
  have hY : (s.join (s.x - t.width) c).y = s.y := screen_join_y _ _ _
  refine
    ⟨by
      rw [screen_join_cols]; exact hcols, by
      rw [screen_join_pending]; exact h.idle, by
      rw [screen_join_armed]; exact h.unarmed, ?_, by
      rw [screen_join_modes]; exact h.replace, by
      rw [hX]; exact hcol, h.sized, by
      rw [hX]; exact hf, ?_, ?_, ?_, ?_⟩
  · rw [screen_join_so, screen_join_g0, screen_join_g1]
    exact h.ascii
  · show
      ((s.join (s.x - t.width) c).cell ((s.join (s.x - t.width) c).x - t.width)
            (s.join (s.x - t.width) c).y).base =
        t.base
    rw [hX, hY, hjc.1]
    exact h.base
  · show
      ((s.join (s.x - t.width) c).cell ((s.join (s.x - t.width) c).x - t.width)
            (s.join (s.x - t.width) c).y).marks =
        t.marks ++ [c]
    rw [hX, hY, hjc.1]
    show (s.cell (s.x - t.width) s.y).marks ++ [c] = t.marks ++ [c]
    rw [h.marks]
  · show
      ((s.join (s.x - t.width) c).cell ((s.join (s.x - t.width) c).x - t.width)
            (s.join (s.x - t.width) c).y).width =
        t.width
    rw [hX, hY, hjc.1]
    exact h.wide
  · intro h2
    have e : s.x - 1 = s.x - t.width + 1 := by
      have h2' : t.width = 2 := h2
      omega
    show
      ((s.join (s.x - t.width) c).cell ((s.join (s.x - t.width) c).x - 1)
            (s.join (s.x - t.width) c).y).width =
        0
    rw [hX, hY, e]
    exact hjc.2 (h.wide.trans h2)

/-- **A character typed where a screen tracks a typing**, with room for the columns the typing
takes after it, **leaves the screen tracking the typing after it** (`Ref.Typing.type`). -/
theorem tracks_type {C : Nat} {s : Ref.Screen} {t : Ref.Typing} (h : Tracks C s t) (c : Char)
    (room : 1 + (t.type c).columns < C) : Tracks C (s.type c) (t.type c) := by
  have ht := tracks_target h
  have hj := tracks_joins h c
  by_cases hjoin : t.joins c = true
  · have hc := hj.mpr hjoin
    by_cases h8 : 8 ≤ t.marks.length
    · rw [typing_type_drop hjoin h8,
        screen_type_drop h.ascii hc
          (by
            rw [ht, h.marks]; exact h8)]
      exact tracks_last h _
    · have hm' : ¬8 ≤ (s.cell s.target s.y).marks.length := by
        rw [ht, h.marks]; exact h8
      by_cases hw : t.width = 1 ∧ Ref.glyphWidth t.base (t.marks ++ [c]) = 2
      · rw [typing_type_widen hjoin h8 hw] at room ⊢
        have hp : s.target = s.x - 1 := by rw [ht, hw.1]
        rw [screen_type_widen h.ascii hc hm'
            (by
              rw [ht, h.wide, h.base, h.marks]; exact hw),
          hp]
        exact tracks_widen (tracks_last h _) c hw.1 room
      · rw [typing_type_join hjoin h8 hw] at room ⊢
        rw [screen_type_join h.ascii hc hm'
            (by
              rw [ht, h.wide, h.base, h.marks]; exact hw),
          ht]
        exact tracks_join (tracks_last h _) c room
  · rw [typing_type_place hjoin] at room ⊢
    have hroom : 1 + (t.columns + Ref.width c) < C := room
    have hcols := h.cols
    have hcol := h.col
    have hw0 := typing_place_width hjoin
    have hw2 := width_le_two c
    rw [screen_type_place h.ascii (fun hc => hjoin (hj.mp hc)),
      screen_place_plain _ h.idle h.unarmed h.replace (by omega)]
    exact
      tracks_last
        (tracks_lay (k := t.columns + Ref.width c) (w := Ref.width c) (b := c) (ms := []) hcols
          h.ascii h.replace rfl (by omega) hroom (by omega) rfl rfl)
        _

/-- A text typed where a screen tracks a typing, with room for the columns the typing takes after
it, leaves the screen tracking the typing after it. -/
theorem tracks_foldl {C : Nat} :
    ∀ (text : List Char) {s : Ref.Screen} {t : Ref.Typing},
      Tracks C s t →
        1 + (text.foldl Ref.Typing.type t).columns < C →
        Tracks C (text.foldl Ref.Screen.type s) (text.foldl Ref.Typing.type t)
  | [], _, _, h, _ => h
  | c :: cs, _, t, h, room =>
    tracks_foldl cs
      (tracks_type h c
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (typing_foldl_columns cs (t.type c)) 1) room))
      room

/-- A blank typed at the first column of a screen two columns wide or more, with the cursor not
held, no wrap armed, insert mode off and G0 and G1 as ASCII, leaves it tracking a typing that has
taken no column. -/
theorem tracks_blank {s : Ref.Screen} (hx : s.x = 0) (hp : s.pending = false) (ha : s.armed = false)
    (hi : s.modes.insert = false) (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false)
    (hc : 2 ≤ s.cols) : Tracks s.cols (s.type ' ') Ref.Typing.start := by
  have hnj :
    ¬(Ref.width ' ' = 0 ∨
        Ref.regional ' ' = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧
          Ref.regional (s.cell s.target s.y).base = true ∧ (s.cell s.target s.y).marks = []) := by
    rintro (h | ⟨h, -⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hw : Ref.width ' ' = 1 := by decide
  rw [screen_type_place hd hnj, screen_place_plain _ hp ha hi (by omega)]
  exact
    tracks_last
      (tracks_lay (k := 0) (b := ' ') (ms := []) rfl hd hi hw (by omega) (by omega) (Or.inl rfl) rfl
        rfl)
      _

/-- **The columns a text takes, as the reference types it**: on a screen with the cursor in its
first column, not held, no wrap armed, insert mode off and G0 and G1 as ASCII, a blank and then a
text with room for it leave the cursor `1 + Ref.columns text` columns in. -/
theorem typed_x {s : Ref.Screen} {text : List Char} (hx : s.x = 0) (hp : s.pending = false)
    (ha : s.armed = false) (hi : s.modes.insert = false)
    (hd : ((s.so && s.g1) || (!s.so && s.g0)) = false) (room : 1 + Ref.columns text < s.cols) :
    ((' ' :: text).foldl Ref.Screen.type s).x = 1 + Ref.columns text :=
  (tracks_foldl text (tracks_blank hx hp ha hi hd (by omega)) room).col

end Terminal.Vt.Conform
