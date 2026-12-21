module

import Linger.Display.CoreSpec
import all Linger.Display.CoreCode.Listing

/-! # The columns linger's text takes, as the terminal's reference types it

A text takes the columns the terminal's reference advances as it types it after a blank
(`Terminal.Vt.Ref.columns`), each bidirectional control drawn as U+FFFD (`drawnColumns`). Two
typings alike but for the columns they took stay alike as characters typed alike are typed at each
(`alike_type`). So a text split after a blank, or before a character of a column or more that is no
regional indicator, takes the columns of its parts (`columns_append_space`,
`columns_append_fresh`), and texts drawn alike, character by character, take the same columns
(`drawnColumns_map`). linger's cut of a text to a room is the longest start that fits it and parts
no glyph from a character that joins it, as `Listing.fit` states (`takeCols_eq_fit`). -/

namespace Linger.Display

open Terminal.Vt

/-! ## Typings alike -/

/-- Two typings alike but for `k` columns more taken by the first: glyphs of as many columns, whose
characters take as many columns and are both regional indicators or neither, holding as many
marks, a VS16 among both or neither. -/
structure Alike (k : Nat) (t u : Ref.Typing) : Prop where
  /-- The first took `k` columns more. -/
  cols : t.columns = u.columns + k
  /-- Their glyphs take as many columns. -/
  wide : t.width = u.width
  /-- Their glyphs' characters take as many columns. -/
  baseWide : Ref.width t.base = Ref.width u.base
  /-- Their glyphs' characters are both regional indicators or neither. -/
  flag : Ref.regional t.base = Ref.regional u.base
  /-- Their glyphs hold as many marks. -/
  count : t.marks.length = u.marks.length
  /-- A VS16 is among both glyphs' marks or neither's. -/
  vs16 : '\uFE0F' ∈ t.marks ↔ '\uFE0F' ∈ u.marks

/-- Two characters the reference types alike: of as many columns, both regional indicators or
neither, and both VS16 or neither. -/
structure Same (c d : Char) : Prop where
  /-- They take as many columns. -/
  wide : Ref.width c = Ref.width d
  /-- Both are regional indicators or neither. -/
  flag : Ref.regional c = Ref.regional d
  /-- Both are VS16 or neither. -/
  vs16 : '\uFE0F' = c ↔ '\uFE0F' = d

/-- A character is typed alike itself. -/
theorem Same.refl (c : Char) : Same c c := ⟨rfl, rfl, Iff.rfl⟩

/-- A typing is alike itself. -/
theorem Alike.refl (t : Ref.Typing) : Alike 0 t t :=
  ⟨(Nat.add_zero _).symm, rfl, rfl, rfl, rfl, Iff.rfl⟩

/-- Lists of as many characters are both empty or neither. -/
theorem isEmpty_eq {l m : List Char} (h : l.length = m.length) : l.isEmpty = m.isEmpty := by
  cases l <;> cases m <;> simp_all

/-- **Alike typings stay alike** as characters typed alike are typed at each. -/
theorem alike_type {k : Nat} {t u : Ref.Typing} {c d : Char} (h : Alike k t u) (s : Same c d) :
    Alike k (t.type c) (u.type d) := by
  obtain ⟨hc, hw, hb, hr, hm, hv⟩ := h
  obtain ⟨sw, sr, sv⟩ := s
  have hj : t.joins c = u.joins d := by simp only [Ref.Typing.joins, sw, sr, hr, isEmpty_eq hm]
  have hg : Ref.glyphWidth t.base (t.marks ++ [c]) = Ref.glyphWidth u.base (u.marks ++ [d]) := by
    simp only [Ref.glyphWidth, List.mem_append, List.mem_singleton, hb, hv, sv]
  have hm' : (t.marks ++ [c]).length = (u.marks ++ [d]).length := by
    simp only [List.length_append, hm, List.length_singleton]
  have hv' : '\uFE0F' ∈ t.marks ++ [c] ↔ '\uFE0F' ∈ u.marks ++ [d] := by
    simp only [List.mem_append, List.mem_singleton, hv, sv]
  unfold Ref.Typing.type
  by_cases hjd : u.joins d = true
  · have hjc : t.joins c = true := hj.trans hjd
    rw [ite_eq_left hjc, ite_eq_left hjd]
    by_cases h8 : 8 ≤ u.marks.length
    · have h8' : 8 ≤ t.marks.length := by
        rw [hm]
        exact h8
      rw [ite_eq_left h8', ite_eq_left h8]
      exact ⟨hc, hw, hb, hr, hm, hv⟩
    · have h8' : ¬8 ≤ t.marks.length := by
        rw [hm]
        exact h8
      rw [ite_eq_right h8', ite_eq_right h8]
      by_cases h2 : u.width = 1 ∧ Ref.glyphWidth u.base (u.marks ++ [d]) = 2
      · have h2' : t.width = 1 ∧ Ref.glyphWidth t.base (t.marks ++ [c]) = 2 := by
          rw [hw, hg]
          exact h2
        rw [ite_eq_left h2', ite_eq_left h2]
        exact
          ⟨by
            show t.columns + 1 = u.columns + 1 + k
            omega, rfl, hb, hr, hm', hv'⟩
      · have h2' : ¬(t.width = 1 ∧ Ref.glyphWidth t.base (t.marks ++ [c]) = 2) := by
          rw [hw, hg]
          exact h2
        rw [ite_eq_right h2', ite_eq_right h2]
        exact ⟨hc, hw, hb, hr, hm', hv'⟩
  · have hjc : ¬t.joins c = true := by
      rw [hj]
      exact hjd
    rw [ite_eq_right hjc, ite_eq_right hjd]
    exact
      ⟨by
        show t.columns + Ref.width c = u.columns + Ref.width d + k
        omega, sw, sw, sr, rfl, Iff.rfl⟩

/-- Alike typings stay alike as a text is typed at each. -/
theorem alike_foldl {k : Nat} :
    ∀ (cs : List Char) {t u : Ref.Typing},
      Alike k t u → Alike k (cs.foldl Ref.Typing.type t) (cs.foldl Ref.Typing.type u)
  | [], _, _, h => h
  | c :: cs, _, _, h => alike_foldl cs (alike_type h (Same.refl c))

/-- Alike typings stay alike as two texts typed alike, character by character, are typed at each. -/
theorem alike_foldl_map {k : Nat} {f g : Char → Char} (same : ∀ c, Same (f c) (g c)) :
    ∀ (cs : List Char) {t u : Ref.Typing},
      Alike k t u →
        Alike k ((cs.map f).foldl Ref.Typing.type t) ((cs.map g).foldl Ref.Typing.type u)
  | [], _, _, h => h
  | c :: cs, _, _, h => alike_foldl_map same cs (alike_type h (same c))

/-! ## The columns of a text's parts -/

/-- A character of a column or more that is no regional indicator joins no glyph. -/
theorem joins_fresh {t : Ref.Typing} {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) : t.joins c = false := by
  unfold Ref.Typing.joins
  rw [hr, Bool.false_and, Bool.false_and, Bool.or_false]
  exact beq_eq_false_iff_ne.mpr hw

/-- A character of a column or more that is no regional indicator takes a glyph of its own. -/
theorem type_fresh {t : Ref.Typing} {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) :
    t.type c =
      { columns := t.columns + Ref.width c, base := c, marks := [], width := Ref.width c } := by
  unfold Ref.Typing.type
  rw [joins_fresh hw hr, ite_eq_right Bool.false_ne_true]

/-- After any typing, a character of a column or more that is no regional indicator leaves the
typing alike the one it leaves from the start, but for the columns taken before it. -/
theorem alike_fresh (t : Ref.Typing) {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) : Alike t.columns (t.type c) (Ref.Typing.start.type c) := by
  rw [type_fresh hw hr, type_fresh hw hr]
  exact
    ⟨by
      show t.columns + Ref.width c = 0 + Ref.width c + t.columns
      omega, rfl, rfl, rfl, rfl, Iff.rfl⟩

/-- **A text split before a character of a column or more that is no regional indicator takes the
columns of its parts.** -/
theorem columns_append_fresh (a b : List Char) {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) :
    Ref.columns (a ++ c :: b) = Ref.columns a + Ref.columns (c :: b) := by
  have h := (alike_foldl b (alike_fresh (a.foldl Ref.Typing.type Ref.Typing.start) hw hr)).cols
  unfold Ref.columns
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, h]
  omega

/-- A character of one column that is no regional indicator and then a text take a column more
than the text: the reference types the text after that glyph as after the blank it starts after. -/
theorem columns_cons_one {c : Char} (hw : Ref.width c = 1) (hr : Ref.regional c = false)
    (b : List Char) : Ref.columns (c :: b) = 1 + Ref.columns b := by
  have h : Alike 1 (Ref.Typing.start.type c) Ref.Typing.start := by
    rw [type_fresh (t := Ref.Typing.start)
        (by
          rw [hw]
          decide)
        hr]
    refine ⟨?_, hw, ?_, ?_, rfl, Iff.rfl⟩
    · show 0 + Ref.width c = 0 + 1
      rw [hw]
    · show Ref.width c = Ref.width ' '
      rw [hw]
      decide
    · show Ref.regional c = Ref.regional ' '
      rw [hr]
      decide
  have := (alike_foldl b h).cols
  unfold Ref.columns
  rw [List.foldl_cons, this]
  omega

/-- A blank and then a text take a column more than the text. -/
theorem columns_space (b : List Char) : Ref.columns (' ' :: b) = 1 + Ref.columns b :=
  columns_cons_one (by decide) (by decide) b

/-- **A text split after a blank takes the columns of its parts and the blank's**: the reference
types what follows the blank as it types a text from its start, after a blank. -/
theorem columns_append_space (a b : List Char) :
    Ref.columns (a ++ ' ' :: b) = Ref.columns a + 1 + Ref.columns b := by
  rw [columns_append_fresh a b (c := ' ') (by decide) (by decide), columns_space]
  omega

/-- A character typed takes no column back. -/
theorem le_type (t : Ref.Typing) (c : Char) : t.columns ≤ (t.type c).columns := by
  unfold Ref.Typing.type
  split
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

/-- A text typed takes no column back. -/
theorem le_foldl :
    ∀ (cs : List Char) (t : Ref.Typing), t.columns ≤ (cs.foldl Ref.Typing.type t).columns
  | [], _ => Nat.le_refl _
  | c :: cs, t => Nat.le_trans (le_type t c) (le_foldl cs (t.type c))

/-- A start of a text takes no more columns than the text. -/
theorem columns_prefix {a b : List Char} (h : a <+: b) : Ref.columns a ≤ Ref.columns b := by
  obtain ⟨r, rfl⟩ := h
  unfold Ref.columns
  rw [List.foldl_append]
  exact le_foldl r _

/-- Blanks take a column each. -/
theorem columns_replicate (n : Nat) : Ref.columns (List.replicate n ' ') = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, columns_space, ih]
    omega

/-- A text and then blanks take a column more for each blank. -/
theorem columns_append_blanks (a : List Char) (n : Nat) :
    Ref.columns (a ++ List.replicate n ' ') = Ref.columns a + n := by
  cases n with
  | zero => rw [List.replicate_zero, List.append_nil, Nat.add_zero]
  | succ n =>
    rw [List.replicate_succ, columns_append_space, columns_replicate]
    omega

/-! ## The columns of a text as linger draws it -/

/-- linger draws a blank as a blank. -/
theorem drawnChar_space : drawnChar ' ' = ' ' := by decide

/-- linger draws what it drew as it is. -/
theorem drawnChar_drawnChar (c : Char) : drawnChar (drawnChar c) = drawnChar c := by
  by_cases h : Target.Name.bidiControl c = true
  · have e : drawnChar c = '\uFFFD' := by
      unfold drawnChar
      rw [ite_eq_left h]
    rw [e]
    decide
  · have e : drawnChar c = c := by
      unfold drawnChar
      rw [ite_eq_right h]
    rw [e, e]

/-- **Two texts drawn alike, character by character, take the same columns as linger draws
them.** -/
theorem drawnColumns_map_same {f g : Char → Char}
    (same : ∀ c, Same (drawnChar (f c)) (drawnChar (g c))) (cs : List Char) :
    drawnColumns (cs.map f) = drawnColumns (cs.map g) := by
  have :=
    (alike_foldl_map (f := drawnChar ∘ f) (g := drawnChar ∘ g) same cs
        (Alike.refl Ref.Typing.start)).cols
  unfold drawnColumns Ref.columns
  rw [List.map_map, List.map_map, this, Nat.add_zero]

/-- A text each of whose characters is drawn alike itself takes the columns it does as linger
draws it. -/
theorem drawnColumns_map {f : Char → Char} (same : ∀ c, Same (drawnChar (f c)) (drawnChar c))
    (cs : List Char) : drawnColumns (cs.map f) = drawnColumns cs := by
  have := drawnColumns_map_same (f := f) (g := id) same cs
  rwa [List.map_id] at this

/-- No text takes no column. -/
theorem drawnColumns_nil : drawnColumns [] = 0 := rfl

/-- A character drawn as one of one column that is no regional indicator, and then a text, take a
column more than the text. -/
theorem drawnColumns_cons_one {c : Char} (hw : Ref.width (drawnChar c) = 1)
    (hr : Ref.regional (drawnChar c) = false) (b : List Char) :
    drawnColumns (c :: b) = 1 + drawnColumns b := columns_cons_one hw hr (b.map drawnChar)

/-- A character drawn as one of one column that is no regional indicator takes a column. -/
theorem drawnColumns_single {c : Char} (hw : Ref.width (drawnChar c) = 1)
    (hr : Ref.regional (drawnChar c) = false) : drawnColumns [c] = 1 :=
  (drawnColumns_cons_one hw hr []).trans (show 1 + drawnColumns [] = 1 from rfl)

/-- A blank and then a text take a column more than the text, as linger draws them. -/
theorem drawnColumns_space (b : List Char) : drawnColumns (' ' :: b) = 1 + drawnColumns b :=
  drawnColumns_cons_one (by decide) (by decide) b

/-- A text split before a character drawn as one of a column or more that is no regional indicator
takes the columns of its parts, as linger draws them. -/
theorem drawnColumns_append_fresh (a b : List Char) {c : Char} (hw : Ref.width (drawnChar c) ≠ 0)
    (hr : Ref.regional (drawnChar c) = false) :
    drawnColumns (a ++ c :: b) = drawnColumns a + drawnColumns (c :: b) := by
  unfold drawnColumns
  rw [List.map_append, List.map_cons]
  exact columns_append_fresh _ _ hw hr

/-- A text split after a blank takes the columns of its parts and the blank's, as linger draws
them. -/
theorem drawnColumns_append_space (a b : List Char) :
    drawnColumns (a ++ ' ' :: b) = drawnColumns a + 1 + drawnColumns b := by
  unfold drawnColumns
  rw [List.map_append, List.map_cons, drawnChar_space]
  exact columns_append_space _ _

/-- A start of a text takes no more columns than the text, as linger draws them. -/
theorem drawnColumns_prefix {a b : List Char} (h : a <+: b) : drawnColumns a ≤ drawnColumns b :=
  columns_prefix (List.IsPrefix.map drawnChar h)

/-- Blanks take a column each, as linger draws them. -/
theorem drawnColumns_replicate (n : Nat) : drawnColumns (List.replicate n ' ') = n := by
  unfold drawnColumns
  rw [List.map_replicate, drawnChar_space]
  exact columns_replicate n

/-- A text and then blanks take a column more for each blank, as linger draws them. -/
theorem drawnColumns_append_blanks (a : List Char) (n : Nat) :
    drawnColumns (a ++ List.replicate n ' ') = drawnColumns a + n := by
  unfold drawnColumns
  rw [List.map_append, List.map_replicate, drawnChar_space]
  exact columns_append_blanks _ n

/-- An ellipsis takes a column. -/
theorem drawnColumns_ellipsis : drawnColumns ['…'] = 1 := by decide +kernel

/-! ## Texts that join no glyph before them -/

/-- Whether a text is empty or opens with a character drawn as one of a column or more that is no
regional indicator, which joins no glyph before it. -/
@[reducible]
def Opens : List Char → Prop
  | [] => True
  | c :: _ => Ref.width (drawnChar c) ≠ 0 ∧ Ref.regional (drawnChar c) = false

/-- **A text split before a part that joins no glyph before it takes the columns of its parts**, as
linger draws them. -/
theorem drawnColumns_append_opens (a : List Char) {b : List Char} (h : Opens b) :
    drawnColumns (a ++ b) = drawnColumns a + drawnColumns b := by
  cases b with
  | nil => rw [List.append_nil, drawnColumns_nil, Nat.add_zero]
  | cons c b =>
    obtain ⟨hw, hr⟩ := h
    exact drawnColumns_append_fresh a b hw hr

/-- A text opens with a blank. -/
theorem opens_space (b : List Char) : Opens (' ' :: b) := ⟨by decide, by decide⟩

/-- An ellipsis joins no glyph before it. -/
theorem opens_ellipsis : Opens ['…'] := ⟨by decide +kernel, by decide +kernel⟩

/-- Two texts that join no glyph before them make one. -/
theorem opens_append {a b : List Char} (ha : Opens a) (hb : Opens b) : Opens (a ++ b) := by
  cases a with
  | nil => exact hb
  | cons c a => exact ha

/-- A start of a text that joins no glyph before it joins none. -/
theorem opens_prefix {a b : List Char} (h : a <+: b) (hb : Opens b) : Opens a := by
  obtain ⟨t, rfl⟩ := h
  cases a with
  | nil => trivial
  | cons c a => exact hb

/-- Texts that join no glyph before them, one after another, make one. -/
theorem opens_flatten : ∀ {ls : List (List Char)}, (∀ l ∈ ls, Opens l) → Opens ls.flatten
  | [], _ => trivial
  | l :: _, h =>
    opens_append (h l List.mem_cons_self)
      (opens_flatten fun m hm => h m (List.mem_cons_of_mem l hm))

/-- Blanks join no glyph before them. -/
theorem opens_replicate (n : Nat) : Opens (List.replicate n ' ') := by
  cases n with
  | zero => trivial
  | succ n => exact opens_space _

/-- A text that joins no glyph before it, each character drawn alike itself, joins none. -/
theorem opens_map {f : Char → Char} (same : ∀ c, Same (drawnChar (f c)) (drawnChar c))
    {cs : List Char} (h : Opens cs) : Opens (cs.map f) := by
  cases cs with
  | nil => trivial
  | cons c cs =>
    obtain ⟨hw, hr⟩ := h
    rw [List.map_cons]
    exact
      ⟨by
        rw [(same c).wide]
        exact hw, by
        rw [(same c).flag]
        exact hr⟩

/-- **Texts that each join no glyph before them, one after another, take the columns of each.** -/
theorem drawnColumns_flatten :
    ∀ {ls : List (List Char)},
      (∀ l ∈ ls, Opens l) → drawnColumns ls.flatten = (ls.map drawnColumns).sum
  | [], _ => rfl
  | l :: ls, h => by
    have rest : ∀ m ∈ ls, Opens m := fun m hm => h m (List.mem_cons_of_mem l hm)
    rw [List.flatten_cons, drawnColumns_append_opens l (opens_flatten rest),
      drawnColumns_flatten rest, List.map_cons, List.sum_cons]

/-! ## Where a text may be cut -/

/-- The reference after the first `n` characters of `cs`, as linger draws them. -/
def typedAt (cs : List Char) (n : Nat) : Ref.Typing :=
  ((cs.map drawnChar).take n).foldl Ref.Typing.type Ref.Typing.start

/-- The reference after a text's first `n` characters has taken the columns they take. -/
theorem typedAt_columns (cs : List Char) (n : Nat) :
    (typedAt cs n).columns = drawnColumns (cs.take n) := by
  unfold typedAt drawnColumns Ref.columns
  rw [List.map_take]

/-- A text whose characters from the `i`th are `c` and then `rest`. -/
theorem drop_eq_cons :
    ∀ {cs rest : List Char} {c : Char} {i : Nat},
      cs.drop i = c :: rest →
        cs.take (i + 1) = cs.take i ++ [c] ∧ cs.drop (i + 1) = rest ∧ i < cs.length
  | [], _, _, _, h => by simp at h
  | d :: ds, rest, c, 0, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, Nat.zero_lt_succ _⟩
  | _ :: ds, _, _, k + 1, h => by
    obtain ⟨h1, h2, h3⟩ := drop_eq_cons (cs := ds) (i := k) h
    exact
      ⟨by rw [List.take_succ_cons, List.take_succ_cons, h1, List.cons_append], h2,
        Nat.succ_lt_succ h3⟩

/-- The reference after one more character of a text has typed it. -/
theorem typedAt_succ {cs rest : List Char} {c : Char} {i : Nat} (h : cs.drop i = c :: rest) :
    typedAt cs (i + 1) = (typedAt cs i).type (drawnChar c) := by
  unfold typedAt
  rw [← List.map_take, ← List.map_take, (drop_eq_cons h).1, List.map_append, List.foldl_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

/-- More of a text takes no fewer columns. -/
theorem typedAt_mono (cs : List Char) {m n : Nat} (h : m ≤ n) :
    (typedAt cs m).columns ≤ (typedAt cs n).columns := by
  rw [typedAt_columns, typedAt_columns]
  exact drawnColumns_prefix (List.take_prefix_take_left h)

/-- Whether a text's `i`th character begins a glyph of its own, as the reference types the text
from `t`: whether it joins none after the characters before it. -/
theorem begins_drop :
    ∀ (cs : List Char) (t : Ref.Typing) (i : Nat) {c : Char} {rest : List Char},
      cs.drop i = c :: rest →
        (t.begins cs).getD i true = !((cs.take i).foldl Ref.Typing.type t).joins c
  | [], _, _, _, _, h => by simp at h
  | d :: ds, t, 0, c, rest, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | d :: ds, t, k + 1, _, _, h => begins_drop ds (t.type d) k h

/-- A text may be cut before its `i`th character, but its first, as linger draws it, when that
character joins no glyph after the ones before it. -/
theorem cuts_drop {cs rest : List Char} {c : Char} {i : Nat} (h : cs.drop i = c :: rest)
    (h0 : i ≠ 0) : Ref.cuts (cs.map drawnChar) i = !(typedAt cs i).joins (drawnChar c) := by
  have hd : (cs.map drawnChar).drop i = drawnChar c :: rest.map drawnChar := by
    rw [← List.map_drop, h, List.map_cons]
  unfold Ref.cuts typedAt
  rw [begins_drop _ _ i hd, beq_eq_false_iff_ne.mpr h0, Bool.false_or]

/-- Past its last character, a text's characters begin no more glyphs. -/
theorem begins_getD_length :
    ∀ (cs : List Char) (t : Ref.Typing), (t.begins cs).getD cs.length true = true
  | [], _ => rfl
  | c :: cs, t => begins_getD_length cs (t.type c)

/-- A text may be cut at its end. -/
theorem cuts_length (D : List Char) : Ref.cuts D D.length = true := by
  unfold Ref.cuts
  rw [begins_getD_length, Bool.or_true]

/-! ## The longest start that fits -/

/-- The most of a list, from `a`: no less than `a` or any element, and `a` or an element. -/
theorem foldl_max_spec :
    ∀ (l : List Nat) (a : Nat),
      a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) ∧ (l.foldl max a = a ∨ l.foldl max a ∈ l)
  | [], a => ⟨Nat.le_refl a, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
  | x :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec l (max a x)
    refine ⟨Nat.le_trans (Nat.le_max_left a x) h1, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right a _) h1
      · exact h2 y hy
    · show l.foldl max (max a x) = a ∨ l.foldl max (max a x) ∈ x :: l
      rcases h3 with h | h
      · rw [h, Nat.max_def]
        by_cases hax : a ≤ x
        · rw [ite_eq_left hax]
          exact Or.inr List.mem_cons_self
        · rw [ite_eq_right hax]
          exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem x h)

/-- The most of a list from 0 is an element no element exceeds. -/
theorem foldl_max_eq {l : List Nat} {r : Nat} (hr : r ∈ l) (hub : ∀ x ∈ l, x ≤ r) :
    l.foldl max 0 = r := by
  obtain ⟨-, h2, h3⟩ := foldl_max_spec l 0
  have hge := h2 r hr
  rcases h3 with h | h
  · omega
  · have := hub _ h
    omega

/-- `r` characters are the longest start of `cs` that fits `room` columns as linger draws it and
parts no glyph from a character that joins it. -/
structure Longest (room : Nat) (cs : List Char) (r : Nat) : Prop where
  /-- They are of the text. -/
  le : r ≤ cs.length
  /-- They fit the room. -/
  fits : drawnColumns (cs.take r) ≤ room
  /-- They part no glyph from a character that joins it. -/
  cuts : Ref.cuts (cs.map drawnChar) r = true
  /-- No more that fit the room part no glyph from a character that joins it. -/
  most :
    ∀ n,
      r < n →
        n ≤ cs.length → drawnColumns (cs.take n) ≤ room → Ref.cuts (cs.map drawnChar) n = false

/-- The longest start that fits a room is what `Listing.fit` keeps. -/
theorem fit_eq_take {room : Nat} {cs : List Char} {r : Nat} (h : Longest room cs r) :
    Listing.fit room cs = cs.take r := by
  unfold Listing.fit
  congr 1
  apply foldl_max_eq
  · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le h.le, h.fits, h.cuts⟩
  · intro x hx
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    exact
      Nat.not_lt.mp fun hlt => by
        rw [h.most x hlt (by omega) hx2] at hx3
        exact Bool.false_ne_true hx3

/-- **linger's count of what fits a room is the longest start that fits it and parts no glyph from
a character that joins it**: after the first `i` characters, with `last` the most before a glyph
that fit, and no cut between `last` and `i`. -/
theorem fitCount_longest (room : Nat) (cs : List Char) :
    ∀ (rest : List Char) (t : Ref.Typing) (i last : Nat),
      cs.drop i = rest →
        t = typedAt cs i →
        i ≤ cs.length →
        t.columns ≤ room →
        last ≤ i →
        (typedAt cs last).columns ≤ room →
        Ref.cuts (cs.map drawnChar) last = true →
        (∀ n, last < n → n < i → Ref.cuts (cs.map drawnChar) n = false) →
        Longest room cs (Listing.fitCount room t i last rest)
  | [], t, i, _, hd, ht, hi, hfit, _, _, _, _ => by
    show Longest room cs i
    have hlen : cs.length ≤ i := List.drop_eq_nil_iff.mp hd
    subst ht
    refine ⟨hi, ?_, ?_, fun n h1 h2 _ => absurd h2 (by omega)⟩
    · rw [← typedAt_columns]
      exact hfit
    · have e : i = (cs.map drawnChar).length := by
        rw [List.length_map]
        omega
      rw [e]
      exact cuts_length _
  | c :: rest, t, i, last, hd, ht, hi, hfit, hl, hlf, hlc, hgap => by
    subst ht
    obtain ⟨-, hdrop, hlt⟩ := drop_eq_cons hd
    have hs := typedAt_succ hd
    have hcut :
      (typedAt cs i).joins (drawnChar c) = false → Ref.cuts (cs.map drawnChar) i = true := by
      intro hj
      by_cases h0 : i = 0
      · rw [h0]
        rfl
      · rw [cuts_drop hd h0, hj, Bool.not_false]
    have hjoin :
      (typedAt cs i).joins (drawnChar c) = true →
        ∀ n, last < n → n < i + 1 → Ref.cuts (cs.map drawnChar) n = false := by
      intro hj n h1 h2
      by_cases hn : n < i
      · exact hgap n h1 hn
      · have e : n = i := by omega
        rw [e, cuts_drop hd (by omega), hj, Bool.not_true]
    have hover :
      ∀ n,
        i + 1 ≤ n →
          drawnColumns (cs.take n) ≤ room →
          ¬((typedAt cs i).type (drawnChar c)).columns ≤ room → False := by
      intro n hn hc hf
      have h1 := typedAt_mono cs hn
      rw [hs, typedAt_columns cs n] at h1
      omega
    simp only [Listing.fitCount]
    by_cases hf : ((typedAt cs i).type (drawnChar c)).columns ≤ room
    · rw [ite_eq_left hf]
      by_cases hj : (typedAt cs i).joins (drawnChar c) = true
      · rw [ite_eq_left hj]
        exact
          fitCount_longest room cs rest _ (i + 1) last hdrop hs.symm hlt hf (by omega) hlf hlc
            (hjoin hj)
      · rw [ite_eq_right hj]
        exact
          fitCount_longest room cs rest _ (i + 1) i hdrop hs.symm hlt hf (by omega) hfit
            (hcut (by simpa using hj)) fun n h1 h2 => absurd h2 (by omega)
    · rw [ite_eq_right hf]
      by_cases hj : (typedAt cs i).joins (drawnChar c) = true
      · rw [ite_eq_left hj]
        refine
          ⟨by omega, by
            rw [← typedAt_columns]
            exact hlf, hlc, fun n h1 _ h3 => ?_⟩
        by_cases hn : n < i + 1
        · exact hjoin hj n h1 hn
        · exact (hover n (by omega) h3 hf).elim
      · rw [ite_eq_right hj]
        exact
          ⟨by omega, by
            rw [← typedAt_columns]
            exact hfit, hcut (by simpa using hj), fun n h1 _ h3 => (hover n (by omega) h3 hf).elim⟩

/-- What linger's cut of a text to a room keeps is the longest start that fits it and parts no
glyph from a character that joins it. -/
theorem takeCols_longest (room : Nat) (cs : List Char) :
    Longest room cs (Listing.fitCount room Ref.Typing.start 0 0 cs) :=
  fitCount_longest room cs cs _ 0 0 rfl rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl 0)
    (Nat.zero_le _) rfl fun n _ h2 => absurd h2 (Nat.not_lt_zero n)

/-- **`takeCols` is the specification's `fit`.** -/
theorem takeCols_eq_fit (room : Nat) (cs : List Char) :
    Listing.takeCols room cs = Listing.fit room cs := (fit_eq_take (takeCols_longest room cs)).symm

/-- What `takeCols` keeps fits its room. -/
theorem drawnColumns_takeCols (room : Nat) (cs : List Char) :
    drawnColumns (Listing.takeCols room cs) ≤ room := (takeCols_longest room cs).fits

/-- What `takeCols` keeps is a start of the text. -/
theorem takeCols_prefix (room : Nat) (cs : List Char) : Listing.takeCols room cs <+: cs :=
  List.take_prefix _ cs

end Linger.Display
