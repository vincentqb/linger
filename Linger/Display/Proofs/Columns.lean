module

import Linger.Display.CoreSpec
import all Linger.Display.CoreCode.Listing

namespace Linger.Display

open Terminal.Vt

structure Alike (k : Nat) (t u : Ref.Typing) : Prop where
  cols : t.columns = u.columns + k
  wide : t.width = u.width
  baseWide : Ref.width t.base = Ref.width u.base
  flag : Ref.regional t.base = Ref.regional u.base
  count : t.marks.length = u.marks.length
  vs16 : '\uFE0F' ∈ t.marks ↔ '\uFE0F' ∈ u.marks

structure Same (c d : Char) : Prop where
  wide : Ref.width c = Ref.width d
  flag : Ref.regional c = Ref.regional d
  vs16 : '\uFE0F' = c ↔ '\uFE0F' = d

theorem Same.refl (c : Char) : Same c c := ⟨rfl, rfl, Iff.rfl⟩

theorem Alike.refl (t : Ref.Typing) : Alike 0 t t :=
  ⟨(Nat.add_zero _).symm, rfl, rfl, rfl, rfl, Iff.rfl⟩

theorem isEmpty_eq {l m : List Char} (h : l.length = m.length) : l.isEmpty = m.isEmpty := by
  cases l <;> cases m <;> simp_all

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

theorem alike_foldl {k : Nat} :
    ∀ (cs : List Char) {t u : Ref.Typing},
      Alike k t u → Alike k (cs.foldl Ref.Typing.type t) (cs.foldl Ref.Typing.type u)
  | [], _, _, h => h
  | c :: cs, _, _, h => alike_foldl cs (alike_type h (Same.refl c))

theorem alike_foldl_map {k : Nat} {f g : Char → Char} (same : ∀ c, Same (f c) (g c)) :
    ∀ (cs : List Char) {t u : Ref.Typing},
      Alike k t u →
        Alike k ((cs.map f).foldl Ref.Typing.type t) ((cs.map g).foldl Ref.Typing.type u)
  | [], _, _, h => h
  | c :: cs, _, _, h => alike_foldl_map same cs (alike_type h (same c))

theorem joins_fresh {t : Ref.Typing} {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) : t.joins c = false := by
  unfold Ref.Typing.joins
  rw [hr, Bool.false_and, Bool.false_and, Bool.or_false]
  exact beq_eq_false_iff_ne.mpr hw

theorem type_fresh {t : Ref.Typing} {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) :
    t.type c =
      { columns := t.columns + Ref.width c, base := c, marks := [], width := Ref.width c } := by
  unfold Ref.Typing.type
  rw [joins_fresh hw hr, ite_eq_right Bool.false_ne_true]

theorem alike_fresh (t : Ref.Typing) {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) : Alike t.columns (t.type c) (Ref.Typing.start.type c) := by
  rw [type_fresh hw hr, type_fresh hw hr]
  exact
    ⟨by
      show t.columns + Ref.width c = 0 + Ref.width c + t.columns
      omega, rfl, rfl, rfl, rfl, Iff.rfl⟩

theorem columns_append_fresh (a b : List Char) {c : Char} (hw : Ref.width c ≠ 0)
    (hr : Ref.regional c = false) :
    Ref.columns (a ++ c :: b) = Ref.columns a + Ref.columns (c :: b) := by
  have h := (alike_foldl b (alike_fresh (a.foldl Ref.Typing.type Ref.Typing.start) hw hr)).cols
  unfold Ref.columns
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, h]
  omega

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

theorem columns_space (b : List Char) : Ref.columns (' ' :: b) = 1 + Ref.columns b :=
  columns_cons_one (by decide) (by decide) b

theorem columns_append_space (a b : List Char) :
    Ref.columns (a ++ ' ' :: b) = Ref.columns a + 1 + Ref.columns b := by
  rw [columns_append_fresh a b (c := ' ') (by decide) (by decide), columns_space]
  omega

theorem le_type (t : Ref.Typing) (c : Char) : t.columns ≤ (t.type c).columns := by
  unfold Ref.Typing.type
  split
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

theorem le_foldl :
    ∀ (cs : List Char) (t : Ref.Typing), t.columns ≤ (cs.foldl Ref.Typing.type t).columns
  | [], _ => Nat.le_refl _
  | c :: cs, t => Nat.le_trans (le_type t c) (le_foldl cs (t.type c))

theorem columns_prefix {a b : List Char} (h : a <+: b) : Ref.columns a ≤ Ref.columns b := by
  obtain ⟨r, rfl⟩ := h
  unfold Ref.columns
  rw [List.foldl_append]
  exact le_foldl r _

theorem columns_replicate (n : Nat) : Ref.columns (List.replicate n ' ') = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, columns_space, ih]
    omega

theorem columns_append_blanks (a : List Char) (n : Nat) :
    Ref.columns (a ++ List.replicate n ' ') = Ref.columns a + n := by
  cases n with
  | zero => rw [List.replicate_zero, List.append_nil, Nat.add_zero]
  | succ n =>
    rw [List.replicate_succ, columns_append_space, columns_replicate]
    omega

theorem drawnChar_space : drawnChar ' ' = ' ' := by decide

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

theorem drawnColumns_map_same {f g : Char → Char}
    (same : ∀ c, Same (drawnChar (f c)) (drawnChar (g c))) (cs : List Char) :
    drawnColumns (cs.map f) = drawnColumns (cs.map g) := by
  have :=
    (alike_foldl_map (f := drawnChar ∘ f) (g := drawnChar ∘ g) same cs
        (Alike.refl Ref.Typing.start)).cols
  unfold drawnColumns Ref.columns
  rw [List.map_map, List.map_map, this, Nat.add_zero]

theorem drawnColumns_map {f : Char → Char} (same : ∀ c, Same (drawnChar (f c)) (drawnChar c))
    (cs : List Char) : drawnColumns (cs.map f) = drawnColumns cs := by
  have := drawnColumns_map_same (f := f) (g := id) same cs
  rwa [List.map_id] at this

theorem drawnColumns_nil : drawnColumns [] = 0 := rfl

theorem drawnColumns_cons_one {c : Char} (hw : Ref.width (drawnChar c) = 1)
    (hr : Ref.regional (drawnChar c) = false) (b : List Char) :
    drawnColumns (c :: b) = 1 + drawnColumns b := columns_cons_one hw hr (b.map drawnChar)

theorem drawnColumns_single {c : Char} (hw : Ref.width (drawnChar c) = 1)
    (hr : Ref.regional (drawnChar c) = false) : drawnColumns [c] = 1 :=
  (drawnColumns_cons_one hw hr []).trans (show 1 + drawnColumns [] = 1 from rfl)

theorem drawnColumns_space (b : List Char) : drawnColumns (' ' :: b) = 1 + drawnColumns b :=
  drawnColumns_cons_one (by decide) (by decide) b

theorem drawnColumns_append_fresh (a b : List Char) {c : Char} (hw : Ref.width (drawnChar c) ≠ 0)
    (hr : Ref.regional (drawnChar c) = false) :
    drawnColumns (a ++ c :: b) = drawnColumns a + drawnColumns (c :: b) := by
  unfold drawnColumns
  rw [List.map_append, List.map_cons]
  exact columns_append_fresh _ _ hw hr

theorem drawnColumns_append_space (a b : List Char) :
    drawnColumns (a ++ ' ' :: b) = drawnColumns a + 1 + drawnColumns b := by
  unfold drawnColumns
  rw [List.map_append, List.map_cons, drawnChar_space]
  exact columns_append_space _ _

theorem drawnColumns_prefix {a b : List Char} (h : a <+: b) : drawnColumns a ≤ drawnColumns b :=
  columns_prefix (List.IsPrefix.map drawnChar h)

theorem drawnColumns_replicate (n : Nat) : drawnColumns (List.replicate n ' ') = n := by
  unfold drawnColumns
  rw [List.map_replicate, drawnChar_space]
  exact columns_replicate n

theorem drawnColumns_append_blanks (a : List Char) (n : Nat) :
    drawnColumns (a ++ List.replicate n ' ') = drawnColumns a + n := by
  unfold drawnColumns
  rw [List.map_append, List.map_replicate, drawnChar_space]
  exact columns_append_blanks _ n

theorem drawnColumns_ellipsis : drawnColumns ['…'] = 1 := by decide +kernel

@[reducible]
def Opens : List Char → Prop
  | [] => True
  | c :: _ => Ref.width (drawnChar c) ≠ 0 ∧ Ref.regional (drawnChar c) = false

theorem drawnColumns_append_opens (a : List Char) {b : List Char} (h : Opens b) :
    drawnColumns (a ++ b) = drawnColumns a + drawnColumns b := by
  cases b with
  | nil => rw [List.append_nil, drawnColumns_nil, Nat.add_zero]
  | cons c b =>
    obtain ⟨hw, hr⟩ := h
    exact drawnColumns_append_fresh a b hw hr

theorem opens_space (b : List Char) : Opens (' ' :: b) := ⟨by decide, by decide⟩

theorem opens_ellipsis : Opens ['…'] := ⟨by decide +kernel, by decide +kernel⟩

theorem opens_append {a b : List Char} (ha : Opens a) (hb : Opens b) : Opens (a ++ b) := by
  cases a with
  | nil => exact hb
  | cons c a => exact ha

theorem opens_prefix {a b : List Char} (h : a <+: b) (hb : Opens b) : Opens a := by
  obtain ⟨t, rfl⟩ := h
  cases a with
  | nil => trivial
  | cons c a => exact hb

theorem opens_flatten : ∀ {ls : List (List Char)}, (∀ l ∈ ls, Opens l) → Opens ls.flatten
  | [], _ => trivial
  | l :: _, h =>
    opens_append (h l List.mem_cons_self)
      (opens_flatten fun m hm => h m (List.mem_cons_of_mem l hm))

theorem opens_replicate (n : Nat) : Opens (List.replicate n ' ') := by
  cases n with
  | zero => trivial
  | succ n => exact opens_space _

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

theorem drawnColumns_flatten :
    ∀ {ls : List (List Char)},
      (∀ l ∈ ls, Opens l) → drawnColumns ls.flatten = (ls.map drawnColumns).sum
  | [], _ => rfl
  | l :: ls, h => by
    have rest : ∀ m ∈ ls, Opens m := fun m hm => h m (List.mem_cons_of_mem l hm)
    rw [List.flatten_cons, drawnColumns_append_opens l (opens_flatten rest),
      drawnColumns_flatten rest, List.map_cons, List.sum_cons]

def typedAt (cs : List Char) (n : Nat) : Ref.Typing :=
  ((cs.map drawnChar).take n).foldl Ref.Typing.type Ref.Typing.start

theorem typedAt_columns (cs : List Char) (n : Nat) :
    (typedAt cs n).columns = drawnColumns (cs.take n) := by
  unfold typedAt drawnColumns Ref.columns
  rw [List.map_take]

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

theorem typedAt_succ {cs rest : List Char} {c : Char} {i : Nat} (h : cs.drop i = c :: rest) :
    typedAt cs (i + 1) = (typedAt cs i).type (drawnChar c) := by
  unfold typedAt
  rw [← List.map_take, ← List.map_take, (drop_eq_cons h).1, List.map_append, List.foldl_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

theorem typedAt_mono (cs : List Char) {m n : Nat} (h : m ≤ n) :
    (typedAt cs m).columns ≤ (typedAt cs n).columns := by
  rw [typedAt_columns, typedAt_columns]
  exact drawnColumns_prefix (List.take_prefix_take_left h)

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

theorem cuts_drop {cs rest : List Char} {c : Char} {i : Nat} (h : cs.drop i = c :: rest)
    (h0 : i ≠ 0) : Ref.cuts (cs.map drawnChar) i = !(typedAt cs i).joins (drawnChar c) := by
  have hd : (cs.map drawnChar).drop i = drawnChar c :: rest.map drawnChar := by
    rw [← List.map_drop, h, List.map_cons]
  unfold Ref.cuts typedAt
  rw [begins_drop _ _ i hd, beq_eq_false_iff_ne.mpr h0, Bool.false_or]

theorem begins_getD_length :
    ∀ (cs : List Char) (t : Ref.Typing), (t.begins cs).getD cs.length true = true
  | [], _ => rfl
  | c :: cs, t => begins_getD_length cs (t.type c)

theorem cuts_length (D : List Char) : Ref.cuts D D.length = true := by
  unfold Ref.cuts
  rw [begins_getD_length, Bool.or_true]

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

theorem foldl_max_eq {l : List Nat} {r : Nat} (hr : r ∈ l) (hub : ∀ x ∈ l, x ≤ r) :
    l.foldl max 0 = r := by
  obtain ⟨-, h2, h3⟩ := foldl_max_spec l 0
  have hge := h2 r hr
  rcases h3 with h | h
  · omega
  · have := hub _ h
    omega

structure Longest (room : Nat) (cs : List Char) (r : Nat) : Prop where
  le : r ≤ cs.length
  fits : drawnColumns (cs.take r) ≤ room
  cuts : Ref.cuts (cs.map drawnChar) r = true
  most :
    ∀ n,
      r < n →
        n ≤ cs.length → drawnColumns (cs.take n) ≤ room → Ref.cuts (cs.map drawnChar) n = false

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

theorem takeCols_longest (room : Nat) (cs : List Char) :
    Longest room cs (Listing.fitCount room Ref.Typing.start 0 0 cs) :=
  fitCount_longest room cs cs _ 0 0 rfl rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl 0)
    (Nat.zero_le _) rfl fun n _ h2 => absurd h2 (Nat.not_lt_zero n)

theorem takeCols_eq_fit (room : Nat) (cs : List Char) :
    Listing.takeCols room cs = Listing.fit room cs := (fit_eq_take (takeCols_longest room cs)).symm

theorem drawnColumns_takeCols (room : Nat) (cs : List Char) :
    drawnColumns (Listing.takeCols room cs) ≤ room := (takeCols_longest room cs).fits

theorem takeCols_prefix (room : Nat) (cs : List Char) : Listing.takeCols room cs <+: cs :=
  List.take_prefix _ cs

end Linger.Display
