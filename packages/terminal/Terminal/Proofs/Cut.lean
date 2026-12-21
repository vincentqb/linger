module

public import Terminal.CoreSpec
import Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Cut

/-! # The cut between glyphs is the specification's

`Cut.glyphs` counts in one pass the longest start of a text within a room that ends between glyphs,
`Vt.Ref.glyphsWithin` (`glyphs_eq`). A start of a text that takes more than the room keeps what
the text keeps (`glyphsWithin_prefix`), and the bytes an OSC keeps of a text's UTF-8 read as the
text or as such a start (`titleText_take`), so a run cuts a long title as it cuts its whole text
(`title_take`). -/

namespace Terminal.Cut

open Terminal.Vt

/-! ## Where a text may be cut -/

/-- The reference after a text's first `n` characters. -/
def typedAt (cs : List Char) (n : Nat) : Ref.Typing :=
  (cs.take n).foldl Ref.Typing.type Ref.Typing.start

/-- What a text's first `n` characters take, each what `size` gives it. -/
def usedAt (size : Char → Nat) (cs : List Char) (n : Nat) : Nat := ((cs.take n).map size).sum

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
    typedAt cs (i + 1) = (typedAt cs i).type c := by
  unfold typedAt
  rw [(drop_eq_cons h).1, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One more character of a text takes what it takes more. -/
theorem usedAt_succ (size : Char → Nat) {cs rest : List Char} {c : Char} {i : Nat}
    (h : cs.drop i = c :: rest) : usedAt size cs (i + 1) = usedAt size cs i + size c := by
  unfold usedAt
  rw [(drop_eq_cons h).1, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

/-- A start of a text takes no more than the text. -/
theorem sum_prefix (size : Char → Nat) {l m : List Char} (h : l <+: m) :
    (l.map size).sum ≤ (m.map size).sum := by
  obtain ⟨t, rfl⟩ := h
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- More of a text takes no less. -/
theorem usedAt_mono (size : Char → Nat) (cs : List Char) {m n : Nat} (h : m ≤ n) :
    usedAt size cs m ≤ usedAt size cs n := sum_prefix size (List.take_prefix_take_left h)

/-- All of a text takes what its characters take. -/
theorem usedAt_length (size : Char → Nat) (cs : List Char) :
    usedAt size cs cs.length = (cs.map size).sum := by
  unfold usedAt
  rw [List.take_length]

/-- Whether a text's `i`th character begins a glyph, as the reference types the text from `t`:
whether it joins none after the characters before it. -/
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

/-- A text may be cut before its `i`th character, but its first, when that character joins no
glyph after the ones before it. -/
theorem cuts_drop {cs rest : List Char} {c : Char} {i : Nat} (h : cs.drop i = c :: rest)
    (h0 : i ≠ 0) : Ref.cuts cs i = !(typedAt cs i).joins c := by
  unfold Ref.cuts typedAt
  rw [begins_drop _ _ i h, beq_eq_false_iff_ne.mpr h0, Bool.false_or]

/-- Past its last character, a text's characters begin no more glyphs. -/
theorem begins_getD_length :
    ∀ (cs : List Char) (t : Ref.Typing), (t.begins cs).getD cs.length true = true
  | [], _ => rfl
  | c :: cs, t => begins_getD_length cs (t.type c)

/-- A text may be cut at its end. -/
theorem cuts_length (cs : List Char) : Ref.cuts cs cs.length = true := by
  unfold Ref.cuts
  rw [begins_getD_length, Bool.or_true]

/-- Before its end, a text may be cut where any text it begins may. -/
theorem cuts_append {D E : List Char} {n : Nat} (h : n < D.length) :
    Ref.cuts (D ++ E) n = Ref.cuts D n := by
  obtain ⟨c, rest, hd⟩ : ∃ c rest, D.drop n = c :: rest := by
    cases e : D.drop n with
    | nil =>
      rw [List.drop_eq_nil_iff] at e
      omega
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hd' : (D ++ E).drop n = c :: (rest ++ E) := by
    rw [List.drop_append_of_le_length (Nat.le_of_lt h), hd, List.cons_append]
  unfold Ref.cuts
  rw [begins_drop _ _ n hd, begins_drop _ _ n hd', List.take_append_of_le_length (Nat.le_of_lt h)]

/-! ## The longest start within a room -/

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

/-- `r` characters are the longest start of `cs` within `room`, each character taking what `size`
gives it, that ends between glyphs. -/
structure Longest (size : Char → Nat) (room : Nat) (cs : List Char) (r : Nat) : Prop where
  /-- They are of the text. -/
  le : r ≤ cs.length
  /-- They fit the room. -/
  fits : usedAt size cs r ≤ room
  /-- They end between glyphs. -/
  cuts : Ref.cuts cs r = true
  /-- No more characters that fit the room end between glyphs. -/
  most : ∀ n, r < n → n ≤ cs.length → usedAt size cs n ≤ room → Ref.cuts cs n = false

/-- The longest start within a room that ends between glyphs is what `Ref.glyphsWithin` keeps. -/
theorem glyphsWithin_eq_take {size : Char → Nat} {room : Nat} {cs : List Char} {r : Nat}
    (h : Longest size room cs r) : Ref.glyphsWithin size room cs = cs.take r := by
  unfold Ref.glyphsWithin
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

/-- **`glyphCount` counts the longest start within a room that ends between glyphs**: after the
first `i` characters, which took `used`, with `last` the most before a glyph within the room and
no cut between `last` and `i`. -/
theorem glyphCount_longest (size : Char → Nat) (room : Nat) (cs : List Char) :
    ∀ (rest : List Char) (t : Ref.Typing) (i last used : Nat),
      cs.drop i = rest →
        t = typedAt cs i →
        used = usedAt size cs i →
        i ≤ cs.length →
        used ≤ room →
        last ≤ i →
        usedAt size cs last ≤ room →
        Ref.cuts cs last = true →
        (∀ n, last < n → n < i → Ref.cuts cs n = false) →
        Longest size room cs (glyphCount size room t i last used rest)
  | [], t, i, _, used, hd, _, hu, hi, hfit, _, _, _, _ => by
    show Longest size room cs i
    have hlen : cs.length ≤ i := List.drop_eq_nil_iff.mp hd
    subst hu
    refine ⟨hi, hfit, ?_, fun n h1 h2 _ => absurd h2 (by omega)⟩
    have e : i = cs.length := by omega
    rw [e]
    exact cuts_length cs
  | c :: rest, t, i, last, used, hd, ht, hu, hi, hfit, hl, hlf, hlc, hgap => by
    subst ht hu
    obtain ⟨-, hdrop, hlt⟩ := drop_eq_cons hd
    have hs := typedAt_succ hd
    have hus := usedAt_succ size hd
    have hcut : (typedAt cs i).joins c = false → Ref.cuts cs i = true := by
      intro hj
      by_cases h0 : i = 0
      · rw [h0]
        rfl
      · rw [cuts_drop hd h0, hj, Bool.not_false]
    have hjoin :
      (typedAt cs i).joins c = true → ∀ n, last < n → n < i + 1 → Ref.cuts cs n = false := by
      intro hj n h1 h2
      by_cases hn : n < i
      · exact hgap n h1 hn
      · have e : n = i := by omega
        rw [e, cuts_drop hd (by omega), hj, Bool.not_true]
    have hover :
      ∀ n, i + 1 ≤ n → usedAt size cs n ≤ room → ¬usedAt size cs i + size c ≤ room → False := by
      intro n hn hc hf
      have h1 := usedAt_mono size cs hn
      rw [hus] at h1
      omega
    simp only [glyphCount]
    by_cases hf : usedAt size cs i + size c ≤ room
    · rw [ite_eq_left hf]
      by_cases hj : (typedAt cs i).joins c = true
      · rw [ite_eq_left hj]
        exact
          glyphCount_longest size room cs rest _ (i + 1) last _ hdrop hs.symm hus.symm hlt hf
            (by omega) hlf hlc (hjoin hj)
      · rw [ite_eq_right hj]
        exact
          glyphCount_longest size room cs rest _ (i + 1) i _ hdrop hs.symm hus.symm hlt hf
            (by omega) hfit (hcut (by simpa using hj)) fun n h1 h2 => absurd h2 (by omega)
    · rw [ite_eq_right hf]
      by_cases hj : (typedAt cs i).joins c = true
      · rw [ite_eq_left hj]
        refine ⟨by omega, hlf, hlc, fun n h1 _ h3 => ?_⟩
        by_cases hn : n < i + 1
        · exact hjoin hj n h1 hn
        · exact (hover n (by omega) h3 hf).elim
      · rw [ite_eq_right hj]
        exact
          ⟨by omega, hfit, hcut (by simpa using hj), fun n h1 _ h3 =>
            (hover n (by omega) h3 hf).elim⟩

/-- What `glyphs` keeps is the longest start within its room that ends between glyphs. -/
theorem glyphs_longest (size : Char → Nat) (room : Nat) (cs : List Char) :
    Longest size room cs (glyphCount size room Ref.Typing.start 0 0 0 cs) :=
  glyphCount_longest size room cs cs _ 0 0 0 rfl rfl rfl (Nat.zero_le _) (Nat.zero_le _)
    (Nat.le_refl 0) (Nat.zero_le _) rfl fun n _ h2 => absurd h2 (Nat.not_lt_zero n)

/-- **The cut between glyphs is the specification's `glyphsWithin`.** -/
theorem glyphs_eq (size : Char → Nat) (room : Nat) (cs : List Char) :
    glyphs size room cs = Ref.glyphsWithin size room cs :=
  (glyphsWithin_eq_take (glyphs_longest size room cs)).symm

/-- What `glyphs` keeps is a start of the text. -/
theorem glyphs_prefix (size : Char → Nat) (room : Nat) (cs : List Char) :
    glyphs size room cs <+: cs := List.take_prefix _ cs

/-- What `glyphs` keeps fits its room. -/
theorem glyphs_fits (size : Char → Nat) (room : Nat) (cs : List Char) :
    ((glyphs size room cs).map size).sum ≤ room := (glyphs_longest size room cs).fits

/-- A text that fits its room is kept whole. -/
theorem glyphs_of_fits {size : Char → Nat} {room : Nat} {cs : List Char}
    (h : (cs.map size).sum ≤ room) : glyphs size room cs = cs := by
  have hl := glyphs_longest size room cs
  have hr : glyphCount size room Ref.Typing.start 0 0 0 cs = cs.length := by
    refine Nat.le_antisymm hl.le (Nat.not_lt.mp fun hlt => ?_)
    have e :=
      hl.most cs.length hlt (Nat.le_refl _)
        (by
          rw [usedAt_length]; exact h)
    rw [cuts_length] at e
    cases e
  unfold glyphs
  rw [hr, List.take_length]

/-- Characters that each take one take as many as they are. -/
theorem sum_ones : ∀ l : List Char, (l.map fun _ => 1).sum = l.length
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.sum_cons, sum_ones l, List.length_cons, Nat.add_comm]

/-- The UTF-8 of `k` letters `a` is `k` bytes `0x61`. -/
theorem utf8_as (k : Nat) :
    (List.replicate k 'a').flatMap String.utf8EncodeChar = List.replicate k 0x61 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons 0x61) ih

/-- The count over a run of letters `a` within the room, each taking one: each is a glyph of its
own, of one column. -/
theorem glyphCount_as {size : Char → Nat} (hs : size 'a' = 1) (room : Nat) :
    ∀ (k : Nat) (t : Ref.Typing) (i last used : Nat) (rest : List Char),
      used + k + 1 ≤ room →
        glyphCount size room t i last used ('a' :: (List.replicate k 'a' ++ rest)) =
          glyphCount size room ⟨t.columns + k + 1, 'a', [], 1⟩ (i + k + 1) (i + k) (used + k + 1)
            rest := by
  have hj : ∀ t : Ref.Typing, t.joins 'a' = false := fun t => by
    simp only [Ref.Typing.joins, show (Ref.width 'a' == 0) = false by decide,
      show Ref.regional 'a' = false by decide, Bool.false_or, Bool.false_and]
  have step :
    ∀ (t : Ref.Typing) (i last used : Nat) (rest : List Char),
      used + 1 ≤ room →
        glyphCount size room t i last used ('a' :: rest) =
          glyphCount size room ⟨t.columns + 1, 'a', [], 1⟩ (i + 1) i (used + 1) rest := by
    intro t i last used rest h
    rw [glyphCount, hs, ite_eq_left h, hj, ite_eq_right Bool.false_ne_true, Ref.Typing.type, hj,
      ite_eq_right Bool.false_ne_true, show Ref.width 'a' = 1 by decide]
  intro k
  induction k with
  | zero =>
    intro t i last used rest h
    exact step t i last used rest h
  | succ k ih =>
    intro t i last used rest h
    rw [List.replicate_succ, List.cons_append, step t i last used _ (by omega),
      ih ⟨t.columns + 1, 'a', [], 1⟩ (i + 1) i (used + 1) rest (by omega)]
    show
      glyphCount size room ⟨t.columns + 1 + k + 1, 'a', [], 1⟩ (i + 1 + k + 1) (i + 1 + k)
          (used + 1 + k + 1) rest =
        _
    rw [show t.columns + 1 + k + 1 = t.columns + (k + 1) + 1 by omega,
      show i + 1 + k + 1 = i + (k + 1) + 1 by omega, show i + 1 + k = i + (k + 1) by omega,
      show used + 1 + k + 1 = used + (k + 1) + 1 by omega]

/-- A title of 2038 letters `a` and a flag, whose flag ends past `Ref.titleCap` bytes, is cut
before the flag. -/
theorem titleCut_flag :
    Ref.titleCut (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat) =
      List.replicate 2038 'a' := by
  have hc :
    glyphCount Char.utf8Size Ref.titleCap Ref.Typing.start 0 0 0
        (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat) =
      2038 := by
    rw [List.replicate_succ, List.cons_append,
      glyphCount_as (size := Char.utf8Size) (by decide) Ref.titleCap 2037 _ 0 0 0 _ (by decide)]
    decide +kernel
  rw [Ref.titleCut, ← glyphs_eq, glyphs, hc, List.take_left' List.length_replicate]

/-- **A start of a text that takes more than the room keeps what the text keeps.** -/
theorem glyphsWithin_prefix {size : Char → Nat} {room : Nat} {D T : List Char} (h : D <+: T)
    (over : room < (D.map size).sum) :
    Ref.glyphsWithin size room D = Ref.glyphsWithin size room T := by
  obtain ⟨E, rfl⟩ := h
  have hl := glyphs_longest size room D
  generalize glyphCount size room Ref.Typing.start 0 0 0 D = r at hl
  have used_eq : ∀ n, n ≤ D.length → usedAt size (D ++ E) n = usedAt size D n := fun n hn => by
    unfold usedAt
    rw [List.take_append_of_le_length hn]
  have hover : ∀ n, D.length ≤ n → room < usedAt size (D ++ E) n := fun n hn => by
    have h1 := usedAt_mono size (D ++ E) hn
    rw [used_eq _ (Nat.le_refl _), usedAt_length] at h1
    omega
  have hrD : r < D.length := by
    refine Nat.lt_of_le_of_ne hl.le fun e => ?_
    have h1 := hl.fits
    rw [e, usedAt_length] at h1
    omega
  have hT : Longest size room (D ++ E) r :=
    { le := by
        rw [List.length_append]
        omega
      fits := by
        rw [used_eq r hl.le]
        exact hl.fits
      cuts := by
        rw [cuts_append hrD]
        exact hl.cuts
      most := fun n h1 _ h3 => by
        by_cases hn : n < D.length
        · rw [cuts_append hn]
          exact
            hl.most n h1 (Nat.le_of_lt hn)
              (by
                rw [← used_eq n (Nat.le_of_lt hn)]; exact h3)
        · have := hover n (Nat.not_lt.mp hn)
          omega }
  rw [glyphsWithin_eq_take hl, glyphsWithin_eq_take hT, List.take_append_of_le_length hl.le]

/-! ## A title's UTF-8 -/

/-- A text's UTF-8 takes each character's bytes. -/
theorem length_enc (cs : List Char) :
    (cs.flatMap String.utf8EncodeChar).length = (cs.map Char.utf8Size).sum := by
  rw [List.length_flatMap]
  simp only [String.length_utf8EncodeChar]

/-- A text of characters takes the bytes of their UTF-8. -/
theorem utf8ByteSize_ofList (cs : List Char) :
    (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
  rw [← String.size_toByteArray, String.toByteArray_ofList, ← length_enc]
  unfold List.utf8Encode
  rw [List.size_toByteArray]

/-- Bytes that read as UTF-8 are the UTF-8 of what they read as. -/
theorem fromUTF8?_some {bs : List UInt8} {s : String} (h : String.fromUTF8? ⟨bs.toArray⟩ = some s) :
    s.toList.flatMap String.utf8EncodeChar = bs := by
  have hb : s.toByteArray = ⟨bs.toArray⟩ := by
    unfold String.fromUTF8? at h
    split at h
    · cases h
      rfl
    · cases h
  have e := congrArg (fun b : ByteArray => b.data.toList) (String.utf8Encode_toList (b := s))
  simpa [hb, List.utf8Encode, List.data_toByteArray] using e

/-- A text's UTF-8 reads as the text. -/
theorem fromUTF8?_enc (cs : List Char) :
    String.fromUTF8? ⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ = some (String.ofList cs) := by
  have e :
    (⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ : ByteArray) = (String.ofList cs).toUTF8 := by
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, ← List.data_toByteArray]
    rfl
  rw [e]
  simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray, (String.ofList cs).isValidUTF8,
    dite_true]
  rfl

/-- A text whose UTF-8 begins another's begins it. -/
theorem prefix_of_enc {D T : List Char}
    (h : D.flatMap String.utf8EncodeChar <+: T.flatMap String.utf8EncodeChar) : D <+: T := by
  obtain ⟨rest, he⟩ := h
  apply List.isPrefix_of_utf8Encode_append_eq_utf8Encode rest.toByteArray
  unfold List.utf8Encode
  rw [← List.toByteArray_append, he]

/-- A title's text as a run reads it is the UTF-8 of the bytes kept but at most three at their
end. -/
theorem titleText_some {bs : List UInt8} {cs : List Char} (h : Ref.titleText bs = some cs) :
    ∃ cut, cut ≤ 3 ∧ cs.flatMap String.utf8EncodeChar = bs.take (bs.length - cut) := by
  unfold Ref.titleText at h
  obtain ⟨cut, hm, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hf
  refine ⟨cut, ?_, fromUTF8?_some hs⟩
  split at hm
  · rw [List.mem_singleton.mp hm]
    decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

/-- A text's UTF-8 holds, within three bytes before any point of it, the end of a start of the
text. -/
theorem boundary_near :
    ∀ (T : List Char) (k : Nat),
      k ≤ (T.flatMap String.utf8EncodeChar).length →
        ∃ D,
          D <+: T ∧
            (D.flatMap String.utf8EncodeChar).length ≤ k ∧
            k ≤ (D.flatMap String.utf8EncodeChar).length + 3
  | [], k, h =>
    ⟨[], List.nil_prefix, by simp, by
      simp at h; omega⟩
  | c :: T, k, h => by
    rw [length_enc, List.map_cons, List.sum_cons, ← length_enc] at h
    by_cases hk : k < c.utf8Size
    · have := Char.utf8Size_le_four c
      exact
        ⟨[], List.nil_prefix, by simp, by
          simp; omega⟩
    · obtain ⟨D, hD, h1, h2⟩ := boundary_near T (k - c.utf8Size) (by omega)
      refine ⟨c :: D, List.cons_prefix_cons.mpr ⟨rfl, hD⟩, ?_, ?_⟩
      · rw [length_enc, List.map_cons, List.sum_cons, ← length_enc]
        omega
      · rw [length_enc, List.map_cons, List.sum_cons, ← length_enc]
        omega

/-- **The bytes an OSC keeps of a text's UTF-8 read as the text, or as a start of it that takes
more than `Ref.titleCap` bytes.** -/
theorem titleText_take (T : List Char) :
    ∃ D,
      Ref.titleText ((T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)) = some D ∧
        D <+: T ∧ (D = T ∨ Ref.titleCap < (D.map Char.utf8Size).sum) := by
  by_cases hs : (T.flatMap String.utf8EncodeChar).length < Ref.titleCap + 4
  · refine ⟨T, ?_, List.prefix_refl T, Or.inl rfl⟩
    rw [List.take_of_length_le (Nat.le_of_lt hs)]
    unfold Ref.titleText
    rw [ite_eq_left hs, List.findSome?_cons_of_isSome] <;>
      rw [Nat.sub_zero, List.take_length, fromUTF8?_enc] <;>
      simp
  · have hlen :
      ((T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)).length = Ref.titleCap + 4 := by
      rw [List.length_take]
      omega
    obtain ⟨D', hD', h1, h2⟩ := boundary_near T (Ref.titleCap + 4) (by omega)
    have hpre : D'.flatMap String.utf8EncodeChar <+: T.flatMap String.utf8EncodeChar := by
      obtain ⟨E, rfl⟩ := hD'
      rw [List.flatMap_append]
      exact List.prefix_append _ _
    have hsome :
      (Ref.titleText ((T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4))).isSome := by
      unfold Ref.titleText
      rw [hlen, ite_eq_right (Nat.lt_irrefl _), List.findSome?_isSome_iff]
      refine ⟨Ref.titleCap + 4 - (D'.flatMap String.utf8EncodeChar).length, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · rw [Nat.sub_sub_self h1, List.take_take, Nat.min_eq_left h1, ←
          List.prefix_iff_eq_take.mp hpre, fromUTF8?_enc]
        rfl
    obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨cut, hcut, he⟩ := titleText_some hD
    refine ⟨D, hD, prefix_of_enc ?_, Or.inr ?_⟩
    · rw [he]
      exact (List.take_prefix _ _).trans (List.take_prefix _ _)
    · have := congrArg List.length he
      rw [length_enc, List.length_take, hlen] at this
      omega

/-- **The bytes an OSC keeps of a text's UTF-8 cut as the whole text cuts.** -/
theorem titleCut_take (T : List Char) :
    (Ref.titleText ((T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4))).map Ref.titleCut =
      some (Ref.titleCut T) := by
  obtain ⟨D, hD, hp, hc⟩ := titleText_take T
  rw [hD, Option.map_some]
  rcases hc with rfl | hc
  · rfl
  · exact congrArg some (glyphsWithin_prefix hp hc)

/-- The title a run sets from bytes is the specification's cut of their text. -/
theorem title_eq (bs : List UInt8) :
    title bs = (Ref.titleText bs).map fun cs => String.ofList (Ref.titleCut cs) := by
  unfold title
  simp only [glyphs_eq, Ref.titleCut]

/-- **A run sets a title from the bytes an OSC keeps of its UTF-8 as it cuts the whole text.** -/
theorem title_take (T : List Char) :
    title ((T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)) =
      some (String.ofList (Ref.titleCut T)) := by
  obtain ⟨D, hD, hp, hc⟩ := titleText_take T
  unfold title
  rw [hD, Option.map_some, glyphs_eq]
  rcases hc with rfl | hc
  · rfl
  · exact congrArg (some ∘ String.ofList) (glyphsWithin_prefix hp hc)

/-- A text's UTF-8 bytes are its characters' UTF-8. -/
theorem toUTF8_eq (text : String) :
    text.toUTF8.data.toList = text.toList.flatMap String.utf8EncodeChar := by
  have e := congrArg (fun b : ByteArray => b.data.toList) (String.utf8Encode_toList (b := text))
  simp only [List.utf8Encode, List.data_toByteArray, List.toList_toArray] at e
  rw [String.toUTF8_eq_toByteArray, e]

/-- A run sets a text that fits from its UTF-8 whole. -/
theorem title_of_fits {T : List Char} (h : (T.map Char.utf8Size).sum ≤ Ref.titleCap) :
    title (T.flatMap String.utf8EncodeChar) = some (String.ofList T) := by
  have ht := title_take T
  rw [List.take_of_length_le
      (by
        rw [length_enc]; omega)] at ht
  rw [ht, Ref.titleCut, ← glyphs_eq, glyphs_of_fits h]

/-- A run sets a title that fits from its UTF-8 whole. -/
theorem title_toUTF8 {text : String} (h : text.utf8ByteSize ≤ Ref.titleCap) :
    title text.toUTF8.data.toList = some text := by
  have hs := utf8ByteSize_ofList text.toList
  rw [String.ofList_toList] at hs
  rw [toUTF8_eq,
    title_of_fits
      (by
        rw [← hs]; exact h),
    String.ofList_toList]

/-- The title a run sets from bytes none of which ends or cancels an OSC is one a run sets. -/
theorem title_titled {bs : List UInt8} {t : String} (ht : title bs = some t)
    (hcl : ∀ b ∈ bs, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) : Ref.Titled t := by
  unfold title at ht
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨cut, -, he⟩ := titleText_some hcs
  have hm : ∀ c ∈ glyphs Char.utf8Size Ref.titleCap cs, ∀ x ∈ String.utf8EncodeChar c, x ∈ bs := by
    intro c hc x hx
    have hx' : x ∈ cs.flatMap String.utf8EncodeChar :=
      List.mem_flatMap.mpr ⟨c, (glyphs_prefix _ _ cs).subset hc, hx⟩
    rw [he] at hx'
    exact List.mem_of_mem_take hx'
  refine ⟨?_, fun c hc => ?_⟩
  · rw [utf8ByteSize_ofList]
    exact glyphs_fits _ _ _
  · rw [String.toList_ofList] at hc
    cases hs : Ref.titleStop c
    · rfl
    · exfalso
      unfold Ref.titleStop at hs
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact (hcl _ (hm _ hc 0x07 (by decide))).1 rfl
      · exact (hcl _ (hm _ hc 0x1B (by decide))).2.1 rfl
      · exact (hcl _ (hm _ hc 0x18 (by decide))).2.2.1 rfl
      · exact (hcl _ (hm _ hc 0x1A (by decide))).2.2.2 rfl

/-- What clients are shown of a title is what the specification says the terminal keeps of it. -/
theorem kept_eq (p : List UInt8) : kept p = Stream.titleKept p := by
  unfold kept Stream.titleKept
  cases Ref.titleText (p.drop 2) with
  | none => rfl
  | some text =>
    dsimp only
    rw [glyphs_eq]
    rfl

/-- Bytes too few to fill what an OSC keeps of a title read, when they read, as their own UTF-8. -/
theorem titleText_short {bs : List UInt8} {cs : List Char} (h : bs.length < Ref.titleCap + 4)
    (hs : Ref.titleText bs = some cs) : cs.flatMap String.utf8EncodeChar = bs := by
  unfold Ref.titleText at hs
  obtain ⟨cut, hm, hf⟩ := List.exists_of_findSome?_eq_some hs
  rw [ite_eq_left h, List.mem_singleton] at hm
  subst hm
  obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.mp hf
  rw [Nat.sub_zero, List.take_length] at hs'
  exact fromUTF8?_some hs'

/-- Clients are shown a title whose text fits as written. -/
theorem kept_short {p : List UInt8} (h : (p.drop 2).length ≤ Ref.titleCap) : kept p = p := by
  unfold kept
  cases hs : Ref.titleText (p.drop 2) with
  | none => rfl
  | some text =>
    dsimp only
    have he := titleText_short (by omega) hs
    rw [glyphs_of_fits
        (by
          rw [← length_enc, he]; exact h),
      he, List.take_append_drop]

/-- **Clients are shown the bytes an OSC keeps of a text's UTF-8 cut as the whole text cuts.** -/
theorem titleKept_take (d : UInt8) (T : List Char) :
    Stream.titleKept (d :: 0x3B :: (T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)) =
      d :: 0x3B :: (Ref.titleCut T).flatMap String.utf8EncodeChar := by
  have h := titleCut_take T
  unfold Stream.titleKept
  rw [show
      (d :: 0x3B :: (T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)).drop 2 =
        (T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)
      from rfl]
  split
  next text he =>
    rw [he, Option.map_some, Option.some.injEq] at h
    rw [h]
    rfl
  next he =>
    rw [he] at h
    simp at h

end Terminal.Cut
