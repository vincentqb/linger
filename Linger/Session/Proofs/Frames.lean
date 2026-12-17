module

import all Linger.Session.CoreCode
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Render.Pen

/-! # Frames that cut no unit

`outputMsgs` sends output in frames of at most `outputChunk` bytes (`frames`), cut after the
whole units that fit the frame: a whole OSC that fits a frame, from its `ESC ]`, a UTF-8 lead byte
and its continuation bytes, or one byte (`unitRest`). Every cut between two frames is a cut
between units (`cuts_of_length`), and no cut between units falls within a UTF-8 character or a
whole OSC that fits a frame (`bound_whole`, `Output.Splits`), since every such unit that begins
within one `unitRest` reads ends within it too (`unit_within`).
-/

namespace Linger.Session.Frames

open Terminal

/-- No byte of a payload ends or cancels an OSC. -/
def Plain (p : List UInt8) : Prop := ∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- What ends an OSC: BEL or ST. -/
def Ends (t : List UInt8) : Prop := t = [0x07] ∨ t = [0x1B, 0x5C]

/-- What `oscRun` reads is a whole OSC's payload and end, as long as it says, within a frame. -/
theorem oscRun_some :
    ∀ (rest : List UInt8) (n m : Nat),
      oscRun rest n = some m →
        ∃ p t r,
          rest = p ++ t ++ r ∧ Plain p ∧ Ends t ∧ m = n + p.length + t.length ∧ m ≤ outputChunk
  | [], n, m, h => by simp [oscRun] at h
  | b :: rest, n, m, h => by
    unfold oscRun at h
    by_cases h7 : b = 0x07
    · subst h7
      simp only [BEq.rfl, ↓reduceIte] at h
      split at h
      · cases h
        exact ⟨[], [0x07], rest, by simp, by simp [Plain], .inl rfl, by simp, by omega⟩
      · cases h
    · rw [show (b == 0x07) = false from by simpa using h7] at h
      by_cases he : b = 0x1B
      · subst he
        simp only [Bool.false_eq_true, ↓reduceIte, BEq.rfl] at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨hh, hn⟩ := hc
          cases rest with
          | nil => simp at hh
          | cons x r =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst hh
            exact ⟨[], [0x1B, 0x5C], r, by simp, by simp [Plain], .inr rfl, by simp, by omega⟩
        · cases h
      · rw [show (b == 0x1B) = false from by simpa using he] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i hc
          obtain ⟨p, t, r, hr, hp, ht, hm, hle⟩ := oscRun_some rest (n + 1) m h
          refine
            ⟨b :: p, t, r, by simp [hr], ?_, ht, by
              simp; omega, hle⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
            exact ⟨h7, he, hc.1.1, hc.1.2⟩
          · exact hp x hx

/-- …and `oscRun` reads every whole OSC that fits a frame. -/
theorem oscRun_complete :
    ∀ (p t r : List UInt8) (n : Nat),
      Plain p →
        Ends t →
        n + p.length + t.length ≤ outputChunk →
        oscRun (p ++ t ++ r) n = some (n + p.length + t.length)
  | [], t, r, n, _, ht, hle => by
    rcases ht with rfl | rfl
    · simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons] at hle ⊢
      simp [oscRun]
      omega
    · simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons] at hle ⊢
      simp [oscRun]
      omega
  | b :: p, t, r, n, hp, ht, hle => by
    obtain ⟨h7, he, hc, hs⟩ := hp b List.mem_cons_self
    have hrest :=
      oscRun_complete p t r (n + 1) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) ht
        (by
          simp at hle; omega)
    simp only [List.cons_append, List.length_cons] at hle ⊢
    unfold oscRun
    rw [beq_false_of_ne h7, beq_false_of_ne he, beq_false_of_ne hc, beq_false_of_ne hs,
      decide_eq_false (by omega : ¬outputChunk < n + 1)]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, hrest]
    congr 1
    omega

/-- Two whole OSC payloads and ends, the one's bytes a prefix of the other's and what follows them,
are as long. -/
theorem osc_unique :
    ∀ (p t r p' t' : List UInt8),
      Plain p →
        Ends t →
        Plain p' → Ends t' → p' ++ t' <+: p ++ t ++ r → p'.length + t'.length = p.length + t.length
  | [], t, r, [], t', _, ht, _, ht', h => by
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp_all
  | [], t, r, b' :: p', t', _, ht, hp', _, h => by
    obtain ⟨h7, he, -, -⟩ := hp' b' List.mem_cons_self
    rcases ht with rfl | rfl <;> simp_all
  | b :: p, t, r, [], t', hp, _, _, ht', h => by
    obtain ⟨h7, he, -, -⟩ := hp b List.mem_cons_self
    rcases ht' with rfl | rfl <;> simp_all
  | b :: p, t, r, b' :: p', t', hp, ht, hp', ht', h => by
    simp only [List.cons_append, List.cons_prefix_cons] at h
    have :=
      osc_unique p t r p' t' (fun x hx => hp x (List.mem_cons_of_mem _ hx)) ht
        (fun x hx => hp' x (List.mem_cons_of_mem _ hx)) ht' (by simpa using h.2)
    simp only [List.length_cons]
    omega

/-- A UTF-8 character of two bytes or more is a lead byte, `C0` or above, and at most three
continuation bytes, `80` to `BF`. -/
theorem utf8_lead (c : Char) (h : 2 ≤ (String.utf8EncodeChar c).length) :
    ∃ a tl,
      String.utf8EncodeChar c = a :: tl ∧
        0xC0 ≤ a ∧ tl.length ≤ 3 ∧ ∀ x ∈ tl, 0x80 ≤ x ∧ x ≤ 0xBF := by
  rw [← Render.utf8_eq_utf8EncodeChar] at h ⊢
  have hle := Render.char_le c
  unfold Render.utf8 at h ⊢
  dsimp only at h ⊢
  rw [show min c.toNat 0x10FFFF = c.toNat from by omega] at h ⊢
  generalize c.toNat = n at *
  have cont : ∀ m, m < 64 → 0x80 ≤ UInt8.ofNat (0x80 + m) ∧ UInt8.ofNat (0x80 + m) ≤ 0xBF := by
    intro m hm
    simp only [UInt8.le_iff_toNat_le, Render.u8_ofNat_toNat _ (by omega : 0x80 + m < 256),
      UInt8.reduceToNat]
    omega
  have lead : ∀ m, 0xC0 ≤ m → m < 256 → 0xC0 ≤ UInt8.ofNat m := by
    intro m h1 h2
    rw [UInt8.le_iff_toNat_le, Render.u8_ofNat_toNat _ h2]
    simpa using h1
  by_cases h1 : n < 0x80
  · rw [ite_eq_left h1] at h
    simp at h
  · rw [ite_eq_right h1]
    by_cases h2 : n < 0x800
    · rw [ite_eq_left h2]
      refine ⟨_, _, rfl, lead _ (by omega) (by omega), by simp, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact cont _ (by omega)
    · rw [ite_eq_right h2]
      by_cases h3 : n < 0x10000
      · rw [ite_eq_left h3]
        refine ⟨_, _, rfl, lead _ (by omega) (by omega), by simp, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact cont _ (by omega)
        · exact cont _ (by omega)
      · rw [ite_eq_right h3]
        refine ⟨_, _, rfl, lead _ (by omega) (by omega), by simp, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact cont _ (by omega)
        · exact cont _ (by omega)
        · exact cont _ (by omega)

/-- What `Output.Splits` keeps a cut out of: a UTF-8 character or a whole OSC that fits a frame. -/
def Whole (u : List UInt8) : Prop :=
  (∃ c : Char, u = String.utf8EncodeChar c) ∨
    ∃ p t,
      u = [0x1B, 0x5D] ++ p ++ t ∧
        u.length ≤ 65536 ∧
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ (t = [0x07] ∨ t = [0x1B, 0x5C])

/-- A whole unit of two bytes or more is an OSC, from its `ESC ]`, or a lead byte and continuation
bytes. -/
theorem whole_shape {u : List UInt8} (hw : Whole u) (h2 : 2 ≤ u.length) :
    (∃ p t, u = 0x1B :: 0x5D :: (p ++ t) ∧ u.length ≤ 65536 ∧ Plain p ∧ Ends t) ∨
      ∃ a tl, u = a :: tl ∧ 0xC0 ≤ a ∧ tl.length ≤ 3 ∧ ∀ x ∈ tl, 0x80 ≤ x ∧ x ≤ 0xBF := by
  rcases hw with ⟨c, rfl⟩ | ⟨p, t, rfl, hl, hp, ht⟩
  · exact .inr (utf8_lead c h2)
  · exact .inl ⟨p, t, by simp, hl, hp, ht⟩

/-- A unit's first byte is ESC, for an OSC, or a lead byte. -/
theorem whole_head {u : List UInt8} (hw : Whole u) (h2 : 2 ≤ u.length) {x : UInt8}
    (hx : u.head? = some x) : x = 0x1B ∨ 0xC0 ≤ x := by
  rcases whole_shape hw h2 with ⟨p, t, rfl, -⟩ | ⟨a, tl, rfl, ha, -⟩
  · simp at hx
    exact .inl hx.symm
  · simp at hx
    exact .inr (hx ▸ ha)

/-- The unit an `ESC ]` begins is the whole OSC `oscRun` reads, or that byte alone. -/
theorem unitRest_esc (rest : List UInt8) :
    unitRest (0x1B :: 0x5D :: rest) = (oscRun rest 2).getD 1 - 1 := by simp [unitRest]

/-- The unit any other byte begins: a lead byte's continuation bytes, at most three, or none. -/
theorem unitRest_other (b : UInt8) (rest : List UInt8) (h : ¬(b = 0x1B ∧ rest.head? = some 0x5D)) :
    unitRest (b :: rest) =
      if 0xC0 ≤ b then ((rest.take 3).takeWhile fun x => 0x80 ≤ x && x ≤ 0xBF).length else 0 := by
  unfold unitRest
  split
  · rename_i heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp at h
  · rename_i heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  · rename_i heq
    cases heq

/-- A lead byte and the continuation bytes after it that begin `q ++ t ++ r`, `q` not empty and
`t` beginning with a byte that continues no character, lie within `q`. -/
theorem cont_within (t r : List UInt8) (ht : ∀ y ∈ t.head?, ¬(0x80 ≤ y ∧ y ≤ 0xBF))
    (htne : t ≠ []) :
    ∀ (q tl : List UInt8) (a : UInt8),
      a :: tl <+: q ++ t ++ r →
        q ≠ [] → (∀ x ∈ tl, 0x80 ≤ x ∧ x ≤ 0xBF) → (a :: tl).length ≤ q.length
  | [], _, _, _, hq, _ => absurd rfl hq
  | _ :: _, [], _, _, _, _ => by simp
  | q0 :: qs, x :: tl, a, h, _, hc => by
    simp only [List.cons_append, List.cons_prefix_cons] at h
    cases qs with
    | nil =>
      exfalso
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil htne
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at h
      exact ht y (by simp) (h.2.1 ▸ hc x List.mem_cons_self)
    | cons q1
      qs =>
      have :=
        cont_within t r ht htne (q1 :: qs) tl x (by simpa using h.2) (by simp)
          (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons] at this ⊢
      omega

/-- A prefix whose bytes all satisfy `P` is a prefix of the run of them. -/
theorem prefix_takeWhile {P : UInt8 → Bool} :
    ∀ (tl xs : List UInt8), tl <+: xs → (∀ x ∈ tl, P x = true) → tl <+: xs.takeWhile P
  | [], _, _, _ => List.nil_prefix
  | _ :: _, [], h, _ => absurd h (by simp)
  | x :: tl, y :: xs, h, hP => by
    simp only [List.cons_prefix_cons] at h
    obtain ⟨rfl, h⟩ := h
    rw [List.takeWhile_cons_of_pos (hP x List.mem_cons_self), List.cons_prefix_cons]
    exact ⟨rfl, prefix_takeWhile tl xs h fun z hz => hP z (List.mem_cons_of_mem _ hz)⟩

/-- A prefix of at most `n` bytes is a prefix of the first `n`. -/
theorem prefix_take {tl xs : List UInt8} {n : Nat} (h : tl <+: xs) (hn : tl.length ≤ n) :
    tl <+: xs.take n := by
  rw [List.prefix_iff_eq_take] at h ⊢
  rw [List.take_take, Nat.min_eq_left hn]
  exact h

/-- The byte a unit's bytes begin with. -/
theorem prefix_head {u l : List UInt8} (hp : u <+: l) (h2 : 2 ≤ u.length) :
    ∃ x, l.head? = some x ∧ u.head? = some x := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < u.length)
  exact ⟨y, rfl, rfl⟩

/-- **No unit begins within the first unit `unitRest` reads and ends past it**: a UTF-8 character
or a whole OSC that fits a frame, of two bytes or more, whose bytes begin within that unit, ends
within it too. -/
theorem unit_within (l : List UInt8) (i : Nat) (u : List UInt8) (hi : i < 1 + unitRest l)
    (h2 : 2 ≤ u.length) (hp : u <+: l.drop i) (hw : Whole u) : i + u.length ≤ 1 + unitRest l := by
  have hhead : ∀ x, (l.drop i).head? = some x → x = 0x1B ∨ 0xC0 ≤ x := by
    intro x hx
    obtain ⟨y, hy, hu⟩ := prefix_head hp h2
    rw [hx, Option.some.injEq] at hy
    subst hy
    exact whole_head hw h2 hu
  rcases l with _ | ⟨b, rest⟩
  · obtain ⟨r, hr⟩ := hp
    simp only [List.drop_nil, List.append_eq_nil_iff] at hr
    rw [hr.1] at h2
    simp at h2
  by_cases hosc : b = 0x1B ∧ rest.head? = some 0x5D
  · obtain ⟨rfl, hh⟩ := hosc
    obtain ⟨y, rest, rfl⟩ : ∃ y rest', rest = y :: rest' :=
      List.exists_cons_of_ne_nil
        (by
          rintro rfl; simp at hh)
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [unitRest_esc] at hi ⊢
    cases hrun : oscRun rest 2 with
    | none =>
      rw [hrun] at hi
      rw [Option.getD_none] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0
      exfalso
      rcases whole_shape hw h2 with ⟨p, t, rfl, hl, hpp, ht⟩ | ⟨a, tl, rfl, ha, -⟩
      · simp only [List.drop_zero, List.cons_prefix_cons, true_and] at hp
        obtain ⟨r, hr⟩ := hp
        have :=
          oscRun_complete p t r 2 hpp ht
            (by
              simp at hl; simp [outputChunk]; omega)
        rw [hr, hrun] at this
        cases this
      · simp only [List.drop_zero, List.cons_prefix_cons] at hp
        rw [hp.1] at ha
        exact absurd ha (by decide)
    | some m =>
      obtain ⟨p, t, r, rfl, hpp, ht, hm, -⟩ := oscRun_some rest 2 m hrun
      rw [hrun] at hi
      rw [Option.getD_some] at hi ⊢
      have htl : 1 ≤ t.length := by rcases ht with rfl | rfl <;> simp
      rcases i with _ | _ | j
      · rcases whole_shape hw h2 with ⟨p', t', rfl, -, hpp', ht'⟩ | ⟨a, tl, rfl, ha, -⟩
        · simp only [List.drop_zero, List.cons_prefix_cons, true_and] at hp
          have := osc_unique p t r p' t' hpp ht hpp' ht' hp
          simp
          omega
        · simp only [List.drop_zero, List.cons_prefix_cons] at hp
          rw [hp.1] at ha
          exact absurd ha (by decide)
      · exfalso
        rcases hhead 0x5D (by simp) with h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · have hdrop : (0x1B :: 0x5D :: (p ++ t ++ r)).drop (j + 1 + 1) = (p ++ t ++ r).drop j := by
          simp
        rw [hdrop] at hp hhead
        by_cases hj : j < p.length
        · rw [List.append_assoc, List.drop_append_of_le_length (by omega), ←
            List.append_assoc] at hp hhead
          rcases whole_shape hw h2 with ⟨p', t', rfl, -⟩ | ⟨a, tl, rfl, -, -, hc⟩
          · exfalso
            obtain ⟨x, hx, hux⟩ := prefix_head hp h2
            simp only [List.head?_cons, Option.some.injEq] at hux
            subst hux
            have hpd : p.drop j ≠ [] := by
              simp; omega
            obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hpd
            rw [hz] at hx
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx
            have hzm : z ∈ p :=
              List.mem_of_mem_drop
                (by
                  rw [hz]; exact List.mem_cons_self)
            exact (hpp z hzm).2.1 hx
          · have :=
              cont_within t r
                (by
                  intro y hy
                  rcases ht with rfl | rfl
                  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                    subst hy
                    decide
                  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                    subst hy
                    decide)
                (by rcases ht with rfl | rfl <;> simp) (p.drop j) tl a hp
                (by
                  simp; omega)
                hc
            simp only [List.length_drop] at this
            simp only [List.length_cons] at this ⊢
            omega
        · obtain ⟨k, rfl⟩ : ∃ k, j = p.length + k := ⟨j - p.length, by omega⟩
          have hda : (p ++ (t ++ r)).drop (p.length + k) = (t ++ r).drop k := by
            simp [List.drop_append]
          rw [List.append_assoc, hda] at hp hhead
          have hk : k < t.length := by omega
          exfalso
          rcases ht with rfl | rfl
          · have hk0 : k = 0 := by
              simp at hk; omega
            subst hk0
            rcases hhead 0x07 (by simp) with h | h
            · exact absurd h (by decide)
            · exact absurd h (by decide)
          · rcases k with _ | _ | k
            · rcases whole_shape hw h2 with ⟨p', t', rfl, -⟩ | ⟨a, tl, rfl, ha, -⟩
              · simp at hp
              · simp only [List.drop_zero, List.cons_append, List.cons_prefix_cons] at hp
                rw [hp.1] at ha
                exact absurd ha (by decide)
            · rcases hhead 0x5C (by simp) with h | h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
            · simp only [List.length_cons, List.length_nil] at hk
              omega
  · rw [unitRest_other b rest hosc] at hi ⊢
    by_cases hb : 0xC0 ≤ b
    · rw [ite_eq_left hb] at hi ⊢
      rcases i with _ | j
      · rcases whole_shape hw h2 with ⟨p', t', rfl, -⟩ | ⟨a, tl, rfl, -, hl, hc⟩
        · simp only [List.drop_zero, List.cons_prefix_cons] at hp
          rw [← hp.1] at hb
          exact absurd hb (by decide)
        · simp only [List.drop_zero, List.cons_prefix_cons] at hp
          have hw' :=
            (prefix_takeWhile (P := fun x => 0x80 ≤ x && x ≤ 0xBF) tl (rest.take 3)
                (prefix_take hp.2 hl) (fun x hx => by simpa using hc x hx)).length_le
          simp only [List.length_cons]
          omega
      · exfalso
        have hj : j < ((rest.take 3).takeWhile fun x => 0x80 ≤ x && x ≤ 0xBF).length := by omega
        have hpre : ((rest.take 3).takeWhile fun x => 0x80 ≤ x && x ≤ 0xBF) <+: rest :=
          (List.takeWhile_prefix _).trans (List.take_prefix _ _)
        have hat := hpre.getElem hj
        have hmem := List.all_eq_true.mp List.all_takeWhile _ (List.getElem_mem hj)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
        have hjr : j < rest.length := Nat.lt_of_lt_of_le hj hpre.length_le
        have hx : ((b :: rest).drop (j + 1)).head? = some rest[j] := by
          simp only [List.drop_succ_cons, List.head?_drop]
          exact List.getElem?_eq_getElem _
        rw [← hat] at hx
        rcases hhead _ hx with h | h
        · rw [h] at hmem
          exact absurd hmem.1 (by decide)
        · have := hmem.2
          rw [UInt8.le_iff_toNat_le] at h this
          simp only [UInt8.reduceToNat] at h this
          omega
    · rw [ite_eq_right hb] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0
      exfalso
      rcases whole_shape hw h2 with ⟨p', t', rfl, -⟩ | ⟨a, tl, rfl, ha, -⟩
      · simp only [List.drop_zero, List.cons_prefix_cons] at hp
        obtain ⟨rfl, hp⟩ := hp
        apply hosc
        refine ⟨rfl, ?_⟩
        obtain ⟨r, hr⟩ := hp
        rw [← hr]
        rfl
      · simp only [List.drop_zero, List.cons_prefix_cons] at hp
        rw [hp.1] at ha
        exact hb ha

/-- A unit is at most a frame. -/
theorem unitRest_le (l : List UInt8) : 1 + unitRest l ≤ outputChunk := by
  have hc : outputChunk = 65536 := rfl
  rcases l with _ | ⟨b, rest⟩
  · simp [unitRest, outputChunk]
  by_cases hosc : b = 0x1B ∧ rest.head? = some 0x5D
  · obtain ⟨rfl, hh⟩ := hosc
    obtain ⟨y, rest, rfl⟩ : ∃ y rest', rest = y :: rest' :=
      List.exists_cons_of_ne_nil
        (by
          rintro rfl; simp at hh)
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [unitRest_esc]
    cases hrun : oscRun rest 2 with
    | none => simp [outputChunk]
    | some m =>
      obtain ⟨-, -, -, -, -, -, -, hle⟩ := oscRun_some rest 2 m hrun
      simp only [Option.getD_some]
      omega
  · rw [unitRest_other b rest hosc]
    split
    · have h1 :=
        (List.takeWhile_prefix (fun x : UInt8 => 0x80 ≤ x && x ≤ 0xBF) (l := rest.take 3)).length_le
      have h2 := List.length_take_le 3 rest
      simp only [outputChunk]
      omega
    · simp [outputChunk]

/-- The cuts between the units `unitRest` reads, one after another from the first byte. -/
inductive Bound : List UInt8 → Nat → Prop where
  /-- Before the first unit. -/
  | zero (l : List UInt8) : Bound l 0
  /-- After the first unit, a cut of the units that follow it. -/
  |
  unit (l : List UInt8) (j : Nat) :
    l ≠ [] → Bound (l.drop (1 + unitRest l)) j → Bound l (1 + unitRest l + j)

/-- **No cut between units splits a unit** (`Output.Splits`). -/
theorem bound_whole {l : List UInt8} {j : Nat} (h : Bound l j) : ¬Output.Splits l j := by
  induction h with
  | zero l =>
    rintro ⟨i, u, hi, -⟩
    omega
  | unit l j _ _ ih =>
    rintro ⟨i, u, hi, hk, hp, hw⟩
    by_cases hlt : i < 1 + unitRest l
    · have := unit_within l i u hlt (by omega) hp hw
      omega
    · apply ih
      refine ⟨i - (1 + unitRest l), u, by omega, by omega, ?_, hw⟩
      rw [List.drop_drop, show 1 + unitRest l + (i - (1 + unitRest l)) = i by omega]
      exact hp

/-- A cut after a cut is a cut. -/
theorem bound_trans {l : List UInt8} {a : Nat} (h : Bound l a) :
    ∀ {b}, Bound (l.drop a) b → Bound l (a + b) := by
  induction h with
  | zero l =>
    intro b hb
    simpa using hb
  | unit l j hne _ ih =>
    intro b hb
    rw [show 1 + unitRest l + j + b = 1 + unitRest l + (j + b) by omega]
    refine .unit l (j + b) hne (ih ?_)
    rw [List.drop_drop]
    exact hb

/-- What `frameLen` takes is a cut, within its budget, and the first unit when it fits. -/
theorem frameLen_bound (n : Nat) :
    ∀ (l : List UInt8),
      l.length = n →
        ∀ budget taken,
          ∃ j,
            frameLen l budget taken = taken + j ∧
              Bound l j ∧ j ≤ budget ∧ (l ≠ [] → 1 + unitRest l ≤ budget → 1 ≤ j) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl budget taken
    rcases l with _ | ⟨b, rest⟩
    · exact ⟨0, by simp [frameLen], .zero _, by omega, fun h => absurd rfl h⟩
    · rw [frameLen]
      split
      · rename_i hk
        obtain ⟨j, hj, hb, hle, -⟩ :=
          ih ((b :: rest).drop (1 + unitRest (b :: rest))).length
            (by
              simp at hl ⊢; omega)
            _ rfl (budget - (1 + unitRest (b :: rest))) (taken + (1 + unitRest (b :: rest)))
        exact
          ⟨1 + unitRest (b :: rest) + j, by
            rw [hj]; omega, .unit _ _ (by simp) hb, by omega, fun _ _ => by omega⟩
      · rename_i hk
        exact ⟨0, by omega, .zero _, by omega, fun _ h => absurd h hk⟩

/-- The first frame of bytes longer than a frame ends at a cut, past its first byte. -/
theorem first_frame (l : List UInt8) (hl : outputChunk < l.length) :
    Bound l (max 1 (frameLen l outputChunk 0)) ∧
      1 ≤ max 1 (frameLen l outputChunk 0) ∧ max 1 (frameLen l outputChunk 0) ≤ outputChunk := by
  obtain ⟨j, hj, hb, hle, hpos⟩ := frameLen_bound _ l rfl outputChunk 0
  have hne : l ≠ [] := by
    rintro rfl
    simp [outputChunk] at hl
  have h1 := hpos hne (unitRest_le l)
  rw [hj, Nat.zero_add, Nat.max_eq_right h1]
  exact ⟨hb, h1, hle⟩

/-- The frames of bytes, by their length, joined, are the bytes. -/
theorem flatten_of_length (n : Nat) : ∀ l : List UInt8, l.length = n → (frames l).flatten = l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl
    rw [frames]
    split
    · simp
    · rename_i h
      have hf := first_frame l (by omega)
      rw [List.flatten_cons,
        ih (l.drop (max 1 (frameLen l outputChunk 0))).length
          (by
            simp; omega)
          _ rfl,
        List.take_append_drop]

/-- Each frame of bytes, by their length, fits: nonempty and at most `outputChunk` bytes. -/
theorem fit_of_length (n : Nat) :
    ∀ l : List UInt8, l.length = n → l ≠ [] → ∀ f ∈ frames l, f ≠ [] ∧ f.length ≤ outputChunk := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl hne f hf
    rw [frames] at hf
    split at hf
    · rename_i h
      rw [List.mem_singleton] at hf
      subst hf
      exact ⟨hne, h⟩
    · rename_i h
      have hfr := first_frame l (by omega)
      rcases List.mem_cons.mp hf with rfl | hf
      · refine ⟨?_, ?_⟩
        · simp only [ne_eq, List.take_eq_nil_iff, not_or]
          exact ⟨by omega, hne⟩
        · simp only [List.length_take]
          omega
      · exact
          ih (l.drop (max 1 (frameLen l outputChunk 0))).length
            (by
              simp; omega)
            _ rfl
            (by
              simp; omega)
            f hf

/-- Every cut between two frames of bytes, by their length, is a cut between units. -/
theorem cuts_of_length (n : Nat) :
    ∀ l : List UInt8,
      l.length = n → ∀ m, m < (frames l).length → Bound l ((frames l).take m).flatten.length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl m hm
    rw [frames] at hm ⊢
    split at hm
    · rename_i h
      rw [ite_eq_left h]
      have hm0 : m = 0 := by
        simp at hm; omega
      subst hm0
      exact .zero _
    · rename_i h
      rw [ite_eq_right h]
      obtain ⟨hb, h1, hle⟩ := first_frame l (by omega)
      rcases m with _ | m
      · exact .zero _
      · simp only [List.length_cons] at hm
        rw [List.take_succ_cons, List.flatten_cons, List.length_append, List.length_take,
          Nat.min_eq_left (by omega)]
        exact
          bound_trans hb
            (ih (l.drop (max 1 (frameLen l outputChunk 0))).length
              (by
                simp; omega)
              _ rfl m (by omega))

/-- **No two frames of bytes cut a unit between them** (`Output.Splits`). -/
theorem frames_whole (l : List UInt8) :
    ∀ n, 0 < n → n < (frames l).length → ¬Output.Splits l ((frames l).take n).flatten.length :=
  fun n _ hn => bound_whole (cuts_of_length _ l rfl n hn)

/-- **The frames lose nothing**: joined, they are the bytes. -/
theorem frames_flatten (l : List UInt8) : (frames l).flatten = l := flatten_of_length _ l rfl

/-- **Each frame of bytes fits**: nonempty and at most `outputChunk` bytes. -/
theorem frames_fit {l : List UInt8} (hne : l ≠ []) :
    ∀ f ∈ frames l, f ≠ [] ∧ f.length ≤ outputChunk := fit_of_length _ l rfl hne

/-- Each frame is at most `outputChunk` bytes, as the one frame of `[]` is. -/
theorem frames_le (l : List UInt8) : ∀ f ∈ frames l, f.length ≤ outputChunk := by
  intro f hf
  by_cases hne : l = []
  · subst hne
    rw [frames, ite_eq_left (by decide)] at hf
    rw [List.mem_singleton] at hf
    subst hf
    decide
  · exact (frames_fit hne f hf).2

end Linger.Session.Frames
