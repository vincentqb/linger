module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Quiet

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The pen round trip, and one glyph placed

The restore stream's value claims begin here: `applySgr` inverts `penSgr`'s encoding
(semantic half), the accumulator delivers the numbers the encoder wrote (parser half), and
one glyph lands in one cell. -/

namespace Terminal.Render

open Terminal.Vt

/-! ## The painted cells come back

The strategy that makes this tractable: reduce the byte stream to *emulator
operations* first — one lemma per emitted construct saying "feeding these
bytes **is** this `Vt` function" — and only then argue about fidelity, with
no bytes left in the argument. `utf8_feed` below is the load-bearing one: it
turns a repaint into a chain of `Vt.print`s.
-/

theorem u8_ofNat_toNat (m : Nat) (h : m < 256) : (UInt8.ofNat m).toNat = m := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- Every `Char` is at most the largest scalar value, so `utf8`'s clamp is
the identity — the reason that clamp costs nothing. -/
theorem char_le (c : Char) : c.toNat ≤ 0x10FFFF := by
  have h := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at h
  simp only [Char.toNat]
  omega

/-- A `Char` is no surrogate: the reason Table 3-7 lets each of its encodings through. -/
theorem char_not_surrogate (c : Char) : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat := by
  have h := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at h
  simp only [Char.toNat]
  omega

/-- `utf8` is core's encoder: the clamp is the identity, and each lead byte's offset
equals core's masked form on its range. -/
theorem utf8_eq_utf8EncodeChar (c : Char) : utf8 c = String.utf8EncodeChar c := by
  have hle := char_le c
  unfold utf8 String.utf8EncodeChar
  simp only [Char.toNat_val]
  generalize c.toNat = n at *
  rw [show min n 0x10FFFF = n from by omega]
  repeat' split
  all_goals
    first
    | (exfalso; omega)
    | rfl
    | ( simp only [List.cons.injEq, and_true]
        repeat' constructor
        all_goals (congr 1; omega))

/-- A codepoint that came from a `Char` is always valid, so `acceptChar`
never falls back to U+FFFD, and one that is no C1 control prints. -/
theorem acceptChar_toNat (v : Vt) {c : Char} (h : ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) :
    v.acceptChar c.toNat = v.print c := by
  unfold Vt.acceptChar
  rw [ite_eq_right h, ite_eq_left (show c.toNat.isValidChar from c.valid), Char.ofNat_toNat]

/-- With nothing pending, `abortUtf8` is the identity. -/
theorem abortUtf8_of_uz {v : Vt} (b : UInt8) (h : v.u8need = 0) : v.abortUtf8 b = v := by
  unfold Vt.abortUtf8; rw [ite_eq_right (by simp [h])]

/-- With nothing pending, `step` is `stepGround`, settled. -/
theorem step_of_ground_quiet {v : Vt} (b : UInt8) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.step b = Vt.settle (v.prints b) (v.stepGround b) := by
  rw [Terminal.Vt.step_of_ground b hg, abortUtf8_of_uz b hu]

/-- With one byte to come, any continuation byte fits. -/
theorem fits_of_one {v : Vt} (h : v.u8need = 1) (b : UInt8) :
    v.fits b = (0x80 ≤ b && b < 0xC0) := by
  unfold Vt.fits
  simp [h]

/-- A printable ASCII byte, or the last byte of a character but a C1 control, prints from
ground. -/
theorem prints_of_toNat {v : Vt} {b : UInt8} (hg : v.pstate = .ground)
    (h :
      (0x20 ≤ b.toNat ∧ b.toNat < 0x7F) ∨
        (0x80 ≤ b.toNat ∧ b.toNat < 0xC0 ∧ v.u8need = 1 ∧ ¬(v.u8acc = 2 ∧ b.toNat < 0xA0))) :
    v.prints b = true := by
  unfold Vt.prints
  rcases h with h | ⟨h1, h2, hu, hacc⟩
  · simp only [hg, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat,
      beq_self_eq_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [fits_of_one hu]
    simp only [hg, hu, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat,
      beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not]
    omega

/-- Inside CSI nothing prints. -/
theorem prints_csi {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s) :
    v.prints b = false := by
  unfold Vt.prints
  simp [hg]

/-- A line feed neither reads nor writes REP's character. -/
theorem lineFeed_last (w : Vt) (l : Option Char) :
    Vt.lineFeed { w with last := l } = { w.lineFeed with last := l } := by
  unfold Vt.lineFeed Vt.scrollUp Vt.scrollUpIn Vt.clearPending
  dsimp only
  split <;> (try split) <;> (try split) <;> rfl

/-! #### Byte comparisons, once

`stepGround` is a nine-way ladder of byte comparisons. One rewrite set turns
every guard on a literal-offset byte into `Nat` arithmetic that `omega` reads. -/

/-- An ASCII byte ≥ 0x20 other than DEL prints. -/
theorem step_ascii {v : Vt} {m : Nat} (hg : v.pstate = .ground) (hu : v.u8need = 0) (h20 : 0x20 ≤ m)
    (hlt : m < 0x80) (hdel : m ≠ 0x7F) : v.step (UInt8.ofNat m) = v.acceptChar m := by
  rw [step_of_ground_quiet _ hg hu,
    prints_of_toNat hg
      (Or.inl
        (by
          rw [u8_ofNat_toNat m (by omega)]; omega)),
    settle_true]
  simp only [Vt.stepGround, beq_iff_eq, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
    u8_ofNat_toNat m (by omega), UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt]

/-- The three lead bytes, each announcing how many continuations follow.
Stated separately rather than parameterised: they take different rungs of
`stepGround`'s ladder, so a shared statement would only move the case
split somewhere less readable. -/
theorem step_lead2 {v : Vt} {m : Nat} (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hm : 2 ≤ m ∧ m < 32) :
    v.step (UInt8.ofNat (0xC0 + m)) =
      { v with
        u8need := 1, u8acc := m } := by
  rw [step_of_ground_quiet _ hg hu]
  have h :
    v.stepGround (UInt8.ofNat (0xC0 + m)) =
      { v with
        u8need := 1, u8acc := m } := by
    simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
      u8_ofNat_toNat _ (show 0xC0 + m < 256 by omega), UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rw [h]
  exact settle_of_u8 _ (by simp)

theorem step_lead3 {v : Vt} {m : Nat} (hg : v.pstate = .ground) (hu : v.u8need = 0) (hm : m < 16) :
    v.step (UInt8.ofNat (0xE0 + m)) =
      { v with
        u8need := 2, u8acc := m } := by
  rw [step_of_ground_quiet _ hg hu]
  have h :
    v.stepGround (UInt8.ofNat (0xE0 + m)) =
      { v with
        u8need := 2, u8acc := m } := by
    simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
      u8_ofNat_toNat _ (show 0xE0 + m < 256 by omega), UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rw [h]
  exact settle_of_u8 _ (by simp)

theorem step_lead4 {v : Vt} {m : Nat} (hg : v.pstate = .ground) (hu : v.u8need = 0) (hm : m < 5) :
    v.step (UInt8.ofNat (0xF0 + m)) =
      { v with
        u8need := 3, u8acc := m } := by
  rw [step_of_ground_quiet _ hg hu]
  have h :
    v.stepGround (UInt8.ofNat (0xF0 + m)) =
      { v with
        u8need := 3, u8acc := m } := by
    simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
      u8_ofNat_toNat _ (show 0xF0 + m < 256 by omega), UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  rw [h]
  exact settle_of_u8 _ (by simp)

/-- A continuation byte `0x80 + m` fits the character pending with `k + 2` bytes to come from
`acc`, within the bounds Unicode's Table 3-7 sets the byte after `E0`, `ED`, `F0` and `F4`. -/
theorem fits_cont {v : Vt} {k acc m : Nat} (hu : v.u8need = k + 2) (hacc : v.u8acc = acc)
    (hm : m < 64)
    (h :
      (k = 1 → acc = 0 → 0x10 ≤ m) ∧
        (k = 1 → acc = 4 → m < 0x10) ∧
        (k = 0 → acc = 0 → 0x20 ≤ m) ∧ (k = 0 → acc = 0xD → m < 0x20)) :
    v.fits (UInt8.ofNat (0x80 + m)) = true := by
  unfold Vt.fits
  simp only [hu, hacc, beq_iff_eq, Bool.and_eq_true, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
    u8_ofNat_toNat _ (show 0x80 + m < 256 by omega), UInt8.reduceToNat]
  repeat' split
  all_goals (simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)

/-- A continuation byte that fits never aborts a sequence — that is what makes the
`abortUtf8` guard invisible to a well-formed encoding. -/
theorem abortUtf8_cont (v : Vt) {m : Nat} (hf : v.fits (UInt8.ofNat (0x80 + m)) = true) :
    v.abortUtf8 (UInt8.ofNat (0x80 + m)) = v := by
  unfold Vt.abortUtf8
  rw [ite_eq_right
      (by
        rw [hf]; simp)]

/-- A continuation byte that fits reaches \`stepGround\` whatever is pending: unlike
\`step_of_ground_quiet\` this needs no \`u8need = 0\`, because such a byte is exactly the
byte \`abortUtf8\` lets through. Stated as its own lemma so the \`pstate\` rewrite cannot
touch the callers' right-hand sides. -/
theorem step_cont_bridge {v : Vt} {m : Nat} (hg : v.pstate = .ground)
    (hf : v.fits (UInt8.ofNat (0x80 + m)) = true) :
    v.step (UInt8.ofNat (0x80 + m)) =
      Vt.settle (v.prints (UInt8.ofNat (0x80 + m))) (v.stepGround (UInt8.ofNat (0x80 + m))) := by
  rw [Terminal.Vt.step_of_ground _ hg, abortUtf8_cont v hf]

/-- A continuation byte with more to come: folds six bits in. -/
theorem step_cont_more {v : Vt} {k acc m : Nat} (hg : v.pstate = .ground) (hu : v.u8need = k + 2)
    (hacc : v.u8acc = acc) (hm : m < 64) (hb2 : acc * 64 + m ≤ 2097151)
    (hfit :
      (k = 1 → acc = 0 → 0x10 ≤ m) ∧
        (k = 1 → acc = 4 → m < 0x10) ∧
        (k = 0 → acc = 0 → 0x20 ≤ m) ∧ (k = 0 → acc = 0xD → m < 0x20) := by
      omega) :
    v.step (UInt8.ofNat (0x80 + m)) =
      { v with
        u8need := k + 1, u8acc := acc * 64 + m } := by
  rw [step_cont_bridge hg (fits_cont hu hacc hm hfit)]
  have h :
    v.stepGround (UInt8.ofNat (0x80 + m)) =
      { v with
        u8need := k + 1, u8acc := acc * 64 + m } := by
    simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
      u8_ofNat_toNat _ (show 0x80 + m < 256 by omega), UInt8.reduceToNat, hu, hacc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      show min (acc * 64 + (0x80 + m - 0x80)) 2097151 = acc * 64 + m by omega,
      show k + 2 - 1 = k + 1 by omega]
  rw [h]
  exact settle_of_u8 _ (by simp)

/-- The last continuation byte: the codepoint is complete, so it prints, unless it is a C1
control, which `acceptChar` ignores. -/
theorem step_cont_last {v : Vt} {acc m : Nat} (hg : v.pstate = .ground) (hu : v.u8need = 1)
    (hacc : v.u8acc = acc) (hm : m < 64) (hb2 : acc * 64 + m ≤ 2097151)
    (hc1 : ¬(acc = 2 ∧ m < 0x20) := by omega) :
    v.step (UInt8.ofNat (0x80 + m)) =
      Vt.acceptChar
        { v with
          u8need := 0, u8acc := 0 }
        (acc * 64 + m) := by
  have hb := u8_ofNat_toNat _ (show 0x80 + m < 256 by omega)
  have hf : v.fits (UInt8.ofNat (0x80 + m)) = true := by
    rw [fits_of_one hu]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
      hb, UInt8.reduceToNat]
    omega
  rw [step_cont_bridge hg hf,
    prints_of_toNat hg
      (Or.inr
        ⟨by omega, by omega, hu, by
          rw [hacc, hb]; omega⟩),
    settle_true]
  simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, hb,
    UInt8.reduceToNat, hu, hacc]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_true,
    show min (acc * 64 + (0x80 + m - 0x80)) 2097151 = acc * 64 + m by omega]

/-- Collapsing the nested `u8need`/`u8acc` writes that a completed sequence
leaves behind: from a quiet start, decoding one codepoint returns the
accumulator to exactly where it was. -/
theorem reset_u8 {v : Vt} (hu : v.u8need = 0) (ha : v.u8acc = 0) (x y : Nat) :
    ({
          { v with
            u8need := x, u8acc := y } with
          u8need := 0, u8acc := 0 } :
        Vt) =
      v := by
  cases v
  simp_all

theorem feed1 (w : Vt) (a : UInt8) : w.feed [a] = w.step a := by simp [Vt.feed]

theorem feed2 (w : Vt) (a b : UInt8) : w.feed [a, b] = (w.step a).step b := by simp [Vt.feed]

theorem feed3 (w : Vt) (a b c : UInt8) : w.feed [a, b, c] = ((w.step a).step b).step c := by
  simp [Vt.feed]

theorem feed4 (w : Vt) (a b c d : UInt8) :
    w.feed [a, b, c, d] = (((w.step a).step b).step c).step d := by simp [Vt.feed]

/-- **The UTF-8 round trip.** The bytes `utf8` emits for a printable
codepoint decode back to exactly that codepoint: feeding them *is*
printing it. This is the lemma that turns a repaint's byte stream into a
chain of `Vt.print`s, after which the fidelity argument has no bytes left
in it. -/
theorem utf8_feed {v : Vt} (c : Char) (hc : Printable c) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) (ha : v.u8acc = 0) : v.feed (utf8 c) = v.print c := by
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hle := char_le c
  have hsur := char_not_surrogate c
  have hn : min c.toNat 0x10FFFF = c.toNat := by omega
  -- the two nested-division facts `omega` cannot see on its own
  have e2 : c.toNat / 64 / 64 = c.toNat / 4096 := by simp [Nat.div_div_eq_div_mul]
  have e1 : c.toNat / 4096 / 64 = c.toNat / 262144 := by simp [Nat.div_div_eq_div_mul]
  unfold utf8
  dsimp only
  rw [hn]
  by_cases h1 : c.toNat < 0x80
  · -- one byte: an ASCII glyph
    rw [ite_eq_left h1, feed1, step_ascii hg hu hc1 h1 hc2, acceptChar_toNat _ hc3]
  rw [ite_eq_right h1]
  by_cases h2 : c.toNat < 0x800
  · -- two bytes: lead + final continuation
    rw [ite_eq_left h2, feed2, step_lead2 hg hu (by omega),
      step_cont_last (acc := c.toNat / 64) (m := c.toNat % 64) (by rw [← hg]) rfl rfl (by omega)
        (by omega),
      reset_u8 hu ha, show c.toNat / 64 * 64 + c.toNat % 64 = c.toNat from by omega,
      acceptChar_toNat _ hc3]
  rw [ite_eq_right h2]
  by_cases h3 : c.toNat < 0x10000
  · -- three bytes
    rw [ite_eq_left h3, feed3, step_lead3 hg hu (by omega),
      step_cont_more (k := 0) (acc := c.toNat / 4096) (m := c.toNat / 64 % 64) (by rw [← hg]) rfl
        rfl (by omega) (by omega),
      show c.toNat / 4096 * 64 + c.toNat / 64 % 64 = c.toNat / 64 from by omega,
      step_cont_last (acc := c.toNat / 64) (m := c.toNat % 64) (by rw [← hg]) rfl rfl (by omega)
        (by omega),
      reset_u8 hu ha, show c.toNat / 64 * 64 + c.toNat % 64 = c.toNat from by omega,
      acceptChar_toNat _ hc3]
  -- four bytes
  rw [ite_eq_right h3, feed4, step_lead4 hg hu (by omega),
    step_cont_more (k := 1) (acc := c.toNat / 262144) (m := c.toNat / 4096 % 64) (by rw [← hg]) rfl
      rfl (by omega) (by omega),
    show c.toNat / 262144 * 64 + c.toNat / 4096 % 64 = c.toNat / 4096 from by omega,
    step_cont_more (k := 0) (acc := c.toNat / 4096) (m := c.toNat / 64 % 64) (by rw [← hg]) rfl rfl
      (by omega) (by omega),
    show c.toNat / 4096 * 64 + c.toNat / 64 % 64 = c.toNat / 64 from by omega,
    step_cont_last (acc := c.toNat / 64) (m := c.toNat % 64) (by rw [← hg]) rfl rfl (by omega)
      (by omega),
    reset_u8 hu ha, show c.toNat / 64 * 64 + c.toNat % 64 = c.toNat from by omega,
    acceptChar_toNat _ hc3]

/-- "Quiet" in the decoder's sense: ground parser, nothing half-decoded.
Printing preserves it, which is what makes the run below an induction. -/
-- not `private`: the Row rung uses it too.
theorem print_quiet {v : Vt} (c : Char) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (ha : v.u8acc = 0) :
    (v.print c).pstate = .ground ∧ (v.print c).u8need = 0 ∧ (v.print c).u8acc = 0 :=
  ⟨by
    rw [Terminal.Vt.ps_print]; exact hg, by
    rw [Terminal.Vt.un_print]; exact hu, by
    rw [Terminal.Vt.ua_print]; exact ha⟩

/-- **A glyph run is a chain of prints.** The emitted bytes of a scrubbed
char list feed back as exactly those characters printed, in order. -/
theorem utf8s_feed :
    ∀ (cs : List Char) {v : Vt},
      v.pstate = .ground →
        v.u8need = 0 →
        v.u8acc = 0 → v.feed (utf8s cs) = cs.foldl (fun w c => w.print (safeChar c)) v
  | [], _, _, _, _ => rfl
  | c :: cs, v, hg, hu, ha => by
    have hb := safeChar_printable c
    rw [utf8s_cons]
    rw [feed_append, utf8_feed (safeChar c) hb hg hu ha]
    obtain ⟨h1, h2, h3⟩ := print_quiet (safeChar c) hg hu ha
    rw [utf8s_feed cs h1 h2 h3]
    rfl

/-- A base that takes a column is written as itself. -/
theorem baseGlyph_of_width {c : Char} (h : charWidth c ≠ 0) : baseGlyph c = c := by
  simp [baseGlyph, h]

/-- **A painted cell is a chain of prints**: its base glyph, then each of
its combining marks. Where those land is `Vt.print`'s business: `Vt.printMark` moves a
mark aimed at a wide glyph's shadow onto the glyph. -/
theorem cellText_feed {v : Vt} (c : Cell) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (ha : v.u8acc = 0) :
    v.feed (cellText c) =
      c.marks.foldl (fun w m => w.print (safeChar m)) (v.print (safeChar (baseGlyph c.base))) := by
  have hb := safeChar_printable (baseGlyph c.base)
  unfold cellText
  rw [feed_append, utf8_feed (safeChar (baseGlyph c.base)) hb hg hu ha]
  obtain ⟨h1, h2, h3⟩ := print_quiet (safeChar (baseGlyph c.base)) hg hu ha
  exact utf8s_feed c.marks h1 h2 h3

/-- `cellText_feed` for a base that takes a column, the one every cell of a renderable grid
holds. -/
theorem cellText_feed_of_width {v : Vt} (c : Cell) (hw : charWidth c.base ≠ 0)
    (hg : v.pstate = .ground) (hu : v.u8need = 0) (ha : v.u8acc = 0) :
    v.feed (cellText c) =
      c.marks.foldl (fun w m => w.print (safeChar m)) (v.print (safeChar c.base)) := by
  rw [cellText_feed c hg hu ha, baseGlyph_of_width hw]

/-- The row separator is a carriage return and a line feed, nothing more.
`joinCRLF` emits no trailing one, which is what keeps the last row from
scrolling the screen away. -/
theorem crlf_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed [0x0D, 0x0A] = { v.carriageReturn.lineFeed with last := none } := by
  have hcr : v.step 0x0D = { v.carriageReturn with last := none } := by
    rw [step_of_ground_quiet _ hg hu, prints_ctl v (Or.inl (by decide))]
    have h : v.stepGround 0x0D = v.carriageReturn := by
      unfold Vt.stepGround
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      rfl
    rw [h,
      settle_false
        (by
          rw [Terminal.Vt.ps_carriageReturn]; exact hg)
        (by
          rw [Terminal.Vt.un_carriageReturn]; exact hu)]
  have hlf :
    Vt.step { v.carriageReturn with last := none } 0x0A =
      { v.carriageReturn.lineFeed with last := none } := by
    rw [step_of_ground_quiet _
        (by
          rw [← Terminal.Vt.ps_carriageReturn v] at hg; exact hg)
        (by
          rw [← Terminal.Vt.un_carriageReturn v] at hu; exact hu),
      prints_ctl _ (Or.inl (by decide))]
    have h :
      Vt.stepGround { v.carriageReturn with last := none } 0x0A =
        Vt.lineFeed { v.carriageReturn with last := none } := by
      unfold Vt.stepGround
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      rfl
    rw [h, lineFeed_last, settle_of_none _ rfl]
  rw [feed2, hcr, hlf]

/-! ### The pen round trip, semantic half — `applySgr` inverts the encoding

`penSgr` emits parameter *numbers* (`penAttrCodes`, `colorCodes`) and the
parser folds them back into a `Pen` with `Vt.applySgr`. This section proves
that fold recovers exactly the pen that was encoded, from **any** starting
pen — the attribute sequence leads with `0`, so it resets first.

Two shapes of proof, both driven by the guards in `applySgr`'s fold:

* the attributes are nine independent `Bool`s, so 512 concrete branches
  settle it outright — cheaper than nine step lemmas plus a composition;
* a colour lands in one of four forms, and the 16-colour ones are 8
  concrete codes each, which lets `sgrAttr`'s long `if`-chain decide by
  computation instead of needing a disequality per rung.

What is *not* here: that the parser's CSI accumulator delivers these
numbers in the first place, which is the parser half below. This half is
about `Vt.applySgr` alone.
-/

theorem u8_lt256 (x : UInt8) : x.toNat < 256 := x.toNat_lt_size

/-- Parameters as the accumulator delivers them: no sub-parameter flags,
since `joinSemi` separates with `;` and never `:`. -/
def sgrParamsOf (ns : List Nat) : List (Nat × Bool) := ns.map (fun n => (n, false))

/-- The pen after one emitted SGR. -/
def penAfter (q : Pen) (ns : List Nat) : Pen := Vt.applySgr.go q (sgrParamsOf ns)

/-- `SGR 0` resets the pen, colours included. -/
theorem sgrAttr_zero (p : Pen) : Vt.sgrAttr p 0 = {} := rfl

/-- Codes with no colour among them, each of which `applySgr` reads alone. -/
theorem penAfter_plain (q : Pen) :
    ∀ ns : List Nat,
      (ns.all fun n => !(n == 38 || n == 48 || n == 58)) = true →
        penAfter q ns = ns.foldl Vt.sgrAttr q
  | [], _ => rfl
  | n :: ns, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := penAfter_plain (Vt.sgrAttr q n) ns h.2
    simp only [penAfter, sgrParamsOf, List.map_cons, List.foldl_cons] at ih ⊢
    rw [Vt.applySgr.go, ite_eq_right (by simpa using h.1)]
    · exact ih
    · intro k tail he
      cases ns with
      | nil => cases he
      | cons m ms => cases he

/-- Every pen's attribute codes, in the kernel: no colour among them, and from the default pen
the pen's attributes. -/
theorem attr_table :
    ∀ b d i u bl r s c du : Bool,
      let p : Pen :=
        { bold := b, dim := d, italic := i, underline := u, blink := bl, reverse := r, strike := s,
          conceal := c, doubleUnderline := du }
      ((penAttrCodes p).all fun n => !(n == 38 || n == 48 || n == 58)) = true ∧
        List.foldl Vt.sgrAttr {} (penAttrCodes p).tail = p := by
  decide +kernel

/-- **The attribute sequence resets, then re-establishes `p`'s attributes.**
Both colours come out default because the leading `0` resets them and no
attribute code touches a colour. -/
theorem penAfter_attrCodes (q : Pen) (p : Pen) :
    penAfter q (penAttrCodes p) =
      { bold := p.bold, dim := p.dim, italic := p.italic, underline := p.underline,
        blink := p.blink, reverse := p.reverse, strike := p.strike, conceal := p.conceal,
        doubleUnderline := p.doubleUnderline } := by
  obtain ⟨fg, bg, b, d, i, u, bl, r, s, c, du⟩ := p
  have h := attr_table b d i u bl r s c du
  exact (penAfter_plain q _ h.1).trans h.2

/-- **A colour sequence writes exactly that colour**, in all four emitted
forms (16-colour, bright, 256-colour, truecolour). -/
theorem penAfter_colorCodes (q : Pen) (c : Color) (isFg : Bool) (hne : colorCodes c isFg ≠ []) :
    penAfter q (colorCodes c isFg) = (if isFg then { q with fg := c } else { q with bg := c }) := by
  cases c with
  | default => simp [colorCodes] at hne
  | idx i =>
    have key : UInt8.ofNat i.toNat = i := UInt8.ofNat_toNat
    have hi := u8_lt256 i
    by_cases h8 : i.toNat < 8
    · rcases
          (show
            i.toNat = 0 ∨
              i.toNat = 1 ∨
              i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7
            from by omega) with
          h' | h' | h' | h' | h' | h' | h' | h' <;>
        rw [h'] at key <;>
        cases isFg <;>
        simp [penAfter, sgrParamsOf, colorCodes, Vt.applySgr.go, Vt.sgrAttr, ← key]
    by_cases h16 : i.toNat < 16
    · rcases
          (show
            i.toNat = 8 ∨
              i.toNat = 9 ∨
              i.toNat = 10 ∨
              i.toNat = 11 ∨ i.toNat = 12 ∨ i.toNat = 13 ∨ i.toNat = 14 ∨ i.toNat = 15
            from by omega) with
          h' | h' | h' | h' | h' | h' | h' | h' <;>
        rw [h'] at key <;>
        cases isFg <;>
        simp [penAfter, sgrParamsOf, colorCodes, Vt.applySgr.go, Vt.sgrAttr, ← key]
    · cases isFg <;>
        simp [penAfter, sgrParamsOf, colorCodes, h8, h16, Vt.applySgr.go, color256,
          show min i.toNat 255 = i.toNat from by omega, key]
  | rgb r g b =>
    have hr := u8_lt256 r; have hg := u8_lt256 g; have hb := u8_lt256 b
    cases isFg <;>
      simp [penAfter, sgrParamsOf, colorCodes, Vt.applySgr.go, UInt8.ofNat_toNat,
        show min r.toNat 255 = r.toNat from by omega, show min g.toNat 255 = g.toNat from by omega,
        show min b.toNat 255 = b.toNat from by omega]

/-- `colorCodes` is empty exactly for the default colour — which is why
`sgrColorSeq` can use emptiness as its "send nothing" test. -/
theorem colorCodes_eq_nil_iff (c : Color) (isFg : Bool) :
    colorCodes c isFg = [] ↔ c = .default := by
  cases c with
  | default => simp [colorCodes]
  | idx i =>
    -- resolve the range guards first: with a literal list as the scrutinee
    -- the outer match reduces by iota
    unfold colorCodes
    dsimp only
    by_cases h8 : i.toNat < 8
    · rw [ite_eq_left h8]; simp
    rw [ite_eq_right h8]
    by_cases h16 : i.toNat < 16
    · rw [ite_eq_left h16]; simp
    · rw [ite_eq_right h16]; simp
  | rgb r g b => simp [colorCodes]

/-- The pen after a colour sequence *as the emitter decides whether to send
one* — mirroring `sgrColorSeq`, which sends nothing for a default colour. -/
def penAfterColor (q : Pen) (c : Color) (isFg : Bool) : Pen :=
  if c = .default then q else penAfter q (colorCodes c isFg)

theorem penAfterColor_eq (q : Pen) (c : Color) (isFg : Bool)
    (hdef : (if isFg then q.fg else q.bg) = .default) :
    penAfterColor q c isFg = (if isFg then { q with fg := c } else { q with bg := c }) := by
  unfold penAfterColor
  by_cases hc : c = .default
  · -- nothing emitted, and the attribute reset already left it default
    subst hc
    rw [ite_eq_left rfl]
    cases isFg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hdef ⊢ <;> rw [← hdef]
  · rw [ite_eq_right hc]
    exact penAfter_colorCodes q c isFg (fun h => hc ((colorCodes_eq_nil_iff c isFg).mp h))

/-- **The pen encoding is invertible.** Feeding the three sequences
`penSgr` emits — attributes, then foreground, then background — to *any*
starting pen recovers exactly `p`. The semantic half of the pen round trip;
`sgrOf_feed` is the parser half. -/
theorem pen_codes_recover (q : Pen) (p : Pen) :
    penAfterColor (penAfterColor (penAfter q (penAttrCodes p)) p.fg true) p.bg false = p := by
  rw [penAfter_attrCodes]
  rw [penAfterColor_eq _ _ true rfl]
  rw [penAfterColor_eq _ _ false rfl]
  simp

/-! ### The pen round trip, parser half — the accumulator delivers the numbers

`joinSemi` emits `<n1>;<n2>;…`, and the CSI accumulator turns that into the
parameter array `applySgr` folds over. Two lemmas, deliberately separate:
`csi_param_run_frame` says a parameter run changes *nothing but the parser
state*, and `csi_joinSemi_feed` says what that state contains. The second is
stated in terms of the array *after* the final push, because that push is
exactly what `csiFinish` performs — carrying `dropLast`/`getLast` through the
induction instead would fight `joinSemi`'s three-arm recursion for no gain.
-/

/-- Inside a CSI with nothing half-decoded, `step` is `stepCsi`, settled with nothing printed. -/
theorem step_of_csi_quiet {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s)
    (hu : v.u8need = 0) : v.step b = Vt.settle false (v.stepCsi s b) := by
  rw [Terminal.Vt.step_of_csi b hg, abortUtf8_of_uz b hu, prints_csi b hg]

/-- From ground, `ESC` only arms the parser. Stated as an equation (not just a
`pstate` fact) so the layers that care about other fields can use it. -/
theorem esc_step_eq {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.step 0x1B = { v with pstate := .esc } := by
  rw [step_of_ground_quiet _ hg hu]
  have h : v.stepGround 0x1B = { v with pstate := .esc } := by
    unfold Vt.stepGround
    rw [ite_eq_left (by decide)]
  rw [h]
  exact settle_of_ps _ (by simp)

/-- `ESC [` from a quiet ground state opens an empty CSI and touches nothing
else. -/
theorem csi_open_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ((v.step 0x1B).step 0x5B) = { v with pstate := .csi {} } := by
  rw [esc_step_eq hg hu, Terminal.Vt.step_of_esc (v := { v with pstate := .esc }) 0x5B rfl,
    abortUtf8_of_uz (v := { v with pstate := .esc }) 0x5B hu]
  rfl

/-- A parameter byte moves the accumulator and nothing else. -/
theorem csi_param_step_frame {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s)
    (hu : v.u8need = 0) (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3B) :
    ∃ s', v.step b = { v with pstate := .csi s' } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  rw [step_of_csi_quiet b hg hu]
  unfold Vt.stepCsi
  dsimp only
  rw [hf, hc, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  by_cases hd : (b ≥ 0x30 && b ≤ 0x39) = true
  · rw [ite_eq_left hd]; exact ⟨_, rfl⟩
  by_cases hsemi : (b == 0x3B) = true
  · rw [ite_eq_right (by simp [hd]), ite_eq_left hsemi]; exact ⟨_, rfl⟩
  by_cases hcolon : (b == 0x3A) = true
  · rw [ite_eq_right (by simp [hd]), ite_eq_right (by simp [hsemi]), ite_eq_left hcolon];
    exact ⟨_, rfl⟩
  · grind

/-- …and so does a whole run of them: only `pstate` differs at the end. -/
theorem csi_param_run_frame :
    ∀ (bs : Bytes) {v : Vt} {s : CsiState},
      v.pstate = .csi s →
        v.u8need = 0 → ParamBytes bs → ∃ s', v.feed bs = { v with pstate := .csi s' }
  | [], v, s, hg, _, _ => ⟨s, by rw [feed_nil, ← hg]⟩
  | x :: xs, v, s, hg, hu, hp => by
    obtain ⟨s1, hs1⟩ := csi_param_step_frame x hg hu (hp x (by simp)).1 (hp x (by simp)).2
    rw [feed_cons, hs1]
    obtain ⟨s2, hs2⟩ :=
      csi_param_run_frame xs (v := { v with pstate := .csi s1 }) rfl hu
        (fun b hb => hp b (by simp [hb]))
    exact ⟨s2, by rw [hs2]⟩

/-- One `<digits>;` group: the number closes into the array and the
accumulator is clear for the next. -/
theorem csi_group_step {v : Vt} {s : CsiState} (n : Nat) (hg : v.pstate = .csi s) (hi : s.inter = 0)
    (hcur : s.cur = 0) (hsize : s.params.size < 30) :
    (v.feed (digits n ++ [0x3B])).pstate =
      .csi
        { s with
          params := s.params.push (min n 65535, s.curSub), cur := 0, curSub := false,
          haveCur := false } := by
  rw [feed_append]
  obtain ⟨s1, hs1, hcur1, hhave1, hpar1, hint1, hign1, hsub1, hpv1⟩ := csi_digits_value n hg hi hcur
  rw [show ∀ (w : Vt), w.feed [(0x3B : UInt8)] = w.step 0x3B from fun _ => rfl]
  rw [csi_semi_step hs1 (hint1.trans hi)]
  rw [csiPush_of_lt s1 false
      (by
        rw [hpar1]; exact hsize)]
  obtain ⟨p, ps, c, cs, hc, it, ig⟩ := s1
  simp_all

/-- **The parameter run.** Feeding a `;`-joined list of numbers leaves the
last one pending; pushing it — which is what `csiFinish` does — yields
exactly those numbers as the parameter array. -/
theorem csi_joinSemi_feed :
    ∀ (codes : List Nat) {v : Vt} {s : CsiState},
      v.pstate = .csi s →
        s.inter = 0 →
        s.cur = 0 →
        s.curSub = false →
        codes ≠ [] →
        s.params.size + codes.length ≤ 30 →
        ∃ s',
          (v.feed (joinSemi codes)).pstate = .csi s' ∧
            s'.haveCur = true ∧
            s'.curSub = false ∧
            s'.priv = s.priv ∧
            s'.inter = s.inter ∧
            s'.ignore = s.ignore ∧
            s'.params.size < 30 ∧
            (s'.params.push (min s'.cur 65535, s'.curSub)).toList =
              s.params.toList ++ codes.map (fun n => (min n 65535, false))
  | [], _, _, _, _, _, _, hne, _ => absurd rfl hne
  | [n], v, s, hg, hi, hcur, hsub, _, hcap => by
    obtain ⟨s1, hs1, hcur1, hhave1, hpar1, hint1, hign1, hsub1, hpv1⟩ :=
      csi_digits_value n hg hi hcur
    refine ⟨s1, hs1, hhave1, by rw [hsub1, hsub], hpv1, hint1, hign1, ?_, ?_⟩
    · rw [hpar1]; simp at hcap; omega
    · rw [hcur1, hpar1, hsub1, hsub, show min (min n 65535) 65535 = min n 65535 from by omega]
      simp
  | n :: m :: ns, v, s, hg, hi, hcur, hsub, _, hcap => by
    rw [show joinSemi (n :: m :: ns) = (digits n ++ [0x3B]) ++ joinSemi (m :: ns) from by
        simp [joinSemi, List.append_assoc]]
    rw [feed_append]
    have hsz : s.params.size < 30 := by
      simp at hcap; omega
    obtain ⟨s', hs', h1, h2, h3, h4, h5, h6, h7⟩ :=
      csi_joinSemi_feed (m :: ns) (csi_group_step n hg hi hcur hsz) hi rfl rfl (by simp)
        (by
          simp only [Array.size_push]; simp at hcap ⊢; omega)
    refine ⟨s', hs', h1, h2, by rw [h3], by rw [h4], by rw [h5], h6, ?_⟩
    rw [h7, hsub]
    simp

/-- **The pen round trip.** Feeding one emitted SGR sets the pen to exactly
what its parameter numbers encode, clears REP's character, as a sequence does, and touches
nothing else. With `pen_codes_recover`, this is what makes a pen replay. -/
theorem sgrOf_feed {v : Vt} (codes : List Nat) (hne : codes ≠ []) (hcap : codes.length ≤ 30)
    (hle : ∀ n ∈ codes, n ≤ 65535) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (sgrOf codes) =
      { v with
        pen := penAfter v.pen codes, last := none } := by
  rw [show sgrOf codes = 0x1B :: 0x5B :: (joinSemi codes ++ [0x6D]) from by simp [sgrOf, csiB]]
  rw [feed_cons, feed_cons, csi_open_feed hg hu, feed_append]
  -- the run: only the parser state moves, and we know what it holds
  obtain ⟨s1, hframe⟩ :=
    csi_param_run_frame (joinSemi codes) (v := { v with pstate := .csi {} }) rfl hu
      (paramBytes_joinSemi codes)
  obtain ⟨s', hs', hhave, hsub, hpriv, hinter, hign, hsize, hpush⟩ :=
    csi_joinSemi_feed codes (v := { v with pstate := .csi {} }) rfl rfl rfl rfl hne
      (by simpa using hcap)
  -- the two views agree, so the run's result is a record we can compute with
  have hid : s1 = s' := by
    rw [hframe] at hs'
    exact PState.csi.inj hs'
  rw [hid] at hframe
  rw [hframe, show ∀ (w : Vt), w.feed [(0x6D : UInt8)] = w.step 0x6D from fun _ => rfl]
  rw [step_of_csi_quiet (v := { v with pstate := .csi s' }) (s := s') 0x6D rfl hu]
  suffices hstep :
    Vt.stepCsi { v with pstate := .csi s' } s' 0x6D = { v with pen := penAfter v.pen codes } by
    rw [hstep, settle_false (w := { v with pen := penAfter v.pen codes }) hg hu]
  -- 0x6D is a final byte, with no intermediate, so it dispatches
  unfold Vt.stepCsi
  dsimp only
  rw [show fold (0x6D : UInt8) = 0x6D from rfl]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by simp [hinter])]
  unfold Vt.csiFinish
  dsimp only
  rw [ite_eq_left hhave,
    ite_eq_right
      (by
        simp; omega)]
  unfold Vt.csiDispatch
  dsimp only
  rw [ite_eq_right (by simp [hign, CsiState.takes, hpriv])]
  -- SGR: the parameters are the numbers the emitter chose
  have hparams : (s'.params.push (min s'.cur 65535, s'.curSub)).toList = sgrParamsOf codes := by
    rw [hpush]
    simp only [List.nil_append]
    unfold sgrParamsOf
    exact
      List.map_congr_left
        (fun n hn => by
          rw [show min n 65535 = n from by
              have := hle n hn; omega])
  have hne' : ¬(sgrParamsOf codes).isEmpty = true := by
    cases codes with
    | nil => exact absurd rfl hne
    | cons a as => simp [sgrParamsOf]
  unfold Vt.applySgr
  dsimp only
  rw [hparams, ite_eq_right hne']
  -- everything above the pen is untouched, and the parser is back in ground
  unfold penAfter
  simp only [sgrParamsOf]
  rw [← hg]

/-! ### A pen replays exactly -/

theorem penAttrCodes_ne_nil (p : Pen) : penAttrCodes p ≠ [] := by
  unfold penAttrCodes; simp

theorem penAttrCodes_le (p : Pen) : ∀ n ∈ penAttrCodes p, n ≤ 65535 := by
  intro n hn
  simp only [penAttrCodes, List.append_assoc, List.mem_cons, List.mem_append,
    List.mem_ite_nil_right, List.not_mem_nil, or_false] at hn
  omega

theorem colorCodes_le (c : Color) (isFg : Bool) : ∀ n ∈ colorCodes c isFg, n ≤ 65535 := by
  intro n hn
  cases c with
  | default => simp [colorCodes] at hn
  | idx i =>
    have hi := u8_lt256 i
    cases isFg <;> unfold colorCodes at hn <;> dsimp only at hn <;> repeat' split at hn
    all_goals (simp at hn; omega)
  | rgb r g b =>
    have hr := u8_lt256 r; have hg := u8_lt256 g; have hb := u8_lt256 b
    cases isFg <;> (simp [colorCodes] at hn; omega)

/-- `sgrColorSeq` as an `if`, which is what the proofs want: rewriting a
`match` scrutinee runs into "motive is not type correct". -/
theorem sgrColorSeq_eq (c : Color) (isFg : Bool) :
    sgrColorSeq c isFg = if c = .default then [] else sgrOf (colorCodes c isFg) := by
  unfold sgrColorSeq
  cases c with
  | default => simp [colorCodes]
  | idx i =>
    -- resolve the range guards first: with a literal list as the scrutinee
    -- the outer match reduces by iota
    unfold colorCodes
    dsimp only
    by_cases h8 : i.toNat < 8
    · rw [ite_eq_left h8]; simp
    rw [ite_eq_right h8]
    by_cases h16 : i.toNat < 16
    · rw [ite_eq_left h16]; simp
    · rw [ite_eq_right h16]; simp
  | rgb r g b => simp [colorCodes]

/-- A colour sequence after REP's character is cleared sets the colour and nothing else, sent or
not. -/
theorem sgrColorSeq_feed {v : Vt} (c : Color) (isFg : Bool) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) (hl : v.last = none) :
    v.feed (sgrColorSeq c isFg) = { v with pen := penAfterColor v.pen c isFg } := by
  rw [sgrColorSeq_eq]
  unfold penAfterColor
  by_cases hc : c = .default
  · rw [ite_eq_left hc, ite_eq_left hc, feed_nil]
  · rw [ite_eq_right hc, ite_eq_right hc,
      sgrOf_feed _ (fun h => hc ((colorCodes_eq_nil_iff c isFg).mp h))
        (by
          have := colorCodes_length c isFg; omega)
        (colorCodes_le c isFg) hg hu,
      ← hl]

/-- **A pen replays exactly.** Feeding the sequences `penSgr` emits to a
quiet emulator sets its pen to `p` and changes nothing else — the parser
half (`sgrOf_feed`) composed with the semantic half
(`pen_codes_recover`). The restore's pen claim, `restore_pen_any`, rests on it. -/
theorem penSgr_feed {v : Vt} (p : Pen) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (penSgr p) =
      { v with
        pen := p, last := none } := by
  -- each stage's starting state is the previous stage's result, so they are
  -- pinned explicitly rather than left to unification
  have h1 :=
    sgrOf_feed (v := v) (penAttrCodes p) (penAttrCodes_ne_nil p)
      (by
        have := penAttrCodes_length p; omega)
      (penAttrCodes_le p) hg hu
  have h2 :=
    sgrColorSeq_feed (v :=
      { v with
        pen := penAfter v.pen (penAttrCodes p), last := none })
      p.fg true hg hu rfl
  have h3 :=
    sgrColorSeq_feed (v :=
      { v with
        pen := penAfterColor (penAfter v.pen (penAttrCodes p)) p.fg true, last := none })
      p.bg false hg hu rfl
  unfold penSgr
  rw [feed_append, feed_append, h1, h2, h3]
  exact
    congrArg
      (fun q =>
        { v with
          pen := q, last := none })
      (pen_codes_recover v.pen p)

/-! ### One glyph, placed

`print` is five stages; under the conditions a repaint actually runs in
(insert mode off, no charset translation, no pending wrap) four of them are
the identity and the fifth writes one cell. That is the rung a row induction
steps by.

Note the **grid-shape hypotheses**. `putCell` writes through
`setIfInBounds`, so a row shorter than `cols` would swallow the write
silently. Every reachable state satisfies `row.size = cols` and
`grid.size = rows` — `Vt.init` builds them that way and `resize` re-fits —
but `Good` does not say so: `Renderable` does (`GridOk`), so here the shape
is a hypothesis.
-/

/-- REP's character is no cell. -/
theorem getCell_last (w : Vt) (l : Option Char) (x y : Nat) :
    Vt.getCell { w with last := l } x y = w.getCell x y := rfl

/-- …and no row. -/
theorem getRow_last (w : Vt) (l : Option Char) (y : Nat) :
    Vt.getRow { w with last := l } y = w.getRow y := rfl

/-- …nor any part of the grid. -/
theorem grid_last (w : Vt) (l : Option Char) : ({ w with last := l } : Vt).grid = w.grid := rfl

/-- How the rows end is no cell either. -/
theorem getCell_lastEnds (w : Vt) (l : Option Char) (e : Array End) (x y : Nat) :
    Vt.getCell
        { w with
          last := l, ends := e }
        x y =
      w.getCell x y := rfl

/-- …and no row. -/
theorem getRow_lastEnds (w : Vt) (l : Option Char) (e : Array End) (y : Nat) :
    Vt.getRow
        { w with
          last := l, ends := e }
        y =
      w.getRow y := rfl

/-- **One narrow glyph writes one cell.** `hpc` says the glyph is stored as
itself: no charset translation is in effect — true of a fresh emulator, and the
reason `charsetAnsi` is emitted *after* the repaint, since with `ESC ( 0` in
force every ASCII glyph would be re-drawn as a box character — and it is not a
control codepoint, which `Vt.printableChar` would otherwise replace. -/
theorem print_narrow {v : Vt} (ch : Char) (hpc : v.printChar ch = ch) (hw : charWidth ch = 1)
    (hins : v.modes.insert = false) (hpend : v.cursor.pending = false)
    (hrow : (v.getRow v.cursor.y).size = v.cols) (hgrid : v.grid.size = v.rows)
    (hx : v.cursor.x < v.cols) (hy : v.cursor.y < v.rows) :
    (v.print ch).getCell v.cursor.x v.cursor.y =
      { base := ch, marks := [], width := 1, pen := v.pen } := by
  rw [print_narrow_eq hpc hw hins hpend, getCell_last, getCell_unpadAbove, getCell_printAdvance]
  refine getCell_write_mendRow_narrow _ _ _ _ rfl ?_ ?_
  · show v.cursor.y < v.grid.size
    rw [hgrid]; exact hy
  · show v.cursor.x < (v.getRow v.cursor.y).size
    rw [hrow]; exact hx

/-- **…and touches no other row.** The frame a grid induction needs: a glyph
paints inside one row. *Within* that row the claim is deliberately absent — the
print ends in a repair of the columns beside it (`Row.mendNear`), which may rewrite
them in a row that was not already pair-consistent — so the one-cell form is stated
where the row is known pair-consistent (`Renderable`), not here. -/
theorem print_narrow_frame {v : Vt} (ch : Char) (hpc : v.printChar ch = ch) (hw : charWidth ch = 1)
    (hins : v.modes.insert = false) (hpend : v.cursor.pending = false) (x' y' : Nat)
    (hne : y' ≠ v.cursor.y) : (v.print ch).getCell x' y' = v.getCell x' y' := by
  rw [print_narrow_eq hpc hw hins hpend, getCell_last, getCell_unpadAbove, getCell_printAdvance]
  rw [getCell_write_mendRow_other _ _ _ _ _ _ (show y' ≠ v.cursor.y from hne)]
  rfl

/-- **A wide glyph that joins no flag (`Vt.joinsFlag`) writes two cells**: the glyph at the cursor
with width 2, and a width-0 *shadow* to its right, which carries nothing of its own — a repaint of
the base re-creates it, which is why marks are stored on the base
(`Vt.printMark`) and why a half pair is repaired rather than emitted. -/
theorem print_wide {v : Vt} (ch : Char) (hpc : v.printChar ch = ch) (hw : charWidth ch = 2)
    (hins : v.modes.insert = false) (hpend : v.cursor.pending = false)
    (hfit : v.cursor.x + 1 < v.cols) (hj : v.joinsFlag ch = false)
    (hrow : (v.getRow v.cursor.y).size = v.cols) (hgrid : v.grid.size = v.rows)
    (hy : v.cursor.y < v.rows) :
    (v.print ch).getCell v.cursor.x v.cursor.y =
        { base := ch, marks := [], width := 2, pen := v.pen } ∧
      (v.print ch).getCell (v.cursor.x + 1) v.cursor.y =
        { base := ' ', marks := [], width := 0, pen := v.pen } := by
  rw [print_wide_eq hpc hw hins hpend hfit hj]
  simp only [getCell_last, getCell_unpadAbove, getCell_printAdvance]
  refine getCell_write_mendRow_wide _ _ _ _ rfl ?_ ?_
  · show v.cursor.y < v.grid.size
    rw [hgrid]; exact hy
  · show v.cursor.x + 1 < (v.getRow v.cursor.y).size
    rw [hrow]; exact hfit

/-! ### The cursor lands where the session had it

The `dims` layer: the repaint cannot resize the emulator out from under the cursor
bounds. `restore_cursor_placed_any` composes it with `restoreBody_grounds` and
`restoreBody_origin`, which leave the parser ground with DECOM off, so the final `CUP`
(`cup_feed_eq`) reads its parameters as an absolute address. `origin = false` stays a
hypothesis: under DECOM the final `CUP` is region-relative, and the proof covers only the
absolute address. -/

/-- A fresh emulator of the session's own size is `Good`, so `clampDim` is
the identity on its dimensions. -/
theorem init_dims (v : Vt) (h : Good v) :
    (Vt.init v.cols v.rows).cols = v.cols ∧ (Vt.init v.cols v.rows).rows = v.rows := by
  have hc := h.colsPos; have hcl := h.colsLe
  have hr := h.rowsPos; have hrl := h.rowsLe
  refine ⟨?_, ?_⟩ <;> simp only [Vt.init, clampDim] <;> omega

/-- Projecting `dims`, proved on a variable so that no call site has to reduce the
state it is applied to. -/
theorem dims_fst (w : Vt) : (dims w).1 = w.cols := by rfl

theorem dims_snd (w : Vt) : (dims w).2 = w.rows := by rfl

end Terminal.Render
