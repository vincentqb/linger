module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Width
import all Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Controls

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # Bytes from 0x80 read as the characters they decode to

Between characters, the emulator reads a run of bytes from 0x80 as the reference decoder
(`Ref.decode`) reads them, as Unicode §3.9 has a decoder read them, so that the run and the
characters it decodes to, each encoded in UTF-8, leave the terminal alike once an ASCII byte
follows (`feed_decodes`). The emulator holds what the decoder holds (`DecInv`): the bytes the
character still needs and the bits read of it, with the bounds Table 3-7 sets its next byte in
the emulator's `Vt.fits`. A lead byte, a continuation and a byte that ends a character each move
both alike (`lead_step`, `cont_more`, `cont_last`), and a byte that cannot continue the character
ends it as one U+FFFD, then is read afresh (`step_abort`). -/

namespace Terminal.Vt.Decode

open Terminal.Render

/-- What the reference decoder holds where the emulator holds the same: nothing between
characters, and within one the bytes the character still needs, the bits read of it and the
bounds of its next byte, as each lead byte and continuation leaves them. -/
def DecInv (d : Ref.Decoding) : Prop :=
  (d.need = 0 ∧ d.acc = 0) ∨
    (d.need = 1 ∧
      d.lo.toNat = 0x80 ∧
      d.hi.toNat = 0xBF ∧ 2 ≤ d.acc ∧ d.acc ≤ 0x43FF ∧ ¬(0x360 ≤ d.acc ∧ d.acc < 0x380)) ∨
    (d.need = 2 ∧ d.acc = 0 ∧ d.lo.toNat = 0xA0 ∧ d.hi.toNat = 0xBF) ∨
    (d.need = 2 ∧ d.acc = 0xD ∧ d.lo.toNat = 0x80 ∧ d.hi.toNat = 0x9F) ∨
    (d.need = 2 ∧ 1 ≤ d.acc ∧ d.acc ≤ 0x10F ∧ d.acc ≠ 0xD ∧ d.lo.toNat = 0x80 ∧ d.hi.toNat = 0xBF) ∨
    (d.need = 3 ∧ d.acc = 0 ∧ d.lo.toNat = 0x90 ∧ d.hi.toNat = 0xBF) ∨
    (d.need = 3 ∧ d.acc = 4 ∧ d.lo.toNat = 0x80 ∧ d.hi.toNat = 0x8F) ∨
    (d.need = 3 ∧ 1 ≤ d.acc ∧ d.acc ≤ 3 ∧ d.lo.toNat = 0x80 ∧ d.hi.toNat = 0xBF)

/-- A state between characters is itself with its decoder cleared. -/
theorem quiet_eq {Q : Vt} (hu : Q.u8need = 0) (ha : Q.u8acc = 0) :
    ({ Q with
          u8need := 0, u8acc := 0 } :
        Vt) =
      Q := by
  cases Q
  simp_all

/-- A state between characters, after one that held a character and dropped it with REP's
character set, is the first with that character. -/
theorem quiet_last {Q : Vt} (hu : Q.u8need = 0) (ha : Q.u8acc = 0) (n a : Nat) (l : Option Char) :
    ({
          ({ Q with
              u8need := n, u8acc := a } :
            Vt) with
          u8need := 0, u8acc := 0, last := l } :
        Vt) =
      { Q with last := l } := by
  cases Q
  simp_all

/-- A character's codepoint that is a scalar value is the character's. -/
theorem toNat_ofNat_valid {n : Nat} (h : n < 0xD800 ∨ 0xDFFF < n ∧ n < 0x110000) :
    (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  split
  · rfl
  · next hv => exact absurd h hv

/-- U+FFFD feeds as itself printed, from between characters. -/
theorem replacement_feed {Q : Vt} (hg : Q.pstate = .ground) (hu : Q.u8need = 0) (ha : Q.u8acc = 0) :
    Q.feed (String.utf8EncodeChar '\uFFFD') = Q.print '\uFFFD' := by
  rw [← utf8_eq_utf8EncodeChar]
  exact utf8_feed '\uFFFD' (by decide) hg hu ha

/-- A byte below 0x80 continues no character. -/
theorem fits_low (W : Vt) {x : UInt8} (hx : x.toNat < 0x80) : W.fits x = false := by
  unfold Vt.fits
  split <;> (try split) <;> (try split) <;> (try split) <;>
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
      UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] <;>
    omega

/-- A byte the emulator lets continue a character lies within the bounds Table 3-7 sets. -/
theorem fits_nat {W : Vt} {x : UInt8} (hf : W.fits x = true) :
    0x80 ≤ x.toNat ∧
      x.toNat < 0xC0 ∧
      (W.u8need = 3 → W.u8acc = 0 → 0x90 ≤ x.toNat) ∧
      (W.u8need = 3 → W.u8acc = 4 → x.toNat < 0x90) ∧
      (W.u8need = 2 → W.u8acc = 0 → 0xA0 ≤ x.toNat) ∧
      (W.u8need = 2 → W.u8acc = 0xD → x.toNat < 0xA0) := by
  unfold Vt.fits at hf
  split at hf <;> (try split at hf) <;> (try split at hf) <;> (try split at hf) <;>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at * <;>
    omega

/-- Within a character, a byte the emulator lets continue it is one the decoder lets. -/
theorem fits_bounds {Q : Vt} {d : Ref.Decoding} (hd : DecInv d) (hn : d.need ≠ 0) {x : UInt8}
    (hf :
      Vt.fits
          { Q with
            u8need := d.need, u8acc := d.acc }
          x =
        true) :
    d.lo ≤ x ∧ x ≤ d.hi := by
  have h := fits_nat hf
  unfold DecInv at hd
  simp only [UInt8.le_iff_toNat_le]
  dsimp only at h
  omega

/-- A byte that cannot continue the character the emulator holds ends it, as one U+FFFD, and is
then read afresh. -/
theorem step_abort {Q : Vt} (hg : Q.pstate = .ground) (hu : Q.u8need = 0) (ha : Q.u8acc = 0)
    {n a : Nat} (hn : n ≠ 0) {x : UInt8}
    (hf :
      Vt.fits
          { Q with
            u8need := n, u8acc := a }
          x =
        false) :
    Vt.step
        { Q with
          u8need := n, u8acc := a }
        x =
      (Q.print '\uFFFD').step x := by
  have hab :
    Vt.abortUtf8
        { Q with
          u8need := n, u8acc := a }
        x =
      Q.print '\uFFFD' := by
    unfold Vt.abortUtf8
    rw [ite_eq_left
        (by
          simp only [hf]; simp; omega),
      reset_u8 hu ha n a]
  have hpu : (Q.print '\uFFFD').u8need = 0 := by
    rw [un_print]; exact hu
  rw [step_of_ground (v :=
      { Q with
        u8need := n, u8acc := a })
      x (by rw [← hg]),
    hab,
    step_of_ground (v := Q.print '\uFFFD') x
      (by
        rw [ps_print]; exact hg),
    abortUtf8_of_uz x hpu]

/-- A byte from 0x80 read between characters: the characters the reference decoder gives for it,
U+FFFD for one that begins no character and none for a lead byte, feed as the emulator reads it,
which then holds the lead byte as the decoder does. -/
theorem lead_step {Q : Vt} (hg : Q.pstate = .ground) (hu : Q.u8need = 0) (ha : Q.u8acc = 0)
    {x : UInt8} (hx : 0x80 ≤ x) :
    ∃ R : Vt,
      R.pstate = .ground ∧
        R.u8need = 0 ∧
        R.u8acc = 0 ∧
        Q.feed ((Ref.Decoding.lead x).1.flatMap String.utf8EncodeChar) = R ∧
        Q.step x =
          { R with
            u8need := (Ref.Decoding.lead x).2.need, u8acc := (Ref.Decoding.lead x).2.acc } ∧
        DecInv (Ref.Decoding.lead x).2 := by
  have hxn : 0x80 ≤ x.toNat := UInt8.le_iff_toNat_le.mp hx
  have hx256 : x.toNat < 256 := x.toNat_lt
  by_cases ho : x.toNat < 0xC2 ∨ 0xF5 ≤ x.toNat
  · have hl : Ref.Decoding.lead x = (['\uFFFD'], .idle) := by
      unfold Ref.Decoding.lead
      simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
      rcases ho with h | h
      · rw [ite_eq_right (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨p1, p2, p3⟩ := print_quiet '\uFFFD' hg hu ha
    refine ⟨Q.print '\uFFFD', p1, p2, p3, ?_, ?_, ?_⟩
    · rw [hl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact replacement_feed hg hu ha
    · rw [hl]
      show
        Q.step x =
          ({ Q.print '\uFFFD' with
              u8need := 0, u8acc := 0 } :
            Vt)
      rw [quiet_eq p2 p3, step_of_ground_quiet x hg hu]
      have hp : Q.prints x = true := by
        simp [Vt.prints, hu, hg, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
        omega
      have hs : Q.stepGround x = Q.print '\uFFFD' := by
        simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
          UInt8.reduceToNat]
        rcases ho with h | h
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hp, hs, settle_true]
    · rw [hl]
      exact Or.inl ⟨rfl, rfl⟩
  · refine ⟨Q, hg, hu, ha, ?_⟩
    by_cases h2 : x.toNat < 0xE0
    · have hl : Ref.Decoding.lead x = ([], ⟨1, x.toNat - 0xC0, 0x80, 0xBF⟩) := by
        unfold Ref.Decoding.lead
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
      have hx' : UInt8.ofNat (0xC0 + (x.toNat - 0xC0)) = x := by
        rw [show 0xC0 + (x.toNat - 0xC0) = x.toNat by omega]
        exact UInt8.ofNat_toNat
      have h := step_lead2 (m := x.toNat - 0xC0) hg hu ⟨by omega, by omega⟩
      rw [hx'] at h
      rw [hl]
      refine ⟨rfl, h, ?_⟩
      simp only [DecInv, UInt8.reduceToNat, true_and, and_true]
      omega
    by_cases h3 : x.toNat < 0xF0
    · have hl :
        Ref.Decoding.lead x =
          ([],
            ⟨2, x.toNat - 0xE0, if x = 0xE0 then 0xA0 else 0x80,
              if x = 0xED then 0x9F else 0xBF⟩) := by
        unfold Ref.Decoding.lead
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left h3]
      have hx' : UInt8.ofNat (0xE0 + (x.toNat - 0xE0)) = x := by
        rw [show 0xE0 + (x.toNat - 0xE0) = x.toNat by omega]
        exact UInt8.ofNat_toNat
      have h := step_lead3 (m := x.toNat - 0xE0) hg hu (by omega)
      rw [hx'] at h
      rw [hl]
      refine ⟨rfl, h, ?_⟩
      simp only [DecInv]
      by_cases e0 : x = 0xE0
      · have e0' : x.toNat = 0xE0 := congrArg UInt8.toNat e0
        rw [ite_eq_left e0,
          ite_eq_right
            (by
              rw [e0]; decide)]
        simp only [UInt8.reduceToNat, true_and, and_true]
        omega
      · by_cases ed : x = 0xED
        · have ed' : x.toNat = 0xED := congrArg UInt8.toNat ed
          rw [ite_eq_right e0, ite_eq_left ed]
          simp only [UInt8.reduceToNat, true_and, and_true]
          omega
        · have e0' : x.toNat ≠ 0xE0 := fun e => e0 (UInt8.toNat_inj.mp e)
          have ed' : x.toNat ≠ 0xED := fun e => ed (UInt8.toNat_inj.mp e)
          rw [ite_eq_right e0, ite_eq_right ed]
          simp only [UInt8.reduceToNat, true_and, and_true]
          omega
    · have h4 : x.toNat < 0xF5 := by omega
      have hl :
        Ref.Decoding.lead x =
          ([],
            ⟨3, x.toNat - 0xF0, if x = 0xF0 then 0x90 else 0x80,
              if x = 0xF4 then 0x8F else 0xBF⟩) := by
        unfold Ref.Decoding.lead
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right h3, ite_eq_left h4]
      have hx' : UInt8.ofNat (0xF0 + (x.toNat - 0xF0)) = x := by
        rw [show 0xF0 + (x.toNat - 0xF0) = x.toNat by omega]
        exact UInt8.ofNat_toNat
      have h := step_lead4 (m := x.toNat - 0xF0) hg hu (by omega)
      rw [hx'] at h
      rw [hl]
      refine ⟨rfl, h, ?_⟩
      simp only [DecInv]
      by_cases f0 : x = 0xF0
      · have f0' : x.toNat = 0xF0 := congrArg UInt8.toNat f0
        rw [ite_eq_left f0,
          ite_eq_right
            (by
              rw [f0]; decide)]
        simp only [UInt8.reduceToNat, true_and, and_true]
        omega
      · by_cases f4 : x = 0xF4
        · have f4' : x.toNat = 0xF4 := congrArg UInt8.toNat f4
          rw [ite_eq_right f0, ite_eq_left f4]
          simp only [UInt8.reduceToNat, true_and, and_true]
          omega
        · have f0' : x.toNat ≠ 0xF0 := fun e => f0 (UInt8.toNat_inj.mp e)
          have f4' : x.toNat ≠ 0xF4 := fun e => f4 (UInt8.toNat_inj.mp e)
          rw [ite_eq_right f0, ite_eq_right f4]
          simp only [UInt8.reduceToNat, true_and, and_true]
          omega

/-- A byte that continues a character with more to come: the emulator folds its six bits in as
the decoder does, which then holds what Table 3-7 lets follow. -/
theorem cont_more {Q : Vt} (hg : Q.pstate = .ground) {d : Ref.Decoding} (hd : DecInv d)
    (h2 : 2 ≤ d.need) {x : UInt8} (hlo : d.lo ≤ x) (hhi : x ≤ d.hi) :
    Vt.step
          { Q with
            u8need := d.need, u8acc := d.acc }
          x =
        { Q with
          u8need := d.need - 1, u8acc := d.acc * 64 + (x.toNat - 0x80) } ∧
      DecInv ⟨d.need - 1, d.acc * 64 + (x.toNat - 0x80), 0x80, 0xBF⟩ := by
  have hl := UInt8.le_iff_toNat_le.mp hlo
  have hh := UInt8.le_iff_toNat_le.mp hhi
  unfold DecInv at hd
  have hx' : UInt8.ofNat (0x80 + (x.toNat - 0x80)) = x := by
    rw [show 0x80 + (x.toNat - 0x80) = x.toNat by omega]
    exact UInt8.ofNat_toNat
  constructor
  · have h :=
      step_cont_more (v :=
        { Q with
          u8need := d.need, u8acc := d.acc })
        (k := d.need - 2) (acc := d.acc) (m := x.toNat - 0x80) (by rw [← hg])
        (by
          show d.need = d.need - 2 + 2; omega)
        rfl (by omega) (by omega) (by omega)
    rw [hx'] at h
    rw [h]
    show
      ({ Q with
            u8need := d.need - 2 + 1, u8acc := d.acc * 64 + (x.toNat - 0x80) } :
          Vt) =
        _
    rw [show d.need - 2 + 1 = d.need - 1 by omega]
  · simp only [DecInv, UInt8.reduceToNat, true_and, and_true]
    rcases hd with h | h | h | h | h | h | h | h
    · exact absurd h2 (by omega)
    · exact absurd h2 (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

/-- A byte that ends a character: the emulator reads the character as its UTF-8 encoding feeds,
and is then between characters. -/
theorem cont_last {Q : Vt} (hg : Q.pstate = .ground) (hu : Q.u8need = 0) (ha : Q.u8acc = 0)
    {d : Ref.Decoding} (hd : DecInv d) (h1 : d.need = 1) {x : UInt8} (hlo : d.lo ≤ x)
    (hhi : x ≤ d.hi) :
    ∃ R : Vt,
      R.pstate = .ground ∧
        R.u8need = 0 ∧
        R.u8acc = 0 ∧
        Vt.step
            { Q with
              u8need := d.need, u8acc := d.acc }
            x =
          R ∧
        Q.feed (String.utf8EncodeChar (Char.ofNat (d.acc * 64 + (x.toNat - 0x80)))) = R := by
  have hl := UInt8.le_iff_toNat_le.mp hlo
  have hh := UInt8.le_iff_toNat_le.mp hhi
  unfold DecInv at hd
  have hx : 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF := by omega
  have hacc : 2 ≤ d.acc ∧ d.acc ≤ 0x43FF ∧ ¬(0x360 ≤ d.acc ∧ d.acc < 0x380) := by omega
  have hx' : UInt8.ofNat (0x80 + (x.toNat - 0x80)) = x := by
    rw [show 0x80 + (x.toNat - 0x80) = x.toNat by omega]
    exact UInt8.ofNat_toNat
  have hn : (Char.ofNat (d.acc * 64 + (x.toNat - 0x80))).toNat = d.acc * 64 + (x.toNat - 0x80) :=
    toNat_ofNat_valid (by omega)
  rw [h1]
  by_cases hc1 : d.acc = 2 ∧ x.toNat - 0x80 < 0x20
  · have hstep :=
      Controls.step_c1_char (W :=
        { Q with
          u8need := 1, u8acc := d.acc })
        (m := x.toNat - 0x80) (by rw [← hg]) rfl hc1.1 hc1.2
    rw [hx'] at hstep
    refine ⟨{ Q with last := none }, hg, hu, ha, ?_, ?_⟩
    · rw [hstep]
      exact quiet_last hu ha 1 d.acc none
    · rw [hc1.1] at hstep
      rw [← utf8_eq_utf8EncodeChar]
      unfold utf8
      dsimp only
      rw [hn,
        show min (d.acc * 64 + (x.toNat - 0x80)) 0x10FFFF = d.acc * 64 + (x.toNat - 0x80) by omega,
        ite_eq_right (by omega), ite_eq_left (by omega),
        show (d.acc * 64 + (x.toNat - 0x80)) / 64 = 2 by omega,
        show (d.acc * 64 + (x.toNat - 0x80)) % 64 = x.toNat - 0x80 by omega, hx', feed2,
        step_lead2 hg hu ⟨by omega, by omega⟩, hstep]
      exact quiet_last hu ha 1 2 none
  · have hstep :=
      step_cont_last (v :=
        { Q with
          u8need := 1, u8acc := d.acc })
        (acc := d.acc) (m := x.toNat - 0x80) (by rw [← hg]) rfl rfl (by omega) (by omega) hc1
    rw [hx', reset_u8 hu ha 1 d.acc] at hstep
    have hp : Printable (Char.ofNat (d.acc * 64 + (x.toNat - 0x80))) := by
      unfold Printable
      rw [hn]
      omega
    have hpr := acceptChar_toNat Q (c := Char.ofNat (d.acc * 64 + (x.toNat - 0x80))) hp.2.2
    rw [hn] at hpr
    obtain ⟨p1, p2, p3⟩ := print_quiet (Char.ofNat (d.acc * 64 + (x.toNat - 0x80))) hg hu ha
    refine ⟨Q.print (Char.ofNat (d.acc * 64 + (x.toNat - 0x80))), p1, p2, p3, ?_, ?_⟩
    · rw [hstep, hpr]
    · rw [← utf8_eq_utf8EncodeChar]
      exact utf8_feed _ hp hg hu ha

/-- From between characters, a run of bytes from 0x80 and the ASCII byte after it feed as the
characters the reference decoder reads them as, each encoded in UTF-8, and that byte. -/
theorem decode_feed {b : UInt8} (hb : b.toNat < 0x80) :
    ∀ (xs : List UInt8) (Q : Vt) (d : Ref.Decoding),
      Q.pstate = .ground →
        Q.u8need = 0 →
        Q.u8acc = 0 →
        DecInv d →
        (∀ x ∈ xs, 0x80 ≤ x) →
        Vt.feed
            { Q with
              u8need := d.need, u8acc := d.acc }
            (xs ++ [b]) =
          Q.feed ((d.decode xs).flatMap String.utf8EncodeChar ++ [b]) := by
  intro xs
  induction xs with
  | nil =>
    intro Q d hg hu ha hd _
    by_cases hn : d.need = 0
    · have hacc : d.acc = 0 := by
        unfold DecInv at hd
        omega
      have hdec : d.decode [] = [] := by simp [Ref.Decoding.decode, hn]
      rw [hdec, hn, hacc, quiet_eq hu ha]
      rfl
    · have hdec : d.decode [] = ['\uFFFD'] := by simp [Ref.Decoding.decode, hn]
      rw [hdec, List.nil_append, feed1, step_abort hg hu ha hn (fits_low _ hb)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [Vt.feed_append, replacement_feed hg hu ha, feed1]
  | cons x xs ih =>
    intro Q d hg hu ha hd hx
    have hx0 : 0x80 ≤ x := hx x (by simp)
    have hxs : ∀ y ∈ xs, 0x80 ≤ y := fun y hy => hx y (by simp [hy])
    rw [List.cons_append, feed_cons, Ref.Decoding.decode]
    by_cases hc : d.need ≠ 0 ∧ d.lo ≤ x ∧ x ≤ d.hi
    · rw [ite_eq_left hc]
      by_cases h1 : d.need = 1
      · obtain ⟨R, hRg, hRu, hRa, hstep, henc⟩ := cont_last hg hu ha hd h1 hc.2.1 hc.2.2
        rw [ite_eq_left h1, hstep, List.flatMap_cons, List.append_assoc, Vt.feed_append Q, henc]
        have h := ih R Ref.Decoding.idle hRg hRu hRa (Or.inl ⟨rfl, rfl⟩) hxs
        rw [show
            ({ R with
                  u8need := Ref.Decoding.idle.need, u8acc := Ref.Decoding.idle.acc } :
                Vt) =
              R
            from quiet_eq hRu hRa] at h
        exact h
      · obtain ⟨hstep, hd'⟩ := cont_more hg hd (by omega) hc.2.1 hc.2.2
        rw [ite_eq_right h1, hstep]
        exact ih Q _ hg hu ha hd' hxs
    · rw [ite_eq_right hc]
      obtain ⟨Q1, h1g, h1u, h1a, h1feed, h1step⟩ :
        ∃ Q1 : Vt,
          Q1.pstate = .ground ∧
            Q1.u8need = 0 ∧
            Q1.u8acc = 0 ∧
            Q.feed ((if d.need = 0 then [] else ['\uFFFD']).flatMap String.utf8EncodeChar) = Q1 ∧
            Vt.step
                { Q with
                  u8need := d.need, u8acc := d.acc }
                x =
              Q1.step x :=
        by
        by_cases hn : d.need = 0
        · have hacc : d.acc = 0 := by
            unfold DecInv at hd
            omega
          refine
            ⟨Q, hg, hu, ha, by
              rw [ite_eq_left hn]; rfl, ?_⟩
          rw [hn, hacc, quiet_eq hu ha]
        · have hf :
            Vt.fits
                { Q with
                  u8need := d.need, u8acc := d.acc }
                x =
              false := by
            cases h :
              Vt.fits
                { Q with
                  u8need := d.need, u8acc := d.acc }
                x with
            | false => rfl
            | true => exact absurd ⟨hn, fits_bounds hd hn h⟩ hc
          obtain ⟨p1, p2, p3⟩ := print_quiet '\uFFFD' hg hu ha
          refine ⟨Q.print '\uFFFD', p1, p2, p3, ?_, step_abort hg hu ha hn hf⟩
          rw [ite_eq_right hn]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact replacement_feed hg hu ha
      obtain ⟨R, hRg, hRu, hRa, hRfeed, hRstep, hRd⟩ := lead_step h1g h1u h1a hx0
      rw [h1step, hRstep]
      simp only [List.flatMap_append, List.append_assoc]
      rw [Vt.feed_append Q, h1feed, Vt.feed_append Q1, hRfeed]
      exact ih R _ hRg hRu hRa hRd hxs

/-- **Between characters, a run of bytes from 0x80 reads as the characters it decodes to**, each
encoded in UTF-8, once an ASCII byte follows. -/
theorem feed_decodes (v : Vt) (bytes : List UInt8) (b : UInt8) (hv : LiveReachableVt v)
    (between : v.atBoundary = true) (high : ∀ x ∈ bytes, 0x80 ≤ x) (ascii : b < 0x80) :
    v.feed (bytes ++ [b]) = v.feed ((Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have ha : v.u8acc = 0 := u8Ok_of_liveReachable hv hu
  have h :=
    decode_feed (UInt8.lt_iff_toNat_lt.mp ascii) bytes v Ref.Decoding.idle hg hu ha
      (Or.inl ⟨rfl, rfl⟩) high
  rw [show
      ({ v with
            u8need := Ref.Decoding.idle.need, u8acc := Ref.Decoding.idle.acc } :
          Vt) =
        v
      from quiet_eq hu ha] at h
  exact h

end Terminal.Vt.Decode
