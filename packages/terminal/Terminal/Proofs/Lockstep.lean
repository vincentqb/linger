module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Mediation

/-! # The scanner keeps step with the terminal

The mediator's scanner reads the terminal's output as the terminal's parser reads it: each state of
the scanner goes with the parser states the terminal can be in when the scanner is in it
(`Abreast`), each byte keeps them so (`Abreast.step`), and so does every chunk the mediator feeds
both (`Abreast.feed`) and a resize, which keeps the parser (`Abreast.resize`). A terminal between
sequences and characters goes with ground (`abreast_boundary`), and with ground alone
(`ground_of_abreast`): a scanner abreast of such a terminal holds no sequence, so the mediator ends
every sequence where the terminal does (`scan_in_step`). -/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-- Closes a goal about bytes by reading them, and the bytes the hypotheses bound, as numbers. -/
local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ESC, BEL, STFinal, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true,
              Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not, Bool.not_eq_true, not_and,
              not_or] at *) <;>
        omega))

/-! ## The states that go together -/

/-- The parser state a state of the scanner goes with: ground with ground; ESC with ESC; an escape
sequence's intermediate bytes, a control sequence, an OSC and a string with that sequence or
string, its ESC with an ESC within it, and SOS with SOS; and a held C1 byte with none. -/
abbrev PsIn : Scan → PState → Prop
  | .ground, p | .lead _, p => p = .ground
  | .esc, p => p = .esc
  | .escInter _, p | .escDrop _, p => ∃ i, p = .escInter i
  | .csi _, p | .csiLong, p | .csiDrop _, p => ∃ s, p = .csi s
  | .osc _ e, p | .oscHeld _ _ _ e, p | .oscPass e, p | .oscDrop e _, p => ∃ acc, p = .osc acc e
  | .dcsHead _, p | .apcIntro, p => p = .str false false
  | .dcs _ _ e, p | .strPass e _, p => p = .str false e
  | .strDrop sos e _ _, p => p = .str sos e
  | .c1 _, _ => False

/-- **The scanner is abreast of the terminal** when its state goes with the terminal's parser
state and the character its decoder holds: ground with ground, whatever character the decoder
holds; a UTF-8 character's bytes with ground and a character held; a held C1 byte with one the
terminal holds within the sequence the scanner holds it in; and any other state with the parser
state `PsIn` gives it, no character held. -/
abbrev AbreastAt : Scan → PState → Nat → Prop
  | .ground, p, _ => p = .ground
  | .lead _, p, n => p = .ground ∧ n ≠ 0
  | .c1 inner, p, n => (∃ q, p = .c1 q ∧ inner.folds = true ∧ PsIn inner q) ∧ n = 0
  | s, p, n => PsIn s p ∧ n = 0

/-- The scanner's state `s` is abreast of the terminal `v`. -/
abbrev Abreast (s : Scan) (v : Vt) : Prop := AbreastAt s v.pstate v.u8need

/-- A terminal between sequences and characters goes with ground, -/
theorem abreast_boundary {v : Vt} (h : v.atBoundary = true) : Abreast .ground v := by
  unfold Vt.atBoundary at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- …and with ground alone. -/
theorem ground_of_abreast {s : Scan} {v : Vt} (h : Abreast s v) (hq : v.atBoundary = true) :
    s = .ground := by
  unfold Vt.atBoundary at hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨hp, hn⟩ := hq
  revert h
  unfold Abreast
  rw [hp, hn]
  cases s <;> simp [AbreastAt, PsIn]

/-- A state abreast of a terminal outside ground has it hold no character. -/
theorem uz_of_abreast {s : Scan} {v : Vt} (h : Abreast s v) (hn : v.pstate ≠ .ground) :
    v.u8need = 0 := by
  cases s with
  | ground => exact absurd h hn
  | lead _ => exact absurd h.1 hn
  | c1 _ => exact h.2
  | _ => exact h.2

/-- A state abreast of a terminal depends only on its parser and its decoder's count. -/
theorem abreast_congr {s : Scan} {v w : Vt} (hp : w.pstate = v.pstate) (hn : w.u8need = v.u8need)
    (h : Abreast s v) : Abreast s w := by
  unfold Abreast
  rw [hp, hn]
  exact h

/-- A state the terminal folds within names no held C1 byte, -/
theorem folds_ne_c1 {s : Scan} (hs : s.folds = true) (r : Scan) : s ≠ .c1 r := by
  rintro rfl
  simp [Scan.folds] at hs

/-- …and is abreast of a terminal exactly in the parser state `PsIn` gives it, no character
held, -/
theorem psIn_of {s : Scan} {v : Vt} (hs : s.folds = true) (h : Abreast s v) :
    PsIn s v.pstate ∧ v.u8need = 0 := by
  cases s <;>
    first
    | exact h
    | (simp [Scan.folds] at hs)

/-- …so that each such parser state is abreast of it, -/
theorem abreast_of_psIn {s : Scan} {v : Vt} (hs : s.folds = true) (hp : PsIn s v.pstate)
    (hn : v.u8need = 0) : Abreast s v := by
  cases s <;>
    first
    | exact ⟨hp, hn⟩
    | (simp [Scan.folds] at hs)

/-- …the terminal holds no C1 byte in it, -/
theorem psIn_ne_c1 {s : Scan} {p : PState} (h : PsIn s p) (r : PState) : p ≠ .c1 r := by
  rintro rfl
  cases s <;> simp [PsIn] at h

/-- …and reads the byte after it folded, or holds an escape sequence's intermediate bytes. -/
theorem folding_of {s : Scan} {v : Vt} (hs : s.folds = true) (h : Abreast s v) :
    Conform.Folding v ∨ (∃ i, v.pstate = .escInter i) ∧ v.u8need = 0 := by
  obtain ⟨hp, hn⟩ := psIn_of hs h
  cases s with
  | esc => exact .inl ⟨hn, .inl hp⟩
  | escInter _
  | escDrop _ => exact .inr ⟨hp, hn⟩
  | csi _
  | csiLong
  | csiDrop _ => exact .inl ⟨hn, .inr (.inr (.inr hp))⟩
  | osc _ e
  | oscHeld _ _ _ e
  | oscPass e
  | oscDrop e _ =>
    cases e
    · simp [Scan.folds] at hs
    · exact .inl ⟨hn, .inr (.inl hp)⟩
  | dcs _ _ e
  | strPass e _ =>
    cases e
    · simp [Scan.folds] at hs
    · exact .inl ⟨hn, .inr (.inr (.inl ⟨false, hp⟩))⟩
  | strDrop sos e _ _ =>
    cases e
    · simp [Scan.folds] at hs
    · exact .inl ⟨hn, .inr (.inr (.inl ⟨sos, hp⟩))⟩
  | _ => simp [Scan.folds] at hs

/-! ## The terminal, a byte at a time -/

/-- Settling a step leaves the parser as the step's arm left it, -/
theorem ps_settle (p : Bool) (w : Vt) : (Vt.settle p w).pstate = w.pstate := rfl

/-- …and the decoder. -/
theorem un_settle (p : Bool) (w : Vt) : (Vt.settle p w).u8need = w.u8need := rfl

/-- From ground, a byte but ESC leaves the parser in ground, -/
theorem ground_ps {u : Vt} {c : UInt8} (hg : u.pstate = .ground) (he : c.toNat ≠ 0x1B) :
    (u.step c).pstate = .ground := by
  rw [step_of_ground c hg, ps_settle, ps_stepGround _ c (ne_of_toNat 0x1B he), ps_abortUtf8, hg]

/-- …ESC begins an escape, -/
theorem ground_esc {u : Vt} (hg : u.pstate = .ground) : Abreast .esc (u.step 0x1B) := by
  refine ⟨?_, uz_step_esc u⟩
  rw [step_of_ground _ hg]
  rfl

/-- …a byte continues the character the decoder holds only from 80 to BF, -/
theorem fits_lt {v : Vt} {c : UInt8} (h : v.fits c = true) : 0x80 ≤ c.toNat ∧ c.toNat < 0xC0 := by
  unfold Vt.fits at h
  repeat' split at h
  all_goals u8

/-- …a byte that leads a UTF-8 character leaves the decoder holding one, -/
theorem ground_lead {u : Vt} {c : UInt8} (hg : u.pstate = .ground) (h1 : 0xC2 ≤ c.toNat)
    (h2 : c.toNat < 0xF5) : (u.step c).u8need ≠ 0 := by
  have hf : u.fits c = false := by
    cases e : u.fits c
    · rfl
    · have := fits_lt e
      omega
  have ha : (u.abortUtf8 c).u8need = 0 := by
    by_cases hn : u.u8need = 0
    · rw [abortUtf8_of_uz c hn]
      exact hn
    · unfold Vt.abortUtf8
      rw [hf,
        ite_eq_left
          (by
            simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]; omega)]
      exact un_print _ _
  rw [step_of_ground c hg, un_settle]
  generalize u.abortUtf8 c = w at ha
  unfold Vt.stepGround
  repeat' split
  all_goals
    first
    | (exfalso; u8)
    | simp

/-- …and a byte that continues a character with more than one byte to come leaves it holding
one. -/
theorem lead_more {u : Vt} {c : UInt8} (hg : u.pstate = .ground) (hf : u.fits c = true)
    (h0 : u.u8need ≠ 0) (h1 : u.u8need ≠ 1) : (u.step c).u8need ≠ 0 := by
  have hc := fits_lt hf
  have ha : u.abortUtf8 c = u := by
    unfold Vt.abortUtf8
    rw [hf, ite_eq_right (by simp)]
  rw [step_of_ground c hg, un_settle, ha]
  unfold Vt.stepGround
  dsimp only
  repeat' split
  all_goals
    first
    | (exfalso; u8)
    | (simp; omega)

/-- After ESC, a byte below 80 but CAN and SUB leaves the terminal abreast of the scanner's
escape. -/
theorem esc_lock {u : Vt} {c : UInt8} (hg : u.pstate = .esc) (hu : u.u8need = 0)
    (hc : c.toNat < 0x80) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    Abreast (escStep c).scan (u.stepEsc c) := by
  have hz := uz_stepEsc c hu
  unfold escStep
  split
  · next h =>
      obtain rfl := eq_of_beq h
      exact ⟨⟨{}, rfl⟩, hz⟩
  split
  · next h =>
      obtain rfl := eq_of_beq h
      exact ⟨⟨#[], rfl⟩, hz⟩
  split
  · next h =>
      obtain rfl := eq_of_beq h
      exact ⟨rfl, hz⟩
  split
  · next h =>
      obtain rfl := eq_of_beq h
      exact ⟨rfl, hz⟩
  split
  · next h =>
      rcases Bool.or_eq_true_iff.mp h with h | h <;>
        · obtain rfl := eq_of_beq h
          exact ⟨rfl, hz⟩
  split
  · exact ⟨(ps_stepEsc_low u (by u8)).trans hg, hz⟩
  split
  · exact ⟨(ps_stepEsc_low u (by u8)).trans hg, hz⟩
  split
  · next h => exact ⟨⟨c, by rw [stepEsc_intermediate u c (by u8) h]⟩, hz⟩
  split
  · next h =>
      obtain rfl := eq_of_beq h
      rfl
  · by_cases h63 : c.toNat = 0x63
    · rw [eq_of_toNat 0x63 h63]
      rfl
    · exact
        (Conform.esc_rest u c hu (by u8) (by u8) (by u8) (by u8) (by u8) (by u8) (by u8) (by u8)
            (by u8)).2.1

/-- After an escape sequence's intermediate byte, a byte below 80 but CAN and SUB ends it at a
final byte, begins an escape at ESC and keeps it open otherwise. -/
theorem inter_next {u : Vt} {i c : UInt8} (hg : u.pstate = .escInter i) (hu : u.u8need = 0)
    (hc : c.toNat < 0x80) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    (u.step c).u8need = 0 ∧
      (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x7E → (u.step c).pstate = .ground) ∧
      (c.toNat = 0x1B → (u.step c).pstate = .esc) ∧
      (¬(0x30 ≤ c.toNat ∧ c.toNat ≤ 0x7E) →
        c.toNat ≠ 0x1B → ∃ j, (u.step c).pstate = .escInter j) := by
  have hf : fold c = c := fold_low (by omega)
  refine
    ⟨uz_step_off
        (by
          rw [hg]; nofun)
        (fun _ => by
          rw [hg]; nofun)
        hu,
      fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · exact
      inter_final hg hu
        (by
          rw [hf]; exact h.1)
        (by
          rw [hf]; exact h.2)
  · rw [eq_of_toNat 0x1B h, step_of_escInter_quiet _ hg hu]
    rfl
  · exact
      (inter_stay hg hu (by omega) (by omega)
          (by
            rw [hf]; exact h)
          h').1

/-- Within a control sequence, a byte below 80 but CAN and SUB ends it at a final byte, begins an
escape at ESC and keeps it open otherwise. -/
theorem csi_next {u : Vt} {s : CsiState} {c : UInt8} (hg : u.pstate = .csi s) (hu : u.u8need = 0)
    (hc : c.toNat < 0x80) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    (u.step c).u8need = 0 ∧
      (0x40 ≤ c.toNat ∧ c.toNat ≤ 0x7E → (u.step c).pstate = .ground) ∧
      (c.toNat = 0x1B → (u.step c).pstate = .esc) ∧
      (¬(0x40 ≤ c.toNat ∧ c.toNat ≤ 0x7E) → c.toNat ≠ 0x1B → ∃ t, (u.step c).pstate = .csi t) := by
  have hf : fold c = c := fold_low (by omega)
  refine
    ⟨uz_step_off
        (by
          rw [hg]; nofun)
        (fun _ => by
          rw [hg]; nofun)
        hu,
      fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · exact
      csi_final hg hu
        (by
          rw [hf]; exact h.1)
        (by
          rw [hf]; exact h.2)
  · rw [eq_of_toNat 0x1B h, step_of_csi_quiet _ hg hu]
    rfl
  · have hi : CsiInv true s.params.size s := ⟨nofun, fun _ => rfl⟩
    have key {a : Bool} {n : Nat} (ht : RepTracks (.csi a n) (u.step c)) :
      ∃ t, (u.step c).pstate = .csi t := ⟨ht.1.choose, ht.1.choose_spec.1⟩
    have h1 : (fold c).toNat = c.toNat := by rw [hf]
    by_cases hd : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39
    · exact key (csi_digit hg hu hi (by omega) (by omega))
    by_cases hs : c.toNat = 0x3A ∨ c.toNat = 0x3B
    · exact key (csi_sep hg hu hi (by omega))
    by_cases hm : 0x3C ≤ c.toNat ∧ c.toNat ≤ 0x3F ∨ 0x20 ≤ c.toNat ∧ c.toNat ≤ 0x2F
    · exact key (csi_mark hg hu hi (by omega))
    · exact key (csi_ctl hg hu hi (by omega))

/-- Within an OSC, after its ESC, a byte below 80 but CAN and SUB ends it at `\` and BEL, keeps
the ESC pending at a control or DEL, and otherwise begins an escape, as after ESC. -/
theorem osc_esc_next {u : Vt} {acc : Array UInt8} {c : UInt8} (hg : u.pstate = .osc acc true)
    (hu : u.u8need = 0) (hc : c.toNat < 0x80) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    (u.step c).u8need = 0 ∧
      (c.toNat = 0x5C ∨ c.toNat = 0x07 → (u.step c).pstate = .ground) ∧
      (c.toNat < 0x20 ∧ c.toNat ≠ 0x07 ∨ c.toNat = 0x7F → (u.step c).pstate = .osc acc true) ∧
      (0x20 ≤ c.toNat →
        c.toNat ≤ 0x7E →
        c.toNat ≠ 0x5C → u.step c = Vt.settle false (Vt.stepEsc { u with pstate := .esc } c)) := by
  have ht : RepTracks .esc u := ⟨.inr (.inl ⟨acc, hg⟩), hu⟩
  have hkb : ¬((c == 0x18 || c == 0x1A) = true) := by u8
  refine
    ⟨uz_step_off
        (by
          rw [hg]; nofun)
        (fun _ => by
          rw [hg]; nofun)
        hu,
      fun h => ?_, fun h => ?_, fun h1 h2 h3 => step_esc_like ht h1 h2 h3⟩
  · rcases h with h | h
    · rw [eq_of_toNat 0x5C h]
      exact esc_like_st ht
    · rw [eq_of_toNat 0x07 h]
      exact osc_bel hg hu
  · rw [step_of_osc_quiet c hg hu, ps_settle, Conform.stepOsc_esc u acc hkb, fold_low (by omega)]
    exact (ps_oscEscape_low u acc (by omega) (by omega)).trans hg

/-- Within an OSC, outside its ESC, a byte but CAN and SUB ends it at BEL and otherwise keeps it
open, with its ESC when the byte is one. -/
theorem osc_open_next {u : Vt} {acc : Array UInt8} {c : UInt8} (hg : u.pstate = .osc acc false)
    (hu : u.u8need = 0) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    (u.step c).u8need = 0 ∧
      (c.toNat = 0x07 → (u.step c).pstate = .ground) ∧
      (c.toNat ≠ 0x07 → ∃ a, (u.step c).pstate = .osc a (c == ESC)) := by
  refine
    ⟨uz_step_off
        (by
          rw [hg]; nofun)
        (fun _ => by
          rw [hg]; nofun)
        hu,
      fun h => by
      rw [eq_of_toNat 0x07 h]; exact osc_bel hg hu, fun h => ?_⟩
  rw [step_of_osc_quiet c hg hu, ps_settle]
  unfold Vt.stepOsc
  rw [ite_eq_right (by u8), ite_eq_right Bool.false_ne_true, ite_eq_right (by u8)]
  by_cases he : c.toNat = 0x1B
  · rw [ite_eq_left (by u8)]
    exact ⟨acc, by rw [show (c == ESC) = true by u8]⟩
  · rw [ite_eq_right (by u8)]
    split
    · exact ⟨acc, by rw [show (c == ESC) = false by u8]⟩
    · exact ⟨acc.push c, by rw [show (c == ESC) = false by u8]⟩

/-- Within a string, after its ESC, a byte below 80 but CAN and SUB ends it at `\`, keeps the ESC
pending at a control or DEL, and otherwise begins an escape, as after ESC. -/
theorem str_esc_next {u : Vt} {sos : Bool} {c : UInt8} (hg : u.pstate = .str sos true)
    (hu : u.u8need = 0) (hc : c.toNat < 0x80) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    (u.step c).u8need = 0 ∧
      (c.toNat = 0x5C → (u.step c).pstate = .ground) ∧
      (c.toNat < 0x20 ∨ c.toNat = 0x7F → (u.step c).pstate = .str sos true) ∧
      (0x20 ≤ c.toNat →
        c.toNat ≤ 0x7E →
        c.toNat ≠ 0x5C → u.step c = Vt.settle false (Vt.stepEsc { u with pstate := .esc } c)) := by
  have ht : RepTracks .esc u := ⟨.inr (.inr ⟨sos, hg⟩), hu⟩
  have hkb : ¬((c == 0x18 || c == 0x1A) = true) := by u8
  refine
    ⟨uz_step_off
        (by
          rw [hg]; nofun)
        (fun _ => by
          rw [hg]; nofun)
        hu,
      fun h => ?_, fun h => ?_, fun h1 h2 h3 => step_esc_like ht h1 h2 h3⟩
  · rw [eq_of_toNat 0x5C h]
    exact esc_like_st ht
  · rw [step_of_str c hg, abortUtf8_of_uz c hu, ps_settle, Conform.stepStr_esc u sos hkb,
      fold_low (by omega)]
    exact (ps_strEscape_low u sos (by omega)).trans hg

/-- Within a string, outside its ESC, a byte but CAN and SUB keeps it open, with its ESC when the
byte is one. -/
theorem str_open_next {u : Vt} {sos : Bool} {c : UInt8} (hg : u.pstate = .str sos false)
    (hu : u.u8need = 0) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    (u.step c).u8need = 0 ∧
      (c.toNat = 0x1B → (u.step c).pstate = .str sos true) ∧
      (c.toNat ≠ 0x1B → (u.step c).pstate = .str sos false) := by
  refine
    ⟨uz_step_off
        (by
          rw [hg]; nofun)
        (fun _ => by
          rw [hg]; nofun)
        hu,
      ?_⟩
  rw [step_of_str c hg, abortUtf8_of_uz c hu, ps_settle]
  unfold Vt.stepStr
  rw [ite_eq_right (by u8), ite_eq_right Bool.false_ne_true]
  refine ⟨fun h => by rw [ite_eq_left (by u8)], fun h => ?_⟩
  rw [ite_eq_right (by u8)]
  split
  · exact (ps_ctl u c).trans hg
  · rfl

/-- A held C1 byte meets a byte from 21 to 7F as the sequence it was in does, -/
theorem held_at {u : Vt} {q : PState} {b : UInt8} (hq : u.pstate = .c1 q) (hc : ∀ p, q ≠ .c1 p)
    (hb : 0x21 ≤ b ∧ b ≤ 0x7F) : u.step b = Vt.step { u with pstate := q } b := by
  rw [← held_in ({ u with pstate := q } : Vt) hc hb]
  exact congrArg (Vt.step · b) (with_ps hq).symm

/-- …and any other byte in ground. -/
theorem held_at_out {u : Vt} {q : PState} {b : UInt8} (hq : u.pstate = .c1 q)
    (hb : ¬(0x21 ≤ b ∧ b ≤ 0x7F)) : u.step b = Vt.step { u with pstate := .ground } b := by
  rw [← held_out ({ u with pstate := q } : Vt) hb]
  exact congrArg (Vt.step · b) (with_ps hq).symm

/-- CAN and SUB leave the terminal in ground from any state abreast of the scanner. -/
theorem cancel_ground {s : Scan} {u : Vt} {b : UInt8} (h : Abreast s u)
    (hk : b.toNat = 0x18 ∨ b.toNat = 0x1A) : (u.step b).pstate = .ground := by
  by_cases hg : u.pstate = .ground
  · exact ground_ps hg (by omega)
  by_cases hc : ∃ q, u.pstate = .c1 q
  · obtain ⟨q, hq⟩ := hc
    rw [held_at_out hq (by u8)]
    exact ground_ps rfl (by omega)
  · simp only [not_exists] at hc
    exact ends_cancel hg hc (uz_of_abreast h hg) hk

/-- A terminal that folds reads a byte as it folds, as one does after an intermediate byte. -/
theorem step_folded {u : Vt} (hv : Conform.Folding u ∨ (∃ i, u.pstate = .escInter i) ∧ u.u8need = 0)
    (b : UInt8) : u.step b = u.step (fold b) := by
  rcases hv with hv | ⟨⟨i, hg⟩, hu⟩
  · exact step_fold hv b
  · exact step_fold_inter hg hu b

/-! ## The scanner, a byte at a time -/

/-- From ground, whatever character the terminal's decoder holds, the scanner's ground step
keeps it abreast. -/
theorem ground_low {u : Vt} {c : UInt8} {idle : Bool} (hg : u.pstate = .ground) :
    Abreast (groundStep idle c).scan (u.step c) := by
  unfold groundStep
  split
  · next h =>
      obtain rfl := eq_of_beq h
      exact ground_esc hg
  split
  · exact ground_ps hg (by u8)
  split
  · exact ⟨ground_ps hg (by u8), ground_lead hg (by u8) (by u8)⟩
  split
  · exact ground_ps hg (by u8)
  · exact ground_ps hg (by u8)

/-- A DCS's final byte leaves the scanner in a state that goes with the string it begins. -/
theorem head_end {v : Vt} {rev : List UInt8} {f : UInt8} (hp : v.pstate = .str false false)
    (hn : v.u8need = 0) : Abreast (dcsHeadEnd rev f).scan v := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals exact ⟨hp, hn⟩

/-- A byte a DCS's head reads, neither CAN nor SUB, keeps the scanner abreast of the terminal, -/
theorem Abreast.low_dcsHead {rev : Bytes} {u x y : Vt} {c : UInt8} (h : Abreast (.dcsHead rev) u)
    (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    Abreast ((Scan.dcsHead rev).stepLow x y c).scan (u.step c) := by
  obtain ⟨hg, hu⟩ := h
  obtain ⟨hz, hesc, hopen⟩ := str_open_next hg hu hk
  simp only [Scan.stepLow]
  split
  · exact head_end (hopen (by u8)) hz
  split
  · split
    · exact ⟨hopen (by u8), hz⟩
    · exact ⟨hopen (by u8), hz⟩
  split
  · exact ⟨hesc (by u8), hz⟩
  split
  · exact ⟨hopen (by u8), hz⟩
  · exact ⟨hopen (by u8), hz⟩

/-- …as does one an XTGETTCAP or DECRQSS request reads, -/
theorem Abreast.low_dcs {kind : UInt8} {payloadRev : Bytes} {e : Bool} {u x y : Vt} {c : UInt8}
    (h : Abreast (.dcs kind payloadRev e) u) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A)
    (hf : (Scan.dcs kind payloadRev e).folds = true → c.toNat < 0x80) :
    Abreast ((Scan.dcs kind payloadRev e).stepLow x y c).scan (u.step c) := by
  obtain ⟨hg, hu⟩ := h
  cases e with
  | true =>
    have hc := hf rfl
    obtain ⟨hz, hend, hkeep, hlike⟩ := str_esc_next hg hu hc hk
    simp only [Scan.stepLow, ↓reduceIte]
    split
    · exact hend (by u8)
    split
    · exact ⟨hkeep (by u8), hz⟩
    split
    · exact ⟨hkeep (by u8), hz⟩
    · rw [hlike (by u8) (by u8) (by u8)]
      exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
  | false =>
    obtain ⟨hz, hesc, hopen⟩ := str_open_next hg hu hk
    simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
    split
    · split
      · exact ⟨hesc (by u8), hz⟩
      · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hopen (by u8), hz⟩
    split
    · exact ⟨hopen (by u8), hz⟩
    · exact ⟨hopen (by u8), hz⟩

/-- …one after `ESC _`, -/
theorem Abreast.low_apcIntro {u x y : Vt} {c : UInt8} (h : Abreast .apcIntro u)
    (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A) :
    Abreast (Scan.apcIntro.stepLow x y c).scan (u.step c) := by
  obtain ⟨hg, hu⟩ := h
  obtain ⟨hz, hesc, hopen⟩ := str_open_next hg hu hk
  simp only [Scan.stepLow]
  split
  · exact ⟨hopen (by u8), hz⟩
  split
  · exact ⟨hesc (by u8), hz⟩
  split
  · exact ⟨hopen (by u8), hz⟩
  · exact ⟨hopen (by u8), hz⟩

/-- …one within a string clients are shown, -/
theorem Abreast.low_strPass {e rang : Bool} {u x y : Vt} {c : UInt8}
    (h : Abreast (.strPass e rang) u) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A)
    (hf : (Scan.strPass e rang).folds = true → c.toNat < 0x80) :
    Abreast ((Scan.strPass e rang).stepLow x y c).scan (u.step c) := by
  obtain ⟨hg, hu⟩ := h
  cases e with
  | true =>
    have hc := hf rfl
    obtain ⟨hz, hend, hkeep, hlike⟩ := str_esc_next hg hu hc hk
    simp only [Scan.stepLow, ↓reduceIte]
    split
    · exact hend (by u8)
    split
    · exact ⟨hkeep (by u8), hz⟩
    split
    · exact ⟨hkeep (by u8), hz⟩
    split
    · exact ⟨hkeep (by u8), hz⟩
    · rw [hlike (by u8) (by u8) (by u8)]
      exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
  | false =>
    obtain ⟨hz, hesc, hopen⟩ := str_open_next hg hu hk
    simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hopen (by u8), hz⟩
    · exact ⟨hopen (by u8), hz⟩

/-- …and one within a string withheld until ST. -/
theorem Abreast.low_strDrop {sos e cancels rang : Bool} {u x y : Vt} {c : UInt8}
    (h : Abreast (.strDrop sos e cancels rang) u) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A)
    (hf : (Scan.strDrop sos e cancels rang).folds = true → c.toNat < 0x80) :
    Abreast ((Scan.strDrop sos e cancels rang).stepLow x y c).scan (u.step c) := by
  obtain ⟨hg, hu⟩ := h
  cases e with
  | true =>
    have hc := hf rfl
    obtain ⟨hz, hend, hkeep, hlike⟩ := str_esc_next hg hu hc hk
    simp only [Scan.stepLow, ↓reduceIte]
    split
    · exact hend (by u8)
    split
    · split
      · exact ⟨hkeep (by u8), hz⟩
      · exact ⟨hkeep (by u8), hz⟩
    split
    · exact ⟨hkeep (by u8), hz⟩
    split
    · exact ⟨hkeep (by u8), hz⟩
    · rw [hlike (by u8) (by u8) (by u8)]
      exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
  | false =>
    obtain ⟨hz, hesc, hopen⟩ := str_open_next hg hu hk
    simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · split
      · exact ⟨hopen (by u8), hz⟩
      · exact ⟨hopen (by u8), hz⟩
    · exact ⟨hopen (by u8), hz⟩

/-- **A byte a state reads keeps the scanner abreast of the terminal**: one it reads as it came,
or folded within a sequence, neither CAN nor SUB, nor from 80 where the terminal folds, with `x`
the terminal whose decoder the scanner reads, holding the character `u` holds. -/
theorem Abreast.low {s : Scan} {u x y : Vt} {c : UInt8} (h : Abreast s u) (hn : ∀ r, s ≠ .c1 r)
    (hx : x.u8need = u.u8need) (hx' : x.u8acc = u.u8acc) (hk : c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A)
    (hf : s.folds = true → c.toNat < 0x80) : Abreast (s.stepLow x y c).scan (u.step c) := by
  cases s with
  | ground => exact ground_low h
  | lead rev =>
    obtain ⟨hg, h0⟩ := h
    have hfit : x.fits c = u.fits c := by
      unfold Vt.fits
      rw [hx, hx']
    simp only [Scan.stepLow]
    split
    · exact ground_low hg
    · next
        h1 =>
        have hft : u.fits c = true := by
          rw [← hfit]
          revert h1
          cases x.fits c <;> simp
        have hc := fits_lt hft
        split
        · exact ground_ps hg (by omega)
        · next h2 =>
            split
            · exact
                ⟨ground_ps hg (by omega),
                  lead_more hg hft h0
                    (by
                      rw [← hx]; simpa using h2)⟩
            · exact ground_ps hg (by omega)
  | esc =>
    obtain ⟨hg, hu⟩ := h
    simp only [Scan.stepLow]
    rw [step_of_esc_quiet c hg hu]
    exact esc_lock hg hu (hf rfl) hk
  | escInter i =>
    obtain ⟨⟨j, hg⟩, hu⟩ := h
    obtain ⟨hz, hfin, hesc, hstay⟩ := inter_next hg hu (hf rfl) hk
    simp only [Scan.stepLow]
    split
    · exact hfin (by u8)
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    · exact ⟨hstay (by u8) (by u8), hz⟩
  | escDrop cancels =>
    obtain ⟨⟨j, hg⟩, hu⟩ := h
    obtain ⟨hz, hfin, hesc, hstay⟩ := inter_next hg hu (hf rfl) hk
    simp only [Scan.stepLow]
    split
    · exact hfin (by u8)
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    · exact ⟨hstay (by u8) (by u8), hz⟩
  | csi rev =>
    obtain ⟨⟨t, hg⟩, hu⟩ := h
    obtain ⟨hz, hfin, hesc, hstay⟩ := csi_next hg hu (hf rfl) hk
    simp only [Scan.stepLow]
    split
    · rw [csiEnd_scan]
      exact hfin (by u8)
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    · exact ⟨hstay (by u8) (by u8), hz⟩
  | csiLong =>
    obtain ⟨⟨t, hg⟩, hu⟩ := h
    obtain ⟨hz, hfin, hesc, hstay⟩ := csi_next hg hu (hf rfl) hk
    simp only [Scan.stepLow]
    split
    · rw [csiLongEnd_scan]
      exact hfin (by u8)
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    · exact ⟨hstay (by u8) (by u8), hz⟩
  | csiDrop cancels =>
    obtain ⟨⟨t, hg⟩, hu⟩ := h
    obtain ⟨hz, hfin, hesc, hstay⟩ := csi_next hg hu (hf rfl) hk
    simp only [Scan.stepLow]
    split
    · exact hfin (by u8)
    split
    · exact ⟨hesc (by u8), hz⟩
    split
    · exact ⟨hstay (by u8) (by u8), hz⟩
    · exact ⟨hstay (by u8) (by u8), hz⟩
  | osc rev e =>
    obtain ⟨⟨acc, hg⟩, hu⟩ := h
    cases e with
    | true =>
      have hc := hf rfl
      obtain ⟨hz, hend, hkeep, hlike⟩ := osc_esc_next hg hu hc hk
      simp only [Scan.stepLow, ↓reduceIte]
      split
      · rw [oscEnd_scan]
        exact hend (by u8)
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      · rw [hlike (by u8) (by u8) (by u8)]
        exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
    | false =>
      obtain ⟨hz, hbel, hopen⟩ := osc_open_next hg hu hk
      simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
      split
      · rw [oscEnd_scan]
        exact hbel (by u8)
      · obtain ⟨a, ha⟩ := hopen (by u8)
        split
        · exact ⟨⟨a, ha⟩, hz⟩
        split
        · exact ⟨⟨a, ha⟩, hz⟩
        · exact ⟨⟨a, ha⟩, hz⟩
  | oscHeld kind rev count e =>
    obtain ⟨⟨acc, hg⟩, hu⟩ := h
    cases e with
    | true =>
      have hc := hf rfl
      obtain ⟨hz, hend, hkeep, hlike⟩ := osc_esc_next hg hu hc hk
      simp only [Scan.stepLow, ↓reduceIte]
      split
      · rw [oscEnd_scan]
        exact hend (by u8)
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      · rw [hlike (by u8) (by u8) (by u8)]
        exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
    | false =>
      obtain ⟨hz, hbel, hopen⟩ := osc_open_next hg hu hk
      simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
      split
      · rw [oscEnd_scan]
        exact hbel (by u8)
      · obtain ⟨a, ha⟩ := hopen (by u8)
        split
        · split
          · split
            · next he => exact ⟨⟨a, by rw [ha, he]⟩, hz⟩
            · next he => exact ⟨⟨a, by rw [ha, show (c == ESC) = false by simpa using he]⟩, hz⟩
          · exact ⟨⟨a, ha⟩, hz⟩
        · split
          · split
            · next he => exact ⟨⟨a, by rw [ha, he]⟩, hz⟩
            · next he => exact ⟨⟨a, by rw [ha, show (c == ESC) = false by simpa using he]⟩, hz⟩
          · exact ⟨⟨a, ha⟩, hz⟩
  | oscPass e =>
    obtain ⟨⟨acc, hg⟩, hu⟩ := h
    cases e with
    | true =>
      have hc := hf rfl
      obtain ⟨hz, hend, hkeep, hlike⟩ := osc_esc_next hg hu hc hk
      simp only [Scan.stepLow, ↓reduceIte]
      split
      · exact hend (by u8)
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      · rw [hlike (by u8) (by u8) (by u8)]
        exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
    | false =>
      obtain ⟨hz, hbel, hopen⟩ := osc_open_next hg hu hk
      simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
      split
      · exact hbel (by u8)
      · obtain ⟨a, ha⟩ := hopen (by u8)
        split
        · next he => exact ⟨⟨a, by rw [ha, he]⟩, hz⟩
        · next he => exact ⟨⟨a, by rw [ha, show (c == ESC) = false by simpa using he]⟩, hz⟩
  | oscDrop e cancels =>
    obtain ⟨⟨acc, hg⟩, hu⟩ := h
    cases e with
    | true =>
      have hc := hf rfl
      obtain ⟨hz, hend, hkeep, hlike⟩ := osc_esc_next hg hu hc hk
      simp only [Scan.stepLow, ↓reduceIte]
      split
      · exact hend (by u8)
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      split
      · exact ⟨⟨acc, hkeep (by u8)⟩, hz⟩
      · rw [hlike (by u8) (by u8) (by u8)]
        exact esc_lock (u := { u with pstate := .esc }) rfl hu hc hk
    | false =>
      obtain ⟨hz, hbel, hopen⟩ := osc_open_next hg hu hk
      simp only [Scan.stepLow, ↓reduceIte, Bool.false_eq_true]
      split
      · exact hbel (by u8)
      · obtain ⟨a, ha⟩ := hopen (by u8)
        split
        · next he => exact ⟨⟨a, by rw [ha, he]⟩, hz⟩
        · next he => exact ⟨⟨a, by rw [ha, show (c == ESC) = false by simpa using he]⟩, hz⟩
  | dcsHead => exact Abreast.low_dcsHead h hk
  | dcs => exact Abreast.low_dcs h hk hf
  | apcIntro => exact Abreast.low_apcIntro h hk
  | strPass => exact Abreast.low_strPass h hk hf
  | strDrop => exact Abreast.low_strDrop h hk hf
  | c1 r => exact absurd rfl (hn r)

/-- **Each byte keeps the scanner abreast of the terminal**, `u` before it and `y` after it. -/
theorem Abreast.step {s : Scan} {u y : Vt} {b : UInt8} (h : Abreast s u) :
    Abreast (s.step u y b).scan (u.step b) := by
  unfold Scan.step
  split
  · exact cancel_ground h (by u8)
  · next hk =>
      have hk' : b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A := by u8
      split
      · next r =>
          obtain ⟨⟨q, hq, hfo, hin⟩, hu⟩ := h
          split
          · next hb =>
              rw [held_at hq (psIn_ne_c1 hin) (by simpa using hb)]
              exact
                Abreast.low (u := { u with pstate := q }) (abreast_of_psIn hfo hin hu)
                  (folds_ne_c1 hfo) rfl rfl hk' fun _ => by u8
          · next hb =>
              rw [held_at_out hq (by simpa using hb)]
              exact ground_low rfl
      · next hs =>
          split
          · next hfo =>
              have hv := folding_of hfo h
              split
              · next h80 =>
                  split
                  · next
                      hA0 =>
                      have hb : 0x80 ≤ b.toNat ∧ b.toNat < 0xA0 := by
                        rw [fold_low (by u8)] at h80
                        u8
                      rw [step_c1 hv hb]
                      obtain ⟨hp, hz⟩ := psIn_of hfo h
                      exact ⟨⟨_, rfl, hfo, hp⟩, hz⟩
                  · next
                      hA0 =>
                      have hff : b.toNat = 0xFF := by
                        have := fold_cases b
                        have := toNat_lt_256 b
                        u8
                      rw [eq_of_toNat 0xFF hff]
                      exact ends_ff hv
              · next h80 =>
                  rw [step_folded hv b]
                  have := fold_cases b
                  exact Abreast.low h hs rfl rfl (by u8) fun _ => by u8
          · next hfo => exact Abreast.low h hs rfl rfl hk' fun e => absurd e hfo

/-- **Every chunk the mediator feeds keeps the scanner abreast of the terminal.** -/
theorem Abreast.feed {s : Scan} {v : Vt} (h : Abreast s v) (bytes : Bytes) :
    Abreast (feed v s bytes).scan (v.feed bytes) := by
  induction bytes generalizing v s with
  | nil => exact h
  | cons b bs ih =>
    rw [scan_feed_cons]
    exact ih (Abreast.step h)

/-- **The mediator ends every sequence where the terminal does**: fed from between sequences and
characters to between sequences and characters again, its scanner is at ground. -/
theorem scan_in_step (v : Vt) (bytes : Bytes) (between : v.atBoundary = true)
    (ended : (v.feed bytes).atBoundary = true) : (feed v .ground bytes).scan = .ground :=
  ground_of_abreast (Abreast.feed (abreast_boundary between) bytes) ended

/-- **A resize keeps the scanner abreast of the terminal**: it keeps the parser and the
decoder. -/
theorem Abreast.resize {s : Scan} {v : Vt} (h : Abreast s v) (cols rows : Nat) :
    Abreast s (v.resize cols rows) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := Vt.resize_with v cols rows
  exact abreast_congr (by rw [hw]) (by rw [hw]) h

end Terminal.Mediation
