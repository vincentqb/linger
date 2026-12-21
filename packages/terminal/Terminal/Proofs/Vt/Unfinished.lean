module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Parser
import all Terminal.Proofs.Parser
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Shows

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # Output that acts on nothing yet

`Vt.Unfinished` (`packages/terminal/Terminal/CoreSpec.lean`) names the output that opens a
sequence or a character and completes nothing. Fed between sequences, each of its bytes moves
only the parser and the UTF-8 decoder, so `quiesce` returns the terminal it started from
(`quiesce_unfinished`). -/

namespace Terminal.Vt

open Terminal.Render

/-- Bytes each of which moves only the parser state, run from a state of a set the run keeps,
move only the parser state. -/
theorem feed_pstate_run {v : Vt} (S : PState → Prop) (B : UInt8 → Prop)
    (hstep :
      ∀ p b, S p → B b → ∃ p', S p' ∧ Vt.step { v with pstate := p } b = { v with pstate := p' }) :
    ∀ (bs : List UInt8) (p : PState),
      S p →
        (∀ b ∈ bs, B b) → ∃ p', S p' ∧ Vt.feed { v with pstate := p } bs = { v with pstate := p' }
  | [], p, hp, _ => ⟨p, hp, rfl⟩
  | b :: bs, p, hp, hb => by
    obtain ⟨p1, hp1, he⟩ := hstep p b hp (hb b (by simp))
    obtain ⟨p2, hp2, hrest⟩ := feed_pstate_run S B hstep bs p1 hp1 (fun c hc => hb c (by simp [hc]))
    exact ⟨p2, hp2, by rw [feed_cons, he, hrest]⟩

/-- After ESC, intermediate bytes only move the parser through `escInter`. -/
theorem esc_inter_run {v : Vt} (hu : v.u8need = 0) (inter : List UInt8)
    (hi : ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) :
    ∃ p, Vt.feed { v with pstate := .esc } inter = { v with pstate := p } := by
  have hstep :
    ∀ p b,
      (p = .esc ∨ ∃ i, p = .escInter i) →
        (0x20 ≤ b ∧ b ≤ 0x2F) →
        ∃ p',
          (p' = .esc ∨ ∃ i, p' = .escInter i) ∧
            Vt.step { v with pstate := p } b = { v with pstate := p' } := by
    intro p b hp hb
    have l : 32 ≤ b.toNat := UInt8.le_iff_toNat_le.mp hb.1
    have r : b.toNat ≤ 47 := UInt8.le_iff_toNat_le.mp hb.2
    rcases hp with rfl | ⟨i, rfl⟩
    · refine ⟨.escInter b, .inr ⟨b, rfl⟩, ?_⟩
      rw [step_of_esc_quiet (v := { v with pstate := .esc }) b rfl hu,
        stepEsc_intermediate _ b hb.1 hb.2]
      exact settle_of_ps _ (by simp)
    · refine ⟨.escInter 0, .inr ⟨0, rfl⟩, ?_⟩
      rw [step_of_escInter_quiet (v := { v with pstate := .escInter i }) b rfl hu]
      obtain ⟨hf, hcancel, hhigh⟩ :=
        plain_byte (b := b)
          (by
            simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega)
          (by
            rintro rfl; exact absurd hb.1 (by decide))
          (by
            rintro rfl; exact absurd hb.1 (by decide))
      have h :
        Vt.stepEscInter { v with pstate := .escInter i } i b =
          { v with pstate := .escInter 0 } := by
        unfold Vt.stepEscInter
        dsimp only
        rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le,
          UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.reduceToNat]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h]
      exact settle_of_ps _ (by simp)
  obtain ⟨p, -, h⟩ := feed_pstate_run _ _ hstep inter .esc (.inl rfl) hi
  exact ⟨p, h⟩

/-- Inside CSI, a parameter, separator, marker or intermediate byte only moves the collector. -/
theorem csi_body_step (v : Vt) (s : CsiState) {b : UInt8} (hb : 0x20 ≤ b ∧ b ≤ 0x3F) :
    ∃ s', v.stepCsi s b = { v with pstate := .csi s' } := by
  have l : 32 ≤ b.toNat := UInt8.le_iff_toNat_le.mp hb.1
  have r : b.toNat ≤ 63 := UInt8.le_iff_toNat_le.mp hb.2
  obtain ⟨hf, hcancel, hhigh⟩ :=
    plain_byte (b := b)
      (by
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega)
      (by
        rintro rfl; exact absurd hb.1 (by decide))
      (by
        rintro rfl; exact absurd hb.1 (by decide))
  unfold Vt.stepCsi
  dsimp only
  rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
  repeat' split
  all_goals
    first
    | exact ⟨_, rfl⟩
    | ( exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le,
          UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, UInt8.reduceToNat,
          bne_iff_ne, ne_eq] at *
        omega)

/-- After `ESC [`, body bytes only move the collector. -/
theorem csi_body_run {v : Vt} (hu : v.u8need = 0) (body : List UInt8)
    (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) :
    ∃ p, Vt.feed { v with pstate := .csi {} } body = { v with pstate := p } := by
  have hstep :
    ∀ p b,
      (∃ s, p = .csi s) →
        (0x20 ≤ b ∧ b ≤ 0x3F) →
        ∃ p', (∃ s, p' = .csi s) ∧ Vt.step { v with pstate := p } b = { v with pstate := p' } := by
    rintro p b ⟨s, rfl⟩ hb
    obtain ⟨s', hs'⟩ := csi_body_step { v with pstate := .csi s } s hb
    exact
      ⟨.csi s', ⟨s', rfl⟩, by
        rw [step_of_csi_quiet (v := { v with pstate := .csi s }) b rfl hu, hs']
        exact settle_of_ps _ (by simp)⟩
  obtain ⟨p, -, h⟩ := feed_pstate_run _ _ hstep body (.csi {}) ⟨{}, rfl⟩ hbody
  exact ⟨p, h⟩

/-- Inside a DCS, SOS, PM or APC string, a byte other than ESC, CAN and SUB, and other than BEL
but in SOS, only keeps it open. -/
theorem str_data_run {v : Vt} (hu : v.u8need = 0) (sos : Bool) (data : List UInt8)
    (hd : ∀ b ∈ data, b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (sos = true ∨ b ≠ 0x07)) :
    Vt.feed { v with pstate := .str sos false } data = { v with pstate := .str sos false } := by
  have hstep :
    ∀ p b,
      p = .str sos false →
        (b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (sos = true ∨ b ≠ 0x07)) →
        ∃ p', p' = .str sos false ∧ Vt.step { v with pstate := p } b = { v with pstate := p' } := by
    rintro p b rfl ⟨hesc, hcan, hsub, hbel⟩
    refine ⟨.str sos false, rfl, ?_⟩
    rw [step_of_str (v := { v with pstate := .str sos false }) b rfl,
      abortUtf8_of_uz (v := { v with pstate := .str sos false }) b hu]
    have hrings : ¬(b == 0x07 && !sos) = true := by
      rcases hbel with rfl | hne
      · simp
      · simp [hne]
    have h :
      Vt.stepStr { v with pstate := .str sos false } sos false b =
        { v with pstate := .str sos false } := by
      unfold Vt.stepStr
      rw [ite_eq_right (by simp [hcan, hsub]), ite_eq_right (by simp),
        ite_eq_right (by simpa using hesc), ite_eq_right hrings]
    rw [h]
    exact settle_of_ps _ (by simp)
  obtain ⟨p, rfl, h⟩ := feed_pstate_run _ _ hstep data (.str sos false) rfl hd
  exact h

/-- A proper prefix of a character's UTF-8 encoding, fed between sequences, only arms the
decoder. -/
theorem feed_utf8_take {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (c : Char) (n : Nat)
    (h0 : 0 < n) (hn : n < (utf8 c).length) :
    ∃ k a,
      v.feed ((utf8 c).take n) =
        { v with
          u8need := k, u8acc := a } := by
  have hle := char_le c
  have hsur := char_not_surrogate c
  have hm : min c.toNat 0x10FFFF = c.toNat := by omega
  have e2 : c.toNat / 64 / 64 = c.toNat / 4096 := by simp [Nat.div_div_eq_div_mul]
  have e1 : c.toNat / 4096 / 64 = c.toNat / 262144 := by simp [Nat.div_div_eq_div_mul]
  unfold utf8 at hn ⊢
  dsimp only at hn ⊢
  rw [hm] at hn ⊢
  by_cases h1 : c.toNat < 0x80
  · rw [ite_eq_left h1] at hn
    simp at hn
    omega
  rw [ite_eq_right h1] at hn ⊢
  by_cases h2 : c.toNat < 0x800
  · rw [ite_eq_left h2] at hn ⊢
    simp only [List.length_cons, List.length_nil] at hn
    obtain rfl : n = 1 := by omega
    exact
      ⟨1, c.toNat / 64, by
        rw [show ∀ (x y : UInt8), [x, y].take 1 = [x] from fun _ _ => rfl, feed1,
          step_lead2 hg hu (by omega)]⟩
  rw [ite_eq_right h2] at hn ⊢
  by_cases h3 : c.toNat < 0x10000
  · rw [ite_eq_left h3] at hn ⊢
    simp only [List.length_cons, List.length_nil] at hn
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact
        ⟨2, c.toNat / 4096, by
          rw [show ∀ (x y z : UInt8), [x, y, z].take 1 = [x] from fun _ _ _ => rfl, feed1,
            step_lead3 hg hu (by omega)]⟩
    · exact
        ⟨1, c.toNat / 4096 * 64 + c.toNat / 64 % 64, by
          rw [show ∀ (x y z : UInt8), [x, y, z].take 2 = [x, y] from fun _ _ _ => rfl, feed2,
            step_lead3 hg hu (by omega),
            step_cont_more (k := 0) (acc := c.toNat / 4096) (m := c.toNat / 64 % 64) (by rw [← hg])
              rfl rfl (by omega) (by omega)]⟩
  rw [ite_eq_right h3] at hn ⊢
  simp only [List.length_cons, List.length_nil] at hn
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · exact
      ⟨3, c.toNat / 262144, by
        rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 1 = [x] from fun _ _ _ _ => rfl, feed1,
          step_lead4 hg hu (by omega)]⟩
  · exact
      ⟨2, c.toNat / 262144 * 64 + c.toNat / 4096 % 64, by
        rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 2 = [x, y] from fun _ _ _ _ => rfl, feed2,
          step_lead4 hg hu (by omega),
          step_cont_more (k := 1) (acc := c.toNat / 262144) (m := c.toNat / 4096 % 64)
            (by rw [← hg]) rfl rfl (by omega) (by omega)]⟩
  · exact
      ⟨1, (c.toNat / 262144 * 64 + c.toNat / 4096 % 64) * 64 + c.toNat / 64 % 64, by
        rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 3 = [x, y, z] from fun _ _ _ _ => rfl,
          feed3, step_lead4 hg hu (by omega),
          step_cont_more (k := 1) (acc := c.toNat / 262144) (m := c.toNat / 4096 % 64)
            (by rw [← hg]) rfl rfl (by omega) (by omega),
          step_cont_more (k := 0) (acc := c.toNat / 262144 * 64 + c.toNat / 4096 % 64) (m :=
            c.toNat / 64 % 64) (by rw [← hg]) rfl rfl (by omega) (by omega)]⟩

/-- Output that acts on nothing yet, fed between sequences, moves only the parser state and the
UTF-8 decoder. -/
theorem feed_unfinished {v : Vt} (hb : v.atBoundary = true) {pre : List UInt8}
    (h : Unfinished pre) :
    ∃ p k a,
      v.feed pre =
        { v with
          pstate := p, u8need := k, u8acc := a } := by
  have hv : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at hb
    simpa using hb
  obtain ⟨hg, hu⟩ := hv
  rcases h with ⟨inter, rfl, hi⟩ | ⟨body, rfl, hbody⟩ | ⟨payload, st, rfl, hp, hst⟩ |
    ⟨intro, data, st, rfl, hintro, hd, hst⟩ | ⟨c, n, h0, hn, rfl⟩
  · rw [feed_cons, esc_step_eq hg hu]
    obtain ⟨p, hp⟩ := esc_inter_run hu inter hi
    exact ⟨p, v.u8need, v.u8acc, hp⟩
  · rw [feed_cons, feed_cons, csi_open_feed hg hu]
    obtain ⟨p, hp⟩ := csi_body_run hu body hbody
    exact ⟨p, v.u8need, v.u8acc, hp⟩
  · have hopen : Vt.stepEsc { v with pstate := .esc } 0x5D = { v with pstate := .osc #[] false } :=
      rfl
    rw [feed_cons, feed_cons, esc_step_eq hg hu,
      step_of_esc_quiet (v := { v with pstate := .esc }) 0x5D rfl hu, hopen,
      settle_of_ps (w := { v with pstate := .osc #[] false }) _ (by simp), feed_append]
    obtain ⟨acc, hacc⟩ :=
      osc_accum_run payload (v := { v with pstate := .osc #[] false }) (acc := #[]) rfl hu
        (fun b hb => ⟨(hp b hb).2.1, (hp b hb).1, (hp b hb).2.2.1, (hp b hb).2.2.2⟩)
    have hrun :
      Vt.feed { v with pstate := .osc #[] false } payload = { v with pstate := .osc acc false } :=
      hacc
    rw [hrun]
    rcases hst with rfl | rfl
    · exact ⟨.osc acc false, v.u8need, v.u8acc, rfl⟩
    · refine ⟨.osc acc true, v.u8need, v.u8acc, ?_⟩
      rw [feed1, step_of_osc_quiet (v := { v with pstate := .osc acc false }) 0x1B rfl hu]
      unfold Vt.stepOsc
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)]
      exact settle_of_ps _ (by simp)
  · have hopen :
      Vt.stepEsc { v with pstate := .esc } intro =
        { v with pstate := .str (intro == 0x58) false } := by
      rcases hintro with rfl | rfl | rfl | rfl <;> rfl
    rw [feed_cons, feed_cons, esc_step_eq hg hu,
      step_of_esc_quiet (v := { v with pstate := .esc }) intro rfl hu, hopen,
      settle_of_ps (w := { v with pstate := .str (intro == 0x58) false }) _ (by simp), feed_append,
      str_data_run hu (intro == 0x58) data
        (fun b hb => ⟨(hd b hb).1, (hd b hb).2.1, (hd b hb).2.2.1, by simpa using (hd b hb).2.2.2⟩)]
    rcases hst with rfl | rfl
    · exact ⟨.str (intro == 0x58) false, v.u8need, v.u8acc, rfl⟩
    · refine ⟨.str (intro == 0x58) true, v.u8need, v.u8acc, ?_⟩
      rw [feed1, step_of_str (v := { v with pstate := .str (intro == 0x58) false }) 0x1B rfl,
        abortUtf8_of_uz (v := { v with pstate := .str (intro == 0x58) false }) _ hu]
      unfold Vt.stepStr
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      exact settle_of_ps _ (by simp)
  · rw [← utf8_eq_utf8EncodeChar] at hn ⊢
    obtain ⟨k, a, he⟩ := feed_utf8_take hg hu c n h0 hn
    exact ⟨v.pstate, k, a, he⟩

/-- **Quiesce forgets only what output that acts on nothing yet armed.** Fed to a live terminal
between sequences, such output moves only the parser and the decoder, which `quiesce` resets to
the boundary the terminal started at. -/
theorem quiesce_unfinished {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    {pre : List UInt8} (h : Unfinished pre) : (v.feed pre).quiesce = v := by
  obtain ⟨p, k, a, he⟩ := feed_unfinished hb h
  rw [he]
  exact quiesce_of_atBoundary (u8Ok_of_liveReachable hv) hb

/-- A resize reads neither the parser state nor the UTF-8 decoder, and keeps both. -/
theorem resize_parser (v : Vt) (p : PState) (k a cols rows : Nat) :
    Vt.resize
        { v with
          pstate := p, u8need := k, u8acc := a }
        cols rows =
      { v.resize cols rows with
        pstate := p, u8need := k, u8acc := a } := by
  unfold Vt.resize
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- A resize keeps a terminal's parser. -/
theorem of_resize (v : Vt) (cols rows : Nat) : Parser.of (v.resize cols rows) = Parser.of v := by
  unfold Vt.resize
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- **Output that acts on nothing yet commutes with a resize.** Fed between sequences, such output
moves only the parser and the decoder, which a resize keeps and does not read. -/
theorem resize_unfinished {v : Vt} (hb : v.atBoundary = true) {pre : List UInt8}
    (h : Unfinished pre) (cols rows : Nat) :
    (v.feed pre).resize cols rows = (v.resize cols rows).feed pre := by
  have hb' : (v.resize cols rows).atBoundary = true :=
    (Parser.atBoundary_of _).symm.trans
      ((congrArg Parser.atBoundary (of_resize v cols rows)).trans hb)
  obtain ⟨p, k, a, he⟩ := feed_unfinished hb h
  obtain ⟨p', k', a', he'⟩ := feed_unfinished hb' h
  have hof : Parser.of (v.feed pre) = Parser.of ((v.resize cols rows).feed pre) := by
    rw [Parser.of_feed, Parser.of_feed, of_resize]
  rw [he, he'] at hof
  simp only [Parser.of, ParserRec.mk.injEq] at hof
  obtain ⟨rfl, rfl, rfl, -⟩ := hof
  rw [he, he', resize_parser]

end Terminal.Vt
