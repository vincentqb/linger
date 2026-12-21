module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Unfinished
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Repeat
public import Terminal.CoreSpec

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The controls a terminal reads inside sequences and strings

CAN and SUB end any sequence or string that output still has open (`feed_cancels`). Within a
sequence a byte from A0 to FE reads as the byte 0x80 below it (`high_folded`), a C1 byte waits for
the byte after it (`c1_inside`), a control executes and keeps what a control executed before the
sequence would keep (`controls_kept`), and within a string an ESC before a byte that is no ST ends
it as that byte's escape sequence begins (`escape_ends`), a control after it executes as one before
the string would (`string_controls`), and BEL after an OSC's ESC ends it as ST does
(`osc_escape_bell`). The mediator releases a CAN or a SUB with what it held (`cancel_released`), and
a string's ESC that begins an escape sequence as a cancelled string (`escape_released`). -/

namespace Terminal.Vt.Controls

open Terminal.Render

/-! ## Runs that move only the parser -/

/-- Bytes each of which moves only the parser state, the same way from any terminal with no
character pending, run from a state of a set the run keeps, move only the parser state, the same
way from any such terminal. -/
theorem feed_uniform_run (S : PState → Prop) (B : UInt8 → Prop)
    (hstep :
      ∀ p b,
        S p →
          B b →
          ∃ p',
            S p' ∧
              ∀ w : Vt, w.u8need = 0 → Vt.step { w with pstate := p } b = { w with pstate := p' }) :
    ∀ (bs : List UInt8) (p : PState),
      S p →
        (∀ b ∈ bs, B b) →
        ∃ p',
          S p' ∧
            ∀ w : Vt, w.u8need = 0 → Vt.feed { w with pstate := p } bs = { w with pstate := p' }
  | [], p, hp, _ => ⟨p, hp, fun _ _ => rfl⟩
  | b :: bs, p, hp, hb => by
    obtain ⟨p1, hp1, he⟩ := hstep p b hp (hb b (by simp))
    obtain ⟨p2, hp2, hrest⟩ :=
      feed_uniform_run S B hstep bs p1 hp1 (fun c hc => hb c (by simp [hc]))
    refine ⟨p2, hp2, fun w hw => ?_⟩
    rw [feed_cons, he w hw]
    exact hrest w hw

/-- After ESC, an intermediate byte begins the escape sequence's intermediate bytes. -/
theorem esc_inter_step (w : Vt) (hu : w.u8need = 0) {b : UInt8} (hb : 0x20 ≤ b ∧ b ≤ 0x2F) :
    Vt.step { w with pstate := .esc } b = { w with pstate := .escInter b } := by
  rw [step_of_esc_quiet (v := { w with pstate := .esc }) b rfl hu,
    stepEsc_intermediate _ b hb.1 hb.2]
  exact settle_of_ps _ (by simp)

/-- After an intermediate byte, another keeps the sequence open. -/
theorem inter_inter_step (w : Vt) (hu : w.u8need = 0) (i : UInt8) {b : UInt8}
    (hb : 0x20 ≤ b ∧ b ≤ 0x2F) :
    Vt.step { w with pstate := .escInter i } b = { w with pstate := .escInter 0 } := by
  have l : 32 ≤ b.toNat := UInt8.le_iff_toNat_le.mp hb.1
  have r : b.toNat ≤ 47 := UInt8.le_iff_toNat_le.mp hb.2
  rw [step_of_escInter_quiet (v := { w with pstate := .escInter i }) b rfl hu]
  obtain ⟨hf, hcancel, hhigh⟩ :=
    plain_byte (b := b)
      (by
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega)
      (by
        rintro rfl; exact absurd hb.1 (by decide))
      (by
        rintro rfl; exact absurd hb.1 (by decide))
  have h :
    Vt.stepEscInter { w with pstate := .escInter i } i b = { w with pstate := .escInter 0 } := by
    unfold Vt.stepEscInter
    dsimp only
    rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      ← UInt8.toNat_inj, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [h]
  exact settle_of_ps _ (by simp)

/-- After ESC, intermediate bytes leave ESC alone without one, and its intermediate bytes with
one, the same way from any terminal with no character pending. -/
theorem esc_inters_uniform (inters : List UInt8) (hi : ∀ i ∈ inters, 0x20 ≤ i ∧ i ≤ 0x2F) :
    ∃ p,
      (inters = [] ∧ p = .esc ∨ inters ≠ [] ∧ ∃ i, p = .escInter i) ∧
        ∀ w : Vt,
          w.u8need = 0 → Vt.feed { w with pstate := .esc } inters = { w with pstate := p } := by
  cases inters with
  | nil => exact ⟨.esc, .inl ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  | cons i
    rest =>
    obtain ⟨p, ⟨j, rfl⟩, h⟩ :=
      feed_uniform_run (fun p => ∃ j, p = .escInter j) (fun b => 0x20 ≤ b ∧ b ≤ 0x2F)
        (by
          rintro p b ⟨j, rfl⟩ hb
          exact ⟨_, ⟨0, rfl⟩, fun w hw => inter_inter_step w hw j hb⟩)
        rest (.escInter i) ⟨i, rfl⟩ (fun b hb => hi b (by simp [hb]))
    refine ⟨.escInter j, .inr ⟨by simp, j, rfl⟩, fun w hw => ?_⟩
    rw [feed_cons, esc_inter_step w hw (hi i (by simp))]
    exact h w hw

/-- Inside an OSC, a payload byte is collected, up to the cap. -/
theorem osc_payload_step (w : Vt) (hu : w.u8need = 0) (acc : Array UInt8) {b : UInt8}
    (h1 : b ≠ 0x1B) (h2 : b ≠ 0x07) (h3 : b ≠ 0x18) (h4 : b ≠ 0x1A) :
    Vt.step { w with pstate := .osc acc false } b =
      { w with pstate := .osc (if acc.size ≥ 2048 then acc else acc.push b) false } := by
  rw [step_of_osc_quiet (v := { w with pstate := .osc acc false }) b rfl hu]
  unfold Vt.stepOsc
  rw [ite_eq_right (by simp [h3, h4]), ite_eq_right (by simp), ite_eq_right (by simp [h2]),
    ite_eq_right (by simp [h1])]
  by_cases hs : acc.size ≥ 2048
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact settle_of_ps _ (by simp)
  · rw [ite_eq_right hs, ite_eq_right hs]
    exact settle_of_ps _ (by simp)

/-- An open OSC, fed between sequences, leaves the terminal inside it, the same way from any
terminal between sequences. -/
theorem open_osc_uniform {pre : List UInt8} (h : OpenOsc pre) :
    ∃ acc,
      ∀ w : Vt,
        w.pstate = .ground → w.u8need = 0 → w.feed pre = { w with pstate := .osc acc false } := by
  obtain ⟨payload, rfl, hp⟩ := h
  obtain ⟨p, ⟨acc, rfl⟩, hrun⟩ :=
    feed_uniform_run (fun p => ∃ a, p = .osc a false)
      (fun b => b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A)
      (by
        rintro p b ⟨a, rfl⟩ ⟨h7, h1b, h18, h1a⟩
        exact ⟨_, ⟨_, rfl⟩, fun w hw => osc_payload_step w hw a h1b h7 h18 h1a⟩)
      payload (.osc #[] false) ⟨#[], rfl⟩ hp
  refine ⟨acc, fun w hg hu => ?_⟩
  have hopen : Vt.stepEsc { w with pstate := .esc } 0x5D = { w with pstate := .osc #[] false } :=
    rfl
  rw [feed_cons, feed_cons, esc_step_eq hg hu,
    step_of_esc_quiet (v := { w with pstate := .esc }) 0x5D rfl hu, hopen,
    settle_of_ps (w := { w with pstate := .osc #[] false }) _ (by simp)]
  exact hrun w hu

/-- An open DCS, SOS, PM or APC string, fed between sequences, leaves the terminal inside it. -/
theorem open_str_uniform {intro : UInt8} {data : List UInt8}
    (hintro : intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F)
    (hd : ∀ b ∈ data, b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (intro = 0x58 ∨ b ≠ 0x07)) (w : Vt)
    (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (0x1B :: intro :: data) = { w with pstate := .str (intro == 0x58) false } := by
  have hopen :
    Vt.stepEsc { w with pstate := .esc } intro =
      { w with pstate := .str (intro == 0x58) false } := by
    rcases hintro with rfl | rfl | rfl | rfl <;> rfl
  rw [feed_cons, feed_cons, esc_step_eq hg hu,
    step_of_esc_quiet (v := { w with pstate := .esc }) intro rfl hu, hopen,
    settle_of_ps (w := { w with pstate := .str (intro == 0x58) false }) _ (by simp),
    str_data_run hu (intro == 0x58) data
      (fun b hb => ⟨(hd b hb).1, (hd b hb).2.1, (hd b hb).2.2.1, by simpa using (hd b hb).2.2.2⟩)]

/-- Inside an OSC, ESC is held as what may begin ST, -/
theorem osc_esc_step (w : Vt) (hu : w.u8need = 0) (acc : Array UInt8) :
    Vt.step { w with pstate := .osc acc false } 0x1B = { w with pstate := .osc acc true } := by
  rw [step_of_osc_quiet (v := { w with pstate := .osc acc false }) 0x1B rfl hu]
  unfold Vt.stepOsc
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide)]
  exact settle_of_ps _ (by simp)

/-- …and so it is inside a DCS, SOS, PM or APC string. -/
theorem str_esc_step (w : Vt) (hu : w.u8need = 0) (sos : Bool) :
    Vt.step { w with pstate := .str sos false } 0x1B = { w with pstate := .str sos true } := by
  rw [step_of_str (v := { w with pstate := .str sos false }) 0x1B rfl,
    abortUtf8_of_uz (v := { w with pstate := .str sos false }) _ hu]
  unfold Vt.stepStr
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  exact settle_of_ps _ (by simp)

/-- An open OSC or string and the ESC after it leave the terminal at that ESC, the same way from
any terminal between sequences. -/
theorem open_string_esc {pre : List UInt8} (h : OpenString pre) :
    ∃ q,
      ((∃ acc, q = .osc acc true ∧ OpenOsc pre) ∨ ∃ sos, q = .str sos true) ∧
        ∀ w : Vt,
          w.pstate = .ground → w.u8need = 0 → w.feed (pre ++ [0x1B]) = { w with pstate := q } := by
  rcases h with ho | ⟨intro, data, rfl, hintro, hd⟩
  · obtain ⟨acc, hacc⟩ := open_osc_uniform ho
    refine ⟨.osc acc true, .inl ⟨acc, rfl, ho⟩, fun w hg hu => ?_⟩
    rw [Vt.feed_append, hacc w hg hu, feed1, osc_esc_step w hu acc]
  · refine ⟨.str (intro == 0x58) true, .inr ⟨_, rfl⟩, fun w hg hu => ?_⟩
    rw [Vt.feed_append, open_str_uniform hintro hd w hg hu, feed1, str_esc_step w hu]

/-- After `ESC [`, parameter, private-marker and intermediate bytes only move the collector. -/
theorem csi_collect_run {v : Vt} (hu : v.u8need = 0) (body : List UInt8)
    (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) :
    ∃ s, Vt.feed { v with pstate := .csi {} } body = { v with pstate := .csi s } := by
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
  obtain ⟨p, ⟨s, rfl⟩, h⟩ := feed_pstate_run _ _ hstep body (.csi {}) ⟨{}, rfl⟩ hbody
  exact ⟨s, h⟩

/-- Between sequences, output after which the terminal folds the next byte leaves it in a
sequence or a string it folds in, or after an intermediate byte, holding no C1 byte. -/
theorem feed_opening {v : Vt} (hb : v.atBoundary = true) {pre : List UInt8} (h : Ref.Opening pre) :
    ∃ p,
      v.feed pre = { v with pstate := p } ∧
        (∀ q, p ≠ .c1 q) ∧
        (Conform.Folding { v with pstate := p } ∨ (∃ i, p = .escInter i) ∧ v.u8need = 0) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at hb
    simpa using hb
  rcases h with ⟨inter, rfl, hi⟩ | ⟨body, rfl, hbody⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨p, hp, hrun⟩ := esc_inters_uniform inter hi
    refine ⟨p, by rw [feed_cons, esc_step_eq hg hu, hrun v hu], ?_, ?_⟩
    · rcases hp with ⟨-, rfl⟩ | ⟨-, i, rfl⟩ <;> exact fun _ e => nomatch e
    · rcases hp with ⟨-, rfl⟩ | ⟨-, i, rfl⟩
      · exact .inl ⟨hu, .inl rfl⟩
      · exact .inr ⟨⟨i, rfl⟩, hu⟩
  · obtain ⟨s, hs⟩ := csi_collect_run hu body hbody
    exact
      ⟨.csi s, by rw [feed_cons, feed_cons, csi_open_feed hg hu, hs], (fun _ e => nomatch e),
        .inl ⟨hu, .inr (.inr (.inr ⟨s, rfl⟩))⟩⟩
  · obtain ⟨q, hq, he⟩ := open_string_esc hs
    refine ⟨q, he v hg hu, ?_, ?_⟩
    · rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩ <;> exact fun _ e => nomatch e
    · rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩
      · exact .inl ⟨hu, .inr (.inl ⟨acc, rfl⟩)⟩
      · exact .inl ⟨hu, .inr (.inr (.inl ⟨sos, rfl⟩))⟩

/-- An open OSC or string begins with ESC. -/
theorem open_string_head {pre : List UInt8} (h : OpenString pre) : ∃ rest, pre = 0x1B :: rest := by
  rcases h with ⟨payload, rfl, -⟩ | ⟨intro, data, rfl, -, -⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Between sequences, an unfinished sequence or string that begins with ESC leaves the terminal
inside it, with only the parser state moved, and holding no C1 byte. -/
theorem feed_escaped {v : Vt} (hb : v.atBoundary = true) {pre : List UInt8} (h : Unfinished pre)
    (he : pre.head? = some 0x1B) :
    ∃ p, v.feed pre = { v with pstate := p } ∧ p ≠ .ground ∧ ∀ q, p ≠ .c1 q := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at hb
    simpa using hb
  rcases h with ⟨inter, rfl, hi⟩ | ⟨body, rfl, hbody⟩ | ⟨payload, st, rfl, hp, hst⟩ |
    ⟨intro, data, st, rfl, hintro, hd, hst⟩ | ⟨c, n, h0, hn, rfl⟩
  · obtain ⟨p, hp, hrun⟩ := esc_inters_uniform inter hi
    refine ⟨p, by rw [feed_cons, esc_step_eq hg hu, hrun v hu], ?_, ?_⟩
    · rcases hp with ⟨-, rfl⟩ | ⟨-, i, rfl⟩ <;> exact fun e => nomatch e
    · rcases hp with ⟨-, rfl⟩ | ⟨-, i, rfl⟩ <;> exact fun _ e => nomatch e
  · obtain ⟨s, hs⟩ := csi_collect_run hu body hbody
    exact
      ⟨.csi s, by rw [feed_cons, feed_cons, csi_open_feed hg hu, hs], (fun e => nomatch e),
        (fun _ e => nomatch e)⟩
  · obtain ⟨acc, hacc⟩ := open_osc_uniform (pre := 0x1B :: 0x5D :: payload) ⟨payload, rfl, hp⟩
    rcases hst with rfl | rfl
    · exact
        ⟨.osc acc false, by rw [List.append_nil, hacc v hg hu], (fun e => nomatch e),
          (fun _ e => nomatch e)⟩
    · refine ⟨.osc acc true, ?_, (fun e => nomatch e), (fun _ e => nomatch e)⟩
      rw [show 0x1B :: 0x5D :: (payload ++ [0x1B]) = (0x1B :: 0x5D :: payload) ++ [0x1B] by simp,
        Vt.feed_append, hacc v hg hu, feed1, osc_esc_step v hu acc]
  · have hopen := open_str_uniform hintro hd v hg hu
    rcases hst with rfl | rfl
    · exact
        ⟨.str (intro == 0x58) false, by rw [List.append_nil, hopen], (fun e => nomatch e),
          (fun _ e => nomatch e)⟩
    · refine ⟨.str (intro == 0x58) true, ?_, (fun e => nomatch e), (fun _ e => nomatch e)⟩
      rw [show 0x1B :: intro :: (data ++ [0x1B]) = (0x1B :: intro :: data) ++ [0x1B] by simp,
        Vt.feed_append, hopen, feed1, str_esc_step v hu]
  · exfalso
    have hle := char_le c
    have hm : min c.toNat 0x10FFFF = c.toNat := by omega
    have hlead : ∀ m, 0xC0 ≤ m → m < 256 → UInt8.ofNat m ≠ 0x1B := by
      intro m hm1 hm2 e
      have he' := congrArg UInt8.toNat e
      simp only [u8_ofNat_toNat m hm2, UInt8.reduceToNat] at he'
      omega
    rw [← utf8_eq_utf8EncodeChar] at hn he
    rw [List.head?_take, ite_eq_right (by omega)] at he
    unfold utf8 at hn he
    dsimp only at hn he
    rw [hm] at hn he
    by_cases h1 : c.toNat < 0x80
    · rw [ite_eq_left h1] at hn
      simp at hn
      omega
    rw [ite_eq_right h1] at he
    by_cases h2 : c.toNat < 0x800
    · rw [ite_eq_left h2] at he
      simp only [List.head?_cons, Option.some.injEq] at he
      exact hlead _ (by omega) (by omega) he
    rw [ite_eq_right h2] at he
    by_cases h3 : c.toNat < 0x10000
    · rw [ite_eq_left h3] at he
      simp only [List.head?_cons, Option.some.injEq] at he
      exact hlead _ (by omega) (by omega) he
    · rw [ite_eq_right h3] at he
      simp only [List.head?_cons, Option.some.injEq] at he
      exact hlead _ (by omega) (by omega) he

/-- Inside a sequence or a string, CAN and SUB cancel it, and execute as they would between
sequences. -/
theorem step_cancel_off {w : Vt} {k : UInt8} (hn : w.pstate ≠ .ground) (hc : ∀ p, w.pstate ≠ .c1 p)
    (hu : w.u8need = 0) (hk : k = 0x18 ∨ k = 0x1A) :
    w.step k = Vt.settle false (Vt.ctl { w with pstate := .ground } k) := by
  have hkb : (k == 0x18 || k == 0x1A) = true := by rcases hk with rfl | rfl <;> rfl
  have hf : fold k = k := by rcases hk with rfl | rfl <;> rfl
  cases h : w.pstate with
  | ground => exact absurd h hn
  | c1 p => exact absurd h (hc p)
  | esc =>
    rw [step_of_esc_quiet k h hu]
    unfold Vt.stepEsc
    dsimp only
    rw [hf, ite_eq_left hkb]
    rfl
  | escInter i =>
    rw [step_of_escInter_quiet k h hu]
    unfold Vt.stepEscInter
    dsimp only
    rw [hf, ite_eq_left hkb]
    rfl
  | csi s =>
    rw [step_of_csi_quiet k h hu]
    unfold Vt.stepCsi
    dsimp only
    rw [hf, ite_eq_left hkb]
    rfl
  | osc acc es =>
    rw [step_of_osc_quiet k h hu]
    unfold Vt.stepOsc
    rw [ite_eq_left hkb]
    rfl
  | str sos
    es =>
    rw [step_of_str k h, abortUtf8_of_uz k hu,
      prints_of_ps k
        (by
          rw [h]; exact fun e => nomatch e)]
    unfold Vt.stepStr
    rw [ite_eq_left hkb]
    rfl

/-! ## Controls move no parser state -/

/-- A backspace runs alike in any parser state, -/
theorem backspace_ps (w : Vt) (p : PState) :
    Vt.backspace { w with pstate := p } = { w.backspace with pstate := p } := rfl

/-- …and so does a line feed, -/
theorem lineFeed_ps (w : Vt) (p : PState) :
    Vt.lineFeed { w with pstate := p } = { w.lineFeed with pstate := p } := by
  unfold Vt.lineFeed Vt.scrollUp Vt.scrollUpIn Vt.clearPending
  dsimp only
  split <;> (try split) <;> (try split) <;> rfl

/-- …and any control but those `Vt.ctl` acts on leaves the terminal as it is, -/
theorem ctl_other (w : Vt) {c : UInt8} (h7 : c ≠ 0x07) (h8 : c ≠ 0x08) (h9 : c ≠ 0x09)
    (hA : c ≠ 0x0A) (hB : c ≠ 0x0B) (hC : c ≠ 0x0C) (hD : c ≠ 0x0D) (hE : c ≠ 0x0E) (hF : c ≠ 0x0F)
    (h1A : c ≠ 0x1A) : w.ctl c = w := by
  unfold Vt.ctl
  split
  all_goals
    first
    | rfl
    | (exfalso; contradiction)

/-- …so every control but SUB, which prints, runs alike in any parser state. -/
theorem ctl_ps (w : Vt) (p : PState) {c : UInt8} (hc : c ≠ 0x1A) :
    Vt.ctl { w with pstate := p } c = { w.ctl c with pstate := p } := by
  by_cases h7 : c = 0x07
  · subst h7
    rfl
  by_cases h8 : c = 0x08
  · subst h8
    exact backspace_ps w p
  by_cases h9 : c = 0x09
  · subst h9
    rfl
  by_cases hA : c = 0x0A
  · subst hA
    exact lineFeed_ps w p
  by_cases hB : c = 0x0B
  · subst hB
    exact lineFeed_ps w p
  by_cases hC : c = 0x0C
  · subst hC
    exact lineFeed_ps w p
  by_cases hD : c = 0x0D
  · subst hD
    rfl
  by_cases hE : c = 0x0E
  · subst hE
    rfl
  by_cases hF : c = 0x0F
  · subst hF
    rfl
  rw [ctl_other _ h7 h8 h9 hA hB hC hD hE hF hc, ctl_other w h7 h8 h9 hA hB hC hD hE hF hc]

/-- After ESC, a control but ESC, CAN and SUB executes. -/
theorem stepEsc_ctl (v : Vt) {b : UInt8}
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x1B ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A) :
    v.stepEsc b = v.ctl b := by
  have hf : fold b = b := fold_low (by omega)
  have hk : ¬((b == 0x18 || b == 0x1A) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  have hh : ¬(0x80 ≤ b) := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  have e1 : ¬((decide (b ≥ 32) && decide (b ≤ 47)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat]
    omega
  have e2 : ¬((decide (b ≥ 48) && decide (b ≤ 126)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat]
    omega
  unfold Vt.stepEsc
  dsimp only
  rw [hf, ite_eq_right hk, ite_eq_right hh]
  split
  all_goals
    first
    | ( exfalso
        subst_vars
        revert hb
        decide)
    | rw [ite_eq_right e1, ite_eq_right e2]

/-- After an intermediate byte, a control but ESC, CAN and SUB executes. -/
theorem stepEscInter_ctl (v : Vt) (i : UInt8) {b : UInt8}
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x1B ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A) :
    v.stepEscInter i b = v.ctl b := by
  have hf : fold b = b := fold_low (by omega)
  have hk : ¬((b == 0x18 || b == 0x1A) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  have hh : ¬(0x80 ≤ b) := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  unfold Vt.stepEscInter
  dsimp only
  rw [hf, ite_eq_right hk, ite_eq_right hh]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le, UInt8.le_iff_toNat_le,
    UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- Within an escape sequence, alone or after intermediate bytes, a control but ESC, CAN and SUB
executes, and the sequence stays open. -/
theorem seq_ctl_step (w : Vt) (hu : w.u8need = 0) {P : PState}
    (hP : P = .esc ∨ ∃ i, P = .escInter i) {c : UInt8}
    (hc : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) :
    Vt.step { w with pstate := P } c = { w.ctl c with pstate := P } := by
  have hn : c.toNat < 0x20 ∧ c.toNat ≠ 0x1B ∧ c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A :=
    ⟨UInt8.lt_iff_toNat_lt.mp hc.1, fun e => hc.2.1 (eq_of_toNat _ e), fun e =>
      hc.2.2.1 (eq_of_toNat _ e), fun e => hc.2.2.2 (eq_of_toNat _ e)⟩
  rcases hP with rfl | ⟨i, rfl⟩
  · rw [step_of_esc_quiet (v := { w with pstate := .esc }) c rfl hu, stepEsc_ctl _ hn,
      ctl_ps w _ hc.2.2.2]
    exact settle_of_ps _ (by simp)
  · rw [step_of_escInter_quiet (v := { w with pstate := .escInter i }) c rfl hu,
      stepEscInter_ctl _ i hn, ctl_ps w _ hc.2.2.2]
    exact settle_of_ps _ (by simp)

/-- At a string's ESC, a control but CAN and SUB executes and the ESC stays pending: ESC and DEL
leave it as they find it, and an OSC's BEL would end it. -/
theorem string_esc_ctl (w : Vt) (hu : w.u8need = 0) {q : PState} {c : UInt8}
    (hq : (∃ acc, q = .osc acc true ∧ c ≠ 0x07) ∨ ∃ sos, q = .str sos true)
    (hc : c < 0x20 ∨ c = 0x7F) (h18 : c ≠ 0x18) (h1a : c ≠ 0x1A) :
    Vt.step { w with pstate := q } c = { w.ctl c with pstate := q } := by
  have hcn : c.toNat < 0x20 ∨ c.toNat = 0x7F := by
    rcases hc with h | rfl
    · exact .inl (UInt8.lt_iff_toNat_lt.mp h)
    · exact .inr rfl
  have hk : ¬((c == 0x18 || c == 0x1A) = true) := by simp [h18, h1a]
  have hf : fold c = c := fold_low (by omega)
  have hh : ¬(0x80 ≤ c) := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  have h5c : ¬((c == 0x5C) = true) := by
    simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  by_cases hd : (c == 0x1B || c == 0x7F) = true
  · have hctl : w.ctl c = w := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hd
      rcases hd with rfl | rfl <;> rfl
    rw [hctl]
    rcases hq with ⟨acc, rfl, h7⟩ | ⟨sos, rfl⟩
    · have h57 : ¬((c == 0x5C || c == 0x07) = true) := by
        have h7n : c.toNat ≠ 0x07 := fun e => h7 (eq_of_toNat _ e)
        simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
        omega
      rw [step_of_osc_quiet (v := { w with pstate := .osc acc true }) c rfl hu,
        Conform.stepOsc_esc _ acc hk, hf]
      unfold Vt.oscEscape
      rw [ite_eq_right hh, ite_eq_right h57, ite_eq_left hd]
      exact settle_of_ps _ (by simp)
    · rw [step_of_str (v := { w with pstate := .str sos true }) c rfl,
        abortUtf8_of_uz (v := { w with pstate := .str sos true }) _ hu,
        Conform.stepStr_esc _ sos hk, hf]
      unfold Vt.strEscape
      rw [ite_eq_right hh, ite_eq_right h5c, ite_eq_left hd]
      exact settle_of_ps _ (by simp)
  · have hl : c < 0x20 := by
      rcases hc with h | rfl
      · exact h
      · exact (hd rfl).elim
    rcases hq with ⟨acc, rfl, h7⟩ | ⟨sos, rfl⟩
    · have h57 : ¬((c == 0x5C || c == 0x07) = true) := by
        have h7n : c.toNat ≠ 0x07 := fun e => h7 (eq_of_toNat _ e)
        simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
        omega
      rw [step_of_osc_quiet (v := { w with pstate := .osc acc true }) c rfl hu,
        Conform.stepOsc_esc _ acc hk, hf]
      unfold Vt.oscEscape
      rw [ite_eq_right hh, ite_eq_right h57, ite_eq_right hd, ite_eq_left hl, ctl_ps w _ h1a]
      exact settle_of_ps _ (by simp)
    · rw [step_of_str (v := { w with pstate := .str sos true }) c rfl,
        abortUtf8_of_uz (v := { w with pstate := .str sos true }) _ hu,
        Conform.stepStr_esc _ sos hk, hf]
      unfold Vt.strEscape
      rw [ite_eq_right hh, ite_eq_right h5c, ite_eq_right hd, ite_eq_left hl, ctl_ps w _ h1a]
      exact settle_of_ps _ (by simp)

/-- Between sequences, a control but ESC, or DEL, executes, and leaves REP no character. -/
theorem ground_ctl_step {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) {c : UInt8}
    (hc : c < 0x20 ∧ c ≠ 0x1B ∨ c = 0x7F) : v.step c = { v.ctl c with last := none } := by
  rcases hc with ⟨hl, he⟩ | rfl
  · rw [← feed1]
    exact Conform.ctl_feed c hl he hg hu
  · rw [step_of_ground_quiet _ hg hu, prints_ctl v (.inr rfl)]
    have h : v.stepGround 0x7F = v := rfl
    rw [h]
    exact settle_false hg hu

/-- After ESC, another ESC leaves the terminal after an ESC. -/
theorem esc_esc_step (w : Vt) (hu : w.u8need = 0) :
    Vt.step { w with pstate := .esc } 0x1B = { w with pstate := .esc } := by
  rw [step_of_esc_quiet (v := { w with pstate := .esc }) 0x1B rfl hu]
  have h : Vt.stepEsc { w with pstate := .esc } 0x1B = { w with pstate := .esc } := rfl
  rw [h]
  exact settle_of_ps _ (by simp)

/-- In a DCS, PM or APC string, BEL rings, and the string stays open. -/
theorem str_bel_step (w : Vt) (hu : w.u8need = 0) :
    Vt.step { w with pstate := .str false false } 0x07 =
      { w.ctl 0x07 with pstate := .str false false } := by
  rw [step_of_str (v := { w with pstate := .str false false }) 0x07 rfl,
    abortUtf8_of_uz (v := { w with pstate := .str false false }) _ hu]
  have h :
    Vt.stepStr { w with pstate := .str false false } false false 0x07 =
      { w.ctl 0x07 with pstate := .str false false } :=
    rfl
  rw [h]
  exact settle_of_ps _ (by simp)

/-- Within a sequence or a string the terminal folds in, or after an intermediate byte, FF drops
it, and REP's character with it. -/
theorem step_ff {u : Vt} (hv : Conform.Folding u ∨ (∃ i, u.pstate = .escInter i) ∧ u.u8need = 0) :
    u.step 0xFF = Vt.settle false { u with pstate := .ground } := by
  rcases hv with ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩ | ⟨s, he⟩⟩ | ⟨⟨i, he⟩, hz⟩
  · rw [step_of_esc_quiet _ he hz]
    rfl
  · rw [step_of_osc_quiet _ he hz]
    rfl
  · rw [step_of_str _ he, abortUtf8_of_uz _ hz, prints_of_ps _ (by simp [he])]
    rfl
  · rw [step_of_csi_quiet _ he hz]
    rfl
  · rw [step_of_escInter_quiet _ he hz]
    rfl

/-- From ground, a character's last byte that completes a C1 control, U+0080 to U+009F, leaves the
decoder idle and the screen as it was, and REP no character. -/
theorem step_c1_char {W : Vt} {m : Nat} (hg : W.pstate = .ground) (hn : W.u8need = 1)
    (ha : W.u8acc = 2) (hm : m < 0x20) :
    W.step (UInt8.ofNat (0x80 + m)) =
      { W with
        u8need := 0, u8acc := 0, last := none } := by
  have hb := u8_ofNat_toNat _ (show 0x80 + m < 256 by omega)
  have hf : W.fits (UInt8.ofNat (0x80 + m)) = true := by
    rw [fits_of_one hn]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
      hb, UInt8.reduceToNat]
    omega
  have hp : W.prints (UInt8.ofNat (0x80 + m)) = false := by
    unfold Vt.prints
    rw [hf, hn, ha]
    simp [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, hg]
    omega
  have hs :
    W.stepGround (UInt8.ofNat (0x80 + m)) =
      { W with
        u8need := 0, u8acc := 0 } := by
    simp only [Vt.stepGround, beq_iff_eq, bne_iff_ne, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, hb,
      UInt8.reduceToNat, hn, ha]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_true]
    unfold Vt.acceptChar
    rw [ite_eq_left (by omega)]
  rw [step_cont_bridge hg hf, hp, hs]
  exact settle_false hg rfl

/-! ## The parser's headlines -/

/-- **CAN and SUB end any sequence or string still open**, an escape sequence, a control
sequence, an OSC or a DCS, SOS, PM or APC string, and execute as they would between sequences. -/
theorem feed_cancels (v : Vt) (pre : List UInt8) (k : UInt8) (between : v.atBoundary = true)
    (unfinished : Unfinished pre) (escaped : pre.head? = some 0x1B)
    (cancels : k = 0x18 ∨ k = 0x1A) : v.feed (pre ++ [k]) = v.feed [k] := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  obtain ⟨p, he, hn, hc⟩ := feed_escaped between unfinished escaped
  have hk : k < 0x20 := by rcases cancels with rfl | rfl <;> decide
  have hs : v.stepGround k = v.ctl k := by rcases cancels with rfl | rfl <;> rfl
  rw [Vt.feed_append, he, feed1, feed1,
    step_cancel_off (w := { v with pstate := p }) hn hc hu cancels, step_of_ground_quiet k hg hu,
    prints_ctl v (.inl hk), hs]
  show Vt.settle false (Vt.ctl { v with pstate := .ground } k) = _
  rw [with_ps hg]

/-- **Within a sequence, a byte from A0 to FE reads as the byte 0x80 below it.** -/
theorem high_folded (v : Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (opening : Ref.Opening pre) (high : 0xA0 ≤ b ∧ b < 0xFF) :
    v.feed (pre ++ [b]) = v.feed (pre ++ [b - 0x80]) := by
  obtain ⟨p, he, -, hf⟩ := feed_opening between opening
  have hfold : fold b = b - 0x80 := by
    unfold fold
    rw [ite_eq_left high]
  rw [Vt.feed_append, Vt.feed_append, he, feed1, feed1, ← hfold]
  rcases hf with hf | ⟨⟨i, rfl⟩, hu⟩
  · exact step_fold hf b
  · exact step_fold_inter (v := { v with pstate := .escInter i }) rfl hu b

/-- **Within a sequence, a C1 byte waits for the byte after it**: one from 21 to 7F continues the
sequence, which ignores the C1 byte, and any other is read between sequences, the sequence
dropped; and FF drops the sequence as DEL would leave the terminal. -/
theorem c1_inside (v : Vt) (pre : List UInt8) (c b : UInt8) (between : v.atBoundary = true)
    (opening : Ref.Opening pre) (c1 : 0x80 ≤ c ∧ c < 0xA0) :
    (0x21 ≤ b ∧ b ≤ 0x7F → v.feed (pre ++ [c, b]) = v.feed (pre ++ [b])) ∧
      (¬(0x21 ≤ b ∧ b ≤ 0x7F) → v.feed (pre ++ [c, b]) = v.feed [b]) ∧
      v.feed (pre ++ [0xFF]) = v.feed [0x7F] := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  obtain ⟨p, he, hc, hf⟩ := feed_opening between opening
  have hcn : 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 :=
    ⟨UInt8.le_iff_toNat_le.mp c1.1, UInt8.lt_iff_toNat_lt.mp c1.2⟩
  have hstep := step_c1 (v := { v with pstate := p }) hf hcn
  refine ⟨fun hb => ?_, fun hb => ?_, ?_⟩
  · rw [Vt.feed_append, Vt.feed_append, he, feed2, feed1, hstep]
    exact held_in { v with pstate := p } hc hb
  · rw [Vt.feed_append, he, feed2, hstep, held_out { v with pstate := p } hb, feed1]
    show Vt.step { v with pstate := .ground } b = v.step b
    rw [with_ps hg]
  · have h7 : v.stepGround 0x7F = v := rfl
    rw [Vt.feed_append, he, feed1, step_ff (u := { v with pstate := p }) hf, feed1,
      step_of_ground_quiet _ hg hu, prints_ctl v (.inr rfl), h7]
    show Vt.settle false { v with pstate := .ground } = _
    rw [with_ps hg]

/-- **Within an OSC or a DCS, SOS, PM or APC string, an ESC before a byte from space to `~` but
`\` ends the string, and the escape sequence it begins reads as it would between sequences.** -/
theorem escape_ends (v : Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (inside : OpenString pre) (escape : 0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C) :
    v.feed (pre ++ [0x1B, b]) = v.feed [0x1B, b] := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  obtain ⟨q, hq, he⟩ := open_string_esc inside
  have ht : RepTracks .esc { v with pstate := q } := by
    rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩
    · exact ⟨.inr (.inl ⟨acc, rfl⟩), hu⟩
    · exact ⟨.inr (.inr ⟨sos, rfl⟩), hu⟩
  have h1 : 0x20 ≤ b.toNat := UInt8.le_iff_toNat_le.mp escape.1
  have h2 : b.toNat ≤ 0x7E := UInt8.le_iff_toNat_le.mp escape.2.1
  have h3 : ¬b.toNat = 0x5C := fun e => escape.2.2 (eq_of_toNat _ e)
  rw [show pre ++ [0x1B, b] = (pre ++ [0x1B]) ++ [b] by simp, Vt.feed_append, he v hg hu, feed1,
    step_esc_like ht h1 h2 h3, feed2, esc_step_eq hg hu]
  exact (step_of_esc_quiet (v := { v with pstate := .esc }) b rfl hu).symm

/-- **Within an OSC, BEL after its ESC ends it as ST does.** -/
theorem osc_escape_bell (v : Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (inside : OpenOsc pre) : v.feed (pre ++ [0x1B, 0x07]) = v.feed (pre ++ [0x1B, 0x5C]) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  obtain ⟨acc, hacc⟩ := open_osc_uniform inside
  have e7 :
    Vt.stepOsc { v with pstate := .osc acc true } acc true 0x07 =
      Vt.oscFinish { v with pstate := .osc acc true } acc :=
    rfl
  have e5 :
    Vt.stepOsc { v with pstate := .osc acc true } acc true 0x5C =
      Vt.oscFinish { v with pstate := .osc acc true } acc :=
    rfl
  rw [Vt.feed_append, Vt.feed_append, hacc v hg hu, feed2, feed2, osc_esc_step v hu acc,
    step_of_osc_quiet (v := { v with pstate := .osc acc true }) 0x07 rfl hu,
    step_of_osc_quiet (v := { v with pstate := .osc acc true }) 0x5C rfl hu, e7, e5]

/-- **Within an escape sequence, a control executes, and leaves what a control before the
sequence leaves**, where the sequence then ends: after intermediate bytes, or at a final byte
that ends an escape sequence alone. -/
theorem controls_kept (v : Vt) (inters : List UInt8) (c f : UInt8) (between : v.atBoundary = true)
    (intermediate : ∀ i ∈ inters, 0x20 ≤ i ∧ i ≤ 0x2F)
    (control : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) (final : 0x30 ≤ f ∧ f ≤ 0x7E)
    (ends : Ref.Ends inters f) :
    v.feed (0x1B :: inters ++ [c, f]) = v.feed (c :: 0x1B :: inters ++ [f]) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  obtain ⟨P, hP, hrun⟩ := esc_inters_uniform inters intermediate
  have hPe : P = .esc ∨ ∃ i, P = .escInter i := by
    rcases hP with ⟨-, rfl⟩ | ⟨-, i, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i, rfl⟩
  have hPn : P ≠ .ground := by rcases hPe with rfl | ⟨i, rfl⟩ <;> exact fun e => nomatch e
  have hPc : ∀ q, P ≠ .c1 q := by rcases hPe with rfl | ⟨i, rfl⟩ <;> exact fun _ e => nomatch e
  have hPs : ∀ s, P ≠ .csi s := by rcases hPe with rfl | ⟨i, rfl⟩ <;> exact fun _ e => nomatch e
  have hu1 : (v.ctl c).u8need = 0 := by
    rw [un_ctl]; exact hu
  have hg1 : (v.ctl c).pstate = .ground := by
    rw [ps_ctl]; exact hg
  have hfin : (Vt.step { v.ctl c with pstate := P } f).pstate = .ground := by
    have hf : fold f = f := fold_of_le_7e final.2
    have f1 : 0x30 ≤ (fold f).toNat := by
      rw [hf]; exact UInt8.le_iff_toNat_le.mp final.1
    have f2 : (fold f).toNat ≤ 0x7E := by
      rw [hf]; exact UInt8.le_iff_toNat_le.mp final.2
    rcases hP with ⟨rfl, rfl⟩ | ⟨-, i, rfl⟩
    · obtain ⟨-, -, o50, o58, o5B, o5D, o5E, o5F⟩ : (Stream.Token.esc f).Ok := by
        rcases ends with h | h
        · exact absurd rfl h
        · exact h
      have n50 : f.toNat ≠ 0x50 := fun e => o50 (eq_of_toNat _ e)
      have n58 : f.toNat ≠ 0x58 := fun e => o58 (eq_of_toNat _ e)
      have n5B : f.toNat ≠ 0x5B := fun e => o5B (eq_of_toNat _ e)
      have n5D : f.toNat ≠ 0x5D := fun e => o5D (eq_of_toNat _ e)
      have n5E : f.toNat ≠ 0x5E := fun e => o5E (eq_of_toNat _ e)
      have n5F : f.toNat ≠ 0x5F := fun e => o5F (eq_of_toNat _ e)
      exact
        esc_like_final (v := { v.ctl c with pstate := .esc }) ⟨.inl rfl, hu1⟩ f1 f2
          (by
            rw [hf]; exact n5B)
          (by
            rw [hf]; omega)
    · exact inter_final (v := { v.ctl c with pstate := .escInter i }) rfl hu1 f1 f2
  have hX : Vt.step { v with pstate := P } c = { v.ctl c with pstate := P } :=
    seq_ctl_step v hu hPe control
  have hV1 : v.step c = { v.ctl c with last := none } :=
    ground_ctl_step hg hu (.inl ⟨control.1, control.2.1⟩)
  have hl : v.feed (0x1B :: inters ++ [c, f]) = Vt.step { v.ctl c with pstate := P } f := by
    rw [Vt.feed_append, feed2, feed_cons, esc_step_eq hg hu, hrun v hu, hX]
  have hr :
    v.feed (c :: 0x1B :: inters ++ [f]) =
      Vt.step { { v.ctl c with last := none } with pstate := P } f := by
    rw [Vt.feed_append, feed1, feed_cons, hV1, feed_cons,
      esc_step_eq (v := { v.ctl c with last := none }) hg1 hu1,
      hrun { v.ctl c with last := none } hu1]
  rw [hl, hr]
  exact
    forgets_off (v := { v.ctl c with pstate := P }) (b := f) (inert_of_ps hPs hPc) hPn hPc hu1 hfin

/-- **Within an OSC or a DCS, SOS, PM or APC string, a control after its ESC executes as one
before the string would**, ESC and DEL leaving it as they find it, and **so does BEL within a DCS,
PM or APC string**, where it rings. -/
theorem string_controls (v : Vt) (pre data : List UInt8) (c : UInt8)
    (between : v.atBoundary = true) :
    (OpenString pre →
        (c < 0x20 ∨ c = 0x7F) →
        c ≠ 0x18 →
        c ≠ 0x1A →
        (OpenOsc pre → c ≠ 0x07) →
        v.feed (pre ++ [0x1B, c, 0x5C]) = v.feed (c :: pre ++ [0x1B, 0x5C])) ∧
      (OpenCommand pre →
        (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        v.feed (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
          v.feed (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  constructor
  · intro hs hc h18 h1a h7
    obtain ⟨q, hq, he⟩ := open_string_esc hs
    have hq' : (∃ acc, q = .osc acc true ∧ c ≠ 0x07) ∨ ∃ sos, q = .str sos true := by
      rcases hq with ⟨acc, rfl, ho⟩ | ⟨sos, rfl⟩
      · exact .inl ⟨acc, rfl, h7 ho⟩
      · exact .inr ⟨sos, rfl⟩
    have hX : Vt.step { v with pstate := q } c = { v.ctl c with pstate := q } :=
      string_esc_ctl v hu hq' hc h18 h1a
    by_cases h1b : c = 0x1B
    · subst h1b
      obtain ⟨rest, rfl⟩ := open_string_head hs
      have hc1b : v.ctl 0x1B = v := rfl
      rw [hc1b] at hX
      have he' : Vt.feed { v with pstate := .esc } (rest ++ [0x1B]) = { v with pstate := q } := by
        have h := he v hg hu
        rwa [List.cons_append, feed_cons, esc_step_eq hg hu] at h
      rw [show (0x1B :: rest) ++ [0x1B, 0x1B, 0x5C] = ((0x1B :: rest) ++ [0x1B]) ++ [0x1B, 0x5C] by
          simp,
        Vt.feed_append, he v hg hu, feed2, hX,
        show (0x1B :: 0x1B :: rest) ++ [0x1B, 0x5C] = 0x1B :: 0x1B :: ((rest ++ [0x1B]) ++ [0x5C])
          by simp,
        feed_cons, esc_step_eq hg hu, feed_cons, esc_esc_step v hu, Vt.feed_append, he', feed1]
    · have hqn : q ≠ .ground := by
        rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩ <;> exact fun e => nomatch e
      have hqc : ∀ p, q ≠ .c1 p := by
        rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩ <;> exact fun _ e => nomatch e
      have hqs : ∀ s, q ≠ .csi s := by
        rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩ <;> exact fun _ e => nomatch e
      have hu1 : (v.ctl c).u8need = 0 := by
        rw [un_ctl]; exact hu
      have hg1 : (v.ctl c).pstate = .ground := by
        rw [ps_ctl]; exact hg
      have ht : RepTracks .esc { v.ctl c with pstate := q } := by
        rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩
        · exact ⟨.inr (.inl ⟨acc, rfl⟩), hu1⟩
        · exact ⟨.inr (.inr ⟨sos, rfl⟩), hu1⟩
      have hV1 : v.step c = { v.ctl c with last := none } := by
        rcases hc with hl | rfl
        · exact ground_ctl_step hg hu (.inl ⟨hl, h1b⟩)
        · exact ground_ctl_step hg hu (.inr rfl)
      have hl : v.feed (pre ++ [0x1B, c, 0x5C]) = Vt.step { v.ctl c with pstate := q } 0x5C := by
        rw [show pre ++ [0x1B, c, 0x5C] = (pre ++ [0x1B]) ++ [c, 0x5C] by simp, Vt.feed_append,
          he v hg hu, feed2, hX]
      have hr :
        v.feed (c :: pre ++ [0x1B, 0x5C]) =
          Vt.step { { v.ctl c with last := none } with pstate := q } 0x5C := by
        rw [show c :: pre ++ [0x1B, 0x5C] = (c :: (pre ++ [0x1B])) ++ [0x5C] by simp,
          Vt.feed_append, feed1, feed_cons, hV1, he { v.ctl c with last := none } hg1 hu1]
      rw [hl, hr]
      exact
        forgets_off (v := { v.ctl c with pstate := q }) (b := 0x5C) (inert_of_ps hqs hqc) hqn hqc
          hu1 (esc_like_st ht)
  · rintro ⟨intro, data', rfl, hintro, hd'⟩ hd
    have hsos : (intro == 0x58) = false := by rcases hintro with rfl | rfl | rfl <;> rfl
    have hintro' : intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F := by
      rcases hintro with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have hopen :
      ∀ w : Vt,
        w.pstate = .ground →
          w.u8need = 0 →
          w.feed (0x1B :: intro :: data') = { w with pstate := .str false false } := by
      intro w hw hwu
      rw [open_str_uniform hintro'
          (fun b hb => ⟨(hd' b hb).2.1, (hd' b hb).2.2.1, (hd' b hb).2.2.2, .inr (hd' b hb).1⟩) w hw
          hwu,
        hsos]
    have hdata :
      ∀ w : Vt,
        w.u8need = 0 →
          Vt.feed { w with pstate := .str false false } data =
            { w with pstate := .str false false } :=
      fun w hw =>
      str_data_run hw false data fun b hb =>
        ⟨(hd b hb).2.1, (hd b hb).2.2.1, (hd b hb).2.2.2, .inr (hd b hb).1⟩
    have hu1 : (v.ctl 0x07).u8need = 0 := by
      rw [un_ctl]; exact hu
    have hg1 : (v.ctl 0x07).pstate = .ground := by
      rw [ps_ctl]; exact hg
    have hV1 : v.step 0x07 = { v.ctl 0x07 with last := none } :=
      ground_ctl_step hg hu (.inl ⟨by decide, by decide⟩)
    have hl :
      v.feed ((0x1B :: intro :: data') ++ 0x07 :: data ++ [0x1B, 0x5C]) =
        Vt.step { v.ctl 0x07 with pstate := .str false true } 0x5C := by
      rw [Vt.feed_append, Vt.feed_append, hopen v hg hu, feed2, feed_cons, str_bel_step v hu,
        hdata _ hu1, str_esc_step _ hu1]
    have hr :
      v.feed (0x07 :: (0x1B :: intro :: data') ++ data ++ [0x1B, 0x5C]) =
        Vt.step { { v.ctl 0x07 with last := none } with pstate := .str false true } 0x5C := by
      rw [Vt.feed_append, feed2, Vt.feed_append, feed_cons, hV1,
        hopen { v.ctl 0x07 with last := none } hg1 hu1, hdata { v.ctl 0x07 with last := none } hu1,
        str_esc_step { v.ctl 0x07 with last := none } hu1]
    rw [hl, hr]
    exact
      forgets_off (v := { v.ctl 0x07 with pstate := .str false true }) (b := 0x5C)
        (inert_of_ps (fun _ e => nomatch e) (fun _ e => nomatch e)) (fun e => nomatch e)
        (fun _ e => nomatch e) hu1
        (esc_like_st (v := { v.ctl 0x07 with pstate := .str false true })
          ⟨.inr (.inr ⟨false, rfl⟩), hu1⟩)

/-- **Between characters, a C1 control's UTF-8 encoding does nothing but clear REP's character,
as DEL does.** -/
theorem c1_ignored (v : Vt) (c : Char) (hv : LiveReachableVt v) (between : v.atBoundary = true)
    (c1 : 0x80 ≤ c.toNat ∧ c.toNat < 0xA0) : v.feed (String.utf8EncodeChar c) = v.feed [0x7F] := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have ha : v.u8acc = 0 := u8Ok_of_liveReachable hv hu
  have hm : min c.toNat 0x10FFFF = c.toNat := by omega
  have h7 : v.stepGround 0x7F = v := rfl
  rw [← utf8_eq_utf8EncodeChar]
  unfold utf8
  dsimp only
  rw [hm, ite_eq_right (by omega), ite_eq_left (by omega), show c.toNat / 64 = 2 by omega, feed2,
    step_lead2 hg hu (by omega),
    step_c1_char (W :=
      { v with
        u8need := 1, u8acc := 2 })
      (m := c.toNat % 64) (by rw [← hg]) rfl rfl (by omega),
    feed1, step_of_ground_quiet _ hg hu, prints_ctl v (.inr rfl), h7, settle_false hg hu]
  exact congrArg (fun x : Vt => { x with last := none }) (reset_u8 hu ha 1 2)

/-! ## What the mediator releases -/

section Mediator

open Terminal.Mediation

/-- A string's ESC the scanner holds: within an OSC, held within `oscCap`, passed or withheld, or a
DCS, SOS, PM or APC string, held, passed or withheld, or an OSC held whole. -/
theorem escaped_cases {s : Mediation.Scan} (h : Mediation.EscapedString s) :
    (∃ rev, s = .osc rev true) ∨
      s = .oscPass true ∨
      (∃ cancels, s = .oscDrop true cancels) ∨
      (∃ kind p, s = .dcs kind p true) ∨
      (∃ rang, s = .strPass true rang) ∨
      (∃ sos cancels rang, s = .strDrop sos true cancels rang) ∨
      ∃ kind rev count, s = .oscHeld kind rev count true := by
  cases s with
  | osc rev e =>
    obtain rfl : e = true := h
    exact .inl ⟨rev, rfl⟩
  | oscPass e =>
    obtain rfl : e = true := h
    exact .inr (.inl rfl)
  | oscDrop e c =>
    obtain rfl : e = true := h
    exact .inr (.inr (.inl ⟨c, rfl⟩))
  | dcs kind p e =>
    obtain rfl : e = true := h
    exact .inr (.inr (.inr (.inl ⟨kind, p, rfl⟩)))
  | strPass e rang =>
    obtain rfl : e = true := h
    exact .inr (.inr (.inr (.inr (.inl ⟨rang, rfl⟩))))
  | strDrop sos e c rang =>
    obtain rfl : e = true := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨sos, c, rang, rfl⟩)))))
  | oscHeld kind rev count e =>
    obtain rfl : e = true := h
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨kind, rev, count, rfl⟩)))))
  | _ => exact (h : False).elim

/-- Where the scanner folds, a byte that neither cancels nor folds to 0x80 or above steps it as
`Scan.stepLow` reads the byte folded. -/
theorem step_of_folds (u v : Vt) {s : Mediation.Scan} (hc : ∀ inner, s ≠ .c1 inner)
    (hs : s.folds = true) {b : UInt8} (hb : (b == 0x18 || b == 0x1A) = false)
    (hh : ¬0x80 ≤ fold b) : s.step u v b = s.stepLow u v (fold b) := by
  unfold Scan.step
  rw [hb, ite_eq_right Bool.false_ne_true]
  split
  · next inner => exact absurd rfl (hc inner)
  · rw [ite_eq_left hs, ite_eq_right hh]

/-- After a string's ESC, a byte from space to `~` but `\` abandons the string: clients see what
the scanner held of it but the ESC, then CAN when they are inside it (`Scan.inside`), then the
bell the string owed, and then what the escape that byte begins releases. -/
theorem string_escape_step (u v : Vt) {s : Mediation.Scan} (hs : Mediation.EscapedString s)
    {f : UInt8} (e1 : 0x20 ≤ f) (e2 : f ≤ 0x7E) (e3 : f ≠ 0x5C) :
    s.stepLow u v f =
      { escStep f with
        visible :=
          s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed ++
            (escStep f).visible } := by
  have c4 : ¬((f == Mediation.STFinal) = true) := by
    rw [beq_iff_eq]
    exact e3
  have c5 : ¬((f == Mediation.BEL) = true) := by
    rw [beq_iff_eq]
    rintro rfl
    exact absurd e1 (by decide)
  have c1 : ¬((f == Mediation.STFinal || f == Mediation.BEL) = true) := by
    rw [Bool.or_eq_true]
    rintro (h | h)
    · exact c4 h
    · exact c5 h
  have c2 : ¬((f == Mediation.ESC || f == 0x7F) = true) := by
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    rintro (rfl | rfl)
    · exact absurd e1 (by decide)
    · exact absurd e2 (by decide)
  have c3 : ¬(f < 0x20) := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at e1 ⊢
    omega
  rcases escaped_cases hs with ⟨rev, rfl⟩ | rfl | ⟨cancels, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
    ⟨sos, cancels, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside]
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside]
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside]
    rfl
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c4, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside, List.dropLast_cons_of_ne_nil]
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c4, ite_eq_right c5, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside]
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c4, ite_eq_right c5, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside]
    rfl
  · unfold Scan.stepLow
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
    simp [Scan.held, Scan.owed, Scan.inside]

/-- **CAN and SUB end whatever the scanner holds**, as the terminal ends the sequence or the
string: clients see what it held, then CAN, then `␦` for SUB, then the bell a string owed, and
the byte answers nothing and tells of no one asking, no notification, mark, progress or clipboard
write. -/
theorem cancel_released (v : Vt) (s : Mediation.Scan) (k : UInt8) (cancels : k = 0x18 ∨ k = 0x1A) :
    (Mediation.feed v s [k]).vt = v.feed [k] ∧
      (Mediation.feed v s [k]).scan = .ground ∧
      (Mediation.feed v s [k]).visible =
        s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
      (Mediation.feed v s [k]).replies = [] ∧
      (Mediation.feed v s [k]).asks = false ∧
      (Mediation.feed v s [k]).notice = none ∧
      (Mediation.feed v s [k]).marks = [] ∧
      (Mediation.feed v s [k]).progress = none ∧ (Mediation.feed v s [k]).clips = [] := by
  have hk : (k == 0x18 || k == 0x1A) = true := by rcases cancels with rfl | rfl <;> rfl
  have hadv : s.advance v (v.step k) k = s.cancel k := by
    rw [Mediation.advance_of_ne_rep s v (v.step k) (by rcases cancels with rfl | rfl <;> decide)]
    unfold Scan.step
    rw [ite_eq_left hk]
  have hh : s.hears k = {} := by
    unfold Scan.hears
    rw [ite_eq_left hk]
  have hm : s.mark k = none := by
    unfold Scan.mark
    rw [ite_eq_left hk]
  have hc : s.clip v k = none := by
    unfold Scan.clip
    rw [ite_eq_left hk]
  refine ⟨Mediation.feed_vt v s [k], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Mediation.feed, hadv, Scan.cancel]
  · simp [Mediation.feed, hadv, Scan.cancel]
  · simp [Mediation.feed, hadv, Scan.cancel]
  · simp [Mediation.feed, hh]
  · simp [Mediation.feed, hh]
  · simp [Mediation.feed, hm]
  · simp [Mediation.feed, hh]
  · simp [Mediation.feed, hc]

/-- **After a string's ESC, a byte from space to `~` but `\`, as the terminal folds it, abandons
the string**: clients see what the scanner held of it but the ESC, then CAN when they are inside it
(`Scan.inside`), and none when they were shown nothing of it, then the bell the string owed, and
the byte then reads as it would after an ESC alone. -/
theorem escape_released (v : Vt) (s : Mediation.Scan) (b : UInt8)
    (escaped : Mediation.EscapedString s) (escape : 0x20 ≤ fold b ∧ fold b ≤ 0x7E ∧ fold b ≠ 0x5C) :
    Mediation.feed v s [b] =
      Mediation.Result.append
        { vt := v, scan := .esc,
          visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed, replies := [] }
        (Mediation.feed v .esc [b]) := by
  obtain ⟨e1, e2, e3⟩ := escape
  have n1 : 0x20 ≤ (fold b).toNat := UInt8.le_iff_toNat_le.mp e1
  have n2 : (fold b).toNat ≤ 0x7E := UInt8.le_iff_toNat_le.mp e2
  have hbn : 0x20 ≤ b.toNat := by rcases fold_cases b with ⟨h1, -, -⟩ | ⟨-, h2⟩ <;> omega
  have hb : 0x20 ≤ b := UInt8.le_iff_toNat_le.mpr hbn
  have hcan := Mediation.not_cancel_of_ge hb
  have hbel : (b == Mediation.BEL) = false := by
    rw [beq_eq_false_iff_ne]
    rintro rfl
    exact absurd hb (by decide)
  have hfb : (fold b == Mediation.BEL) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    rw [h] at e1
    exact absurd e1 (by decide)
  have hfs : (fold b == Mediation.STFinal) = false := beq_eq_false_iff_ne.mpr e3
  have hh : ¬0x80 ≤ fold b := by
    intro h
    have h' : 0x80 ≤ (fold b).toNat := UInt8.le_iff_toNat_le.mp h
    omega
  have hc1 : ∀ inner, s ≠ .c1 inner := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
        ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩ <;>
      exact fun _ e => nomatch e
  have hcsi : ∀ rev, s ≠ .csi rev := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
        ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩ <;>
      exact fun _ e => nomatch e
  have hlong : s ≠ .csiLong := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
        ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩ <;>
      exact fun e => nomatch e
  have hfolds : s.folds = true := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
        ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩ <;>
      rfl
  have hadv :
    s.advance v (v.step b) b =
      { escStep (fold b) with
        visible :=
          s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed ++
            (escStep (fold b)).visible } := by
    rw [Mediation.advance_of_ne v (v.step b) b hcsi hc1 hlong,
      step_of_folds v (v.step b) hc1 hfolds hcan hh,
      string_escape_step v (v.step b) escaped e1 e2 e3]
  have hadv' : Scan.esc.advance v (v.step b) b = escStep (fold b) := by
    rw [Mediation.advance_of_ne (s := .esc) v (v.step b) b (fun _ e => nomatch e)
        (fun _ e => nomatch e) (fun e => nomatch e),
      step_of_folds (s := .esc) v (v.step b) (fun _ e => nomatch e) rfl hcan hh]
    rfl
  have hhear : s.hears b = {} := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
      ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩
    · simp [Scan.hears, hcan, hfb, hfs]
    · simp [Scan.hears, hcan]
    · simp [Scan.hears, hcan]
    · simp [Scan.hears, hcan, hbel]
    · simp [Scan.hears, hcan, hbel]
    · simp [Scan.hears, hcan, hbel]
    · simp [Scan.hears, hcan, hfb, hfs]
  have heh : Scan.esc.hears b = {} := by simp [Scan.hears, hcan, hbel]
  have hm : s.mark b = none := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
      ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩
    · simp [Scan.mark, hcan, hfb, hfs]
    · simp [Scan.mark, hcan]
    · simp [Scan.mark, hcan]
    · simp [Scan.mark, hcan]
    · simp [Scan.mark, hcan]
    · simp [Scan.mark, hcan]
    · simp [Scan.mark, hcan, hfb, hfs]
  have hem : Scan.esc.mark b = none := by simp [Scan.mark, hcan]
  have hcl : s.clip v b = none := by
    rcases escaped_cases escaped with ⟨rev, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨kind, p, rfl⟩ | ⟨rang, rfl⟩ |
        ⟨sos, c, rang, rfl⟩ | ⟨kind, rev, count, rfl⟩ <;>
      simp [Scan.clip, hcan, hfb, hfs]
  have hec : Scan.esc.clip v b = none := by simp [Scan.clip]
  simp [Mediation.feed, hadv, hadv', hhear, heh, hm, hem, hcl, hec, Mediation.Result.append]

end Mediator

end Terminal.Vt.Controls
