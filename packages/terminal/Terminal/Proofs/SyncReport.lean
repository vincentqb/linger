module

public import Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Modes

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What DECRQM reports of a synchronized update

A program's DECRQM for private mode 2026 (`Render.syncAsk`) changes nothing it asks about, from
any terminal (`syncAsk_sync`), so the copy answers it with whether an update is open. A resize
that changes the size closes one (`resize_sync`), so the copy then answers that none is
(`Render.syncReset`), as the client's terminal, resized with the session, does. -/

namespace Terminal.Vt.Conform

open Terminal.Vt Terminal.Render

/-- From any terminal, ESC keeps the modes. -/
theorem esc_modes (v : Vt) : (v.step 0x1B).modes = v.modes := by
  have hm := Render.modes_abortUtf8 v 0x1B
  cases h : v.pstate with
  | ground =>
    rw [step_of_ground 0x1B h]
    have e : (v.abortUtf8 0x1B).stepGround 0x1B = { v.abortUtf8 0x1B with pstate := .esc } := by
      unfold Vt.stepGround
      rw [ite_eq_left (by decide)]
    rw [e]
    exact hm
  | esc =>
    rw [step_of_esc 0x1B h]
    exact hm
  | escInter i =>
    rw [step_of_escInter 0x1B h]
    exact hm
  | csi s =>
    rw [step_of_csi 0x1B h]
    exact hm
  | osc acc e =>
    rw [step_of_osc 0x1B h]
    cases e <;> exact hm
  | str sos e =>
    rw [step_of_str 0x1B h]
    cases e <;> exact hm
  | c1
    p =>
    have hw : (v.resume 0x1B).pstate = .ground := by
      unfold Vt.resume
      rw [h]
      rfl
    have hr : (v.resume 0x1B).modes = v.modes := by
      unfold Vt.resume
      rw [h]
    have hs :
      v.step 0x1B =
        Vt.settle (((v.resume 0x1B).abortUtf8 0x1B).prints 0x1B)
          (((v.resume 0x1B).abortUtf8 0x1B).stepGround 0x1B) := by
      unfold Vt.step
      dsimp only
      rw [Vt.ps_abortUtf8, hw]
    rw [hs]
    have e :
      ((v.resume 0x1B).abortUtf8 0x1B).stepGround 0x1B =
        { (v.resume 0x1B).abortUtf8 0x1B with pstate := .esc } := by
      unfold Vt.stepGround
      rw [ite_eq_left (by decide)]
    rw [e]
    exact (Render.modes_abortUtf8 _ _).trans hr

/-- …and so do ESC and `[`, which open a fresh collector. -/
theorem esc_open_modes (v : Vt) : ((v.step 0x1B).step 0x5B).modes = v.modes := by
  rw [← esc_modes v]
  obtain ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩⟩ := step_esc_any v
  · rw [Render.step_of_esc_quiet 0x5B he hz]
    rfl
  · rw [Render.step_of_osc_quiet 0x5B he hz, stepOsc_esc _ _ (x := 0x5B) (by decide)]
    rfl
  · rw [step_of_str 0x5B he, Render.abortUtf8_of_uz 0x5B hz,
      stepStr_esc _ _ (x := 0x5B) (by decide)]
    rfl

/-- `?` in a fresh collector marks it private. -/
theorem priv_step {w : Vt} (hg : w.pstate = .csi {}) (hu : w.u8need = 0) :
    w.step 0x3F = { w with pstate := .csi ({ priv := 0x3F } : CsiState) } := by
  rw [Render.step_of_csi_quiet 0x3F hg hu]
  suffices h :
    w.stepCsi ({} : CsiState) 0x3F = { w with pstate := .csi ({ priv := 0x3F } : CsiState) }
    by
    rw [h]
    exact settle_of_ps _ (by simp)
  unfold Vt.stepCsi
  rw [show fold (0x3F : UInt8) = 0x3F by decide, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide), CsiState.mark_fresh]

/-- `$ p` ends a collected CSI as `csiInterEnd` does. -/
theorem dollar_p_feed_eq {w : Vt} {s : CsiState} (hg : w.pstate = .csi s) (hu : w.u8need = 0) :
    w.feed [0x24, 0x70] =
      { Vt.csiInterEnd { w with pstate := .csi (s.withInter 0x24) } (s.withInter 0x24) 0x70 with
        last := none } := by
  show (w.step 0x24).step 0x70 = _
  rw [Render.step_of_csi_quiet 0x24 hg hu]
  have h1 : w.stepCsi s 0x24 = { w with pstate := .csi (s.withInter 0x24) } := by
    unfold Vt.stepCsi
    rw [show fold (0x24 : UInt8) = 0x24 by decide, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  have hi : ((s.withInter 0x24).inter != 0) = true := by
    unfold CsiState.withInter
    split <;> rfl
  rw [h1, settle_of_ps _ (by simp), Render.step_of_csi_quiet 0x70 rfl (by simpa using hu)]
  have h2 :
    Vt.stepCsi { w with pstate := .csi (s.withInter 0x24) } (s.withInter 0x24) 0x70 =
      Vt.csiInterEnd { w with pstate := .csi (s.withInter 0x24) } (s.withInter 0x24) 0x70 := by
    unfold Vt.stepCsi
    rw [show fold (0x70 : UInt8) = 0x70 by decide, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide), ite_eq_left hi]
  rw [h2]
  refine settle_false ?_ ?_
  · unfold Vt.csiInterEnd Vt.softReset
    dsimp only
    split <;> rfl
  · rw [un_csiInterEnd]
    exact hu

/-- A sequence with an intermediate byte keeps whether an update is open. -/
theorem sync_csiInterEnd (w : Vt) (s : CsiState) (f : UInt8) :
    (w.csiInterEnd s f).modes.synchronized = w.modes.synchronized := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- `$ p` keeps whether an update is open. -/
theorem sync_dollar_p {x : Vt} {s : CsiState} (hg : x.pstate = .csi s) (hu : x.u8need = 0) :
    (x.feed [0x24, 0x70]).modes.synchronized = x.modes.synchronized := by
  rw [dollar_p_feed_eq hg hu]
  exact sync_csiInterEnd _ _ _

/-- **DECRQM of 2026 keeps whether an update is open**, from any terminal. -/
theorem syncAsk_sync (v : Vt) :
    (v.feed Render.syncAsk).modes.synchronized = v.modes.synchronized := by
  obtain ⟨hz, hp⟩ := esc_open_csi v
  have hm := esc_open_modes v
  rw [show Render.syncAsk = [0x1B, 0x5B] ++ [0x3F] ++ [0x32, 0x30, 0x32, 0x36] ++ [0x24, 0x70] from
      rfl,
    Vt.feed_append, Vt.feed_append, Vt.feed_append, Render.feed2 v 0x1B 0x5B]
  generalize (v.step 0x1B).step 0x5B = w at hz hp hm
  rw [Render.feed1 w 0x3F, priv_step hp hz]
  obtain ⟨s', hs', -, -⟩ :=
    Render.csi_param_run_marks [0x32, 0x30, 0x32, 0x36] (v :=
      { w with pstate := .csi ({ priv := 0x3F } : CsiState) }) rfl hz
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> decide)
  rw [hs']
  have key :=
    sync_dollar_p (x :=
      { { w with pstate := .csi ({ priv := 0x3F } : CsiState) } with pstate := .csi s' }) (s := s')
      rfl hz
  exact key.trans (congrArg Modes.synchronized hm)

end Terminal.Vt.Conform

namespace Terminal.Mediation

open Terminal.Vt

/-- DECRQM of 2026 as a token: `Render.syncAsk`'s. -/
abbrev syncAsked : Stream.Token := .seq [0x3F, 0x32, 0x30, 0x32, 0x36] [0x24] 0x70

/-- At a terminal with no synchronized update open, DECRQM of 2026 is answered with the mode
reset, `Render.syncReset`. -/
theorem syncAsked_reply (s : Stream.Seen) (h : s.modes.synchronized = false) :
    syncAsked.reply versionNumber s = Render.syncReset := by
  have hc :
    2 + [(0x3F : UInt8), 0x32, 0x30, 0x32, 0x36].length + [(0x24 : UInt8)].length ≤ csiCap := by
    decide
  have hq : (Stream.Csi.read ([0x3F, 0x32, 0x30, 0x32, 0x36] ++ [0x24])).modeAsked 0x70 = true := by
    decide +kernel
  have hv : (Stream.Csi.read ([0x3F, 0x32, 0x30, 0x32, 0x36] ++ [0x24])).value 0 = 2026 := by
    decide +kernel
  have hk : (Stream.Csi.read ([0x3F, 0x32, 0x30, 0x32, 0x36] ++ [0x24])).marker = some 0x3F := by
    decide +kernel
  have hm : Stream.modeState s true 2026 = 2 := by
    simp only [Stream.modeState, h, ↓reduceIte, Bool.false_eq_true]
  simp only [Stream.Token.reply, hc, ↓reduceIte, Stream.csiAnswer, hq, Stream.modeReply, hv, hk]
  rw [show (some (0x3F : UInt8) == some 0x3F) = true from rfl, hm]
  decide +kernel

/-- **After a resize that changes the size, a program that asks whether a synchronized update is
open hears that none is**, as from the client's terminal, resized with the session. -/
theorem resize_ends_update (v : Vt) (cols rows : Nat)
    (resized : clampDim cols ≠ v.colCount ∨ clampDim rows ≠ v.rowCount) :
    (feed (v.resize cols rows) .ground Render.syncAsk).replies = Render.syncReset := by
  have hok : ∀ t ∈ [syncAsked], t.Ok := by
    intro t ht
    rw [List.mem_singleton.mp ht]
    unfold Stream.Token.Ok
    decide
  have h := (stream_sent (v.resize cols rows) [syncAsked] hok).2.1
  have hb : syncAsked.bytes = Render.syncAsk := by decide
  have hf : [syncAsked].flatMap Stream.Token.bytes = Render.syncAsk := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb]
  rw [hf] at h
  rw [h]
  simp only [Stream.replies, hb, List.append_nil]
  apply syncAsked_reply
  simp only [Stream.seenOf, Vt.getModes]
  rw [Conform.syncAsk_sync]
  exact resize_sync v cols rows resized

end Terminal.Mediation
