module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Conform.Screen

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The emulator conforms to the reference

Each sequence of `Vt.Ref.Seq`, fed to a live terminal between control sequences and characters,
changes `screenOf` of it as the reference says: `vt_conforms`, from the parser half
(`Conform/Parse.lean`) and the screen half (`Conform/Screen.lean`). -/

namespace Terminal.Vt.Conform

open Terminal.Vt Terminal.Render

/-- A sequence of the set that is no character. -/
local macro "not_print" : tactic => `(tactic| (intro _ h; cases h))

theorem boundary {v : Vt} (hb : v.atBoundary = true) : v.pstate = .ground ∧ v.u8need = 0 := by
  unfold Vt.atBoundary at hb
  simpa using hb

theorem arg_first {t : CsiState} {n : Nat} {rest : List (Nat × Bool)}
    (h : t.params.toList = (n, false) :: rest) (d : Nat) : t.arg 0 d = if n = 0 then d else n := by
  unfold CsiState.arg
  rcases t with ⟨priv, ⟨l⟩, cur, curSub, haveCur, inter, ignore⟩
  simp only at h
  subst h
  cases n <;> rfl

theorem arg_second {t : CsiState} {a b : Nat} (h : t.params.toList = [(a, false), (b, false)])
    (d : Nat) : t.arg 1 d = if b = 0 then d else b := by
  unfold CsiState.arg
  rcases t with ⟨priv, ⟨l⟩, cur, curSub, haveCur, inter, ignore⟩
  simp only at h
  subst h
  cases b <;> rfl

theorem count_eq (n : Nat) : (if n = 0 then 1 else n) = Ref.count n := rfl

/-- An OSC payload without BEL, ESC, CAN or SUB, within the cap, accumulates. -/
theorem osc_run :
    ∀ (bs : List UInt8) {v : Vt} {acc : Array UInt8},
      v.pstate = .osc acc false →
        v.u8need = 0 →
        (∀ b ∈ bs, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        acc.size + bs.length ≤ 2048 →
        v.feed bs = { v with pstate := .osc (acc ++ bs.toArray) false }
  | [], v, acc, hg, _, _, _ => by
    rw [feed_nil]
    rcases v with ⟨⟩
    simp_all
  | b :: bs, v, acc, hg, hu, hb, hcap => by
    rw [feed_cons, step_of_osc_quiet b hg hu]
    have hb1 := hb b (by simp)
    have e : v.stepOsc acc false b = { v with pstate := .osc (acc.push b) false } := by
      unfold Vt.stepOsc
      rw [ite_eq_right (by simp [hb1.2.2.1, hb1.2.2.2]), ite_eq_right (by simp),
        ite_eq_right (by simpa using hb1.1), ite_eq_right (by simpa using hb1.2.1),
        ite_eq_right
          (by
            simp at hcap; omega)]
    rw [e, settle_of_ps _ (by simp),
      osc_run bs (v := { v with pstate := .osc (acc.push b) false }) rfl hu
        (fun b' hb' => hb b' (by simp [hb']))
        (by
          simp at hcap ⊢; omega)]
    simp

/-- An OSC 0 or 2 payload, `0;` or `2;` and valid UTF-8 within `Ref.titleCap` bytes, sets the
title. -/
theorem oscFinish_text (w : Vt) (c : UInt8) (hc : c = 0x30 ∨ c = 0x32) (text : String)
    (hle : text.utf8ByteSize ≤ Ref.titleCap) :
    w.oscFinish (#[] ++ (c :: 0x3B :: text.toUTF8.data.toList).toArray) =
      { w with
        pstate := .ground, title := text } := by
  have hd : Cut.title text.toByteArray.data.toList = some text := Cut.title_toUTF8 hle
  unfold Vt.oscFinish
  rcases hc with rfl | rfl
  · simp
    rw [hd]
  · simp
    rw [hd]

theorem title_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (both : Bool)
    (text : String) (hs : (Ref.Seq.title both text).Ok) :
    v.feed (Ref.Seq.title both text).bytes =
      { v with
        title := text, last := none } := by
  obtain ⟨hb, hcap⟩ := hs
  simp only [Ref.Seq.bytes]
  rw [show
      [0x1B, 0x5D, if both = true then (0x30 : UInt8) else 0x32, 0x3B] ++ text.toUTF8.data.toList ++
          [0x07] =
        [0x1B, 0x5D] ++
          (((if both = true then (0x30 : UInt8) else 0x32) :: 0x3B :: text.toUTF8.data.toList) ++
            [0x07])
      from by simp]
  rw [feed_append, feed_cons, esc_step_eq hg hu, feed_cons, feed_nil,
    step_of_esc_quiet (v := { v with pstate := .esc }) 0x5D rfl hu]
  rw [show Vt.stepEsc { v with pstate := .esc } 0x5D = { v with pstate := .osc #[] false } from rfl,
    settle_of_ps _ (by simp), feed_append,
    osc_run _ (v := { v with pstate := .osc #[] false }) (acc := #[]) rfl hu
      (by
        intro b hb'
        simp only [List.mem_cons] at hb'
        rcases hb' with rfl | rfl | hb'
        · split <;> decide
        · decide
        · exact hb b hb')
      (by
        have hl : text.toUTF8.data.size = text.utf8ByteSize := rfl
        have hc : Ref.titleCap = 2042 := rfl
        simp only [List.length_cons, Array.length_toList, Array.size_empty]; omega)]
  rw [show ∀ w : Vt, w.feed [0x07] = w.step 0x07 from fun _ => rfl,
    step_of_osc_quiet (v := { v with pstate := .osc _ false }) 0x07 rfl hu]
  unfold Vt.stepOsc
  rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (by decide),
    oscFinish_text _ _ (by cases both <;> simp) text hcap, settle_false (by rfl) (by exact hu)]
  rw [← hg]

/-- A one-parameter CSI from a quiet ground state: the dispatch of a collector whose first
argument reads as the parameter. -/
theorem csi1 {v : Vt} (n : Nat) (final : UInt8) (hn : n ≤ 65535) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0 ∧
        t.ignore = false ∧
        (∀ d, t.arg 0 d = if n = 0 then d else n) ∧
        v.feed (Ref.csi [n] final) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  obtain ⟨t, p, hp, hi, hpar, hf⟩ :=
    csi_codes_feed [n] final (by simp) (by simp) (by simpa using hn) h1 h2 hg hu
  exact ⟨t, p, hp, hi, fun d => arg_first (rest := []) (by simpa using hpar) d, hf⟩

theorem csi2 {v : Vt} (a b : Nat) (final : UInt8) (ha : a ≤ 65535) (hb : b ≤ 65535)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0 ∧
        t.ignore = false ∧
        (∀ d, t.arg 0 d = if a = 0 then d else a) ∧
        (∀ d, t.arg 1 d = if b = 0 then d else b) ∧
        v.feed (Ref.csi [a, b] final) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  obtain ⟨t, p, hp, hi, hpar, hf⟩ :=
    csi_codes_feed [a, b] final (by simp) (by simp)
      (by
        simp; omega)
      h1 h2 hg hu
  exact
    ⟨t, p, hp, hi, fun d => arg_first (rest := [(b, false)]) (by simpa using hpar) d, fun d =>
      arg_second (by simpa using hpar) d, hf⟩

theorem sgr_le (b : Ref.Sgr) : ∀ n ∈ b.params, n ≤ 65535 := by
  intro n hn
  cases b with
  | fg8 i
  | bg8 i =>
    simp [Ref.Sgr.params] at hn; omega
  | fg256 i
  | bg256 i =>
    have := i.toNat_lt; simp [Ref.Sgr.params] at hn; omega
  | fgRgb r g b
  | bgRgb r g b =>
    have := r.toNat_lt; have := g.toNat_lt; have := b.toNat_lt
    simp [Ref.Sgr.params] at hn; omega
  | _ =>
    simp [Ref.Sgr.params] at hn; omega

/-- SCOSC with a parameter dispatches to nothing. -/
theorem scoscParams_none {v : Vt} {t : CsiState} {p : PState} (ps : List Nat) (hps : ps ≠ [])
    (hi : t.ignore = false) (hpv : t.priv = 0)
    (hpar : t.params.toList = ps.map fun n => (n, false)) :
    Vt.csiDispatch { v with pstate := p } t 0x73 = { v with pstate := p } := by
  have hne : t.params.isEmpty = false := by
    rw [← Array.isEmpty_toList, hpar]
    cases ps with
    | nil => exact absurd rfl hps
    | cons a as => rfl
  unfold Vt.csiDispatch
  rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
  show (if (t.priv == 0x3F) = true then _ else if t.params.isEmpty = true then _ else _) = _
  rw [ite_eq_right (by simp [hpv]), ite_eq_right (by simp [hne])]

/-- SCORC dispatches to DECRC's restore, whatever its parameters. -/
theorem scorc_restores {v : Vt} {t : CsiState} {p : PState} (hi : t.ignore = false)
    (hpv : t.priv = 0) :
    Vt.csiDispatch { v with pstate := p } t 0x75 = Vt.restoreCursor { v with pstate := p } := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
  rfl

/-! ## The sequences that need more than one step -/

theorem sco_bare (w : Vt) :
    Vt.csiDispatch w {} 0x73 = w.saveCursor ∧ Vt.csiDispatch w {} 0x75 = w.restoreCursor :=
  ⟨rfl, rfl⟩

theorem conf_set {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (m : Ref.Mode) (on : Bool) (hs : (Ref.Seq.set m on).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.set m on).bytes))
      (Ref.Seq.apply (screenOf v) (.set m on)) := by
  have hn : m.number ≤ 65535 := by
    cases m with
    | mouse n => rcases hs with h | h | h | h | ⟨h, -⟩ <;> (subst h; decide)
    | encoding e =>
      cases e <;>
        first
        | exact absurd rfl hs
        | decide
    | _ => decide
  obtain ⟨t, p, hpv, hi, hpar, he⟩ :=
    csi_priv_feed m.number (if on then 0x68 else 0x6C) hn (by split <;> decide)
      (by split <;> decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  have hset :
    ∀ (w : Vt), Vt.csiDispatch w t (if on then 0x68 else 0x6C) = w.setMode true m.number on := by
    intro w
    unfold Vt.csiDispatch
    rw [ite_eq_right (by cases on <;> simp [hi, CsiState.takes, hpv])]
    cases on
    · show Vt.setModes w (t.priv == 0x3F) t.params.toList false = _
      rw [hpar, hpv]; rfl
    · show Vt.setModes w (t.priv == 0x3F) t.params.toList true = _
      rw [hpar, hpv]; rfl
  rw [hset]
  cases m with
  | cursor => exact same_refl _
  | wrap => exact same_refl _
  | paste => exact same_refl _
  | sync => exact same_refl _
  | keys => exact same_refl _
  | reverse => exact same_refl _
  | blink => exact same_refl _
  | focus => exact same_refl _
  | origin =>
    refine same_of_eq ((moveTo_eq _ _ _).trans ?_)
    cases on <;> rfl
  | mouse n =>
    rcases hs with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
    all_goals exact same_refl _
  | encoding e =>
    cases e
    · exact absurd rfl hs
    all_goals exact same_refl _
  | alt =>
    cases on
    · exact leaveAlt_ok (facts_pstate hf p)
    · exact enterAlt_ok (facts_pstate hf p)
  | altScreen =>
    cases on
    · exact toMain_ok (facts_pstate hf p)
    · exact toAlt_ok (facts_pstate hf p)
  | altScreenClear =>
    cases on
    · exact leaveAltClear_ok (facts_pstate hf p)
    · exact toAlt_ok (facts_pstate hf p)

theorem conf_sgr {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (attrs : List Ref.Sgr) (hs : (Ref.Seq.sgr attrs).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.sgr attrs).bytes))
      (Ref.Seq.apply (screenOf v) (.sgr attrs)) := by
  cases attrs with
  | nil =>
    rw [Ref.Seq.bytes, List.flatMap_nil, csi_bare_feed _ (by decide) (by decide) hg hu]
    refine same_ground_last (by not_print) ?_
    exact same_pen (facts_pstate hf (.csi {})) _ _ rfl rfl rfl rfl
  | cons a
    as =>
    have hne : (a :: as).flatMap Ref.Sgr.params ≠ [] := by
      rw [List.flatMap_cons]; cases a <;> simp [Ref.Sgr.params]
    have hle : ∀ n ∈ (a :: as).flatMap Ref.Sgr.params, n ≤ 65535 := by
      intro n hn
      simp only [List.mem_flatMap] at hn
      obtain ⟨b, _, hb⟩ := hn
      exact sgr_le b n hb
    obtain ⟨t, p, hpv, hi, hpar, he⟩ :=
      csi_codes_feed _ 0x6D hne hs hle (by decide) (by decide) hg hu
    rw [Ref.Seq.bytes, he]
    refine same_ground_last (by not_print) ?_
    have hd :
      Vt.csiDispatch { v with pstate := p } t 0x6D =
        { v with
          pstate := p, pen := (a :: as).foldl Ref.Sgr.apply v.pen } := by
      unfold Vt.csiDispatch
      rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
      show Vt.applySgr _ t.params.toList = _
      rw [hpar]
      unfold Vt.applySgr
      simp only [List.isEmpty_iff, List.map_eq_nil_iff, hne, ↓reduceIte, go_attrs]
    rw [hd]
    exact same_pen (facts_pstate hf p) _ _ rfl rfl rfl rfl

/-- DECSTBM's bytes, from a quiet ground state, are one dispatch of a sequence whose parameters
read as its top and bottom, the bare `CSI r` of a top and a bottom of 0 among them. -/
theorem stbm_feed {v : Vt} (a b : Nat) (ha : a ≤ 65535) (hb : b ≤ 65535) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0 ∧
        t.ignore = false ∧
        (∀ d, t.arg 0 d = if a = 0 then d else a) ∧
        (∀ d, t.arg 1 d = if b = 0 then d else b) ∧
        v.feed (Ref.Seq.decstbm a b).bytes =
          { Vt.csiDispatch { v with pstate := p } t 0x72 with
            pstate := .ground, last := none } := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact
      ⟨{}, .csi {}, rfl, rfl, fun _ => rfl, fun _ => rfl,
        csi_bare_feed 0x72 (by decide) (by decide) hg hu⟩
  · rw [Ref.Seq.bytes, ite_eq_right h0]
    exact csi2 a b 0x72 ha hb (by decide) (by decide) hg hu

theorem conf_decstbm {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (a b : Nat)
    (hs : (Ref.Seq.decstbm a b).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.decstbm a b).bytes))
      (Ref.Seq.apply (screenOf v) (.decstbm a b)) := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨t, p, hpv, hi, ha, hb2, he⟩ := stbm_feed a b h1 h2 hg hu
  rw [he]
  refine same_ground_last (by not_print) ?_
  have hd :
    Vt.csiDispatch { v with pstate := p } t 0x72 =
      if
          Ref.count a - 1 < min (if b = 0 then v.rows else b) v.rows - 1 ∧
            min (if b = 0 then v.rows else b) v.rows - 1 < v.rows then
        Vt.moveTo
          { v with
            pstate := p, top := Ref.count a - 1,
            bot := min (if b = 0 then v.rows else b) v.rows - 1 }
          0 0
      else { v with pstate := p } := by
    rw [csiDispatch_stbm _ t hi hpv, ha 1, hb2 (VtRec.rows { v with pstate := p }), count_eq]
    by_cases hc :
      Ref.count a - 1 < min (if b = 0 then v.rows else b) v.rows - 1 ∧
        min (if b = 0 then v.rows else b) v.rows - 1 < v.rows
    · rw [ite_eq_left (by simpa using hc), ite_eq_left hc]
    · rw [ite_eq_right (by simpa using hc), ite_eq_right hc]
  rw [hd]
  simp only [Ref.Seq.act]
  by_cases hc : Ref.count a - 1 < min (if b = 0 then v.rows else b) v.rows - 1
  · rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_left hc]
    refine same_of_eq ((moveTo_eq _ _ _).trans ?_)
    simp [Ref.Screen.home, Ref.Screen.rowAt, Ref.count]
  · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc]
    exact same_refl _

theorem conf_rep {v : Vt} (hf : Facts v)
    (hl : ∀ c, v.last = some c → Render.Printable c ∧ Ref.width c = 1) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) (n : Nat) (hs : (Ref.Seq.rep n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.rep n).bytes)) (Ref.Seq.apply (screenOf v) (.rep n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x62 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  exact rep_ok (facts_pstate hf p) hl n t hi hpv ha

theorem conf_decstr {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    Ref.Same (screenOf (v.feed Ref.Seq.decstr.bytes)) (Ref.Seq.apply (screenOf v) .decstr) := by
  rw [Ref.Seq.bytes, decstr_feed hg hu]
  refine same_ground_last (by not_print) ?_
  exact same_pen hf _ _ rfl rfl rfl rfl

theorem conf_ris {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    Ref.Same (screenOf (v.feed Ref.Seq.ris.bytes)) (Ref.Seq.apply (screenOf v) .ris) := by
  rw [Ref.Seq.bytes, esc_feed_ground 0x63 hg hu rfl rfl]
  refine same_last (by not_print) ?_
  exact ris_ok (facts_pstate hf .esc)

theorem conf_designate {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (g1 gr : Bool) :
    Ref.Same (screenOf (v.feed (Ref.Seq.designate g1 gr).bytes))
      (Ref.Seq.apply (screenOf v) (.designate g1 gr)) := by
  have he :
    (Ref.Seq.designate g1 gr).bytes =
      escCharset (if g1 then 0x29 else 0x28) (if gr then 0x30 else 0x42) :=
    rfl
  rw [he,
    charset_feed_eq _ _ (by cases g1 <;> decide) (by cases gr <;> decide) (by cases gr <;> decide)
      hg hu,
    apply_of_ne (q := .designate g1 gr) _ (by not_print)]
  cases g1 <;> cases gr <;> exact same_refl _

theorem conf_shift {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (out : Bool) :
    Ref.Same (screenOf (v.feed (Ref.Seq.shift out).bytes))
      (Ref.Seq.apply (screenOf v) (.shift out)) := by
  rw [Ref.Seq.bytes, shift_feed_eq out hg hu, apply_of_ne (q := .shift out) _ (by not_print)]
  exact same_refl _

theorem conf_scosc {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ps : List Nat)
    (hs : (Ref.Seq.scosc ps).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.scosc ps).bytes))
      (Ref.Seq.apply (screenOf v) (.scosc ps)) := by
  obtain ⟨hlen, hle⟩ := hs
  by_cases hps : ps = []
  · subst hps
    rw [Ref.Seq.bytes, csi_bare_feed _ (by decide) (by decide) hg hu, (sco_bare _).1]
    refine same_ground_last (by not_print) ?_
    exact same_of_eq (saveCursor_ok { v with pstate := .csi {} })
  · obtain ⟨t, p, hpv, hi, hpar, he⟩ :=
      csi_codes_feed ps 0x73 hps hlen hle (by decide) (by decide) hg hu
    rw [Ref.Seq.bytes, he]
    refine same_ground_last (by not_print) ?_
    rw [scoscParams_none ps hps hi hpv hpar,
      show Ref.Seq.act (screenOf v) (.scosc ps) = screenOf v from ite_eq_right hps]
    exact same_refl _

theorem conf_scorc {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (ps : List Nat) (hs : (Ref.Seq.scorc ps).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.scorc ps).bytes))
      (Ref.Seq.apply (screenOf v) (.scorc ps)) := by
  obtain ⟨hlen, hle⟩ := hs
  by_cases hps : ps = []
  · subst hps
    rw [Ref.Seq.bytes, csi_bare_feed _ (by decide) (by decide) hg hu, (sco_bare _).2]
    refine same_ground_last (by not_print) ?_
    exact restoreCursor_ok (w := { v with pstate := .csi {} }) (facts_pstate hf (.csi {}))
  · obtain ⟨t, p, hpv, hi, -, he⟩ :=
      csi_codes_feed ps 0x75 hps hlen hle (by decide) (by decide) hg hu
    rw [Ref.Seq.bytes, he]
    refine same_ground_last (by not_print) ?_
    rw [scorc_restores hi hpv]
    exact restoreCursor_ok (w := { v with pstate := p }) (facts_pstate hf p)

/-- XTSAVE's dispatch of parameters `ns` saves each in turn, from the modes it leaves alone. -/
theorem foldl_saveMode (ns : List Nat) (w : Vt) :
    (ns.map fun n => (n, false)).foldl (fun w (p : Nat × Bool) => w.saveMode p.1) w =
      { w with slots := ns.foldl (Ref.saveSlot w.modes) w.slots } := by
  induction ns generalizing w with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    rfl

theorem conf_save {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ns : List Nat)
    (hs : (Ref.Seq.save ns).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.save ns).bytes))
      (Ref.Seq.apply (screenOf v) (.save ns)) := by
  obtain ⟨hlen, hle⟩ := hs
  by_cases hps : ns = []
  · subst hps
    rw [Ref.Seq.bytes, csi_priv_bare_feed 0x73 (by decide) (by decide) hg hu]
    refine same_ground_last (by not_print) ?_
    exact same_refl _
  · obtain ⟨t, p, hpv, hi, hpar, he⟩ :=
      csi_priv_codes_feed ns 0x73 hps hlen hle (by decide) (by decide) hg hu
    rw [Ref.Seq.bytes, he]
    refine same_ground_last (by not_print) ?_
    have hd :
      Vt.csiDispatch { v with pstate := p } t 0x73 =
        { v with
          pstate := p, slots := ns.foldl (Ref.saveSlot v.modes) v.slots } := by
      unfold Vt.csiDispatch
      rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
      show (if (t.priv == 0x3F) = true then _ else _) = _
      rw [ite_eq_left (by simp [hpv]), hpar, foldl_saveMode]
    rw [hd]
    exact same_refl _

theorem conf_underline {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (k : Nat) (hs : (Ref.Seq.underlineStyle k).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.underlineStyle k).bytes))
      (Ref.Seq.apply (screenOf v) (.underlineStyle k)) := by
  rw [Ref.Seq.bytes, underline_feed k hs hg hu]
  refine same_ground_last (w := { v with pen := Vt.sgrSub v.pen 4 k }) (by not_print) ?_
  rw [sgrSub_four]
  exact same_pen hf _ _ rfl rfl rfl rfl

theorem conf_cuu {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.cuu n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.cuu n).bytes)) (Ref.Seq.apply (screenOf v) (.cuu n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x41 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact same_of_eq (moveRel_up (facts_pstate hf p) _)

theorem conf_cud {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.cud n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.cud n).bytes)) (Ref.Seq.apply (screenOf v) (.cud n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x42 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact same_of_eq (moveRel_down (facts_pstate hf p) _)

theorem conf_cuf {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.cuf n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.cuf n).bytes)) (Ref.Seq.apply (screenOf v) (.cuf n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x43 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact same_of_eq (moveRel_right (facts_pstate hf p) _)

theorem conf_cub {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.cub n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.cub n).bytes)) (Ref.Seq.apply (screenOf v) (.cub n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x44 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact same_of_eq (moveRel_left (facts_pstate hf p) _)

theorem conf_il {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.il n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.il n).bytes)) (Ref.Seq.apply (screenOf v) (.il n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x4C hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact insertLines_ok (facts_pstate hf p) n

theorem conf_dl {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.dl n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.dl n).bytes)) (Ref.Seq.apply (screenOf v) (.dl n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x4D hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact deleteLines_ok (facts_pstate hf p) n

theorem conf_su {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.su n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.su n).bytes)) (Ref.Seq.apply (screenOf v) (.su n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x53 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  unfold Vt.repeatAtMost
  have hf' := facts_pstate hf p
  exact (repeat_scrollUp_ok hf'.shape hf'.topLe hf'.botLt hf'.sbLe _).1

theorem conf_sd {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.sd n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.sd n).bytes)) (Ref.Seq.apply (screenOf v) (.sd n)) := by
  have hn : n ≤ 65535 := hs
  obtain ⟨t, p, hpv, hi, hpar, he⟩ :=
    csi_codes_feed [n] 0x54 (by simp) (by simp) (by simpa using hn) (by decide) (by decide) hg hu
  have ha := fun d => arg_first (rest := []) (by simpa using hpar) d
  have hsz : t.params.size ≤ 1 := by
    have := congrArg List.length hpar
    simp at this
    omega
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ite_eq_left hsz, ha 1, count_eq]
  unfold Vt.repeatAtMost
  have hf' := facts_pstate hf p
  exact (repeat_scrollDown_ok hf'.shape hf'.topLe hf'.botLt _).1

theorem conf_ich {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.ich n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.ich n).bytes)) (Ref.Seq.apply (screenOf v) (.ich n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x40 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact insertChars_ok (facts_pstate hf p) n

theorem conf_dch {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.dch n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.dch n).bytes)) (Ref.Seq.apply (screenOf v) (.dch n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x50 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact deleteChars_ok (facts_pstate hf p) n

theorem conf_ech {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.ech n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.ech n).bytes)) (Ref.Seq.apply (screenOf v) (.ech n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x58 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact eraseChars_ok (facts_pstate hf p) n

theorem conf_cha {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.cha n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.cha n).bytes)) (Ref.Seq.apply (screenOf v) (.cha n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x47 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  exact same_refl _

theorem conf_ed {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (m : Fin 3) :
    Ref.Same (screenOf (v.feed (Ref.Seq.ed m).bytes)) (Ref.Seq.apply (screenOf v) (.ed m)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 m.val 0x4A (by omega) (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 0, show (if m.val = 0 then 0 else m.val) = m.val by split <;> omega]
  show Ref.Same (screenOf (if m.val ≤ 2 then _ else _)) _
  rw [ite_eq_left (show m.val ≤ 2 by omega)]
  exact eraseScreen_ok (facts_pstate hf p) m

theorem conf_el {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (m : Fin 3) :
    Ref.Same (screenOf (v.feed (Ref.Seq.el m).bytes)) (Ref.Seq.apply (screenOf v) (.el m)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 m.val 0x4B (by omega) (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 0, show (if m.val = 0 then 0 else m.val) = m.val by split <;> omega]
  show Ref.Same (screenOf (if m.val ≤ 2 then _ else _)) _
  rw [ite_eq_left (show m.val ≤ 2 by omega)]
  exact eraseLine_ok (facts_pstate hf p) m

theorem conf_vpa {v : Vt} (hf : Facts v) (hg : v.pstate = .ground) (hu : v.u8need = 0) (n : Nat)
    (hs : (Ref.Seq.vpa n).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.vpa n).bytes)) (Ref.Seq.apply (screenOf v) (.vpa n)) := by
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 n 0x64 hs (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, count_eq]
  refine same_of_eq ((moveTo_eq { v with pstate := p } _ _).trans ?_)
  rw [Nat.min_eq_left
      (by
        have := hf.curX; simp; omega)]
  rfl

theorem conf_cup {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (row col : Nat)
    (hs : (Ref.Seq.cup row col).Ok) :
    Ref.Same (screenOf (v.feed (Ref.Seq.cup row col).bytes))
      (Ref.Seq.apply (screenOf v) (.cup row col)) := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨t, p, hpv, hi, ha, hb2, he⟩ := csi2 row col 0x48 h1 h2 (by decide) (by decide) hg hu
  rw [Ref.Seq.bytes, he]
  refine same_ground_last (by not_print) ?_
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 1, hb2 1, count_eq, count_eq]
  exact same_of_eq (moveTo_eq { v with pstate := p } _ _)

theorem conf_keypad {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (on : Bool) :
    Ref.Same (screenOf (v.feed (Ref.Seq.keypad on).bytes))
      (Ref.Seq.apply (screenOf v) (.keypad on)) := by
  cases on
  · rw [show (Ref.Seq.keypad false).bytes = [0x1B, 0x3E] from rfl,
      esc_feed_ground 0x3E hg hu rfl hu]
    refine same_last (by not_print) ?_
    exact same_refl _
  · rw [show (Ref.Seq.keypad true).bytes = [0x1B, 0x3D] from rfl, esc_feed_ground 0x3D hg hu rfl hu]
    refine same_last (by not_print) ?_
    exact same_refl _

/-- **The emulator conforms.** -/
theorem conforms {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) (s : Ref.Seq)
    (hp : Ref.Plain Vt.colCount Vt.rowCount Vt.getRow Vt.getModes Vt.repeats v s) (hs : s.Ok)
    (hk :
      PadsKept Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds stick v) :
    Ref.Same (screenOf (v.feed s.bytes)) (Ref.Seq.apply (screenOf v) s) := by
  have hf := facts_of_live hv hp hk
  obtain ⟨hg, hu⟩ := boundary hb
  cases s with
  | print c =>
    obtain ⟨h1, h2⟩ := hs
    rw [Ref.Seq.bytes, ← utf8_eq_utf8EncodeChar, utf8_feed_any_acc c h1 hg hu]
    split
    · exact print_ok hf c h1 h2 (same_refl _)
    · have hf' : Facts { v with u8acc := 0 } := { hf with }
      exact print_ok hf' c h1 h2 (same_refl (screenOf v))
  | cr =>
    rw [Ref.Seq.bytes, ctl_feed _ (by decide) (by decide) hg hu]
    refine same_last (by not_print) ?_
    exact same_refl _
  | lf =>
    rw [Ref.Seq.bytes, ctl_feed _ (by decide) (by decide) hg hu]
    refine same_last (by not_print) ?_
    exact lineFeed_ok hf
  | bs =>
    rw [Ref.Seq.bytes, ctl_feed _ (by decide) (by decide) hg hu]
    refine same_last (by not_print) ?_
    exact same_of_eq (backspace_ok v)
  | ht =>
    rw [Ref.Seq.bytes, ctl_feed _ (by decide) (by decide) hg hu]
    refine same_last (by not_print) ?_
    exact same_of_eq (tab_ok v)
  | bel =>
    rw [Ref.Seq.bytes, ctl_feed _ (by decide) (by decide) hg hu]
    refine same_last (by not_print) ?_
    exact same_refl _
  | cuu n => exact conf_cuu hf hg hu n hs
  | cud n => exact conf_cud hf hg hu n hs
  | cuf n => exact conf_cuf hf hg hu n hs
  | cub n => exact conf_cub hf hg hu n hs
  | il n => exact conf_il hf hg hu n hs
  | dl n => exact conf_dl hf hg hu n hs
  | su n => exact conf_su hf hg hu n hs
  | sd n => exact conf_sd hf hg hu n hs
  | ich n => exact conf_ich hf hg hu n hs
  | dch n => exact conf_dch hf hg hu n hs
  | ech n => exact conf_ech hf hg hu n hs
  | ed m => exact conf_ed hf hg hu m
  | el m => exact conf_el hf hg hu m
  | cha n => exact conf_cha hg hu n hs
  | vpa n => exact conf_vpa hf hg hu n hs
  | cup row col => exact conf_cup hg hu row col hs
  | ind =>
    rw [Ref.Seq.bytes,
      esc_feed_ground 0x44 hg hu rfl ((un_lineFeed { v with pstate := .esc }).trans hu)]
    refine same_last (by not_print) ?_
    exact lineFeed_ok (facts_pstate hf .esc)
  | nel =>
    rw [Ref.Seq.bytes,
      esc_feed_ground 0x45 hg hu rfl
        ((un_lineFeed (Vt.carriageReturn { v with pstate := .esc })).trans hu)]
    refine same_last (by not_print) ?_
    exact lineFeed_ok (facts_pstate hf .esc).cr
  | ri =>
    rw [Ref.Seq.bytes,
      esc_feed_ground 0x4D hg hu rfl ((un_reverseIndex { v with pstate := .esc }).trans hu)]
    refine same_last (by not_print) ?_
    exact reverseIndex_ok (facts_pstate hf .esc)
  | decsc =>
    rw [Ref.Seq.bytes, esc_feed_ground 0x37 hg hu rfl hu]
    refine same_last (by not_print) ?_
    exact same_refl _
  | decrc =>
    rw [Ref.Seq.bytes, esc_feed_ground 0x38 hg hu rfl hu]
    refine same_last (by not_print) ?_
    exact restoreCursor_ok (facts_pstate hf .esc)
  | title both
    text =>
    rw [title_feed hg hu both text hs, apply_of_ne (q := .title both text) _ (by not_print)]
    exact same_refl _
  | set m on => exact conf_set hf hg hu m on hs
  | sgr attrs => exact conf_sgr hf hg hu attrs hs
  | decstbm a b => exact conf_decstbm hg hu a b hs
  | rep n => exact conf_rep hf (hp.2.2.resolve_right fun h => h n rfl) hg hu n hs
  | decstr => exact conf_decstr hf hg hu
  | ris => exact conf_ris hf hg hu
  | designate g1 gr => exact conf_designate hg hu g1 gr
  | shift out => exact conf_shift hg hu out
  | scosc ps => exact conf_scosc hg hu ps hs
  | scorc ps => exact conf_scorc hf hg hu ps hs
  | underlineStyle k => exact conf_underline hf hg hu k hs
  | sub =>
    rw [Ref.Seq.bytes, ctl_feed _ (by decide) (by decide) hg hu]
    refine same_last (by not_print) ?_
    rw [show v.ctl 0x1A = v.print '\u2426' from by
        unfold Vt.ctl; rfl]
    exact print_ok hf _ (by decide) (by decide +kernel) (same_refl _)
  | format
    c =>
    rw [Ref.Seq.bytes, ← utf8_eq_utf8EncodeChar, utf8_feed_any_acc c (format_printable hs) hg hu,
      ite_eq_right
        (by
          have := format_ge hs; omega),
      print_format (u := { v with u8acc := 0 }) hs
        (renderable_congr (renderable_of_liveReachable hv) rfl rfl rfl rfl rfl)]
    refine same_last (by not_print) ?_
    have hf' : Facts { v with u8acc := 0 } := { hf with }
    exact printMark_ok hf' c (same_refl (screenOf v))
  | keypad on => exact conf_keypad hg hu on
  | shape
    k =>
    rw [Ref.Seq.bytes, dec_eq_digits,
      show [0x1B, 0x5B] ++ digits k.val ++ [0x20, 0x71] = shapeAnsi k.val from by
        simp [shapeAnsi, csiB],
      shape_feed_eq k hg hu]
    refine
      same_last (w :=
        { v with
          modes :=
            { v.modes with
              cursorShape := k, cursorBlink := k.val == 0 || k.val % 2 == 1 } })
        (by not_print) ?_
    exact same_refl _
  | save ns => exact conf_save hg hu ns hs

/-- A terminal whose cells are one column wide, with insert mode off and printable ASCII, if any,
for REP to repeat, is plain with every sequence. -/
theorem plain_of_ascii {v : Vt} (s : Ref.Seq)
    (h :
      (∀ y < v.rowCount, ∀ x < v.colCount, ((v.getRow y).getD x default).width = 1) ∧
        v.getModes.insert = false ∧ ∀ c, v.repeats = some c → 0x20 ≤ c.toNat ∧ c.toNat < 0x7F) :
    Ref.Plain Vt.colCount Vt.rowCount Vt.getRow Vt.getModes Vt.repeats v s :=
  ⟨h.1, h.2.1,
    .inl fun c hc =>
      have hb := h.2.2 c hc
      ⟨⟨hb.1, by omega, by omega⟩, charWidth_low c (by omega)⟩⟩

/-- **`vt_conforms` is no weaker than the claim it restated**: its statement gives the old claim's
conclusion of every terminal the old claim covered, one whose cells are one column wide, with
insert mode off and neither G0 nor G1 DEC line drawing, and of every sequence but a REP, which the
old set did not hold, whatever character the terminal holds for REP. -/
theorem conforms_old
    (h :
      ∃ screen : Vt → Ref.Screen,
        (∀ v,
            Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
              Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds
              Vt.savedCursor Vt.stashedCursor sbCap v (screen v)) ∧
          ∀ (v : Vt) (s : Ref.Seq),
            Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v →
              v.atBoundary = true →
              Ref.Plain Vt.colCount Vt.rowCount Vt.getRow Vt.getModes Vt.repeats v s →
              s.Ok → Ref.Same (screen (v.feed s.bytes)) (Ref.Seq.apply (screen v) s)) :
    ∃ screen : Vt → Ref.Screen,
      (∀ v,
          Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
            Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds Vt.savedCursor
            Vt.stashedCursor sbCap v (screen v)) ∧
        ∀ (v : Vt) (s : Ref.Seq),
          Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v →
            v.atBoundary = true →
            ((∀ y < v.rowCount, ∀ x < v.colCount, ((v.getRow y).getD x default).width = 1) ∧
              v.getModes.insert = false ∧ (stick v).g0 = false ∧ (stick v).g1 = false) →
            (∀ n, s ≠ .rep n) →
            s.Ok → Ref.Same (screen (v.feed s.bytes)) (Ref.Seq.apply (screen v) s) :=
  let ⟨screen, hr, hc⟩ := h
  ⟨screen, hr, fun v s hl hb ⟨hw, hi, _⟩ hn ho => hc v s hl hb ⟨hw, hi, .inr hn⟩ ho⟩

/-! ## What linger keeps and skips -/

theorem str_run :
    ∀ (bs : List UInt8) {v : Vt} {sos : Bool},
      v.pstate = .str sos false →
        v.u8need = 0 → (∀ b ∈ bs, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) → v.feed bs = v
  | [], v, _, _, _, _ => rfl
  | b :: bs, v, sos, hg, hu, hb => by
    have hb1 := hb b (by simp)
    rw [feed_cons, step_of_str b hg, abortUtf8_of_uz b hu]
    have e : v.stepStr sos false b = v := by
      unfold Vt.stepStr
      rw [ite_eq_right (by simp [hb1.2.2.1, hb1.2.2.2]), ite_eq_right (by simp),
        ite_eq_right (by simpa using hb1.2.1), ite_eq_right (by simp [hb1.1])]
      rw [← hg]
    rw [e, settle_of_ps _ (by simp [hg])]
    exact str_run bs hg hu fun b' hb' => hb b' (by simp [hb'])

theorem str_feed {v : Vt} {sos : Bool} (intro : List UInt8) (d : List UInt8)
    (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hd : ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A)
    (hi : v.feed intro = { v with pstate := .str sos false }) :
    v.feed (intro ++ d ++ [0x1B, 0x5C]) = { v with last := none } := by
  rw [feed_append, feed_append, hi, str_run d (v := { v with pstate := .str sos false }) rfl hu hd,
    feed_cons, feed_cons, feed_nil, step_of_str (v := { v with pstate := .str sos false }) 0x1B rfl,
    abortUtf8_of_uz (v := { v with pstate := .str sos false }) 0x1B hu]
  unfold Vt.stepStr
  rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (by decide),
    settle_of_ps _ (by simp)]
  rw [step_of_str (v := { v with pstate := .str sos true }) 0x5C rfl,
    abortUtf8_of_uz (v := { v with pstate := .str sos true }) 0x5C hu]
  unfold Vt.stepStr
  rw [ite_eq_right (by decide), ite_eq_left (by simp)]
  unfold Vt.strEscape
  rw [show fold (0x5C : UInt8) = 0x5C by decide, ite_eq_right (by decide), ite_eq_left (by decide),
    prints_of_ps (v := { v with pstate := .str sos true }) 0x5C (by simp),
    settle_false (by rfl) (by exact hu)]
  rw [← hg]

theorem osc_any :
    ∀ (bs : List UInt8) {v : Vt} {acc : Array UInt8},
      v.pstate = .osc acc false →
        v.u8need = 0 →
        (∀ b ∈ bs, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        ∃ extra, v.feed bs = { v with pstate := .osc (acc ++ extra) false }
  | [], v, acc, hg, _, _ =>
    ⟨#[], by
      rw [feed_nil]; rcases v with ⟨⟩; simp_all⟩
  | b :: bs, v, acc, hg, hu, hb => by
    rw [feed_cons, step_of_osc_quiet b hg hu]
    have hb1 := hb b (by simp)
    have e :
      ∃ acc',
        v.stepOsc acc false b = { v with pstate := .osc acc' false } ∧ ∃ ex, acc' = acc ++ ex := by
      unfold Vt.stepOsc
      rw [ite_eq_right (by simp [hb1.2.2.1, hb1.2.2.2]), ite_eq_right (by simp),
        ite_eq_right (by simpa using hb1.1), ite_eq_right (by simpa using hb1.2.1)]
      split
      · exact ⟨acc, rfl, #[], by simp⟩
      · exact ⟨acc.push b, rfl, #[b], by simp⟩
    obtain ⟨acc', e, ex, rfl⟩ := e
    rw [e, settle_of_ps _ (by simp)]
    obtain ⟨extra, he⟩ :=
      osc_any bs (v := { v with pstate := .osc (acc ++ ex) false }) rfl hu
        (fun b' hb' => hb b' (by simp [hb']))
    exact
      ⟨ex ++ extra, by
        rw [he]; simp⟩

theorem keeps {v : Vt} (hb : v.atBoundary = true) (k : Ref.Kept) (hk : k.Ok) :
    v.feed k.bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := boundary hb
  cases k with
  | sixel d =>
    rw [Ref.Kept.bytes, str_feed _ d hg hu hk]
    · rw [feed_cons, esc_step_eq hg hu, feed_cons,
        step_of_esc_quiet (v := { v with pstate := .esc }) 0x50 rfl hu,
        show Vt.stepEsc { v with pstate := .esc } 0x50 = { v with pstate := .str false false } from
          rfl,
        settle_of_ps _ (by simp), feed_cons, feed_nil,
        step_of_str (v := { v with pstate := .str false false }) 0x71 rfl,
        abortUtf8_of_uz (v := { v with pstate := .str false false }) 0x71 hu]
      unfold Vt.stepStr
      rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (by decide),
        ite_eq_right (by decide), settle_of_ps _ (by simp)]
  | apc d =>
    rw [Ref.Kept.bytes, str_feed _ d hg hu hk]
    · rw [feed_cons, esc_step_eq hg hu, feed_cons, feed_nil,
        step_of_esc_quiet (v := { v with pstate := .esc }) 0x5F rfl hu,
        show Vt.stepEsc { v with pstate := .esc } 0x5F = { v with pstate := .str false false } from
          rfl,
        settle_of_ps _ (by simp)]
  | hyperlink p
    u =>
    rw [Ref.Kept.bytes,
      show
        [0x1B, 0x5D, 0x38, 0x3B] ++ p ++ [0x3B] ++ u ++ [0x07] =
          [0x1B, 0x5D] ++ (([0x38, 0x3B] ++ p ++ [0x3B] ++ u) ++ [0x07])
        from by simp]
    rw [feed_append, feed_cons, esc_step_eq hg hu, feed_cons, feed_nil,
      step_of_esc_quiet (v := { v with pstate := .esc }) 0x5D rfl hu]
    rw [show Vt.stepEsc { v with pstate := .esc } 0x5D = { v with pstate := .osc #[] false } from
        rfl,
      settle_of_ps _ (by simp), feed_append]
    rw [show [0x38, 0x3B] ++ p ++ [0x3B] ++ u = [0x38] ++ ([0x3B] ++ p ++ [0x3B] ++ u) from by simp,
      feed_append,
      osc_run [0x38] (v := { v with pstate := .osc #[] false }) (acc := #[]) rfl hu (by decide)
        (by decide)]
    obtain ⟨extra, he⟩ :=
      osc_any ([0x3B] ++ p ++ [0x3B] ++ u) (v :=
        { v with pstate := .osc (#[] ++ [0x38].toArray) false }) (acc := #[] ++ [0x38].toArray) rfl
        hu
        (by
          intro b hb'
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_cons,
            List.mem_append] at hb'
          rcases hb' with h | h | h | h <;>
            first
            | (subst h; decide)
            | exact hk b (by simp [h]))
    rw [he, show ∀ w : Vt, w.feed [0x07] = w.step 0x07 from fun _ => rfl,
      step_of_osc_quiet (v := { v with pstate := .osc _ false }) 0x07 rfl hu]
    unfold Vt.stepOsc
    rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (by decide),
      settle_false (ps_oscFinish _ _)
        (by
          rw [un_oscFinish]; exact hu)]
    unfold Vt.oscFinish
    simp
    exact hg.symm

/-! ## The headline's parts -/

theorem reads_screenOf (v : Vt) :
    Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.getPen Vt.getModes
      Vt.getSlots stick Vt.windowTitle Vt.repeats Vt.scrollback Vt.historyEnds Vt.savedCursor
      Vt.stashedCursor sbCap v (screenOf v) :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [stick], rfl, rfl, rfl, rfl,
    rfl, rfl, fun _ _ => rfl, historyOf_fst v.sb, historyOf_snd v.sb, rfl, rfl, by
    show Option.map _ (Option.map _ v.altGrid) = Option.map _ v.altGrid
    cases v.altGrid <;> rfl⟩

theorem keeps_all {v : Vt} (hb : v.atBoundary = true) (k : Ref.Kept) (hk : k.Ok) :
    (∀ y, (v.feed k.bytes).getRow y = v.getRow y) ∧
      (∀ y, (v.feed k.bytes).rowEnd y = v.rowEnd y) ∧
      (v.feed k.bytes).cursorPos = v.cursorPos ∧
      (v.feed k.bytes).getPen = v.getPen ∧
      (v.feed k.bytes).getModes = v.getModes ∧
      (v.feed k.bytes).getSlots = v.getSlots ∧
      stick (v.feed k.bytes) = stick v ∧
      (v.feed k.bytes).windowTitle = v.windowTitle ∧ (v.feed k.bytes).atBoundary = true := by
  rw [keeps hb k hk]
  exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩

/-- A cell two agreeing screens share. -/
theorem Same.cell_at {a b : Ref.Screen} (h : Ref.Same a b) {x y : Nat} (hy : y < a.rows)
    (hx : x < a.cols) : a.cell x y = b.cell x y := h.2.2.1 y hy x hx

/-- A cell a screen reads from its terminal. -/
theorem Reads.cell_at {V : Type} {colCount rowCount : V → Nat} {getRow : V → Nat → Row}
    {rowEnd : V → Nat → End} {cursorPos : V → Nat × Nat} {getPen : V → Pen} {getModes : V → Modes}
    {getSlots : V → Slots} {stick : V → Sticky} {windowTitle : V → String}
    {repeats : V → Option Char} {scrollback : V → List Row} {historyEnds : V → List End}
    {savedCursor : V → Ref.Saved} {stashedCursor : V → Option Ref.Saved} {cap : Nat} {v : V}
    {s : Ref.Screen}
    (h :
      Ref.Reads colCount rowCount getRow rowEnd cursorPos getPen getModes getSlots stick windowTitle
        repeats scrollback historyEnds savedCursor stashedCursor cap v s)
    {x y : Nat} (hy : y < rowCount v) (hx : x < colCount v) :
    s.cell x y = (getRow v y).getD x default := h.2.2.1 y (h.2.1 ▸ hy) x (h.1 ▸ hx)

/-! ### A print, step by step

`Ref.Screen.print` in three steps: the screen it draws on (`printFrom`), the cell it draws, and its
last steps (`printTail`), the pad step and the advance, which read only the screen they act on. -/

/-- The screen a print draws on: a wrap armed under autowrap wraps first, the row it leaves ending
soft, and otherwise the hold drops. -/
def printFrom (s : Ref.Screen) : Ref.Screen :=
  if s.armed ∧ s.modes.wrap then s.wrapEnding .soft else { s with pending := false }

/-- A print's last steps, once it has drawn: a row it ends with a pad of now ends soft, and the
cursor advances, holding at the last column, where it arms the wrap under autowrap and keeps an
armed one. -/
def printTail (w : Ref.Screen) : Ref.Screen :=
  let w := if w.cols ≤ w.x + 1 ∧ w.ends w.y = .padded then w.setEnd w.y .soft else w
  if w.cols ≤ w.x + 1 then
    { w with
      x := w.cols - 1, pending := true, armed := w.modes.wrap || w.armed }
  else
    { w with
      x := w.x + 1, armed := false }

/-- A print is those steps. -/
theorem print_eq (s : Ref.Screen) (c : Char) :
    s.print c =
      printTail
        {
          (printFrom s).put (printFrom s).x (printFrom s).y
            { base := if (s.so && s.g1) || (!s.so && s.g0) then Ref.decGraphic c else c,
              pen := (printFrom s).pen } with
          last := some c } := rfl

theorem printFrom_wrap {s : Ref.Screen} (h : s.armed = true ∧ s.modes.wrap = true) :
    printFrom s = s.wrapEnding .soft := by
  unfold printFrom
  rw [ite_eq_left h]

theorem printFrom_stay {s : Ref.Screen} (h : ¬(s.armed = true ∧ s.modes.wrap = true)) :
    printFrom s = { s with pending := false } := by
  unfold printFrom
  rw [ite_eq_right h]

/-- A wrap moves the cursor to the first column, holds it no longer, and keeps the size, the modes,
the pen and the region. -/
theorem wrapEnding_keeps (t : Ref.Screen) (e : End) :
    (t.wrapEnding e).x = 0 ∧
      (t.wrapEnding e).pending = false ∧
      (t.wrapEnding e).cols = t.cols ∧
      (t.wrapEnding e).rows = t.rows ∧
      (t.wrapEnding e).modes = t.modes ∧
      (t.wrapEnding e).pen = t.pen ∧
      (t.wrapEnding e).top = t.top ∧ (t.wrapEnding e).bot = t.bot := by
  unfold Ref.Screen.wrapEnding Ref.Screen.lineFeed
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A print's last steps keep all but the cursor's column, its hold, the wrap armed and how a row
a pad ends ends. -/
theorem printTail_keeps (w : Ref.Screen) :
    (printTail w).cols = w.cols ∧
      (printTail w).rows = w.rows ∧
      (printTail w).y = w.y ∧
      (printTail w).cell = w.cell ∧
      (printTail w).modes = w.modes ∧
      (printTail w).pen = w.pen ∧
      (printTail w).top = w.top ∧
      (printTail w).bot = w.bot ∧ (printTail w).history = w.history := by
  dsimp only [printTail]
  split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- From the last column a print's last steps hold the cursor there. -/
theorem printTail_last (w : Ref.Screen) (h : w.cols ≤ w.x + 1) :
    (printTail w).x = w.cols - 1 ∧ (printTail w).pending = true := by
  dsimp only [printTail]
  split <;> (try split) <;> simp_all [Ref.Screen.setEnd]

/-- From the last column a print's last steps arm the wrap under autowrap and keep an armed one. -/
theorem printTail_armed (w : Ref.Screen) (h : w.cols ≤ w.x + 1) :
    (printTail w).armed = (w.modes.wrap || w.armed) := by
  dsimp only [printTail]
  split <;> (try split) <;> simp_all [Ref.Screen.setEnd]

/-- Short of the last column a print's last steps move the cursor a column on and keep its hold as
it was. -/
theorem printTail_short (w : Ref.Screen) (h : ¬w.cols ≤ w.x + 1) :
    (printTail w).x = w.x + 1 ∧ (printTail w).pending = w.pending := by
  dsimp only [printTail]
  split <;> (try split) <;> simp_all

/-- A print's last steps keep how a row ends, but for one that ends with a pad. -/
theorem printTail_ends (w : Ref.Screen) {y : Nat} (h : w.ends y ≠ .padded) :
    (printTail w).ends y = w.ends y := by
  dsimp only [printTail]
  split
  · rename_i hc
    have hy : y ≠ w.y := fun hy =>
      h
        (by
          rw [hy]; exact hc.2)
    split <;> simp [Ref.Screen.setEnd, hy]
  · split <;> rfl

/-- A print keeps the size, the modes, the pen and the region. -/
theorem print_keeps (s : Ref.Screen) (c : Char) :
    (s.print c).cols = s.cols ∧
      (s.print c).rows = s.rows ∧
      (s.print c).modes = s.modes ∧
      (s.print c).pen = s.pen ∧ (s.print c).top = s.top ∧ (s.print c).bot = s.bot := by
  rw [print_eq, (printTail_keeps _).1, (printTail_keeps _).2.1, (printTail_keeps _).2.2.2.2.1,
    (printTail_keeps _).2.2.2.2.2.1, (printTail_keeps _).2.2.2.2.2.2.1,
    (printTail_keeps _).2.2.2.2.2.2.2.1]
  by_cases hp : s.armed = true ∧ s.modes.wrap = true
  · obtain ⟨-, -, h3, h4, h5, h6, h7, h8⟩ := wrapEnding_keeps s .soft
    rw [printFrom_wrap hp]
    exact ⟨h3, h4, h5, h6, h7, h8⟩
  · rw [printFrom_stay hp]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A print one column before the right edge of a two-column screen leaves the cursor in the last
column, whatever the screen's deferred wrap. -/
theorem print_x (s : Ref.Screen) (c : Char) (hc : s.cols = 2) (hx : s.x = 1) :
    (s.print c).x = 1 := by
  obtain ⟨h1, -, h2, -⟩ := wrapEnding_keeps s .soft
  rw [print_eq]
  by_cases hp : s.armed = true ∧ s.modes.wrap = true
  · rw [printFrom_wrap hp, (printTail_short _ (by simp [Ref.Screen.put, h1, h2, hc])).1]
    simp [Ref.Screen.put, h1]
  · rw [printFrom_stay hp, (printTail_last _ (by simp [Ref.Screen.put, hc, hx])).1]
    simp [Ref.Screen.put, hc]

/-- A print that does not wrap first, with no wrap armed or autowrap off, keeps the cursor's row. -/
theorem print_y (s : Ref.Screen) (c : Char) (h : ¬(s.armed = true ∧ s.modes.wrap = true)) :
    (s.print c).y = s.y := by
  rw [print_eq, (printTail_keeps _).2.2.1, printFrom_stay h]
  all_goals rfl

/-- A print from the last column that does not wrap first holds the cursor there, with autowrap on
or off. -/
theorem print_holds (s : Ref.Screen) (c : Char) (h : ¬(s.armed = true ∧ s.modes.wrap = true))
    (hx : s.x + 1 = s.cols) : (s.print c).pending = true := by
  rw [print_eq, printFrom_stay h]
  exact (printTail_last _ (by simp [Ref.Screen.put, hx])).2

/-- A print from the last column that does not wrap first arms the wrap there under autowrap and
keeps an armed one. -/
theorem print_armed (s : Ref.Screen) (c : Char) (h : ¬(s.armed = true ∧ s.modes.wrap = true))
    (hx : s.x + 1 = s.cols) : (s.print c).armed = (s.modes.wrap || s.armed) := by
  rw [print_eq, printFrom_stay h]
  exact printTail_armed _ (by simp [Ref.Screen.put, hx])

/-- A print with the wrap armed under autowrap, off the region's bottom and above the screen's last
row, wraps to the next row first. -/
theorem print_wrap_y (s : Ref.Screen) (c : Char) (hp : s.armed = true) (hw : s.modes.wrap = true)
    (hb : s.y ≠ s.bot) (hr : s.y + 1 < s.rows) : (s.print c).y = s.y + 1 := by
  have hl : (s.wrapEnding .soft).y = s.y + 1 := by
    unfold Ref.Screen.wrapEnding
    rw [ite_eq_right hb, ite_eq_left hr]
    simp [Ref.Screen.setEnd, Ref.Screen.lineFeed, Ref.Screen.cr, hb, hr]
  rw [print_eq, (printTail_keeps _).2.2.1, printFrom_wrap ⟨hp, hw⟩]
  simpa [Ref.Screen.put] using hl

/-- A print with the wrap armed under autowrap, off the region's bottom and above the screen's last
row, ends the row it leaves soft: its line runs on into the next. -/
theorem print_wrap_end (s : Ref.Screen) (c : Char) {y : Nat} (hp : s.armed = true)
    (hw : s.modes.wrap = true) (hy : s.y = y) (hb : y ≠ s.bot) (hr : y + 1 < s.rows) :
    (s.print c).ends y = .soft := by
  subst hy
  have hl : (s.wrapEnding .soft).ends s.y = .soft := by
    unfold Ref.Screen.wrapEnding
    rw [ite_eq_right hb, ite_eq_left hr]
    simp [Ref.Screen.setEnd]
  rw [print_eq, printFrom_wrap ⟨hp, hw⟩, printTail_ends]
  · simpa [Ref.Screen.put] using hl
  · simp [Ref.Screen.put, hl]

/-- A line feed on the region's bottom, when the region's top is the main screen's row 0, pushes
row 0 into the history with how it ends. -/
theorem lf_history (s : Ref.Screen) (hy : s.y = s.bot) (ht : s.top = 0)
    (hm : s.main.isSome = false) :
    (Ref.Seq.apply s .lf).history = newest s.cap (s.history ++ [(s.rowOf 0, s.ends 0)]) := by
  have hn : s.main.isNone = true := by cases h : s.main <;> simp_all
  show s.lineFeed.history = _
  unfold Ref.Screen.lineFeed
  rw [ite_eq_left hy]
  show s.scrollUp.history = _
  unfold Ref.Screen.scrollUp
  dsimp only
  rw [ite_eq_left (show s.top = 0 ∧ s.main.isNone = true from ⟨ht, hn⟩)]

/-- IL inside the region moves the cursor to the first column. -/
theorem il_x (s : Ref.Screen) (n : Nat) (h : ¬(s.y < s.top ∨ s.bot < s.y)) :
    (Ref.Seq.apply s (.il n)).x = 0 := by
  rw [apply_of_ne s (by not_print)]
  simp only [Ref.Seq.act, h, ↓reduceIte]

/-- xterm's Erase Saved Lines (`CSI 3 J`), fed between sequences, empties the history, counts the
erasure, leaves REP no character and leaves every other field as it was. -/
theorem feed_eraseSaved {v : Vt} (hb : v.atBoundary = true) :
    v.feed Ref.eraseSaved =
      { v with
        sb := {}, last := none, erased := v.erased + 1 } := by
  obtain ⟨hg, hu⟩ := boundary hb
  obtain ⟨t, p, hpv, hi, ha, he⟩ := csi1 3 0x4A (by decide) (by decide) (by decide) hg hu
  rw [Ref.eraseSaved, he]
  unfold Vt.csiDispatch; rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]; dsimp only
  rw [ha 0]
  have hv : v = { v with pstate := .ground } := by rw [← hg]
  conv =>
    rhs; rw [hv]
  rfl

/-- Later output reads a terminal that received an ED 3 between sequences as it reads the
terminal that received a DEL: ED 3 erases only the history, which no later output reads, and
both leave REP no character. -/
theorem eraseSaved_reads {v : Vt} (hb : v.atBoundary = true) (later : List UInt8) :
    readable (v.feed (Ref.eraseSaved ++ later)) = readable (v.feed (0x7F :: later)) := by
  obtain ⟨hg, hu⟩ := boundary hb
  rw [feed_append, feed_eraseSaved hb, show (0x7F :: later : List UInt8) = [0x7F] ++ later from rfl,
    feed_append, del_feed hg hu]
  exact
    readable_feed (v :=
      { v with
        sb := {}, last := none, erased := v.erased + 1 })
      (w := { v with last := none }) rfl later

/-- Without autowrap, a print short of the last column moves the cursor one column on and keeps
the modes and the width. -/
theorem print_nowrap (s : Ref.Screen) (c : Char) (hw : s.modes.wrap = false)
    (hx : s.x + 1 < s.cols) :
    (s.print c).x = s.x + 1 ∧ (s.print c).modes = s.modes ∧ (s.print c).cols = s.cols := by
  have hp : ¬(s.armed = true ∧ s.modes.wrap = true) := by simp [hw]
  have hn : ¬s.cols ≤ s.x + 1 := by omega
  obtain ⟨h1, -, h3, -⟩ := print_keeps s c
  refine ⟨?_, h3, h1⟩
  rw [print_eq, printFrom_stay hp, (printTail_short _ (by simpa [Ref.Screen.put] using hn)).1]
  all_goals rfl

/-- …and so do `n` prints, short of the last column, `n` columns on. -/
theorem repeat_print (c : Char) :
    ∀ (n : Nat) (s : Ref.Screen),
      s.modes.wrap = false →
        s.x + n < s.cols →
        (Nat.repeat (fun t => t.print c) n s).x = s.x + n ∧
          (Nat.repeat (fun t => t.print c) n s).modes = s.modes ∧
          (Nat.repeat (fun t => t.print c) n s).cols = s.cols
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, s, hw, hx => by
    obtain ⟨h1, h2, h3⟩ := repeat_print c n s hw (by omega)
    obtain ⟨p1, p2, p3⟩ :=
      print_nowrap (Nat.repeat (fun t => t.print c) n s) c
        (by
          rw [h2]; exact hw)
        (by
          rw [h1, h3]; omega)
    exact
      ⟨by
        rw [Nat.repeat, p1, h1]; omega, by rw [Nat.repeat, p2, h2], by rw [Nat.repeat, p3, h3]⟩

/-- Without autowrap, REP short of the last column and of a screenful moves the cursor as many
columns on as it repeats its character. -/
theorem rep_x (s : Ref.Screen) {c : Char} (k : Nat) (hl : s.last = some c)
    (hw : s.modes.wrap = false) (hx : s.x + Ref.count k < s.cols)
    (hn : Ref.count k ≤ s.cols * s.rows) : (Ref.Seq.apply s (.rep k)).x = s.x + Ref.count k := by
  show (Ref.Seq.act s (.rep k)).x = _
  simp only [Ref.Seq.act, hl, Nat.min_eq_left hn]
  exact (repeat_print c (Ref.count k) s hw hx).1

/-- A print short of the last column leaves the cursor unheld, whatever the screen's. -/
theorem print_pending (s : Ref.Screen) (c : Char) (hx : s.x + 1 < s.cols) :
    (s.print c).pending = false := by
  obtain ⟨h1, h2, h3, -⟩ := wrapEnding_keeps s .soft
  rw [print_eq]
  by_cases hp : s.armed = true ∧ s.modes.wrap = true
  · rw [printFrom_wrap hp,
      (printTail_short _
          (by
            simp only [Ref.Screen.put, h1, h3]; omega)).2]
    simpa [Ref.Screen.put] using h2
  · rw [printFrom_stay hp,
      (printTail_short _
          (by
            simp only [Ref.Screen.put]; omega)).2]
    all_goals rfl

/-- Short of the last column a print's last steps leave no wrap armed. -/
theorem printTail_short_armed (w : Ref.Screen) (h : ¬w.cols ≤ w.x + 1) :
    (printTail w).armed = false := by
  dsimp only [printTail]
  split <;> (try split) <;> simp_all

/-- A print short of the last column leaves no wrap armed, whatever the screen's. -/
theorem print_armed_short (s : Ref.Screen) (c : Char) (hx : s.x + 1 < s.cols) :
    (s.print c).armed = false := by
  obtain ⟨h1, -, h3, -⟩ := wrapEnding_keeps s .soft
  rw [print_eq]
  by_cases hp : s.armed = true ∧ s.modes.wrap = true
  · rw [printFrom_wrap hp]
    exact
      printTail_short_armed _
        (by
          simp only [Ref.Screen.put, h1, h3]; omega)
  · rw [printFrom_stay hp]
    exact
      printTail_short_armed _
        (by
          simp only [Ref.Screen.put]; omega)

/-- A print that does not wrap first keeps the history. -/
theorem print_history (s : Ref.Screen) (c : Char) (h : ¬(s.armed = true ∧ s.modes.wrap = true)) :
    (s.print c).history = s.history := by
  rw [print_eq, (printTail_keeps _).2.2.2.2.2.2.2.2, printFrom_stay h]
  rfl

/-- REP 3 on a screen of one row and two columns, from its last column with no wrap armed,
prints its character a screenful of times, twice: the second print wraps, scrolling the row away,
and leaves the last column blank. -/
theorem rep_wraps (s : Ref.Screen) {c : Char} (hl : s.last = some c) (hc : s.cols = 2)
    (hr : s.rows = 1) (hx : s.x = 1) (hy : s.y = 0) (hp : s.armed = false)
    (hw : s.modes.wrap = true) (hb : s.bot = 0) :
    (Ref.Seq.apply s (.rep 3)).cell 1 0 = Ref.blank s.pen := by
  show (Ref.Seq.act s (.rep 3)).cell 1 0 = _
  simp only [Ref.Seq.act, hl, hc, hr]
  show ((s.print c).print c).cell 1 0 = _
  have hs : ¬(s.armed = true ∧ s.modes.wrap = true) := by simp [hp]
  obtain ⟨-, -, k3, k4, -, k6⟩ := print_keeps s c
  have h1 : (s.print c).armed = true ∧ (s.print c).modes.wrap = true :=
    ⟨by simp [print_armed s c hs (by omega), hw], by
      rw [k3]; exact hw⟩
  have h2 : (s.print c).y = (s.print c).bot := by rw [print_y s c hs, k6, hy, hb]
  have h3 : ¬(s.print c).top < (s.print c).bot := by
    rw [k6, hb]; omega
  have hW : ((s.print c).wrapEnding .soft).cell 1 0 = Ref.blank s.pen := by
    unfold Ref.Screen.wrapEnding
    rw [ite_eq_left h2, ite_eq_right h3]
    simp [Ref.Screen.lineFeed, Ref.Screen.cr, Ref.Screen.setEnd, Ref.Screen.scrollUp, h2, k4, k6,
      hb]
  obtain ⟨hW0, -⟩ := wrapEnding_keeps (s.print c) .soft
  rw [print_eq, (printTail_keeps _).2.2.2.1, printFrom_wrap h1]
  simp [Ref.Screen.put, hW0, hW]

/-- A print at the top left of a screen whose region ends on its first row, of a character DEC
Special Graphics leaves as it is, draws that character there, whatever the deferred wrap. -/
theorem print_origin (s : Ref.Screen) (c : Char) (hg : Ref.decGraphic c = c) (hx : s.x = 0)
    (hy : s.y = 0) (hb : s.bot = 0) : ((s.print c).cell 0 0).base = c := by
  have hF : (printFrom s).x = 0 ∧ (printFrom s).y = 0 := by
    by_cases hp : s.armed = true ∧ s.modes.wrap = true
    · rw [printFrom_wrap hp]
      refine ⟨(wrapEnding_keeps s .soft).1, ?_⟩
      unfold Ref.Screen.wrapEnding
      rw [ite_eq_left (hy.trans hb.symm), ite_eq_right (by omega)]
      simp [Ref.Screen.lineFeed, Ref.Screen.cr, Ref.Screen.setEnd, Ref.Screen.scrollUp, hy, hb]
    · rw [printFrom_stay hp]
      exact ⟨hx, hy⟩
  rw [print_eq, (printTail_keeps _).2.2.2.1]
  simp [Ref.Screen.put, hF.1, hF.2, hg]

/-- A screen agreeing with one that stashes a cursor, and stashing a screen too, stashes the same
cursor. -/
theorem Same.main_some {a b : Ref.Screen} (h : Ref.Same a b) (ha : a.main.isSome = true)
    (g' : Ref.Grid) (e' : Nat → End) (c' : Ref.Saved) (hb : b.main = some (g', e', c')) :
    ∃ g e, a.main = some (g, e, c') := by
  obtain ⟨⟨g, e, c⟩, hm⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨g'', e'', hm', -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.1 g e c hm
  rw [hb] at hm'
  cases hm'
  exact ⟨g, e, hm⟩

/-! ## A wide character wraps early

At the last column under autowrap a wide character wraps before it prints: the last cell becomes a
pad, blank in the pen's background, and the row ends padded (`Ref.WrapsEarly`). -/

theorem wide_high {c : Char} (h : Ref.width c = 2) : 0x300 ≤ c.toNat := by
  unfold Ref.width at h
  split at h <;> omega

theorem wide_printable {c : Char} (h : 0x300 ≤ c.toNat) : Render.Printable c :=
  ⟨by omega, by omega, fun ⟨_, h2⟩ => by omega⟩

theorem wide_scroll_cell (q : Vt) (a : Bool) (e : End) (x : Nat) (ht : q.top < q.bot)
    (hgs : q.bot < q.grid.size) :
    (q.scrollUpPush q.top q.bot a e).getCell x (q.bot - 1) = q.getCell x q.bot := by
  have h1 : ¬(q.bot - 1 = q.bot ∧ q.bot < q.grid.size) := fun h => by
    have := h.1
    omega
  have h2 : q.top ≤ q.bot - 1 ∧ q.bot - 1 < q.top + (q.bot - q.top) ∧ q.bot - 1 < q.grid.size :=
    ⟨by omega, by omega, by omega⟩
  unfold Vt.getCell
  rw [getRow_scrollUpPush, ite_eq_right h1, ite_eq_left h2,
    show q.top + (q.bot - 1 - q.top) + 1 = q.bot by omega]

theorem wide_wrap_mid (p : Vt) (e : End) (hb : ¬((p.cursor.y == p.bot) = true))
    (hy1 : p.cursor.y + 1 < p.rows) :
    (p.wrapEnding e).cursor.x = 0 ∧
      (p.wrapEnding e).cursor.y = p.cursor.y + 1 ∧
      (p.wrapEnding e).rowEnd p.cursor.y = e ∧
      ∀ x, (p.wrapEnding e).getCell x p.cursor.y = p.getCell x p.cursor.y := by
  have he : p.wrapEnding e = (p.carriageReturn.lineFeed).setEnd p.cursor.y e := by
    unfold Vt.wrapEnding
    rw [ite_eq_right hb, ite_eq_left hy1]
  have hb' :
    ¬((p.carriageReturn.clearPending.cursor.y == p.carriageReturn.clearPending.bot) = true) := hb
  have hy1' : p.carriageReturn.clearPending.cursor.y + 1 < p.carriageReturn.clearPending.rows := hy1
  have hl :
    p.carriageReturn.lineFeed =
      { p.carriageReturn.clearPending with
        cursor :=
          { p.carriageReturn.clearPending.cursor with
            y := p.carriageReturn.clearPending.cursor.y + 1 } } := by
    unfold Vt.lineFeed
    dsimp only
    rw [ite_eq_right hb', ite_eq_left hy1']
  rw [he, hl]
  refine ⟨rfl, rfl, ?_, fun x => rfl⟩
  show endOf (setEndAt _ p.cursor.y e) p.rows p.cursor.y = e
  rw [endOf_setEndAt]
  exact ite_eq_left ⟨rfl, hy1⟩

theorem wide_wrap_bot (p : Vt) (e : End) (hb : (p.cursor.y == p.bot) = true) (ht : p.top < p.bot)
    (hbr : p.bot < p.rows) (hgs : p.grid.size = p.rows) :
    (p.wrapEnding e).cursor.x = 0 ∧
      (p.wrapEnding e).cursor.y = p.bot ∧
      (p.wrapEnding e).rowEnd (p.bot - 1) = e ∧
      ∀ x, (p.wrapEnding e).getCell x (p.bot - 1) = p.getCell x p.bot := by
  have he : p.wrapEnding e = (p.carriageReturn.lineFeed).setEnd (p.bot - 1) e := by
    unfold Vt.wrapEnding
    rw [ite_eq_left hb, ite_eq_left ht]
  have hb' : (p.carriageReturn.clearPending.cursor.y == p.carriageReturn.clearPending.bot) = true :=
    hb
  have hl : p.carriageReturn.lineFeed = p.carriageReturn.clearPending.scrollUp := by
    unfold Vt.lineFeed
    dsimp only
    rw [ite_eq_left hb']
  rw [he, hl]
  refine ⟨rfl, beq_iff_eq.mp hb, ?_, fun x => ?_⟩
  · show endOf (setEndAt _ (p.bot - 1) e) p.rows (p.bot - 1) = e
    rw [endOf_setEndAt]
    exact ite_eq_left ⟨rfl, by omega⟩
  · show p.carriageReturn.clearPending.scrollUp.getCell x (p.bot - 1) = p.getCell x p.bot
    exact
      wide_scroll_cell p.carriageReturn.clearPending true _ x ht
        (by
          show p.bot < p.grid.size
          omega)

theorem wide_rowEnd_advance (T : Vt) (w l : Nat) (hl : l ≠ T.cursor.y) :
    (T.printAdvance w).rowEnd l = T.rowEnd l := by
  have he : (T.printAdvance w).ends = (T.printEnds w).ends := by
    unfold Vt.printAdvance
    dsimp only
    split <;> rfl
  have hr : (T.printAdvance w).rows = T.rows :=
    (congrArg (fun v : Vt => v.rows) (frame_printAdvance T w) :)
  unfold Vt.rowEnd
  rw [he, hr]
  unfold Vt.printEnds
  dsimp only
  split
  · exact (endOf_setEndAt T.ends T.rows T.cursor.y l .soft).trans (ite_eq_right fun h => hl h.1)
  · rfl

theorem wide_put (S : Vt) (c : Char) (n l : Nat) (hR : Renderable S) (hx : S.cursor.x = 0)
    (hy : S.cursor.y = n) (hn : n < S.rows) (hln : l ≠ n) (room : 2 ≤ S.cols) :
    ((S.printPut c 2).printAdvance 2).rowEnd l = S.rowEnd l ∧
      (∀ x, ((S.printPut c 2).printAdvance 2).getCell x l = S.getCell x l) ∧
      ((S.printPut c 2).printAdvance 2).getCell 0 n =
        { base := c, marks := [], width := 2, pen := S.pen } ∧
      ((S.printPut c 2).printAdvance 2).getCell 1 n =
        { base := ' ', marks := [], width := 0, pen := S.pen } := by
  have hput :
    S.printPut c 2 =
      ((S.putCell 0 n { base := c, marks := [], width := 2, pen := S.pen }).putCell (0 + 1) n
            { base := ' ', marks := [], width := 0, pen := S.pen }).mendRow
        0 n := by
    unfold Vt.printPut
    dsimp only
    rw [ite_eq_right
        (by
          simp [hx]
          omega),
      ite_eq_left (by decide), hx, hy]
  have hgs : S.grid.size = S.rows := hR.main.1
  have hrs : (S.getRow n).size = S.cols := (rowOk_getRow hR n).size
  have hw2 :=
    getCell_write_mendRow_wide S 0 n { base := c, marks := [], width := 2, pen := S.pen } rfl
      (by omega) (by omega)
  have hl' :
    l ≠
      (((S.putCell 0 n { base := c, marks := [], width := 2, pen := S.pen }).putCell (0 + 1) n
              { base := ' ', marks := [], width := 0, pen := S.pen }).mendRow
          0 n).cursor.y :=
    fun h => hln (h.trans hy)
  rw [hput]
  refine ⟨wide_rowEnd_advance _ 2 l hl', fun x => ?_, ?_, ?_⟩
  · exact getCell_write2_off S 0 n _ _ 2 x l hln
  · rw [getCell_printAdvance]
    exact hw2.1
  · rw [getCell_printAdvance]
    exact hw2.2

theorem wide_tail (u : Vt) (c : Char) (n l : Nat) (hR : Renderable u) (hx : u.cursor.x = 0)
    (hy : u.cursor.y = n) (hn : n < u.rows) (hln : l ≠ n) (room : 2 ≤ u.cols) :
    (((u.printShift 2).printPut c 2).printAdvance 2).rowEnd l = u.rowEnd l ∧
      (∀ x, (((u.printShift 2).printPut c 2).printAdvance 2).getCell x l = u.getCell x l) ∧
      (((u.printShift 2).printPut c 2).printAdvance 2).getCell 0 n =
        { base := c, marks := [], width := 2, pen := u.pen } ∧
      (((u.printShift 2).printPut c 2).printAdvance 2).getCell 1 n =
        { base := ' ', marks := [], width := 0, pen := u.pen } := by
  have hrow : ∀ d, (u.printShift 2).grid.getD l d = u.grid.getD l d := by
    intro d
    unfold Vt.printShift
    dsimp only
    split
    · exact getD_set_ne _ _ _ _ _ fun h => hln (h.trans hy)
    · rfl
  have hF := frame_printShift u 2
  have hRS := renderable_printShift hR 2
  rw [hF] at hRS
  have p := wide_put { u with grid := (u.printShift 2).grid } c n l hRS hx hy hn hln room
  rw [hF]
  refine ⟨p.1, fun x => (p.2.1 x).trans ?_, p.2.2.1, p.2.2.2⟩
  show
    ((u.printShift 2).grid.getD l (blankRow u.cols u.pen)).getD x default =
      (u.grid.getD l (blankRow u.cols u.pen)).getD x default
  rw [hrow]

theorem wrapsEarly_mid {u W : Vt} {g : Cell} {y : Nat} (hne : y ≠ W.bot) (h1 : u.rowEnd y = .padded)
    (h2 : u.getCell (W.cols - 1) y = Ref.blank g.pen) (h3 : u.getCell 0 (y + 1) = g)
    (h4 : u.getCell 1 (y + 1) = Ref.shadowOf g) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick g y W u := by
  have hl : (if y = (stick W).bot then y - 1 else y) = y := ite_eq_right hne
  have hn : (if y = (stick W).bot then y else y + 1) = y + 1 := ite_eq_right hne
  unfold Ref.WrapsEarly
  simp only [hl, hn]
  exact ⟨h1, h2, h3, h4⟩

theorem wrapsEarly_bot {u W : Vt} {g : Cell} {y : Nat} (hyb : y = W.bot)
    (h1 : u.rowEnd (y - 1) = .padded) (h2 : u.getCell (W.cols - 1) (y - 1) = Ref.blank g.pen)
    (h3 : u.getCell 0 y = g) (h4 : u.getCell 1 y = Ref.shadowOf g) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick g y W u := by
  have hl : (if y = (stick W).bot then y - 1 else y) = y - 1 := ite_eq_left hyb
  have hn : (if y = (stick W).bot then y else y + 1) = y := ite_eq_left hyb
  unfold Ref.WrapsEarly
  simp only [hl, hn]
  exact ⟨h1, h2, h3, h4⟩

/-- A row two columns wide at least whose last cell is blank keeps its pad before a row that
begins with a glyph of two columns. -/
theorem padsBefore_of_wrap {row next : Row} {p : Pen} (hs : 2 ≤ row.size)
    (hl : row.getD (row.size - 1) default = Ref.blank p) (hn : (next.getD 0 default).width = 2) :
    Ref.padsBefore row next = true := by
  unfold Ref.padsBefore
  rw [hl, hn, show Ref.blank (Ref.blank p).pen = Ref.blank p from rfl]
  simp [hs]

/-- Rule A at row `y` leaves a terminal as it is when the row above keeps its pad before row `y`. -/
theorem unpadAbove_of_pads (v : Vt) {y : Nat} (on : Bool) (hy : y ≠ 0)
    (hp : Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) = true) : v.unpadAbove y on = v := by
  have h1 :
    (on && y != 0 && v.rowEnd (y - 1) == .padded &&
        !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y)) =
      false := by
    rw [hp, Bool.not_true, Bool.and_false]
  have h2 :
    (on && y == 0 && v.altGrid.isNone && v.sb.newestPadded &&
        !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0)) =
      false := by
    have h0 : (y == 0) = false := by simp [hy]
    simp only [h0, Bool.and_false, Bool.false_and]
  have hv :
    v.unpadAbove y on =
      { v with
        ends := v.ends, sb := v.sb } := by
    unfold Vt.unpadAbove
    rw [h1, h2, Ring.softenNewest_false, ite_eq_right Bool.false_ne_true]
  exact hv

/-- The stages of a print after an early wrap keep the columns and the cursor's row. -/
theorem wide_stages (R : Vt) (c : Char) :
    (((R.printShift 2).printPut c 2).printAdvance 2).cols = R.cols ∧
      (((R.printShift 2).printPut c 2).printAdvance 2).cursor.y = R.cursor.y := by
  have h1 : (R.printShift 2).cursor = R.cursor := by rw [frame_printShift]
  have h2 : ((R.printShift 2).printPut c 2).cursor = (R.printShift 2).cursor := by
    rw [frame_printPut]
  refine ⟨?_, ?_⟩
  · rw [frame_printAdvance, frame_printPut, frame_printShift]
  · rw [cursorY_printAdvance, h2, h1]

theorem wide_after (V Q : Vt) (c : Char) (y : Nat) (L : Option Char) (hc : Render.Printable c)
    (hw : charWidth c = 2) (hRR : Renderable (Q.wrapEnding .padded))
    (ha : Q.getCell (Q.cols - 1) y = Ref.blank Q.pen) (hQy : Q.cursor.y = y)
    (hQg : Q.grid.size = Q.rows) (room : 2 ≤ Q.cols) (hbr : Q.bot < Q.rows)
    (below : y + 1 < Q.rows ∧ y ≠ Q.bot ∨ Q.top < y ∧ y = Q.bot) (hcols : Q.cols = V.cols)
    (hpen : Q.pen = V.pen) (hbot : Q.bot = V.bot) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, width := 2, pen := V.pen } : Cell) y V
      {
        ((((Q.wrapEnding .padded).printShift 2).printPut c 2).printAdvance 2).unpadAbove
          ((((Q.wrapEnding .padded).printShift 2).printPut c 2).printAdvance 2).cursor.y with
        last := L } := by
  have hF := frame_wrapEnding Q .padded
  have hRpen : (Q.wrapEnding .padded).pen = Q.pen := (congrArg (fun v : Vt => v.pen) hF :)
  have hRrows : (Q.wrapEnding .padded).rows = Q.rows := (congrArg (fun v : Vt => v.rows) hF :)
  have hRcols : (Q.wrapEnding .padded).cols = Q.cols := (congrArg (fun v : Vt => v.cols) hF :)
  have hRU :=
    renderable_printAdvance (renderable_printPut (renderable_printShift hRR 2) c 2 hc hw) 2
  have hS := wide_stages (Q.wrapEnding .padded) c
  have hsz :
    ∀ l,
      (((((Q.wrapEnding .padded).printShift 2).printPut c 2).printAdvance 2).getRow l).size =
        V.cols :=
    fun l => (rowOk_getRow hRU l).size.trans (hS.1.trans (hRcols.trans hcols))
  rw [hcols, hpen] at ha
  rcases below with ⟨h1, hne⟩ | ⟨ht, hyb⟩
  · have hb : ¬((Q.cursor.y == Q.bot) = true) := fun h => hne (hQy.symm.trans (beq_iff_eq.mp h))
    have m :=
      wide_wrap_mid Q .padded hb
        (by
          rw [hQy]
          exact h1)
    rw [hQy] at m
    have t :=
      wide_tail (Q.wrapEnding .padded) c (y + 1) y hRR m.1 m.2.1
        (by
          rw [hRrows]
          exact h1)
        (by omega)
        (by
          rw [hRcols]
          exact room)
    rw [hRpen, hpen] at t
    have hl := (t.2.1 _).trans ((m.2.2.2 _).trans ha)
    rw [hS.2, m.2.1,
      unpadAbove_of_pads _ true (by omega)
        (padsBefore_of_wrap (p := V.pen)
          (by
            rw [Nat.add_sub_cancel, hsz]
            omega)
          (by
            rw [Nat.add_sub_cancel, hsz]
            exact hl)
          (congrArg Cell.width t.2.2.1))]
    exact wrapsEarly_mid (fun h => hne (h.trans hbot.symm)) (t.1.trans m.2.2.1) hl t.2.2.1 t.2.2.2
  · have hb : (Q.cursor.y == Q.bot) = true := beq_iff_eq.mpr (hQy.trans hyb)
    have mb := wide_wrap_bot Q .padded hb (by omega) hbr hQg
    rw [← hyb] at mb
    have t :=
      wide_tail (Q.wrapEnding .padded) c y (y - 1) hRR mb.1 mb.2.1
        (by
          rw [hRrows]
          omega)
        (by omega)
        (by
          rw [hRcols]
          exact room)
    rw [hRpen, hpen] at t
    have hl := (t.2.1 _).trans ((mb.2.2.2 _).trans ha)
    rw [hS.2, mb.2.1,
      unpadAbove_of_pads _ true (by omega)
        (padsBefore_of_wrap (p := V.pen)
          (by
            rw [hsz]
            omega)
          (by
            rw [hsz]
            exact hl)
          (congrArg Cell.width t.2.2.1))]
    exact wrapsEarly_bot (hyb.trans hbot) (t.1.trans mb.2.2.1) hl t.2.2.1 t.2.2.2

theorem wide_ww_eq (W : Vt) (y : Nat) (hx : W.cursor.x + 1 = W.cols) (hy : W.cursor.y = y)
    (wrap : W.modes.wrap = true) (room : 2 ≤ W.cols) :
    W.clearPending.printWideWrap 2 =
      (((W.clearPending.putCell (W.cols - 1) y (Cell.erased W.clearPending.pen)).mendRow
                (W.cols - 1) y).unpadAbove
            y).wrapEnding
        .padded := by
  have hcp :
    W.clearPending =
      { W with
        cursor :=
          { W.cursor with
            pending := false, armed := false } } :=
    rfl
  have e1 : W.clearPending.cursor.x = W.cols - 1 := by
    show W.cursor.x = W.cols - 1
    omega
  have e2 : W.clearPending.cursor.y = y := hy
  unfold Vt.printWideWrap Vt.wrapEarly
  rw [ite_eq_left (by simp [hcp, wrap, hx, room]), e1, e2]

theorem wide_print_eq (W : Vt) (c : Char) (y : Nat) (hc : Render.Printable c)
    (hhi : 0x300 ≤ c.toNat) (wide : Ref.width c = 2) (hx : W.cursor.x + 1 = W.cols)
    (hy : W.cursor.y = y) (hp : W.cursor.armed = false) (wrap : W.modes.wrap = true)
    (room : 2 ≤ W.cols) (hj : W.joinsFlag c = false) :
    W.print c =
      {
        (((((((W.clearPending.putCell (W.cols - 1) y (Cell.erased W.clearPending.pen)).mendRow
                                  (W.cols - 1) y).unpadAbove
                              y).wrapEnding
                          .padded).printShift
                      2).printPut
                  c 2).printAdvance
              2).unpadAbove
          (((((((W.clearPending.putCell (W.cols - 1) y (Cell.erased W.clearPending.pen)).mendRow
                                  (W.cols - 1) y).unpadAbove
                              y).wrapEnding
                          .padded).printShift
                      2).printPut
                  c 2).printAdvance
              2).cursor.y with
        last := if Vt.repeatable (printableChar c) then some (printableChar c) else none } := by
  have hpc : W.printChar c = c := printChar_high W c hc (by omega)
  have hw : charWidth c = 2 := wide
  have h1 : W.printWrap = W.clearPending := by
    unfold Vt.printWrap
    rw [ite_eq_right (by simp [hp])]
  unfold Vt.print
  dsimp only
  rw [hpc, hw]
  simp only [show (2 == 0) = false from rfl, hj, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [h1, wide_ww_eq W y hx hy wrap room]

theorem wide_key (W : Vt) (c : Char) (y : Nat) (hR : Renderable W) (hc : Render.Printable c)
    (hhi : 0x300 ≤ c.toNat) (wide : Ref.width c = 2) (hx : W.cursor.x + 1 = W.cols)
    (hy : W.cursor.y = y) (hp : W.cursor.armed = false) (wrap : W.modes.wrap = true)
    (room : 2 ≤ W.cols) (hbr : W.bot < W.rows)
    (below : y + 1 < W.rows ∧ y ≠ W.bot ∨ W.top < y ∧ y = W.bot) (hj : W.joinsFlag c = false) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, width := 2, pen := W.pen } : Cell) y W (W.print c) := by
  have hgs : W.grid.size = W.rows := hR.main.1
  have hrs : (W.getRow y).size = W.cols := (rowOk_getRow hR y).size
  have hyr : y < W.rows := by omega
  have hRR := renderable_printWideWrap (renderable_clearPending hR) 2
  rw [wide_ww_eq W y hx hy wrap room] at hRR
  have ha :=
    getCell_write_mendRow_narrow W.clearPending (W.cols - 1) y (Cell.erased W.clearPending.pen) rfl
      (by
        show y < W.grid.size
        omega)
      (by
        show W.cols - 1 < (W.getRow y).size
        omega)
  rw [wide_print_eq W c y hc hhi wide hx hy hp wrap room hj]
  exact
    wide_after W _ c y _ hc wide hRR ha hy
      (by
        rw [grid_unpadAbove, grid_size_mendRow, grid_size_putCell]
        exact hgs)
      room hbr below rfl rfl rfl

theorem wide_feed (U : Vt) (c : Char) (y : Nat) (h1 : U.pstate = .ground) (h2 : U.u8need = 0)
    (hR : Renderable U) (hc : Render.Printable c) (hhi : 0x300 ≤ c.toNat) (wide : Ref.width c = 2)
    (hx : U.cursor.x + 1 = U.cols) (hy : U.cursor.y = y) (hp : U.cursor.armed = false)
    (wrap : U.modes.wrap = true) (room : 2 ≤ U.cols) (hbr : U.bot < U.rows)
    (below : y + 1 < U.rows ∧ y ≠ U.bot ∨ U.top < y ∧ y = U.bot) (hj : U.joinsFlag c = false) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, width := 2, pen := U.pen } : Cell) y U (U.feed (Ref.Seq.bytes (.print c))) := by
  rw [Ref.Seq.bytes, ← Render.utf8_eq_utf8EncodeChar, Render.utf8_feed_any_acc c hc h1 h2,
    ite_eq_right (show ¬c.toNat < 0x80 by omega)]
  exact
    wide_key { U with u8acc := 0 } c y (renderable_congr hR rfl rfl rfl rfl rfl) hc hhi wide hx hy
      hp wrap room hbr below hj

/-- A character joins no flag (`Vt.joinsFlag`) from the last column of row `y`, the cursor not held
there, when each regional indicator it could join there holds a mark. -/
theorem joinsFlag_last (u : Vt) (c : Char) (y : Nat) (hy : u.cursor.y = y)
    (hp : u.cursor.pending = false) (hx : u.cursor.x + 1 = u.cols) (room : 2 ≤ u.cols)
    (lone :
      Ref.regional c = true →
        ∀ x,
          u.cols ≤ x + 3 →
            x + 1 < u.cols →
            Ref.regional ((u.getRow y).getD x default).base = true →
            ((u.getRow y).getD x default).marks ≠ []) :
    u.joinsFlag c = false := by
  cases hrc : Ref.regional c
  · exact joinsFlag_of_regional hrc
  · have hb : u.cols ≤ u.markCol + 3 ∧ u.markCol + 1 < u.cols := by
      unfold Vt.markCol
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    have hm := lone hrc u.markCol hb.1 hb.2
    unfold Vt.joinsFlag
    simp only [hrc, Bool.true_and, Vt.getCell, hy]
    cases hg : Ref.regional ((u.getRow y).getD u.markCol default).base
    · simp
    · cases hmk : ((u.getRow y).getD u.markCol default).marks with
      | nil => exact absurd hmk (hm hg)
      | cons _ _ => simp

/-- A wide character printed at the last column of a row under autowrap, with the cursor addressed
there absolutely, wraps early, unless it is a regional indicator that would join a lone one. -/
theorem wraps_early (v : Vt) (c : Char) (y : Nat) (hv : LiveReachableVt v)
    (between : v.atBoundary = true) (wide : Ref.width c = 2) (wrap : v.getModes.wrap = true)
    (absolute : v.getModes.origin = false) (room : 2 ≤ v.colCount)
    (below : y + 1 < v.rowCount ∧ y ≠ (stick v).bot ∨ (stick v).top < y ∧ y = (stick v).bot)
    (lone :
      Ref.regional c = true →
        ∀ x,
          v.colCount ≤ x + 3 →
            x + 1 < v.colCount →
            Ref.regional ((v.getRow y).getD x default).base = true →
            ((v.getRow y).getD x default).marks ≠ []) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, width := 2, pen := v.getPen } : Cell) y v
      (v.feed (Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Ref.Seq.bytes (.print c))) := by
  have hg := good_of_liveReachable hv
  have hR := renderable_of_liveReachable hv
  have hb : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have hc1 := hg.colsPos
  have hc2 := hg.colsLe
  have hr2 := hg.rowsLe
  have hbr := hg.botLt
  have room' : 2 ≤ v.cols := room
  have absolute' : v.modes.origin = false := absolute
  have below' : y + 1 < v.rows ∧ y ≠ v.bot ∨ v.top < y ∧ y = v.bot := below
  have hyr : y < v.rows := by omega
  have hhi := wide_high wide
  have hcup : Ref.Seq.bytes (.cup (y + 1) v.colCount) = Render.csiNum2 (y + 1) v.colCount 0x48 := by
    simp [Ref.Seq.bytes, Ref.csi, Ref.params, Render.csiNum2, Render.csiB, Conform.dec_eq_digits]
  rw [feed_append, hcup,
    Render.cup_feed_eq (y + 1) v.colCount (by omega) hc1 (by omega)
      (by
        simp only [Vt.colCount]
        omega)
      hb.1 hb.2]
  exact
    wide_feed { v.moveTo (v.colCount - 1) (y + 1 - 1) with last := none } c y hb.1 hb.2
      (renderable_congr hR rfl rfl rfl rfl rfl) (wide_printable hhi) hhi wide
      (by
        simp only [Vt.moveTo, Vt.colCount]
        omega)
      (by
        simp only [Vt.moveTo, absolute', Bool.false_eq_true, ↓reduceIte]
        omega)
      rfl wrap room' hbr below'
      (joinsFlag_last _ c y
        (by
          simp only [Vt.moveTo, absolute', Bool.false_eq_true, ↓reduceIte]
          omega)
        rfl
        (by
          simp only [Vt.moveTo, Vt.colCount]
          omega)
        room' lone)

/-- A glyph `g` laid two columns wide (`Vt.layWide`) writes it and its shadow at the cursor and
repairs the row, before the row above is checked (`unpadAbove`), and keeps how every row but the
cursor's ends. -/
theorem layWide_split (S : Vt) (g : Cell) :
    ∃ u : Vt,
      S.layWide g = u.unpadAbove S.cursor.y ∧
        (∀ j,
          u.getRow j =
            (((S.putCell S.cursor.x S.cursor.y g).putCell (S.cursor.x + 1) S.cursor.y
                      (Cell.shadow g)).mendRow
                  S.cursor.x S.cursor.y).getRow
              j) ∧
        ∀ j, j ≠ S.cursor.y → u.rowEnd j = S.rowEnd j := by
  unfold Vt.layWide
  dsimp only
  split
  · refine ⟨_, rfl, fun _ => rfl, fun j hj => ?_⟩
    show
      endOf (if S.rowEnd S.cursor.y == .padded then setEndAt S.ends S.cursor.y .soft else S.ends)
          S.rows j =
        endOf S.ends S.rows j
    split
    · rw [endOf_setEndAt, ite_eq_right (fun h => hj h.1)]
    · rfl
  · exact ⟨_, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- A glyph `g` of two columns laid at the start of row `n`, below row `l`, which ends padded with
its last cell blank in `g`'s pen, leaves row `l` so and begins row `n` with `g` and its shadow. -/
theorem layWide_wraps (S : Vt) (g : Cell) (l n : Nat) (hg : g.width = 2) (hRS : Renderable S)
    (hRF : Renderable (S.layWide g)) (hS0 : S.cursor.x = 0) (hSn : S.cursor.y = n) (hln : l + 1 = n)
    (hn : n < S.rows) (room : 2 ≤ S.cols) (hpad : S.rowEnd l = .padded)
    (hlast : S.getCell (S.cols - 1) l = Ref.blank g.pen) :
    (S.layWide g).rowEnd l = .padded ∧
      (S.layWide g).getCell (S.cols - 1) l = Ref.blank g.pen ∧
      (S.layWide g).getCell 0 n = g ∧ (S.layWide g).getCell 1 n = Ref.shadowOf g := by
  have hgs : S.grid.size = S.rows := hRS.main.1
  have hrs : (S.getRow S.cursor.y).size = S.cols := (rowOk_getRow hRS _).size
  have hFc : (S.layWide g).cols = S.cols := congrArg OffScreen.cols (off_layWide S g)
  have hw :=
    getCell_write_mendRow_wide S S.cursor.x S.cursor.y g hg
      (by
        rw [hgs, hSn]
        exact hn)
      (by
        rw [hrs, hS0]
        omega)
  have ho :=
    getCell_write2_off S S.cursor.x S.cursor.y g (Cell.shadow g) 1 (S.cols - 1) l (by omega)
  rw [getCell_printAdvance] at ho
  obtain ⟨u, hu, hur, hue⟩ := layWide_split S g
  have hc0 : u.getCell S.cursor.x S.cursor.y = g := by
    show (u.getRow S.cursor.y).getD S.cursor.x default = g
    rw [hur]
    exact hw.1
  have hc1 : u.getCell (S.cursor.x + 1) S.cursor.y = Cell.shadow g := by
    show (u.getRow S.cursor.y).getD (S.cursor.x + 1) default = Cell.shadow g
    rw [hur]
    exact hw.2
  have hcl : u.getCell (S.cols - 1) l = Ref.blank g.pen := by
    show (u.getRow l).getD (S.cols - 1) default = Ref.blank g.pen
    rw [hur]
    exact ho.trans hlast
  have hel : u.rowEnd l = .padded := (hue l (by omega)).trans hpad
  have hsz : ∀ j, (u.getRow j).size = S.cols := by
    intro j
    have h1 : (S.layWide g).getRow j = u.getRow j := by rw [hu, getRow_unpadAbove]
    rw [← h1, (rowOk_getRow hRF j).size, hFc]
  rw [hS0, hSn] at hc0 hc1
  have hp : Ref.padsBefore (u.getRow (n - 1)) (u.getRow n) = true := by
    rw [show n - 1 = l by omega]
    exact
      padsBefore_of_wrap (p := g.pen)
        (by
          rw [hsz]
          exact room)
        (by
          rw [hsz]
          exact hcl)
        ((congrArg Cell.width hc0).trans hg)
  rw [hu, hSn, unpadAbove_of_pads u true (by omega) hp]
  exact ⟨hel, hcl, hc0, hc1⟩

/-- A glyph `g` of two columns laid (`Vt.layWide`) after an early wrap in its pen (`Vt.wrapEarly`)
from the last column of row `y` wraps early (`Ref.WrapsEarly`). -/
theorem wrapEarly_layWide (V w : Vt) (g : Cell) (y : Nat) (hg : g.width = 2) (hRw : Renderable w)
    (hRF : Renderable ((w.wrapEarly g.pen).layWide g)) (hx : w.cursor.x + 1 = w.cols)
    (hy : w.cursor.y = y) (room : 2 ≤ w.cols) (hbr : w.bot < w.rows)
    (below : y + 1 < w.rows ∧ y ≠ w.bot ∨ w.top < y ∧ y = w.bot) (hcols : w.cols = V.cols)
    (hbot : w.bot = V.bot) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick g y V ((w.wrapEarly g.pen).layWide g) := by
  have hgs : w.grid.size = w.rows := hRw.main.1
  have hrs : (w.getRow w.cursor.y).size = w.cols := (rowOk_getRow hRw _).size
  have hRR : Renderable (w.wrapEarly g.pen) := renderable_wrapEarly hRw g.pen
  have ha :
    ((w.putCell w.cursor.x w.cursor.y (Cell.erased g.pen)).mendRow w.cursor.x w.cursor.y).getCell
        (w.cols - 1) w.cursor.y =
      Ref.blank g.pen := by
    rw [show w.cols - 1 = w.cursor.x by omega]
    exact
      getCell_write_mendRow_narrow w _ _ _ rfl
        (by
          rw [hgs]
          omega)
        (by
          rw [hrs]
          omega)
  have hQ :
    w.wrapEarly g.pen =
      (((w.putCell w.cursor.x w.cursor.y (Cell.erased g.pen)).mendRow w.cursor.x
                w.cursor.y).unpadAbove
            w.cursor.y).wrapEnding
        .padded :=
    rfl
  generalize hQd :
    ((w.putCell w.cursor.x w.cursor.y (Cell.erased g.pen)).mendRow w.cursor.x w.cursor.y).unpadAbove
      w.cursor.y =
    Q at hQ
  have hQa : Q.getCell (w.cols - 1) w.cursor.y = Ref.blank g.pen := by
    rw [← hQd, getCell_unpadAbove]
    exact ha
  have hQc : Q.cols = w.cols := by
    rw [← hQd]; rfl
  have hQr : Q.rows = w.rows := by
    rw [← hQd]; rfl
  have hQt : Q.top = w.top := by
    rw [← hQd]; rfl
  have hQb : Q.bot = w.bot := by
    rw [← hQd]; rfl
  have hQy : Q.cursor.y = w.cursor.y := by
    rw [← hQd]; rfl
  have hQg : Q.grid.size = Q.rows := by
    rw [← hQd, grid_unpadAbove, grid_size_mendRow, grid_size_putCell]
    exact hgs
  rw [hQ] at hRR hRF ⊢
  have hF := frame_wrapEnding Q .padded
  have hRrows : (Q.wrapEnding .padded).rows = Q.rows := (congrArg (fun v : Vt => v.rows) hF :)
  have hRcols : (Q.wrapEnding .padded).cols = Q.cols := (congrArg (fun v : Vt => v.cols) hF :)
  rw [hy] at hQa hQy
  rcases below with ⟨h1, hne⟩ | ⟨ht, hyb⟩
  · have hb : ¬((Q.cursor.y == Q.bot) = true) := fun h =>
      hne (hQy.symm.trans ((beq_iff_eq.mp h).trans hQb))
    have m :=
      wide_wrap_mid Q .padded hb
        (by
          rw [hQy, hQr]
          exact h1)
    rw [hQy] at m
    have t :=
      layWide_wraps (Q.wrapEnding .padded) g y (y + 1) hg hRR hRF m.1 m.2.1 rfl
        (by
          rw [hRrows, hQr]
          exact h1)
        (by
          rw [hRcols, hQc]
          exact room)
        m.2.2.1
        (by
          rw [hRcols, hQc, m.2.2.2]
          exact hQa)
    rw [hRcols, hQc, hcols] at t
    exact wrapsEarly_mid (fun h => hne (h.trans hbot.symm)) t.1 t.2.1 t.2.2.1 t.2.2.2
  · have hb : (Q.cursor.y == Q.bot) = true := beq_iff_eq.mpr (hQy.trans (hyb.trans hQb.symm))
    have mb := wide_wrap_bot Q .padded hb (by omega) (by omega) hQg
    rw [hQb, ← hyb] at mb
    have t :=
      layWide_wraps (Q.wrapEnding .padded) g (y - 1) y hg hRR hRF mb.1 mb.2.1 (by omega)
        (by
          rw [hRrows, hQr]
          omega)
        (by
          rw [hRcols, hQc]
          exact room)
        mb.2.2.1
        (by
          rw [hRcols, hQc, mb.2.2.2]
          exact hQa)
    rw [hRcols, hQc, hcols] at t
    exact wrapsEarly_bot (hyb.trans hbot) t.1 t.2.1 t.2.2.1 t.2.2.2

/-- A character of one column printed at the last column with no wrap armed leaves its cell there
in the pen and the cursor held at that column, the wrap armed under autowrap. -/
theorem print_last_narrow (W : Vt) (c : Char) (hR : Renderable W) (hpc : W.printChar c = c)
    (hw : charWidth c = 1) (hx : W.cursor.x + 1 = W.cols) (hp : W.cursor.armed = false)
    (hyr : W.cursor.y < W.rows) :
    (W.print c).cursor =
        { W.cursor with
          x := W.cols - 1, pending := true, armed := W.modes.wrap } ∧
      (W.print c).getCell W.cursor.x W.cursor.y =
        { base := c, marks := [], width := 1, pen := W.pen } := by
  have hj : W.joinsFlag c = false := joinsFlag_of_regional (regional_of_width (by omega))
  have h1 : W.printWrap = W.clearPending := by
    unfold Vt.printWrap
    rw [ite_eq_right (by simp [hp])]
  have h2 : W.clearPending.printWideWrap 1 = W.clearPending := by
    unfold Vt.printWideWrap
    rw [ite_eq_right (by simp)]
  have e :
    W.print c =
      {
        (((W.clearPending.printShift 1).printPut c 1).printAdvance 1).unpadAbove
          (((W.clearPending.printShift 1).printPut c 1).printAdvance 1).cursor.y with
        last := if Vt.repeatable (printableChar c) then some (printableChar c) else none } := by
    unfold Vt.print
    dsimp only
    rw [hpc, hw]
    simp only [show (1 == 0) = false from rfl, hj, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [h1, h2]
  have hRS := renderable_printShift (renderable_clearPending hR) 1
  have hF := frame_printShift W.clearPending 1
  have hcur :
    (W.clearPending.printShift 1).cursor =
      { W.cursor with
        pending := false, armed := false } := by
    rw [hF]
    rfl
  have hpen : (W.clearPending.printShift 1).pen = W.pen := by
    rw [hF]
    rfl
  have hput :
    (W.clearPending.printShift 1).printPut c 1 =
      ((W.clearPending.printShift 1).putCell W.cursor.x W.cursor.y
            { base := c, marks := [], width := 1, pen := W.pen }).mendRow
        W.cursor.x W.cursor.y := by
    have hcx : (W.clearPending.printShift 1).cursor.x = W.cursor.x := by rw [hcur]
    have hcy : (W.clearPending.printShift 1).cursor.y = W.cursor.y := by rw [hcur]
    unfold Vt.printPut
    dsimp only
    rw [ite_eq_right (by simp), ite_eq_right (by decide), hcx, hcy, hpen]
  have hgs : (W.clearPending.printShift 1).grid.size = W.rows := by
    rw [hRS.main.1, hF]
    rfl
  have hrs : ((W.clearPending.printShift 1).getRow W.cursor.y).size = W.cols := by
    rw [(rowOk_getRow hRS W.cursor.y).size, hF]
    rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · show (((W.clearPending.printShift 1).printPut c 1).printAdvance 1).cursor = _
    rw [cursor_printAdvance_ge _ 1
        (by
          rw [frame_printPut, hcur, hF]
          show W.cols ≤ W.cursor.x + 1
          omega),
      frame_printPut, hcur, hF]
    show
      { W.cursor with
          x := W.cols - 1, pending := true, armed := W.modes.wrap || false } =
        _
    rw [Bool.or_false]
  · show (((W.clearPending.printShift 1).printPut c 1).printAdvance 1).getCell _ _ = _
    rw [getCell_printAdvance, hput]
    exact
      getCell_write_mendRow_narrow _ _ _ _ rfl
        (by
          rw [hgs]
          exact hyr)
        (by
          rw [hrs]
          omega)

/-- VS16 printed with the cursor held on a glyph of one column in the last column lays the glyph,
VS16 among its marks, two columns wide after an early wrap in its pen. -/
theorem print_vs16_last (X : Vt) (c : Char) (p : Pen) (hx : X.cursor.x + 1 = X.cols)
    (hp : X.cursor.pending = true)
    (hcell : X.getCell X.cursor.x X.cursor.y = { base := c, marks := [], width := 1, pen := p })
    (hw : charWidth c = 1) (wrap : X.modes.wrap = true) (room : 2 ≤ X.cols) :
    X.print '\uFE0F' =
      Vt.layWide
        (Vt.wrapEarly
          { X with
            cursor :=
              { X.cursor with
                pending := false, armed := false } }
          p)
        { base := c, marks := ['\uFE0F'], width := 2, pen := p } := by
  have hpc : X.printChar '\uFE0F' = '\uFE0F' := printChar_high X _ (by decide) (by decide)
  have hmw : charWidth '\uFE0F' = 0 := by decide +kernel
  have hmc : X.markCol = X.cursor.x := by
    unfold Vt.markCol
    simp only [hp, ↓reduceIte, hcell]
    rw [ite_eq_right (by simp)]
  have hwd : X.widens '\uFE0F' = true := by
    unfold Vt.widens
    dsimp only
    rw [hmc, hcell]
    have hw' : Ref.width c = 1 := hw
    simp [Ref.glyphWidth, hw']
  have hpw :
    X.printWiden '\uFE0F' =
      Vt.layWide
        (Vt.wrapEarly
          { X with
            cursor :=
              { X.cursor with
                pending := false, armed := false } }
          p)
        { base := c, marks := ['\uFE0F'], width := 2, pen := p } := by
    unfold Vt.printWiden
    simp only [hmc, hcell, List.nil_append]
    rw [ite_eq_right (by omega), ite_eq_left (by simp [room, wrap])]
  unfold Vt.print
  simp only [hpc]
  rw [ite_eq_left (show (charWidth '\uFE0F' == 0 || X.joinsFlag '\uFE0F') = true by simp [hmw]),
    ite_eq_left hwd]
  split
  · rename_i hf
    exact absurd hf (by decide +kernel)
  · exact hpw

/-- A character of one column printed in the last column of row `y` with no wrap armed, then VS16,
wraps early: the glyph, VS16 among its marks, begins the next row two columns wide. -/
theorem vs16_key (V W : Vt) (c : Char) (y : Nat) (hR : Renderable W) (narrow : Ref.width c = 1)
    (hpc : W.printChar c = c) (hx : W.cursor.x + 1 = W.cols) (hy : W.cursor.y = y)
    (hp : W.cursor.armed = false) (wrap : W.modes.wrap = true) (room : 2 ≤ W.cols)
    (hbr : W.bot < W.rows) (below : y + 1 < W.rows ∧ y ≠ W.bot ∨ W.top < y ∧ y = W.bot)
    (hg : W.pstate = .ground) (hu : W.u8need = 0) (hcols : W.cols = V.cols) (hbot : W.bot = V.bot)
    (hpen : W.pen = V.pen) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, marks := ['\uFE0F'], width := 2, pen := V.pen } : Cell) y V
      ((W.print c).feed (Ref.utf8 [0xFE0F])) := by
  rw [← hpen]
  have hw : charWidth c = 1 := narrow
  have hyr : W.cursor.y < W.rows := by omega
  obtain ⟨hcur, hcell⟩ := print_last_narrow W c hR hpc hw hx hp hyr
  have hoff := off_print W c
  have hP1 : (W.print c).pstate = .ground := (congrArg OffScreen.pstate hoff).trans hg
  have hP2 : (W.print c).u8need = 0 := (congrArg OffScreen.u8need hoff).trans hu
  have hPc : (W.print c).cols = W.cols := cols_print W c
  have hPr : (W.print c).rows = W.rows := congrArg OffScreen.rows hoff
  have hPt : (W.print c).top = W.top := congrArg OffScreen.top hoff
  have hPb : (W.print c).bot = W.bot := congrArg OffScreen.bot hoff
  have hvs : Ref.utf8 [0xFE0F] = Render.utf8 '\uFE0F' := by decide +kernel
  rw [hvs, Render.utf8_feed_any_acc '\uFE0F' (by decide) hP1 hP2, ite_eq_right (by decide)]
  have hRX : Renderable ({ W.print c with u8acc := 0 } : Vt) :=
    renderable_congr (renderable_print hR c) rfl rfl rfl rfl rfl
  have hxX : ({ W.print c with u8acc := 0 } : Vt).cursor.x + 1 = W.cols := by
    show (W.print c).cursor.x + 1 = W.cols
    rw [hcur]
    show W.cols - 1 + 1 = W.cols
    omega
  have heq :=
    print_vs16_last ({ W.print c with u8acc := 0 } : Vt) c W.pen (hxX.trans hPc.symm)
      (by
        show (W.print c).cursor.pending = true
        rw [hcur])
      (by
        show (W.print c).getCell (W.print c).cursor.x (W.print c).cursor.y = _
        rw [hcur]
        show (W.print c).getCell (W.cols - 1) W.cursor.y = _
        rw [show W.cols - 1 = W.cursor.x by omega]
        exact hcell)
      hw
      (by
        show (W.print c).modes.wrap = true
        rw [wrap_print]
        exact wrap)
      (by
        show 2 ≤ (W.print c).cols
        rw [hPc]
        exact room)
  have hRF := heq ▸ renderable_print hRX '\uFE0F'
  rw [heq]
  exact
    wrapEarly_layWide V _ _ y rfl (renderable_congr hRX rfl rfl rfl rfl rfl) hRF
      (hxX.trans hPc.symm)
      (by
        show (W.print c).cursor.y = y
        rw [hcur]
        exact hy)
      (by
        show 2 ≤ (W.print c).cols
        rw [hPc]
        exact room)
      (by
        show (W.print c).bot < (W.print c).rows
        rw [hPb, hPr]
        exact hbr)
      (by
        show
          y + 1 < (W.print c).rows ∧ y ≠ (W.print c).bot ∨ (W.print c).top < y ∧ y = (W.print c).bot
        rw [hPr, hPb, hPt]
        exact below)
      (hPc.trans hcols) (hPb.trans hbot)

/-- The same, the character fed as UTF-8 from a terminal between sequences
(`Render.utf8_feed_any_acc`). -/
theorem vs16_feed (V W : Vt) (c : Char) (y : Nat) (hR : Renderable W) (narrow : Ref.width c = 1)
    (hpc : W.printChar c = c) (hx : W.cursor.x + 1 = W.cols) (hy : W.cursor.y = y)
    (hp : W.cursor.armed = false) (wrap : W.modes.wrap = true) (room : 2 ≤ W.cols)
    (hbr : W.bot < W.rows) (below : y + 1 < W.rows ∧ y ≠ W.bot ∨ W.top < y ∧ y = W.bot)
    (hg : W.pstate = .ground) (hu : W.u8need = 0) (hcols : W.cols = V.cols) (hbot : W.bot = V.bot)
    (hpen : W.pen = V.pen) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, marks := ['\uFE0F'], width := 2, pen := V.pen } : Cell) y V
      (((if c.toNat < 0x80 then W else { W with u8acc := 0 }).print c).feed
        (Ref.utf8 [0xFE0F])) := by
  split
  · exact vs16_key V W c y hR narrow hpc hx hy hp wrap room hbr below hg hu hcols hbot hpen
  · exact
      vs16_key V { W with u8acc := 0 } c y (renderable_congr hR rfl rfl rfl rfl rfl) narrow hpc hx
        hy hp wrap room hbr below hg hu hcols hbot hpen

/-- A character of one column printed at the last column of a row under autowrap, with the cursor
addressed there absolutely, then VS16, wraps early, the glyph two columns wide. -/
theorem vs16_wraps_early (v : Vt) (c : Char) (y : Nat) (hv : LiveReachableVt v)
    (between : v.atBoundary = true) (printable : Render.Printable c) (narrow : Ref.width c = 1)
    (drawn :
      Ref.decGraphic c = c ∨
        ((stick v).so && (stick v).g1 || !(stick v).so && (stick v).g0) = false)
    (wrap : v.getModes.wrap = true) (absolute : v.getModes.origin = false) (room : 2 ≤ v.colCount)
    (below : y + 1 < v.rowCount ∧ y ≠ (stick v).bot ∨ (stick v).top < y ∧ y = (stick v).bot) :
    Ref.WrapsEarly Vt.colCount Vt.getRow Vt.rowEnd stick
      ({ base := c, marks := ['\uFE0F'], width := 2, pen := v.getPen } : Cell) y v
      (v.feed
        (Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Ref.Seq.bytes (.print c) ++
          Ref.utf8 [0xFE0F])) := by
  have hg := good_of_liveReachable hv
  have hR := renderable_of_liveReachable hv
  have hb : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have hc1 := hg.colsPos
  have hc2 := hg.colsLe
  have hr2 := hg.rowsLe
  have hbr := hg.botLt
  have room' : 2 ≤ v.cols := room
  have absolute' : v.modes.origin = false := absolute
  have below' : y + 1 < v.rows ∧ y ≠ v.bot ∨ v.top < y ∧ y = v.bot := below
  have hyr : y < v.rows := by omega
  have hpc : v.printChar c = c := by
    rw [printChar_charset v c printable]
    rcases drawn with hd | hd
    · split
      · exact hd
      · rfl
    · have hd' : (v.shiftOut && v.g1Line || !v.shiftOut && v.g0Line) = false := hd
      simp only [hd', Bool.false_eq_true, ↓reduceIte]
  have hcup : Ref.Seq.bytes (.cup (y + 1) v.colCount) = Render.csiNum2 (y + 1) v.colCount 0x48 := by
    simp [Ref.Seq.bytes, Ref.csi, Ref.params, Render.csiNum2, Render.csiB, Conform.dec_eq_digits]
  rw [feed_append, feed_append, hcup,
    Render.cup_feed_eq (y + 1) v.colCount (by omega) hc1 (by omega)
      (by
        simp only [Vt.colCount]
        omega)
      hb.1 hb.2,
    Ref.Seq.bytes, ← Render.utf8_eq_utf8EncodeChar,
    Render.utf8_feed_any_acc (v := { v.moveTo (v.colCount - 1) (y + 1 - 1) with last := none }) c
      printable hb.1 hb.2]
  have hx :
    ({ v.moveTo (v.colCount - 1) (y + 1 - 1) with last := none } : Vt).cursor.x + 1 = v.cols := by
    simp only [Vt.moveTo, Vt.colCount]
    omega
  have hy : ({ v.moveTo (v.colCount - 1) (y + 1 - 1) with last := none } : Vt).cursor.y = y := by
    simp only [Vt.moveTo, absolute', Bool.false_eq_true, ↓reduceIte]
    omega
  exact
    vs16_feed v { v.moveTo (v.colCount - 1) (y + 1 - 1) with last := none } c y
      (renderable_congr hR rfl rfl rfl rfl rfl) narrow hpc hx hy rfl wrap room' hbr below' hb.1 hb.2
      rfl rfl rfl

end Terminal.Vt.Conform
