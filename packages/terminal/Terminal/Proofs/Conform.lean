module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Modes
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

/-- An OSC 0 or 2 payload, `0;` or `2;` and valid UTF-8, sets the title. -/
theorem oscFinish_text (w : Vt) (c : UInt8) (hc : c = 0x30 ∨ c = 0x32) (text : String) :
    w.oscFinish (#[] ++ (c :: 0x3B :: text.toUTF8.data.toList).toArray) =
      { w with
        pstate := .ground, title := text } := by
  have hd : String.fromUTF8? ⟨text.toByteArray.data⟩ = some text := by
    simp [String.fromUTF8?, text.isValidUTF8]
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
        simp only [List.length_cons, Array.length_toList, Array.size_empty]; omega)]
  rw [show ∀ w : Vt, w.feed [0x07] = w.step 0x07 from fun _ => rfl,
    step_of_osc_quiet (v := { v with pstate := .osc _ false }) 0x07 rfl hu]
  unfold Vt.stepOsc
  rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (by decide),
    oscFinish_text _ _ (by cases both <;> simp) text, settle_false (by rfl) (by exact hu)]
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

/-- SCOSC or SCORC with a parameter dispatches to nothing. -/
theorem scoParams_none {v : Vt} {t : CsiState} {p : PState} (ps : List Nat) (final : UInt8)
    (hf : final = 0x73 ∨ final = 0x75) (hps : ps ≠ []) (hi : t.ignore = false) (hpv : t.priv = 0)
    (hpar : t.params.toList = ps.map fun n => (n, false)) :
    Vt.csiDispatch { v with pstate := p } t final = { v with pstate := p } := by
  have hne : t.params.isEmpty = false := by
    rw [← Array.isEmpty_toList, hpar]
    cases ps with
    | nil => exact absurd rfl hps
    | cons a as => rfl
  rcases hf with rfl | rfl
  · unfold Vt.csiDispatch
    rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
    show (if (t.priv == 0x3F) = true then _ else if t.params.isEmpty = true then _ else _) = _
    rw [ite_eq_right (by simp [hpv]), ite_eq_right (by simp [hne])]
  · unfold Vt.csiDispatch
    rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
    show (if t.params.isEmpty = true then _ else _) = _
    rw [ite_eq_right (by simp [hne])]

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
  | metaBit => exact same_refl _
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
    rw [scoParams_none ps 0x73 (Or.inl rfl) hps hi hpv hpar,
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
  · obtain ⟨t, p, hpv, hi, hpar, he⟩ :=
      csi_codes_feed ps 0x75 hps hlen hle (by decide) (by decide) hg hu
    rw [Ref.Seq.bytes, he]
    refine same_ground_last (by not_print) ?_
    rw [scoParams_none ps 0x75 (Or.inr rfl) hps hi hpv hpar,
      show Ref.Seq.act (screenOf v) (.scorc ps) = screenOf v from ite_eq_right hps]
    exact same_refl _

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

theorem conf_memLock {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    Ref.Same (screenOf (v.feed Ref.Seq.memLock.bytes)) (Ref.Seq.apply (screenOf v) .memLock) := by
  rw [Ref.Seq.bytes, esc_feed_ground 0x6C hg hu rfl hu]
  refine same_last (by not_print) ?_
  exact same_of_eq (memLock_ok { v with pstate := .esc })

theorem conf_memUnlock {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    Ref.Same (screenOf (v.feed Ref.Seq.memUnlock.bytes))
      (Ref.Seq.apply (screenOf v) .memUnlock) := by
  rw [Ref.Seq.bytes, esc_feed_ground 0x6D hg hu rfl hu]
  refine same_last (by not_print) ?_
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
    (hp : Ref.Plain Vt.colCount Vt.rowCount Vt.getRow Vt.getModes Vt.repeats v s) (hs : s.Ok) :
    Ref.Same (screenOf (v.feed s.bytes)) (Ref.Seq.apply (screenOf v) s) := by
  have hf := facts_of_live hv hp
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
  | memLock => exact conf_memLock hg hu
  | memUnlock => exact conf_memUnlock hg hu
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
      print_format hs]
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
            Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getPen Vt.getModes
              Vt.getSlots stick Vt.windowTitle Vt.repeats v (screen v)) ∧
          ∀ (v : Vt) (s : Ref.Seq),
            Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v →
              v.atBoundary = true →
              Ref.Plain Vt.colCount Vt.rowCount Vt.getRow Vt.getModes Vt.repeats v s →
              s.Ok → Ref.Same (screen (v.feed s.bytes)) (Ref.Seq.apply (screen v) s)) :
    ∃ screen : Vt → Ref.Screen,
      (∀ v,
          Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getPen Vt.getModes Vt.getSlots
            stick Vt.windowTitle Vt.repeats v (screen v)) ∧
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
    Ref.Reads Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getPen Vt.getModes Vt.getSlots stick
      Vt.windowTitle Vt.repeats v (screenOf v) :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [stick], rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem keeps_all {v : Vt} (hb : v.atBoundary = true) (k : Ref.Kept) (hk : k.Ok) :
    (∀ y, (v.feed k.bytes).getRow y = v.getRow y) ∧
      (v.feed k.bytes).cursorPos = v.cursorPos ∧
      (v.feed k.bytes).getPen = v.getPen ∧
      (v.feed k.bytes).getModes = v.getModes ∧
      (v.feed k.bytes).getSlots = v.getSlots ∧
      stick (v.feed k.bytes) = stick v ∧
      (v.feed k.bytes).windowTitle = v.windowTitle ∧ (v.feed k.bytes).atBoundary = true := by
  rw [keeps hb k hk]
  exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb⟩

/-- A cell two agreeing screens share. -/
theorem Same.cell_at {a b : Ref.Screen} (h : Ref.Same a b) {x y : Nat} (hy : y < a.rows)
    (hx : x < a.cols) : a.cell x y = b.cell x y := h.2.2.1 y hy x hx

/-- A cell a screen reads from its terminal. -/
theorem Reads.cell_at {V : Type} {colCount rowCount : V → Nat} {getRow : V → Nat → Row}
    {cursorPos : V → Nat × Nat} {getPen : V → Pen} {getModes : V → Modes} {getSlots : V → Slots}
    {stick : V → Sticky} {windowTitle : V → String} {repeats : V → Option Char} {v : V}
    {s : Ref.Screen}
    (h :
      Ref.Reads colCount rowCount getRow cursorPos getPen getModes getSlots stick windowTitle
        repeats v s)
    {x y : Nat} (hy : y < rowCount v) (hx : x < colCount v) :
    s.cell x y = (getRow v y).getD x default := h.2.2.1 y (h.2.1 ▸ hy) x (h.1 ▸ hx)

/-- A print one column before the right edge of a two-column screen leaves the cursor in the last
column, whatever the screen's deferred wrap. -/
theorem print_x (s : Ref.Screen) (c : Char) (hc : s.cols = 2) (hx : s.x = 1) :
    (s.print c).x = 1 := by
  have hl : ∀ t : Ref.Screen, t.lineFeed.x = t.x ∧ t.lineFeed.cols = t.cols := by
    intro t
    unfold Ref.Screen.lineFeed
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  unfold Ref.Screen.print
  dsimp only [Ref.Screen.put]
  by_cases hp : s.pending = true ∧ s.modes.wrap = true
  · rw [ite_eq_left hp]
    have := hl s.cr
    rw [this.1, this.2]
    simp [Ref.Screen.cr, hc]
  · rw [ite_eq_right hp]
    simp [hc, hx]

/-- A print that does not wrap first, with no wrap pending or autowrap off, keeps the cursor's
row. -/
theorem print_y (s : Ref.Screen) (c : Char) (h : ¬(s.pending = true ∧ s.modes.wrap = true)) :
    (s.print c).y = s.y := by
  unfold Ref.Screen.print
  dsimp only [Ref.Screen.put]
  rw [ite_eq_right h]
  split <;> rfl

/-- A print from the last column that does not wrap first leaves a wrap pending there, with
autowrap on or off. -/
theorem print_arms (s : Ref.Screen) (c : Char) (h : ¬(s.pending = true ∧ s.modes.wrap = true))
    (hx : s.x + 1 = s.cols) : (s.print c).pending = true := by
  unfold Ref.Screen.print
  dsimp only [Ref.Screen.put]
  rw [ite_eq_right h]
  simp [hx]

/-- A print with a wrap pending under autowrap, off the region's bottom and above the screen's last
row, wraps to the next row first. -/
theorem print_wrap_y (s : Ref.Screen) (c : Char) (hp : s.pending = true) (hw : s.modes.wrap = true)
    (hb : s.y ≠ s.bot) (hr : s.y + 1 < s.rows) : (s.print c).y = s.y + 1 := by
  have hl : s.cr.lineFeed.y = s.y + 1 := by simp [Ref.Screen.lineFeed, Ref.Screen.cr, hb, hr]
  unfold Ref.Screen.print
  dsimp only [Ref.Screen.put]
  rw [ite_eq_left (show s.pending = true ∧ s.modes.wrap = true from ⟨hp, hw⟩)]
  split <;> exact hl

/-- IL inside the region moves the cursor to the first column. -/
theorem il_x (s : Ref.Screen) (n : Nat) (h : ¬(s.y < s.top ∨ s.bot < s.y)) :
    (Ref.Seq.apply s (.il n)).x = 0 := by
  rw [apply_of_ne s (by not_print)]
  simp only [Ref.Seq.act, h, ↓reduceIte]

/-- xterm's Erase Saved Lines (`CSI 3 J`), fed between sequences, empties the history, leaves REP
no character and leaves every other field as it was. -/
theorem feed_eraseSaved {v : Vt} (hb : v.atBoundary = true) :
    v.feed Ref.eraseSaved =
      { v with
        sb := {}, last := none } := by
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
        sb := {}, last := none })
      (w := { v with last := none }) rfl later

/-- Without autowrap, a print short of the last column moves the cursor one column on and keeps
the modes and the width. -/
theorem print_nowrap (s : Ref.Screen) (c : Char) (hw : s.modes.wrap = false)
    (hx : s.x + 1 < s.cols) :
    (s.print c).x = s.x + 1 ∧ (s.print c).modes = s.modes ∧ (s.print c).cols = s.cols := by
  have hn : ¬s.cols ≤ s.x + 1 := by omega
  simp [Ref.Screen.print, Ref.Screen.put, hw, hn]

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

/-- A print short of the last column leaves no wrap pending, whatever the screen's. -/
theorem print_pending (s : Ref.Screen) (c : Char) (hx : s.x + 1 < s.cols) :
    (s.print c).pending = false := by
  have h1 : ¬s.cols ≤ 1 := by omega
  have h2 : ¬s.cols ≤ s.x + 1 := by omega
  unfold Ref.Screen.print Ref.Screen.lineFeed Ref.Screen.cr Ref.Screen.put Ref.Screen.scrollUp
  repeat' split
  all_goals simp only [h1, h2, ↓reduceIte]

/-- REP 3 on a screen of one row and two columns, from its last column with no wrap pending,
prints its character a screenful of times, twice: the second print wraps, scrolling the row away,
and leaves the last column blank. -/
theorem rep_wraps (s : Ref.Screen) {c : Char} (hl : s.last = some c) (hc : s.cols = 2)
    (hr : s.rows = 1) (hx : s.x = 1) (hy : s.y = 0) (hp : s.pending = false)
    (hw : s.modes.wrap = true) (hb : s.bot = 0) :
    (Ref.Seq.apply s (.rep 3)).cell 1 0 = Ref.blank s.pen := by
  show (Ref.Seq.act s (.rep 3)).cell 1 0 = _
  simp only [Ref.Seq.act, hl, hc, hr]
  show ((s.print c).print c).cell 1 0 = _
  simp [Ref.Screen.print, Ref.Screen.put, Ref.Screen.lineFeed, Ref.Screen.cr, Ref.Screen.scrollUp,
    hc, hx, hy, hp, hw, hb]

/-- A print at the top left of a screen whose region ends on its first row, of a character DEC
Special Graphics leaves as it is, draws that character there, whatever the deferred wrap. -/
theorem print_origin (s : Ref.Screen) (c : Char) (hg : Ref.decGraphic c = c) (hx : s.x = 0)
    (hy : s.y = 0) (hb : s.bot = 0) : ((s.print c).cell 0 0).base = c := by
  unfold Ref.Screen.print Ref.Screen.lineFeed Ref.Screen.cr Ref.Screen.put Ref.Screen.scrollUp
  repeat' split
  all_goals simp_all
  all_goals split <;> simp

/-- HP's memory lock above the region's bottom makes the cursor's row the region's top. -/
theorem memLock_top (s : Ref.Screen) (h : s.y < s.bot) : (Ref.Seq.apply s .memLock).top = s.y := by
  show (Ref.Seq.act s .memLock).top = _
  simp only [Ref.Seq.act, h, ↓reduceIte]

/-- A screen agreeing with one that stashes a cursor, and stashing a screen too, stashes the same
cursor. -/
theorem Same.main_some {a b : Ref.Screen} (h : Ref.Same a b) (ha : a.main.isSome = true)
    (g' : Ref.Grid) (c' : Ref.Saved) (hb : b.main = some (g', c')) :
    ∃ g, a.main = some (g, c') := by
  obtain ⟨⟨g, c⟩, hm⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨g'', e, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.1 g c hm
  rw [hb] at e
  cases e
  exact ⟨g, hm⟩

end Terminal.Vt.Conform
