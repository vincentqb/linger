module

public import Terminal.CoreSpec
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Quiet
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Screen

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # How the terminal reads a token

What the emulator does with whole tokens (`Stream.Token`) fed between control sequences and
characters: the title moves only through the steps that set it, a control sequence or an OSC
leaves the parser in ground, and a byte the terminal reads folded, raised to 8 bits, steps it as
the byte itself does (`step_raised`). From any terminal, ESC leaves it folding (`step_esc_any`),
and `ESC [` opens a fresh collector (`esc_open_csi`). What the mediator makes of a token is
`Terminal.Proofs.Sent`. -/

namespace Terminal.Vt.Conform

open Terminal.Vt Terminal.Render

/-! ## The title -/

theorem tt_foldl {α : Type} (f : Vt → α → Vt) (hf : ∀ w a, (f w a).title = w.title) (l : List α)
    (v : Vt) : (l.foldl f v).title = v.title := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hf]

theorem tt_scrollUp (v : Vt) : v.scrollUp.title = v.title := by rw [Vt.scrollUp, scrollUpIn_fields]

theorem tt_lineFeed (v : Vt) : v.lineFeed.title = v.title := by rw [frame_lineFeed]

theorem tt_reverseIndex (v : Vt) : v.reverseIndex.title = v.title := by rw [frame_reverseIndex]

theorem tt_setMode (v : Vt) (p : Bool) (n : Nat) (on : Bool) :
    (v.setMode p n on).title = v.title := by
  unfold Vt.setMode
  repeat' split
  all_goals
    first
    | rfl
    | rw [frame_toAlt]
    | rw [frame_toMain]
    | rw [frame_enterAlt]
    | rw [frame_leaveAltClear]
    | rw [frame_leaveAlt]

theorem tt_tab (v : Vt) : v.tab.title = v.title := rfl

theorem tt_clearPending (v : Vt) : v.clearPending.title = v.title := rfl

theorem tt_scrollDown (v : Vt) : v.scrollDown.title = v.title := rfl

theorem tt_backTab (v : Vt) : v.backTab.title = v.title := rfl

theorem tt_setModes (v : Vt) (p : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    (v.setModes p ps on).title = v.title := by
  unfold Vt.setModes
  exact tt_foldl _ (fun w (q : Nat × Bool) => tt_setMode w _ q.1 _) _ _

theorem tt_restoreMode (v : Vt) (n : Nat) : (v.restoreMode n).title = v.title := by
  unfold Vt.restoreMode
  split
  all_goals
    first
    | exact tt_setMode _ _ _ _
    | rfl

theorem tt_print (w : Vt) (c : Char) : (w.print c).title = w.title :=
  congrArg OffScreen.title (off_print w c)

theorem tt_csiDispatch (v : Vt) (s : CsiState) (final : UInt8) :
    (v.csiDispatch s final).title = v.title := by
  fun_cases Vt.csiDispatch v s final
  all_goals try simp only [Vt.repeatAtMost, tt_clearPending]
  all_goals
    first
    | with_reducible exact tt_foldl _ (fun w _ => tt_print w _) _ _
    | rfl
    | (rw [frame_eraseScreen])
    | (rw [frame_eraseLine])
    | (rw [frame_insertLines])
    | (rw [frame_deleteLines])
    | exact tt_foldl _ (fun w _ => tt_tab w) _ _
    | exact tt_foldl _ (fun w _ => tt_scrollUp w) _ _
    | exact tt_foldl _ (fun w _ => tt_scrollDown w) _ _
    | exact tt_foldl _ (fun w _ => tt_backTab w) _ _
    | exact tt_setModes _ _ _ _
    | exact tt_foldl _ (fun w (q : Nat × Bool) => tt_restoreMode w q.1) _ _
    | exact tt_foldl (fun w (q : Nat × Bool) => w.saveMode q.1) (fun _ _ => rfl) _ _

theorem atBoundary_of {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.atBoundary = true := by
  unfold Vt.atBoundary; simp [hg, hu]

theorem oscFinish_title (v : Vt) (acc : Array UInt8) (st : Bool) :
    (v.oscFinish acc).title = Stream.Token.retitle v.title (.osc acc.toList st) ∧
      (v.oscFinish acc).pstate = .ground ∧ (v.oscFinish acc).u8need = v.u8need := by
  unfold Vt.oscFinish Stream.Token.retitle
  dsimp only
  simp only [Cut.title_eq]
  split
  all_goals (try split)
  all_goals (try split)
  all_goals simp_all
  all_goals (obtain ⟨a, ha, rfl⟩ := ‹∃ a, _ ∧ _›; rw [ha]; rfl)

theorem tt_ctl (v : Vt) (b : UInt8) : (v.ctl b).title = v.title := by
  unfold Vt.ctl
  repeat' split
  all_goals
    first
    | rfl
    | exact tt_lineFeed v
    | exact tt_print v _

/-- A CSI with a private marker, `<` to `?`, and parameters, from a quiet ground state, is one
dispatch. -/
theorem csi_marker_codes_feed {v : Vt} {mk : UInt8} (hm1 : 0x3C ≤ mk) (hm2 : mk ≤ 0x3F)
    (codes : List Nat) (final : UInt8) (hcap : codes.length ≤ 30) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      v.feed ([0x1B, 0x5B, mk] ++ joinSemi codes ++ [final]) =
        { Vt.csiDispatch { v with pstate := p } t final with
          pstate := .ground, last := none } := by
  rw [List.append_assoc, feed_append, csi_marker_open_eq hg hu hm1 hm2]
  cases codes with
  | nil =>
    rw [show joinSemi [] ++ [final] = [final] from rfl,
      show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl,
      csi_final_step_eq (v := { v with pstate := .csi ({ priv := mk } : CsiState) }) (s :=
        ({ priv := mk } : CsiState)) final rfl hu rfl h1 h2]
    exact ⟨_, _, rfl⟩
  | cons c cs =>
    rw [feed_append]
    obtain ⟨s1, hframe⟩ :=
      csi_param_run_frame (joinSemi (c :: cs)) (v :=
        { v with pstate := .csi ({ priv := mk } : CsiState) }) rfl hu
        (paramBytes_joinSemi (c :: cs))
    obtain ⟨s', hs', hhave, hsub, hpriv, hinter, hign, hsize, hpush⟩ :=
      csi_joinSemi_feed (c :: cs) (v := { v with pstate := .csi ({ priv := mk } : CsiState) }) rfl
        rfl rfl rfl (by simp) (by simpa using hcap)
    have hid : s1 = s' := by
      rw [hframe] at hs'
      exact PState.csi.inj hs'
    rw [hid] at hframe
    rw [hframe, show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl]
    rw [csi_final_step_eq (v := { v with pstate := .csi s' }) (s := s') final rfl hu
        (by simpa using hinter) h1 h2]
    unfold Vt.csiFinish
    dsimp only
    rw [ite_eq_left hhave,
      ite_eq_right
        (by
          simp; omega)]
    exact ⟨_, _, rfl⟩

theorem esc_rest (w : Vt) (f : UInt8) (hu : w.u8need = 0) (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E)
    (h3 : f ≠ 0x50) (h4 : f ≠ 0x58) (h5 : f ≠ 0x5B) (h6 : f ≠ 0x5D) (h7 : f ≠ 0x5E) (h8 : f ≠ 0x5F)
    (hc : f ≠ 0x63) :
    (w.stepEsc f).title = w.title ∧ (w.stepEsc f).pstate = .ground ∧ (w.stepEsc f).u8need = 0 := by
  obtain ⟨hf, hcn, hh⟩ := plain_of_bounds h1 h2
  have h1' := UInt8.le_iff_toNat_le.mp h1
  have h2' := UInt8.le_iff_toNat_le.mp h2
  simp only [UInt8.reduceToNat] at h1' h2'
  have hesc : f ≠ 0x1B := by
    rintro rfl; exact absurd h1 (by decide)
  have hdel : f ≠ 0x7F := by
    rintro rfl; exact absurd h2 (by decide)
  unfold Vt.stepEsc
  rw [hf]
  dsimp only
  rw [hcn, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  split
  all_goals
    first
    | (exfalso; contradiction)
    | exact ⟨rfl, rfl, hu⟩
    | exact ⟨tt_lineFeed _, rfl, (un_lineFeed _).trans hu⟩
    | exact ⟨tt_lineFeed _, rfl, (un_lineFeed _).trans hu⟩
    | exact ⟨tt_reverseIndex _, rfl, (un_reverseIndex _).trans hu⟩
    | skip
  have e1 : ¬((decide (f ≥ 32) && decide (f ≤ 47)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le]
    simp
    omega
  have e2 : (decide (f ≥ 48) && decide (f ≤ 126)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le]
    simp
    omega
  rw [ite_eq_right e1, ite_eq_left e2]
  exact ⟨rfl, rfl, hu⟩

/-- A control sequence token, from a quiet ground state, is one dispatch, and clears REP's
character. -/
theorem csi_token_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (m : Option UInt8)
    (ps : List Nat) (f : UInt8) (ht : (Stream.Token.csi m ps f).Ok) :
    ∃ (t : CsiState) (p : PState),
      v.feed (Stream.Token.csi m ps f).bytes =
        { Vt.csiDispatch { v with pstate := p } t f with
          pstate := .ground, last := none } := by
  obtain ⟨hm, hcap, hle, h1, h2⟩ := ht
  cases m with
  | none =>
    rw [Stream.Token.bytes,
      show [0x1B, 0x5B] ++ (none : Option UInt8).toList ++ Vt.Ref.params ps ++ [f] = Vt.Ref.csi ps f
        from by simp [Vt.Ref.csi]]
    cases ps with
    | nil => exact ⟨_, _, csi_bare_feed f h1 h2 hg hu⟩
    | cons c
      cs =>
      obtain ⟨t, p, -, -, -, he⟩ := csi_codes_feed (c :: cs) f (by simp) hcap hle h1 h2 hg hu
      exact ⟨t, p, he⟩
  | some mk =>
    obtain ⟨hm1, hm2⟩ := hm mk (by simp)
    rw [Stream.Token.bytes,
      show
        [0x1B, 0x5B] ++ (some mk).toList ++ Vt.Ref.params ps ++ [f] =
          [0x1B, 0x5B, mk] ++ joinSemi ps ++ [f]
        from by simp [params_eq_joinSemi]]
    exact csi_marker_codes_feed hm1 hm2 ps f hcap h1 h2 hg hu

/-! ## A byte raised to 8 bits

Within a sequence the terminal reads a byte from A0 to FE as the byte 0x80 below it (`fold`):
after an ESC, alone or within an OSC or a string, and within a control sequence (`Folding`), such
a byte steps the terminal as the byte itself does (`step_raised`). From any terminal, ESC leaves it
folding (`step_esc_any`), and `ESC [` opens a fresh collector (`esc_open_csi`). -/

/-- Where the terminal reads the byte after it folded (`fold`), with no character pending: after
an ESC, alone or within an OSC or a string, and within a control sequence. -/
def Folding (u : Vt) : Prop :=
  u.u8need = 0 ∧
    (u.pstate = .esc ∨
      (∃ acc, u.pstate = .osc acc true) ∨
      (∃ sos, u.pstate = .str sos true) ∨ ∃ s, u.pstate = .csi s)

/-- A terminal that folds holds no C1 byte. -/
theorem Folding.ne_c1 {u : Vt} (h : Folding u) (p : PState) : u.pstate ≠ .c1 p := by
  rcases h.2 with he | ⟨acc, he⟩ | ⟨sos, he⟩ | ⟨s, he⟩ <;> rw [he] <;> exact fun h => nomatch h

/-- A byte from space to `~` raised by 0x80 lies from A0 to FE, -/
theorem raised_toNat {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) :
    (b + 0x80).toNat = b.toNat + 0x80 := by
  rw [UInt8.toNat_add]
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat, Nat.reducePow] at h1 h2 ⊢
  omega

/-- …which the terminal folds back to the byte itself (`fold`), -/
theorem fold_raised {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) : fold (b + 0x80) = b := by
  have hn := raised_toNat h1 h2
  have h1' := UInt8.le_iff_toNat_le.mp h1
  have h2' := UInt8.le_iff_toNat_le.mp h2
  simp only [UInt8.reduceToNat] at h1' h2'
  unfold fold
  rw [ite_eq_left
      ⟨UInt8.le_iff_toNat_le.mpr
          (by
            rw [hn]; simp only [UInt8.reduceToNat]; omega),
        UInt8.lt_iff_toNat_lt.mpr
          (by
            rw [hn]; simp only [UInt8.reduceToNat]; omega)⟩,
    UInt8.add_sub_cancel]

/-- …and which cancels nothing. -/
theorem raised_not_cancel {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) :
    ¬((b + 0x80 == 0x18 || b + 0x80 == 0x1A) = true) := by
  rw [Mediation.not_cancel_of_ge
      (UInt8.le_iff_toNat_le.mpr
        (by
          rw [raised_toNat h1 h2]; simp only [UInt8.reduceToNat]; omega))]
  exact Bool.false_ne_true

/-- An OSC's ESC meets the byte after it folded, unless that byte cancels, -/
theorem stepOsc_esc (u : Vt) (acc : Array UInt8) {x : UInt8}
    (h : ¬((x == 0x18 || x == 0x1A) = true)) : u.stepOsc acc true x = u.oscEscape acc (fold x) := by
  unfold Vt.stepOsc
  rw [ite_eq_right h, ite_eq_left rfl]

/-- …and so does a string's. -/
theorem stepStr_esc (u : Vt) (sos : Bool) {x : UInt8} (h : ¬((x == 0x18 || x == 0x1A) = true)) :
    u.stepStr sos true x = u.strEscape sos (fold x) := by
  unfold Vt.stepStr
  rw [ite_eq_right h, ite_eq_left rfl]

/-- **A byte the terminal reads folded, raised to 8 bits, steps it as the byte itself does.** -/
theorem step_raised {u : Vt} (hu : Folding u) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) :
    u.step (b + 0x80) = u.step b := by
  have hr := fold_raised h1 h2
  have hf := fold_of_le_7e h2
  have hc1 := raised_not_cancel h1 h2
  have hc2 : ¬((b == 0x18 || b == 0x1A) = true) := by
    rw [Mediation.not_cancel_of_ge h1]; exact Bool.false_ne_true
  obtain ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩ | ⟨s, he⟩⟩ := hu
  · rw [step_of_esc_quiet (b + 0x80) he hz, step_of_esc_quiet b he hz]
    unfold Vt.stepEsc
    rw [hr, hf]
  · rw [step_of_osc_quiet (b + 0x80) he hz, step_of_osc_quiet b he hz, stepOsc_esc _ _ hc1,
      stepOsc_esc _ _ hc2, hr, hf]
  · have hp : u.pstate ≠ .ground := by simp [he]
    rw [step_of_str (b + 0x80) he, step_of_str b he, abortUtf8_of_uz (b + 0x80) hz,
      abortUtf8_of_uz b hz, prints_of_ps (b + 0x80) hp, prints_of_ps b hp, stepStr_esc _ _ hc1,
      stepStr_esc _ _ hc2, hr, hf]
  · rw [step_of_csi_quiet (b + 0x80) he hz, step_of_csi_quiet b he hz]
    unfold Vt.stepCsi
    rw [hr, hf]

/-- ESC leaves no character pending. -/
theorem esc_abort (v : Vt) : (v.abortUtf8 0x1B).u8need = 0 := by
  have hf : v.fits 0x1B = false := by
    unfold Vt.fits
    repeat' split
    all_goals rfl
  unfold Vt.abortUtf8
  rw [hf]
  split
  · exact un_print _ _
  · rename_i h
    simp at h
    omega

/-- From any terminal, ESC leaves no character pending, and the parser after an ESC: at the start
of a sequence, or inside the OSC or string it was in. -/
theorem step_esc_any (v : Vt) :
    (v.step 0x1B).u8need = 0 ∧
      ((v.step 0x1B).pstate = .esc ∨
        (∃ acc, (v.step 0x1B).pstate = .osc acc true) ∨
        ∃ sos, (v.step 0x1B).pstate = .str sos true) := by
  have hu := esc_abort v
  cases h : v.pstate with
  | ground =>
    rw [step_of_ground 0x1B h]
    exact ⟨hu, .inl rfl⟩
  | esc =>
    rw [step_of_esc 0x1B h]
    have he : (v.abortUtf8 0x1B).stepEsc 0x1B = v.abortUtf8 0x1B := rfl
    rw [he]
    exact ⟨hu, .inl ((ps_abortUtf8 _ _).trans h)⟩
  | escInter i =>
    rw [step_of_escInter 0x1B h]
    exact ⟨(un_stepEscInter _ _ _).trans hu, .inl rfl⟩
  | csi s =>
    rw [step_of_csi 0x1B h]
    exact ⟨(un_stepCsi _ _ _).trans hu, .inl rfl⟩
  | osc acc e =>
    rw [step_of_osc 0x1B h]
    refine ⟨uz_stepOsc _ _ _ hu, .inr (.inl ⟨acc, ?_⟩)⟩
    cases e with
    | false => rfl
    | true =>
      have he : (v.abortUtf8 0x1B).stepOsc acc true 0x1B = v.abortUtf8 0x1B := rfl
      rw [he]
      exact (ps_abortUtf8 _ _).trans h
  | str sos e =>
    rw [step_of_str 0x1B h]
    refine ⟨uz_stepStr _ _ _ hu, .inr (.inr ⟨sos, ?_⟩)⟩
    cases e with
    | false => rfl
    | true =>
      have he : (v.abortUtf8 0x1B).stepStr sos true 0x1B = v.abortUtf8 0x1B := rfl
      rw [he]
      exact (ps_abortUtf8 _ _).trans h
  | c1
    p =>
    have hw : (v.resume 0x1B).pstate = .ground := by
      unfold Vt.resume
      rw [h]
      rfl
    have hs :
      v.step 0x1B =
        Vt.settle (((v.resume 0x1B).abortUtf8 0x1B).prints 0x1B)
          (((v.resume 0x1B).abortUtf8 0x1B).stepGround 0x1B) := by
      unfold Vt.step
      dsimp only
      rw [ps_abortUtf8, hw]
    rw [hs]
    exact ⟨esc_abort _, .inl rfl⟩

/-- …so the terminal folds the byte after an ESC, -/
theorem folding_esc (v : Vt) : Folding (v.step 0x1B) :=
  let ⟨hz, h⟩ := step_esc_any v
  ⟨hz, h.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h))⟩

/-- …and **from any terminal, `ESC [` opens a fresh collector** with no character pending: an OSC
or a string the terminal was in ends at the ESC the `[` follows. -/
theorem esc_open_csi (v : Vt) :
    ((v.step 0x1B).step 0x5B).u8need = 0 ∧ ((v.step 0x1B).step 0x5B).pstate = .csi {} := by
  obtain ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩⟩ := step_esc_any v
  · rw [step_of_esc_quiet 0x5B he hz]
    exact ⟨hz, rfl⟩
  · rw [step_of_osc_quiet 0x5B he hz, stepOsc_esc _ _ (x := 0x5B) (by decide)]
    exact ⟨hz, rfl⟩
  · rw [step_of_str 0x5B he, abortUtf8_of_uz 0x5B hz, stepStr_esc _ _ (x := 0x5B) (by decide)]
    exact ⟨hz, rfl⟩

/-- BEL or ST ends an OSC whose ESC is not pending, with no character pending, at one `oscFinish`,
and clears REP's character. -/
theorem osc_end_feed {w : Vt} {acc : Array UInt8} (hw : w.pstate = .osc acc false)
    (hwu : w.u8need = 0) (st : Bool) :
    w.feed (if st = true then [0x1B, 0x5C] else [0x07]) =
      { w.oscFinish acc with last := none } := by
  cases st with
  | false =>
    show w.step 0x07 = _
    rw [step_of_osc_quiet 0x07 hw hwu]
    unfold Vt.stepOsc
    rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (by decide),
      settle_false (ps_oscFinish _ _)
        (by
          rw [un_oscFinish]; exact hwu)]
  | true =>
    show (w.step 0x1B).step 0x5C = _
    rw [step_of_osc_quiet 0x1B hw hwu]
    have e1 : w.stepOsc acc false 0x1B = { w with pstate := .osc acc true } := by
      unfold Vt.stepOsc
      rw [ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (by decide),
        ite_eq_left (by decide)]
    rw [e1, settle_of_ps _ (by simp),
      step_of_osc_quiet (v := { w with pstate := .osc acc true }) 0x5C rfl hwu,
      stepOsc_esc _ _ (x := 0x5C) (by decide), show fold (0x5C : UInt8) = 0x5C by decide]
    unfold Vt.oscEscape
    rw [ite_eq_right (by decide), ite_eq_left (by decide),
      settle_false (ps_oscFinish _ _)
        (by
          rw [un_oscFinish]; exact hwu)]
    rfl

/-- An OSC token, from a quiet ground state, is one `oscFinish` of its payload, and clears REP's
character. -/
theorem osc_token_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (pl : List UInt8)
    (st : Bool) (ht : (Stream.Token.osc pl st).Ok) :
    v.feed (Stream.Token.osc pl st).bytes =
      { Vt.oscFinish { v with pstate := .osc (#[] ++ pl.toArray) false } (#[] ++ pl.toArray) with
        last := none } := by
  obtain ⟨hp, hcap⟩ := ht
  have hcap' : pl.length + 3 ≤ 256 := hcap
  rw [Stream.Token.bytes, List.append_assoc, feed_append, feed_cons, esc_step_eq hg hu, feed_cons,
    feed_nil, step_of_esc_quiet (v := { v with pstate := .esc }) 0x5D rfl hu,
    show Vt.stepEsc { v with pstate := .esc } 0x5D = { v with pstate := .osc #[] false } from rfl,
    settle_of_ps _ (by simp), feed_append,
    osc_run pl (v := { v with pstate := .osc #[] false }) (acc := #[]) rfl hu hp
      (by
        simp; omega)]
  exact osc_end_feed (w := { v with pstate := .osc (#[] ++ pl.toArray) false }) rfl hu st

/-- A printable ASCII character takes a cell in either character set, and is then the one REP
repeats. -/
theorem print_last (w : Vt) (c : Char) (h1 : 0x20 ≤ c.toNat) (h2 : c.toNat < 0x7F) :
    (w.print c).last = some c := by
  unfold Vt.print
  dsimp only
  rw [printChar_width w c ⟨h1, by omega, by omega⟩ (charWidth_low c (by omega)),
    joinsFlag_one w c ⟨h1, by omega, by omega⟩ (charWidth_low c (by omega))]
  simp only [show (1 == 0) = false from rfl, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [printableChar_of c ⟨h1, by omega, by omega⟩,
    ite_eq_left (repeatable_one ⟨h1, by omega, by omega⟩ (charWidth_low c (by omega)))]

end Terminal.Vt.Conform
