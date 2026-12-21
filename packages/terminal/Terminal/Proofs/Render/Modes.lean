module

public import Terminal.CoreSpec
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Cut
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Conform.Parse
import all Init.Data.String.Legacy
import all Terminal.Proofs.Marked

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The modes, both directions: the hand-back and the restore

The lead-in that grounds any receiver, the hand-back's canonical modes
(`leave_canonical`), `MMap` (modes-from-ground with per-chunk transforms), and the
value claims that `restore` installs the session's pen in any receiver (`restore_pen_any`) and its
modes through the final `CUP` (`restore_modes_placed`), behind `replay_restores` in
`packages/terminal/Challenge.lean`. -/

namespace Terminal.Render

open Terminal.Vt

/-! ### The lead-in grounds any receiver

`Ends`, `Quiet` and `Keeps` all assume the receiver starts in `ground`, and a claim
about every receiver cannot: a client left mid-OSC or mid-DCS swallows every byte until
its terminator, so a restore stream fed to one without a lead-in would display nothing
at all.

`prologueAnsi` leads with `ESC \` for that reason, and these are the theorems saying
it works — the `packages/terminal/Terminal/Tests/Render.lean` `midOsc`/`midDcs` cases in proof form, over *all*
receivers rather than five of them. Split in two so that each proof unfolds one
`Vt.step`: where `ESC` lands, and what `\` does from there. -/

theorem un_abortUtf8_esc (w : Vt) : (w.abortUtf8 0x1B).u8need = 0 := by
  unfold Vt.abortUtf8
  split
  · exact (un_print _ _).trans rfl
  · rename_i h
    simp only [fits_of_lt w (show (0x1B : UInt8) < 0x80 by decide), Bool.not_false, Bool.and_true,
      decide_eq_true_eq] at h
    omega

/-- Where `ESC` lands, from anywhere: `.esc` (including an interrupted
intermediate sequence and a held C1 byte), or one of the two string states with its ST check
armed. The following `\` finishes each of these states. -/
theorem esc_lands (w : Vt) :
    ((w.step 0x1B).pstate = .esc ∨
        (∃ acc, (w.step 0x1B).pstate = .osc acc true) ∨
        (∃ sos, (w.step 0x1B).pstate = .str sos true)) ∧
      (w.step 0x1B).u8need = 0 := by
  have hun := un_abortUtf8_esc (w.resume 0x1B)
  have hc1 : ∀ p, ((w.resume 0x1B).abortUtf8 0x1B).pstate ≠ .c1 p := by
    intro p hp
    rw [ps_abortUtf8] at hp
    unfold Vt.resume at hp
    split at hp
    · exact PState.noConfusion hp
    · rename_i hne
      exact hne p hp
  unfold Vt.step
  dsimp only
  generalize (w.resume 0x1B).abortUtf8 0x1B = v at hun hc1 ⊢
  match h : v.pstate with
  | .ground =>
    refine ⟨Or.inl ?_, ?_⟩
    · show (v.stepGround 0x1B).pstate = PState.esc
      unfold Vt.stepGround
      rw [ite_eq_left (by decide)]
    · show (v.stepGround 0x1B).u8need = 0
      unfold Vt.stepGround
      rw [ite_eq_left (by decide)]
      exact hun
  | .esc =>
    refine ⟨Or.inl ?_, ?_⟩
    · show (v.stepEsc 0x1B).pstate = PState.esc
      exact h
    · show (v.stepEsc 0x1B).u8need = 0
      exact hun
  | .escInter i => exact ⟨Or.inl rfl, hun⟩
  | .csi s => exact ⟨Or.inl rfl, hun⟩
  | .osc acc e =>
    refine ⟨Or.inr (Or.inl ⟨acc, ?_⟩), ?_⟩
    · show (v.stepOsc acc e 0x1B).pstate = PState.osc acc true
      cases e
      · rfl
      · exact h
    · show (v.stepOsc acc e 0x1B).u8need = 0
      cases e <;> exact hun
  | .str sos e =>
    refine ⟨Or.inr (Or.inr ⟨sos, ?_⟩), ?_⟩
    · show (v.stepStr sos e 0x1B).pstate = PState.str sos true
      cases e
      · rfl
      · exact h
    · show (v.stepStr sos e 0x1B).u8need = 0
      cases e <;> exact hun
  | .c1 p => exact absurd h (hc1 p)

/-- …and `\` finishes every one of them. -/
theorem st_finish (u : Vt) (hu : u.u8need = 0)
    (h :
      u.pstate = .esc ∨
        u.pstate = .ground ∨
        (∃ acc, u.pstate = .osc acc true) ∨ (∃ sos, u.pstate = .str sos true)) :
    (u.step 0x5C).pstate = .ground ∧ (u.step 0x5C).u8need = 0 := by
  have ha : u.abortUtf8 0x5C = u := by
    unfold Vt.abortUtf8
    rw [ite_eq_right (by simp [hu])]
  have hr : u.resume 0x5C = u := by
    refine resume_of_ps 0x5C ?_
    rcases h with h | h | ⟨acc, h⟩ | ⟨sos, h⟩ <;> rw [h] <;> nofun
  unfold Vt.step
  dsimp only
  rw [hr, ha]
  rcases h with h | h | ⟨acc, h⟩ | ⟨sos, h⟩
  · rw [h]
    show ((u.stepEsc 0x5C).pstate = _) ∧ ((u.stepEsc 0x5C).u8need = _)
    exact ⟨rfl, hu⟩
  · rw [h]
    show ((u.stepGround 0x5C).pstate = _) ∧ ((u.stepGround 0x5C).u8need = _)
    unfold Vt.stepGround
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
    exact ⟨(ps_acceptChar _ _).trans h, (un_acceptChar _ _).trans hu⟩
  · rw [h]
    show ((u.stepOsc acc true 0x5C).pstate = _) ∧ ((u.stepOsc acc true 0x5C).u8need = _)
    have e : u.stepOsc acc true 0x5C = u.oscFinish acc := rfl
    rw [e]
    exact ⟨ps_oscFinish _ _, (un_oscFinish _ _).trans hu⟩
  · rw [h]
    show ((u.stepStr sos true 0x5C).pstate = _) ∧ ((u.stepStr sos true 0x5C).u8need = _)
    exact ⟨rfl, hu⟩

/-- **`ESC \` returns any receiver to `ground` with nothing half-decoded.** -/
theorem st_grounds (w : Vt) :
    (w.feed (escSeq 0x5C)).pstate = .ground ∧ (w.feed (escSeq 0x5C)).u8need = 0 := by
  rw [show escSeq 0x5C = [0x1B, 0x5C] from by simp [escSeq, escB],
    show w.feed [(0x1B : UInt8), 0x5C] = (w.step 0x1B).step 0x5C from rfl]
  obtain ⟨hstate, hun⟩ := esc_lands w
  exact st_finish _ hun (hstate.elim Or.inl (fun h => Or.inr (Or.inr h)))

/-- What a repaint writes first, as the six sequences it is: ST, the margins off, the main
screen, the end of a hyperlink, then keyboard quiet, xterm's modifyOtherKeys reset and kitty's
keyboard flags popped. -/
theorem lead_eq :
    lead.flatMap Write.bytes =
      escSeq 0x5C ++ modeSet 69 false ++ modeSet 1049 false ++ Write.unlink.bytes ++
        Keys.reset.bytes ++
        Keys.pop.bytes := by
  decide +kernel

/-- The end of a hyperlink ends in ST, so it too grounds any receiver. -/
theorem unlink_grounds (w : Vt) :
    (w.feed Write.unlink.bytes).pstate = .ground ∧ (w.feed Write.unlink.bytes).u8need = 0 := by
  rw [show Write.unlink.bytes = [0x1B, 0x5D, 0x38, 0x3B, 0x3B] ++ escSeq 0x5C from rfl, feed_append]
  exact st_grounds _

/-- Keyboard quiet, two control sequences, keeps a grounded receiver grounded, with nothing
half-decoded. -/
theorem quiet_grounds {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ((v.feed Keys.reset.bytes).feed Keys.pop.bytes).pstate = .ground ∧
      ((v.feed Keys.reset.bytes).feed Keys.pop.bytes).u8need = 0 := by
  rw [Vt.Marked.feed_quiet hg hu]
  exact ⟨hg, hu⟩

/-- What a repaint writes first grounds any receiver, with nothing half-decoded: the end of a
hyperlink ends in ST, and keyboard quiet after it, two control sequences, forgets only REP's
character. -/
theorem lead_grounds (w : Vt) :
    (w.feed (lead.flatMap Write.bytes)).pstate = .ground ∧
      (w.feed (lead.flatMap Write.bytes)).u8need = 0 := by
  rw [lead_eq, feed_append, feed_append, feed_append]
  obtain ⟨g, u⟩ := unlink_grounds (w.feed (escSeq 0x5C ++ modeSet 69 false ++ modeSet 1049 false))
  exact quiet_grounds g u

/-- The reset of a colour ends in ST, so it too grounds any receiver. -/
theorem colourReset_grounds (w : Vt) (c : Nat) :
    (w.feed (Write.colourReset c).bytes).pstate = .ground ∧
      (w.feed (Write.colourReset c).bytes).u8need = 0 := by
  rw [show (Write.colourReset c).bytes = ([0x1B, 0x5D] ++ Ref.dec c) ++ escSeq 0x5C from by
      simp [Write.bytes, escSeq, escB],
    feed_append]
  exact st_grounds _

/-- **The prologue grounds any receiver**, since `Ends` carries the rest. This is what
lets a claim with no hypothesis on the receiver at all be composed from the chunk
lemmas, which all assume `ground`. -/
theorem prologue_grounds (v w : Vt) : (w.feed (prologueAnsi v)).pstate = .ground := by
  simp only [prologueAnsi, feed_append]
  exact
    Ends.text (bs := [0x0F]) (by decide) _
      (ends_escCharset 0x29 0x42 (by decide) (by decide) (by decide) _
        (ends_escCharset 0x28 0x42 (by decide) (by decide) (by decide) _
          (ends_csiNum2 1 v.rows 0x72 (by decide) (by decide) _
            (ends_modeSet 7 true _
              (ends_modeSet 6 false _
                (ends_csiNum 4 0x6C (by decide) (by decide) _ (lead_grounds w).1))))))

/-- **The body grounds any receiver**: every stage `restoreBody` emits after the prologue
is `Ends`, so the chain starts from `prologue_grounds`. -/
theorem restoreBody_grounds (v w : Vt) : (w.feed (restoreBody v)).pstate = .ground := by
  simp only [restoreBody, feed_append]
  exact
    ends_penSgr v.pen _
      (ends_charsetAnsi v _
        (ends_modesAnsi v _
          (ends_titleAnsi v _
            (ends_tabsAnsi v _
              (ends_regionAnsi v _
                (ends_savedAnsi v _
                  (ends_screensAnsi v _
                    (ends_cleanAnsi _
                      (ends_csiNum 0 0x6D (by decide) (by decide) _ (prologue_grounds v w))))))))))

/-- **`restore` grounds any receiver**: this prefix, through the final `CUP`, and the
whole stream in `restore_grounds`. No assumption on the client's parser state at all,
which is what the `ESC \` lead-in buys. The `u8need` half is `restore_u8_zero`. -/
theorem restore_placed_grounds (v w : Vt) :
    (w.feed (restoreBody v ++ cursorAnsi v)).pstate = .ground := by
  rw [feed_append]
  exact ends_cursorAnsi v _ (restoreBody_grounds v w)

theorem restore_grounds (v w : Vt) : (w.feed (restore v)).pstate = .ground := by
  unfold restore
  rw [feed_append]
  exact ends_cursorPendingAnsi v _ (restore_placed_grounds v w)

/-! ### …and so does the hand-back

`leaveAnsi` is the hand-back: whatever the session's last program left behind, the
detaching client returns the terminal to a state the next program can use. Its parser
claim is `restore_grounds` with the same lead-in doing the same job — without it, a
program that died mid-OSC or mid-DCS would swallow the hand-back as it would a repaint —
and the same proof, one chunk longer.

Its *value* claims (each mode at its canonical setting, for every receiver) are the
easiest value claims of all: the hand-back has no `ite` and no dependence on a `Vt`. -/

/-- A parameterless CSI: the receiver's own defaults apply. -/
theorem ends_csiPlain (final : UInt8) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Ends (csiPlain final) := by simpa [csiPlain] using ends_csi_seq [] final ParamBytes.nil h1 h2

theorem finish_empty_title (v : Vt) :
    v.oscFinish #[0x32, 0x3B] =
      { v with
        pstate := .ground, title := "" } := by
  have hdecode : Cut.title [] = some "" := by decide
  simp [Vt.oscFinish, hdecode]

/-- On a fresh terminal, OSC 2 with the payload `t` sets the window title to `t`. -/
theorem title_observed :
    ((Vt.init 2 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x07]).windowTitle = "t" := by
  have hdecode : Cut.title [0x74] = some "t" := by decide
  have hosc :
    (Vt.init 2 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x07] =
      Vt.oscFinish { Vt.init 2 1 with pstate := .osc #[0x32, 0x3B, 0x74] false }
        #[0x32, 0x3B, 0x74] :=
    rfl
  rw [hosc]
  simp [Vt.oscFinish, hdecode, Vt.windowTitle]

/-- Empty OSC 2 sets the title absolutely. Its leading ESC aborts even a pending
UTF-8 character; every other field is preserved. No title bound or prior value is
assumed. The hand-back supplies the ground premise with its ST lead-in. -/
theorem defaultTitleAnsi_feed {v : Vt} (hg : v.pstate = .ground) :
    v.feed defaultTitleAnsi =
      { v.abortUtf8 0x1B with
        pstate := .ground, title := "", last := none } := by
  let u := v.abortUtf8 0x1B
  have hu : u.u8need = 0 := un_abortUtf8_esc v
  have he : v.step 0x1B = { u with pstate := .esc } := by
    rw [step_of_ground 0x1B hg]
    rfl
  rw [show v.feed defaultTitleAnsi = ((((v.step 0x1B).step 0x5D).step 0x32).step 0x3B).step 0x07
      from by simp [defaultTitleAnsi, escB, Vt.feed]]
  rw [he]
  rw [show (Vt.step { u with pstate := .esc }) 0x5D = { u with pstate := .osc #[] false } from by
      rw [step_of_esc_quiet 0x5D rfl (by simpa using hu)]
      rfl]
  rw [show
      (Vt.step { u with pstate := .osc #[] false }) 0x32 = { u with pstate := .osc #[0x32] false }
      from by
      rw [step_of_osc_quiet 0x32 rfl (by simpa using hu)]
      rfl]
  rw [show
      (Vt.step { u with pstate := .osc #[0x32] false }) 0x3B =
        { u with pstate := .osc #[0x32, 0x3B] false }
      from by
      rw [step_of_osc_quiet 0x3B rfl (by simpa using hu)]
      rfl]
  rw [step_of_osc_quiet 0x07 rfl (by simpa using hu)]
  change
    Vt.settle false ((Vt.oscFinish { u with pstate := .osc #[0x32, 0x3B] false }) #[0x32, 0x3B]) = _
  rw [finish_empty_title]
  exact settle_false rfl hu

theorem defaultTitleAnsi_pen {v : Vt} (hg : v.pstate = .ground) :
    (v.feed defaultTitleAnsi).pen = v.pen := by
  rw [defaultTitleAnsi_feed hg]
  show (v.abortUtf8 0x1B).pen = v.pen
  unfold Vt.abortUtf8
  split
  · exact pen_print _ _
  · rfl

/-- The tab stops' writes, as the chunks the proofs below fold: TBC 3, then CHA and HTS at each
column a multiple of eight but the first, then DECST8C; DECST8C alone at width 0. -/
theorem tabStops_bytes (width : Nat) :
    (tabStops width).flatMap Write.bytes =
      (if width = 0 then []
        else
          csiNum 3 0x67 ++
            ((List.range width).filter fun i => i % 8 == 0 && i != 0).flatMap fun i =>
              csiNum (i + 1) 0x47 ++ escSeq 0x48) ++
        csiPriv 5 0x57 := by
  unfold tabStops
  rw [List.flatMap_append]
  congr 1
  · by_cases h : width = 0
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, List.flatMap_cons, List.flatMap_assoc]
      congr 1
      · decide +kernel
      · congr 1
        funext i
        simp [Write.bytes, Ref.params, Conform.dec_eq_digits, csiNum, csiB, escSeq, escB]
  · decide +kernel

/-- The tab stops' writes end in ground from ground. -/
theorem ends_tabStops (width : Nat) : Ends ((tabStops width).flatMap Write.bytes) := by
  rw [tabStops_bytes]
  exact
    (Ends.ite Ends.nil
          ((ends_csiNum 3 0x67 (by decide) (by decide)).append
            (Ends.flatMap fun i =>
              (ends_csiNum (i + 1) 0x47 (by decide) (by decide)).append
                (ends_escSeq 0x48 (by decide))))).append
      (ends_csiPriv 5 0x57 (by decide) (by decide))

/-- The hand-back for a terminal `width` columns wide, as the chunks the proofs below fold, in
order, with its tab stops one chunk (`tabStops_bytes`). -/
theorem leave_chunks (width : Nat) :
    leaveAnsi width =
      (escSeq 0x5C ++ modeSet 69 false ++ modeSet 1049 true ++ csiPriv 5 0x57 ++ Keys.pop.bytes ++
          modeSet 1049 false ++
          Write.unlink.bytes ++
          (Write.colourReset 104).bytes ++
          (Write.colourReset 110).bytes ++
          (Write.colourReset 111).bytes ++
          (Write.colourReset 112).bytes) ++
        (tabStops width).flatMap Write.bytes ++
        (csiNum 4 0x6C ++ modeSet 12 false ++ shapeAnsi 0 ++ shapeAnsi 7 ++ modeSet 25 true ++
          modeSet 2004 false ++
          modeSet 9 false ++
          modeSet 1000 false ++
          modeSet 1001 false ++
          modeSet 1002 false ++
          modeSet 1003 false ++
          modeSet 1005 false ++
          modeSet 1006 false ++
          modeSet 1015 false ++
          modeSet 1016 false ++
          modeSet 1004 false ++
          modeSet 1 false ++
          escSeq 0x3E ++
          Keys.reset.bytes ++
          Keys.pop.bytes ++
          modeSet 5 false ++
          modeSet 6 false ++
          modeSet 7 true ++
          modeSet 2026 false ++
          csiPlain 0x72 ++
          escCharset 0x28 0x42 ++
          escCharset 0x29 0x42 ++
          [0x0F] ++
          csiNum2 999 1 0x48 ++
          csiNum 0 0x6D ++
          defaultTitleAnsi) := by
  unfold leaveAnsi handback
  rw [List.flatMap_append, List.flatMap_append]
  congr 1
  · congr 1
    decide +kernel
  · decide +kernel

/-- **Hand-back establishes a parser boundary and an empty title for every
receiver and every width.** Pending OSC, DCS, CSI, escapes, UTF-8 and alternate-screen state are
all admitted, with no restriction on the old title. -/
theorem leave_boundary_title (w : Vt) (width : Nat) :
    (w.feed (leaveAnsi width)).pstate = .ground ∧
      (w.feed (leaveAnsi width)).u8need = 0 ∧ (w.feed (leaveAnsi width)).title = "" := by
  rw [leave_chunks]
  simp only [feed_append]
  have hU : Ends Write.unlink.bytes := fun v _ => (unlink_grounds v).1
  have hC : ∀ c, Ends (Write.colourReset c).bytes := fun c v _ => (colourReset_grounds v c).1
  have e1 := ends_modeSet 69 false _ (st_grounds w).1
  have e2 := ends_modeSet 1049 true _ e1
  have e3 := ends_csiPriv 5 0x57 (by decide) (by decide) _ e2
  have ep := ends_keysPop _ e3
  have e4 := ends_modeSet 1049 false _ ep
  have e5 := hU _ e4
  have e6 := hC 104 _ e5
  have e7 := hC 110 _ e6
  have e8 := hC 111 _ e7
  have e9 := hC 112 _ e8
  have e10 := ends_tabStops width _ e9
  have e11 := ends_csiNum 4 0x6C (by decide) (by decide) _ e10
  have e12 := ends_modeSet 12 false _ e11
  have e13 := ends_shapeAnsi 0 _ e12
  have e14 := ends_shapeAnsi 7 _ e13
  have e15 := ends_modeSet 25 true _ e14
  have e16 := ends_modeSet 2004 false _ e15
  have e17 := ends_modeSet 9 false _ e16
  have e18 := ends_modeSet 1000 false _ e17
  have e19 := ends_modeSet 1001 false _ e18
  have e20 := ends_modeSet 1002 false _ e19
  have e21 := ends_modeSet 1003 false _ e20
  have e22 := ends_modeSet 1005 false _ e21
  have e23 := ends_modeSet 1006 false _ e22
  have e24 := ends_modeSet 1015 false _ e23
  have e25 := ends_modeSet 1016 false _ e24
  have e26 := ends_modeSet 1004 false _ e25
  have e28 := ends_modeSet 1 false _ e26
  have e29 := ends_escSeq 0x3E (by decide) _ e28
  have eq1 := ends_keysReset _ e29
  have eq2 := ends_keysPop _ eq1
  have e30 := ends_modeSet 5 false _ eq2
  have e31 := ends_modeSet 6 false _ e30
  have e32 := ends_modeSet 7 true _ e31
  have e33 := ends_modeSet 2026 false _ e32
  have e34 := ends_csiPlain 0x72 (by decide) (by decide) _ e33
  have e35 := ends_escCharset 0x28 0x42 (by decide) (by decide) (by decide) _ e34
  have e36 := ends_escCharset 0x29 0x42 (by decide) (by decide) (by decide) _ e35
  have e37 := Ends.text (bs := [0x0F]) (by decide) _ e36
  have e38 := ends_csiNum2 999 1 0x48 (by decide) (by decide) _ e37
  have e39 := ends_csiNum 0 0x6D (by decide) (by decide) _ e38
  rw [defaultTitleAnsi_feed e39]
  exact ⟨rfl, un_abortUtf8_esc _, rfl⟩

/-- **The hand-back grounds any receiver**, at any width. No hypothesis on its parser,
UTF-8 decoder, screen or title. -/
theorem leave_grounds (w : Vt) (width : Nat) : (w.feed (leaveAnsi width)).pstate = .ground :=
  (leave_boundary_title w width).1

/-! ## The hand-back leaves the modes canonical

`leave_grounds` gave the parser half for any receiver; this gives the modes half.
The machinery is a `Modes`-projection analog of `Keeps`: `modeSet_modes` exposes a
private mode set as its `setMode`, `MMap` composes per-chunk modes transforms from
ground, and `leave_modes` folds the hand-back's chunks — each mode set absolutely, each
non-mode chunk transparent — to the default record, for **any** receiver `w`. -/

theorem modes_moveTo (v : Vt) (x y : Nat) : (v.moveTo x y).modes = v.modes := by rfl

theorem modes_toAlt (v : Vt) : v.toAlt.modes = v.modes := by rw [frame_toAlt]

theorem modes_toMain (v : Vt) : v.toMain.modes = v.modes := by rw [frame_toMain]

theorem modes_leaveAltClear (v : Vt) : v.leaveAltClear.modes = v.modes := by
  rw [frame_leaveAltClear]

/-- Leaving the alternate screen with mode 1049 keeps every mode but origin, which it restores
from what DECSC saved for the main screen. -/
theorem modes_leaveAlt (v : Vt) :
    v.leaveAlt.modes = { v.modes with origin := v.leaveAlt.modes.origin } := by
  unfold Vt.leaveAlt Vt.restoreCursor Vt.restoreFrom Vt.toMain; split <;> rfl

theorem modes_enterAlt (v : Vt) : v.enterAlt.modes = v.modes := by rw [frame_enterAlt]

/-- A mode set's modes are a function of the modes before, except the resets of 1048 and 1049,
which restore a saved origin mode. -/
theorem modes_setMode {w1 w2 : Vt} (p : Bool) (n : Nat) (on : Bool)
    (hr : ¬(on = false ∧ (n = 1048 ∨ n = 1049))) (h : w1.modes = w2.modes) :
    (w1.setMode p n on).modes = (w2.setMode p n on).modes := by
  unfold Vt.setMode
  split <;> (repeat' split) <;>
    simp_all [modes_moveTo, modes_toAlt, modes_toMain, modes_leaveAltClear, modes_enterAlt,
      Vt.saveCursor]

/-- **A private mode set, as a state equation.** `?<n>h` / `?<n>l` *is* `setMode true n on`,
with the parser back in ground. `modeSet_modes` gave only the `Modes` field, which cannot see
`?1049h`'s real work — stashing the grid and blanking the screen. -/
theorem modeSet_feed_eq (n : Nat) (on : Bool) (hn : 0 < n) (hlt : n < 65535) {v : Vt}
    (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (modeSet n on) =
      { v.setMode true n on with
        pstate := .ground, last := none } := by
  rw [show modeSet n on = [0x1B, 0x5B, 0x3F] ++ (digits n ++ [(if on then 0x68 else 0x6C : UInt8)])
      from by simp [modeSet, csiPriv, csiB],
    feed_append, csi_priv_open_eq hg hu]
  have hfinal :
    (0x40 : UInt8) ≤ (if on then 0x68 else 0x6C) ∧
      (if on then (0x68 : UInt8) else 0x6C) ≤ 0x7E := by
    cases on <;> exact ⟨by decide, by decide⟩
  rw [csi_digits_tail_eq n (if on then 0x68 else 0x6C) hfinal.1 hfinal.2 (v :=
      { v with pstate := .csi { priv := 0x3F } }) rfl hu rfl rfl (by decide),
    show min n 65535 = n from by omega]
  dsimp only
  cases on <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [csiDispatch_rm_one _ _ n false rfl rfl rfl, setMode_pstate]; rfl
  · rw [csiDispatch_sm_one _ _ n false rfl rfl rfl, setMode_pstate]; rfl

/-- IRM changes no state beyond its own mode bit. -/
theorem irm_feed_eq (on : Bool) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (csiNum 4 (if on then 0x68 else 0x6C)) =
      { w with
        modes := { w.modes with insert := on }, last := none } := by
  rw [show csiNum 4 (if on then 0x68 else 0x6C) = [0x1B, 0x5B] ++ [0x34, if on then 0x68 else 0x6C]
      from by simp [csiNum, csiB, digits],
    feed_append, keeps_csi_open hg hu]
  have hd :
    (Vt.step { w with pstate := .csi {} }) 0x34 =
      { w with pstate := .csi { cur := 4, haveCur := true } } := by
    rw [step_of_csi_quiet (v := { w with pstate := .csi {} }) (s := {}) 0x34 rfl
        (by simpa using hu)]
    rfl
  simp only [Vt.feed, List.foldl_cons, List.foldl_nil]
  rw [hd]
  have hfin :
    (0x40 : UInt8) ≤ (if on then 0x68 else 0x6C) ∧
      (if on then (0x68 : UInt8) else 0x6C) ≤ 0x7E := by
    cases on <;> decide
  rw [csi_final_step_eq (v := { w with pstate := .csi { cur := 4, haveCur := true } }) _ rfl hu rfl
      hfin.1 hfin.2]
  change
    ({
          (Vt.csiDispatch { w with pstate := .csi { cur := 4, haveCur := true } })
            { cur := 4, haveCur := true, params := #[(4, false)] } (if on then 0x68 else 0x6C) with
          pstate := .ground, last := none } :
        Vt) =
      _
  cases on
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [csiDispatch_rm_one _ _ 4 false rfl rfl rfl]
    simp [Vt.setMode, ← hg]
  · rw [csiDispatch_sm_one _ _ 4 false rfl rfl rfl]
    simp [Vt.setMode, ← hg]

/-- A charset designation changes only the designated bank. -/
theorem charset_feed_eq (i b : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ b) (hhi : b ≤ 0x7E)
    {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (escCharset i b) =
      if i == 0x28 then
        { w with
          g0Line := b == 0x30, last := none }
      else
        { w with
          g1Line := b == 0x30, last := none } := by
  rw [show escCharset i b = [0x1B] ++ [i, b] from rfl,
    show ∀ v : Vt, v.feed ([0x1B] ++ [i, b]) = ((v.step 0x1B).step i).step b from fun _ => by
      simp [Vt.feed],
    esc_step_eq hg hu]
  have hinter : (Vt.step { w with pstate := .esc }) i = { w with pstate := .escInter i } := by
    rw [step_of_esc_quiet (v := { w with pstate := .esc }) _ rfl hu]
    rcases hi with h | h <;> subst h <;> rfl
  rw [hinter, step_of_escInter_quiet (v := { w with pstate := .escInter i }) b rfl hu]
  rw [stepEscInter_final _ i b hlo hhi]
  rcases hi with h | h <;> subst h <;> simp [← hg, hu]

/-- SI and SO do not touch the cursor or its pending bit. -/
theorem shift_feed_eq (on : Bool) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed [if on then 0x0E else 0x0F] =
      { w with
        shiftOut := on, last := none } := by
  cases on <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, Vt.feed, List.foldl_cons, List.foldl_nil];
     rw [step_of_ground_quiet _ hg hu]; simp [Vt.stepGround, Vt.ctl, Vt.prints, hg, hu])

theorem modeSet_modes (n : Nat) (on : Bool) (hn : 0 < n) (hlt : n < 65535) {v : Vt}
    (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    (v.feed (modeSet n on)).modes = (v.setMode true n on).modes ∧
      (v.feed (modeSet n on)).pstate = .ground ∧ (v.feed (modeSet n on)).u8need = 0 := by
  rw [modeSet_feed_eq n on hn hlt hg hu]
  exact ⟨rfl, rfl, (un_setMode v true n on).trans hu⟩

/-! ### DECRC, and the slot a cursor outside the region comes back from -/

/-- DECRC restores what DECSC saved: the cursor with its wait, the pen, origin mode and the
character sets, and, a sequence, clears REP's character. -/
theorem decrc_feed_eq (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (escSeq 0x38) =
      { w with
        cursor := w.saved.cur, pen := w.saved.pen,
        modes := { w.modes with origin := w.saved.origin }, g0Line := w.saved.g0Line,
        g1Line := w.saved.g1Line, shiftOut := w.saved.shiftOut, last := none } := by
  rw [show escSeq 0x38 = [0x1B, 0x38] from rfl,
    show w.feed [0x1B, 0x38] = (w.step 0x1B).step 0x38 from by simp [Vt.feed], esc_step_eq hg hu,
    step_of_esc_quiet (v := { w with pstate := .esc }) 0x38 rfl hu]
  have h :
    Vt.stepEsc { w with pstate := .esc } 0x38 =
      { w with
        cursor := w.saved.cur, pen := w.saved.pen,
        modes := { w.modes with origin := w.saved.origin }, g0Line := w.saved.g0Line,
        g1Line := w.saved.g1Line, shiftOut := w.saved.shiftOut } := by
    simp [Vt.stepEsc, Vt.restoreCursor, Vt.restoreFrom, ← hg,
      show fold (0x38 : UInt8) = 0x38 by decide]
  rw [h]
  exact settle_false (by exact hg) (by exact hu)

/-- `?47h` shows the alternate screen unless it is shown, and clears REP's character. -/
theorem show47_eq {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (modeSet 47 true) = { w.toAlt with last := none } := by
  rw [modeSet_feed_eq 47 true (by decide) (by decide) hg hu]
  show
    { w.toAlt with
        pstate := .ground, last := none } =
      _
  rw [← hg]
  unfold Vt.toAlt
  split <;> rfl

/-- `?47l` shows the main screen unless it is shown, and clears REP's character. -/
theorem hide47_eq {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (modeSet 47 false) = { w.toMain with last := none } := by
  rw [modeSet_feed_eq 47 false (by decide) (by decide) hg hu]
  show
    { w.toMain with
        pstate := .ground, last := none } =
      _
  rw [← hg]
  unfold Vt.toMain
  split <;> rfl

/-- The slot `anchorAnsi v` restores of a receiver `w` that shows the screen `v` shows: `w`'s own
when `v`'s keeps the cursor's row (`Vt.anchors`), and else the other screen's (`Vt.otherOf`). -/
def anchorFrom (v w : Vt) : Saved :=
  if Vt.anchors v.top v.bot v.cursor.y v.saved then w.saved else Vt.otherOf w.altGrid w.altSaved

/-- What `anchorAnsi v` leaves of a receiver `w` that shows the screen `v` shows: the slot
`anchorFrom` names restored, and, when that slot is the other screen's, what the alternate screen
keeps while it is shown emptied, or the main screen's stashed ends while it is shown. -/
def anchored (v w : Vt) : Vt :=
  { w with
    cursor := (anchorFrom v w).cur, pen := (anchorFrom v w).pen,
    modes := { w.modes with origin := (anchorFrom v w).origin }, g0Line := (anchorFrom v w).g0Line,
    g1Line := (anchorFrom v w).g1Line, shiftOut := (anchorFrom v w).shiftOut,
    altKept :=
      if Vt.anchors v.top v.bot v.cursor.y v.saved || w.altGrid.isNone then w.altKept else #[],
    altSaved :=
      if Vt.anchors v.top v.bot v.cursor.y v.saved || w.altGrid.isNone then w.altSaved else {},
    keptEnds :=
      if Vt.anchors v.top v.bot v.cursor.y v.saved || w.altGrid.isNone then w.keptEnds else #[],
    stashEnds :=
      if Vt.anchors v.top v.bot v.cursor.y v.saved || w.altGrid.isSome then w.stashEnds else #[],
    last := none }

/-- **The DECRC of the slot that keeps a cursor outside the region**, on a receiver that shows the
screen the session shows: what `anchored` says. -/
theorem anchorAnsi_feed_eq (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (hal : w.altGrid.isSome = v.altGrid.isSome) : w.feed (anchorAnsi v) = anchored v w := by
  unfold anchorAnsi
  by_cases hk : Vt.anchors v.top v.bot v.cursor.y v.saved = true
  · rw [ite_eq_left hk, decrc_feed_eq w hg hu]
    simp only [anchored, anchorFrom, hk, ↓reduceIte, Bool.true_or]
  · rw [ite_eq_right hk]
    split
    · rename_i hv
      have hw : w.altGrid = none := by
        rw [hv] at hal
        exact Option.not_isSome_iff_eq_none.mp (by simpa using hal)
      have hto :
        w.toAlt =
          { w with
            altGrid := some (w.grid, w.saved), grid := w.altKept, saved := w.altSaved,
            altKept := #[], altSaved := {}, stashEnds := w.ends, ends := w.keptEnds,
            keptEnds := #[] } := by
        unfold Vt.toAlt
        rw [ite_eq_right
            (by
              rw [hw]; simp)]
      rw [feed_append, feed_append, show47_eq hg hu, hto,
        decrc_feed_eq _ (by exact hg) (by exact hu), hide47_eq (by exact hg) (by exact hu)]
      simp only [anchored, anchorFrom, hk, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hw,
        Option.isNone_none, Option.isSome_none, Vt.otherOf]
      unfold Vt.toMain
      dsimp only
    · rename_i mg ms hv
      obtain ⟨g, s, hw⟩ : ∃ g s, w.altGrid = some (g, s) := by
        rw [hv] at hal
        cases h : w.altGrid with
        | none =>
          rw [h] at hal; exact absurd hal (by simp)
        | some p => exact ⟨p.1, p.2, rfl⟩
      have hto :
        w.toMain =
          { w with
            altGrid := none, grid := g, saved := s, altKept := w.grid, altSaved := w.saved,
            ends := w.stashEnds, keptEnds := w.ends, stashEnds := #[] } := by
        unfold Vt.toMain
        rw [hw]
      rw [feed_append, feed_append, hide47_eq hg hu, hto,
        decrc_feed_eq _ (by exact hg) (by exact hu), show47_eq (by exact hg) (by exact hu)]
      simp only [anchored, anchorFrom, hk, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hw,
        Option.isNone_some, Option.isSome_some, Vt.otherOf, Vt.toAlt, Option.isSome_none]

/-- The DECRC of the slot that keeps a cursor outside the region leaves any quiet receiver quiet:
each of its sequences ends in ground with nothing half-decoded. -/
theorem anchorAnsi_quiet (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (w.feed (anchorAnsi v)).pstate = .ground ∧ (w.feed (anchorAnsi v)).u8need = 0 := by
  have hd (x : Vt) (hx : x.pstate = .ground) (hxu : x.u8need = 0) :
    (x.feed (escSeq 0x38)).pstate = .ground ∧ (x.feed (escSeq 0x38)).u8need = 0 := by
    rw [decrc_feed_eq x hx hxu]; exact ⟨hx, hxu⟩
  have ha (x : Vt) (hx : x.pstate = .ground) (hxu : x.u8need = 0) :
    (x.feed (modeSet 47 true)).pstate = .ground ∧ (x.feed (modeSet 47 true)).u8need = 0 := by
    rw [show47_eq hx hxu, frame_toAlt]; exact ⟨hx, hxu⟩
  have hm (x : Vt) (hx : x.pstate = .ground) (hxu : x.u8need = 0) :
    (x.feed (modeSet 47 false)).pstate = .ground ∧ (x.feed (modeSet 47 false)).u8need = 0 := by
    rw [hide47_eq hx hxu, frame_toMain]; exact ⟨hx, hxu⟩
  unfold anchorAnsi
  split
  · exact hd w hg hu
  · split
    · rw [feed_append, feed_append]
      obtain ⟨a1, a2⟩ := ha w hg hu
      obtain ⟨b1, b2⟩ := hd _ a1 a2
      exact hm _ b1 b2
    · rw [feed_append, feed_append]
      obtain ⟨a1, a2⟩ := hm w hg hu
      obtain ⟨b1, b2⟩ := hd _ a1 a2
      exact ha _ b1 b2

/-! ## MMap — modes-from-ground, and per-chunk transforms -/

def MMap (f : Modes → Modes) (bs : Bytes) : Prop :=
  ∀ v : Vt,
    v.pstate = .ground →
      v.u8need = 0 →
      (v.feed bs).pstate = .ground ∧ (v.feed bs).u8need = 0 ∧ (v.feed bs).modes = f v.modes

theorem MMap.comp {f g : Modes → Modes} {a b : Bytes} (ha : MMap f a) (hb : MMap g b) :
    MMap (fun m => g (f m)) (a ++ b) := by
  intro v hg hu
  rw [feed_append]
  obtain ⟨h1, h2, h3⟩ := ha v hg hu
  obtain ⟨h4, h5, h6⟩ := hb _ h1 h2
  exact ⟨h4, h5, by rw [h6, h3]⟩

theorem zeroed_eq {w : Vt} (h0 : w.u8need = 0) (ha : w.u8acc = 0) :
    { w with
        u8need := 0, u8acc := 0 } =
      w := by
  cases w
  subst h0
  subst ha
  rfl

/-- **`ESC` ends the character the decoder holds**, one U+FFFD for the bytes read so far,
and leaves it empty. -/
theorem abort_esc {w : Vt} (hok : U8Ok w) :
    w.abortUtf8 0x1B =
      if 0 < w.u8need then
        Vt.print
          { w with
            u8need := 0, u8acc := 0 }
          '\uFFFD'
      else
        { w with
          u8need := 0, u8acc := 0 } := by
  unfold Vt.abortUtf8
  by_cases hn : 0 < w.u8need
  · rw [ite_eq_left (by simp [hn, fits_of_lt w (show (0x1B : UInt8) < 0x80 by decide)]),
      ite_eq_left hn]
  · have h0 : w.u8need = 0 := by omega
    rw [ite_eq_right (by simp [h0]), ite_eq_right hn]
    exact (zeroed_eq h0 (hok h0)).symm

/-- In ground, `ESC` meets the decoder first: the step is the step from what `abortUtf8`
leaves. -/
theorem step_esc_eq {w : Vt} (hg : w.pstate = .ground) :
    w.step 0x1B = Vt.step (w.abortUtf8 0x1B) 0x1B := by
  have hg' : (w.abortUtf8 0x1B).pstate = .ground := (ps_abortUtf8 w 0x1B).trans hg
  rw [step_of_ground 0x1B hg, step_of_ground 0x1B hg', abortUtf8_of_uz 0x1B (un_abortUtf8_esc w)]

theorem modes_abortUtf8 (v : Vt) (b : UInt8) : (v.abortUtf8 b).modes = v.modes := by
  unfold Vt.abortUtf8
  split
  · exact modes_print _ _
  · rfl

/-- **`MMap` without its `u8need` precondition, for an ESC-leading chunk.**

`MMap` demands `u8need = 0` going in, and after the scrollback stage's *glyph*
bytes nothing in the repo supplies that: `Ends` is deliberately scoped to
`pstate`, `uz_feed` needs the very fact it would prove, and
`gridAnsi_writes_rows` — the only source of u8-quiescence after a paint —
demands `painted.size = receiver.rows`, which the ring violates by design. So the
mode re-establishment at the end of the stage would have no route.

The case split is what makes it free. With `u8need = 0` the hypothesis applies
directly; with `u8need` positive the leading ESC's `abortUtf8` prints one U+FFFD and empties
the decoder, which keeps `modes`, and the step goes on from there. Both branches land on `h`.

This delivers four of `scrollback_entry`'s sixteen conjuncts at once (`u8need`,
`insert`, `wrap`, `origin`) — the fifth, `u8acc`, follows by `u8Ok_feed`. -/
theorem mmap_of_esc_lead {f : Modes → Modes} {rest : Bytes} (h : MMap f ((0x1B : UInt8) :: rest))
    {v : Vt} (hg : v.pstate = .ground) :
    (v.feed ((0x1B : UInt8) :: rest)).pstate = .ground ∧
      (v.feed ((0x1B : UInt8) :: rest)).u8need = 0 ∧
      (v.feed ((0x1B : UInt8) :: rest)).modes = f v.modes := by
  by_cases hu : v.u8need = 0
  · exact h v hg hu
  · rw [feed_cons, step_esc_eq hg, ← feed_cons]
    obtain ⟨a, b, c⟩ := h _ ((ps_abortUtf8 v 0x1B).trans hg) (un_abortUtf8_esc v)
    exact ⟨a, b, by rw [c, modes_abortUtf8]⟩

theorem psBlind_modes : PsBlind (fun v : Vt => v.modes) := fun _ _ _ => rfl

theorem psBlind_pen : PsBlind (fun v : Vt => v.pen) := fun _ _ _ => rfl

theorem psBlind_stick : PsBlind stick := fun _ _ _ => rfl

theorem mmap_id_csi_seq (params : Bytes) (final : UInt8) (hp : ParamBytes params)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hmodes : ∀ (w : Vt) (t : CsiState), (w.csiDispatch t final).modes = w.modes) :
    MMap id (csiB ++ params ++ [final]) := fixes_csi_seq psBlind_modes params final hp h1 h2 hmodes

/-! ### per-final dispatch-modes facts for the preservers -/

theorem modes_csiDispatch_stbm (v : Vt) (s : CsiState) (hp : (s.priv == 0x3F) = false) :
    (v.csiDispatch s 0x72).modes = v.modes := by rw [frame_csiDispatch_stbm v s hp]

theorem modes_csiDispatch_cup (v : Vt) (s : CsiState) : (v.csiDispatch s 0x48).modes = v.modes := by
  rw [frame_csiDispatch_cup]

theorem modes_csiDispatch_sgr (v : Vt) (s : CsiState) : (v.csiDispatch s 0x6D).modes = v.modes := by
  rw [frame_csiDispatch_sgr]

/-! ### per-chunk MMap bridges -/

def smMod (n : Nat) (on : Bool) (m : Modes) : Modes :=
  (Vt.setMode { Vt.init 1 1 with modes := m } true n on).modes

theorem mmap_modeSet (n : Nat) (on : Bool) (hn : 0 < n) (hlt : n < 65535)
    (hr : ¬(on = false ∧ (n = 1048 ∨ n = 1049))) : MMap (smMod n on) (modeSet n on) := by
  intro v hg hu
  obtain ⟨hm, hp, hun⟩ := modeSet_modes n on hn hlt hg hu
  exact
    ⟨hp, hun, by
      rw [hm]; exact modes_setMode true n on hr rfl⟩

/-- **Leaving the alternate screen with `?1049l`**, on the modes: every mode is kept but origin,
which mode 1049 restores from the stash. The modes after are therefore not a function of the
modes before, and a chain that turns origin mode off later reads them through this. -/
theorem leave1049_modes {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    (v.feed (modeSet 1049 false)).pstate = .ground ∧
      (v.feed (modeSet 1049 false)).u8need = 0 ∧
      (v.feed (modeSet 1049 false)).modes =
        { v.modes with origin := (v.feed (modeSet 1049 false)).modes.origin } := by
  obtain ⟨hm, hp, hun⟩ := modeSet_modes 1049 false (by decide) (by decide) hg hu
  refine ⟨hp, hun, ?_⟩
  rw [hm, show v.setMode true 1049 false = v.leaveAlt from rfl]
  exact modes_leaveAlt v

theorem MMap.congr {f g : Modes → Modes} {bs : Bytes} (h : MMap f bs) (hfg : ∀ m, f m = g m) :
    MMap g bs := by
  intro v hg hu; obtain ⟨a, b, c⟩ := h v hg hu; exact ⟨a, b, by rw [c, hfg]⟩

theorem mmap_irm (on : Bool) :
    MMap (fun m => { m with insert := on }) (csiNum 4 (if on then 0x68 else 0x6C)) := fun _ hg hu =>
  by
  rw [irm_feed_eq on hg hu]; exact ⟨hg, hu, rfl⟩

-- Application keypad: `ESC =` (on) / `ESC >` (off)
theorem mmap_keypad (on : Bool) :
    MMap (fun m => { m with appKeypad := on }) (if on then escSeq 0x3D else escSeq 0x3E) := by
  intro v hg hu
  have step :
    ∀ (b : UInt8),
      b = 0x3D ∨ b = 0x3E →
        (v.feed (escSeq b)).pstate = .ground ∧
          (v.feed (escSeq b)).u8need = 0 ∧
          (v.feed (escSeq b)).modes = { v.modes with appKeypad := (b == 0x3D) } := by
    intro b hb
    rw [show escSeq b = [0x1B, b] from rfl, show v.feed [0x1B, b] = (v.step 0x1B).step b from rfl,
      esc_step_eq hg hu, step_of_esc_quiet b rfl (by simpa using hu)]
    rcases hb with h | h <;> subst h <;> exact ⟨rfl, hu, rfl⟩
  cases on
  · simpa using step 0x3E (Or.inr rfl)
  · simpa using step 0x3D (Or.inl rfl)

-- Charset designations `ESC ( B` / `ESC ) B` and Shift-In `SI`: modes untouched
theorem mmap_id_charset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x) (hhi : x ≤ 0x7E) :
    MMap id (escCharset i x) := fun _ hg hu => by
  rw [charset_feed_eq i x hi hlo hhi hg hu]
  split <;> exact ⟨hg, hu, rfl⟩

theorem mmap_id_si : MMap id [0x0F] := fun v hg hu => by
  have h :
    v.feed [0x0F] =
      { v with
        shiftOut := false, last := none } :=
    shift_feed_eq false hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

/-- A marked write with `<`, `=` or `>`, the keyboard quiet among them: modes untouched. -/
theorem mmap_id_marked {k : UInt8} (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3E) (ps : List Nat) {final : UInt8}
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) : MMap id (Write.marked k ps final).bytes :=
  fun v hg hu => by
  rw [Vt.Marked.feed_marked hg hu hk1 hk2 ps h1 h2]
  exact ⟨hg, hu, rfl⟩

theorem mmap_id_stbm : MMap id (csiPlain 0x72) := by
  rw [show csiPlain 0x72 = csiB ++ [] ++ [0x72] from by simp [csiPlain]]
  exact
    fixes_csi_seq_plain psBlind_modes [] 0x72 ParamBytes.nil (by decide) (by decide)
      (fun w t hp => modes_csiDispatch_stbm w t hp)

theorem mmap_id_cup (a b : Nat) : MMap id (csiNum2 a b 0x48) :=
  fixes_csiNum2 psBlind_modes a b 0x48 (by decide) (by decide) modes_csiDispatch_cup

theorem mmap_id_sgr : MMap id (csiNum 0 0x6D) :=
  fixes_csiNum psBlind_modes 0 0x6D (by decide) (by decide) modes_csiDispatch_sgr

theorem mmap_id_defaultTitleAnsi : MMap id defaultTitleAnsi := by
  intro v hg hu
  rw [defaultTitleAnsi_feed hg]
  unfold Vt.abortUtf8
  rw [ite_eq_right (by simp [hu])]
  exact ⟨rfl, hu, rfl⟩

/-- DECSCUSR sets the cursor's shape, from ground with nothing half-decoded. -/
theorem mmap_shape (k : Fin 7) :
    MMap
      (fun m =>
        { m with
          cursorShape := k, cursorBlink := k.val == 0 || k.val % 2 == 1 })
      (shapeAnsi k.val) := by
  intro v hg hu
  rw [shape_feed_eq k hg hu]
  exact ⟨hg, hu, rfl⟩

/-- …and `CSI 0 SP q`, the hand-back's, the terminal's own shape. -/
theorem mmap_shape_zero :
    MMap
      (fun m =>
        { m with
          cursorShape := 0, cursorBlink := true })
      (shapeAnsi 0) := mmap_shape 0

theorem MMap.ite {c : Prop} [Decidable c] {f g : Modes → Modes} {a b : Bytes} (ha : c → MMap f a)
    (hb : ¬c → MMap g b) : MMap (if c then f else g) (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact ha h
  · rw [ite_eq_right h, ite_eq_right h]; exact hb h

theorem MMap.nil : MMap id [] := fun _ hg hu => ⟨hg, hu, rfl⟩

theorem mmap_id_append {a b : Bytes} (ha : MMap id a) (hb : MMap id b) : MMap id (a ++ b) :=
  (ha.comp hb).congr (fun _ => rfl)

theorem mmap_id_streamPred : StreamPred (MMap id) := ⟨MMap.nil, mmap_id_append⟩

/-- …and `CSI 7 SP q`, xterm's cursor as its resources set it, the cursor the terminal starts
with, steady. -/
theorem mmap_shape_seven :
    MMap
      (fun m =>
        { m with
          cursorShape := 0, cursorBlink := false })
      (shapeAnsi 7) := by
  intro v hg hu
  rw [shape7_feed_eq hg hu]
  exact ⟨hg, hu, rfl⟩

/-- `?69l`, the margins off, writes no mode: linger's terminal keeps no left or right margin. -/
theorem mmap_id_margins : MMap id (modeSet 69 false) :=
  (mmap_modeSet 69 false (by decide) (by decide) (by simp)).congr fun _ => rfl

/-- `?1049h`, the alternate screen, writes no mode: it saves the cursor, shows the alternate
screen and clears it. -/
theorem mmap_id_enter1049 : MMap id (modeSet 1049 true) := by
  intro v hg hu
  obtain ⟨hm, hp, hun⟩ := modeSet_modes 1049 true (by decide) (by decide) hg hu
  refine ⟨hp, hun, ?_⟩
  rw [hm, show v.setMode true 1049 true = v.enterAlt from rfl]
  exact modes_enterAlt v

/-- DECST8C writes no mode. -/
theorem mmap_id_decst8c : MMap id (csiPriv 5 0x57) := fixes_decst8c psBlind_modes

/-- The end of a hyperlink writes no mode. -/
theorem mmap_id_unlink : MMap id Write.unlink.bytes := fixes_unlink psBlind_modes

/-- The reset of a colour writes no mode. -/
theorem mmap_id_colourReset {c : Nat} (hc : c = 104 ∨ c = 110 ∨ c = 111 ∨ c = 112) :
    MMap id (Write.colourReset c).bytes := fixes_colourReset psBlind_modes hc

/-- TBC writes the tab stops alone. -/
theorem mmap_id_tbc : MMap id (csiNum 3 0x67) :=
  fixes_csiNum psBlind_modes 3 0x67 (by decide) (by decide) fun w t => by rw [frame_csiDispatch_tbc]

/-- CHA moves the cursor alone. -/
theorem mmap_id_cha (n : Nat) : MMap id (csiNum n 0x47) :=
  fixes_csiNum psBlind_modes n 0x47 (by decide) (by decide) fun w t => by rw [frame_csiDispatch_cha]

/-- CUU moves the cursor alone. -/
theorem frame_csiDispatch_cuu (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x41 = { v with cursor := (v.csiDispatch s 0x41).cursor } := by
  by_cases hi : (s.ignore || !s.takes 0x41) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]; rfl

/-- CUD moves the cursor alone. -/
theorem frame_csiDispatch_cud (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x42 = { v with cursor := (v.csiDispatch s 0x42).cursor } := by
  by_cases hi : (s.ignore || !s.takes 0x42) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]; rfl

/-- CUU writes no mode. -/
theorem mmap_id_cuu (n : Nat) : MMap id (csiNum n 0x41) :=
  fixes_csiNum psBlind_modes n 0x41 (by decide) (by decide) fun w t => by rw [frame_csiDispatch_cuu]

/-- CUD writes no mode. -/
theorem mmap_id_cud (n : Nat) : MMap id (csiNum n 0x42) :=
  fixes_csiNum psBlind_modes n 0x42 (by decide) (by decide) fun w t => by rw [frame_csiDispatch_cud]

/-- HTS writes a tab stop alone. -/
theorem mmap_id_hts : MMap id (escSeq 0x48) := by
  intro v hg hu
  rw [show escSeq 0x48 = [0x1B, 0x48] from rfl,
    show v.feed [0x1B, 0x48] = (v.step 0x1B).step 0x48 from rfl, esc_step_eq hg hu,
    step_of_esc_quiet 0x48 rfl (by simpa using hu)]
  exact ⟨rfl, hu, rfl⟩

/-- The tab stops' writes write no mode. -/
theorem mmap_id_tabStops (width : Nat) : MMap id ((tabStops width).flatMap Write.bytes) := by
  rw [tabStops_bytes]
  exact
    mmap_id_append
      (mmap_id_streamPred.ite (fun _ => MMap.nil) fun _ =>
        mmap_id_append mmap_id_tbc
          (mmap_id_streamPred.flatMap fun i => mmap_id_append (mmap_id_cha (i + 1)) mmap_id_hts))
      mmap_id_decst8c

/-- **The hand-back leaves the modes canonical, for any receiver and any width.** `leaveAnsi`'s
lead-in grounds `w`, then each mode chunk sets its field absolutely and the non-mode
chunks leave modes alone, so the composite is the default record regardless of what
the session left behind. -/
theorem leave_modes (w : Vt) (width : Nat) : (w.feed (leaveAnsi width)).modes = ({} : Modes) := by
  -- after the `ESC \` lead-in, the margins, the visit to the alternate screen and `?1049l` each
  -- mode chunk sets its field absolutely and every other chunk leaves the modes alone, so the
  -- composite transform is constant, whatever origin mode leaving the alternate screen restored
  -- and whatever encoding the four encoding resets met
  rw [leave_chunks]
  simp only [List.append_assoc]
  rw [feed_append, feed_append, feed_append, feed_append, feed_append, feed_append]
  obtain ⟨g0, u0⟩ := st_grounds w
  obtain ⟨g1, u1, -⟩ := mmap_id_margins _ g0 u0
  obtain ⟨g2, u2, -⟩ := mmap_id_enter1049 _ g1 u1
  obtain ⟨g3, u3, -⟩ := mmap_id_decst8c _ g2 u2
  obtain ⟨gp, up, -⟩ :=
    mmap_id_marked (k := 0x3C) (final := 0x75) (by decide) (by decide) [99] (by decide) (by decide)
      _ g3 u3
  obtain ⟨hlg, hlu, -⟩ := leave1049_modes gp up
  have c29 := mmap_id_defaultTitleAnsi
  have c28 := mmap_id_sgr.comp c29
  have c27 := (mmap_id_cup 999 1).comp c28
  have c26 := mmap_id_si.comp c27
  have c25 := (mmap_id_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide)).comp c26
  have c24 := (mmap_id_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide)).comp c25
  have c23 := mmap_id_stbm.comp c24
  have c22 := (mmap_modeSet 2026 false (by decide) (by decide) (by simp)).comp c23
  have c21 := (mmap_modeSet 7 true (by decide) (by decide) (by simp)).comp c22
  have c20 := (mmap_modeSet 6 false (by decide) (by decide) (by simp)).comp c21
  have c19 := (mmap_modeSet 5 false (by decide) (by decide) (by simp)).comp c20
  have cq2 :=
    (mmap_id_marked (k := 0x3C) (final := 0x75) (by decide) (by decide) [99] (by decide)
          (by decide)).comp
      c19
  have cq1 :=
    (mmap_id_marked (k := 0x3E) (final := 0x6D) (by decide) (by decide) [4] (by decide)
          (by decide)).comp
      cq2
  have c18 := (mmap_keypad false).comp cq1
  have c17 := (mmap_modeSet 1 false (by decide) (by decide) (by simp)).comp c18
  have c15 := (mmap_modeSet 1004 false (by decide) (by decide) (by simp)).comp c17
  have c14 := (mmap_modeSet 1016 false (by decide) (by decide) (by simp)).comp c15
  have c13 := (mmap_modeSet 1015 false (by decide) (by decide) (by simp)).comp c14
  have c12 := (mmap_modeSet 1006 false (by decide) (by decide) (by simp)).comp c13
  have c11 := (mmap_modeSet 1005 false (by decide) (by decide) (by simp)).comp c12
  have c10 := (mmap_modeSet 1003 false (by decide) (by decide) (by simp)).comp c11
  have c9 := (mmap_modeSet 1002 false (by decide) (by decide) (by simp)).comp c10
  have c8 := (mmap_modeSet 1001 false (by decide) (by decide) (by simp)).comp c9
  have c7 := (mmap_modeSet 1000 false (by decide) (by decide) (by simp)).comp c8
  have c6 := (mmap_modeSet 9 false (by decide) (by decide) (by simp)).comp c7
  have c5 := (mmap_modeSet 2004 false (by decide) (by decide) (by simp)).comp c6
  have c4 := (mmap_modeSet 25 true (by decide) (by decide) (by simp)).comp c5
  have c3 := mmap_shape_seven.comp c4
  have c2 := mmap_shape_zero.comp c3
  have c1 := (mmap_modeSet 12 false (by decide) (by decide) (by simp)).comp c2
  have c0 := (mmap_irm false).comp c1
  have ct := (mmap_id_tabStops width).comp c0
  have cc4 := (mmap_id_colourReset (c := 112) (by decide)).comp ct
  have cc3 := (mmap_id_colourReset (c := 111) (by decide)).comp cc4
  have cc2 := (mmap_id_colourReset (c := 110) (by decide)).comp cc3
  have cc1 := (mmap_id_colourReset (c := 104) (by decide)).comp cc2
  have cu := mmap_id_unlink.comp cc1
  exact
    ((cu.congr (g := fun _ => ({} : Modes)) fun m => by
          obtain ⟨_, _, _, _, _, _, _, _, e, _, _, _, _, _⟩ := m
          cases e <;> rfl)
        _ hlg hlu).2.2

/-- **The hand-back, parser and modes.** The hand-back returns the parser to ground
and the modes to the default, for any receiver and any width — the value companion to
`leave_grounds`. -/
theorem leave_canonical (w : Vt) (width : Nat) :
    (w.feed (leaveAnsi width)).pstate = .ground ∧ (w.feed (leaveAnsi width)).modes = ({} : Modes) :=
  ⟨leave_grounds w width, leave_modes w width⟩

/-- **The hand-back writes the sequences the specification states, and no others.** -/
theorem leave_stated (width : Nat) : leaveAnsi width = (handback width).flatMap Write.bytes := rfl

/-! ## Restore installs the session's modes

The mirror of `leave_modes`. `restore`'s prologue grounds any receiver; the chunks
up to the title only need to leave the parser in `ground` (the `Ends` ladder, no
modes reasoning — so the repaint is *not* dragged into a modes proof), and the
title's leading `ESC` clears `u8need` (`uz_titleAnsi`); then `modesAnsi` sets every
mode field to the session's value (`mmap_modesAnsi`, a constant transform once the
mouse field is in its allowlist) and the suffix preserves them. -/

/-! ### SUFFIX preservers (modes untouched) -/

/-- `ED` writes cells, never a mode. -/
theorem mmap_id_ed (n : Nat) : MMap id (csiNum n 0x4A) :=
  fixes_csiNum psBlind_modes n 0x4A (by decide) (by decide) fun w t => by
    unfold Vt.csiDispatch
    dsimp only
    split
    · rfl
    · show
        (if t.arg 0 0 ≤ 2 then (w.eraseScreen (t.arg 0 0)).clearPending
            else w.eraseScreen (t.arg 0 0)).modes =
          w.modes
      split <;> exact modes_eraseScreen w _

/-- `CUP` home sets no mode. -/
theorem mmap_id_home : MMap id (csiPlain 0x48) := by
  rw [show csiPlain 0x48 = csiB ++ [] ++ [0x48] from by simp [csiPlain]]
  exact
    fixes_csi_seq psBlind_modes [] 0x48 ParamBytes.nil (by decide) (by decide) modes_csiDispatch_cup

/-- The clean slate sets no mode. -/
theorem mmap_id_cleanAnsi : MMap id cleanAnsi := by
  unfold cleanAnsi
  exact mmap_id_append (mmap_id_append (mmap_id_cup 9999 9999) (mmap_id_ed 1)) mmap_id_home

theorem mmap_id_penSgr (p : Pen) : MMap id (penSgr p) :=
  fixes_penSgr psBlind_modes p modes_csiDispatch_sgr

theorem mmap_id_so : MMap id [0x0E] := fun v hg hu => by
  have h :
    v.feed [0x0E] =
      { v with
        shiftOut := true, last := none } :=
    shift_feed_eq true hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

theorem mmap_id_charsetAnsi (v : Vt) : MMap id (charsetAnsi v) :=
  mmap_id_streamPred.charsetAnsi (fun _ _ hi hx => mmap_id_charset _ _ hi (by grind) (by grind))
    mmap_id_so v

theorem mmap_id_cursorAnsi (v : Vt) : MMap id (cursorAnsi v) :=
  mmap_id_streamPred.cursorAnsi mmap_id_cup v

/-- Glyph bytes leave a projection alone, whatever the decoder holds, when printing and
the decoder's own updates do. -/
theorem proj_glyph_step {α : Type} {π : Vt → α} (hprint : ∀ w c, π (w.print c) = π w)
    (hu8 :
      ∀ (w : Vt) n a,
        π
            { w with
              u8need := n, u8acc := a } =
          π w)
    (hlast : ∀ (w : Vt) l, π { w with last := l } = π w) {v : Vt} (b : UInt8)
    (hg : v.pstate = .ground) (hb : 0x20 ≤ b) : π (v.step b) = π v := by
  have hac (w : Vt) (n : Nat) : π (w.acceptChar n) = π w := by
    unfold Vt.acceptChar
    repeat' split
    all_goals
      first
      | rfl
      | exact hprint _ _
  have hs (w : Vt) : π (w.stepGround b) = π w := by
    have hesc : ¬(b == 0x1B) = true := by
      intro h
      rw [beq_iff_eq] at h
      subst h
      exact absurd hb (by decide)
    have hc0 : ¬b < 0x20 := by
      simp only [UInt8.lt_iff_toNat_lt]
      have := UInt8.le_iff_toNat_le.mp hb
      omega
    unfold Vt.stepGround
    rw [ite_eq_right hesc, ite_eq_right hc0]
    repeat' split
    all_goals
      with_reducible
        first
        | rfl
        | exact hac _ _
        | exact hprint _ _
        | exact hu8 _ _ _
        | exact (hac _ _).trans (hu8 _ _ _)
  rw [step_of_ground b hg,
    show ∀ (p : Bool) (w : Vt), π (Vt.settle p w) = π w from fun _ w => hlast w _, hs]
  unfold Vt.abortUtf8
  split
  · exact (hprint _ _).trans (hu8 _ _ _)
  · rfl

theorem proj_glyph_run {α : Type} {π : Vt → α} (hprint : ∀ w c, π (w.print c) = π w)
    (hu8 :
      ∀ (w : Vt) n a,
        π
            { w with
              u8need := n, u8acc := a } =
          π w)
    (hlast : ∀ (w : Vt) l, π { w with last := l } = π w) :
    ∀ (bs : Bytes) (v : Vt), v.pstate = .ground → (∀ b ∈ bs, 0x20 ≤ b) → π (v.feed bs) = π v
  | [], _, _, _ => rfl
  | b :: bs, v, hg, hb => by
    have h := hb b (by simp)
    rw [feed_cons]
    exact
      (proj_glyph_run hprint hu8 hlast bs _
            (ground_step b hg
              (by
                intro he
                subst b
                exact (by decide : ¬(0x20 : UInt8) ≤ 0x1B) h))
            (fun c hc => hb c (by simp [hc]))).trans
        (proj_glyph_step hprint hu8 hlast b hg h)

theorem proj_cellText {α : Type} {π : Vt → α} (hprint : ∀ w c, π (w.print c) = π w)
    (hu8 :
      ∀ (w : Vt) n a,
        π
            { w with
              u8need := n, u8acc := a } =
          π w)
    (hlast : ∀ (w : Vt) l, π { w with last := l } = π w) (c : Cell) {v : Vt}
    (hg : v.pstate = .ground) : π (v.feed (cellText c)) = π v := by
  apply proj_glyph_run hprint hu8 hlast _ _ hg
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact
      (utf8_no_ctl _ (safeChar_ge (baseGlyph c.base)).1 (safeChar_ge (baseGlyph c.base)).2 b hb).1
  · exact (utf8s_no_ctl _ b hb).1

theorem modes_cellText (c : Cell) {v : Vt} (hg : v.pstate = .ground) :
    (v.feed (cellText c)).modes = v.modes :=
  proj_cellText (π := (·.modes)) modes_print (fun _ _ _ => rfl) (fun _ _ => rfl) c hg

theorem mmap_penSgr_of_ground (p : Pen) {v : Vt} (hg : v.pstate = .ground) :
    (v.feed (penSgr p)).pstate = .ground ∧
      (v.feed (penSgr p)).u8need = 0 ∧ (v.feed (penSgr p)).modes = v.modes := by
  have hm := mmap_id_penSgr p
  have he : penSgr p = 0x1B :: (penSgr p).drop 1 := by simp [penSgr, sgrOf, csiB]
  rw [he] at hm ⊢
  exact mmap_of_esc_lead hm hg

/-- CUU or CUD to a row writes no mode. -/
theorem mmap_id_rowMoveAnsi (a b : Nat) : MMap id (rowMoveAnsi a b) :=
  mmap_id_streamPred.rowMoveAnsi mmap_id_cuu mmap_id_cud a b

/-! ### The window title leaves nothing half-decoded -/

/-- The title's leading `ESC` clears any pending UTF-8, and the OSC walk keeps it clear. -/
theorem uz_titleAnsi (v : Vt) {g : Vt} (hg : g.pstate = .ground) :
    (g.feed (titleAnsi v)).u8need = 0 := by
  have h : MMap id (titleAnsi v) := by
    unfold titleAnsi
    exact fixes_osc psBlind_modes _ fun w acc => by rw [frame_oscFinish]
  rw [show titleAnsi v = 0x1B :: (titleAnsi v).tail from by simp [titleAnsi, escB]] at h ⊢
  exact (mmap_of_esc_lead h hg).2.1

/-! ### modesAnsi sets every mode to the session's value

Each mode chunk is given its *explicit* record-update transform (not the opaque
`smMod`), so the composite of thirteen is a shallow nest of `{· with field := …}`
that `rfl` collapses — `smMod` nested that deep blows the `whnf` budget. -/

theorem mmap_wrap (b : Bool) : MMap (fun m => { m with wrap := b }) (modeSet 7 b) :=
  (mmap_modeSet 7 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

/-- Autowrap set or reset on a decoder in ground state, whatever it holds of a UTF-8 sequence. -/
theorem wrap_of_ground (b : Bool) {v : Vt} (hg : v.pstate = .ground) :
    (v.feed (modeSet 7 b)).pstate = .ground ∧
      (v.feed (modeSet 7 b)).u8need = 0 ∧
      (v.feed (modeSet 7 b)).modes = { v.modes with wrap := b } := by
  have hm := mmap_wrap b
  have he : modeSet 7 b = 0x1B :: (modeSet 7 b).drop 1 := by simp [modeSet, csiPriv, csiB]
  rw [he] at hm ⊢
  exact mmap_of_esc_lead hm hg

/-- The held cell's repaint between its pen and the pen restored writes no mode but autowrap,
which it turns on unless the wrap is armed (`heldText`). -/
theorem mmap_heldText (cur : Cursor) (cell : Cell) (pen : Pen) :
    MMap (fun m => { m with wrap := m.wrap || !cur.armed })
      (penSgr cell.pen ++ heldText cur cell ++ penSgr pen) := by
  intro v hg hu
  obtain ⟨hp1, hp2, hp3⟩ := mmap_id_penSgr cell.pen v hg hu
  rw [feed_append, feed_append]
  unfold heldText
  cases ha : cur.armed
  · rw [ite_eq_right Bool.false_ne_true, feed_append, feed_append]
    obtain ⟨h1, h2, h3⟩ := mmap_wrap false _ hp1 hp2
    have ht := modes_cellText cell h1
    obtain ⟨k1, k2, k3⟩ := wrap_of_ground true (ends_cellText cell _ h1)
    obtain ⟨q1, q2, q3⟩ := mmap_penSgr_of_ground pen k1
    refine ⟨q1, q2, ?_⟩
    rw [q3, k3, ht, h3, hp3]
    show ({ v.modes with wrap := true } : Modes) = { v.modes with wrap := v.modes.wrap || true }
    rw [Bool.or_true]
  · rw [ite_eq_left rfl]
    have ht := modes_cellText cell hp1
    obtain ⟨q1, q2, q3⟩ := mmap_penSgr_of_ground pen (ends_cellText cell _ hp1)
    refine ⟨q1, q2, ?_⟩
    rw [q3, ht, hp3]
    show v.modes = { v.modes with wrap := v.modes.wrap || false }
    rw [Bool.or_false]

/-- The margin repaint writes no mode but autowrap, which it turns on where it repaints a hold
whose wrap is not armed. -/
theorem mmap_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) :
    MMap
      (fun m =>
        { m with wrap := m.wrap || (!(pendingAnsi cols grid cur row pen).isEmpty && !cur.armed) })
      (pendingAnsi cols grid cur row pen) := by
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  generalize hb : pendingAnsi cols grid cur row pen = bs
  change
    (if
          cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
            cell.width != 0 &&
            x + cell.width == cols then
        csiNum2 row (x + 1) 0x48 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
      else []) =
      bs at hb
  subst hb
  split
  · rw [show ∀ a b c d : Bytes, a ++ b ++ c ++ d = a ++ (b ++ c ++ d) from fun _ _ _ _ => by
        simp only [List.append_assoc]]
    refine ((mmap_id_cup _ _).comp (mmap_heldText cur cell pen)).congr fun m => ?_
    have hne :
      (csiNum2 row (x + 1) 0x48 ++ (penSgr cell.pen ++ heldText cur cell ++ penSgr pen)).isEmpty =
        false := by
      simp [csiNum2, csiB]
    show
      ({ m with wrap := m.wrap || !cur.armed } : Modes) =
        { m with
          wrap :=
            m.wrap ||
              (!(csiNum2 row (x + 1) 0x48 ++
                      (penSgr cell.pen ++ heldText cur cell ++ penSgr pen)).isEmpty &&
                !cur.armed) }
    simp only [hne, Bool.not_false, Bool.true_and]
  · refine MMap.nil.congr fun m => ?_
    have e : (m.wrap || (!([] : Bytes).isEmpty && !cur.armed)) = m.wrap := by simp
    exact (congrArg (fun b => ({ m with wrap := b } : Modes)) e).symm

/-- The margin repaint by column writes no mode but autowrap, which it turns on where it repaints a
hold whose wrap is not armed. -/
theorem mmap_pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) :
    MMap
      (fun m =>
        { m with wrap := m.wrap || (!(pendingColAnsi cols grid cur pen).isEmpty && !cur.armed) })
      (pendingColAnsi cols grid cur pen) := by
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  generalize hb : pendingColAnsi cols grid cur pen = bs
  change
    (if
          cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
            cell.width != 0 &&
            x + cell.width == cols then
        csiNum (x + 1) 0x47 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
      else []) =
      bs at hb
  subst hb
  split
  · rw [show ∀ a b c d : Bytes, a ++ b ++ c ++ d = a ++ (b ++ c ++ d) from fun _ _ _ _ => by
        simp only [List.append_assoc]]
    refine ((mmap_id_cha _).comp (mmap_heldText cur cell pen)).congr fun m => ?_
    have hne :
      (csiNum (x + 1) 0x47 ++ (penSgr cell.pen ++ heldText cur cell ++ penSgr pen)).isEmpty =
        false := by
      simp [csiNum, csiB]
    show
      ({ m with wrap := m.wrap || !cur.armed } : Modes) =
        { m with
          wrap :=
            m.wrap ||
              (!(csiNum (x + 1) 0x47 ++
                      (penSgr cell.pen ++ heldText cur cell ++ penSgr pen)).isEmpty &&
                !cur.armed) }
    simp only [hne, Bool.not_false, Bool.true_and]
  · refine MMap.nil.congr fun m => ?_
    have e : (m.wrap || (!([] : Bytes).isEmpty && !cur.armed)) = m.wrap := by simp
    exact (congrArg (fun b => ({ m with wrap := b } : Modes)) e).symm

theorem mmap_appCursor (b : Bool) : MMap (fun m => { m with appCursor := b }) (modeSet 1 b) :=
  (mmap_modeSet 1 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

theorem mmap_cursorVis (b : Bool) : MMap (fun m => { m with cursorVisible := b }) (modeSet 25 b) :=
  (mmap_modeSet 25 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

theorem mmap_bracketed (b : Bool) :
    MMap (fun m => { m with bracketedPaste := b }) (modeSet 2004 b) :=
  (mmap_modeSet 2004 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

theorem mmap_mouse0 (n : Nat) (hn : n = 9 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003) :
    MMap (fun m => { m with mouse := 0 }) (modeSet n false) :=
  (mmap_modeSet n false (by omega) (by omega) (fun h => by rcases h.2 with h' | h' <;> omega)).congr
    (fun m => by rcases hn with h | h | h | h | h <;> subst h <;> rfl)

theorem mmap_mouseSet (n : Nat) (hn : (n == 9 || n == 1000 || n == 1002 || n == 1003) = true) :
    MMap (fun m => { m with mouse := n }) (modeSet n true) := by
  have hn' : n = 9 ∨ n = 1000 ∨ n = 1002 ∨ n = 1003 := by simpa [or_assoc] using hn
  exact
    (mmap_modeSet n true (by omega) (by omega) (by simp)).congr
      (fun m => by rcases hn' with h | h | h | h <;> subst h <;> rfl)

/-- The mouse's resets, every protocol's, then the protocol set when a program sets it: the
mouse tracks `p` after, when a program sets `p`, and nothing otherwise. -/
theorem mmap_mouseAnsi (p : Nat) :
    MMap
      (fun m =>
        { m with mouse := if (p == 9 || p == 1000 || p == 1002 || p == 1003) = true then p else 0 })
      (mouseAnsi p) := by
  unfold mouseAnsi
  have hset :
    MMap
      (if (p == 9 || p == 1000 || p == 1002 || p == 1003) = true then fun m => { m with mouse := p }
      else id)
      (if p == 9 || p == 1000 || p == 1002 || p == 1003 then modeSet p true else []) :=
    MMap.ite (c := (p == 9 || p == 1000 || p == 1002 || p == 1003) = true)
      (fun hc => mmap_mouseSet p hc) (fun _ => MMap.nil)
  refine
    (((((((mmap_mouse0 9 (Or.inl rfl)).comp (mmap_mouse0 1000 (by omega))).comp
                      (mmap_mouse0 1001 (by omega))).comp
                  (mmap_mouse0 1002 (by omega))).comp
              (mmap_mouse0 1003 (by omega))).comp
          hset).congr
      ?_)
  intro m
  by_cases hc : (p == 9 || p == 1000 || p == 1002 || p == 1003) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]
    rfl

/-- A reset of the mode of encoding `e`: the encoding is none after when it was `e`, and stays
otherwise. -/
theorem mmap_encodingOff (e : Encoding) (he : e ≠ .none) :
    MMap
      (fun m => { m with mouseEncoding := if m.mouseEncoding = e then .none else m.mouseEncoding })
      (modeSet e.mode false) := by
  cases e
  · exact absurd rfl he
  all_goals
    exact
      (mmap_modeSet _ false (by decide) (by decide) (by simp [Encoding.mode])).congr (fun m => rfl)

/-- A set of the mode of encoding `e` selects it. -/
theorem mmap_encodingSet (e : Encoding) (he : e ≠ .none) :
    MMap (fun m => { m with mouseEncoding := e }) (modeSet e.mode true) := by
  cases e
  · exact absurd rfl he
  all_goals exact (mmap_modeSet _ true (by decide) (by decide) (by simp)).congr (fun m => rfl)

/-- The encodings' resets, then the encoding set when there is one: the reports are in `e`
after, whichever encoding they were in. -/
theorem mmap_encodingAnsi (e : Encoding) :
    MMap (fun m => { m with mouseEncoding := e }) (encodingAnsi e) := by
  unfold encodingAnsi
  have hset :
    MMap (if e = .none then id else fun m => { m with mouseEncoding := e })
      (if e = .none then [] else modeSet e.mode true) :=
    MMap.ite (fun _ => MMap.nil) (fun hne => mmap_encodingSet e hne)
  refine
    (((((mmap_encodingOff .utf8 (by decide)).comp (mmap_encodingOff .sgr (by decide))).comp
                  (mmap_encodingOff .urxvt (by decide))).comp
              (mmap_encodingOff .pixels (by decide))).comp
          hset).congr
      ?_
  intro m
  obtain ⟨_, _, _, _, _, _, _, _, old, _, _, _, _, _⟩ := m
  cases e <;> cases old <;> rfl

theorem mmap_blink (b : Bool) : MMap (fun m => { m with cursorBlink := b }) (modeSet 12 b) :=
  (mmap_modeSet 12 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

theorem mmap_reverse (b : Bool) : MMap (fun m => { m with reverseVideo := b }) (modeSet 5 b) :=
  (mmap_modeSet 5 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

theorem mmap_focus (b : Bool) : MMap (fun m => { m with focusEvents := b }) (modeSet 1004 b) :=
  (mmap_modeSet 1004 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

theorem mmap_origin (b : Bool) : MMap (fun m => { m with origin := b }) (modeSet 6 b) :=
  (mmap_modeSet 6 b (by decide) (by decide) (by simp)).congr (fun m => rfl)

/-- The re-arm at the margin leaves autowrap and insert mode the session's, and no other mode
changed. -/
theorem mmap_rearm (v : Vt) :
    MMap
      (fun m =>
        { m with
          wrap := v.modes.wrap, insert := v.modes.insert })
      (modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F] ++
        pendingColAnsi v.cols v.grid v.cursor v.pen ++
        modeSet 7 v.modes.wrap ++
        csiNum 4 (if v.modes.insert then 0x68 else 0x6C)) :=
  ((((((((mmap_wrap true).comp (mmap_irm false)).comp
                            (mmap_id_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
                        (mmap_id_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
                    mmap_id_si).comp
                (mmap_pendingColAnsi v.cols v.grid v.cursor v.pen)).comp
            (mmap_wrap v.modes.wrap)).comp
        (mmap_irm v.modes.insert)).congr
    fun _ => rfl

/-- The move after the DECRC of the anchoring slot leaves a quiet receiver quiet, with modes `M`
as they were when autowrap and insert mode are the session's there. -/
theorem outsideMove_modes (v : Vt) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0)
    {M : Modes} (hm : w.modes = M) (hw : M.wrap = v.modes.wrap) (hi : M.insert = v.modes.insert) :
    (w.feed (outsideMove v)).pstate = .ground ∧
      (w.feed (outsideMove v)).u8need = 0 ∧ (w.feed (outsideMove v)).modes = M := by
  unfold outsideMove outsideFinish
  have hrest :=
    (mmap_id_rowMoveAnsi (anchorSlot v).cur.y v.cursor.y).comp (mmap_id_cha (v.cursor.x + 1))
  split
  · obtain ⟨h1, h2, h3⟩ := ((hrest.comp (mmap_rearm v)).comp (mmap_id_charsetAnsi v)) w hg hu
    refine ⟨h1, h2, h3.trans ?_⟩
    rw [hm]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := M
    simp only at hw hi
    subst hw hi
    rfl
  · obtain ⟨h1, h2, h3⟩ := ((hrest.comp mmap_id_si).comp (mmap_id_charsetAnsi v)) w hg hu
    exact ⟨h1, h2, h3.trans hm⟩

/-- The move after the DECRC of the anchoring slot leaves any quiet receiver quiet. -/
theorem outsideMove_quiet (v : Vt) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (w.feed (outsideMove v)).pstate = .ground ∧ (w.feed (outsideMove v)).u8need = 0 := by
  unfold outsideMove outsideFinish
  have hrest :=
    (mmap_id_rowMoveAnsi (anchorSlot v).cur.y v.cursor.y).comp (mmap_id_cha (v.cursor.x + 1))
  split
  · obtain ⟨h1, h2, -⟩ := ((hrest.comp (mmap_rearm v)).comp (mmap_id_charsetAnsi v)) w hg hu
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := ((hrest.comp mmap_id_si).comp (mmap_id_charsetAnsi v)) w hg hu
    exact ⟨h1, h2⟩

/-- The pending-wrap fix-up leaves modes `M` as they were, when autowrap and insert mode are the
session's there and, for a cursor outside the region, the receiver shows the session's screen and
the slot it restores keeps `M`'s origin mode. -/
theorem modes_cursorPendingAnsi (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) {M : Modes}
    (hm : w.modes = M) (hw : M.wrap = v.modes.wrap) (hi : M.insert = v.modes.insert)
    (hout :
      outsideRegion v = true →
        w.altGrid.isSome = v.altGrid.isSome ∧ (anchorFrom v w).origin = M.origin) :
    (w.feed (cursorPendingAnsi v)).modes = M := by
  unfold cursorPendingAnsi
  split
  · have hstart :=
      ((((mmap_wrap true).comp (mmap_irm false)).comp
                (mmap_id_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
            (mmap_id_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
        mmap_id_si
    have hpaint :=
      hstart.comp
        (mmap_pendingAnsi v.cols v.grid v.cursor
          (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen)
    have htail :=
      (((hpaint.comp (mmap_wrap v.modes.wrap)).comp (mmap_irm v.modes.insert)).comp
            (mmap_id_charsetAnsi v)).comp
        (mmap_id_penSgr v.pen)
    refine (htail w hg hu).2.2.trans ?_
    rw [hm]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := M
    simp only at hw hi
    subst hw hi
    rfl
  · rw [outsideAnsi_eq]
    split
    · rename_i ho
      obtain ⟨hal, hao⟩ := hout ho
      rw [feed_append, anchorAnsi_feed_eq v w hg hu hal, feed_append]
      obtain ⟨h1, h2, h3⟩ :=
        outsideMove_modes v (w := anchored v w) hg hu
          (show { w.modes with origin := (anchorFrom v w).origin } = M by rw [hao, hm]) hw hi
      exact ((mmap_id_penSgr v.pen) _ h1 h2).2.2.trans h3
    · exact hm

/-- **The scrollback stage's mode tail, from a receiver whose decoder may be
mid-sequence.** `scrollbackAnsi` ends with `4l ?6l ?7h`, contiguous and
ESC-leading, and this is the whole reason for that shape: an `MMap` cannot be
pushed backwards across the ring's glyph bytes, so the three modes
`gridAnsi_writes_grid` needs are re-established *after* the paint, where
`mmap_irm`/`mmap_origin`/`mmap_wrap` already close them, and `mmap_of_esc_lead`
supplies the missing `u8need = 0`.

Fourteen bytes, and behaviourally inert in every fixture (`prologueAnsi` already
established the same three, and nothing between them and here changes them). So
a test could not catch their removal; what catches it is this theorem — drop them
and `scrollback_entry`'s `insert` and `wrap` conjuncts stop closing. -/
theorem sbTail_modes {y : Vt} (hg : y.pstate = .ground) :
    (y.feed (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)).pstate = .ground ∧
      (y.feed (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)).u8need = 0 ∧
      (y.feed (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)).modes.insert = false ∧
      (y.feed (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)).modes.wrap = true ∧
      (y.feed (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)).modes.origin = false := by
  have hm :
    MMap
      (fun m =>
        { m with
          insert := false, origin := false, wrap := true })
      (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true) :=
    (((show MMap (fun m => { m with insert := false }) (csiNum 4 0x6C) from by
                  simpa using mmap_irm false).comp
              (mmap_origin false)).comp
          (mmap_wrap true)).congr
      (fun m => rfl)
  have hcons :
    (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true) =
      (0x1B : UInt8) ::
        ((csiB ++ digits 4 ++ [(0x6C : UInt8)] ++ modeSet 6 false ++ modeSet 7 true).drop 1) := by
    simp [csiNum, csiB, modeSet, csiPriv]
  rw [hcons] at hm ⊢
  obtain ⟨h1, h2, h3⟩ := mmap_of_esc_lead hm hg
  exact ⟨h1, h2, by rw [h3], by rw [h3], by rw [h3]⟩

attribute [ext] Modes

/-- The mouse protocol `modesAnsi` leaves a receiver tracking: the session's when a program sets
it, and none for any other number, though no terminal a session holds or a checkpoint loads as
tracks another protocol. -/
def keptMouse (p : Nat) : Nat :=
  if (p == 9 || p == 1000 || p == 1002 || p == 1003) = true then p else 0

/-- **`modesAnsi` sets every mode to the session's**, the mouse to the protocol it keeps
(`keptMouse`), and leaves the receiver's synchronized update alone, which it does not write. -/
theorem mmap_modesAnsi (v : Vt) :
    MMap
      (fun m =>
        { v.modes with
          mouse := keptMouse v.modes.mouse, synchronized := m.synchronized })
      (modesAnsi v) := by
  unfold modesAnsi
  have h1 := (mmap_wrap v.modes.wrap).comp (mmap_appCursor v.modes.appCursor)
  have h2 := h1.comp (mmap_keypad v.modes.appKeypad)
  have h3 := h2.comp (mmap_reverse v.modes.reverseVideo)
  have h4 := h3.comp (mmap_cursorVis v.modes.cursorVisible)
  have h5 := h4.comp (mmap_shape v.modes.cursorShape)
  have h6 := h5.comp (mmap_blink v.modes.cursorBlink)
  have h7 := h6.comp (mmap_bracketed v.modes.bracketedPaste)
  have h8 := h7.comp (mmap_mouseAnsi v.modes.mouse)
  have h9 := h8.comp (mmap_encodingAnsi v.modes.mouseEncoding)
  have h10 := h9.comp (mmap_focus v.modes.focusEvents)
  have h12 := h10.comp (mmap_origin v.modes.origin)
  have h13 := h12.comp (mmap_irm v.modes.insert)
  exact h13.congr (fun m => rfl)

/-! ### The value claim for the modes -/

/-- Through the final `CUP`, the restore leaves the session's modes, but the mouse at the protocol
`modesAnsi` keeps and the synchronized update the receiver had. -/
theorem restore_modes_placed (v w : Vt) :
    (w.feed (restoreBody v ++ cursorAnsi v)).modes =
      { v.modes with
        mouse := keptMouse v.modes.mouse,
        synchronized := (w.feed (restoreBody v ++ cursorAnsi v)).modes.synchronized } := by
  simp only [restoreBody, feed_append]
  -- through the DECSC slot the parser is ground; the title's leading `ESC` clears `u8need`
  have hg :=
    ends_tabsAnsi v _
      (ends_regionAnsi v _
        (ends_savedAnsi v _
          (ends_screensAnsi v _
            (ends_cleanAnsi _
              (ends_csiNum 0 0x6D (by decide) (by decide) _ (prologue_grounds v w))))))
  obtain ⟨g1, u1, m1⟩ := mmap_modesAnsi v _ (ends_titleAnsi v _ hg) (uz_titleAnsi v hg)
  obtain ⟨g2, u2, m2⟩ := mmap_id_charsetAnsi v _ g1 u1
  obtain ⟨g3, u3, m3⟩ := mmap_id_penSgr v.pen _ g2 u2
  rw [((mmap_id_cursorAnsi v _ g3 u3).2.2.trans m3).trans (m2.trans m1)]

/-- `cursorAnsi` is one `CUP`, and a CSI final leaves nothing half-decoded from any state. -/
theorem u8_zero_after_cursorAnsi (v w : Vt) : (w.feed (cursorAnsi v)).u8need = 0 := by
  unfold cursorAnsi csiNum2
  split <;>
    exact
      u8_zero_after_csi _ _
        (((paramBytes_digits _).append
              (ParamBytes.cons (by decide) (by decide) ParamBytes.nil)).append
          (paramBytes_digits _))
        (by decide) _

/-! ### Restore installs the pen too (a restored field outside the modes)

`restore` installs the session's pen into any receiver, which the `dirty`-receiver
fixtures of `packages/terminal/Terminal/Tests/Render.lean` check by example.
`penSgr_feed` sets the pen;
`fixes_csiNum2` at the pen projection shows the trailing `cursorAnsi` (a
`CUP`/`moveTo`) preserves it. -/

theorem pen_moveTo (v : Vt) (x y : Nat) : (v.moveTo x y).pen = v.pen := by rfl

theorem pen_csiDispatch_cup (v : Vt) (s : CsiState) : (v.csiDispatch s 0x48).pen = v.pen := by
  rw [frame_csiDispatch_cup]

theorem pen_cursorAnsi (v : Vt) {g : Vt} (hg : g.pstate = .ground) (hu : g.u8need = 0) :
    (g.feed (cursorAnsi v)).pen = g.pen := by
  unfold cursorAnsi
  split <;>
    exact
      (fixes_csiNum2 psBlind_pen _ _ 0x48 (by decide) (by decide) pen_csiDispatch_cup g hg hu).2.2

/-- `modesAnsi` ends with `CSI 4 h/l` (IRM), and a CSI final zeroes `u8need`
regardless of what came before. -/
theorem un_modesAnsi (v : Vt) (g : Vt) : (g.feed (modesAnsi v)).u8need = 0 := by
  unfold modesAnsi
  rw [feed_append]
  exact u8_zero_after_csi (digits 4) _ (paramBytes_digits 4) (by cases v.modes.insert <;> decide) _

/-- **The pen, restored.** `restore` installs the session's pen into any receiver:
the body ends `… charsetAnsi ++ penSgr v.pen`, `penSgr_feed` sets the pen to exactly
`v.pen` from the grounded prefix, and the trailing `cursorAnsi` (a `CUP`, i.e.
`moveTo`) preserves it. -/
theorem restore_pen_placed (v w : Vt) : (w.feed (restoreBody v ++ cursorAnsi v)).pen = v.pen := by
  simp only [restoreBody, feed_append]
  -- through `modesAnsi`: ground by the `Ends` ladder, nothing pending after its final CSI
  have hg :=
    ends_modesAnsi v _
      (ends_titleAnsi v _
        (ends_tabsAnsi v _
          (ends_regionAnsi v _
            (ends_savedAnsi v _
              (ends_screensAnsi v _
                (ends_cleanAnsi _
                  (ends_csiNum 0 0x6D (by decide) (by decide) _ (prologue_grounds v w))))))))
  obtain ⟨hg', hu', -⟩ := mmap_id_charsetAnsi v _ hg (un_modesAnsi v _)
  rw [penSgr_feed v.pen hg' hu']
  exact pen_cursorAnsi v hg' hu'

theorem pen_cursorPendingAnsi (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (hp : w.pen = v.pen) : (w.feed (cursorPendingAnsi v)).pen = v.pen := by
  unfold cursorPendingAnsi
  split
  · have hstart :=
      ((((mmap_wrap true).comp (mmap_irm false)).comp
                (mmap_id_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
            (mmap_id_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
        mmap_id_si
    have hpaint :=
      hstart.comp
        (mmap_pendingAnsi v.cols v.grid v.cursor
          (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen)
    have h :=
      (((hpaint.comp (mmap_wrap v.modes.wrap)).comp (mmap_irm v.modes.insert)).comp
          (mmap_id_charsetAnsi v))
        w hg hu
    rw [feed_append]
    simpa using congrArg VtRec.pen (penSgr_feed v.pen h.1 h.2.1)
  · rw [outsideAnsi_eq]
    split
    · obtain ⟨h1, h2⟩ := anchorAnsi_quiet v w hg hu
      rw [feed_append, feed_append]
      have h := outsideMove_quiet v h1 h2
      simpa using congrArg VtRec.pen (penSgr_feed v.pen h.1 h.2)
    · exact hp

theorem restore_pen_any (v w : Vt) : (w.feed (restore v)).pen = v.pen := by
  unfold restore
  rw [feed_append]
  apply pen_cursorPendingAnsi
  · exact restore_placed_grounds v w
  · rw [feed_append]; exact u8_zero_after_cursorAnsi v _
  · exact restore_pen_placed v w

end Terminal.Render
