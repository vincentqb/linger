module

import all Terminal.CoreCode.Parser
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Blind

/-! # The parser keeps step with the terminal

The parser of a terminal after a byte is the parser of the terminal before it after that byte
(`Parser.of_step`), and so after a read (`Parser.of_feed`). -/

namespace Terminal.Vt

namespace Parser

/-! ## The operations that keep the parser -/

theorem of_foldl {α : Type} {f : Vt → α → Vt} {g : Parser → α → Parser}
    (h : ∀ v a, of (f v a) = g (of v) a) :
    ∀ (l : List α) (v : Vt), of (l.foldl f v) = l.foldl g (of v)
  | [], _ => rfl
  | a :: l, v => by rw [List.foldl_cons, List.foldl_cons, of_foldl h l, h]

theorem of_foldl_keeps {α : Type} {f : Vt → α → Vt} (h : ∀ v a, of (f v a) = of v) (l : List α)
    (v : Vt) : of (l.foldl f v) = of v :=
  invariant_foldl (fun w => of w = of v) f (fun w a hw => (h w a).trans hw) l v rfl

theorem of_clearPending (v : Vt) : of v.clearPending = of v := by rfl

theorem of_carriageReturn (v : Vt) : of v.carriageReturn = of v := by rfl

theorem of_moveTo (v : Vt) (x y : Nat) : of (v.moveTo x y) = of v := by rfl

theorem of_moveRel (v : Vt) (dx dy : Int) : of (v.moveRel dx dy) = of v := by rfl

theorem of_setCol (v : Vt) (x : Nat) : of (v.setCol x) = of v := by rfl

theorem of_eraseRowSpan (v : Vt) (y a b : Nat) : of (v.eraseRowSpan y a b) = of v := by rfl

theorem of_scrollDownIn (v : Vt) (t b : Nat) : of (v.scrollDownIn t b) = of v := by rfl

theorem of_deleteChars (v : Vt) (n : Nat) : of (v.deleteChars n) = of v := by rfl

theorem of_insertChars (v : Vt) (n : Nat) : of (v.insertChars n) = of v := by rfl

theorem of_applySgr (v : Vt) (ps : List (Nat × Bool)) : of (v.applySgr ps) = of v := by rfl

theorem of_backTab (v : Vt) : of v.backTab = of v := by rfl

theorem of_saveCursor (v : Vt) : of v.saveCursor = of v := by rfl

theorem of_restoreCursor (v : Vt) : of v.restoreCursor = of v := by rfl

theorem of_scrollUpIn (v : Vt) (t b : Nat) (a : Bool) : of (v.scrollUpIn t b a) = of v := by rfl

theorem of_scrollUp (v : Vt) : of v.scrollUp = of v := of_scrollUpIn _ _ _ _

theorem of_scrollDown (v : Vt) : of v.scrollDown = of v := of_scrollDownIn _ _ _

theorem of_lineFeed (v : Vt) : of v.lineFeed = of v := by
  rw [frame_lineFeed]; rfl

theorem of_reverseIndex (v : Vt) : of v.reverseIndex = of v := by
  rw [frame_reverseIndex]; rfl

theorem of_backspace (v : Vt) : of v.backspace = of v := by rfl

theorem of_tab (v : Vt) : of v.tab = of v := by rfl

theorem of_eraseChars (v : Vt) (n : Nat) : of (v.eraseChars n) = of v := of_eraseRowSpan _ _ _ _

theorem of_eraseLine (v : Vt) (m : Nat) : of (v.eraseLine m) = of v := by
  rw [frame_eraseLine]; rfl

theorem of_eraseScreen (v : Vt) (m : Nat) : of (v.eraseScreen m) = of v := by
  rw [frame_eraseScreen]; rfl

theorem of_insertLines (v : Vt) (n : Nat) : of (v.insertLines n) = of v := by
  rw [frame_insertLines]; rfl

theorem of_deleteLines (v : Vt) (n : Nat) : of (v.deleteLines n) = of v := by
  rw [frame_deleteLines]; rfl

theorem of_toAlt (v : Vt) : of v.toAlt = of v := by
  rw [frame_toAlt]; rfl

theorem of_toMain (v : Vt) : of v.toMain = of v := by
  rw [frame_toMain]; rfl

theorem of_enterAlt (v : Vt) : of v.enterAlt = of v := by
  rw [frame_enterAlt]; rfl

theorem of_leaveAltClear (v : Vt) : of v.leaveAltClear = of v := by
  rw [frame_leaveAltClear]; rfl

theorem of_leaveAlt (v : Vt) : of v.leaveAlt = of v :=
  (of_restoreCursor v.toMain).trans (of_toMain v)

theorem of_print (v : Vt) (c : Char) : of (v.print c) = of v := by
  have off := off_print v c
  have saved := (bare_print c v).2
  show
    ({ pstate := (offScreen (v.print c)).pstate, u8need := (offScreen (v.print c)).u8need,
       u8acc := (offScreen (v.print c)).u8acc, title := (offScreen (v.print c)).title,
       modes := (offScreen (v.print c)).modes.ofKeys, slots := (v.print c).slots.ofKeys } :
        Parser) =
      of v
  rw [off, saved]
  rfl

theorem of_acceptChar (v : Vt) (n : Nat) : of (v.acceptChar n) = of v := by
  unfold Vt.acceptChar; split
  · rfl
  · split <;> exact of_print _ _

/-! ## The modes, which SM, RM and XTRESTORE set, and the slots, which XTSAVE sets -/

theorem of_setMode (v : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    of (v.setMode priv n on) = (of v).setMode priv n on := by
  fun_cases Vt.setMode v priv n on
  all_goals
    subst_vars
    first
    | rfl
    | exact of_toAlt v
    | exact of_toMain v
    | exact of_leaveAltClear v
    | exact of_enterAlt v
    | exact of_leaveAlt v
    |
      (unfold setMode;
       split <;> (try split) <;>
         first
         | rfl
         | contradiction)

theorem of_saveMode (v : Vt) (n : Nat) : of (v.saveMode n) = (of v).saveMode n := by
  unfold Vt.saveMode saveMode Ref.saveSlot
  split <;> rfl

theorem of_restoreMode (v : Vt) (n : Nat) : of (v.restoreMode n) = (of v).restoreMode n := by
  fun_cases Vt.restoreMode v n
  all_goals
    first
    | rfl
    |
      (unfold restoreMode;
       split <;>
         first
         | rfl
         | contradiction)

/-- A final byte but SM's, RM's, XTRESTORE's and XTSAVE's keeps the parser. -/
theorem of_csiDispatch_keeps (v : Vt) (s : CsiState) (final : UInt8) (hsm : final ≠ 0x68)
    (hrm : final ≠ 0x6C) (hr : final ≠ 0x72) (hs : final ≠ 0x73) :
    of (v.csiDispatch s final) = of v := by
  fun_cases Vt.csiDispatch v s final
  all_goals
    try
      simp only [of_insertChars, of_moveRel, of_carriageReturn, of_setCol, of_moveTo,
        of_eraseScreen, of_eraseLine, of_insertLines, of_deleteLines, of_deleteChars, of_eraseChars,
        of_clearPending, of_applySgr, of_restoreCursor, Vt.repeatAtMost]
  all_goals
    first
    |
      with_reducible
        first
        | rfl
        | exact of_foldl_keeps (fun w _ => of_tab w) _ _
        | exact of_foldl_keeps (fun w _ => of_scrollUp w) _ _
        | exact of_foldl_keeps (fun w _ => of_scrollDown w) _ _
        | exact of_foldl_keeps (fun w _ => of_backTab w) _ _
        | exact of_foldl_keeps (fun w _ => of_print w _) _ _
    | contradiction
    | rfl

theorem of_csiDispatch (v : Vt) (s : CsiState) (final : UInt8) :
    of (v.csiDispatch s final) = (of v).csiDispatch s final := by
  unfold csiDispatch
  split
  · rw [csiDispatch_skipped v ‹_›]
  · split
    · unfold Vt.csiDispatch
      rw [ite_eq_right ‹¬_›]
      exact of_foldl (fun w (p : Nat × Bool) => of_setMode w _ p.1 _) _ _
    · unfold Vt.csiDispatch
      rw [ite_eq_right ‹¬_›]
      exact of_foldl (fun w (p : Nat × Bool) => of_setMode w _ p.1 _) _ _
    · split
      · unfold Vt.csiDispatch
        rw [ite_eq_right ‹¬(s.ignore || _) = true›]
        exact
          (congrArg of (ite_eq_left ‹_›)).trans
            (of_foldl (fun w (p : Nat × Bool) => of_restoreMode w p.1) _ _)
      · rw [frame_csiDispatch_stbm v s (Bool.eq_false_iff.mpr ‹_›)]
        rfl
    · by_cases hp : (s.priv == 0x3F) = true
      · rw [ite_eq_left hp]
        unfold Vt.csiDispatch
        rw [ite_eq_right ‹¬(s.ignore || _) = true›]
        exact
          (congrArg of (ite_eq_left hp)).trans
            (of_foldl (fun w (p : Nat × Bool) => of_saveMode w p.1) _ _)
      · rw [ite_eq_right hp]
        unfold Vt.csiDispatch
        rw [ite_eq_right ‹¬(s.ignore || _) = true›]
        refine (congrArg of (ite_eq_right hp)).trans ?_
        split <;> rfl
    · exact of_csiDispatch_keeps v s final ‹_› ‹_› ‹_› ‹_›

/-! ## Each stage keeps the parser's step -/

theorem of_ctl (v : Vt) (b : UInt8) : of (v.ctl b) = of v := by
  unfold Vt.ctl
  split
  all_goals
    first
    | exact of_lineFeed v
    | exact of_print v _
    | rfl

theorem of_cancel (v : Vt) (b : UInt8) : of (v.cancel b) = (of v).cancel := by
  unfold Vt.cancel cancel; rw [of_ctl]; rfl

theorem of_high (v : Vt) (q : PState) (b : UInt8) : of (v.high q b) = (of v).high q b := by
  unfold Vt.high high; rfl

theorem of_settle (p : Bool) (w : Vt) : of (Vt.settle p w) = of w := rfl

theorem of_resume (v : Vt) (b : UInt8) : of (v.resume b) = (of v).resume b := by
  unfold Vt.resume resume
  cases h : v.pstate <;> simp only [of, h]

theorem of_abortUtf8 (v : Vt) (b : UInt8) : of (v.abortUtf8 b) = (of v).abortUtf8 b := by
  unfold Vt.abortUtf8 abortUtf8
  simp only [apply_ite of, of_print]
  rfl

theorem of_stepGround (v : Vt) (b : UInt8) : of (v.stepGround b) = (of v).stepGround b := by
  unfold Vt.stepGround stepGround
  simp only [apply_ite of, of_ctl, of_acceptChar, of_print]
  rfl

theorem of_stepEsc (v : Vt) (b : UInt8) : of (v.stepEsc b) = (of v).stepEsc b := by
  unfold Vt.stepEsc stepEsc
  dsimp only
  generalize fold b = c
  simp only [apply_ite of, of_cancel, of_high]
  congr 1
  congr 1
  split
  all_goals
    first
    | rfl
    | exact congrArg (fun p : Parser => { p with pstate := .ground }) (of_lineFeed v)
    | exact congrArg (fun p : Parser => { p with pstate := .ground }) (of_lineFeed v.carriageReturn)
    | exact congrArg (fun p : Parser => { p with pstate := .ground }) (of_reverseIndex v)
    | ( symm
        split
        all_goals
          first
          | contradiction
          | (exfalso; simp_all; done)
          | (simp only [apply_ite of, of_ctl]; rfl))

theorem of_stepEscInter (v : Vt) (i b : UInt8) :
    of (v.stepEscInter i b) = (of v).stepEscInter i b := by
  unfold Vt.stepEscInter stepEscInter
  dsimp only
  simp only [apply_ite of, of_cancel, of_high, of_ctl]
  simp only [of, ite_self]

theorem of_csiFinish (v : Vt) (s : CsiState) (final : UInt8) :
    of (v.csiFinish s final) = (of v).csiFinish s final :=
  congrArg (fun p : Parser => { p with pstate := .ground }) (of_csiDispatch v s.close final)

theorem of_csiInterEnd (v : Vt) (s : CsiState) (final : UInt8) :
    of (v.csiInterEnd s final) = (of v).csiInterEnd s final := by
  unfold Vt.csiInterEnd csiInterEnd
  dsimp only
  rw [apply_ite of]
  rfl

theorem of_stepCsi (v : Vt) (s : CsiState) (b : UInt8) :
    of (v.stepCsi s b) = (of v).stepCsi s b := by
  unfold Vt.stepCsi stepCsi
  dsimp only
  simp only [apply_ite of, of_cancel, of_high, of_ctl, of_csiFinish, of_csiInterEnd]
  rfl

theorem of_oscFinish (v : Vt) (acc : Array UInt8) :
    of (v.oscFinish acc) = (of v).oscFinish acc := by
  unfold Vt.oscFinish oscFinish
  dsimp only
  generalize acc.toList = l
  split
  all_goals
    first
    | rfl
    | (split <;> (rename_i heq; simp only [heq]) <;> rfl)
    | ( symm
        split
        all_goals
          first
          | contradiction
          | (exfalso; simp_all; done)
          | rfl)

theorem of_oscEscape (v : Vt) (acc : Array UInt8) (b : UInt8) :
    of (v.oscEscape acc b) = (of v).oscEscape acc b := by
  unfold Vt.oscEscape oscEscape
  simp only [apply_ite of, of_high, of_oscFinish, of_ctl, of_stepEsc]
  rfl

theorem of_stepOsc (v : Vt) (acc : Array UInt8) (esc : Bool) (b : UInt8) :
    of (v.stepOsc acc esc b) = (of v).stepOsc acc esc b := by
  unfold Vt.stepOsc stepOsc
  simp only [apply_ite of, of_cancel, of_oscEscape, of_oscFinish]
  rfl

theorem of_strEscape (v : Vt) (sos : Bool) (b : UInt8) :
    of (v.strEscape sos b) = (of v).strEscape sos b := by
  unfold Vt.strEscape strEscape
  simp only [apply_ite of, of_high, of_ctl, of_stepEsc]
  rfl

theorem of_stepStr (v : Vt) (sos esc : Bool) (b : UInt8) :
    of (v.stepStr sos esc b) = (of v).stepStr sos esc b := by
  unfold Vt.stepStr stepStr
  simp only [apply_ite of, of_cancel, of_strEscape, of_ctl]
  rfl

/-- **The parser keeps step with the terminal**: the parser of a terminal after a byte is the
parser of the terminal before it after that byte. -/
theorem of_step (v : Vt) (b : UInt8) : of (v.step b) = (of v).step b := by
  unfold Vt.step step
  rw [of_settle, ← of_resume, ← of_abortUtf8]
  generalize (v.resume b).abortUtf8 b = w
  show
    _ =
      match w.pstate with
      | .ground => (of w).stepGround b
      | .esc => (of w).stepEsc b
      | .escInter i => (of w).stepEscInter i b
      | .csi s => (of w).stepCsi s b
      | .osc acc esc => (of w).stepOsc acc esc b
      | .str sos esc => (of w).stepStr sos esc b
      | .c1 _ => { of w with pstate := .ground }
  cases w.pstate with
  | ground => exact of_stepGround w b
  | esc => exact of_stepEsc w b
  | escInter i => exact of_stepEscInter w i b
  | csi s => exact of_stepCsi w s b
  | osc acc esc => exact of_stepOsc w acc esc b
  | str sos esc => exact of_stepStr w sos esc b
  | c1 _ => rfl

/-- The parser of a terminal after a read is the parser of the terminal before it after that
read. -/
theorem of_feed (v : Vt) (bytes : List UInt8) : of (v.feed bytes) = (of v).feed bytes := by
  induction bytes generalizing v with
  | nil => rfl
  | cons b rest ih =>
    show of ((v.step b).feed rest) = ((of v).step b).feed rest
    rw [ih, of_step]

/-- …and after reads, one after another. -/
theorem of_feeds (chunks : List (List UInt8)) (v : Vt) :
    chunks.foldl feed (of v) = of (chunks.foldl Vt.feed v) := (of_foldl of_feed chunks v).symm

theorem atBoundary_of (v : Vt) : (of v).atBoundary = v.atBoundary := rfl

theorem windowTitle_of (v : Vt) : (of v).windowTitle = v.windowTitle := rfl

theorem keyModes_of (v : Vt) : (of v).keyModes = v.getModes.ofKeys := rfl

theorem atBoundary_iff (p : Parser) : p.atBoundary = true ↔ p.pstate = .ground ∧ p.u8need = 0 := by
  simp [atBoundary]

end Parser

end Terminal.Vt
