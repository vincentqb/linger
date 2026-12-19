module

import all Terminal.CoreCode.Parser
import all Terminal.Proofs.Vt

/-! # The parser keeps step with the terminal

The parser of a terminal after a byte is the parser of the terminal before it after that byte
(`Parser.of_step`), and so after a read (`Parser.of_feed`). -/

namespace Terminal.Vt

/-! ## The title, which only OSC 0 and OSC 2 write -/

theorem ti_foldl {α : Type} (f : Vt → α → Vt) (hf : ∀ v a, (f v a).title = v.title) :
    ∀ (l : List α) (v : Vt), (l.foldl f v).title = v.title := fun l v =>
  invariant_foldl (fun w => w.title = v.title) f (fun w a hw => (hf w a).trans hw) l v rfl

theorem ti_clearPending (v : Vt) : v.clearPending.title = v.title := by rfl

theorem ti_carriageReturn (v : Vt) : v.carriageReturn.title = v.title := by rfl

theorem ti_moveTo (v : Vt) (x y : Nat) : (v.moveTo x y).title = v.title := by rfl

theorem ti_moveRel (v : Vt) (dx dy : Int) : (v.moveRel dx dy).title = v.title := by rfl

theorem ti_setCol (v : Vt) (x : Nat) : (v.setCol x).title = v.title := by rfl

theorem ti_eraseRowSpan (v : Vt) (y a b : Nat) : (v.eraseRowSpan y a b).title = v.title := by rfl

theorem ti_scrollDownIn (v : Vt) (t b : Nat) : (v.scrollDownIn t b).title = v.title := by rfl

theorem ti_deleteChars (v : Vt) (n : Nat) : (v.deleteChars n).title = v.title := by rfl

theorem ti_insertChars (v : Vt) (n : Nat) : (v.insertChars n).title = v.title := by rfl

theorem ti_applySgr (v : Vt) (ps : List (Nat × Bool)) : (v.applySgr ps).title = v.title := by rfl

theorem ti_backTab (v : Vt) : v.backTab.title = v.title := by rfl

theorem ti_saveCursor (v : Vt) : v.saveCursor.title = v.title := by rfl

theorem ti_restoreCursor (v : Vt) : v.restoreCursor.title = v.title := by rfl

theorem ti_scrollUpIn (v : Vt) (t b : Nat) (a : Bool) : (v.scrollUpIn t b a).title = v.title := by
  rfl

theorem ti_scrollUp (v : Vt) : v.scrollUp.title = v.title := ti_scrollUpIn _ _ _ _

theorem ti_scrollDown (v : Vt) : v.scrollDown.title = v.title := ti_scrollDownIn _ _ _

theorem ti_lineFeed (v : Vt) : v.lineFeed.title = v.title := by rw [frame_lineFeed]

theorem ti_reverseIndex (v : Vt) : v.reverseIndex.title = v.title := by rw [frame_reverseIndex]

theorem ti_backspace (v : Vt) : v.backspace.title = v.title := by rfl

theorem ti_tab (v : Vt) : v.tab.title = v.title := by rfl

theorem ti_eraseChars (v : Vt) (n : Nat) : (v.eraseChars n).title = v.title :=
  ti_eraseRowSpan _ _ _ _

theorem ti_eraseLine (v : Vt) (m : Nat) : (v.eraseLine m).title = v.title := by rw [frame_eraseLine]

theorem ti_eraseScreen (v : Vt) (m : Nat) : (v.eraseScreen m).title = v.title := by
  rw [frame_eraseScreen]

theorem ti_insertLines (v : Vt) (n : Nat) : (v.insertLines n).title = v.title := by
  rw [frame_insertLines]

theorem ti_deleteLines (v : Vt) (n : Nat) : (v.deleteLines n).title = v.title := by
  rw [frame_deleteLines]

theorem ti_toAlt (v : Vt) : v.toAlt.title = v.title := by rw [frame_toAlt]

theorem ti_toMain (v : Vt) : v.toMain.title = v.title := by rw [frame_toMain]

theorem ti_enterAlt (v : Vt) : v.enterAlt.title = v.title := by rw [frame_enterAlt]

theorem ti_leaveAltClear (v : Vt) : v.leaveAltClear.title = v.title := by rw [frame_leaveAltClear]

theorem ti_leaveAlt (v : Vt) : v.leaveAlt.title = v.title := by rw [frame_leaveAlt]

theorem ti_setMode (v : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    (v.setMode priv n on).title = v.title := by
  unfold Vt.setMode
  repeat' split
  all_goals
    try
      simp only [ti_moveTo, ti_toAlt, ti_toMain, ti_enterAlt, ti_leaveAltClear, ti_leaveAlt,
        ti_saveCursor, ti_restoreCursor]

theorem ti_setModes (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    (v.setModes priv ps on).title = v.title :=
  ti_foldl (fun w (p : Nat × Bool) => w.setMode priv p.1 on) (fun w p => ti_setMode w priv p.1 on)
    ps v

theorem ti_print (v : Vt) (c : Char) : (v.print c).title = v.title :=
  congrArg OffScreen.title (off_print v c)

theorem ti_acceptChar (v : Vt) (n : Nat) : (v.acceptChar n).title = v.title := by
  unfold Vt.acceptChar; split
  · rfl
  · split <;> exact ti_print _ _

theorem ti_restoreMode (v : Vt) (n : Nat) : (v.restoreMode n).title = v.title := by
  unfold Vt.restoreMode
  split <;> rfl

theorem ti_saveMode (v : Vt) (n : Nat) : (v.saveMode n).title = v.title := rfl

theorem ti_csiDispatch (v : Vt) (s : CsiState) (final : UInt8) :
    (v.csiDispatch s final).title = v.title := by
  fun_cases Vt.csiDispatch v s final
  all_goals
    try
      simp only [ti_insertChars, ti_moveRel, ti_carriageReturn, ti_setCol, ti_moveTo,
        ti_eraseScreen, ti_eraseLine, ti_insertLines, ti_deleteLines, ti_deleteChars, ti_eraseChars,
        ti_clearPending, ti_setModes, ti_applySgr, ti_saveCursor, ti_restoreCursor, Vt.repeatAtMost]
  all_goals
    with_reducible
      first
      | rfl
      | exact ti_foldl _ (fun w _ => ti_tab w) _ _
      | exact ti_foldl _ (fun w _ => ti_scrollUp w) _ _
      | exact ti_foldl _ (fun w _ => ti_scrollDown w) _ _
      | exact ti_foldl _ (fun w _ => ti_backTab w) _ _
      | exact ti_foldl _ (fun w _ => ti_print w _) _ _
      | exact ti_foldl _ (fun w (p : Nat × Bool) => ti_restoreMode w p.1) _ _
      | exact ti_foldl _ (fun w (p : Nat × Bool) => ti_saveMode w p.1) _ _

/-! ## Each stage keeps the parser's step -/

namespace Parser

theorem of_eq {v w : Vt} (hp : w.pstate = v.pstate) (hn : w.u8need = v.u8need)
    (ha : w.u8acc = v.u8acc) (ht : w.title = v.title) : of w = of v := by
  unfold of; rw [hp, hn, ha, ht]

theorem of_print (v : Vt) (c : Char) : of (v.print c) = of v :=
  of_eq (ps_print v c) (un_print v c) (ua_print v c) (ti_print v c)

theorem of_acceptChar (v : Vt) (n : Nat) : of (v.acceptChar n) = of v :=
  of_eq (ps_acceptChar v n) (un_acceptChar v n) (ua_acceptChar v n) (ti_acceptChar v n)

theorem of_ctl (v : Vt) (b : UInt8) : of (v.ctl b) = of v :=
  of_eq (ps_ctl v b) (un_ctl v b) (ua_ctl v b) (title_ctl v b)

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
    | ( simp only [of, un_lineFeed, ua_lineFeed, ti_lineFeed, un_carriageReturn, ua_carriageReturn,
          ti_carriageReturn, un_reverseIndex, ua_reverseIndex, ti_reverseIndex]
        done)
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
    of (v.csiFinish s final) = { of v with pstate := .ground } := by
  unfold Vt.csiFinish
  dsimp only
  simp only [of, un_csiDispatch, ua_csiDispatch, ti_csiDispatch]

theorem of_csiInterEnd (v : Vt) (s : CsiState) (final : UInt8) :
    of (v.csiInterEnd s final) = { of v with pstate := .ground } := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

theorem of_stepCsi (v : Vt) (s : CsiState) (b : UInt8) :
    of (v.stepCsi s b) = (of v).stepCsi s b := by
  unfold Vt.stepCsi stepCsi
  dsimp only
  simp only [apply_ite of, of_cancel, of_high, of_ctl, of_csiFinish, of_csiInterEnd, ite_self]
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

theorem atBoundary_of (v : Vt) : (of v).atBoundary = v.atBoundary := rfl

theorem windowTitle_of (v : Vt) : (of v).windowTitle = v.windowTitle := rfl

theorem atBoundary_iff (p : Parser) : p.atBoundary = true ↔ p.pstate = .ground ∧ p.u8need = 0 := by
  simp [atBoundary]

end Parser

end Terminal.Vt
