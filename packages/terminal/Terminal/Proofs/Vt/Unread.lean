module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.State

/-! # What later output reads of a terminal

`step` writes the history, the window title, the bell, the mouse mode, the mouse protocols XTSAVE
saved and the history's counts and never reads them: no cell, cursor, mode it acts on or parser
state depends on them, and the mouse mode reaches only those slots, and they only it. `readable`
blanks them,
and `readable_feed` says that two terminals that read the same keep reading the same under any
output. A repaint that reproduces everything else therefore keeps showing what its source shows
(`Terminal.Proofs.Render.Shows`).

Each operation `f` is shown to `Respects` that cut, `readable (f v) = readable (f (readable v))`,
bottom up from the record updates to `step`. `readable` and `Respects` are reducible, so after
`unfold` the tests an operation makes of `readable v` reduce to the same tests of `v`, and one
`split` takes both sides down the same branch. -/

namespace Terminal.Vt

/-- What later output can read of a terminal: everything but its history, its title, its bell,
its mouse mode, the mouse protocols XTSAVE saved and the history's counts, which `step` only
writes, the protocols only from the mouse mode and the mouse mode only from them. -/
abbrev readable (v : Vt) : Vt :=
  { v with
    sb := {}, title := "", bell := false, modes := { v.modes with mouse := 0 },
    slots :=
      { v.slots with
        mouse := 0, x10 := 0 },
    pushed := 0, taken := 0, erased := 0 }

/-- `f` respects what later bytes read: what they read of its result depends only on what they
read of its argument. -/
abbrev Respects (f : Vt → Vt) : Prop := ∀ v, readable (f v) = readable (f (readable v))

theorem Respects.comp {f g : Vt → Vt} (hf : Respects f) (hg : Respects g) :
    Respects (fun v => g (f v)) := by
  intro v
  show readable (g (f v)) = readable (g (f (readable v)))
  rw [hg (f v), hf v, ← hg (f (readable v))]

theorem Respects.foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ a, Respects (f · a)) :
    ∀ l : List α, Respects (l.foldl f ·)
  | [], _ => rfl
  | a :: l, v => by
    show readable (l.foldl f (f v a)) = readable (l.foldl f (f (readable v) a))
    rw [Respects.foldl hf l (f v a), hf a v, ← Respects.foldl hf l (f (readable v) a)]

/-- Setting REP's character, which later output reads, to a value no terminal decides keeps an
operation's respect. -/
theorem Respects.set_last {f : Vt → Vt} (hf : Respects f) (l : Option Char) :
    Respects (fun v => { f v with last := l }) := fun v =>
  congrArg (fun w : Vt => { w with last := l }) (hf v)

theorem respects_repeatAtMost (cap count : Nat) {f : Vt → Vt} (hf : Respects f) :
    Respects (·.repeatAtMost cap count f) := Respects.foldl (f := fun w _ => f w) (fun _ => hf) _

theorem respects_clearPending : Respects Vt.clearPending := fun _ => rfl

theorem respects_carriageReturn : Respects Vt.carriageReturn := fun _ => rfl

theorem respects_moveTo (x y : Nat) : Respects (·.moveTo x y) := fun _ => rfl

theorem respects_moveRel (dx dy : Int) : Respects (·.moveRel dx dy) := fun _ => rfl

theorem respects_setCol (x : Nat) : Respects (·.setCol x) := fun _ => rfl

theorem respects_tab : Respects Vt.tab := fun _ => rfl

theorem respects_backTab : Respects Vt.backTab := fun _ => rfl

theorem respects_saveCursor : Respects Vt.saveCursor := fun _ => rfl

theorem respects_restoreCursor : Respects Vt.restoreCursor := fun _ => rfl

theorem respects_scrollDownIn (t b : Nat) : Respects (·.scrollDownIn t b) := fun _ => rfl

theorem respects_scrollDown : Respects Vt.scrollDown := fun _ => rfl

/-- Rule A at the cursor's row respects what later output reads. -/
theorem respects_unpadAboveCursor : Respects (fun v => v.unpadAbove v.cursor.y) := fun _ => rfl

theorem respects_putCell (x y : Nat) (c : Cell) : Respects (·.putCell x y c) := fun _ => rfl

theorem respects_mendRow (x y : Nat) : Respects (·.mendRow x y) := fun _ => rfl

theorem respects_eraseRowSpan (y a b : Nat) : Respects (·.eraseRowSpan y a b) := fun _ => rfl

theorem respects_deleteChars (n : Nat) : Respects (·.deleteChars n) := fun _ => rfl

theorem respects_insertChars (n : Nat) : Respects (·.insertChars n) := fun _ => rfl

theorem respects_eraseChars (n : Nat) : Respects (·.eraseChars n) := fun _ => rfl

theorem respects_applySgr (ps : List (Nat × Bool)) : Respects (·.applySgr ps) := fun _ => rfl

theorem respects_scrollUpPush (t b : Nat) (a : Bool) (e : End) :
    Respects (·.scrollUpPush t b a e) := fun _ => rfl

theorem respects_scrollUpIn (t b : Nat) (a : Bool) : Respects (·.scrollUpIn t b a) := fun _ => rfl

theorem respects_scrollUp : Respects Vt.scrollUp := fun v => respects_scrollUpIn v.top v.bot true v

theorem respects_lineFeed : Respects Vt.lineFeed := by
  intro v
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact respects_scrollUp _
  · split <;> rfl

theorem respects_reverseIndex : Respects Vt.reverseIndex := by
  intro v
  unfold Vt.reverseIndex Vt.clearPending
  dsimp only
  split <;> rfl

theorem respects_backspace : Respects Vt.backspace := fun _ => rfl

/-- How a row ends is read back as it is written. -/
theorem readable_setEnd (v : Vt) (y : Nat) (e : End) :
    readable (v.setEnd y e) = (readable v).setEnd y e := rfl

theorem respects_wrapEnding (e : End) : Respects (·.wrapEnding e) := by
  intro v
  unfold Vt.wrapEnding
  dsimp only
  split
  · split
    · exact
        congrArg (fun w : Vt => w.setEnd (v.bot - 1) e)
          ((respects_carriageReturn.comp respects_lineFeed) v)
    · rfl
  · split
    · exact
        congrArg (fun w : Vt => w.setEnd v.cursor.y e)
          ((respects_carriageReturn.comp respects_lineFeed) v)
    · exact (respects_carriageReturn.comp respects_lineFeed) v

theorem respects_printWrap : Respects Vt.printWrap := by
  intro v
  unfold Vt.printWrap
  split
  · split
    · exact respects_wrapEnding _ v
    · rfl
  · rfl

theorem respects_printWideWrap (w : Nat) : Respects (·.printWideWrap w) := by
  intro v
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact
      ((((respects_putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).comp
                  (respects_mendRow v.cursor.x v.cursor.y)).comp
              (show Respects (·.unpadAbove v.cursor.y true) from fun _ => rfl)).comp
          (respects_wrapEnding _))
        v
  · rfl

theorem respects_printEnds (w : Nat) : Respects (·.printEnds w) := fun _ => rfl

theorem respects_printShift (w : Nat) : Respects (·.printShift w) := by
  intro v
  unfold Vt.printShift
  dsimp only
  split <;> rfl

theorem respects_printPut (ch : Char) (w : Nat) : Respects (·.printPut ch w) := by
  intro v
  unfold Vt.printPut
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem respects_printAdvance (w : Nat) : Respects (·.printAdvance w) := by
  intro v
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

/-- The cells a mark reads, and how their row ends, are read through `getCell` and `rowEnd`,
unfolded so the two sides' tests match. -/
theorem respects_printMark (ch : Char) : Respects (·.printMark ch) := by
  intro v
  unfold Vt.printMark Vt.markCol Vt.getCell Vt.getRow Vt.rowEnd
  dsimp only
  repeat' split
  all_goals rfl

theorem respects_wrapEarly (p : Pen) : Respects (·.wrapEarly p) := fun v =>
  ((((respects_putCell v.cursor.x v.cursor.y (Cell.erased p)).comp
              (respects_mendRow v.cursor.x v.cursor.y)).comp
          (show Respects (·.unpadAbove v.cursor.y true) from fun _ => rfl)).comp
      (respects_wrapEnding _))
    v

theorem respects_layWide (g : Cell) : Respects (·.layWide g) := by
  intro v
  unfold Vt.layWide
  dsimp only
  split <;> rfl

theorem respects_printWiden (ch : Char) : Respects (·.printWiden ch) := by
  intro v
  unfold Vt.printWiden Vt.markCol Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals
    first
    | exact respects_layWide _ _
    | exact ((respects_wrapEarly _).comp (respects_layWide _)) _
    | rfl

theorem respects_print (ch : Char) : Respects (·.print ch) := by
  intro v
  unfold Vt.print Vt.printChar Vt.joinsFlag Vt.widens Vt.markCol Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact respects_printMark _ v
      | exact (respects_printMark _).set_last _ v
      | exact respects_printWiden _ v
      | exact (respects_printWiden _).set_last _ v
      |
        exact
          ((((((respects_printWrap.comp (respects_printWideWrap _)).comp
                              (respects_printShift _)).comp
                          (respects_printPut _ _)).comp
                      (respects_printAdvance _)).comp
                  respects_unpadAboveCursor).set_last
              _)
            v

theorem respects_setPstate (p : PState) : Respects ({ · with pstate := p }) := fun _ => rfl

theorem cursor_eraseLine (v : Vt) (m : Nat) : (v.eraseLine m).cursor = v.cursor := by
  rw [frame_eraseLine]

theorem rows_eraseLine (v : Vt) (m : Nat) : (v.eraseLine m).rows = v.rows := by rw [frame_eraseLine]

theorem respects_eraseLine (m : Nat) : Respects (·.eraseLine m) := by
  intro v
  unfold Vt.eraseLine
  dsimp only
  split <;> rfl

theorem respects_eraseCols (f : Nat → Nat) :
    Respects (fun (w : Vt) => w.eraseRowSpan (f 0) 0 w.cols) := fun _ => rfl

theorem respects_eraseScreen (m : Nat) : Respects (·.eraseScreen m) := by
  intro v
  unfold Vt.eraseScreen
  dsimp only
  simp only [cursor_eraseLine, rows_eraseLine]
  split
  · exact
      ((respects_eraseLine 0).comp
          (Respects.foldl (f := fun v' i => v'.eraseRowSpan (v.cursor.y + 1 + i) 0 v'.cols)
            (fun _ _ => rfl) _))
        v
  · exact
      ((respects_eraseLine 1).comp
          (Respects.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _))
        v
  · exact Respects.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _ v
  · rfl
  · rfl

theorem respects_insertLines (n : Nat) : Respects (·.insertLines n) := by
  intro v
  unfold Vt.insertLines
  dsimp only
  split
  · rfl
  · exact ((respects_repeatAtMost _ _ (respects_scrollDownIn _ _)).comp respects_carriageReturn) v

theorem respects_deleteLines (n : Nat) : Respects (·.deleteLines n) := by
  intro v
  unfold Vt.deleteLines
  dsimp only
  split
  · rfl
  · exact ((respects_repeatAtMost _ _ (respects_scrollUpIn _ _ _)).comp respects_carriageReturn) v

theorem respects_toAlt : Respects Vt.toAlt := by
  intro v
  unfold Vt.toAlt
  dsimp only
  split <;> exact rfl

theorem respects_toMain : Respects Vt.toMain := by
  intro v
  unfold Vt.toMain
  dsimp only
  split <;> exact rfl

theorem respects_cleared : Respects Vt.cleared := fun _ => rfl

theorem respects_enterAlt : Respects Vt.enterAlt :=
  (respects_saveCursor.comp respects_toAlt).comp respects_cleared

theorem respects_leaveAltClear : Respects Vt.leaveAltClear := by
  intro v
  unfold Vt.leaveAltClear
  dsimp only
  split
  · exact (respects_cleared.comp respects_toMain) v
  · exact respects_toMain v

theorem respects_leaveAlt : Respects Vt.leaveAlt := respects_toMain.comp respects_restoreCursor

theorem respects_setMode (priv : Bool) (n : Nat) (on : Bool) : Respects (·.setMode priv n on) := by
  intro v
  unfold Vt.setMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_toAlt v
      | exact respects_toMain v
      | exact respects_enterAlt v
      | exact respects_leaveAltClear v
      | exact respects_leaveAlt v
      | exact respects_saveCursor v
      | exact respects_restoreCursor v
      | exact respects_moveTo 0 0 _

/-- XTRESTORE of one mode: a mode set from a slot later output reads, or the mouse mode from one
it does not. -/
theorem respects_restoreMode (n : Nat) : Respects (·.restoreMode n) := by
  intro v
  unfold Vt.restoreMode
  dsimp only
  split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_setMode _ _ _ v

/-- XTSAVE of one mode: a slot later output reads from a mode it reads, or one it does not. -/
theorem respects_saveMode (n : Nat) : Respects (·.saveMode n) := by
  intro v
  unfold Vt.saveMode Ref.saveSlot
  split <;> rfl

theorem respects_setModes (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    Respects (·.setModes priv ps on) :=
  Respects.foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on)
    (fun _ => respects_setMode _ _ _) ps

theorem respects_csiDispatch (s : CsiState) (final : UInt8) : Respects (·.csiDispatch s final) := by
  intro v
  unfold Vt.csiDispatch
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_insertChars _ v
      | exact respects_moveRel _ _ v
      | exact (respects_moveRel _ _).comp respects_carriageReturn v
      | exact respects_setCol _ v
      | exact respects_moveTo _ _ _
      | exact respects_repeatAtMost _ _ respects_tab v
      | exact respects_repeatAtMost _ _ respects_backTab v
      | exact respects_repeatAtMost _ _ respects_scrollUp v
      | exact respects_repeatAtMost _ _ respects_scrollDown v
      | exact respects_eraseScreen _ v
      | exact respects_eraseLine _ v
      | exact respects_insertLines _ v
      | exact respects_deleteLines _ v
      | exact respects_deleteChars _ v
      | exact respects_eraseChars _ v
      | exact (respects_insertChars _).comp respects_clearPending v
      | exact (respects_deleteChars _).comp respects_clearPending v
      | exact (respects_eraseChars _).comp respects_clearPending v
      | exact (respects_eraseScreen _).comp respects_clearPending v
      | exact (respects_eraseLine _).comp respects_clearPending v
      | exact respects_setModes _ _ _ v
      | exact respects_applySgr _ v
      | exact respects_saveCursor v
      | exact respects_restoreCursor v
      | exact respects_repeatAtMost _ _ (respects_print _) v
      |
        exact
          Respects.foldl (f := fun w (p : Nat × Bool) => w.restoreMode p.1)
            (fun p => respects_restoreMode p.1) _ v
      |
        exact
          Respects.foldl (f := fun w (p : Nat × Bool) => w.saveMode p.1)
            (fun p => respects_saveMode p.1) _ v

theorem respects_csiFinish (s : CsiState) (final : UInt8) : Respects (·.csiFinish s final) := by
  intro v
  unfold Vt.csiFinish
  dsimp only
  exact (respects_csiDispatch _ _).comp (respects_setPstate _) v

theorem respects_oscFinish (acc : Array UInt8) : Respects (·.oscFinish acc) := by
  intro v
  unfold Vt.oscFinish
  dsimp only
  repeat' split
  all_goals rfl

theorem respects_ctl (b : UInt8) : Respects (·.ctl b) := by
  intro v
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_backspace v
      | exact respects_tab v
      | exact respects_lineFeed v
      | exact respects_carriageReturn v
      | exact respects_print _ v

theorem respects_cancel (b : UInt8) : Respects (·.cancel b) := by
  intro v
  unfold Vt.cancel
  exact (respects_setPstate _).comp (respects_ctl b) v

theorem respects_high (p : PState) (b : UInt8) : Respects (·.high p b) := fun _ => rfl

theorem respects_acceptChar (n : Nat) : Respects (·.acceptChar n) := by
  intro v
  unfold Vt.acceptChar
  split
  · rfl
  · split <;> exact respects_print _ v

theorem respects_stepGround (b : UInt8) : Respects (·.stepGround b) := by
  intro v
  show readable (v.stepGround b) = readable ((readable v).stepGround b)
  unfold Vt.stepGround
  by_cases h1 : (b == 0x1B) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : b < 0x20
  · rw [ite_eq_left h2, ite_eq_left h2]; exact respects_ctl _ v
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (b == 0x7F) = true
  · rw [ite_eq_left h3, ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : b < 0x80
  · rw [ite_eq_left h4, ite_eq_left h4]; exact respects_acceptChar _ v
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : (v.u8need != 0) = true
  · rw [ite_eq_left h5, ite_eq_left h5]
    dsimp only
    by_cases h6 : (v.u8need == 1) = true
    · rw [ite_eq_left h6, ite_eq_left h6]; with_reducible exact respects_acceptChar _ _
    · rw [ite_eq_right h6, ite_eq_right h6]
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h7 : b < 0xC2
  · rw [ite_eq_left h7, ite_eq_left h7]; exact respects_print _ v
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : b < 0xE0
  · rw [ite_eq_left h8, ite_eq_left h8]
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : b < 0xF0
  · rw [ite_eq_left h9, ite_eq_left h9]
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : b < 0xF5
  · rw [ite_eq_left h10, ite_eq_left h10]
  · rw [ite_eq_right h10, ite_eq_right h10]; exact respects_print _ v

theorem respects_stepEsc (b : UInt8) : Respects (·.stepEsc b) := by
  intro v
  unfold Vt.stepEsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_saveCursor.comp (respects_setPstate _) v
      | exact respects_restoreCursor.comp (respects_setPstate _) v
      | exact respects_lineFeed.comp (respects_setPstate _) v
      | exact (respects_carriageReturn.comp respects_lineFeed).comp (respects_setPstate _) v
      | exact respects_reverseIndex.comp (respects_setPstate _) v
      | exact respects_cancel _ v
      | exact respects_high _ _ v
      | exact respects_ctl _ v

theorem respects_stepEscInter (i b : UInt8) : Respects (·.stepEscInter i b) := by
  intro v
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_cancel _ v
      | exact respects_high _ _ v
      | exact respects_ctl _ v

theorem respects_csiInterEnd (s : CsiState) (final : UInt8) : Respects (·.csiInterEnd s final) := by
  intro v
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- Both sides of a test that reads no terminal take the same branch. -/
theorem readable_ite_congr {c : Prop} [Decidable c] {a b a' b' : Vt}
    (h1 : c → readable a = readable a') (h2 : ¬c → readable b = readable b') :
    readable (if c then a else b) = readable (if c then a' else b') := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact h1 h
  · simp only [h, ↓reduceIte]; exact h2 h

theorem respects_stepCsi (s : CsiState) (b : UInt8) : Respects (·.stepCsi s b) := by
  intro v
  show readable (v.stepCsi s b) = readable ((readable v).stepCsi s b)
  unfold Vt.stepCsi
  dsimp -proj only
  repeat' with_reducible refine readable_ite_congr (fun _ => ?_) (fun _ => ?_)
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_csiFinish _ _ v
      | exact respects_csiInterEnd _ _ v
      | exact respects_ctl _ v
      | exact respects_cancel _ v
      | exact respects_high _ _ v

theorem respects_oscEscape (acc : Array UInt8) (b : UInt8) : Respects (·.oscEscape acc b) := by
  intro v
  unfold Vt.oscEscape
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_oscFinish _ v
      | exact respects_ctl _ v
      | exact respects_high _ _ v
      | exact (respects_setPstate _).comp (respects_stepEsc _) v

theorem respects_stepOsc (acc : Array UInt8) (e : Bool) (b : UInt8) :
    Respects (·.stepOsc acc e b) := by
  intro v
  unfold Vt.stepOsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_oscFinish _ v
      | exact respects_cancel _ v
      | exact respects_oscEscape _ _ v

theorem respects_strEscape (sos : Bool) (b : UInt8) : Respects (·.strEscape sos b) := by
  intro v
  unfold Vt.strEscape
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_ctl _ v
      | exact respects_high _ _ v
      | exact (respects_setPstate _).comp (respects_stepEsc _) v

theorem respects_stepStr (sos e : Bool) (b : UInt8) : Respects (·.stepStr sos e b) := by
  intro v
  unfold Vt.stepStr
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact respects_cancel _ v
      | exact respects_strEscape _ _ v
      | exact respects_ctl _ v

/-- Whether a byte continues the decoder's character reads only the decoder. -/
theorem fits_readable (v : Vt) (b : UInt8) : (readable v).fits b = v.fits b := rfl

/-- Whether a byte prints reads only the parser and the decoder. -/
theorem prints_readable (v : Vt) (b : UInt8) : (readable v).prints b = v.prints b := rfl

theorem respects_abortUtf8 (b : UInt8) : Respects (·.abortUtf8 b) := by
  intro v
  unfold Vt.abortUtf8
  dsimp only
  rw [fits_readable]
  split
  · exact respects_print _ _
  · rfl

/-- A held C1 byte's resumption reads only the parser. -/
theorem resume_readable (v : Vt) (b : UInt8) : (readable v).resume b = readable (v.resume b) := by
  unfold Vt.resume
  have hp : (readable v).pstate = v.pstate := rfl
  rw [hp]
  split <;> rfl

/-- What later output reads of a settled step is the settled reading. -/
theorem readable_settle (p : Bool) (w : Vt) : readable (Vt.settle p w) = Vt.settle p (readable w) :=
  rfl

theorem respects_step (b : UInt8) : Respects (·.step b) := by
  intro v
  have hp :
    ((readable (v.resume b)).abortUtf8 b).prints b = ((v.resume b).abortUtf8 b).prints b := by
    rw [← prints_readable, ← respects_abortUtf8 b (v.resume b), prints_readable]
  unfold Vt.step
  dsimp only
  rw [resume_readable, readable_settle, readable_settle, hp]
  refine congrArg (Vt.settle _) ?_
  simp only [ps_abortUtf8]
  split
  all_goals
    with_reducible
      first
      | exact (respects_abortUtf8 b).comp (respects_stepGround b) (v.resume b)
      | exact (respects_abortUtf8 b).comp (respects_stepEsc b) (v.resume b)
      | exact (respects_abortUtf8 b).comp (respects_stepEscInter _ b) (v.resume b)
      | exact (respects_abortUtf8 b).comp (respects_stepCsi _ b) (v.resume b)
      | exact (respects_abortUtf8 b).comp (respects_stepOsc _ _ b) (v.resume b)
      | exact (respects_abortUtf8 b).comp (respects_stepStr _ _ b) (v.resume b)
      | exact (respects_abortUtf8 b).comp (respects_setPstate _) (v.resume b)

theorem respects_feed (bs : List UInt8) : Respects (·.feed bs) :=
  Respects.foldl (f := Vt.step) respects_step bs

/-- **Later output cannot tell apart two terminals it reads the same of**: feeding the same
bytes to both leaves them reading the same, whatever their histories, titles, bells and
mouse modes. -/
theorem readable_feed {v w : Vt} (h : readable v = readable w) (bs : List UInt8) :
    readable (v.feed bs) = readable (w.feed bs) := by
  rw [respects_feed bs v, h, ← respects_feed bs w]

/-- …and every row shows what later output reads. -/
theorem readable_getRow (v : Vt) (y : Nat) : (readable v).getRow y = v.getRow y := rfl

end Terminal.Vt
