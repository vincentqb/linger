module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Stream

/-! # What REP's character decides

REP (`CSI Ps b`) repeats the character the terminal holds from before it, and its dispatch is the
one operation that reads it: `unrep` clears it, and every other operation is shown `Blind` to it,
`unrep (f v) = unrep (f (unrep v))`, bottom up from the record updates to `step`, as
`Terminal/Proofs/Vt/Unread.lean` shows them to respect what later output reads. A step is blind
to it but at the final byte of a REP whose dispatch acts (`unrep_step`).

Two terminals that differ only in that character therefore keep differing only in it under output
in which `RepScan.finds` no REP, until a byte clears it from both, after which they are equal
(`feed_unrep`): the scan's state tracks the parser's (`RepTracks`), with what it knows of a control
sequence's collector (`CsiInv`), a REP it passes is one whose dispatch does nothing
(`csi_rep_inert`), and each byte at which it stops clears the character, as a character, a
control, the end of a sequence or a string's end does. -/

namespace Terminal.Vt

open Terminal.Render

/-- A terminal without REP's character. -/
abbrev unrep (v : Vt) : Vt := { v with last := none }

/-- `f` is blind to REP's character: what it leaves but that character does not depend on it. -/
abbrev Blind (f : Vt → Vt) : Prop := ∀ v, unrep (f v) = unrep (f (unrep v))

theorem Blind.comp {f g : Vt → Vt} (hf : Blind f) (hg : Blind g) : Blind (fun v => g (f v)) := by
  intro v
  show unrep (g (f v)) = unrep (g (f (unrep v)))
  rw [hg (f v), hf v, ← hg (f (unrep v))]

theorem Blind.foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ a, Blind (f · a)) :
    ∀ l : List α, Blind (l.foldl f ·)
  | [], _ => rfl
  | a :: l, v => by
    show unrep (l.foldl f (f v a)) = unrep (l.foldl f (f (unrep v) a))
    rw [Blind.foldl hf l (f v a), hf a v, ← Blind.foldl hf l (f (unrep v) a)]

/-- Setting REP's character keeps an operation blind to the one it found. -/
theorem Blind.set_last {f : Vt → Vt} (hf : Blind f) (l : Option Char) :
    Blind (fun v => { f v with last := l }) := fun v => hf v

theorem blind_repeatAtMost (cap count : Nat) {f : Vt → Vt} (hf : Blind f) :
    Blind (·.repeatAtMost cap count f) := Blind.foldl (f := fun w _ => f w) (fun _ => hf) _

theorem blind_clearPending : Blind Vt.clearPending := fun _ => rfl

theorem blind_carriageReturn : Blind Vt.carriageReturn := fun _ => rfl

theorem blind_moveTo (x y : Nat) : Blind (·.moveTo x y) := fun _ => rfl

theorem blind_moveRel (dx dy : Int) : Blind (·.moveRel dx dy) := fun _ => rfl

theorem blind_setCol (x : Nat) : Blind (·.setCol x) := fun _ => rfl

theorem blind_tab : Blind Vt.tab := fun _ => rfl

theorem blind_backTab : Blind Vt.backTab := fun _ => rfl

theorem blind_saveCursor : Blind Vt.saveCursor := fun _ => rfl

theorem blind_restoreCursor : Blind Vt.restoreCursor := fun _ => rfl

theorem blind_scrollDownIn (t b : Nat) : Blind (·.scrollDownIn t b) := fun _ => rfl

theorem blind_scrollDown : Blind Vt.scrollDown := fun _ => rfl

theorem blind_putCell (x y : Nat) (c : Cell) : Blind (·.putCell x y c) := fun _ => rfl

theorem blind_mendRow (x y : Nat) : Blind (·.mendRow x y) := fun _ => rfl

theorem blind_eraseRowSpan (y a b : Nat) : Blind (·.eraseRowSpan y a b) := fun _ => rfl

theorem blind_deleteChars (n : Nat) : Blind (·.deleteChars n) := fun _ => rfl

theorem blind_insertChars (n : Nat) : Blind (·.insertChars n) := fun _ => rfl

theorem blind_eraseChars (n : Nat) : Blind (·.eraseChars n) := fun _ => rfl

theorem blind_applySgr (ps : List (Nat × Bool)) : Blind (·.applySgr ps) := fun _ => rfl

theorem blind_scrollUpIn (t b : Nat) (a : Bool) : Blind (·.scrollUpIn t b a) := by
  intro v
  unfold Vt.scrollUpIn
  dsimp only
  split <;> rfl

theorem blind_scrollUp : Blind Vt.scrollUp := fun v => blind_scrollUpIn v.top v.bot true v

theorem blind_lineFeed : Blind Vt.lineFeed := by
  intro v
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact blind_scrollUp _
  · split <;> rfl

theorem blind_reverseIndex : Blind Vt.reverseIndex := by
  intro v
  unfold Vt.reverseIndex Vt.clearPending
  dsimp only
  split <;> rfl

theorem blind_backspace : Blind Vt.backspace := by
  intro v
  unfold Vt.backspace
  split <;> rfl

theorem blind_printWrap : Blind Vt.printWrap := by
  intro v
  unfold Vt.printWrap
  split
  · exact blind_carriageReturn.comp blind_lineFeed v
  · rfl

theorem blind_printWideWrap (w : Nat) : Blind (·.printWideWrap w) := by
  intro v
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact blind_carriageReturn.comp blind_lineFeed v
  · rfl

theorem blind_printShift (w : Nat) : Blind (·.printShift w) := by
  intro v
  unfold Vt.printShift
  dsimp only
  split <;> rfl

theorem blind_printPut (ch : Char) (w : Nat) : Blind (·.printPut ch w) := by
  intro v
  unfold Vt.printPut
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem blind_printAdvance (w : Nat) : Blind (·.printAdvance w) := by
  intro v
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

/-- The cells a mark reads are read through `getCell`, unfolded so the two sides' tests match. -/
theorem blind_printMark (ch : Char) : Blind (·.printMark ch) := by
  intro v
  unfold Vt.printMark Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_print (ch : Char) : Blind (·.print ch) := by
  intro v
  unfold Vt.print Vt.printChar
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact blind_printMark _ v
      | exact (blind_printMark _).set_last _ v
      |
        exact
          (((((blind_printWrap.comp (blind_printWideWrap _)).comp (blind_printShift _)).comp
                      (blind_printPut _ _)).comp
                  (blind_printAdvance _)).set_last
              _)
            v

theorem blind_setPstate (p : PState) : Blind ({ · with pstate := p }) := fun _ => rfl

theorem blind_eraseLine (m : Nat) : Blind (·.eraseLine m) := by
  intro v
  unfold Vt.eraseLine
  dsimp only
  split <;> rfl

theorem blind_eraseCols (f : Nat → Nat) :
    Blind (fun (w : Vt) => w.eraseRowSpan (f 0) 0 w.cols) := fun _ => rfl

theorem blind_eraseScreen (m : Nat) : Blind (·.eraseScreen m) := by
  intro v
  unfold Vt.eraseScreen
  dsimp only
  simp only [cursor_eraseLine, rows_eraseLine]
  split
  · exact
      ((blind_eraseLine 0).comp
          (Blind.foldl (f := fun v' i => v'.eraseRowSpan (v.cursor.y + 1 + i) 0 v'.cols)
            (fun _ _ => rfl) _))
        v
  · exact
      ((blind_eraseLine 1).comp
          (Blind.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _))
        v
  · rfl
  · exact Blind.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _ v

theorem blind_insertLines (n : Nat) : Blind (·.insertLines n) := by
  intro v
  unfold Vt.insertLines
  dsimp only
  split
  · rfl
  · exact ((blind_repeatAtMost _ _ (blind_scrollDownIn _ _)).comp blind_carriageReturn) v

theorem blind_deleteLines (n : Nat) : Blind (·.deleteLines n) := by
  intro v
  unfold Vt.deleteLines
  dsimp only
  split
  · rfl
  · exact ((blind_repeatAtMost _ _ (blind_scrollUpIn _ _ _)).comp blind_carriageReturn) v

theorem blind_enterAlt (s : Bool) : Blind (·.enterAlt s) := by
  intro v
  unfold Vt.enterAlt Vt.cursorSaved
  dsimp only
  split <;> rfl

theorem blind_leaveAlt (s : Bool) : Blind (·.leaveAlt s) := by
  intro v
  unfold Vt.leaveAlt
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_setMode (priv : Bool) (n : Nat) (on : Bool) : Blind (·.setMode priv n on) := by
  intro v
  unfold Vt.setMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_enterAlt _ v
      | exact blind_leaveAlt _ v
      | exact blind_saveCursor v
      | exact blind_restoreCursor v
      | exact blind_moveTo 0 0 _

theorem blind_setModes (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    Blind (·.setModes priv ps on) :=
  Blind.foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on) (fun _ => blind_setMode _ _ _)
    ps

/-- A dispatch is blind to REP's character unless it is a REP that acts, the one dispatch that
reads it. -/
theorem blind_csiDispatch (s : CsiState) (final : UInt8)
    (h : final = 0x62 → (s.ignore || !s.takes 0x62) = true) : Blind (·.csiDispatch s final) := by
  intro v
  by_cases hb : final = 0x62
  · subst hb
    have e : ∀ w : Vt, w.csiDispatch s 0x62 = w := fun w => by
      unfold Vt.csiDispatch
      exact ite_eq_left (h rfl)
    show unrep (v.csiDispatch s 0x62) = unrep ((unrep v).csiDispatch s 0x62)
    rw [e, e]
  unfold Vt.csiDispatch
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_insertChars _ v
      | exact blind_moveRel _ _ v
      | exact (blind_moveRel _ _).comp blind_carriageReturn v
      | exact blind_setCol _ v
      | exact blind_moveTo _ _ _
      | exact blind_repeatAtMost _ _ blind_tab v
      | exact blind_repeatAtMost _ _ blind_backTab v
      | exact blind_repeatAtMost _ _ blind_scrollUp v
      | exact blind_repeatAtMost _ _ blind_scrollDown v
      | exact blind_eraseScreen _ v
      | exact blind_eraseLine _ v
      | exact blind_insertLines _ v
      | exact blind_deleteLines _ v
      | exact blind_deleteChars _ v
      | exact blind_eraseChars _ v
      | exact blind_setModes _ _ _ v
      | exact blind_applySgr _ v
      | exact blind_saveCursor v
      | exact blind_restoreCursor v
      | exact absurd rfl hb

/-- …and so is a final byte, with the collector closed as the dispatch reads it. -/
theorem blind_csiFinish (s : CsiState) (final : UInt8)
    (h : final = 0x62 → (s.close.ignore || !s.close.takes 0x62) = true) :
    Blind (·.csiFinish s final) := by
  intro v
  show
    unrep { v.csiDispatch s.close final with pstate := .ground } =
      unrep { (unrep v).csiDispatch s.close final with pstate := .ground }
  exact (blind_csiDispatch _ _ h).comp (blind_setPstate _) v

theorem blind_oscFinish (acc : Array UInt8) : Blind (·.oscFinish acc) := by
  intro v
  unfold Vt.oscFinish
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_ctl (b : UInt8) : Blind (·.ctl b) := by
  intro v
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_backspace v
      | exact blind_tab v
      | exact blind_lineFeed v
      | exact blind_carriageReturn v

theorem blind_acceptChar (n : Nat) : Blind (·.acceptChar n) := by
  intro v
  unfold Vt.acceptChar
  split <;> exact blind_print _ v

theorem blind_stepGround (b : UInt8) : Blind (·.stepGround b) := by
  intro v
  unfold Vt.stepGround
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_ctl _ v
      | exact blind_acceptChar _ v
      | exact blind_acceptChar _ _

theorem blind_stepEsc (b : UInt8) : Blind (·.stepEsc b) := by
  intro v
  unfold Vt.stepEsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_saveCursor.comp (blind_setPstate _) v
      | exact blind_restoreCursor.comp (blind_setPstate _) v
      | exact blind_lineFeed.comp (blind_setPstate _) v
      | exact (blind_carriageReturn.comp blind_lineFeed).comp (blind_setPstate _) v
      | exact blind_reverseIndex.comp (blind_setPstate _) v

theorem blind_stepEscInter (i b : UInt8) : Blind (·.stepEscInter i b) := by
  intro v
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_csiInterEnd (s : CsiState) (final : UInt8) : Blind (·.csiInterEnd s final) := by
  intro v
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- A byte inside a control sequence is blind to REP's character unless it is REP's final byte
ending a sequence with no intermediate byte whose dispatch acts. -/
theorem blind_stepCsi (s : CsiState) (b : UInt8)
    (h : b = 0x62 → s.inter = 0 → (s.close.ignore || !s.close.takes 0x62) = true) :
    Blind (·.stepCsi s b) := by
  intro v
  unfold Vt.stepCsi
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_csiInterEnd _ _ v
      | exact blind_ctl _ v
      | exact blind_csiFinish _ _ (fun hb => h hb (by simpa using ‹¬(s.inter != 0) = true›)) v

theorem blind_stepOsc (acc : Array UInt8) (e : Bool) (b : UInt8) : Blind (·.stepOsc acc e b) := by
  intro v
  unfold Vt.stepOsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_oscFinish _ v

theorem blind_stepStr (e : Bool) (b : UInt8) : Blind (·.stepStr e b) := by
  intro v
  unfold Vt.stepStr
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_abortUtf8 (b : UInt8) : Blind (·.abortUtf8 b) := by
  intro v
  unfold Vt.abortUtf8
  dsimp only
  split <;> rfl

/-! ## A step

A step is blind to REP's character but at a byte that dispatches a REP that acts, and a step that
prints nothing and ends between sequences and characters clears it: from two terminals equal but
in it, such a step leaves the same terminal. -/

/-- Clearing REP's character after a step clears what the step's settling decided of it. -/
theorem unrep_settle (p : Bool) (w : Vt) : unrep (Vt.settle p w) = unrep w := rfl

/-- The byte `b` reads no character REP holds in `v`: unless `v` holds a control sequence with no
intermediate byte whose dispatch of REP acts, `b` is not REP's final byte. -/
abbrev RepInert (v : Vt) (b : UInt8) : Prop :=
  ∀ s, v.pstate = .csi s → b = 0x62 → s.inter = 0 → (s.close.ignore || !s.close.takes 0x62) = true

/-- **A step is blind to REP's character but at a byte that dispatches a REP that acts.** -/
theorem unrep_step (v : Vt) (b : UInt8) (h : RepInert v b) :
    unrep (v.step b) = unrep ((unrep v).step b) := by
  unfold Vt.step
  dsimp only
  rw [unrep_settle ((v.abortUtf8 b).prints b), unrep_settle (((unrep v).abortUtf8 b).prints b)]
  simp only [ps_abortUtf8]
  split
  all_goals
    with_reducible
      first
      | exact (blind_abortUtf8 b).comp (blind_stepGround b) v
      | exact (blind_abortUtf8 b).comp (blind_stepEsc b) v
      | exact (blind_abortUtf8 b).comp (blind_stepEscInter _ b) v
      | exact (blind_abortUtf8 b).comp (blind_stepCsi _ b (h _ ‹_›)) v
      | exact (blind_abortUtf8 b).comp (blind_stepOsc _ _ b) v
      | exact (blind_abortUtf8 b).comp (blind_stepStr _ b) v

/-- Two terminals equal but in REP's character are in the same parser state… -/
theorem ps_of_unrep {x y : Vt} (h : unrep x = unrep y) : x.pstate = y.pstate :=
  (congrArg VtRec.pstate h : (unrep x).pstate = (unrep y).pstate)

/-- …with as many bytes of a character pending… -/
theorem uz_of_unrep {x y : Vt} (h : unrep x = unrep y) : x.u8need = y.u8need :=
  (congrArg VtRec.u8need h : (unrep x).u8need = (unrep y).u8need)

/-- …and the same history. -/
theorem sb_of_unrep {x y : Vt} (h : unrep x = unrep y) : x.sb = y.sb :=
  (congrArg VtRec.sb h : (unrep x).sb = (unrep y).sb)

/-- Two terminals equal but in REP's character step alike, but at a byte that reads it. -/
theorem step_congr {x y : Vt} (h : unrep x = unrep y) (b : UInt8) (hr : RepInert x b) :
    unrep (x.step b) = unrep (y.step b) := by
  rw [unrep_step x b hr, unrep_step y b (fun s hs => hr s ((ps_of_unrep h).trans hs)), h]

/-- Two terminals equal but in REP's character, and holding the same one, are equal. -/
theorem eq_of_unrep {x y : Vt} (h : unrep x = unrep y) (hl : x.last = y.last) : x = y := by
  have e : ∀ w : Vt, w = { unrep w with last := w.last } := fun _ => rfl
  rw [e x, e y, h, hl]

/-- A step that prints nothing and ends between sequences and characters leaves no character to
repeat. -/
theorem settle_last {p : Bool} {w : Vt} (hp : p = false) (hg : (Vt.settle p w).pstate = .ground)
    (hu : (Vt.settle p w).u8need = 0) : (Vt.settle p w).last = none := by
  subst hp
  exact congrArg VtRec.last (settle_false (w := w) hg hu)

/-- …and a step from `v` that prints nothing and ends between sequences and characters leaves
none. -/
theorem last_none {v : Vt} {b : UInt8} (hp : (v.abortUtf8 b).prints b = false)
    (hg : (v.step b).pstate = .ground) (hu : (v.step b).u8need = 0) : (v.step b).last = none := by
  revert hg hu
  unfold Vt.step
  dsimp only
  rw [hp]
  exact settle_last rfl

/-- Whether a byte prints does not depend on REP's character. -/
theorem prints_unrep (v : Vt) (b : UInt8) :
    ((unrep v).abortUtf8 b).prints b = (v.abortUtf8 b).prints b := by
  unfold Vt.abortUtf8 Vt.prints
  dsimp only
  split <;> rfl

/-- **A step that reads no character REP holds, prints nothing and ends between sequences and
characters leaves the same terminal whatever character REP held.** -/
theorem forgets_none {v : Vt} {b : UInt8} (hr : RepInert v b)
    (hp : (v.abortUtf8 b).prints b = false) (hg : (v.step b).pstate = .ground)
    (hu : (v.step b).u8need = 0) : v.step b = (unrep v).step b := by
  have e := unrep_step v b hr
  have hg' : ((unrep v).step b).pstate = .ground := (ps_of_unrep e).symm.trans hg
  have hu' : ((unrep v).step b).u8need = 0 := (uz_of_unrep e).symm.trans hu
  exact
    eq_of_unrep e
      ((last_none hp hg hu).trans (last_none ((prints_unrep v b).trans hp) hg' hu').symm)

/-- A byte below 0x80 leaves no character pending. -/
theorem uz_abort {v : Vt} {b : UInt8} (hb : b.toNat < 128) : (v.abortUtf8 b).u8need = 0 := by
  rcases Nat.eq_zero_or_pos v.u8need with hz | hpos
  · rw [abortUtf8_of_uz b hz]
    exact hz
  · have hc : (v.u8need > 0 && (b < 0x80 || b ≥ 0xC0)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hpos, Or.inl (UInt8.lt_iff_toNat_lt.mpr hb)⟩
    unfold Vt.abortUtf8
    rw [ite_eq_left hc]

/-- Outside ground, with no character pending, a step leaves none pending. -/
theorem uz_step_off {v : Vt} {b : UInt8} (hp : v.pstate ≠ .ground) (hu : v.u8need = 0) :
    (v.step b).u8need = 0 := by
  unfold Vt.step
  dsimp only
  rw [abortUtf8_of_uz b hu]
  split
  next h => exact absurd h hp
  all_goals
    first
    | exact uz_stepEsc b hu
    | exact (un_stepEscInter _ _ b).trans hu
    | exact (un_stepCsi _ _ b).trans hu
    | exact (un_stepOsc _ _ _ b).trans hu
    | exact (un_stepStr _ _ b).trans hu

/-- Outside ground, no byte prints. -/
theorem prints_off {v : Vt} (b : UInt8) (hn : v.pstate ≠ .ground) :
    (v.abortUtf8 b).prints b = false := prints_of_ps b fun e => hn ((ps_abortUtf8 v b).symm.trans e)

/-- **Outside ground, with no character pending, a step that reads no character REP holds and
ends in ground leaves the same terminal whatever character REP held.** -/
theorem forgets_off {v : Vt} {b : UInt8} (hr : RepInert v b) (hn : v.pstate ≠ .ground)
    (hu : v.u8need = 0) (hg : (v.step b).pstate = .ground) : v.step b = (unrep v).step b :=
  forgets_none hr (prints_off b hn) hg (uz_step_off hn hu)

/-- A byte is another when its value is not that byte's, -/
theorem ne_of_toNat (n : UInt8) {b : UInt8} (h : b.toNat ≠ n.toNat) : b ≠ n := fun e =>
  h (congrArg UInt8.toNat e)

/-- …and is that byte when its value is. -/
theorem eq_of_toNat (n : UInt8) {b : UInt8} (h : b.toNat = n.toNat) : b = n := UInt8.toNat_inj.mp h

/-! ## The scan's states

`RepTracks` relates each state of the scan to the parser's: ground to ground, whatever character
is pending, an escape sequence, with an intermediate byte or not, to its state, and a control
sequence to a collector of which the scan knows that it has as many parameters as separators
before it, unless it is ignored, and that, where the scan has seen a private marker or an
intermediate byte, it has one, or is ignored (`CsiInv`). -/

/-- What the scan knows of a control sequence's collector: it has a private marker or an
intermediate byte, or is ignored, where the scan saw one, and as many parameters as separators
before it, unless it is ignored. -/
abbrev CsiInv (acts : Bool) (seps : Nat) (s : CsiState) : Prop :=
  (acts = false → s.priv ≠ 0 ∨ s.inter ≠ 0 ∨ s.ignore = true) ∧
    (s.ignore = false → s.params.size = seps)

/-- The parser's state and pending character count that a state of the scan tracks. -/
abbrev RepAt : RepScan → PState → Nat → Prop
  | .ground, p, _ => p = .ground
  | .esc, p, u => p = .esc ∧ u = 0
  | .inter, p, u => (∃ i, p = .escInter i) ∧ u = 0
  | .csi acts seps, p, u => (∃ s, p = .csi s ∧ CsiInv acts seps s) ∧ u = 0

/-- A terminal the scan's state tracks. -/
abbrev RepTracks (scan : RepScan) (v : Vt) : Prop := RepAt scan v.pstate v.u8need

/-- A terminal inside a string, an OSC payload or another, with no character pending. -/
abbrev StrAt (v : Vt) : Prop :=
  ((∃ acc e, v.pstate = .osc acc e) ∨ ∃ e, v.pstate = .str e) ∧ v.u8need = 0

/-- A collector closes as ignored when it is ignored, -/
theorem close_ignore {s : CsiState} (h : s.ignore = true) : s.close.ignore = true := by
  unfold CsiState.close
  split
  · split
    · rfl
    · exact h
  · split
    · exact h
    · unfold csiPush
      split
      · rfl
      · exact h

/-- …and when it holds 16 parameters, the most a dispatch reads. -/
theorem close_full {s : CsiState} (h : 16 ≤ s.params.size) : s.close.ignore = true := by
  unfold CsiState.close
  split
  · rfl
  · split
    · next hl =>
        have hn := congrArg List.length hl
        simp only [Array.length_toList, List.length_nil] at hn
        omega
    · unfold csiPush
      rw [ite_eq_left (show s.params.size ≥ 16 from h)]

/-- **A REP the scan passes does nothing**: its collector has a private marker, which REP does not
take, or is ignored, or holds more than 16 parameters, and so is ignored too. -/
theorem csi_rep_inert {acts : Bool} {seps : Nat} {s : CsiState} (h : CsiInv acts seps s)
    (hf : (acts && decide (seps < 16)) = false) (hi : s.inter = 0) :
    (s.close.ignore || !s.close.takes 0x62) = true := by
  cases acts with
  | false =>
    rcases h.1 rfl with hp | hn | hg
    · have ht : s.close.takes 0x62 = false := by simp [CsiState.takes, close_priv, hp]
      simp [ht]
    · exact absurd hi hn
    · simp [close_ignore hg]
  | true =>
    have hs : ¬seps < 16 := by simpa using hf
    cases hg : s.ignore with
    | true => simp [close_ignore hg]
    | false =>
      have hn : 16 ≤ s.params.size := by
        rw [h.2 hg]
        omega
      simp [close_full hn]

/-- A separator adds a parameter, or ignores a collector that holds 16. -/
theorem inv_push {acts : Bool} {seps : Nat} {s : CsiState} (h : CsiInv acts seps s) (sub : Bool) :
    CsiInv acts (seps + 1) (csiPush s sub) := by
  unfold csiPush
  split
  · exact ⟨fun _ => .inr (.inr rfl), fun hi => by cases hi⟩
  · refine ⟨h.1, fun hi => ?_⟩
    show (s.params.push _).size = seps + 1
    rw [Array.size_push, h.2 hi]

/-- A private marker leaves the collector marked, or ignored, -/
theorem inv_mark {acts : Bool} {seps : Nat} {s : CsiState} {b : UInt8} (h : CsiInv acts seps s)
    (hb : 60 ≤ b.toNat) : CsiInv false seps (s.mark b) := by
  unfold CsiState.mark
  split
  · refine ⟨fun _ => .inl ?_, h.2⟩
    show b ≠ 0
    rintro rfl
    simp at hb
  · exact ⟨fun _ => .inr (.inr rfl), fun hi => by cases hi⟩

/-- …and an intermediate byte leaves it with one. -/
theorem inv_withInter {acts : Bool} {seps : Nat} {s : CsiState} {b : UInt8} (h : CsiInv acts seps s)
    (hb : 32 ≤ b.toNat) : CsiInv false seps (s.withInter b) := by
  refine ⟨fun _ => .inr (.inl ?_), h.2⟩
  show (if s.inter == 0 then b else 0xFF) ≠ 0
  split
  · rintro rfl
    simp at hb
  · decide

/-! ## A byte in each of the scan's states

Each byte the scan reads either clears REP's character, leaving the same terminal whatever
character it held, or leaves a state the scan's next tracks, or opens a string. -/

/-- From ground, ESC opens an escape sequence, with no character pending. -/
theorem ground_esc {v : Vt} (hg : v.pstate = .ground) : RepTracks .esc (v.step 0x1B) := by
  refine ⟨?_, uz_step_esc v⟩
  rw [step_of_ground 0x1B hg]
  show ((v.abortUtf8 0x1B).stepGround 0x1B).pstate = .esc
  unfold Vt.stepGround
  rw [ite_eq_left (by decide)]

/-- From ground, a printable ASCII byte is the character REP repeats next. -/
theorem ground_print_last {v : Vt} {b : UInt8} (hg : v.pstate = .ground) (h1 : 0x20 ≤ b.toNat)
    (h2 : b.toNat < 0x7F) : (v.step b).last = some (Char.ofNat b.toNat) := by
  rw [step_of_ground b hg, prints_of_toNat ((ps_abortUtf8 v b).trans hg) (.inl ⟨h1, h2⟩),
    settle_true]
  have hs : (v.abortUtf8 b).stepGround b = (v.abortUtf8 b).acceptChar b.toNat := by
    simp only [Vt.stepGround, beq_iff_eq, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt,
      UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  have hc : (Char.ofNat b.toNat).toNat = b.toNat := by
    unfold Char.ofNat
    split
    · rfl
    · next hv => exact absurd (Or.inl (by omega)) hv
  rw [hs]
  generalize Char.ofNat b.toNat = c at hc ⊢
  rw [← hc, acceptChar_toNat]
  exact Conform.print_last _ c (by omega) (by omega)

/-- From ground, a byte but ESC keeps the parser in ground. -/
theorem ground_stay {v : Vt} {b : UInt8} (hg : v.pstate = .ground) (he : ¬b.toNat = 27) :
    RepTracks .ground (v.step b) := by
  rw [step_of_ground b hg]
  exact (ps_stepGround _ b (ne_of_toNat 0x1B he)).trans ((ps_abortUtf8 v b).trans hg)

/-- **From ground, a byte below 0x80 but ESC, a character, a control or DEL, leaves the same
terminal whatever character REP held**: a character is the one it repeats next, and a control or
DEL leaves none. -/
theorem ground_low {v : Vt} {b : UInt8} (hg : v.pstate = .ground) (hb : b.toNat < 128)
    (he : ¬b.toNat = 27) : v.step b = (unrep v).step b := by
  have hr : RepInert v b := fun _ e => nomatch hg.symm.trans e
  by_cases hp : 0x20 ≤ b.toNat ∧ b.toNat < 0x7F
  · exact
      eq_of_unrep (unrep_step v b hr)
        ((ground_print_last hg hp.1 hp.2).trans
          (ground_print_last (v := unrep v) hg hp.1 hp.2).symm)
  have hc : b < 0x20 ∨ b = 0x7F := by
    rcases Nat.lt_or_ge b.toNat 0x20 with h | h
    · exact .inl (UInt8.lt_iff_toNat_lt.mpr h)
    · exact .inr (eq_of_toNat 0x7F (show b.toNat = 127 by omega))
  refine forgets_none hr (prints_ctl _ hc) (ground_stay hg he) ?_
  rw [step_of_ground b hg]
  exact uz_stepGround b (ascii_lt_c0 (UInt8.lt_iff_toNat_lt.mpr hb)) (uz_abort hb)

/-- After ESC, an intermediate byte is held, -/
theorem stepEsc_inter (v : Vt) {b : UInt8} (h1 : 32 ≤ b.toNat) (h2 : b.toNat ≤ 47) :
    (v.stepEsc b).pstate = .escInter b := by
  have e : (decide (b ≥ 32) && decide (b ≤ 47)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat]
    omega
  unfold Vt.stepEsc
  split
  all_goals
    first
    | ( exfalso
        subst_vars
        revert h1 h2
        decide)
    | rw [ite_eq_left e]

/-- …and a byte below `SP` or from DEL, other than the ones it names, is ignored. -/
theorem stepEsc_stay (v : Vt) {b : UInt8} (hb : b.toNat < 32 ∨ 127 ≤ b.toNat) :
    v.stepEsc b = v := by
  have e1 : ¬(decide (b ≥ 32) && decide (b ≤ 47)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat]
    omega
  have e2 : ¬(decide (b ≥ 48) && decide (b ≤ 126)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat]
    omega
  unfold Vt.stepEsc
  split
  all_goals
    first
    | rfl
    | ( exfalso
        subst_vars
        revert hb
        decide)
    | rw [ite_eq_right e1, ite_eq_right e2]

/-- After ESC, `[` opens a control sequence, with an empty collector. -/
theorem esc_csi {v : Vt} (hg : v.pstate = .esc) (hu : v.u8need = 0) :
    RepTracks (.csi true 0) (v.step 0x5B) := by
  rw [step_of_esc_quiet 0x5B hg hu]
  exact ⟨⟨{}, rfl, fun h => absurd h (by decide), fun _ => rfl⟩, hu⟩

/-- After ESC, a string's introducer opens it. -/
theorem esc_str {v : Vt} {b : UInt8} (hg : v.pstate = .esc) (hu : v.u8need = 0)
    (hb : b.toNat = 93 ∨ b.toNat = 80 ∨ b.toNat = 88 ∨ b.toNat = 94 ∨ b.toNat = 95) :
    StrAt (v.step b) := by
  rw [step_of_esc_quiet b hg hu]
  rcases hb with h | h | h | h | h
  · obtain rfl : b = 0x5D := eq_of_toNat 0x5D h
    exact ⟨.inl ⟨#[], false, rfl⟩, hu⟩
  · obtain rfl : b = 0x50 := eq_of_toNat 0x50 h
    exact ⟨.inr ⟨false, rfl⟩, hu⟩
  · obtain rfl : b = 0x58 := eq_of_toNat 0x58 h
    exact ⟨.inr ⟨false, rfl⟩, hu⟩
  · obtain rfl : b = 0x5E := eq_of_toNat 0x5E h
    exact ⟨.inr ⟨false, rfl⟩, hu⟩
  · obtain rfl : b = 0x5F := eq_of_toNat 0x5F h
    exact ⟨.inr ⟨false, rfl⟩, hu⟩

/-- After ESC, an intermediate byte keeps the sequence open. -/
theorem esc_inter {v : Vt} {b : UInt8} (hg : v.pstate = .esc) (hu : v.u8need = 0)
    (h1 : 32 ≤ b.toNat) (h2 : b.toNat ≤ 47) : RepTracks .inter (v.step b) := by
  rw [step_of_esc_quiet b hg hu]
  exact ⟨⟨b, stepEsc_inter v h1 h2⟩, uz_stepEsc b hu⟩

/-- After ESC, a final byte that opens nothing ends the sequence, back in ground, -/
theorem esc_final {v : Vt} {b : UInt8} (hg : v.pstate = .esc) (hu : v.u8need = 0)
    (h1 : 48 ≤ b.toNat) (h2 : b.toNat ≤ 126) (hk : ¬b.toNat = 91)
    (hs : ¬(b.toNat = 93 ∨ b.toNat = 80 ∨ b.toNat = 88 ∨ b.toNat = 94 ∨ b.toNat = 95)) :
    v.step b = (unrep v).step b := by
  refine forgets_off (fun _ e => nomatch hg.symm.trans e) (fun e => nomatch hg.symm.trans e) hu ?_
  rw [step_of_esc_quiet b hg hu]
  by_cases hc : b = 0x63
  · subst hc
    rfl
  simp only [not_or] at hs
  exact
    (Conform.esc_rest v b hu (UInt8.le_iff_toNat_le.mpr h1) (UInt8.le_iff_toNat_le.mpr h2)
        (ne_of_toNat 0x50 hs.2.1) (ne_of_toNat 0x58 hs.2.2.1) (ne_of_toNat 0x5B hk)
        (ne_of_toNat 0x5D hs.1) (ne_of_toNat 0x5E hs.2.2.2.1) (ne_of_toNat 0x5F hs.2.2.2.2) hc).2.1

/-- …and any other byte, below `SP` or from DEL, is ignored. -/
theorem esc_stay {v : Vt} {b : UInt8} (hg : v.pstate = .esc) (hu : v.u8need = 0)
    (hb : b.toNat < 32 ∨ 127 ≤ b.toNat) : RepTracks .esc (v.step b) := by
  rw [step_of_esc_quiet b hg hu, stepEsc_stay v hb]
  exact ⟨hg, hu⟩

/-- After an intermediate byte, a final byte ends the sequence, back in ground, -/
theorem inter_final {v : Vt} {i b : UInt8} (hg : v.pstate = .escInter i) (hu : v.u8need = 0)
    (h1 : 48 ≤ b.toNat) (h2 : b.toNat ≤ 126) : v.step b = (unrep v).step b :=
  forgets_off (fun _ e => nomatch hg.symm.trans e) (fun e => nomatch hg.symm.trans e) hu
    (esc_inter_finish b hg (UInt8.le_iff_toNat_le.mpr h1) (UInt8.le_iff_toNat_le.mpr h2))

/-- …ESC opens another, -/
theorem inter_esc {v : Vt} {i : UInt8} (hg : v.pstate = .escInter i) (hu : v.u8need = 0) :
    RepTracks .esc (v.step 0x1B) := by
  rw [step_of_escInter_quiet 0x1B hg hu]
  exact ⟨rfl, hu⟩

/-- …and any other byte keeps it open. -/
theorem inter_stay {v : Vt} {i b : UInt8} (hg : v.pstate = .escInter i) (hu : v.u8need = 0)
    (hf : ¬(48 ≤ b.toNat ∧ b.toNat ≤ 126)) (he : ¬b.toNat = 27) : RepTracks .inter (v.step b) := by
  refine ⟨?_, uz_step_off (fun e => nomatch hg.symm.trans e) hu⟩
  rw [step_of_escInter_quiet b hg hu]
  show ∃ j, (v.stepEscInter i b).pstate = .escInter j
  unfold Vt.stepEscInter
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le, beq_iff_eq,
    ← UInt8.toNat_inj, UInt8.reduceToNat]
  rw [ite_eq_right hf, ite_eq_right he]
  split
  · exact ⟨0, rfl⟩
  · exact ⟨i, rfl⟩

/-- In a control sequence, REP's final byte, when the scan passes it, ends the sequence with a
dispatch that does nothing, back in ground, -/
theorem csi_rep {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} (hg : v.pstate = .csi s)
    (hu : v.u8need = 0) (h : CsiInv acts seps s) (hf : (acts && decide (seps < 16)) = false) :
    v.step 0x62 = (unrep v).step 0x62 := by
  refine
    forgets_off (fun _ hs _ hi => ?_) (fun e => nomatch hg.symm.trans e) hu
      (csi_final_step 0x62 hg (by decide) (by decide))
  cases hg.symm.trans hs
  exact csi_rep_inert h hf hi

/-- …and so does any other final byte, -/
theorem csi_final {v : Vt} {s : CsiState} {b : UInt8} (hg : v.pstate = .csi s) (hu : v.u8need = 0)
    (h1 : 64 ≤ b.toNat) (h2 : b.toNat ≤ 126) (hb : ¬b.toNat = 98) : v.step b = (unrep v).step b :=
  forgets_off (fun _ _ e => absurd e (ne_of_toNat 0x62 hb)) (fun e => nomatch hg.symm.trans e) hu
    (csi_final_step b hg (UInt8.le_iff_toNat_le.mpr h1) (UInt8.le_iff_toNat_le.mpr h2))

/-- …and a byte from 0x80, which ends it without a dispatch. -/
theorem csi_high {v : Vt} {s : CsiState} {b : UInt8} (hg : v.pstate = .csi s) (hu : v.u8need = 0)
    (hb : 128 ≤ b.toNat) : v.step b = (unrep v).step b := by
  refine
    forgets_off (fun _ _ e => absurd e (ne_of_toNat 0x62 (show b.toNat ≠ 98 by omega)))
      (fun e => nomatch hg.symm.trans e) hu ?_
  rw [step_of_csi_quiet b hg hu]
  show (v.stepCsi s b).pstate = .ground
  simp only [Vt.stepCsi, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
    UInt8.lt_iff_toNat_lt, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- In a control sequence, a digit is collected, -/
theorem csi_digit {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s) (h1 : 48 ≤ b.toNat)
    (h2 : b.toNat ≤ 57) : RepTracks (.csi acts seps) (v.step b) := by
  refine
    ⟨⟨{ s with
          cur := min (s.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true },
        ?_, h⟩,
      uz_step_off (fun e => nomatch hg.symm.trans e) hu⟩
  rw [step_of_csi_quiet b hg hu]
  show (v.stepCsi s b).pstate = _
  simp only [Vt.stepCsi, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
    UInt8.reduceToNat]
  rw [ite_eq_left (by omega)]

/-- …a separator closes a parameter, -/
theorem csi_sep {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hb : b.toNat = 58 ∨ b.toNat = 59) : RepTracks (.csi acts (seps + 1)) (v.step b) := by
  have hn : v.pstate ≠ .ground := fun e => nomatch hg.symm.trans e
  rcases hb with hb | hb
  · obtain rfl : b = 0x3A := eq_of_toNat 0x3A hb
    refine ⟨⟨csiPush s true, ?_, inv_push h true⟩, uz_step_off hn hu⟩
    rw [step_of_csi_quiet _ hg hu]
    rfl
  · obtain rfl : b = 0x3B := eq_of_toNat 0x3B hb
    refine ⟨⟨csiPush s false, ?_, inv_push h false⟩, uz_step_off hn hu⟩
    rw [step_of_csi_quiet _ hg hu]
    rfl

/-- …a private marker or an intermediate byte marks the collector, -/
theorem csi_mark {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hb : 60 ≤ b.toNat ∧ b.toNat ≤ 63 ∨ 32 ≤ b.toNat ∧ b.toNat ≤ 47) :
    RepTracks (.csi false seps) (v.step b) := by
  have hn : v.pstate ≠ .ground := fun e => nomatch hg.symm.trans e
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨s.mark b, ?_, inv_mark h h1⟩, uz_step_off hn hu⟩
    rw [step_of_csi_quiet b hg hu]
    show (v.stepCsi s b).pstate = _
    simp only [Vt.stepCsi, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · refine ⟨⟨s.withInter b, ?_, inv_withInter h h1⟩, uz_step_off hn hu⟩
    rw [step_of_csi_quiet b hg hu]
    show (v.stepCsi s b).pstate = _
    simp only [Vt.stepCsi, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]

/-- …ESC opens an escape sequence, -/
theorem csi_esc {v : Vt} {s : CsiState} (hg : v.pstate = .csi s) (hu : v.u8need = 0) :
    RepTracks .esc (v.step 0x1B) := by
  rw [step_of_csi_quiet _ hg hu]
  exact ⟨rfl, hu⟩

/-- …and a C0 control is executed and DEL ignored, the sequence still open. -/
theorem csi_ctl {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hb : b.toNat < 32 ∧ ¬b.toNat = 27 ∨ b.toNat = 127) :
    RepTracks (.csi acts seps) (v.step b) := by
  refine ⟨⟨s, ?_, h⟩, uz_step_off (fun e => nomatch hg.symm.trans e) hu⟩
  rw [step_of_csi_quiet b hg hu]
  show (v.stepCsi s b).pstate = .csi s
  rcases hb with ⟨hl, he⟩ | hd
  · simp only [Vt.stepCsi, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.lt_iff_toNat_lt, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact (ps_ctl v b).trans hg
  · obtain rfl : b = 0x7F := eq_of_toNat 0x7F hd
    exact hg

/-! ## Strings

Inside a string no byte reads REP's character, and the byte that ends it clears it. -/

/-- Inside a string, no byte reads REP's character… -/
theorem StrAt.inert {v : Vt} (hs : StrAt v) (b : UInt8) : RepInert v b := fun _ e => by
  rcases hs.1 with ⟨_, _, ho⟩ | ⟨_, ho⟩ <;> exact nomatch ho.symm.trans e

/-- …and the parser is not in ground. -/
theorem StrAt.off {v : Vt} (hs : StrAt v) : v.pstate ≠ .ground := fun e => by
  rcases hs.1 with ⟨_, _, ho⟩ | ⟨_, ho⟩ <;> exact nomatch ho.symm.trans e

/-- A byte inside an OSC payload ends it, back in ground, or keeps the parser inside one, -/
theorem ps_stepOsc (v : Vt) (acc : Array UInt8) (e : Bool) (b : UInt8) :
    (v.stepOsc acc e b).pstate = .ground ∨
      ∃ acc' e', (v.stepOsc acc e b).pstate = .osc acc' e' := by
  unfold Vt.stepOsc
  repeat' split
  all_goals
    first
    | exact .inl (ps_oscFinish _ _)
    | exact .inr ⟨_, _, rfl⟩

/-- …as a byte inside another string does. -/
theorem ps_stepStr (v : Vt) (e : Bool) (b : UInt8) :
    (v.stepStr e b).pstate = .ground ∨ ∃ e', (v.stepStr e b).pstate = .str e' := by
  unfold Vt.stepStr
  repeat' split
  all_goals
    first
    | exact .inl rfl
    | exact .inr ⟨_, rfl⟩

/-- Inside a string, a byte ends it, back in ground, or keeps the terminal inside one. -/
theorem str_next {v : Vt} (b : UInt8) (hs : StrAt v) :
    (v.step b).pstate = .ground ∨ StrAt (v.step b) := by
  obtain ⟨hk, hu⟩ := hs
  rcases hk with ⟨acc, e, ho⟩ | ⟨e, ho⟩
  · rw [step_of_osc_quiet b ho hu]
    rcases ps_stepOsc v acc e b with hg | ⟨acc', e', ho'⟩
    · exact .inl hg
    · exact .inr ⟨.inl ⟨acc', e', ho'⟩, (un_stepOsc v acc e b).trans hu⟩
  · rw [step_of_str b ho, abortUtf8_of_uz b hu]
    rcases ps_stepStr v e b with hg | ⟨e', ho'⟩
    · exact .inl hg
    · exact .inr ⟨.inr ⟨e', ho'⟩, (un_stepStr v e b).trans hu⟩

/-- The byte that ends a string leaves the same terminal whatever character REP held. -/
theorem str_forgets {v : Vt} {b : UInt8} (hs : StrAt v) (hg : (v.step b).pstate = .ground) :
    v.step b = (unrep v).step b := forgets_off (hs.inert b) hs.off hs.2 hg

/-- **Two terminals equal but in REP's character, inside a string, end equal but in it**, or equal
once the string ends. -/
theorem string_feed :
    ∀ (bytes : List UInt8) (x y : Vt),
      StrAt x → unrep x = unrep y → unrep (x.feed bytes) = unrep (y.feed bytes)
  | [], _, _, _, h => h
  | b :: bs, x, y, hs, h => by
    rw [feed_cons, feed_cons]
    have hs' : StrAt y := by
      obtain ⟨hk, hu⟩ := hs
      refine ⟨?_, (uz_of_unrep h).symm.trans hu⟩
      rw [← ps_of_unrep h]
      exact hk
    have hc : unrep (x.step b) = unrep (y.step b) := step_congr h b (hs.inert b)
    rcases str_next b hs with hg | hk
    · rw [str_forgets hs hg, str_forgets hs' ((ps_of_unrep hc).symm.trans hg), h]
    · exact string_feed bs _ _ hk hc

/-! ## Output -/

/-- **Two terminals equal but in REP's character stay equal but in it under output in which the
scan, from a state that tracks them, finds no REP**, and are equal once a byte clears it. -/
theorem feed_unrep :
    ∀ (bytes : List UInt8) (scan : RepScan) (x y : Vt),
      RepTracks scan x →
        unrep x = unrep y → scan.finds bytes = false → unrep (x.feed bytes) = unrep (y.feed bytes)
  | [], _, _, _, _, h, _ => h
  | b :: bs, scan, x, y, ht, h, hf => by
    have hp := ps_of_unrep h
    have hq := uz_of_unrep h
    rw [feed_cons, feed_cons]
    -- the byte clears REP's character from both, which then agree
    have sync :
      x.step b = (unrep x).step b →
        y.step b = (unrep y).step b → unrep ((x.step b).feed bs) = unrep ((y.step b).feed bs) :=
      fun ex ey => by rw [ex, ey, h]
    -- the byte reads no character REP holds and keeps the scan going, and both step alike
    have go :
      ∀ scan',
        RepTracks scan' (x.step b) →
          scan'.finds bs = false →
          RepInert x b → unrep ((x.step b).feed bs) = unrep ((y.step b).feed bs) :=
      fun scan' ht' hf' hr => feed_unrep bs scan' _ _ ht' (step_congr h b hr) hf'
    cases scan with
    | ground =>
      have hg : x.pstate = .ground := ht
      have hr : RepInert x b := fun _ e => nomatch hg.symm.trans e
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at hf
      split at hf
      next he =>
        obtain rfl : b = 0x1B := eq_of_toNat 0x1B he
        exact go .esc (ground_esc hg) hf hr
      next he =>
        split at hf
        next hl => exact sync (ground_low hg hl he) (ground_low (hp.symm.trans hg) hl he)
        next => exact go .ground (ground_stay hg he) hf hr
    | esc =>
      obtain ⟨hg, hu⟩ := ht
      have hr : RepInert x b := fun _ e => nomatch hg.symm.trans e
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at hf
      split at hf
      next hb =>
        obtain rfl : b = 0x5B := eq_of_toNat 0x5B hb
        exact go (.csi true 0) (esc_csi hg hu) hf hr
      next hb =>
        split at hf
        next hs => exact string_feed bs _ _ (esc_str hg hu hs) (step_congr h b hr)
        next hs =>
          split at hf
          next hi => exact go .inter (esc_inter hg hu hi.1 hi.2) hf hr
          next hi =>
            split at hf
            next hfin =>
              exact
                sync (esc_final hg hu hfin.1 hfin.2 hb hs)
                  (esc_final (hp.symm.trans hg) (hq.symm.trans hu) hfin.1 hfin.2 hb hs)
            next hfin => exact go .esc (esc_stay hg hu (by omega)) hf hr
    | inter =>
      obtain ⟨⟨i, hg⟩, hu⟩ := ht
      have hr : RepInert x b := fun _ e => nomatch hg.symm.trans e
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at hf
      split at hf
      next hfin =>
        exact
          sync (inter_final hg hu hfin.1 hfin.2)
            (inter_final (hp.symm.trans hg) (hq.symm.trans hu) hfin.1 hfin.2)
      next hfin =>
        split at hf
        next he =>
          obtain rfl : b = 0x1B := eq_of_toNat 0x1B he
          exact go .esc (inter_esc hg hu) hf hr
        next he => exact go .inter (inter_stay hg hu hfin he) hf hr
    | csi acts seps =>
      obtain ⟨⟨s, hg, hinv⟩, hu⟩ := ht
      have hg' : y.pstate = .csi s := hp.symm.trans hg
      have hu' : y.u8need = 0 := hq.symm.trans hu
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at hf
      split at hf
      next hb =>
        obtain rfl : b = 0x62 := eq_of_toNat 0x62 hb
        exact sync (csi_rep hg hu hinv hf) (csi_rep hg' hu' hinv hf)
      next hb =>
        have hr : RepInert x b := fun _ _ e => absurd e (ne_of_toNat 0x62 hb)
        split at hf
        next hfin =>
          exact sync (csi_final hg hu hfin.1 hfin.2 hb) (csi_final hg' hu' hfin.1 hfin.2 hb)
        next hfin =>
          split at hf
          next hd => exact go _ (csi_digit hg hu hinv hd.1 hd.2) hf hr
          next hd =>
            split at hf
            next hsep => exact go _ (csi_sep hg hu hinv hsep) hf hr
            next hsep =>
              split at hf
              next hm => exact go _ (csi_mark hg hu hinv hm) hf hr
              next hm =>
                split at hf
                next he =>
                  obtain rfl : b = 0x1B := eq_of_toNat 0x1B he
                  exact go .esc (csi_esc hg hu) hf hr
                next he =>
                  split at hf
                  next hh => exact sync (csi_high hg hu hh) (csi_high hg' hu' hh)
                  next hh => exact go _ (csi_ctl hg hu hinv (by omega)) hf hr

end Terminal.Vt
