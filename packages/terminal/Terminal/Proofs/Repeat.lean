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
to it but at a byte read as the final byte of a REP whose dispatch acts (`unrep_step`).

Two terminals that differ only in that character therefore keep differing only in it under output
in which `RepScan.finds` no REP, until a byte clears it from both, after which they are equal
(`feed_unrep`): the scan's state tracks the parser's (`RepTracks`), with what it knows of a control
sequence's collector (`CsiInv`), a REP it passes is one whose dispatch does nothing
(`csi_rep_inert`), each byte at which it stops clears the character, as a character, a control,
the end of a sequence or a string, or a cancel does, and a C1 byte held within a sequence meets the
byte after it as `RepScan.held` reads it (`held_in`, `held_out`). -/

namespace Terminal.Vt

open Terminal.Render

/-- DEC Special Graphics draws a regional indicator for itself, and none for any other character. -/
theorem Ref.regional_decGraphic (c : Char) : Ref.regional (Ref.decGraphic c) = Ref.regional c := by
  unfold Ref.decGraphic
  split <;> rfl

/-- DEC Special Graphics draws a regional indicator as itself. -/
theorem Ref.decGraphic_regional {c : Char} (h : Ref.regional c = true) : Ref.decGraphic c = c := by
  unfold Ref.decGraphic
  split
  all_goals
    first
    | rfl
    | exact absurd h (by decide)

/-- No regional indicator is a format character (`Ref.formatting`). -/
theorem Ref.formatting_regional {c : Char} (h : Ref.regional c = true) :
    Ref.inRanges Ref.formatting c.toNat = false := by
  have hk : ∀ k < 26, Ref.inRanges Ref.formatting (0x1F1E6 + k) = false := by decide
  unfold Ref.regional at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e := hk (c.toNat - 0x1F1E6) (by omega)
  rwa [show 0x1F1E6 + (c.toNat - 0x1F1E6) = c.toNat by omega] at e

/-- A character REP may repeat (`Vt.repeatable`), typed on a screen of the reference
(`Ref.Screen.type`), is placed as a glyph of its columns unless it is a regional indicator: it
takes a column in either character set, so that it joins the glyph before it only by the flag
rule, and no mark, jamo or modifier REP may repeat joins one. -/
theorem Ref.Screen.type_repeatable (s : Ref.Screen) (c : Char) (hc : Vt.repeatable c = true)
    (hr : Ref.regional c = false) :
    s.type c =
      {
        s.place
          { base := if (s.so && s.g1) || (!s.so && s.g0) then Ref.decGraphic c else c,
            width := Ref.width (if (s.so && s.g1) || (!s.so && s.g0) then Ref.decGraphic c else c),
            pen := s.pen } with
        last := some c } := by
  have hw : Ref.width c ≠ 0 ∧ Ref.width (Ref.decGraphic c) ≠ 0 := by
    unfold Vt.repeatable charWidth at hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact ⟨hc.1.2, hc.2⟩
  have hd : Ref.regional (Ref.decGraphic c) = false := (Ref.regional_decGraphic c).trans hr
  unfold Ref.Screen.type
  dsimp only
  refine ite_eq_right ?_
  intro h
  by_cases hs : ((s.so && s.g1) || (!s.so && s.g0)) = true
  · simp only [hs, ite_true] at h
    rcases h with h | ⟨h, -⟩
    · exact hw.2 h
    · rw [hd] at h
      exact absurd h (by decide)
  · simp only [hs, ite_false, Bool.false_eq_true] at h
    rcases h with h | ⟨h, -⟩
    · exact hw.1 h
    · rw [hr] at h
      exact absurd h (by decide)

/-- A terminal without REP's character. -/
abbrev unrep (v : Vt) : Vt := { v with last := none }

/-- `f` is blind to REP's character: what it leaves but that character does not depend on it. -/
abbrev Blind (f : Vt → Vt) : Prop := ∀ v, unrep (f v) = unrep (f (unrep v))

theorem Blind.comp {f g : Vt → Vt} (hf : Blind f) (hg : Blind g) : Blind (fun v => g (f v)) := by
  intro v
  show unrep (g (f v)) = unrep (g (f (unrep v)))
  rw [hg (f v), hf v, ← hg (f (unrep v))]

theorem Blind.ite {c : Prop} [Decidable c] {f g : Vt → Vt} (hf : c → Blind f) (hg : ¬c → Blind g) :
    Blind (fun v => if c then f v else g v) := by
  intro v
  show unrep (if c then f v else g v) = unrep (if c then f (unrep v) else g (unrep v))
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact hf hc v
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact hg hc v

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

theorem blind_scrollUpPush (t b : Nat) (a : Bool) (e : End) : Blind (·.scrollUpPush t b a e) :=
  fun _ => rfl

theorem blind_scrollUpIn (t b : Nat) (a : Bool) : Blind (·.scrollUpIn t b a) := fun _ => rfl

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

theorem blind_backspace : Blind Vt.backspace := fun _ => rfl

theorem blind_setEnd (y : Nat) (e : End) : Blind (·.setEnd y e) := fun _ => rfl

theorem blind_wrapEnding (e : End) : Blind (·.wrapEnding e) := by
  intro v
  unfold Vt.wrapEnding
  dsimp only
  split
  · split
    · exact (blind_carriageReturn.comp blind_lineFeed).comp (blind_setEnd (v.bot - 1) e) v
    · exact blind_carriageReturn.comp (blind_scrollUpPush v.top v.bot true e) v
  · split
    · exact (blind_carriageReturn.comp blind_lineFeed).comp (blind_setEnd v.cursor.y e) v
    · exact blind_carriageReturn.comp blind_lineFeed v

theorem blind_printWrap : Blind Vt.printWrap := by
  intro v
  unfold Vt.printWrap
  split
  · split
    · exact blind_wrapEnding .soft v
    · rfl
  · rfl

theorem blind_printWideWrap (w : Nat) : Blind (·.printWideWrap w) := by
  intro v
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact
      ((((blind_putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).comp
                  (blind_mendRow v.cursor.x v.cursor.y)).comp
              (show Blind (·.unpadAbove v.cursor.y) from fun _ => rfl)).comp
          (blind_wrapEnding .padded))
        v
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

theorem blind_unpadAboveCursor : Blind (fun v => v.unpadAbove v.cursor.y) := fun _ => rfl

/-- The cells a mark reads, and how their row ends, are read through `getCell` and `rowEnd`,
unfolded so the two sides' tests match. -/
theorem blind_printMark (ch : Char) : Blind (·.printMark ch) := by
  intro v
  unfold Vt.printMark
  dsimp only
  rw [show (unrep v).markCol = v.markCol from rfl]
  unfold Vt.getCell Vt.getRow Vt.rowEnd
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_wrapEarly (p : Pen) : Blind (·.wrapEarly p) := fun v =>
  ((((blind_putCell v.cursor.x v.cursor.y (Cell.erased p)).comp
              (blind_mendRow v.cursor.x v.cursor.y)).comp
          (show Blind (·.unpadAbove v.cursor.y) from fun _ => rfl)).comp
      (blind_wrapEnding .padded))
    v

theorem blind_layWide (g : Cell) : Blind (·.layWide g) := by
  intro v
  unfold Vt.layWide Vt.rowEnd
  dsimp only
  repeat' split
  all_goals rfl

theorem blind_printWiden (c : Char) : Blind (·.printWiden c) := by
  intro v
  unfold Vt.printWiden
  dsimp only
  rw [show (unrep v).markCol = v.markCol from rfl]
  split
  · exact
      blind_layWide _
        { v with
          cursor :=
            { v.cursor with
              x := v.markCol, pending := false, armed := false } }
  · split
    · exact
        ((blind_wrapEarly _).comp (blind_layWide _))
          { v with
            cursor :=
              { v.cursor with
                x := v.markCol, pending := false, armed := false } }
    · rfl

theorem blind_print (ch : Char) : Blind (·.print ch) := by
  intro v
  unfold Vt.print
  dsimp only
  rw [show (unrep v).joinsFlag = v.joinsFlag from rfl, show (unrep v).widens = v.widens from rfl]
  unfold Vt.printChar
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact blind_printMark _ v
      | exact (blind_printMark _).set_last _ v
      | exact blind_printWiden _ v
      | exact (blind_printWiden _).set_last _ v
      |
        exact
          ((((((blind_printWrap.comp (blind_printWideWrap _)).comp (blind_printShift _)).comp
                          (blind_printPut _ _)).comp
                      (blind_printAdvance _)).comp
                  blind_unpadAboveCursor).set_last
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
  · exact Blind.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _ v
  · rfl
  · rfl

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

theorem blind_toAlt : Blind Vt.toAlt := by
  intro v
  unfold Vt.toAlt
  dsimp only
  split <;> exact rfl

theorem blind_toMain : Blind Vt.toMain := by
  intro v
  unfold Vt.toMain
  dsimp only
  split <;> exact rfl

theorem blind_cleared : Blind Vt.cleared := fun _ => rfl

theorem blind_enterAlt : Blind Vt.enterAlt := (blind_saveCursor.comp blind_toAlt).comp blind_cleared

theorem blind_leaveAltClear : Blind Vt.leaveAltClear := by
  intro v
  unfold Vt.leaveAltClear
  dsimp only
  split
  · exact (blind_cleared.comp blind_toMain) v
  · exact blind_toMain v

theorem blind_leaveAlt : Blind Vt.leaveAlt := blind_toMain.comp blind_restoreCursor

theorem blind_setMode (priv : Bool) (n : Nat) (on : Bool) : Blind (·.setMode priv n on) := by
  intro v
  unfold Vt.setMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_toAlt v
      | exact blind_toMain v
      | exact blind_enterAlt v
      | exact blind_leaveAltClear v
      | exact blind_leaveAlt v
      | exact blind_saveCursor v
      | exact blind_restoreCursor v
      | exact blind_moveTo 0 0 _

theorem blind_setModes (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    Blind (·.setModes priv ps on) :=
  Blind.foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on) (fun _ => blind_setMode _ _ _)
    ps

theorem blind_saveMode (n : Nat) : Blind (·.saveMode n) := fun _ => rfl

theorem blind_restoreMode (n : Nat) : Blind (·.restoreMode n) := by
  intro v
  unfold Vt.restoreMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_setMode _ _ _ v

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
      | exact (blind_insertChars _).comp blind_clearPending v
      | exact (blind_deleteChars _).comp blind_clearPending v
      | exact (blind_eraseChars _).comp blind_clearPending v
      | exact (blind_eraseScreen _).comp blind_clearPending v
      | exact (blind_eraseLine _).comp blind_clearPending v
      | exact blind_setModes _ _ _ v
      | exact blind_applySgr _ v
      | exact blind_saveCursor v
      | exact blind_restoreCursor v
      |
        exact
          Blind.foldl (f := fun w (p : Nat × Bool) => w.restoreMode p.1)
            (fun _ => blind_restoreMode _) _ v
      |
        exact
          Blind.foldl (f := fun w (p : Nat × Bool) => w.saveMode p.1) (fun _ => blind_saveMode _) _
            v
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
      | exact blind_print _ v

theorem blind_cancel (b : UInt8) : Blind (·.cancel b) := fun v =>
  (blind_setPstate .ground).comp (blind_ctl b) v

theorem blind_high (p : PState) (b : UInt8) : Blind (·.high p b) := fun _ => rfl

theorem blind_acceptChar (n : Nat) : Blind (·.acceptChar n) := by
  intro v
  unfold Vt.acceptChar
  split
  · rfl
  · split <;> exact blind_print _ v

theorem blind_stepGround (b : UInt8) : Blind (·.stepGround b) := by
  intro v
  show unrep (v.stepGround b) = unrep ((unrep v).stepGround b)
  -- one test at a time: `split` simplifies both whole sides at each step, past `simp`'s budget
  unfold Vt.stepGround
  by_cases h1 : (b == 0x1B) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : b < 0x20
  · rw [ite_eq_left h2, ite_eq_left h2]; exact blind_ctl _ v
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (b == 0x7F) = true
  · rw [ite_eq_left h3, ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : b < 0x80
  · rw [ite_eq_left h4, ite_eq_left h4]; exact blind_acceptChar _ v
  rw [ite_eq_right h4, ite_eq_right h4]
  have h5' : ((unrep v).u8need != 0) = (v.u8need != 0) := rfl
  have h6' : ((unrep v).u8need == 1) = (v.u8need == 1) := rfl
  by_cases h5 : (v.u8need != 0) = true
  · rw [ite_eq_left h5, ite_eq_left (h5'.trans h5)]
    by_cases h6 : (v.u8need == 1) = true
    · rw [ite_eq_left h6, ite_eq_left (h6'.trans h6)]
      exact blind_acceptChar _ _
    · rw [ite_eq_right h6, ite_eq_right (fun h => h6 (h6'.symm.trans h))]
  rw [ite_eq_right h5, ite_eq_right (fun h => h5 (h5'.symm.trans h))]
  by_cases h7 : b < 0xC2
  · rw [ite_eq_left h7, ite_eq_left h7]; exact blind_print _ v
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : b < 0xE0
  · rw [ite_eq_left h8, ite_eq_left h8]
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : b < 0xF0
  · rw [ite_eq_left h9, ite_eq_left h9]
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : b < 0xF5
  · rw [ite_eq_left h10, ite_eq_left h10]
  rw [ite_eq_right h10, ite_eq_right h10]
  exact blind_print _ v

theorem blind_stepEsc (b : UInt8) : Blind (·.stepEsc b) := by
  intro v
  unfold Vt.stepEsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_cancel _ v
      | exact blind_high _ _ v
      | exact blind_ctl _ v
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
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_cancel _ v
      | exact blind_high _ _ v
      | exact blind_ctl _ v

theorem blind_csiInterEnd (s : CsiState) (final : UInt8) : Blind (·.csiInterEnd s final) := by
  intro v
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- A byte inside a control sequence is blind to REP's character unless it is read as REP's final
byte ending a sequence with no intermediate byte whose dispatch acts. -/
theorem blind_stepCsi (s : CsiState) (b : UInt8)
    (h : fold b = 0x62 → s.inter = 0 → (s.close.ignore || !s.close.takes 0x62) = true) :
    Blind (·.stepCsi s b) := by
  unfold Vt.stepCsi
  dsimp only
  refine
    Blind.ite (fun _ => blind_cancel _) fun _ => Blind.ite (fun _ => blind_high _ _) fun _ => ?_
  refine Blind.ite (fun _ _ => rfl) fun _ => Blind.ite (fun _ _ => rfl) fun _ => ?_
  refine Blind.ite (fun _ _ => rfl) fun _ => Blind.ite (fun _ _ => rfl) fun _ => ?_
  refine Blind.ite (fun _ _ => rfl) fun _ => ?_
  refine
    Blind.ite
      (fun _ =>
        Blind.ite (fun _ => blind_csiInterEnd _ _) fun hi =>
          blind_csiFinish _ _ fun hb => h hb (by simpa using hi))
      fun _ => ?_
  refine Blind.ite (fun _ _ => rfl) fun _ => Blind.ite (fun _ _ => rfl) fun _ => ?_
  exact Blind.ite (fun _ => blind_ctl _) fun _ _ => rfl

theorem blind_oscEscape (acc : Array UInt8) (b : UInt8) : Blind (·.oscEscape acc b) := by
  intro v
  unfold Vt.oscEscape
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_high _ _ v
      | exact blind_oscFinish _ v
      | exact blind_ctl _ v
      | exact (blind_setPstate _).comp (blind_stepEsc b) v

theorem blind_stepOsc (acc : Array UInt8) (e : Bool) (b : UInt8) : Blind (·.stepOsc acc e b) := by
  intro v
  unfold Vt.stepOsc
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_cancel _ v
      | exact blind_oscEscape _ _ v
      | exact blind_oscFinish _ v

theorem blind_strEscape (sos : Bool) (b : UInt8) : Blind (·.strEscape sos b) := by
  intro v
  unfold Vt.strEscape
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_high _ _ v
      | exact blind_ctl _ v
      | exact (blind_setPstate _).comp (blind_stepEsc b) v

theorem blind_stepStr (sos e : Bool) (b : UInt8) : Blind (·.stepStr sos e b) := by
  intro v
  unfold Vt.stepStr
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact blind_cancel _ v
      | exact blind_strEscape _ _ v
      | exact blind_ctl _ v

theorem blind_abortUtf8 (b : UInt8) : Blind (·.abortUtf8 b) := by
  intro v
  show unrep (v.abortUtf8 b) = unrep ((unrep v).abortUtf8 b)
  unfold Vt.abortUtf8
  by_cases hc : (v.u8need > 0 && !v.fits b) = true
  · rw [ite_eq_left hc,
      ite_eq_left (show ((unrep v).u8need > 0 && !(unrep v).fits b) = true from hc)]
    exact blind_print _ _
  · rw [ite_eq_right hc,
      ite_eq_right (show ¬((unrep v).u8need > 0 && !(unrep v).fits b) = true from hc)]

/-- A held C1 byte meets the next byte alike whatever character REP holds. -/
theorem resume_unrep (v : Vt) (b : UInt8) : (unrep v).resume b = unrep (v.resume b) := by
  by_cases hc : ∃ p, v.pstate = .c1 p
  · obtain ⟨p, hp⟩ := hc
    have e :
      ∀ w : Vt,
        w.pstate = .c1 p →
          w.resume b = { w with pstate := if 0x21 ≤ b && b ≤ 0x7F then p else .ground } := by
      intro w hw
      simp only [Vt.resume, hw]
    rw [e (unrep v) hp, e v hp]
  · have hc' : ∀ p, v.pstate ≠ .c1 p := fun p hp => hc ⟨p, hp⟩
    rw [resume_of_ps b hc', resume_of_ps (v := unrep v) b hc']

/-! ## A step

A step is blind to REP's character but at a byte read as the final byte of a REP that acts, and a
step that prints nothing and ends between sequences and characters clears it: from two terminals
equal but in it, such a step leaves the same terminal. -/

/-- Clearing REP's character after a step clears what the step's settling decided of it. -/
theorem unrep_settle (p : Bool) (w : Vt) : unrep (Vt.settle p w) = unrep w := rfl

/-- The byte `b` reads no character REP holds in `v`: unless `v`, once a C1 byte it holds meets
`b`, holds a control sequence with no intermediate byte whose dispatch of REP acts, `b` is not
read as REP's final byte. -/
abbrev RepInert (v : Vt) (b : UInt8) : Prop :=
  ∀ s,
    (v.resume b).pstate = .csi s →
      fold b = 0x62 → s.inter = 0 → (s.close.ignore || !s.close.takes 0x62) = true

/-- **A step is blind to REP's character but at a byte read as the final byte of a REP that
acts.** -/
theorem unrep_step (v : Vt) (b : UInt8) (h : RepInert v b) :
    unrep (v.step b) = unrep ((unrep v).step b) := by
  unfold Vt.step
  dsimp only
  rw [unrep_settle (((v.resume b).abortUtf8 b).prints b),
    unrep_settle ((((unrep v).resume b).abortUtf8 b).prints b), resume_unrep]
  simp only [ps_abortUtf8]
  split
  all_goals
    with_reducible
      first
      | exact (blind_abortUtf8 b).comp (blind_stepGround b) (v.resume b)
      | exact (blind_abortUtf8 b).comp (blind_stepEsc b) (v.resume b)
      | exact (blind_abortUtf8 b).comp (blind_stepEscInter _ b) (v.resume b)
      | exact (blind_abortUtf8 b).comp (blind_stepCsi _ b (h _ ‹_›)) (v.resume b)
      | exact (blind_abortUtf8 b).comp (blind_stepOsc _ _ b) (v.resume b)
      | exact (blind_abortUtf8 b).comp (blind_stepStr _ _ b) (v.resume b)
      | exact (blind_abortUtf8 b).comp (blind_setPstate _) (v.resume b)

/-- Two terminals equal but in REP's character are in the same parser state… -/
theorem ps_of_unrep {x y : Vt} (h : unrep x = unrep y) : x.pstate = y.pstate :=
  (congrArg VtRec.pstate h : (unrep x).pstate = (unrep y).pstate)

/-- …with as many bytes of a character pending… -/
theorem uz_of_unrep {x y : Vt} (h : unrep x = unrep y) : x.u8need = y.u8need :=
  (congrArg VtRec.u8need h : (unrep x).u8need = (unrep y).u8need)

/-- …and the same history. -/
theorem sb_of_unrep {x y : Vt} (h : unrep x = unrep y) : x.sb = y.sb :=
  (congrArg VtRec.sb h : (unrep x).sb = (unrep y).sb)

/-- A C1 byte two terminals equal but in REP's character hold meets a byte alike, -/
theorem resume_of_unrep {x y : Vt} (h : unrep x = unrep y) (b : UInt8) :
    unrep (x.resume b) = unrep (y.resume b) := by rw [← resume_unrep, ← resume_unrep, h]

/-- …so that a byte that reads no character REP holds in one reads none in the other. -/
theorem RepInert.of_unrep {x y : Vt} (h : unrep x = unrep y) {b : UInt8} (hr : RepInert x b) :
    RepInert y b := fun s hs => hr s ((ps_of_unrep (resume_of_unrep h b)).trans hs)

/-- Two terminals equal but in REP's character step alike, but at a byte that reads it. -/
theorem step_congr {x y : Vt} (h : unrep x = unrep y) (b : UInt8) (hr : RepInert x b) :
    unrep (x.step b) = unrep (y.step b) := by
  rw [unrep_step x b hr, unrep_step y b (RepInert.of_unrep h hr), h]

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
theorem last_none {v : Vt} {b : UInt8} (hp : ((v.resume b).abortUtf8 b).prints b = false)
    (hg : (v.step b).pstate = .ground) (hu : (v.step b).u8need = 0) : (v.step b).last = none := by
  revert hg hu
  unfold Vt.step
  dsimp only
  rw [hp]
  exact settle_last rfl

/-- Two terminals equal but in REP's character print a byte alike, -/
theorem prints_of_unrep {x y : Vt} (h : unrep x = unrep y) (b : UInt8) :
    x.prints b = y.prints b := show (unrep x).prints b = (unrep y).prints b by rw [h]

/-- …so that whether a byte prints does not depend on REP's character. -/
theorem prints_unrep (v : Vt) (b : UInt8) :
    (((unrep v).resume b).abortUtf8 b).prints b = ((v.resume b).abortUtf8 b).prints b := by
  rw [resume_unrep]
  exact (prints_of_unrep (blind_abortUtf8 b (v.resume b)) b).symm

/-- **A step that reads no character REP holds, prints nothing and ends between sequences and
characters leaves the same terminal whatever character REP held.** -/
theorem forgets_none {v : Vt} {b : UInt8} (hr : RepInert v b)
    (hp : ((v.resume b).abortUtf8 b).prints b = false) (hg : (v.step b).pstate = .ground)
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
  · have hc : (v.u8need > 0 && !v.fits b) = true := by
      rw [fits_of_lt v (UInt8.lt_iff_toNat_lt.mpr hb)]
      simpa using hpos
    unfold Vt.abortUtf8
    rw [ite_eq_left hc, un_print]

/-- Outside ground and a held C1 byte, with no character pending, a step leaves none pending. -/
theorem uz_step_off {v : Vt} {b : UInt8} (hp : v.pstate ≠ .ground) (hc : ∀ p, v.pstate ≠ .c1 p)
    (hu : v.u8need = 0) : (v.step b).u8need = 0 := by
  unfold Vt.step
  dsimp only
  rw [resume_of_ps b hc, abortUtf8_of_uz b hu]
  split
  next h => exact absurd h hp
  all_goals
    first
    | exact uz_stepEsc b hu
    | exact (un_stepEscInter _ _ b).trans hu
    | exact (un_stepCsi _ _ b).trans hu
    | exact uz_stepOsc _ _ b hu
    | exact uz_stepStr _ _ b hu
    | exact hu

/-- Outside ground and a held C1 byte, no byte prints. -/
theorem prints_off {v : Vt} (b : UInt8) (hn : v.pstate ≠ .ground) (hc : ∀ p, v.pstate ≠ .c1 p) :
    ((v.resume b).abortUtf8 b).prints b = false := by
  rw [resume_of_ps b hc]
  exact prints_of_ps b fun e => hn ((ps_abortUtf8 v b).symm.trans e)

/-- **Outside ground and a held C1 byte, with no character pending, a step that reads no
character REP holds and ends in ground leaves the same terminal whatever character REP held.** -/
theorem forgets_off {v : Vt} {b : UInt8} (hr : RepInert v b) (hn : v.pstate ≠ .ground)
    (hc : ∀ p, v.pstate ≠ .c1 p) (hu : v.u8need = 0) (hg : (v.step b).pstate = .ground) :
    v.step b = (unrep v).step b := forgets_none hr (prints_off b hn hc) hg (uz_step_off hn hc hu)

/-- Outside a control sequence and a held C1 byte, no byte reads REP's character. -/
theorem inert_of_ps {v : Vt} {b : UInt8} (hs : ∀ s, v.pstate ≠ .csi s)
    (hc : ∀ p, v.pstate ≠ .c1 p) : RepInert v b := fun s e => by
  rw [resume_of_ps b hc] at e
  exact absurd e (hs s)

/-- A byte is another when its value is not that byte's, -/
theorem ne_of_toNat (n : UInt8) {b : UInt8} (h : b.toNat ≠ n.toNat) : b ≠ n := fun e =>
  h (congrArg UInt8.toNat e)

/-- …and is that byte when its value is. -/
theorem eq_of_toNat (n : UInt8) {b : UInt8} (h : b.toNat = n.toNat) : b = n := UInt8.toNat_inj.mp h

/-- A byte's value is below 256. -/
theorem toNat_lt_256 (b : UInt8) : b.toNat < 256 := b.toNat_lt_size

/-! ## The scan's states

`RepTracks` relates each state of the scan to the parser's: ground to ground, whatever character
is pending, an ESC to the parser after it, at the start of an escape sequence or within the OSC or
the string it was in, an escape sequence's intermediate bytes to their state, a control sequence
to a collector of which the scan knows that it has as many parameters as separators before it,
unless it is ignored, and that, where the scan has seen a private marker or an intermediate byte,
it has one, or is ignored (`CsiInv`), and a string to an OSC payload or a DCS, SOS, PM or APC
string, each with no character pending. -/

/-- What the scan knows of a control sequence's collector: it has a private marker or an
intermediate byte, or is ignored, where the scan saw one, and as many parameters as separators
before it, unless it is ignored. -/
abbrev CsiInv (acts : Bool) (seps : Nat) (s : CsiState) : Prop :=
  (acts = false → s.priv ≠ 0 ∨ s.inter ≠ 0 ∨ s.ignore = true) ∧
    (s.ignore = false → s.params.size = seps)

/-- The parser's state and pending character count that a state of the scan tracks. -/
abbrev RepAt : RepScan → PState → Nat → Prop
  | .ground, p, _ => p = .ground
  | .esc, p, u => (p = .esc ∨ (∃ acc, p = .osc acc true) ∨ ∃ sos, p = .str sos true) ∧ u = 0
  | .inter, p, u => (∃ i, p = .escInter i) ∧ u = 0
  | .csi acts seps, p, u => (∃ s, p = .csi s ∧ CsiInv acts seps s) ∧ u = 0
  | .str, p, u => ((∃ acc, p = .osc acc false) ∨ ∃ sos, p = .str sos false) ∧ u = 0

/-- A terminal the scan's state tracks. -/
abbrev RepTracks (scan : RepScan) (v : Vt) : Prop := RepAt scan v.pstate v.u8need

/-- Two terminals equal but in REP's character are tracked alike. -/
theorem RepTracks.of_unrep {scan : RepScan} {x y : Vt} (h : unrep x = unrep y)
    (ht : RepTracks scan x) : RepTracks scan y := by
  show RepAt scan y.pstate y.u8need
  rw [← ps_of_unrep h, ← uz_of_unrep h]
  exact ht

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

/-- …and when it holds 30 parameters, the most a dispatch reads. -/
theorem close_full {s : CsiState} (h : 30 ≤ s.params.size) : s.close.ignore = true := by
  unfold CsiState.close
  split
  · rfl
  · split
    · next hl =>
        have hn := congrArg List.length hl
        simp only [Array.length_toList, List.length_nil] at hn
        omega
    · unfold csiPush
      rw [ite_eq_left (show s.params.size ≥ 30 from h)]

/-- **A REP the scan passes does nothing**: its collector has a private marker, which REP does not
take, or is ignored, or holds more than 30 parameters, and so is ignored too. -/
theorem csi_rep_inert {acts : Bool} {seps : Nat} {s : CsiState} (h : CsiInv acts seps s)
    (hf : (acts && decide (seps < 30)) = false) (hi : s.inter = 0) :
    (s.close.ignore || !s.close.takes 0x62) = true := by
  cases acts with
  | false =>
    rcases h.1 rfl with hp | hn | hg
    · have ht : s.close.takes 0x62 = false := by simp [CsiState.takes, close_priv, hp]
      simp [ht]
    · exact absurd hi hn
    · simp [close_ignore hg]
  | true =>
    have hs : ¬seps < 30 := by simpa using hf
    cases hg : s.ignore with
    | true => simp [close_ignore hg]
    | false =>
      have hn : 30 ≤ s.params.size := by
        rw [h.2 hg]
        omega
      simp [close_full hn]

/-- A separator adds a parameter, or ignores a collector that holds 30. -/
theorem inv_push {acts : Bool} {seps : Nat} {s : CsiState} (h : CsiInv acts seps s) (sub : Bool) :
    CsiInv acts (seps + 1) (csiPush s sub) := by
  unfold csiPush
  split
  · exact ⟨fun _ => .inr (.inr rfl), fun hi => by cases hi⟩
  · refine ⟨h.1, fun hi => ?_⟩
    show (s.params.push _).size = seps + 1
    rw [Array.size_push, h.2 hi]

/-- A parameter byte after an intermediate byte only ignores the collector, -/
theorem inv_late {acts : Bool} {seps : Nat} {s : CsiState} (h : CsiInv acts seps s) :
    CsiInv acts seps s.late := by
  unfold CsiState.late
  split
  · exact ⟨fun _ => .inr (.inr rfl), fun hi => by cases hi⟩
  · exact h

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

/-! ## Folded and held bytes

After an ESC, alone or within an OSC or a string, after an intermediate byte and within a control
sequence, the terminal reads a byte from A0 to FE as the byte 0x80 below it (`step_fold`), holds a
C1 byte for the byte after it (`step_c1`), which then goes on with the sequence or drops it
(`held_in`, `held_out`), and ends the sequence or the string at CAN, SUB and FF. -/

/-- A byte folds to the byte 0x80 below it from A0 to FE, and to itself otherwise. -/
theorem fold_cases (b : UInt8) :
    (0xA0 ≤ b.toNat ∧ b.toNat < 0xFF ∧ (fold b).toNat = b.toNat - 0x80) ∨
      ((b.toNat < 0xA0 ∨ 0xFF ≤ b.toNat) ∧ (fold b).toNat = b.toNat) := by
  unfold fold
  by_cases h : 0xA0 ≤ b ∧ b < 0xFF
  · rw [ite_eq_left h, UInt8.toNat_sub]
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at h
    refine .inl ⟨h.1, h.2, ?_⟩
    simp only [UInt8.reduceToNat, Nat.reducePow]
    omega
  · rw [ite_eq_right h]
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at h
    exact .inr ⟨by omega, rfl⟩

/-- A byte below A0 folds to itself. -/
theorem fold_low {b : UInt8} (h : b.toNat < 0xA0) : fold b = b :=
  fold_of_lt (UInt8.lt_iff_toNat_lt.mpr h)

/-- **After an ESC, alone or within an OSC or a string, and within a control sequence, the
terminal reads a byte as it folds** (`fold`). -/
theorem step_fold {u : Vt} (hu : Conform.Folding u) (b : UInt8) : u.step b = u.step (fold b) := by
  rcases fold_cases b with ⟨h1, h2, h3⟩ | ⟨_, h3⟩
  · have k1 : 0x20 ≤ fold b :=
      UInt8.le_iff_toNat_le.mpr
        (by
          simp only [UInt8.reduceToNat]; omega)
    have k2 : fold b ≤ 0x7E :=
      UInt8.le_iff_toNat_le.mpr
        (by
          simp only [UInt8.reduceToNat]; omega)
    have hb : b = fold b + 0x80 := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_add]
      simp only [UInt8.reduceToNat, Nat.reducePow]
      omega
    have e := Conform.step_raised hu k1 k2
    rw [← hb] at e
    exact e
  · rw [UInt8.toNat_inj.mp h3]

/-- …and after an ESC and an intermediate byte. -/
theorem step_fold_inter {v : Vt} {i : UInt8} (hg : v.pstate = .escInter i) (hu : v.u8need = 0)
    (b : UInt8) : v.step b = v.step (fold b) := by
  rw [step_of_escInter_quiet b hg hu, step_of_escInter_quiet (fold b) hg hu]
  unfold Vt.stepEscInter
  dsimp only
  rw [fold_fold]

/-- A terminal with its parser state set to the one it has is itself. -/
theorem with_ps {v : Vt} {p : PState} (h : v.pstate = p) : ({ v with pstate := p } : Vt) = v := by
  subst h
  rfl

/-- A sequence meets a C1 byte by holding it. -/
theorem high_c1 (v : Vt) (p : PState) {b : UInt8} (h : b < 0xA0) :
    v.high p b = { v with pstate := .c1 p } := by
  unfold Vt.high
  rw [ite_eq_left h]

/-- A terminal that holds a C1 byte keeps REP's character. -/
theorem settle_c1 (p : Bool) (w : Vt) (q : PState) :
    Vt.settle p { w with pstate := .c1 q } = { w with pstate := .c1 q } := settle_of_ps p (by simp)

/-- **After an ESC, alone or within an OSC or a string, after an intermediate byte and within a
control sequence, the terminal holds a C1 byte** for the byte after it, and keeps REP's
character. -/
theorem step_c1 {v : Vt} {b : UInt8}
    (hv : Conform.Folding v ∨ (∃ i, v.pstate = .escInter i) ∧ v.u8need = 0)
    (hb : 0x80 ≤ b.toNat ∧ b.toNat < 0xA0) : v.step b = { v with pstate := .c1 v.pstate } := by
  have h1 : 0x80 ≤ b := UInt8.le_iff_toNat_le.mpr hb.1
  have h2 : b < 0xA0 := UInt8.lt_iff_toNat_lt.mpr hb.2
  have hf : fold b = b := fold_of_lt h2
  have hk : ¬((b == 0x18 || b == 0x1A) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  rcases hv with ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩ | ⟨s, he⟩⟩ | ⟨⟨i, he⟩, hz⟩
  · have e : v.stepEsc b = { v with pstate := .c1 .esc } := by
      unfold Vt.stepEsc
      dsimp only
      rw [hf, ite_eq_right hk, ite_eq_left h1, high_c1 _ _ h2]
    rw [step_of_esc_quiet b he hz, e, settle_c1 false v .esc, he]
  · have e : v.stepOsc acc true b = { v with pstate := .c1 (.osc acc true) } := by
      rw [Conform.stepOsc_esc v acc (x := b) hk, hf]
      unfold Vt.oscEscape
      rw [ite_eq_left h1, high_c1 _ _ h2]
    rw [step_of_osc_quiet b he hz, e, settle_c1 false v (.osc acc true), he]
  · have e : v.stepStr sos true b = { v with pstate := .c1 (.str sos true) } := by
      rw [Conform.stepStr_esc v sos (x := b) hk, hf]
      unfold Vt.strEscape
      rw [ite_eq_left h1, high_c1 _ _ h2]
    rw [step_of_str b he, abortUtf8_of_uz b hz, e, settle_c1 _ v (.str sos true), he]
  · have e : v.stepCsi s b = { v with pstate := .c1 (.csi s) } := by
      unfold Vt.stepCsi
      dsimp only
      rw [hf, ite_eq_right hk, ite_eq_left h1, high_c1 _ _ h2]
    rw [step_of_csi_quiet b he hz, e, settle_c1 false v (.csi s), he]
  · have e : v.stepEscInter i b = { v with pstate := .c1 (.escInter i) } := by
      unfold Vt.stepEscInter
      dsimp only
      rw [hf, ite_eq_right hk, ite_eq_left h1, high_c1 _ _ h2]
    rw [step_of_escInter_quiet b he hz, e, settle_c1 false v (.escInter i), he]

/-- **A held C1 byte meets a byte from 21 to 7F as the sequence it was in does**, -/
theorem held_in (w : Vt) {c : UInt8} (hc : ∀ p, w.pstate ≠ .c1 p) (hb : 0x21 ≤ c ∧ c ≤ 0x7F) :
    Vt.step { w with pstate := .c1 w.pstate } c = w.step c := by
  have e : Vt.resume { w with pstate := .c1 w.pstate } c = w := by
    show ({ w with pstate := if 0x21 ≤ c && c ≤ 0x7F then w.pstate else .ground } : Vt) = w
    rw [ite_eq_left (by simpa using hb)]
  unfold Vt.step
  rw [e, resume_of_ps c hc]

/-- …and any other byte in ground, the sequence dropped. -/
theorem held_out (w : Vt) {c : UInt8} (hb : ¬(0x21 ≤ c ∧ c ≤ 0x7F)) :
    Vt.step { w with pstate := .c1 w.pstate } c = Vt.step { w with pstate := .ground } c := by
  have e : Vt.resume { w with pstate := .c1 w.pstate } c = { w with pstate := .ground } := by
    show ({ w with pstate := if 0x21 ≤ c && c ≤ 0x7F then w.pstate else .ground } : Vt) = _
    rw [ite_eq_right (by simpa using hb)]
  have e' : Vt.resume { w with pstate := .ground } c = { w with pstate := .ground } :=
    resume_of_ps c fun _ => by simp
  unfold Vt.step
  rw [e, e']

/-- The scan reads the byte after a held C1 byte as the terminal does: within the sequence from
21 to 7F, -/
theorem held_cons_in {c : UInt8} {cs : List UInt8} {a o : Bool} (h : 0x21 ≤ c ∧ c ≤ 0x7F) :
    RepScan.held (c :: cs) a o = a := by
  show (if 0x21 ≤ c ∧ c ≤ 0x7F then a else o) = a
  exact ite_eq_left h

/-- …and in ground otherwise. -/
theorem held_cons_out {c : UInt8} {cs : List UInt8} {a o : Bool} (h : ¬(0x21 ≤ c ∧ c ≤ 0x7F)) :
    RepScan.held (c :: cs) a o = o := by
  show (if 0x21 ≤ c ∧ c ≤ 0x7F then a else o) = o
  exact ite_eq_right h

theorem cancel_ps (v : Vt) (b : UInt8) : (v.cancel b).pstate = .ground := by
  unfold Vt.cancel
  exact ps_ctl _ b

/-- **CAN and SUB end a sequence or a string**, back in ground, -/
theorem ends_cancel {v : Vt} {b : UInt8} (hn : v.pstate ≠ .ground) (hc : ∀ p, v.pstate ≠ .c1 p)
    (hu : v.u8need = 0) (hb : b.toNat = 0x18 ∨ b.toNat = 0x1A) : (v.step b).pstate = .ground := by
  have hk : (b == 0x18 || b == 0x1A) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  have hf : fold b = b := fold_low (by omega)
  cases h : v.pstate with
  | ground => exact absurd h hn
  | esc =>
    rw [step_of_esc_quiet b h hu]
    show (v.stepEsc b).pstate = .ground
    unfold Vt.stepEsc
    dsimp only
    rw [hf, ite_eq_left hk]
    exact cancel_ps _ _
  | escInter i =>
    rw [step_of_escInter_quiet b h hu]
    show (v.stepEscInter i b).pstate = .ground
    unfold Vt.stepEscInter
    dsimp only
    rw [hf, ite_eq_left hk]
    exact cancel_ps _ _
  | csi s =>
    rw [step_of_csi_quiet b h hu]
    show (v.stepCsi s b).pstate = .ground
    unfold Vt.stepCsi
    dsimp only
    rw [hf, ite_eq_left hk]
    exact cancel_ps _ _
  | osc acc e =>
    rw [step_of_osc_quiet b h hu]
    show (v.stepOsc acc e b).pstate = .ground
    unfold Vt.stepOsc
    rw [ite_eq_left hk]
    exact cancel_ps _ _
  | str sos e =>
    rw [step_of_str b h, abortUtf8_of_uz b hu]
    show (v.stepStr sos e b).pstate = .ground
    unfold Vt.stepStr
    rw [ite_eq_left hk]
    exact cancel_ps _ _
  | c1 p => exact absurd h (hc p)

/-- …and so does FF a sequence. -/
theorem ends_ff {v : Vt} (hv : Conform.Folding v ∨ (∃ i, v.pstate = .escInter i) ∧ v.u8need = 0) :
    (v.step 0xFF).pstate = .ground := by
  rcases hv with ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩ | ⟨s, he⟩⟩ | ⟨⟨i, he⟩, hz⟩
  · rw [step_of_esc_quiet _ he hz]
    rfl
  · rw [step_of_osc_quiet _ he hz]
    rfl
  · rw [step_of_str _ he, abortUtf8_of_uz _ hz]
    rfl
  · rw [step_of_csi_quiet _ he hz]
    rfl
  · rw [step_of_escInter_quiet _ he hz]
    rfl

/-! ## A byte in each of the scan's states

Each byte the scan reads either clears REP's character, leaving the same terminal whatever
character it held, or leaves a state the scan's next tracks, or is a C1 byte the terminal holds
for the byte after it. -/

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
  rw [← hc, acceptChar_toNat _ (by omega)]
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
  have hc : ∀ p, v.pstate ≠ .c1 p := fun _ e => nomatch hg.symm.trans e
  have hr : RepInert v b := inert_of_ps (fun _ e => nomatch hg.symm.trans e) hc
  by_cases hp : 0x20 ≤ b.toNat ∧ b.toNat < 0x7F
  · exact
      eq_of_unrep (unrep_step v b hr)
        ((ground_print_last hg hp.1 hp.2).trans
          (ground_print_last (v := unrep v) hg hp.1 hp.2).symm)
  have hc' : b < 0x20 ∨ b = 0x7F := by
    rcases Nat.lt_or_ge b.toNat 0x20 with h | h
    · exact .inl (UInt8.lt_iff_toNat_lt.mpr h)
    · exact .inr (eq_of_toNat 0x7F (show b.toNat = 127 by omega))
  refine forgets_none hr ?_ (ground_stay hg he) ?_
  · rw [resume_of_ps b hc]
    exact prints_ctl _ hc'
  · rw [step_of_ground b hg]
    exact uz_stepGround b (ascii_lt_c0 (UInt8.lt_iff_toNat_lt.mpr hb)) (uz_abort hb)

/-- From any terminal, ESC leaves one the scan's ESC state tracks. -/
theorem esc_any (v : Vt) : RepTracks .esc (v.step 0x1B) :=
  ⟨(Conform.step_esc_any v).2, (Conform.step_esc_any v).1⟩

/-- A terminal the scan's ESC state tracks reads the byte after the ESC folded, -/
theorem RepTracks.esc_folding {v : Vt} (ht : RepTracks .esc v) : Conform.Folding v := by
  obtain ⟨he | he | he, hu⟩ := ht
  · exact ⟨hu, .inl he⟩
  · exact ⟨hu, .inr (.inl he)⟩
  · exact ⟨hu, .inr (.inr (.inl he))⟩

/-- …and is outside ground, a control sequence and a held C1 byte, -/
theorem RepTracks.esc_ne {v : Vt} (ht : RepTracks .esc v) :
    v.pstate ≠ .ground ∧ (∀ s, v.pstate ≠ .csi s) ∧ ∀ p, v.pstate ≠ .c1 p := by
  obtain ⟨he | ⟨_, he⟩ | ⟨_, he⟩, -⟩ := ht <;>
    exact
      ⟨(fun e => nomatch he.symm.trans e), (fun _ e => nomatch he.symm.trans e),
        (fun _ e => nomatch he.symm.trans e)⟩

/-- …as one inside an OSC payload or a string is. -/
theorem RepTracks.str_ne {v : Vt} (ht : RepTracks .str v) :
    v.pstate ≠ .ground ∧ (∀ s, v.pstate ≠ .csi s) ∧ ∀ p, v.pstate ≠ .c1 p := by
  obtain ⟨⟨_, he⟩ | ⟨_, he⟩, -⟩ := ht <;>
    exact
      ⟨(fun e => nomatch he.symm.trans e), (fun _ e => nomatch he.symm.trans e),
        (fun _ e => nomatch he.symm.trans e)⟩

/-- **After an ESC, alone or within an OSC or a string, a byte from space to `~` but `\` is read
as it is at the start of an escape sequence**: an OSC or a string the ESC was in ends there. -/
theorem step_esc_like {v : Vt} {c : UInt8} (ht : RepTracks .esc v) (h1 : 0x20 ≤ c.toNat)
    (h2 : c.toNat ≤ 0x7E) (h3 : ¬c.toNat = 0x5C) :
    v.step c = Vt.settle false (Vt.stepEsc { v with pstate := .esc } c) := by
  obtain ⟨hf, hk, hh⟩ :=
    plain_of_range (b := c) (UInt8.le_iff_toNat_le.mpr h1) (UInt8.le_iff_toNat_le.mpr h2)
  have hk' : ¬((c == 0x18 || c == 0x1A) = true) := by
    rw [hk]
    exact Bool.false_ne_true
  obtain ⟨he | ⟨acc, he⟩ | ⟨sos, he⟩, hu⟩ := ht
  · rw [step_of_esc_quiet c he hu, with_ps he]
  · rw [step_of_osc_quiet c he hu, Conform.stepOsc_esc v acc (x := c) hk', hf]
    unfold Vt.oscEscape
    rw [ite_eq_right hh,
      ite_eq_right
        (by
          simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]; omega),
      ite_eq_right
        (by
          simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]; omega),
      ite_eq_right
        (by
          simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega)]
  · rw [step_of_str c he, abortUtf8_of_uz c hu, prints_of_ps c (by simp [he]),
      Conform.stepStr_esc v sos (x := c) hk', hf]
    unfold Vt.strEscape
    rw [ite_eq_right hh,
      ite_eq_right
        (by
          simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]; omega),
      ite_eq_right
        (by
          simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]; omega),
      ite_eq_right
        (by
          simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega)]

/-- …so that a byte read as `[` opens a control sequence, with an empty collector, -/
theorem esc_like_csi {v : Vt} {b : UInt8} (ht : RepTracks .esc v) (hb : (fold b).toNat = 0x5B) :
    RepTracks (.csi true 0) (v.step b) := by
  have hu : v.u8need = 0 := ht.2
  rw [step_fold (RepTracks.esc_folding ht) b, eq_of_toNat 0x5B hb,
    step_esc_like (c := 0x5B) ht (by decide) (by decide) (by decide)]
  exact ⟨⟨{}, rfl, fun h => absurd h (by decide), fun _ => rfl⟩, hu⟩

/-- …a byte read as a string's introducer opens it, -/
theorem esc_like_str {v : Vt} {b : UInt8} (ht : RepTracks .esc v)
    (hb :
      (fold b).toNat = 0x5D ∨
        (fold b).toNat = 0x50 ∨
        (fold b).toNat = 0x58 ∨ (fold b).toNat = 0x5E ∨ (fold b).toNat = 0x5F) :
    RepTracks .str (v.step b) := by
  have hu : v.u8need = 0 := ht.2
  rw [step_fold (RepTracks.esc_folding ht) b]
  rcases hb with h | h | h | h | h
  · rw [eq_of_toNat 0x5D h, step_esc_like (c := 0x5D) ht (by decide) (by decide) (by decide)]
    exact ⟨.inl ⟨#[], rfl⟩, hu⟩
  · rw [eq_of_toNat 0x50 h, step_esc_like (c := 0x50) ht (by decide) (by decide) (by decide)]
    exact ⟨.inr ⟨false, rfl⟩, hu⟩
  · rw [eq_of_toNat 0x58 h, step_esc_like (c := 0x58) ht (by decide) (by decide) (by decide)]
    exact ⟨.inr ⟨true, rfl⟩, hu⟩
  · rw [eq_of_toNat 0x5E h, step_esc_like (c := 0x5E) ht (by decide) (by decide) (by decide)]
    exact ⟨.inr ⟨false, rfl⟩, hu⟩
  · rw [eq_of_toNat 0x5F h, step_esc_like (c := 0x5F) ht (by decide) (by decide) (by decide)]
    exact ⟨.inr ⟨false, rfl⟩, hu⟩

/-- …a byte read as an intermediate byte begins an escape sequence's intermediate bytes, -/
theorem esc_like_inter {v : Vt} {b : UInt8} (ht : RepTracks .esc v)
    (hi : 0x20 ≤ (fold b).toNat ∧ (fold b).toNat ≤ 0x2F) : RepTracks .inter (v.step b) := by
  have hu : v.u8need = 0 := ht.2
  rw [step_fold (RepTracks.esc_folding ht) b,
    step_esc_like (c := fold b) ht hi.1 (by omega) (by omega),
    stepEsc_intermediate _ _ (UInt8.le_iff_toNat_le.mpr hi.1) (UInt8.le_iff_toNat_le.mpr hi.2)]
  exact ⟨⟨fold b, rfl⟩, hu⟩

/-- …`\` ends the sequence or the string the ESC was in, back in ground, -/
theorem esc_like_st {v : Vt} (ht : RepTracks .esc v) : (v.step 0x5C).pstate = .ground := by
  obtain ⟨he | ⟨acc, he⟩ | ⟨sos, he⟩, hu⟩ := ht
  · rw [step_of_esc_quiet _ he hu]
    rfl
  · rw [step_of_osc_quiet _ he hu]
    show (v.stepOsc acc true 0x5C).pstate = .ground
    rw [Conform.stepOsc_esc v acc (x := 0x5C) (by decide), fold_of_lt (b := 0x5C) (by decide)]
    unfold Vt.oscEscape
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    exact ps_oscFinish v acc
  · rw [step_of_str _ he, abortUtf8_of_uz _ hu]
    rfl

/-- …and so does any other byte read as a final byte. -/
theorem esc_like_final {v : Vt} {b : UInt8} (ht : RepTracks .esc v) (h1 : 0x30 ≤ (fold b).toNat)
    (h2 : (fold b).toNat ≤ 0x7E) (h3 : ¬(fold b).toNat = 0x5B)
    (hs :
      ¬((fold b).toNat = 0x5D ∨
          (fold b).toNat = 0x50 ∨
          (fold b).toNat = 0x58 ∨ (fold b).toNat = 0x5E ∨ (fold b).toNat = 0x5F)) :
    (v.step b).pstate = .ground := by
  rw [step_fold (RepTracks.esc_folding ht) b]
  by_cases h5 : (fold b).toNat = 0x5C
  · rw [eq_of_toNat 0x5C h5]
    exact esc_like_st ht
  rw [step_esc_like (c := fold b) ht (by omega) h2 h5]
  by_cases h6 : fold b = 0x63
  · rw [h6]
    rfl
  have hu : v.u8need = 0 := ht.2
  exact
    (Conform.esc_rest { v with pstate := .esc } (fold b) hu (UInt8.le_iff_toNat_le.mpr h1)
        (UInt8.le_iff_toNat_le.mpr h2) (ne_of_toNat 0x50 (show (fold b).toNat ≠ 0x50 by omega))
        (ne_of_toNat 0x58 (show (fold b).toNat ≠ 0x58 by omega)) (ne_of_toNat 0x5B h3)
        (ne_of_toNat 0x5D (show (fold b).toNat ≠ 0x5D by omega))
        (ne_of_toNat 0x5E (show (fold b).toNat ≠ 0x5E by omega))
        (ne_of_toNat 0x5F (show (fold b).toNat ≠ 0x5F by omega)) h6).2.1

/-- After an ESC, a control or DEL keeps it pending, -/
theorem ps_stepEsc_low (v : Vt) {b : UInt8}
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A ∨ b.toNat = 0x7F) :
    (v.stepEsc b).pstate = v.pstate := by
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
    | rfl
    | ( exfalso
        subst_vars
        revert hb
        decide)
    | ( rw [ite_eq_right e1, ite_eq_right e2]
        exact ps_ctl v b)

/-- …and so does an OSC's ESC, but at BEL, -/
theorem ps_oscEscape_low (v : Vt) (acc : Array UInt8) {b : UInt8}
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A ∨ b.toNat = 0x7F)
    (h7 : ¬b.toNat = 0x07) : (v.oscEscape acc b).pstate = v.pstate := by
  unfold Vt.oscEscape
  rw [ite_eq_right
      (by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega),
    ite_eq_right
      (by
        simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]; omega)]
  by_cases hd : (b == 0x1B || b == 0x7F) = true
  · rw [ite_eq_left hd]
  · have hl : b < 0x20 := by
      simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat] at hd
      simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
      omega
    rw [ite_eq_right hd, ite_eq_left hl]
    exact ps_ctl v b

/-- …and a string's. -/
theorem ps_strEscape_low (v : Vt) (sos : Bool) {b : UInt8}
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A ∨ b.toNat = 0x7F) :
    (v.strEscape sos b).pstate = v.pstate := by
  unfold Vt.strEscape
  rw [ite_eq_right
      (by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega),
    ite_eq_right
      (by
        simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]; omega)]
  by_cases hd : (b == 0x1B || b == 0x7F) = true
  · rw [ite_eq_left hd]
  · have hl : b < 0x20 := by
      simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat] at hd
      simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
      omega
    rw [ite_eq_right hd, ite_eq_left hl]
    exact ps_ctl v b

/-- **After an ESC, alone or within an OSC or a string, a control or DEL keeps the ESC pending**,
but BEL within an OSC, -/
theorem esc_like_stay {v : Vt} {b : UInt8} (ht : RepTracks .esc v)
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A ∨ b.toNat = 0x7F)
    (hbel : ¬((∃ acc, v.pstate = .osc acc true) ∧ b.toNat = 0x07)) : RepTracks .esc (v.step b) := by
  have hf : fold b = b := fold_low (by omega)
  have hk : ¬((b == 0x18 || b == 0x1A) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  obtain ⟨he | ⟨acc, he⟩ | ⟨sos, he⟩, hu⟩ := ht
  · rw [step_of_esc_quiet b he hu]
    exact ⟨.inl ((ps_stepEsc_low v hb).trans he), uz_stepEsc b hu⟩
  · rw [step_of_osc_quiet b he hu, Conform.stepOsc_esc v acc (x := b) hk, hf]
    exact
      ⟨.inr (.inl ⟨acc, (ps_oscEscape_low v acc hb fun e => hbel ⟨⟨acc, he⟩, e⟩).trans he⟩),
        uz_oscEscape acc b hu⟩
  · rw [step_of_str b he, abortUtf8_of_uz b hu, prints_of_ps b (by simp [he]),
      Conform.stepStr_esc v sos (x := b) hk, hf]
    exact ⟨.inr (.inr ⟨sos, (ps_strEscape_low v sos hb).trans he⟩), uz_strEscape sos b hu⟩

/-- …which ends the OSC, back in ground, as BEL ends an OSC without one. -/
theorem osc_bel {v : Vt} {acc : Array UInt8} {e : Bool} (he : v.pstate = .osc acc e)
    (hu : v.u8need = 0) : (v.step 0x07).pstate = .ground := by
  rw [step_of_osc_quiet _ he hu]
  show (v.stepOsc acc e 0x07).pstate = .ground
  cases e with
  | true =>
    rw [Conform.stepOsc_esc v acc (x := 0x07) (by decide), fold_of_lt (b := 0x07) (by decide)]
    unfold Vt.oscEscape
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    exact ps_oscFinish v acc
  | false =>
    unfold Vt.stepOsc
    rw [ite_eq_right (by decide), ite_eq_right Bool.false_ne_true, ite_eq_left (by decide)]
    exact ps_oscFinish v acc

/-- After an intermediate byte, a byte read as a final byte ends the sequence, back in ground, -/
theorem inter_final {v : Vt} {i b : UInt8} (hg : v.pstate = .escInter i) (hu : v.u8need = 0)
    (h1 : 0x30 ≤ (fold b).toNat) (h2 : (fold b).toNat ≤ 0x7E) : (v.step b).pstate = .ground := by
  rw [step_fold_inter hg hu b]
  exact esc_inter_finish (fold b) hg (UInt8.le_iff_toNat_le.mpr h1) (UInt8.le_iff_toNat_le.mpr h2)

/-- …and any other byte but ESC, CAN, SUB, FF and a C1 byte keeps it open. -/
theorem inter_stay {v : Vt} {i b : UInt8} (hg : v.pstate = .escInter i) (hu : v.u8need = 0)
    (hb : ¬(b.toNat = 0x18 ∨ b.toNat = 0x1A ∨ b.toNat = 0xFF))
    (h1 : ¬(0x80 ≤ b.toNat ∧ b.toNat < 0xA0))
    (hfin : ¬(0x30 ≤ (fold b).toNat ∧ (fold b).toNat ≤ 0x7E)) (he : ¬b.toNat = 0x1B) :
    RepTracks .inter (v.step b) := by
  have hfc := fold_cases b
  have hbnd := toNat_lt_256 b
  refine
    ⟨?_, uz_step_off (fun e => nomatch hg.symm.trans e) (fun _ e => nomatch hg.symm.trans e) hu⟩
  rw [step_of_escInter_quiet b hg hu]
  show ∃ j, (v.stepEscInter i b).pstate = .escInter j
  have k1 : ¬((fold b == 0x18 || fold b == 0x1A) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  have k2 : ¬(0x80 ≤ fold b) := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  have k3 : ¬((decide (fold b ≥ 0x30) && decide (fold b ≤ 0x7E)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
      UInt8.reduceToNat]
    omega
  have k4 : ¬((fold b == 0x1B) = true) := by
    simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  unfold Vt.stepEscInter
  dsimp only
  rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_right k4]
  split
  · exact ⟨0, rfl⟩
  · split
    · exact ⟨i, (ps_ctl v _).trans hg⟩
    · exact ⟨i, rfl⟩

/-- In a control sequence, a byte read as REP's final byte, when the scan passes it, reads no
character REP holds and ends the sequence, back in ground, -/
theorem csi_rep {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hf : (acts && decide (seps < 30)) = false) (hb : (fold b).toNat = 0x62) :
    RepInert v b ∧ (v.step b).pstate = .ground := by
  have hc : ∀ p, v.pstate ≠ .c1 p := fun _ e => nomatch hg.symm.trans e
  refine ⟨fun t ht _ hi => ?_, ?_⟩
  · rw [resume_of_ps b hc, hg] at ht
    cases ht
    exact csi_rep_inert h hf hi
  · rw [step_fold ⟨hu, .inr (.inr (.inr ⟨s, hg⟩))⟩ b, eq_of_toNat 0x62 hb]
    exact csi_final_step 0x62 hg (by decide) (by decide)

/-- …and so does any other byte read as a final byte, -/
theorem csi_final {v : Vt} {s : CsiState} {b : UInt8} (hg : v.pstate = .csi s) (hu : v.u8need = 0)
    (h1 : 0x40 ≤ (fold b).toNat) (h2 : (fold b).toNat ≤ 0x7E) : (v.step b).pstate = .ground := by
  rw [step_fold ⟨hu, .inr (.inr (.inr ⟨s, hg⟩))⟩ b]
  exact csi_final_step (fold b) hg (UInt8.le_iff_toNat_le.mpr h1) (UInt8.le_iff_toNat_le.mpr h2)

/-- …a byte read as a digit is collected, -/
theorem csi_digit {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (h1 : 0x30 ≤ (fold b).toNat) (h2 : (fold b).toNat ≤ 0x39) :
    RepTracks (.csi acts seps) (v.step b) := by
  refine
    ⟨⟨({ s with
              cur := min (s.cur * 10 + ((fold b).toNat - 0x30)) 65535, haveCur := true } :
            CsiState).late,
        ?_, inv_late h⟩,
      uz_step_off (fun e => nomatch hg.symm.trans e) (fun _ e => nomatch hg.symm.trans e) hu⟩
  rw [step_of_csi_quiet b hg hu]
  show (v.stepCsi s b).pstate = _
  simp only [Vt.stepCsi, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt8.le_iff_toNat_le, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- …a byte read as a separator closes a parameter, -/
theorem csi_sep {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hb : (fold b).toNat = 0x3A ∨ (fold b).toNat = 0x3B) :
    RepTracks (.csi acts (seps + 1)) (v.step b) := by
  have hn : v.pstate ≠ .ground := fun e => nomatch hg.symm.trans e
  have hc : ∀ p, v.pstate ≠ .c1 p := fun _ e => nomatch hg.symm.trans e
  rw [step_fold ⟨hu, .inr (.inr (.inr ⟨s, hg⟩))⟩ b]
  rcases hb with hb | hb
  · rw [eq_of_toNat 0x3A hb]
    refine ⟨⟨(csiPush s true).late, ?_, inv_late (inv_push h true)⟩, uz_step_off hn hc hu⟩
    rw [step_of_csi_quiet _ hg hu]
    rfl
  · rw [eq_of_toNat 0x3B hb]
    refine ⟨⟨(csiPush s false).late, ?_, inv_late (inv_push h false)⟩, uz_step_off hn hc hu⟩
    rw [step_of_csi_quiet _ hg hu]
    rfl

/-- …a byte read as a private marker or an intermediate byte marks the collector, -/
theorem csi_mark {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hb :
      0x3C ≤ (fold b).toNat ∧ (fold b).toNat ≤ 0x3F ∨
        0x20 ≤ (fold b).toNat ∧ (fold b).toNat ≤ 0x2F) :
    RepTracks (.csi false seps) (v.step b) := by
  have hn : v.pstate ≠ .ground := fun e => nomatch hg.symm.trans e
  have hc : ∀ p, v.pstate ≠ .c1 p := fun _ e => nomatch hg.symm.trans e
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨s.mark (fold b), ?_, inv_mark h h1⟩, uz_step_off hn hc hu⟩
    rw [step_of_csi_quiet b hg hu]
    show (v.stepCsi s b).pstate = _
    simp only [Vt.stepCsi, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
      UInt8.le_iff_toNat_le, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · refine ⟨⟨s.withInter (fold b), ?_, inv_withInter h h1⟩, uz_step_off hn hc hu⟩
    rw [step_of_csi_quiet b hg hu]
    show (v.stepCsi s b).pstate = _
    simp only [Vt.stepCsi, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
      UInt8.le_iff_toNat_le, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]

/-- …and a C0 control is executed and DEL ignored, the sequence still open. -/
theorem csi_ctl {v : Vt} {s : CsiState} {acts : Bool} {seps : Nat} {b : UInt8}
    (hg : v.pstate = .csi s) (hu : v.u8need = 0) (h : CsiInv acts seps s)
    (hb : b.toNat < 0x20 ∧ b.toNat ≠ 0x18 ∧ b.toNat ≠ 0x1A ∧ b.toNat ≠ 0x1B ∨ b.toNat = 0x7F) :
    RepTracks (.csi acts seps) (v.step b) := by
  refine
    ⟨⟨s, ?_, h⟩,
      uz_step_off (fun e => nomatch hg.symm.trans e) (fun _ e => nomatch hg.symm.trans e) hu⟩
  rw [step_of_csi_quiet b hg hu]
  show (v.stepCsi s b).pstate = .csi s
  have hf : fold b = b := fold_low (by omega)
  simp only [Vt.stepCsi, hf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
  rcases hb with ⟨hl, h18, h1a, he⟩ | hd
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    exact (ps_ctl v b).trans hg
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact hg

/-- Inside an OSC payload or a string, a byte but CAN, SUB and ESC ends it, back in ground, or
keeps it open. -/
theorem str_stay {v : Vt} {b : UInt8} (ht : RepTracks .str v)
    (hb : ¬(b.toNat = 0x18 ∨ b.toNat = 0x1A)) (he : ¬b.toNat = 0x1B) :
    (v.step b).pstate = .ground ∨ RepTracks .str (v.step b) := by
  have hk : ¬((b == 0x18 || b == 0x1A) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  have he' : ¬((b == 0x1B) = true) := by
    simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
    omega
  obtain ⟨⟨acc, ho⟩ | ⟨sos, ho⟩, hu⟩ := ht
  · rw [step_of_osc_quiet b ho hu]
    unfold Vt.stepOsc
    rw [ite_eq_right hk, ite_eq_right Bool.false_ne_true]
    by_cases h7 : (b == 0x07) = true
    · rw [ite_eq_left h7]
      exact .inl (ps_oscFinish v acc)
    · rw [ite_eq_right h7, ite_eq_right he']
      split
      · exact .inr ⟨.inl ⟨acc, rfl⟩, hu⟩
      · exact .inr ⟨.inl ⟨acc.push b, rfl⟩, hu⟩
  · rw [step_of_str b ho, abortUtf8_of_uz b hu]
    unfold Vt.stepStr
    rw [ite_eq_right hk, ite_eq_right Bool.false_ne_true, ite_eq_right he']
    split
    · exact .inr ⟨.inr ⟨sos, (ps_ctl v b).trans ho⟩, (un_ctl v b).trans hu⟩
    · exact .inr ⟨.inr ⟨sos, rfl⟩, hu⟩

/-! ## Output -/

/-- **Two terminals equal but in REP's character stay equal but in it under output in which the
scan, from a state that tracks them, finds no REP**, and are equal once a byte clears it. -/
theorem feed_unrep :
    ∀ (bytes : List UInt8) (scan : RepScan) (x y : Vt),
      RepTracks scan x →
        unrep x = unrep y → scan.finds bytes = false → unrep (x.feed bytes) = unrep (y.feed bytes)
  | [], _, _, _, _, h, _ => h
  | b :: bs, scan, x, y, ht, h, hf => by
    have ih := feed_unrep bs
    have hp := ps_of_unrep h
    have hq := uz_of_unrep h
    have hfc := fold_cases b
    have hbnd := toNat_lt_256 b
    rw [feed_cons, feed_cons]
    -- the byte clears REP's character from both, which then agree
    have sync :
      x.step b = (unrep x).step b →
        y.step b = (unrep y).step b → unrep ((x.step b).feed bs) = unrep ((y.step b).feed bs) :=
      fun ex ey => by rw [ex, ey, h]
    -- the byte ends a sequence or a string, back in ground
    have ends :
      x.pstate ≠ .ground →
        (∀ p, x.pstate ≠ .c1 p) →
        x.u8need = 0 →
        RepInert x b →
        (x.step b).pstate = .ground → unrep ((x.step b).feed bs) = unrep ((y.step b).feed bs) :=
      fun hn hc hu hr hg =>
      sync (forgets_off hr hn hc hu hg)
        (forgets_off (RepInert.of_unrep h hr) (fun e => hn (hp.trans e))
          (fun p e => hc p (hp.trans e)) (hq.symm.trans hu)
          ((ps_of_unrep (step_congr h b hr)).symm.trans hg))
    -- the byte reads no character REP holds and keeps the scan going, and both step alike
    have go :
      ∀ scan',
        RepTracks scan' (x.step b) →
          scan'.finds bs = false →
          RepInert x b → unrep ((x.step b).feed bs) = unrep ((y.step b).feed bs) :=
      fun scan' ht' hf' hr => ih scan' _ _ ht' (step_congr h b hr) hf'
    -- the byte is a C1 byte both hold, which the byte after it meets
    have held :
      ∀ σ : RepScan,
        RepTracks σ x →
          (∀ p, x.pstate ≠ .c1 p) →
          x.step b = { x with pstate := .c1 x.pstate } →
          y.step b = { y with pstate := .c1 y.pstate } →
          RepScan.held bs (σ.finds bs) (RepScan.ground.finds bs) = false →
          unrep ((x.step b).feed bs) = unrep ((y.step b).feed bs) := by
      intro σ hσ hc ex ey hh
      rw [ex, ey]
      cases bs with
      | nil =>
        show
          unrep ({ x with pstate := .c1 x.pstate } : Vt) =
            unrep ({ y with pstate := .c1 y.pstate } : Vt)
        rw [hp]
        exact congrArg (fun w : Vt => ({ w with pstate := .c1 y.pstate } : Vt)) h
      | cons c cs =>
        rw [feed_cons, feed_cons]
        by_cases hin : 0x21 ≤ c ∧ c ≤ 0x7F
        · rw [held_in x hc hin, held_in y (fun p e => hc p (hp.trans e)) hin]
          have e := ih σ x y hσ h ((held_cons_in hin).symm.trans hh)
          rwa [feed_cons, feed_cons] at e
        · rw [held_out x hin, held_out y hin]
          have e :=
            ih .ground { x with pstate := .ground } { y with pstate := .ground } rfl
              (congrArg (fun w : Vt => ({ w with pstate := .ground } : Vt)) h)
              ((held_cons_out hin).symm.trans hh)
          rwa [feed_cons, feed_cons] at e
    cases scan with
    | ground =>
      have hg : x.pstate = .ground := ht
      have hr : RepInert x b :=
        inert_of_ps (fun _ e => nomatch hg.symm.trans e) (fun _ e => nomatch hg.symm.trans e)
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at hf
      split at hf
      next he =>
        obtain rfl : b = 0x1B := eq_of_toNat 0x1B he
        exact go .esc (esc_any x) hf hr
      next he =>
        split at hf
        next hl => exact sync (ground_low hg hl he) (ground_low (hp.symm.trans hg) hl he)
        next => exact go .ground (ground_stay hg he) hf hr
    | esc =>
      have hv := RepTracks.esc_folding ht
      obtain ⟨hn, hs, hc⟩ := RepTracks.esc_ne ht
      have hu : x.u8need = 0 := hv.1
      have hr : RepInert x b := inert_of_ps hs hc
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        UInt8.reduceToNat] at hf
      split at hf
      next hb =>
        refine ends hn hc hu hr ?_
        rcases hb with hb | hb | hb
        · exact ends_cancel hn hc hu (.inl hb)
        · exact ends_cancel hn hc hu (.inr hb)
        · rw [eq_of_toNat 0xFF hb]
          exact ends_ff (.inl hv)
      next hb =>
        split at hf
        next h1 =>
          exact
            held .esc ht hc (step_c1 (.inl hv) h1)
              (step_c1 (.inl (RepTracks.esc_folding (RepTracks.of_unrep h ht))) h1) hf
        next h1 =>
          split at hf
          next hk => exact go (.csi true 0) (esc_like_csi ht hk) hf hr
          next hk =>
            split at hf
            next hs' => exact go .str (esc_like_str ht hs') hf hr
            next hs' =>
              split at hf
              next hi => exact go .inter (esc_like_inter ht hi) hf hr
              next hi =>
                split at hf
                next hfin => exact ends hn hc hu hr (esc_like_final ht hfin.1 hfin.2 hk hs')
                next hfin =>
                  by_cases hbel : (∃ acc, x.pstate = .osc acc true) ∧ b.toNat = 0x07
                  · obtain ⟨⟨acc, ho⟩, h7⟩ := hbel
                    refine ends hn hc hu hr ?_
                    rw [eq_of_toNat 0x07 h7]
                    exact osc_bel ho hu
                  · exact go .esc (esc_like_stay ht (by omega) hbel) hf hr
    | inter =>
      obtain ⟨⟨i, hg⟩, hu⟩ := id ht
      have hn : x.pstate ≠ .ground := fun e => nomatch hg.symm.trans e
      have hc : ∀ p, x.pstate ≠ .c1 p := fun _ e => nomatch hg.symm.trans e
      have hr : RepInert x b := inert_of_ps (fun _ e => nomatch hg.symm.trans e) hc
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        UInt8.reduceToNat] at hf
      split at hf
      next hb =>
        refine ends hn hc hu hr ?_
        rcases hb with hb | hb | hb
        · exact ends_cancel hn hc hu (.inl hb)
        · exact ends_cancel hn hc hu (.inr hb)
        · rw [eq_of_toNat 0xFF hb]
          exact ends_ff (.inr ⟨⟨i, hg⟩, hu⟩)
      next hb =>
        split at hf
        next h1 =>
          exact
            held .inter ht hc (step_c1 (.inr ⟨⟨i, hg⟩, hu⟩) h1)
              (step_c1 (.inr ⟨⟨i, hp.symm.trans hg⟩, hq.symm.trans hu⟩) h1) hf
        next h1 =>
          split at hf
          next hfin => exact ends hn hc hu hr (inter_final hg hu hfin.1 hfin.2)
          next hfin =>
            split at hf
            next he =>
              obtain rfl : b = 0x1B := eq_of_toNat 0x1B he
              exact go .esc (esc_any x) hf hr
            next he => exact go .inter (inter_stay hg hu hb h1 hfin he) hf hr
    | csi acts seps =>
      obtain ⟨⟨s, hg, hinv⟩, hu⟩ := id ht
      have hg' : y.pstate = .csi s := hp.symm.trans hg
      have hu' : y.u8need = 0 := hq.symm.trans hu
      have hn : x.pstate ≠ .ground := fun e => nomatch hg.symm.trans e
      have hc : ∀ p, x.pstate ≠ .c1 p := fun _ e => nomatch hg.symm.trans e
      have hv : Conform.Folding x := ⟨hu, .inr (.inr (.inr ⟨s, hg⟩))⟩
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        UInt8.reduceToNat] at hf
      split at hf
      next
        hb =>
        have hr : RepInert x b := fun _ _ e =>
          absurd e (ne_of_toNat 0x62 (show (fold b).toNat ≠ 0x62 by omega))
        refine ends hn hc hu hr ?_
        rcases hb with hb | hb | hb
        · exact ends_cancel hn hc hu (.inl hb)
        · exact ends_cancel hn hc hu (.inr hb)
        · rw [eq_of_toNat 0xFF hb]
          exact ends_ff (.inl hv)
      next hb =>
        split at hf
        next h1 =>
          exact
            held (.csi acts seps) ht hc (step_c1 (.inl hv) h1)
              (step_c1 (.inl ⟨hu', .inr (.inr (.inr ⟨s, hg'⟩))⟩) h1) hf
        next h1 =>
          split at hf
          next hb2 =>
            obtain ⟨hr, hgr⟩ := csi_rep hg hu hinv hf hb2
            exact ends hn hc hu hr hgr
          next hb2 =>
            have hr : RepInert x b := fun _ _ e => absurd e (ne_of_toNat 0x62 hb2)
            split at hf
            next hfin => exact ends hn hc hu hr (csi_final hg hu hfin.1 hfin.2)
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
                      exact go .esc (esc_any x) hf hr
                    next he => exact go _ (csi_ctl hg hu hinv (by omega)) hf hr
    | str =>
      obtain ⟨hn, hs, hc⟩ := RepTracks.str_ne ht
      have hu : x.u8need = 0 := ht.2
      have hr : RepInert x b := inert_of_ps hs hc
      simp only [RepScan.finds, ← UInt8.toNat_inj, UInt8.reduceToNat] at hf
      split at hf
      next hb => exact ends hn hc hu hr (ends_cancel hn hc hu hb)
      next hb =>
        split at hf
        next he =>
          obtain rfl : b = 0x1B := eq_of_toNat 0x1B he
          exact go .esc (esc_any x) hf hr
        next he =>
          rcases str_stay ht hb he with hg | ht'
          · exact ends hn hc hu hr hg
          · exact go .str ht' hf hr

end Terminal.Vt
