module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Unread

/-! # What a repaint leaves later output to read

A repaint gives its receiver the terminal's screens, cursor, pen, region, tab stops, character
sets and parser, and every mode but the mouse protocol and a synchronized update, and leaves the
receiver's own history, title, bell, mouse protocol, synchronized update, what XTSAVE saved in it
and REP's character as they were, and how the rows end as it paints them, every one hard. `bare`
blanks those. A step reads none of them but at two dispatches: REP reads the character it repeats
and XTRESTORE what XTSAVE saved; it reads how the rows end only to say how they end and what the
history keeps; and it keeps what XTSAVE saved but at XTSAVE and RIS. Output that reaches none of
those four (`TameFeed`) therefore keeps two terminals that are bare alike bare alike
(`bare_feed`), and keeps what XTSAVE saved in each (`slots_feed`).

Each operation `f` is shown `Bare`, `bare (f v) = bare (f (bare v))` and `f` keeps what XTSAVE
saved, bottom up from the record updates to `step`, as `Terminal.Proofs.Vt.Unread` shows them to
respect what later output reads; a dispatch under the hypothesis that it is none of the three
(`Tame`), the byte after an ESC that it is no RIS, which reads nothing `bare` blanks (`BareAlike`)
and empties what XTSAVE saved, and a step that it is none of the four (`TameAt`). -/

namespace Terminal.Vt

/-- A terminal bare of what a repaint does not restore: its history, its title, its bell, its mouse
protocol, a synchronized update, what XTSAVE saved, REP's character, how the rows of its screens
end and the history's counts. -/
abbrev bare (v : Vt) : Vt :=
  { v with
    sb := {}, title := "", bell := false,
    modes :=
      { v.modes with
        mouse := 0, synchronized := false },
    slots := {}, last := none, ends := #[], stashEnds := #[], keptEnds := #[], pushed := 0,
    taken := 0, erased := 0 }

/-- `f` reads nothing `bare` blanks, and keeps what XTSAVE saved. -/
abbrev Bare (f : Vt → Vt) : Prop := ∀ v, bare (f v) = bare (f (bare v)) ∧ (f v).slots = v.slots

theorem Bare.comp {f g : Vt → Vt} (hf : Bare f) (hg : Bare g) : Bare (fun v => g (f v)) := by
  intro v
  refine ⟨?_, (hg (f v)).2.trans (hf v).2⟩
  show bare (g (f v)) = bare (g (f (bare v)))
  rw [(hg (f v)).1, (hf v).1, ← (hg (f (bare v))).1]

/-- `f` reads nothing `bare` blanks. -/
abbrev BareAlike (f : Vt → Vt) : Prop := ∀ v, bare (f v) = bare (f (bare v))

theorem Bare.then {f g : Vt → Vt} (hf : Bare f) (hg : BareAlike g) :
    BareAlike (fun v => g (f v)) := by
  intro v
  show bare (g (f v)) = bare (g (f (bare v)))
  rw [hg (f v), (hf v).1, ← hg (f (bare v))]

theorem Bare.ite {c : Prop} [Decidable c] {f g : Vt → Vt} (hf : c → Bare f) (hg : ¬c → Bare g) :
    Bare (fun v => if c then f v else g v) := by
  intro v
  show
    bare (if c then f v else g v) = bare (if c then f (bare v) else g (bare v)) ∧
      (if c then f v else g v).slots = v.slots
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact hf hc v
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact hg hc v

theorem Bare.foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ a, Bare (f · a)) :
    ∀ l : List α, Bare (l.foldl f ·)
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, v => by
    refine ⟨?_, (Bare.foldl hf l (f v a)).2.trans (hf a v).2⟩
    show bare (l.foldl f (f v a)) = bare (l.foldl f (f (bare v) a))
    rw [(Bare.foldl hf l (f v a)).1, (hf a v).1, ← (Bare.foldl hf l (f (bare v) a)).1]

/-- Setting REP's character, which `bare` blanks, keeps an operation bare. -/
theorem Bare.set_last {f : Vt → Vt} (hf : Bare f) (l : Option Char) :
    Bare (fun v => { f v with last := l }) := fun v => hf v

theorem bare_repeatAtMost (cap count : Nat) {f : Vt → Vt} (hf : Bare f) :
    Bare (·.repeatAtMost cap count f) := Bare.foldl (f := fun w _ => f w) (fun _ => hf) _

theorem bare_clearPending : Bare Vt.clearPending := fun _ => ⟨rfl, rfl⟩

theorem bare_carriageReturn : Bare Vt.carriageReturn := fun _ => ⟨rfl, rfl⟩

theorem bare_moveTo (x y : Nat) : Bare (·.moveTo x y) := fun _ => ⟨rfl, rfl⟩

theorem bare_moveRel (dx dy : Int) : Bare (·.moveRel dx dy) := fun _ => ⟨rfl, rfl⟩

theorem bare_setCol (x : Nat) : Bare (·.setCol x) := fun _ => ⟨rfl, rfl⟩

theorem bare_tab : Bare Vt.tab := fun _ => ⟨rfl, rfl⟩

theorem bare_backTab : Bare Vt.backTab := fun _ => ⟨rfl, rfl⟩

theorem bare_saveCursor : Bare Vt.saveCursor := fun _ => ⟨rfl, rfl⟩

theorem bare_restoreCursor : Bare Vt.restoreCursor := fun _ => ⟨rfl, rfl⟩

theorem bare_scrollDownIn (t b : Nat) : Bare (·.scrollDownIn t b) := fun _ => ⟨rfl, rfl⟩

theorem bare_scrollDown : Bare Vt.scrollDown := fun _ => ⟨rfl, rfl⟩

theorem bare_putCell (x y : Nat) (c : Cell) : Bare (·.putCell x y c) := fun _ => ⟨rfl, rfl⟩

theorem bare_mendRow (x y : Nat) : Bare (·.mendRow x y) := fun _ => ⟨rfl, rfl⟩

theorem bare_eraseRowSpan (y a b : Nat) : Bare (·.eraseRowSpan y a b) := fun _ => ⟨rfl, rfl⟩

theorem bare_deleteChars (n : Nat) : Bare (·.deleteChars n) := fun _ => ⟨rfl, rfl⟩

theorem bare_insertChars (n : Nat) : Bare (·.insertChars n) := fun _ => ⟨rfl, rfl⟩

theorem bare_eraseChars (n : Nat) : Bare (·.eraseChars n) := fun _ => ⟨rfl, rfl⟩

theorem bare_applySgr (ps : List (Nat × Bool)) : Bare (·.applySgr ps) := fun _ => ⟨rfl, rfl⟩

theorem bare_scrollUpPush (t b : Nat) (a : Bool) (e : End) : Bare (·.scrollUpPush t b a e) :=
  fun _ => ⟨rfl, rfl⟩

theorem bare_scrollUpIn (t b : Nat) (a : Bool) : Bare (·.scrollUpIn t b a) := fun _ => ⟨rfl, rfl⟩

theorem bare_scrollUp : Bare Vt.scrollUp := fun v => bare_scrollUpIn v.top v.bot true v

theorem bare_lineFeed : Bare Vt.lineFeed := by
  intro v
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact bare_scrollUp _
  · split <;> exact ⟨rfl, rfl⟩

theorem bare_reverseIndex : Bare Vt.reverseIndex := by
  intro v
  unfold Vt.reverseIndex Vt.clearPending
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_backspace : Bare Vt.backspace := fun _ => ⟨rfl, rfl⟩

theorem bare_setEnd (y : Nat) (e : End) : Bare (·.setEnd y e) := fun _ => ⟨rfl, rfl⟩

theorem bare_wrapEnding (e : End) : Bare (·.wrapEnding e) := by
  intro v
  unfold Vt.wrapEnding
  dsimp only
  split
  · split
    · exact ((bare_carriageReturn.comp bare_lineFeed).comp (bare_setEnd _ _)) v
    · exact (bare_carriageReturn.comp (bare_scrollUpPush _ _ _ _)) v
  · split
    · exact ((bare_carriageReturn.comp bare_lineFeed).comp (bare_setEnd _ _)) v
    · exact (bare_carriageReturn.comp bare_lineFeed) v

theorem bare_printWrap : Bare Vt.printWrap := by
  intro v
  unfold Vt.printWrap
  show
    bare
          (if v.cursor.armed then if v.modes.wrap then v.wrapEnding .soft else v
          else v.clearPending) =
        bare
          (if v.cursor.armed then if v.modes.wrap then (bare v).wrapEnding .soft else bare v
          else (bare v).clearPending) ∧
      _
  split
  · split
    · exact bare_wrapEnding _ v
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem bare_printWideWrap (w : Nat) : Bare (·.printWideWrap w) := by
  intro v
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact
      ((((bare_putCell _ _ _).comp (bare_mendRow _ _)).comp
              (show Bare (·.unpadAbove v.cursor.y) from fun _ => ⟨rfl, rfl⟩)).comp
          (bare_wrapEnding _))
        v
  · exact ⟨rfl, rfl⟩

theorem bare_printEnds (w : Nat) : Bare (·.printEnds w) := fun _ => ⟨rfl, rfl⟩

theorem bare_printShift (w : Nat) : Bare (·.printShift w) := by
  intro v
  unfold Vt.printShift
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_printPut (ch : Char) (w : Nat) : Bare (·.printPut ch w) := by
  intro v
  unfold Vt.printPut
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem bare_printAdvance (w : Nat) : Bare (·.printAdvance w) := by
  intro v
  unfold Vt.printAdvance
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_unpadAboveCursor : Bare (fun v => v.unpadAbove v.cursor.y) := fun _ => ⟨rfl, rfl⟩

theorem bare_printMark (ch : Char) : Bare (·.printMark ch) := by
  intro v
  unfold Vt.printMark Vt.markCol Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem bare_wrapEarly (p : Pen) : Bare (·.wrapEarly p) := fun v =>
  ((((bare_putCell v.cursor.x v.cursor.y (Cell.erased p)).comp
              (bare_mendRow v.cursor.x v.cursor.y)).comp
          (show Bare (·.unpadAbove v.cursor.y true) from fun _ => ⟨rfl, rfl⟩)).comp
      (bare_wrapEnding _))
    v

theorem bare_layWide (g : Cell) : Bare (·.layWide g) := by
  intro v
  unfold Vt.layWide
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_printWiden (ch : Char) : Bare (·.printWiden ch) := by
  intro v
  unfold Vt.printWiden Vt.markCol Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals
    first
    | exact bare_layWide _ _
    | exact ((bare_wrapEarly _).comp (bare_layWide _)) _
    | exact ⟨rfl, rfl⟩

theorem bare_print (ch : Char) : Bare (·.print ch) := by
  intro v
  unfold Vt.print Vt.printChar Vt.joinsFlag Vt.widens Vt.markCol Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact bare_printMark _ v
      | exact (bare_printMark _).set_last _ v
      | exact bare_printWiden _ v
      | exact (bare_printWiden _).set_last _ v
      |
        exact
          ((((((bare_printWrap.comp (bare_printWideWrap _)).comp (bare_printShift _)).comp
                          (bare_printPut _ _)).comp
                      (bare_printAdvance _)).comp
                  bare_unpadAboveCursor).set_last
              _)
            v

theorem bare_setPstate (p : PState) : Bare ({ · with pstate := p }) := fun _ => ⟨rfl, rfl⟩

theorem bare_eraseLine (m : Nat) : Bare (·.eraseLine m) := by
  intro v
  unfold Vt.eraseLine
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_eraseScreen (m : Nat) : Bare (·.eraseScreen m) := by
  intro v
  unfold Vt.eraseScreen
  dsimp only
  simp only [cursor_eraseLine, rows_eraseLine]
  split
  · exact
      ((bare_eraseLine 0).comp
          (Bare.foldl (f := fun v' i => v'.eraseRowSpan (v.cursor.y + 1 + i) 0 v'.cols)
            (fun _ _ => ⟨rfl, rfl⟩) _))
        v
  · exact
      ((bare_eraseLine 1).comp
          (Bare.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => ⟨rfl, rfl⟩) _))
        v
  · exact Bare.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => ⟨rfl, rfl⟩) _ v
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem bare_insertLines (n : Nat) : Bare (·.insertLines n) := by
  intro v
  unfold Vt.insertLines
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · exact ((bare_repeatAtMost _ _ (bare_scrollDownIn _ _)).comp bare_carriageReturn) v

theorem bare_deleteLines (n : Nat) : Bare (·.deleteLines n) := by
  intro v
  unfold Vt.deleteLines
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · exact ((bare_repeatAtMost _ _ (bare_scrollUpIn _ _ _)).comp bare_carriageReturn) v

theorem bare_toAlt : Bare Vt.toAlt := by
  intro v
  unfold Vt.toAlt
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_toMain : Bare Vt.toMain := by
  intro v
  unfold Vt.toMain
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem bare_cleared : Bare Vt.cleared := fun _ => ⟨rfl, rfl⟩

theorem bare_enterAlt : Bare Vt.enterAlt := (bare_saveCursor.comp bare_toAlt).comp bare_cleared

theorem bare_leaveAltClear : Bare Vt.leaveAltClear := by
  intro v
  unfold Vt.leaveAltClear
  dsimp only
  split
  · exact (bare_cleared.comp bare_toMain) v
  · exact bare_toMain v

theorem bare_leaveAlt : Bare Vt.leaveAlt := bare_toMain.comp bare_restoreCursor

theorem bare_setMode (priv : Bool) (n : Nat) (on : Bool) : Bare (·.setMode priv n on) := by
  intro v
  unfold Vt.setMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_toAlt v
      | exact bare_toMain v
      | exact bare_enterAlt v
      | exact bare_leaveAltClear v
      | exact bare_leaveAlt v
      | exact bare_saveCursor v
      | exact bare_restoreCursor v
      | exact bare_moveTo 0 0 _

theorem bare_setModes (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    Bare (·.setModes priv ps on) :=
  Bare.foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on) (fun _ => bare_setMode _ _ _) ps

/-- A dispatch of `final` from the collector `s` that reads nothing `bare` blanks and keeps what
XTSAVE saved, unless the collector is ignored or has an intermediate byte, which no such dispatch
has: no REP that acts, which reads the character it repeats, and no XTRESTORE or XTSAVE, which
read and write what XTSAVE saved. -/
abbrev Tame (s : CsiState) (final : UInt8) : Prop :=
  s.ignore = false →
    s.inter = 0 → (final = 0x62 → s.priv ≠ 0) ∧ (final = 0x72 ∨ final = 0x73 → s.priv ≠ 0x3F)

/-- REP acts only without a private marker. -/
theorem takes_rep {s : CsiState} (h : s.takes 0x62 = true) : s.priv = 0 := by
  unfold CsiState.takes at h
  simpa using h

/-- A collector closed keeps its private marker, -/
theorem priv_close (s : CsiState) : s.close.priv = s.priv := by
  unfold CsiState.close
  split
  · split <;> rfl
  · split
    · rfl
    · unfold csiPush
      split <;> rfl

/-- …its intermediate byte… -/
theorem inter_close (s : CsiState) : s.close.inter = s.inter := by
  unfold CsiState.close
  split
  · split <;> rfl
  · split
    · rfl
    · unfold csiPush
      split <;> rfl

/-- …and is ignored when it was. -/
theorem ignore_close {s : CsiState} (h : s.ignore = true) : s.close.ignore = true := by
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

/-- A collector's dispatch is tame closed when it is open. -/
theorem tame_close {s : CsiState} {f : UInt8} (h : Tame s f) : Tame s.close f := by
  intro hig hi
  have hig' : s.ignore = false := by
    cases hs : s.ignore
    · rfl
    · rw [ignore_close hs] at hig
      cases hig
  rw [priv_close]
  exact h hig' ((inter_close s).symm.trans hi)

/-- **A tame dispatch is bare.** -/
theorem bare_csiDispatch (s : CsiState) (final : UInt8) (h : Tame s final) (hi : s.inter = 0) :
    Bare (·.csiDispatch s final) := by
  intro v
  by_cases hq : (s.ignore || !s.takes final) = true
  · have e : ∀ w : Vt, w.csiDispatch s final = w := fun w => by
      unfold Vt.csiDispatch
      exact ite_eq_left hq
    show
      bare (v.csiDispatch s final) = bare ((bare v).csiDispatch s final) ∧
        (v.csiDispatch s final).slots = v.slots
    rw [e, e]
    exact ⟨rfl, rfl⟩
  have hig : s.ignore = false := by
    cases hs : s.ignore
    · rfl
    · simp [hs] at hq
  have htk : s.takes final = true := by
    cases ht : s.takes final
    · simp [ht] at hq
    · rfl
  obtain ⟨hrep, hrs⟩ := h hig hi
  have hb : final ≠ 0x62 := fun e => hrep e (takes_rep (e ▸ htk))
  have h72 : final = 0x72 → s.priv ≠ 0x3F := fun e => hrs (Or.inl e)
  have h73 : final = 0x73 → s.priv ≠ 0x3F := fun e => hrs (Or.inr e)
  show
    bare (v.csiDispatch s final) = bare ((bare v).csiDispatch s final) ∧
      (v.csiDispatch s final).slots = v.slots
  unfold Vt.csiDispatch
  rw [ite_eq_right hq, ite_eq_right hq]
  dsimp only
  repeat' split
  all_goals
    first
    | exact absurd rfl hb
    | exact absurd (beq_iff_eq.mp ‹(s.priv == 0x3F) = true›) (h72 rfl)
    | exact absurd (beq_iff_eq.mp ‹(s.priv == 0x3F) = true›) (h73 rfl)
    |
      with_reducible
        first
        | (constructor <;> rfl)
        | exact bare_insertChars _ v
        | exact bare_moveRel _ _ v
        | exact (bare_moveRel _ _).comp bare_carriageReturn v
        | exact bare_setCol _ v
        | exact bare_moveTo _ _ _
        | exact bare_repeatAtMost _ _ bare_tab v
        | exact bare_repeatAtMost _ _ bare_backTab v
        | exact bare_repeatAtMost _ _ bare_scrollUp v
        | exact bare_repeatAtMost _ _ bare_scrollDown v
        | exact bare_eraseScreen _ v
        | exact bare_eraseLine _ v
        | exact bare_insertLines _ v
        | exact bare_deleteLines _ v
        | exact bare_deleteChars _ v
        | exact bare_eraseChars _ v
        | exact (bare_insertChars _).comp bare_clearPending v
        | exact (bare_deleteChars _).comp bare_clearPending v
        | exact (bare_eraseChars _).comp bare_clearPending v
        | exact (bare_eraseScreen _).comp bare_clearPending v
        | exact (bare_eraseLine _).comp bare_clearPending v
        | exact bare_setModes _ _ _ v
        | exact bare_applySgr _ v
        | exact bare_saveCursor v
        | exact bare_restoreCursor v

/-- …and so is a final byte, with the collector closed as the dispatch reads it. -/
theorem bare_csiFinish (s : CsiState) (final : UInt8) (h : Tame s final) (hi : s.inter = 0) :
    Bare (·.csiFinish s final) := by
  intro v
  show
    bare { v.csiDispatch s.close final with pstate := .ground } =
        bare { (bare v).csiDispatch s.close final with pstate := .ground } ∧
      ({ v.csiDispatch s.close final with pstate := .ground } : Vt).slots = v.slots
  exact (bare_csiDispatch _ _ (tame_close h) ((inter_close s).trans hi)).comp (bare_setPstate _) v

/-- A dispatch of `final` from the collector `s` that keeps what XTSAVE saved: any but an XTSAVE
that acts. -/
abbrev Spares (s : CsiState) (final : UInt8) : Prop :=
  s.ignore = false → s.inter = 0 → final = 0x73 → s.priv ≠ 0x3F

/-- `f` keeps what XTSAVE saved. -/
abbrev KeepsSlots (f : Vt → Vt) : Prop := ∀ v, (f v).slots = v.slots

/-- A bare operation keeps what XTSAVE saved. -/
theorem Bare.keeps {f : Vt → Vt} (h : Bare f) : KeepsSlots f := fun v => (h v).2

theorem KeepsSlots.ite {c : Prop} [Decidable c] {f g : Vt → Vt} (hf : c → KeepsSlots f)
    (hg : ¬c → KeepsSlots g) : KeepsSlots (fun v => if c then f v else g v) := by
  intro v
  show (if c then f v else g v).slots = v.slots
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact hf hc v
  · rw [ite_eq_right hc]
    exact hg hc v

theorem KeepsSlots.foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ a, KeepsSlots (f · a)) :
    ∀ l : List α, KeepsSlots (l.foldl f ·)
  | [], _ => rfl
  | a :: l, v => (KeepsSlots.foldl hf l (f v a)).trans (hf a v)

/-- A tame dispatch spares what XTSAVE saved. -/
theorem Tame.spares {s : CsiState} {f : UInt8} (h : Tame s f) : Spares s f := fun hig hi e =>
  (h hig hi).2 (Or.inr e)

/-- A collector's dispatch spares what XTSAVE saved closed when it does open. -/
theorem spares_close {s : CsiState} {f : UInt8} (h : Spares s f) : Spares s.close f := by
  intro hig hi
  have hig' : s.ignore = false := by
    cases hs : s.ignore
    · rfl
    · rw [ignore_close hs] at hig
      cases hig
  rw [priv_close]
  exact h hig' ((inter_close s).symm.trans hi)

/-- XTRESTORE of a mode reads what XTSAVE saved and writes none of it. -/
theorem slots_restoreMode (n : Nat) : KeepsSlots (·.restoreMode n) := by
  intro v
  unfold Vt.restoreMode
  split
  all_goals
    first
    | exact (bare_setMode _ _ _).keeps v
    | rfl

/-- **A dispatch that spares what XTSAVE saved keeps it**: REP and XTRESTORE among them, which
read what `bare` blanks but write no slot. -/
theorem slots_csiDispatch (s : CsiState) (final : UInt8) (h : Spares s final) (hi : s.inter = 0) :
    KeepsSlots (·.csiDispatch s final) := by
  intro v
  by_cases hq : (s.ignore || !s.takes final) = true
  · show (v.csiDispatch s final).slots = v.slots
    unfold Vt.csiDispatch
    rw [ite_eq_left hq]
  have hig : s.ignore = false := by
    cases hs : s.ignore
    · rfl
    · simp [hs] at hq
  have h73 : final = 0x73 → s.priv ≠ 0x3F := h hig hi
  show (v.csiDispatch s final).slots = v.slots
  unfold Vt.csiDispatch
  rw [ite_eq_right hq]
  dsimp only
  repeat' split
  all_goals
    first
    | exact absurd (beq_iff_eq.mp ‹(s.priv == 0x3F) = true›) (h73 rfl)
    |
      exact
        KeepsSlots.foldl (f := fun w (p : Nat × Bool) => w.restoreMode p.1)
          (fun _ => slots_restoreMode _) _ v
    | with_reducible rfl
    |
      with_reducible
        first
        | exact (bare_insertChars _).keeps v
        | exact (bare_moveRel _ _).keeps v
        | exact ((bare_moveRel _ _).comp bare_carriageReturn).keeps v
        | exact (bare_setCol _).keeps v
        | exact (bare_moveTo _ _).keeps _
        | exact (bare_repeatAtMost _ _ bare_tab).keeps v
        | exact (bare_repeatAtMost _ _ bare_backTab).keeps v
        | exact (bare_repeatAtMost _ _ bare_scrollUp).keeps v
        | exact (bare_repeatAtMost _ _ bare_scrollDown).keeps v
        | exact (bare_repeatAtMost _ _ (bare_print _)).keeps v
        | exact (bare_eraseScreen _).keeps v
        | exact (bare_eraseLine _).keeps v
        | exact (bare_insertLines _).keeps v
        | exact (bare_deleteLines _).keeps v
        | exact (bare_deleteChars _).keeps v
        | exact (bare_eraseChars _).keeps v
        | exact ((bare_insertChars _).comp bare_clearPending).keeps v
        | exact ((bare_deleteChars _).comp bare_clearPending).keeps v
        | exact ((bare_eraseChars _).comp bare_clearPending).keeps v
        | exact ((bare_eraseScreen _).comp bare_clearPending).keeps v
        | exact ((bare_eraseLine _).comp bare_clearPending).keeps v
        | exact (bare_setModes _ _ _).keeps v
        | exact (bare_applySgr _).keeps v
        | exact bare_saveCursor.keeps v
        | exact bare_restoreCursor.keeps v

/-- …and so does a final byte, with the collector closed as the dispatch reads it. -/
theorem slots_csiFinish (s : CsiState) (final : UInt8) (h : Spares s final) (hi : s.inter = 0) :
    KeepsSlots (·.csiFinish s final) := by
  intro v
  show ({ v.csiDispatch s.close final with pstate := .ground } : Vt).slots = v.slots
  exact slots_csiDispatch _ _ (spares_close h) ((inter_close s).trans hi) v

theorem bare_oscFinish (acc : Array UInt8) : Bare (·.oscFinish acc) := by
  intro v
  unfold Vt.oscFinish
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem bare_ctl (b : UInt8) : Bare (·.ctl b) := by
  intro v
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_backspace v
      | exact bare_tab v
      | exact bare_lineFeed v
      | exact bare_carriageReturn v
      | exact bare_print _ v

theorem bare_cancel (b : UInt8) : Bare (·.cancel b) := by
  intro v
  unfold Vt.cancel
  exact (bare_setPstate _).comp (bare_ctl b) v

theorem bare_high (p : PState) (b : UInt8) : Bare (·.high p b) := fun _ => ⟨rfl, rfl⟩

theorem bare_acceptChar (n : Nat) : Bare (·.acceptChar n) := by
  intro v
  unfold Vt.acceptChar
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact bare_print _ v

theorem bare_stepGround (b : UInt8) : Bare (·.stepGround b) := by
  intro v
  show bare (v.stepGround b) = bare ((bare v).stepGround b) ∧ (v.stepGround b).slots = v.slots
  unfold Vt.stepGround
  by_cases h1 : (b == 0x1B) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : b < 0x20
  · rw [ite_eq_left h2, ite_eq_left h2]; exact bare_ctl _ v
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (b == 0x7F) = true
  · rw [ite_eq_left h3, ite_eq_left h3]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : b < 0x80
  · rw [ite_eq_left h4, ite_eq_left h4]; exact bare_acceptChar _ v
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : (v.u8need != 0) = true
  · rw [ite_eq_left h5, ite_eq_left h5]
    dsimp only
    by_cases h6 : (v.u8need == 1) = true
    · rw [ite_eq_left h6, ite_eq_left h6]; with_reducible exact bare_acceptChar _ _
    · rw [ite_eq_right h6, ite_eq_right h6]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h7 : b < 0xC2
  · rw [ite_eq_left h7, ite_eq_left h7]; exact bare_print _ v
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : b < 0xE0
  · rw [ite_eq_left h8, ite_eq_left h8]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : b < 0xF0
  · rw [ite_eq_left h9, ite_eq_left h9]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : b < 0xF5
  · rw [ite_eq_left h10, ite_eq_left h10]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h10, ite_eq_right h10]; exact bare_print _ v

/-- The byte after an ESC reads nothing `bare` blanks, RIS among them, -/
theorem bareAlike_stepEsc (b : UInt8) : BareAlike (·.stepEsc b) := by
  intro v
  unfold Vt.stepEsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact (bare_saveCursor.comp (bare_setPstate _) v).1
      | exact (bare_restoreCursor.comp (bare_setPstate _) v).1
      | exact (bare_lineFeed.comp (bare_setPstate _) v).1
      | exact ((bare_carriageReturn.comp bare_lineFeed).comp (bare_setPstate _) v).1
      | exact (bare_reverseIndex.comp (bare_setPstate _) v).1
      | exact (bare_cancel _ v).1
      | exact (bare_high _ _ v).1
      | exact (bare_ctl _ v).1

/-- …and keeps what XTSAVE saved unless it is RIS's `c`. -/
theorem bare_stepEsc (b : UInt8) (h : fold b ≠ 0x63) : Bare (·.stepEsc b) := by
  intro v
  unfold Vt.stepEsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_saveCursor.comp (bare_setPstate _) v
      | exact bare_restoreCursor.comp (bare_setPstate _) v
      | exact bare_lineFeed.comp (bare_setPstate _) v
      | exact (bare_carriageReturn.comp bare_lineFeed).comp (bare_setPstate _) v
      | exact bare_reverseIndex.comp (bare_setPstate _) v
      | exact bare_cancel _ v
      | exact bare_high _ _ v
      | exact bare_ctl _ v
      | exact absurd ‹fold b = 0x63› h

theorem bare_stepEscInter (i b : UInt8) : Bare (·.stepEscInter i b) := by
  intro v
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_cancel _ v
      | exact bare_high _ _ v
      | exact bare_ctl _ v

theorem bare_csiInterEnd (s : CsiState) (final : UInt8) : Bare (·.csiInterEnd s final) := by
  intro v
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- A byte inside a control sequence is bare unless it ends a dispatch that is not tame. -/
theorem bare_stepCsi (s : CsiState) (b : UInt8) (h : Tame s (fold b)) : Bare (·.stepCsi s b) := by
  unfold Vt.stepCsi
  dsimp only
  refine Bare.ite (fun _ => bare_cancel _) fun _ => Bare.ite (fun _ => bare_high _ _) fun _ => ?_
  refine Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => ?_
  refine Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => ?_
  refine Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => ?_
  refine
    Bare.ite
      (fun _ =>
        Bare.ite (fun _ => bare_csiInterEnd _ _) fun hi => bare_csiFinish _ _ h (by simpa using hi))
      fun _ => ?_
  refine Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => Bare.ite (fun _ _ => ⟨rfl, rfl⟩) fun _ => ?_
  exact Bare.ite (fun _ => bare_ctl _) fun _ _ => ⟨rfl, rfl⟩

/-- A byte inside a control sequence keeps what XTSAVE saved unless it ends an XTSAVE. -/
theorem slots_stepCsi (s : CsiState) (b : UInt8) (h : Spares s (fold b)) :
    KeepsSlots (·.stepCsi s b) := by
  unfold Vt.stepCsi
  dsimp only
  refine
    KeepsSlots.ite (fun _ => (bare_cancel _).keeps) fun _ =>
      KeepsSlots.ite (fun _ => (bare_high _ _).keeps) fun _ => ?_
  refine KeepsSlots.ite (fun _ _ => rfl) fun _ => KeepsSlots.ite (fun _ _ => rfl) fun _ => ?_
  refine KeepsSlots.ite (fun _ _ => rfl) fun _ => KeepsSlots.ite (fun _ _ => rfl) fun _ => ?_
  refine KeepsSlots.ite (fun _ _ => rfl) fun _ => ?_
  refine
    KeepsSlots.ite
      (fun _ =>
        KeepsSlots.ite (fun _ => (bare_csiInterEnd _ _).keeps) fun hi =>
          slots_csiFinish _ _ h (by simpa using hi))
      fun _ => ?_
  refine KeepsSlots.ite (fun _ _ => rfl) fun _ => KeepsSlots.ite (fun _ _ => rfl) fun _ => ?_
  exact KeepsSlots.ite (fun _ => (bare_ctl _).keeps) fun _ _ => rfl

theorem bare_oscEscape (acc : Array UInt8) (b : UInt8) (h : fold b ≠ 0x63) :
    Bare (·.oscEscape acc b) := by
  intro v
  unfold Vt.oscEscape
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_oscFinish _ v
      | exact bare_ctl _ v
      | exact bare_high _ _ v
      | exact (bare_setPstate _).comp (bare_stepEsc _ h) v

theorem bare_stepOsc (acc : Array UInt8) (e : Bool) (b : UInt8) (h : e = true → fold b ≠ 0x63) :
    Bare (·.stepOsc acc e b) := by
  have h' : e = true → fold (fold b) ≠ 0x63 := by
    rw [fold_fold]; exact h
  intro v
  unfold Vt.stepOsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_oscFinish _ v
      | exact bare_cancel _ v
      | exact bare_oscEscape _ _ (h' ‹e = true›) v

theorem bare_strEscape (sos : Bool) (b : UInt8) (h : fold b ≠ 0x63) : Bare (·.strEscape sos b) := by
  intro v
  unfold Vt.strEscape
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_ctl _ v
      | exact bare_high _ _ v
      | exact (bare_setPstate _).comp (bare_stepEsc _ h) v

theorem bare_stepStr (sos e : Bool) (b : UInt8) (h : e = true → fold b ≠ 0x63) :
    Bare (·.stepStr sos e b) := by
  have h' : e = true → fold (fold b) ≠ 0x63 := by
    rw [fold_fold]; exact h
  intro v
  unfold Vt.stepStr
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | (constructor <;> rfl)
      | exact bare_cancel _ v
      | exact bare_strEscape _ _ (h' ‹e = true›) v
      | exact bare_ctl _ v

/-- Whether a byte continues the decoder's character reads only the decoder. -/
theorem fits_bare (v : Vt) (b : UInt8) : (bare v).fits b = v.fits b := rfl

theorem bare_abortUtf8 (b : UInt8) : Bare (·.abortUtf8 b) := by
  intro v
  unfold Vt.abortUtf8
  dsimp only
  rw [fits_bare]
  split
  · exact bare_print _ _
  · exact ⟨rfl, rfl⟩

/-- A held C1 byte's resumption reads only the parser, -/
theorem resume_bare (v : Vt) (b : UInt8) : (bare v).resume b = bare (v.resume b) := by
  unfold Vt.resume
  have hp : (bare v).pstate = v.pstate := rfl
  rw [hp]
  split <;> rfl

/-- …and keeps what XTSAVE saved. -/
theorem slots_resume (v : Vt) (b : UInt8) : (v.resume b).slots = v.slots := by
  unfold Vt.resume
  split <;> rfl

/-- A step's settling writes only REP's character, -/
theorem bare_settle (p : Bool) (w : Vt) : bare (Vt.settle p w) = bare w := rfl

/-- …and keeps what XTSAVE saved. -/
theorem slots_settle (p : Bool) (w : Vt) : (Vt.settle p w).slots = w.slots := rfl

/-- The byte `b` is no RIS's `c` from `v`: once a C1 byte `v` holds meets it, after an ESC, alone or
a string's (`escAt`), it reads as no `c`. -/
abbrev Unreset (v : Vt) (b : UInt8) : Prop := escAt (v.resume b).pstate = true → fold b ≠ 0x63

/-- After an ESC alone, such a byte is no `c`, -/
theorem Unreset.esc {v : Vt} {b : UInt8} (h : Unreset v b) (hp : (v.resume b).pstate = .esc) :
    fold b ≠ 0x63 := h ((congrArg escAt hp).trans rfl)

/-- …nor after an OSC's ESC, -/
theorem Unreset.osc {v : Vt} {b : UInt8} {acc : Array UInt8} {e : Bool} (h : Unreset v b)
    (hp : (v.resume b).pstate = .osc acc e) : e = true → fold b ≠ 0x63 := fun he =>
  h ((congrArg escAt hp).trans he)

/-- …nor after a string's. -/
theorem Unreset.str {v : Vt} {b : UInt8} {sos e : Bool} (h : Unreset v b)
    (hp : (v.resume b).pstate = .str sos e) : e = true → fold b ≠ 0x63 := fun he =>
  h ((congrArg escAt hp).trans he)

/-- The byte `b` is tame from `v`: once a C1 byte `v` holds meets it, it ends no dispatch from a
control sequence `v` holds that is not tame, and no RIS (`Unreset`). -/
abbrev TameAt (v : Vt) (b : UInt8) : Prop :=
  (∀ s, (v.resume b).pstate = .csi s → Tame s (fold b)) ∧ Unreset v b

/-- **A tame step reads nothing `bare` blanks**, -/
theorem bare_step {v : Vt} {b : UInt8} (h : TameAt v b) :
    bare (v.step b) = bare ((bare v).step b) := by
  unfold Vt.step
  refine (bare_settle _ _).trans (Eq.trans ?_ (bare_settle _ _).symm)
  rw [resume_bare]
  simp only [ps_abortUtf8]
  split
  all_goals
    with_reducible
      first
      | exact ((bare_abortUtf8 b).comp (bare_stepGround b) (v.resume b)).1
      | exact ((bare_abortUtf8 b).comp (bare_stepEsc b (h.2.esc ‹_›)) (v.resume b)).1
      | exact ((bare_abortUtf8 b).comp (bare_stepEscInter _ b) (v.resume b)).1
      | exact ((bare_abortUtf8 b).comp (bare_stepCsi _ b (h.1 _ ‹_›)) (v.resume b)).1
      | exact ((bare_abortUtf8 b).comp (bare_stepOsc _ _ b (h.2.osc ‹_›)) (v.resume b)).1
      | exact ((bare_abortUtf8 b).comp (bare_stepStr _ _ b (h.2.str ‹_›)) (v.resume b)).1
      | exact ((bare_abortUtf8 b).comp (bare_setPstate _) (v.resume b)).1

/-- The byte `b` keeps what XTSAVE saved from `v`: once a C1 byte `v` holds meets it, it ends no
XTSAVE from a control sequence `v` holds, and no RIS (`Unreset`). -/
abbrev SparesAt (v : Vt) (b : UInt8) : Prop :=
  (∀ s, (v.resume b).pstate = .csi s → Spares s (fold b)) ∧ Unreset v b

/-- A tame byte keeps what XTSAVE saved. -/
theorem TameAt.spares {v : Vt} {b : UInt8} (h : TameAt v b) : SparesAt v b :=
  ⟨fun s hs => (h.1 s hs).spares, h.2⟩

/-- **A step that ends no XTSAVE nor RIS keeps what XTSAVE saved.** -/
theorem slots_step {v : Vt} {b : UInt8} (h : SparesAt v b) : (v.step b).slots = v.slots := by
  rw [← slots_resume v b]
  unfold Vt.step
  refine (slots_settle _ _).trans ?_
  simp only [ps_abortUtf8]
  split
  all_goals
    with_reducible
      first
      | exact ((bare_abortUtf8 b).comp (bare_stepGround b) (v.resume b)).2
      | exact ((bare_abortUtf8 b).comp (bare_stepEsc b (h.2.esc ‹_›)) (v.resume b)).2
      | exact ((bare_abortUtf8 b).comp (bare_stepEscInter _ b) (v.resume b)).2
      | exact (slots_stepCsi _ b (h.1 _ ‹_›) _).trans ((bare_abortUtf8 b).keeps (v.resume b))
      | exact ((bare_abortUtf8 b).comp (bare_stepOsc _ _ b (h.2.osc ‹_›)) (v.resume b)).2
      | exact ((bare_abortUtf8 b).comp (bare_stepStr _ _ b (h.2.str ‹_›)) (v.resume b)).2
      | exact ((bare_abortUtf8 b).comp (bare_setPstate _) (v.resume b)).2

/-- Two terminals bare alike are in the same parser state, -/
theorem ps_of_bare {x y : Vt} (h : bare x = bare y) : x.pstate = y.pstate :=
  (congrArg VtRec.pstate h : (bare x).pstate = (bare y).pstate)

/-- …so that a byte tame from one is tame from the other. -/
theorem TameAt.of_bare {x y : Vt} (h : bare x = bare y) {b : UInt8} (hb : TameAt x b) :
    TameAt y b := by
  have e : (x.resume b).pstate = (y.resume b).pstate := by
    have := congrArg (·.resume b) h
    simp only [resume_bare] at this
    exact ps_of_bare this
  exact ⟨fun s hs => hb.1 s (e.trans hs), fun he => hb.2 ((congrArg escAt e).trans he)⟩

/-- Two terminals bare alike step alike at a tame byte. -/
theorem bare_step_congr {x y : Vt} (h : bare x = bare y) {b : UInt8} (hb : TameAt x b) :
    bare (x.step b) = bare (y.step b) := by rw [bare_step hb, bare_step (hb.of_bare h), h]

/-- Output each of whose bytes is tame from where the bytes before it leave the terminal. -/
def TameFeed : Vt → List UInt8 → Prop
  | _, [] => True
  | v, b :: bs => TameAt v b ∧ TameFeed (v.step b) bs

/-- Tame output, split. -/
theorem tameFeed_append :
    ∀ (v : Vt) (a b : List UInt8), TameFeed v (a ++ b) ↔ TameFeed v a ∧ TameFeed (v.feed a) b
  | v, [], b => by simp [TameFeed, Vt.feed]
  | v, x :: a, b => by
    show (TameAt v x ∧ TameFeed (v.step x) (a ++ b)) ↔ (TameAt v x ∧ TameFeed (v.step x) a) ∧ _
    rw [tameFeed_append (v.step x) a b, feed_cons]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Output tame from one of two terminals bare alike is tame from the other. -/
theorem TameFeed.of_bare :
    ∀ {bs : List UInt8} {x y : Vt}, bare x = bare y → TameFeed x bs → TameFeed y bs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨hb, hbs⟩ => ⟨hb.of_bare h, TameFeed.of_bare (bare_step_congr h hb) hbs⟩

/-- **Two terminals bare alike stay bare alike under tame output.** -/
theorem bare_feed :
    ∀ (bs : List UInt8) {x y : Vt},
      bare x = bare y → TameFeed x bs → bare (x.feed bs) = bare (y.feed bs)
  | [], _, _, h, _ => h
  | b :: bs, x, y, h, ⟨hb, hbs⟩ => by
    rw [feed_cons, feed_cons]
    exact bare_feed bs (bare_step_congr h hb) hbs

/-- Output each of whose bytes keeps what XTSAVE saved from where the bytes before it leave the
terminal. -/
def SparesFeed : Vt → List UInt8 → Prop
  | _, [] => True
  | v, b :: bs => SparesAt v b ∧ SparesFeed (v.step b) bs

/-- Output that keeps what XTSAVE saved, split. -/
theorem sparesFeed_append :
    ∀ (v : Vt) (a b : List UInt8), SparesFeed v (a ++ b) ↔ SparesFeed v a ∧ SparesFeed (v.feed a) b
  | v, [], b => by simp [SparesFeed, Vt.feed]
  | v, x :: a, b => by
    show
      (SparesAt v x ∧ SparesFeed (v.step x) (a ++ b)) ↔ (SparesAt v x ∧ SparesFeed (v.step x) a) ∧ _
    rw [sparesFeed_append (v.step x) a b, feed_cons]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Tame output keeps what XTSAVE saved. -/
theorem TameFeed.spares : ∀ {v : Vt} {bs : List UInt8}, TameFeed v bs → SparesFeed v bs
  | _, [], _ => trivial
  | _, _ :: _, ⟨h, hs⟩ => ⟨h.spares, TameFeed.spares hs⟩

/-- **Output that ends no XTSAVE nor RIS keeps what XTSAVE saved.** -/
theorem slots_feed : ∀ (bs : List UInt8) (v : Vt), SparesFeed v bs → (v.feed bs).slots = v.slots
  | [], _, _ => rfl
  | b :: bs, v, ⟨hb, hbs⟩ => by rw [feed_cons, slots_feed bs (v.step b) hbs, slots_step hb]

/-- A byte read as no XTSAVE final byte nor RIS's `c` keeps what XTSAVE saved, -/
theorem sparesAt_of_fold {v : Vt} {b : UInt8} (h : fold b ≠ 0x73) (h' : fold b ≠ 0x63) :
    SparesAt v b := ⟨fun _ _ _ _ e => absurd e h, fun _ => h'⟩

/-- …and so does output of no such byte, from any state. -/
theorem sparesFeed_of_fold :
    ∀ {v : Vt} {bs : List UInt8}, (∀ b ∈ bs, fold b ≠ 0x73 ∧ fold b ≠ 0x63) → SparesFeed v bs
  | _, [], _ => trivial
  | _, b :: _, h =>
    have hb := h b List.mem_cons_self
    ⟨sparesAt_of_fold hb.1 hb.2, sparesFeed_of_fold fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- A byte from a terminal holding no control sequence, even behind a C1 byte, and no RIS's `c`,
is tame. -/
theorem tameAt_of_ps {v : Vt} {b : UInt8} (h : ∀ s, (v.resume b).pstate ≠ .csi s)
    (h' : Unreset v b) : TameAt v b := ⟨fun s hs => absurd hs (h s), h'⟩

/-- A byte read as no REP, XTRESTORE or XTSAVE final byte nor RIS's `c` is tame. -/
theorem tameAt_of_fold {v : Vt} {b : UInt8} (h1 : fold b ≠ 0x62) (h2 : fold b ≠ 0x72)
    (h3 : fold b ≠ 0x73) (h4 : fold b ≠ 0x63) : TameAt v b :=
  ⟨fun _ _ _ _ => ⟨fun e => absurd e h1, fun e => by rcases e with e | e <;> contradiction⟩,
    fun _ => h4⟩

/-- Output of no REP, XTRESTORE or XTSAVE final byte nor RIS's `c` is tame from any state. -/
theorem tameFeed_of_fold :
    ∀ {v : Vt} {bs : List UInt8},
      (∀ b ∈ bs, fold b ≠ 0x62 ∧ fold b ≠ 0x72 ∧ fold b ≠ 0x73 ∧ fold b ≠ 0x63) → TameFeed v bs
  | _, [], _ => trivial
  | _, b :: _, h =>
    have hb := h b List.mem_cons_self
    ⟨tameAt_of_fold hb.1 hb.2.1 hb.2.2.1 hb.2.2.2,
      tameFeed_of_fold fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- A held C1 byte is all a byte resumes: from any other state it reads the state as it is. -/
theorem resume_of {v : Vt} (h : ∀ p, v.pstate ≠ .c1 p) (b : UInt8) : v.resume b = v := by
  unfold Vt.resume
  split
  · rename_i p hp
    exact absurd hp (h p)
  · rfl

/-- A byte from a terminal in no control sequence nor C1 byte, and no RIS's `c`, is tame. -/
theorem tameAt_of_not_csi {v : Vt} {b : UInt8} (h : ∀ s, v.pstate ≠ .csi s)
    (hc : ∀ p, v.pstate ≠ .c1 p) (he : escAt v.pstate = true → fold b ≠ 0x63) : TameAt v b := by
  have e := resume_of hc b
  refine ⟨fun s hs => ?_, fun hs => he ?_⟩
  · rw [e] at hs
    exact absurd hs (h s)
  · rwa [e] at hs

end Terminal.Vt
