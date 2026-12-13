module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Unread

/-! # The rows output pushes onto the history

A step of the emulator pushes rows onto the history and never reads it, so the rows it pushes
depend only on what later output reads of the terminal (`readable`): fed to a terminal and to one
`alike` it, which differs only in its history, title, bell and mouse mode, a step pushes the same
rows onto both histories (`Pushes`). One byte pushes at most 1000, the most a scroll up of the
whole screen does (`Pushes.step`), fewer than the ring holds, so a byte added rows to the history
exactly when it pushed some, at the cap too. Each operation is shown to push its rows, bottom up
from the record updates to `step`, as `Grows` is shown in `Terminal/Proofs/Vt/History.lean`;
`Pushed` is opaque so that `split` takes both sides of one down the same branch.

A terminal of one cell to which line feeds fill the history (`feed_lineFeeds_cell`) is the
history at its cap the kill of `lines_pushed` that counts rows needs. -/

namespace Terminal.Vt

/-- `v` with another history, title, bell and mouse mode: a terminal later output reads the same
of (`eq_alike`). -/
abbrev alike (v : Vt) (r : Ring) (t : String) (bl : Bool) (m : Nat) : Vt :=
  { v with
    sb := r, title := t, bell := bl, modes := { v.modes with mouse := m } }

/-- Two terminals later output reads the same of are alike. -/
theorem eq_alike {x y : Vt} (h : readable x = readable y) :
    x = alike y x.sb x.title x.bell x.modes.mouse :=
  calc
    x = alike (readable x) x.sb x.title x.bell x.modes.mouse := rfl
    _ = alike (readable y) x.sb x.title x.bell x.modes.mouse := by rw [h]
    _ = alike y x.sb x.title x.bell x.modes.mouse := rfl

/-- `x` holds `v`'s history and `y` the history `r`, each with the same at most `n` rows pushed
onto it. -/
def Pushed (n : Nat) (v : Vt) (r : Ring) (x y : Vt) : Prop :=
  ∃ rows : List Row,
    rows.length ≤ n ∧ x.sb = rows.foldl Ring.push v.sb ∧ y.sb = rows.foldl Ring.push r

/-- `f` pushes at most `n` rows onto `v`'s history, and the same rows onto the history of every
terminal alike `v`. -/
abbrev Pushes (f : Vt → Vt) (n : Nat) (v : Vt) : Prop :=
  ∀ r t bl m, Pushed n v r (f v) (f (alike v r t bl m))

/-- Two terminals whose histories were kept pushed nothing. -/
theorem Pushed.none {x y : Vt} {n : Nat} {v : Vt} {r : Ring} (h1 : x.sb = v.sb) (h2 : y.sb = r) :
    Pushed n v r x y := ⟨[], Nat.zero_le _, h1, h2⟩

namespace Pushes

/-- An operation that keeps every history pushes nothing. -/
theorem keep {f : Vt → Vt} {n : Nat} {v : Vt} (h : ∀ w, (f w).sb = w.sb) : Pushes f n v :=
  fun _ _ _ _ => Pushed.none (h _) (h _)

theorem mono {f : Vt → Vt} {m n : Nat} {v : Vt} (h : Pushes f m v) (hmn : m ≤ n) : Pushes f n v :=
  fun r t bl k =>
  let ⟨rows, hl, e1, e2⟩ := h r t bl k
  ⟨rows, Nat.le_trans hl hmn, e1, e2⟩

/-- Pushes compose: what `f` leaves of two terminals alike is alike (`Respects`). -/
theorem comp {f g : Vt → Vt} {m n : Nat} {v : Vt} (hf : Pushes f m v) (hr : Respects f)
    (hg : Pushes g n (f v)) : Pushes (fun w => g (f w)) (m + n) v := by
  intro r t bl k
  obtain ⟨rf, lf, ef, af⟩ := hf r t bl k
  have he :
    f (alike v r t bl k) =
      alike (f v) (f (alike v r t bl k)).sb (f (alike v r t bl k)).title (f (alike v r t bl k)).bell
        (f (alike v r t bl k)).modes.mouse :=
    eq_alike (by rw [hr (alike v r t bl k), ← hr v])
  obtain ⟨rg, lg, eg, ag⟩ :=
    hg (f (alike v r t bl k)).sb (f (alike v r t bl k)).title (f (alike v r t bl k)).bell
      (f (alike v r t bl k)).modes.mouse
  have hl : (rf ++ rg).length ≤ m + n := by
    rw [List.length_append]
    omega
  refine ⟨rf ++ rg, hl, ?_, ?_⟩
  · show (g (f v)).sb = _
    rw [eg, ef, List.foldl_append]
  · show (g (f (alike v r t bl k))).sb = _
    rw [congrArg (fun w => (g w).sb) he, ag, af, List.foldl_append]

/-! ## Operations that keep the history -/

theorem sb_foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, (f w a).sb = w.sb) :
    ∀ (l : List α) (w : Vt), (l.foldl f w).sb = w.sb
  | [], _ => rfl
  | a :: l, w => (sb_foldl hf l (f w a)).trans (hf w a)

theorem sb_setCol (w : Vt) (x : Nat) : (w.setCol x).sb = w.sb := by rw [frame_setCol]

theorem sb_moveTo (w : Vt) (x y : Nat) : (w.moveTo x y).sb = w.sb := by rw [frame_moveTo]

theorem sb_eraseLine (w : Vt) (m : Nat) : (w.eraseLine m).sb = w.sb := by rw [frame_eraseLine]

theorem sb_insertLines (w : Vt) (n : Nat) : (w.insertLines n).sb = w.sb := by rw [frame_insertLines]

theorem sb_deleteLines (w : Vt) (n : Nat) : (w.deleteLines n).sb = w.sb := by rw [frame_deleteLines]

theorem sb_eraseChars (w : Vt) (n : Nat) : (w.eraseChars n).sb = w.sb := by
  unfold Vt.eraseChars; rw [frame_eraseRowSpan]

theorem sb_applySgr (w : Vt) (ps : List (Nat × Bool)) : (w.applySgr ps).sb = w.sb := by
  rw [frame_applySgr]

theorem sb_tab (w : Vt) : w.tab.sb = w.sb := by rw [frame_tab]

theorem sb_backTab (w : Vt) : w.backTab.sb = w.sb := by rw [frame_backTab]

theorem sb_backspace (w : Vt) : w.backspace.sb = w.sb := by rw [frame_backspace]

theorem sb_scrollDown (w : Vt) : w.scrollDown.sb = w.sb := by
  unfold Vt.scrollDown; rw [frame_scrollDownIn]

theorem sb_reverseIndex (w : Vt) : w.reverseIndex.sb = w.sb := by rw [frame_reverseIndex]

/-- Every erase of the screen but `ED 3` keeps the history. -/
theorem sb_eraseScreen (w : Vt) (m : Nat) (hm : m ≠ 3) : (w.eraseScreen m).sb = w.sb := by
  rw [frame_eraseScreen]; simp [hm]

theorem sb_setMode (w : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    (w.setMode priv n on).sb = w.sb := by
  unfold Vt.setMode
  repeat' split
  all_goals
    first
    | rfl
    | rw [frame_moveTo]
    | rw [frame_enterAlt]
    | rw [frame_leaveAlt]

theorem sb_setModes (w : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    (w.setModes priv ps on).sb = w.sb :=
  sb_foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on) (fun w _ => sb_setMode w _ _ _) ps
    w

theorem sb_repeatAtMost (w : Vt) (cap count : Nat) {f : Vt → Vt} (hf : ∀ x, (f x).sb = x.sb) :
    (w.repeatAtMost cap count f).sb = w.sb :=
  sb_foldl (f := fun x (_ : Nat) => f x) (fun x _ => hf x) _ w

theorem sb_printMark (w : Vt) (ch : Char) : (w.printMark ch).sb = w.sb := by rw [frame_printMark]

theorem sb_oscFinish (w : Vt) (acc : Array UInt8) : (w.oscFinish acc).sb = w.sb := by
  rw [frame_oscFinish]

theorem setPstate (p : PState) (v : Vt) : Pushes ({ · with pstate := p }) 0 v := keep fun _ => rfl

theorem carriageReturn (v : Vt) : Pushes Vt.carriageReturn 0 v := keep fun _ => rfl

theorem printShift (v : Vt) (w : Nat) : Pushes (·.printShift w) 0 v :=
  keep fun x => by rw [frame_printShift]

theorem printPut (v : Vt) (ch : Char) (w : Nat) : Pushes (·.printPut ch w) 0 v :=
  keep fun x => by rw [frame_printPut]

theorem printAdvance (v : Vt) (w : Nat) : Pushes (·.printAdvance w) 0 v :=
  keep fun x => by rw [frame_printAdvance]

theorem abortUtf8 (v : Vt) (b : UInt8) : Pushes (·.abortUtf8 b) 0 v := by
  intro r t bl m
  unfold Vt.abortUtf8
  dsimp only
  split <;> exact Pushed.none rfl rfl

theorem stepEscInter (v : Vt) (i b : UInt8) : Pushes (·.stepEscInter i b) 0 v :=
  keep fun w => by rw [frame_stepEscInter]

theorem stepStr (v : Vt) (e : Bool) (b : UInt8) : Pushes (·.stepStr e b) 0 v :=
  keep fun w => by rw [frame_stepStr]

theorem stepOsc (v : Vt) (acc : Array UInt8) (e : Bool) (b : UInt8) :
    Pushes (·.stepOsc acc e b) 0 v :=
  keep fun w => by
    unfold Vt.stepOsc
    repeat' split
    all_goals
      first
      | rfl
      | exact sb_oscFinish _ _

/-! ## Operations that push -/

/-- A scroll up of the whole main screen pushes its top row. -/
theorem scrollUpIn (v : Vt) (t b : Nat) (a : Bool) : Pushes (·.scrollUpIn t b a) 1 v := by
  intro r ti bl m
  unfold Vt.scrollUpIn
  dsimp only
  split
  · exact ⟨[v.getRow t], by simp, rfl, rfl⟩
  · exact Pushed.none rfl rfl

theorem scrollUp (v : Vt) : Pushes Vt.scrollUp 1 v := scrollUpIn v v.top v.bot true

theorem lineFeed (v : Vt) : Pushes Vt.lineFeed 1 v := by
  intro r t bl m
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact scrollUp _ r t bl m
  · split <;> exact Pushed.none rfl rfl

theorem crlf (v : Vt) : Pushes (fun w => w.carriageReturn.lineFeed) 1 v :=
  (carriageReturn v).comp respects_carriageReturn (lineFeed _)

theorem printWrap (v : Vt) : Pushes Vt.printWrap 1 v := by
  intro r t bl m
  unfold Vt.printWrap
  split
  · exact crlf v r t bl m
  · exact Pushed.none rfl rfl

theorem printWideWrap (v : Vt) (w : Nat) : Pushes (·.printWideWrap w) 1 v := by
  intro r t bl m
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact crlf v r t bl m
  · exact Pushed.none rfl rfl

/-- A print wraps at most twice: a pending wrap, then a wide character at the margin. -/
theorem print (v : Vt) (ch : Char) : Pushes (·.print ch) 2 v := by
  intro r t bl m
  unfold Vt.print Vt.printChar
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact Pushed.none (sb_printMark _ _) (sb_printMark _ _)
      |
        exact
          ((printWrap v).comp respects_printWrap
              ((printWideWrap _ _).comp (respects_printWideWrap _)
                ((printShift _ _).comp (respects_printShift _)
                  ((printPut _ _ _).comp (respects_printPut _ _) (printAdvance _ _)))))
            r t bl m

theorem acceptChar (v : Vt) (n : Nat) : Pushes (·.acceptChar n) 2 v := by
  intro r t bl m
  unfold Vt.acceptChar
  split <;> exact print v _ r t bl m

theorem ctl (v : Vt) (b : UInt8) : Pushes (·.ctl b) 1 v := by
  intro r t bl m
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | exact Pushed.none rfl rfl
      | exact Pushed.none (sb_backspace _) (sb_backspace _)
      | exact Pushed.none (sb_tab _) (sb_tab _)
      | exact lineFeed v r t bl m

theorem foldl {α : Type} {f : Vt → α → Vt} {n : Nat} (hf : ∀ w a, Pushes (f · a) n w)
    (hr : ∀ a, Respects (f · a)) : ∀ (l : List α) (v : Vt), Pushes (l.foldl f ·) (n * l.length) v
  | [], _ => keep fun _ => rfl
  | a :: l, v =>
    ((hf v a).comp (hr a) (foldl hf hr l (f v a))).mono
      (by
        simp only [List.length_cons, Nat.mul_succ]; omega)

theorem repeatAtMost {f : Vt → Vt} (hf : ∀ w, Pushes f 1 w) (hr : Respects f) (cap count : Nat)
    (v : Vt) : Pushes (·.repeatAtMost cap count f) (min count cap) v :=
  (foldl (f := fun w (_ : Nat) => f w) (fun w _ => hf w) (fun _ => hr) (List.range (min count cap))
        v).mono
    (by simp)

/-- A dispatch pushes at most 1000 rows, as many as a scroll up of the whole screen, unless it is
an `ED` whose first parameter is 3. -/
theorem csiDispatch {v : Vt} (h : Good v) (s : CsiState) (final : UInt8)
    (hsafe : final = 0x4A → s.ignore = false → s.arg 0 0 ≠ 3) :
    Pushes (·.csiDispatch s final) 1000 v := by
  intro r t bl m
  unfold Vt.csiDispatch
  split
  · exact Pushed.none rfl rfl
  · next hi =>
      have hi' : s.ignore = false := (CsiState.of_gate hi).1
      dsimp only
      split
      -- `ED`, the eleventh final, is the one dispatch that may erase the history, and `SU`, the
      -- sixteenth, the one that pushes
      case h_11 =>
        exact Pushed.none (sb_eraseScreen _ _ (hsafe rfl hi')) (sb_eraseScreen _ _ (hsafe rfl hi'))
      case h_16 =>
        have := h.botLt
        have := h.rowsLe
        exact (repeatAtMost scrollUp respects_scrollUp _ _ v).mono (by omega) r t bl m
      all_goals
        repeat' split
        all_goals
          with_reducible
            first
            | exact Pushed.none rfl rfl
            | exact Pushed.none (sb_setCol _ _) (sb_setCol _ _)
            | exact Pushed.none (sb_moveTo _ _ _) (sb_moveTo _ _ _)
            | exact Pushed.none (sb_eraseLine _ _) (sb_eraseLine _ _)
            | exact Pushed.none (sb_insertLines _ _) (sb_insertLines _ _)
            | exact Pushed.none (sb_deleteLines _ _) (sb_deleteLines _ _)
            | exact Pushed.none (sb_eraseChars _ _) (sb_eraseChars _ _)
            | exact Pushed.none (sb_applySgr _ _) (sb_applySgr _ _)
            | exact Pushed.none (sb_setModes _ _ _ _) (sb_setModes _ _ _ _)
            | exact Pushed.none (sb_repeatAtMost _ _ _ sb_tab) (sb_repeatAtMost _ _ _ sb_tab)
            |
              exact
                Pushed.none (sb_repeatAtMost _ _ _ sb_backTab) (sb_repeatAtMost _ _ _ sb_backTab)
            |
              exact
                Pushed.none (sb_repeatAtMost _ _ _ sb_scrollDown)
                  (sb_repeatAtMost _ _ _ sb_scrollDown)

/-- A final byte dispatches the first parameter its collector held. -/
theorem csiFinish {v : Vt} (h : Good v) (s : CsiState) (final : UInt8)
    (hsafe : final = 0x4A → ¬Grows.Dangerous s) : Pushes (·.csiFinish s final) 1000 v := by
  intro r t bl m
  unfold Vt.csiFinish
  dsimp only
  refine
    ((csiDispatch h _ _ fun hf hi h3 => hsafe hf ?_).comp (respects_csiDispatch _ _)
          (setPstate _ _)).mono
      (by omega) r t bl m
  have h3' := Grows.arg_three h3
  revert hi h3'
  split
  · split
    · intro hi; simp at hi
    · intro _ h3'
      unfold Grows.Dangerous
      rcases Grows.getD_push_zero _ _ h3' with h | h
      · exact Or.inl h
      · exact
          Or.inr
            (by
              simp at h; omega)
  · split
    · next hnil =>
        intro _ h3'
        have : s.params = #[] := by
          rw [← Array.toList_inj]; simpa using hnil
        simp [this] at h3'
    · intro _ h3'
      exact Grows.dangerous_csiPush false (Or.inl h3')

theorem stepGround (v : Vt) (b : UInt8) : Pushes (·.stepGround b) 2 v := by
  intro r t bl m
  unfold Vt.stepGround
  dsimp only
  -- the branches in order: ESC, a C0 control, DEL, ASCII, an orphan continuation byte, the last
  -- continuation byte, and the rest of UTF-8's lead and continuation bytes
  repeat' split
  · exact Pushed.none rfl rfl
  · exact (ctl v b).mono (by omega) r t bl m
  · exact Pushed.none rfl rfl
  · exact acceptChar v _ r t bl m
  · exact Pushed.none rfl rfl
  · exact
      acceptChar
        { v with
          u8need := 0, u8acc := 0 }
        _ r t bl m
  all_goals exact Pushed.none rfl rfl

theorem stepEsc (v : Vt) (b : UInt8) : Pushes (·.stepEsc b) 1 v := by
  intro r t bl m
  unfold Vt.stepEsc
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact Pushed.none rfl rfl
      | exact Pushed.none (sb_reverseIndex _) (sb_reverseIndex _)
      | exact ((lineFeed v).comp respects_lineFeed (setPstate _ _)) r t bl m
      |
        exact
          ((crlf v).comp (respects_carriageReturn.comp respects_lineFeed) (setPstate _ _)) r t bl m

theorem stepCsi {v : Vt} (h : Good v) (s : CsiState) (b : UInt8)
    (hsafe : b = 0x4A → ¬Grows.Dangerous s) : Pushes (·.stepCsi s b) 1000 v := by
  intro r t bl m
  unfold Vt.stepCsi
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact Pushed.none rfl rfl
      | exact csiFinish h s b hsafe r t bl m
      | exact (ctl v b).mono (by omega) r t bl m

/-- **One byte pushes at most 1000 rows**, the same onto the history of every terminal alike, unless
it is the `J` of a collector whose first parameter may be 3. -/
theorem step {v : Vt} (h : Good v) (b : UInt8)
    (hsafe : ∀ s, v.pstate = .csi s → b = 0x4A → ¬Grows.Dangerous s) :
    Pushes (·.step b) 1000 v := by
  have ha : Good (v.abortUtf8 b) := by
    unfold Vt.abortUtf8
    split
    · exact Good.set_u8 0 0 (by omega) h
    · exact h
  intro r t bl m
  unfold Vt.step
  dsimp only
  simp only [ps_abortUtf8]
  split
  next =>
    exact ((abortUtf8 v b).comp (respects_abortUtf8 b) (stepGround _ b)).mono (by omega) r t bl m
  next => exact ((abortUtf8 v b).comp (respects_abortUtf8 b) (stepEsc _ b)).mono (by omega) r t bl m
  next i _ =>
    exact
      ((abortUtf8 v b).comp (respects_abortUtf8 b) (stepEscInter _ i b)).mono (by omega) r t bl m
  next s heq =>
    exact ((abortUtf8 v b).comp (respects_abortUtf8 b) (stepCsi ha s b (hsafe s heq))) r t bl m
  next acc e _ =>
    exact ((abortUtf8 v b).comp (respects_abortUtf8 b) (stepOsc _ acc e b)).mono (by omega) r t bl m
  next e _ =>
    exact ((abortUtf8 v b).comp (respects_abortUtf8 b) (stepStr _ e b)).mono (by omega) r t bl m

end Pushes

/-! ## A ring at its cap -/

/-- Rows pushed onto a full ring leave it full, its oldest row moved on by as many places. -/
theorem ring_pushAll_full (r : Ring) (h : r.data.size = sbCap) :
    ∀ rows : List Row,
      rows ≠ [] →
        (rows.foldl Ring.push r).data.size = sbCap ∧
          (rows.foldl Ring.push r).start =
            ((if r.start < r.data.size then r.start else 0) + rows.length) % sbCap
  | [], hne => absurd rfl hne
  | row :: rest, _ => by
    have hc : sbCap = 10000 := rfl
    have h1 : (r.push row).data.size = sbCap := by
      unfold Ring.push
      rw [ite_eq_right (by omega)]
      simp [h]
    have h2 :
      (r.push row).start = ((if r.start < r.data.size then r.start else 0) + 1) % sbCap := by
      unfold Ring.push
      rw [ite_eq_right (by omega)]
    show
      (rest.foldl Ring.push (r.push row)).data.size = sbCap ∧
        (rest.foldl Ring.push (r.push row)).start = _
    cases rest with
    | nil => exact ⟨h1, h2⟩
    | cons row'
      rest' =>
      obtain ⟨e1, e2⟩ := ring_pushAll_full (r.push row) h1 (row' :: rest') (List.cons_ne_nil _ _)
      refine ⟨e1, ?_⟩
      rw [e2, h1, h2]
      simp only [List.length_cons, hc]
      split <;> split <;> omega

/-- A ring holds a row once one is pushed onto it, whatever it held. -/
theorem newest_ne_nil {α : Type} (l : List α) : newest sbCap l ≠ [] ↔ l ≠ [] := by
  unfold newest
  have hc : sbCap = 10000 := rfl
  constructor
  · intro h hl
    exact h (by simp [hl])
  · intro hl
    rw [Ne, List.drop_eq_nil_iff]
    have : 0 < l.length := List.length_pos_iff.mpr hl
    omega

/-! ## A history of blank rows -/

/-- A line feed on a terminal of one cell scrolls its blank row into the history. -/
theorem step_lineFeed_cell (R : Ring) :
    Vt.step { Vt.init 1 1 with sb := R } 0x0A =
      { Vt.init 1 1 with sb := R.push (blankRow 1 {}) } := rfl

/-- …so line feeds fill the history of a fresh terminal of one cell with blank rows. -/
theorem feed_lineFeeds_cell (n : Nat) :
    (Vt.init 1 1).feed (List.replicate n 0x0A) =
      { Vt.init 1 1 with sb := (List.replicate n (blankRow 1 {})).foldl Ring.push {} } := by
  induction n with
  | zero => rfl
  | succ n
    ih =>
    rw [List.replicate_succ', feed_append, ih, List.replicate_succ', List.foldl_append]
    exact step_lineFeed_cell _

end Terminal.Vt
