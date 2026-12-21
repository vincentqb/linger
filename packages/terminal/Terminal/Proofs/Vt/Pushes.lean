module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Unread

/-! # The rows output pushes onto the history

A step of the emulator pushes rows onto the history and never reads it, so the rows it pushes depend
only on what later output reads of the terminal (`readable`): fed to a terminal and to one `alike`
it, which differs only in its history, title, bell, mouse mode, saved mouse protocols and history's
counts, a step pushes the same rows onto both histories, and counts them among the first's pushes
(`Pushes`). One byte pushes at most 4004, the most REP's screenful of prints may (`Pushes.rep`)
after the U+FFFD that ends a character cut short, fewer than the ring holds, so a byte added rows to
the history exactly when it pushed some, at the cap too. Each operation is shown to push its rows,
bottom up from the record updates to `step`, as `Grows` is shown in
`Terminal/Proofs/Vt/History.lean`; `Pushed` is opaque so that `split` takes both sides of one down
the same branch.

A terminal of one cell to which line feeds fill the history (`feed_lineFeeds_cell`) is the
history at its cap the kill of `lines_pushed` that counts rows needs. -/

namespace Terminal.Vt

/-- A terminal's mouse mode and the mouse protocols XTSAVE saved, which only each other read. -/
abbrev mice (v : Vt) : Nat × Nat × Nat := (v.modes.mouse, v.slots.mouse, v.slots.x10)

/-- What XTSAVE saved, `sl`, with the mouse protocols `a` and `b` saved for 1000 to 1003 and for
X10's mode (9). It is not reducible, so that a goal over a terminal `alike` another stays small
enough for `split`. -/
def withMice (sl : Slots) (a b : Nat) :
    Slots := { sl with
    mouse := a, x10 := b }

/-- A terminal's counts of the rows pushed onto its history, the rows a grow took back from it and
its erasures whole, which only `step` and a resize write and nothing reads. -/
abbrev counts (v : Vt) : Nat × Nat × Nat := (v.pushed, v.taken, v.erased)

/-- `v` with another history, title, bell, mouse mode, saved mouse protocols and history's counts: a
terminal later output reads the same of (`eq_alike`). -/
abbrev alike (v : Vt) (r : Ring) (t : String) (bl : Bool) (m : Nat × Nat × Nat)
    (c : Nat × Nat × Nat) : Vt :=
  { v with
    sb := r, title := t, bell := bl, modes := { v.modes with mouse := m.1 },
    slots := withMice v.slots m.2.1 m.2.2, pushed := c.1, taken := c.2.1, erased := c.2.2 }

/-- A terminal alike another reads as it does. -/
theorem readable_alike (v : Vt) (r : Ring) (t : String) (bl : Bool) (m c : Nat × Nat × Nat) :
    readable (alike v r t bl m c) = readable v := rfl

/-- Two terminals later output reads the same of are alike. -/
theorem eq_alike {x y : Vt} (h : readable x = readable y) :
    x = alike y x.sb x.title x.bell (mice x) (counts x) :=
  calc
    x = alike (readable x) x.sb x.title x.bell (mice x) (counts x) := rfl
    _ = alike (readable y) x.sb x.title x.bell (mice x) (counts x) := by rw [h]
    _ = alike y x.sb x.title x.bell (mice x) (counts x) := rfl

/-- `x` holds `v`'s history and `y` the history `r`, each with the same at most `n` rows pushed
onto it, each ending as it did, alike them but for how the rows end (`Ring.Like`), and `x` counts
those rows among its pushes, its takes and erasures `v`'s. -/
def Pushed (n : Nat) (v : Vt) (r : Ring) (x y : Vt) : Prop :=
  ∃ rows : List (Row × End),
    rows.length ≤ n ∧
      x.sb.Like (v.sb.pushAll rows) ∧
      y.sb.Like (r.pushAll rows) ∧ counts x = (v.pushed + rows.length, v.taken, v.erased)

/-- `f` pushes at most `n` rows onto `v`'s history, and the same rows onto the history of every
terminal alike `v`, and counts them. -/
abbrev Pushes (f : Vt → Vt) (n : Nat) (v : Vt) : Prop :=
  ∀ r t bl m c, Pushed n v r (f v) (f (alike v r t bl m c))

/-- The counts a terminal's are, one by one. -/
theorem counts_eq {x : Vt} {a b c : Nat} (h : counts x = (a, b, c)) :
    x.pushed = a ∧ x.taken = b ∧ x.erased = c :=
  ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩

/-- Two terminals whose histories were kept pushed nothing. -/
theorem Pushed.none {x y : Vt} {n : Nat} {v : Vt} {r : Ring} (h1 : x.sb = v.sb) (h2 : y.sb = r)
    (h3 : counts x = counts v) : Pushed n v r x y := ⟨[], Nat.zero_le _, .of_eq h1, .of_eq h2, h3⟩

/-- Two terminals whose histories kept their rows pushed nothing. -/
theorem Pushed.like {x y : Vt} {n : Nat} {v : Vt} {r : Ring} (h1 : x.sb.Like v.sb)
    (h2 : y.sb.Like r) (h3 : counts x = counts v) : Pushed n v r x y :=
  ⟨[], Nat.zero_le _, h1, h2, h3⟩

namespace Pushes

/-- An operation that keeps every history and its counts pushes nothing. -/
theorem keep {f : Vt → Vt} {n : Nat} {v : Vt} (h : ∀ w, (f w).sb = w.sb)
    (hc : ∀ w, counts (f w) = counts w) : Pushes f n v := fun _ _ _ _ _ =>
  Pushed.none (h _) (h _) (hc _)

/-- An operation that keeps every history's rows and its counts pushes nothing. -/
theorem keepLike {f : Vt → Vt} {n : Nat} {v : Vt} (h : ∀ w, (f w).sb.Like w.sb)
    (hc : ∀ w, counts (f w) = counts w) : Pushes f n v := fun _ _ _ _ _ =>
  Pushed.like (h _) (h _) (hc _)

theorem mono {f : Vt → Vt} {m n : Nat} {v : Vt} (h : Pushes f m v) (hmn : m ≤ n) : Pushes f n v :=
  fun r t bl k c =>
  let ⟨rows, hl, e1, e2, e3⟩ := h r t bl k c
  ⟨rows, Nat.le_trans hl hmn, e1, e2, e3⟩

/-- Pushes compose: what `f` leaves of two terminals alike is alike (`Respects`). -/
theorem comp {f g : Vt → Vt} {m n : Nat} {v : Vt} (hf : Pushes f m v) (hr : Respects f)
    (hg : Pushes g n (f v)) : Pushes (fun w => g (f w)) (m + n) v := by
  intro r t bl k c
  obtain ⟨rf, lf, ef, af, cf⟩ := hf r t bl k c
  have he :
    f (alike v r t bl k c) =
      alike (f v) (f (alike v r t bl k c)).sb (f (alike v r t bl k c)).title
        (f (alike v r t bl k c)).bell (mice (f (alike v r t bl k c)))
        (counts (f (alike v r t bl k c))) :=
    eq_alike (by rw [hr (alike v r t bl k c), readable_alike, ← hr v])
  obtain ⟨rg, lg, eg, ag, cg⟩ :=
    hg (f (alike v r t bl k c)).sb (f (alike v r t bl k c)).title (f (alike v r t bl k c)).bell
      (mice (f (alike v r t bl k c))) (counts (f (alike v r t bl k c)))
  have hl : (rf ++ rg).length ≤ m + n := by
    rw [List.length_append]
    omega
  obtain ⟨p1, t1, e1⟩ := counts_eq cf
  refine ⟨rf ++ rg, hl, ?_, ?_, ?_⟩
  · show (g (f v)).sb.Like _
    rw [Ring.pushAll_append]
    exact eg.trans (ef.pushAll rg)
  · show (g (f (alike v r t bl k c))).sb.Like _
    rw [congrArg (fun w => (g w).sb) he, Ring.pushAll_append]
    exact ag.trans (af.pushAll rg)
  · show counts (g (f v)) = _
    rw [cg, p1, t1, e1, List.length_append, Nat.add_assoc]

/-! ## Operations that keep the history -/

theorem sb_foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, (f w a).sb = w.sb) :
    ∀ (l : List α) (w : Vt), (l.foldl f w).sb = w.sb
  | [], _ => rfl
  | a :: l, w => (sb_foldl hf l (f w a)).trans (hf w a)

/-! The operations below a step's arms write no count but `scrollUpPush` (`counts_scrollUpPush`)
and `ED 3` (`counts_eraseScreen`). -/

theorem counts_foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, counts (f w a) = counts w) :
    ∀ (l : List α) (w : Vt), counts (l.foldl f w) = counts w
  | [], _ => rfl
  | a :: l, w => (counts_foldl hf l (f w a)).trans (hf w a)

theorem counts_repeatAtMost (w : Vt) (cap count : Nat) {f : Vt → Vt}
    (hf : ∀ x, counts (f x) = counts x) : counts (w.repeatAtMost cap count f) = counts w :=
  counts_foldl (f := fun x (_ : Nat) => f x) (fun x _ => hf x) _ w

theorem counts_setCol (w : Vt) (x : Nat) : counts (w.setCol x) = counts w := by rw [frame_setCol]

theorem counts_moveTo (w : Vt) (x y : Nat) : counts (w.moveTo x y) = counts w := by
  rw [frame_moveTo]

theorem counts_clearPending (w : Vt) : counts w.clearPending = counts w := rfl

theorem counts_eraseLine (w : Vt) (m : Nat) : counts (w.eraseLine m) = counts w := by
  rw [frame_eraseLine]

theorem counts_eraseChars (w : Vt) (n : Nat) : counts (w.eraseChars n) = counts w := rfl

theorem counts_insertChars (w : Vt) (n : Nat) : counts (w.insertChars n) = counts w := rfl

theorem counts_deleteChars (w : Vt) (n : Nat) : counts (w.deleteChars n) = counts w := rfl

theorem counts_applySgr (w : Vt) (ps : List (Nat × Bool)) : counts (w.applySgr ps) = counts w := by
  rw [frame_applySgr]

theorem counts_tab (w : Vt) : counts w.tab = counts w := by rw [frame_tab]

theorem counts_backTab (w : Vt) : counts w.backTab = counts w := by rw [frame_backTab]

theorem counts_backspace (w : Vt) : counts w.backspace = counts w := by rw [frame_backspace]

theorem counts_scrollDown (w : Vt) : counts w.scrollDown = counts w := by
  unfold Vt.scrollDown
  rw [frame_scrollDownIn]

theorem counts_insertLines (w : Vt) (n : Nat) : counts (w.insertLines n) = counts w := by
  rw [frame_insertLines]

theorem counts_deleteLines (w : Vt) (n : Nat) : counts (w.deleteLines n) = counts w := by
  rw [frame_deleteLines]

theorem counts_reverseIndex (w : Vt) : counts w.reverseIndex = counts w := by
  rw [frame_reverseIndex]

theorem counts_unpadAbove (w : Vt) (y : Nat) (on : Bool) : counts (w.unpadAbove y on) = counts w :=
  rfl

/-- `ED` counts an erasure in mode 3 alone. -/
theorem counts_eraseScreen (w : Vt) (m : Nat) :
    counts (w.eraseScreen m) = (w.pushed, w.taken, if m = 3 then w.erased + 1 else w.erased) := by
  rw [frame_eraseScreen]

theorem counts_eraseScreen_ne (w : Vt) (m : Nat) (hm : m ≠ 3) :
    counts (w.eraseScreen m) = counts w := by rw [counts_eraseScreen, ite_eq_right hm]

theorem counts_setMode (w : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    counts (w.setMode priv n on) = counts w := by
  unfold Vt.setMode
  repeat' split
  all_goals
    first
    | rfl
    | rw [frame_moveTo]
    | rw [frame_toAlt]
    | rw [frame_toMain]
    | rw [frame_enterAlt]
    | rw [frame_leaveAltClear]
    | rw [frame_leaveAlt]

theorem counts_setModes (w : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    counts (w.setModes priv ps on) = counts w :=
  counts_foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on)
    (fun w _ => counts_setMode w _ _ _) ps w

theorem counts_restoreMode (w : Vt) (n : Nat) : counts (w.restoreMode n) = counts w := by
  unfold Vt.restoreMode
  split <;> rfl

theorem counts_saveMode (w : Vt) (n : Nat) : counts (w.saveMode n) = counts w := rfl

theorem counts_printMark (w : Vt) (ch : Char) : counts (w.printMark ch) = counts w := by
  rw [frame_printMark]

theorem counts_oscFinish (w : Vt) (acc : Array UInt8) : counts (w.oscFinish acc) = counts w := by
  rw [frame_oscFinish]

theorem counts_csiInterEnd (w : Vt) (s : CsiState) (b : UInt8) :
    counts (w.csiInterEnd s b) = counts w := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

theorem counts_resume (w : Vt) (b : UInt8) : counts (w.resume b) = counts w := by
  unfold Vt.resume
  split <;> rfl

/-- A scroll up counts the row it pushes onto the history. -/
theorem counts_scrollUpPush (v : Vt) (t b : Nat) (a : Bool) (e : End) :
    counts (v.scrollUpPush t b a e) =
      (if (t == 0 && v.altGrid.isNone && a) = true then v.pushed + 1 else v.pushed, v.taken,
        v.erased) := rfl

theorem sb_setCol (w : Vt) (x : Nat) : (w.setCol x).sb = w.sb := by rw [frame_setCol]

theorem sb_moveTo (w : Vt) (x y : Nat) : (w.moveTo x y).sb = w.sb := by rw [frame_moveTo]

/-- An erase in the line keeps the history's rows. -/
theorem like_eraseLine (w : Vt) (m : Nat) : (w.eraseLine m).sb.Like w.sb := by
  rw [frame_eraseLine]; exact Ring.like_ends w.sb _

theorem sb_clearPending (w : Vt) : w.clearPending.sb = w.sb := rfl

/-- ECH keeps the history's rows. -/
theorem like_eraseChars (w : Vt) (n : Nat) : (w.eraseChars n).sb.Like w.sb := ⟨rfl, rfl⟩

/-- ICH keeps the history's rows. -/
theorem like_insertChars (w : Vt) (n : Nat) : (w.insertChars n).sb.Like w.sb := ⟨rfl, rfl⟩

/-- DCH keeps the history's rows. -/
theorem like_deleteChars (w : Vt) (n : Nat) : (w.deleteChars n).sb.Like w.sb := ⟨rfl, rfl⟩

theorem sb_applySgr (w : Vt) (ps : List (Nat × Bool)) : (w.applySgr ps).sb = w.sb := by
  rw [frame_applySgr]

theorem sb_tab (w : Vt) : w.tab.sb = w.sb := by rw [frame_tab]

theorem sb_backTab (w : Vt) : w.backTab.sb = w.sb := by rw [frame_backTab]

theorem sb_backspace (w : Vt) : w.backspace.sb = w.sb := by rw [frame_backspace]

/-- SD keeps the history's rows. -/
theorem like_scrollDown (w : Vt) : w.scrollDown.sb.Like w.sb := like_scrollDownIn w w.top w.bot

/-- Operations that keep the history's rows, one after another, keep them. -/
theorem like_foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, (f w a).sb.Like w.sb) :
    ∀ (l : List α) (w : Vt), (l.foldl f w).sb.Like w.sb
  | [], w => .refl w.sb
  | a :: l, w => (like_foldl hf l (f w a)).trans (hf w a)

/-- An operation that keeps the history's rows, repeated, keeps them. -/
theorem like_repeatAtMost (w : Vt) (cap count : Nat) {f : Vt → Vt} (hf : ∀ x, (f x).sb.Like x.sb) :
    (w.repeatAtMost cap count f).sb.Like w.sb :=
  like_foldl (f := fun x (_ : Nat) => f x) (fun x _ => hf x) _ w

/-- Every erase of the screen but `ED 3` keeps the history's rows. -/
theorem like_eraseScreen (w : Vt) (m : Nat) (hm : m ≠ 3) : (w.eraseScreen m).sb.Like w.sb := by
  rw [frame_eraseScreen, ite_eq_right hm]; exact Ring.like_ends w.sb _

theorem sb_setMode (w : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    (w.setMode priv n on).sb = w.sb := by
  unfold Vt.setMode
  repeat' split
  all_goals
    first
    | rfl
    | rw [frame_moveTo]
    | rw [frame_toAlt]
    | rw [frame_toMain]
    | rw [frame_enterAlt]
    | rw [frame_leaveAltClear]
    | rw [frame_leaveAlt]

theorem sb_setModes (w : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    (w.setModes priv ps on).sb = w.sb :=
  sb_foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on) (fun w _ => sb_setMode w _ _ _) ps
    w

theorem sb_restoreMode (w : Vt) (n : Nat) : (w.restoreMode n).sb = w.sb := by
  unfold Vt.restoreMode
  split <;> rfl

theorem sb_saveMode (w : Vt) (n : Nat) : (w.saveMode n).sb = w.sb := rfl

theorem sb_repeatAtMost (w : Vt) (cap count : Nat) {f : Vt → Vt} (hf : ∀ x, (f x).sb = x.sb) :
    (w.repeatAtMost cap count f).sb = w.sb :=
  sb_foldl (f := fun x (_ : Nat) => f x) (fun x _ => hf x) _ w

theorem sb_printMark (w : Vt) (ch : Char) : (w.printMark ch).sb = w.sb := by rw [frame_printMark]

theorem sb_oscFinish (w : Vt) (acc : Array UInt8) : (w.oscFinish acc).sb = w.sb := by
  rw [frame_oscFinish]

theorem setPstate (p : PState) (v : Vt) : Pushes ({ · with pstate := p }) 0 v :=
  keep (fun _ => rfl) fun _ => rfl

theorem carriageReturn (v : Vt) : Pushes Vt.carriageReturn 0 v := keep (fun _ => rfl) fun _ => rfl

theorem printShift (v : Vt) (w : Nat) : Pushes (·.printShift w) 0 v :=
  keep (fun x => by rw [frame_printShift]) fun x => by rw [frame_printShift]

theorem printPut (v : Vt) (ch : Char) (w : Nat) : Pushes (·.printPut ch w) 0 v :=
  keep (fun x => by rw [frame_printPut]) fun x => by rw [frame_printPut]

theorem printAdvance (v : Vt) (w : Nat) : Pushes (·.printAdvance w) 0 v :=
  keep (fun x => by rw [frame_printAdvance]) fun x => by rw [frame_printAdvance]

/-- REP's character is no part of the history. -/
theorem setLast (l : Option Char) (v : Vt) : Pushes ({ · with last := l }) 0 v :=
  keep (fun _ => rfl) fun _ => rfl

/-- Rule A at the cursor's row keeps the history's rows. -/
theorem unpadAboveCursor (v : Vt) : Pushes (fun w => w.unpadAbove w.cursor.y) 0 v :=
  keepLike (fun w => like_unpadAbove w _ _) fun w => counts_unpadAbove w _ _

/-- A held C1 byte meets the byte after it, which keeps the history. -/
theorem sb_resume (w : Vt) (b : UInt8) : (w.resume b).sb = w.sb := by
  unfold Vt.resume
  split <;> rfl

theorem resume (v : Vt) (b : UInt8) : Pushes (·.resume b) 0 v :=
  keep (fun w => sb_resume w b) fun w => counts_resume w b

/-- …and reads only the parser, the same of a terminal alike. -/
theorem resume_alike (v : Vt) (b : UInt8) (r : Ring) (t : String) (bl : Bool)
    (m c : Nat × Nat × Nat) : (alike v r t bl m c).resume b = alike (v.resume b) r t bl m c := by
  unfold Vt.resume
  have hp : (alike v r t bl m c).pstate = v.pstate := rfl
  rw [hp]
  split <;> rfl

/-- A byte from 0x80 that a sequence does not fold keeps the history. -/
theorem high (v : Vt) (p : PState) (b : UInt8) : Pushes (·.high p b) 0 v :=
  keep (fun _ => rfl) fun _ => rfl

/-- What a terminal pushed depends only on its history. -/
theorem _root_.Terminal.Vt.Pushed.of_sb {n : Nat} {v w : Vt} {r : Ring} {x y : Vt} (h : w.sb = v.sb)
    (hc : counts w = counts v) : Pushed n w r x y → Pushed n v r x y
  | ⟨rows, hl, e1, e2, e3⟩ => by
    obtain ⟨p1, t1, x1⟩ := counts_eq hc
    refine ⟨rows, hl, ?_, e2, ?_⟩
    · rw [← h]; exact e1
    · rw [e3, p1, t1, x1]

/-- REP's character, the one field a step settles after its arm, is no part of the history. -/
theorem _root_.Terminal.Vt.Pushed.settle {n : Nat} {v : Vt} {r : Ring} {x y : Vt} (p q : Bool) :
    Pushed n v r x y → Pushed n v r (Vt.settle p x) (Vt.settle q y)
  | ⟨rows, hl, e1, e2, e3⟩ => ⟨rows, hl, e1, e2, e3⟩

/-! ## Operations that push -/

/-- A scroll up of a region at the main screen's top pushes its top row, ending `e`, or, when it
may not (DL), keeps the history's rows. -/
theorem scrollUpPush (v : Vt) (t b : Nat) (a : Bool) (e : End) :
    Pushes (·.scrollUpPush t b a e) 1 v := by
  intro r ti bl m c
  have h1 := like_scrollUpPush v t b a e
  have h2 :
    ((alike v r ti bl m c).scrollUpPush t b a e).sb.Like
      (if (t == 0 && v.altGrid.isNone && a) = true then r.push (v.getRow t) e else r) :=
    like_scrollUpPush (alike v r ti bl m c) t b a e
  have h3 := counts_scrollUpPush v t b a e
  by_cases hc : (t == 0 && v.altGrid.isNone && a) = true
  · rw [ite_eq_left hc] at h1 h2 h3
    exact ⟨[(v.getRow t, e)], by simp, h1, h2, h3⟩
  · rw [ite_eq_right hc] at h1 h2 h3
    exact Pushed.like h1 h2 h3

/-- …the top row ending as it does. -/
theorem scrollUpIn (v : Vt) (t b : Nat) (a : Bool) : Pushes (·.scrollUpIn t b a) 1 v :=
  fun r ti bl m c => scrollUpPush v t b a (v.rowEnd t) r ti bl m c

theorem scrollUp (v : Vt) : Pushes Vt.scrollUp 1 v := scrollUpIn v v.top v.bot true

theorem lineFeed (v : Vt) : Pushes Vt.lineFeed 1 v := by
  intro r t bl m c
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact scrollUp _ r t bl m c
  · split <;> exact Pushed.none rfl rfl rfl

theorem crlf (v : Vt) : Pushes (fun w => w.carriageReturn.lineFeed) 1 v :=
  (carriageReturn v).comp respects_carriageReturn (lineFeed _)

theorem setEnd (v : Vt) (y : Nat) (e : End) : Pushes (·.setEnd y e) 0 v :=
  keep (fun _ => rfl) fun _ => rfl

/-- A wrap pushes at most the row a scroll evicts. -/
theorem wrapEnding (v : Vt) (e : End) : Pushes (·.wrapEnding e) 1 v := by
  intro r t bl m c
  unfold Vt.wrapEnding
  dsimp only
  split
  · split
    · exact
        ((crlf v).comp (respects_carriageReturn.comp respects_lineFeed) (setEnd _ _ _)).mono
          (by omega) r t bl m c
    · exact
        ((carriageReturn v).comp respects_carriageReturn (scrollUpPush _ _ _ _ _)).mono (by omega) r
          t bl m c
  · split
    · exact
        ((crlf v).comp (respects_carriageReturn.comp respects_lineFeed) (setEnd _ _ _)).mono
          (by omega) r t bl m c
    · exact crlf v r t bl m c

theorem printWrap (v : Vt) : Pushes Vt.printWrap 1 v := by
  intro r t bl m c
  unfold Vt.printWrap
  split
  · split
    · exact wrapEnding v _ r t bl m c
    · exact Pushed.none rfl rfl rfl
  · exact Pushed.none rfl rfl rfl

theorem printWideWrap (v : Vt) (w : Nat) : Pushes (·.printWideWrap w) 1 v := by
  intro r t bl m c
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact
      ((keepLike (n := 0) (f := fun x =>
                ((x.putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).mendRow v.cursor.x
                      v.cursor.y).unpadAbove
                  v.cursor.y)
                (v := v) (fun _ => like_unpadAbove _ _ _) fun _ => counts_unpadAbove _ _ _).comp
            (((respects_putCell _ _ _).comp (respects_mendRow _ _)).comp
              (show Respects (·.unpadAbove v.cursor.y) from fun _ => rfl))
            (wrapEnding _ _)).mono
        (by omega) r t bl m c
  · exact Pushed.none rfl rfl rfl

/-- An early wrap pushes at most the row a scroll evicts. -/
theorem wrapEarly (v : Vt) (p : Pen) : Pushes (·.wrapEarly p) 1 v := by
  intro r t bl m c
  exact
    ((keepLike (n := 0) (f := fun x =>
              ((x.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x
                    v.cursor.y).unpadAbove
                v.cursor.y)
              (v := v) (fun _ => like_unpadAbove _ _ _) fun _ => counts_unpadAbove _ _ _).comp
          (((respects_putCell _ _ _).comp (respects_mendRow _ _)).comp
            (show Respects (·.unpadAbove v.cursor.y) from fun _ => rfl))
          (wrapEnding _ _)).mono
      (by omega) r t bl m c

/-- Laying a glyph of two columns keeps the history's rows. -/
theorem layWide (v : Vt) (g : Cell) : Pushes (·.layWide g) 0 v :=
  keepLike
    (fun w => by
      unfold Vt.layWide
      dsimp only
      split <;> exact like_unpadAbove _ _ _)
    fun w => by
    unfold Vt.layWide
    dsimp only
    split <;> rfl

/-- A mark that widens its glyph pushes a row only when it wraps early, from the last column under
autowrap. -/
theorem printWiden_le (v : Vt) (c : Char) :
    Pushes (·.printWiden c)
      (if v.markCol + 1 < v.cols then 0 else if 2 ≤ v.cols && v.modes.wrap then 1 else 0) v := by
  intro r t bl m k
  have e1 : (alike v r t bl m k).markCol = v.markCol := rfl
  have e2 : (alike v r t bl m k).cols = v.cols := rfl
  have e3 : (alike v r t bl m k).modes.wrap = v.modes.wrap := rfl
  unfold Vt.printWiden
  dsimp only
  rw [e1, e2, e3]
  split
  · exact Pushed.of_sb (by rfl) (by rfl) ((layWide _ _) r t bl m k)
  · split
    · exact
        Pushed.of_sb (by rfl) (by rfl)
          (((wrapEarly _ _).comp (respects_wrapEarly _) (layWide _ _)) r t bl m k)
    · exact Pushed.none rfl rfl rfl

/-- A mark that widens its glyph wraps at most once, early, from the glyph's column. -/
theorem printWiden (v : Vt) (c : Char) : Pushes (·.printWiden c) 1 v :=
  (printWiden_le v c).mono (by split <;> (try split) <;> omega)

/-- A print wraps at most twice: a pending wrap, then a wide character at the margin, or once, a
mark that widens its glyph at the margin. -/
theorem print (v : Vt) (ch : Char) : Pushes (·.print ch) 2 v := by
  intro r t bl m c
  unfold Vt.print Vt.printChar Vt.joinsFlag Vt.widens Vt.markCol Vt.getCell Vt.getRow
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | exact Pushed.none (sb_printMark _ _) (sb_printMark _ _) (counts_printMark _ _)
      | exact ((printWiden v _).mono (by omega)) r t bl m c
      |
        exact
          (((printWiden v _).comp (respects_printWiden _) (setLast _ _)).mono (by omega)) r t bl m c
      |
        exact
          ((printWrap v).comp respects_printWrap
              ((printWideWrap _ _).comp (respects_printWideWrap _)
                ((printShift _ _).comp (respects_printShift _)
                  ((printPut _ _ _).comp (respects_printPut _ _)
                    ((printAdvance _ _).comp (respects_printAdvance _)
                      ((unpadAboveCursor _).comp respects_unpadAboveCursor (setLast _ _)))))))
            r t bl m c

/-- A decoded codepoint prints, or is ignored as a C1 control. -/
theorem acceptChar (v : Vt) (n : Nat) : Pushes (·.acceptChar n) 2 v := by
  intro r t bl m c
  unfold Vt.acceptChar
  dsimp only
  repeat' split
  all_goals
    first
    | exact Pushed.none rfl rfl rfl
    | exact print v _ r t bl m c

/-- A C0 control pushes at most a row, as a line feed, or two, as SUB's `␦`. -/
theorem ctl (v : Vt) (b : UInt8) : Pushes (·.ctl b) 2 v := by
  intro r t bl m c
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | exact Pushed.none rfl rfl rfl
      | exact Pushed.none (sb_backspace _) (sb_backspace _) (counts_backspace _)
      | exact Pushed.none (sb_tab _) (sb_tab _) (counts_tab _)
      | exact (lineFeed v).mono (by omega) r t bl m c
      | exact print v _ r t bl m c

/-- CAN and SUB cancel the sequence, back in ground, where SUB prints `␦`. -/
theorem cancel (v : Vt) (b : UInt8) : Pushes (·.cancel b) 2 v := by
  intro r t bl m c
  unfold Vt.cancel
  exact ((setPstate .ground v).comp (respects_setPstate _) (ctl _ b)) r t bl m c

/-- A byte that does not continue the character the decoder holds prints U+FFFD. -/
theorem abortUtf8 (v : Vt) (b : UInt8) : Pushes (·.abortUtf8 b) 2 v := by
  intro r t bl m c
  unfold Vt.abortUtf8
  dsimp only
  have hf : (alike v r t bl m c).fits b = v.fits b := rfl
  rw [hf]
  split
  · exact
      ((keep (f :=
              ({ · with
                u8need := 0, u8acc := 0 }))
              (v := v) (fun _ => rfl) fun _ => rfl).comp
          (fun _ => rfl) (print _ '\uFFFD'))
        r t bl m c
  · exact Pushed.none rfl rfl rfl

theorem foldl {α : Type} {f : Vt → α → Vt} {n : Nat} (hf : ∀ w a, Pushes (f · a) n w)
    (hr : ∀ a, Respects (f · a)) : ∀ (l : List α) (v : Vt), Pushes (l.foldl f ·) (n * l.length) v
  | [], _ => keep (fun _ => rfl) fun _ => rfl
  | a :: l, v =>
    ((hf v a).comp (hr a) (foldl hf hr l (f v a))).mono
      (by
        simp only [List.length_cons, Nat.mul_succ]; omega)

theorem repeatAtMost {f : Vt → Vt} (hf : ∀ w, Pushes f 1 w) (hr : Respects f) (cap count : Nat)
    (v : Vt) : Pushes (·.repeatAtMost cap count f) (min count cap) v :=
  (foldl (f := fun w (_ : Nat) => f w) (fun w _ => hf w) (fun _ => hr) (List.range (min count cap))
        v).mono
    (by simp)

/-! ## How far REP's prints go

A print wraps at most twice, but a wrap that pushes a row takes the cursor back across the row:
how far along its row the cursor has gone (`reach`) falls by the row's width less one at least,
for each, and a print moves it on by at most two (`print_reach`). REP's prints, at most a
screenful, so push at most four rows for each of the screen's, and two more (`rep`). -/

/-- How far along its row the cursor has gone: its column, or the row's width once a wrap is
pending. -/
def reach (v : Vt) : Nat := if v.cursor.pending then v.cols else v.cursor.x

theorem reach_settled {v : Vt} (h : v.cursor.pending = false) : reach v = v.cursor.x := by
  simp [reach, h]

theorem reach_pending {v : Vt} (h : v.cursor.pending = true) : reach v = v.cols := by
  simp [reach, h]

theorem reach_le {v : Vt} (h : Good v) : reach v ≤ v.cols := by
  have := h.curX
  unfold reach
  split <;> omega

theorem charWidth_le (c : Char) : charWidth c ≤ 2 := by
  unfold charWidth Ref.width
  repeat' split
  all_goals omega

theorem cursor_printShift (u : Vt) (w : Nat) : (u.printShift w).cursor = u.cursor := by
  rw [frame_printShift]

theorem cursor_printPut (u : Vt) (c : Char) (w : Nat) : (u.printPut c w).cursor = u.cursor := by
  rw [frame_printPut]

theorem cursor_printMark (u : Vt) (c : Char) : (u.printMark c).cursor = u.cursor := by
  rw [frame_printMark]

/-- An armed wrap pushes a row only under autowrap, -/
theorem printWrap_le (v : Vt) :
    Pushes Vt.printWrap (if v.cursor.armed && v.modes.wrap then 1 else 0) v := by
  intro r t bl m c
  unfold Vt.printWrap
  by_cases ha : v.cursor.armed = true
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases hw : v.modes.wrap = true
    · rw [ite_eq_left hw, ite_eq_left hw,
        ite_eq_left (show (v.cursor.armed && v.modes.wrap) = true by simp [ha, hw])]
      exact wrapEnding v _ r t bl m c
    · rw [ite_eq_right hw, ite_eq_right hw]
      exact Pushed.none rfl rfl rfl
  · rw [ite_eq_right ha, ite_eq_right ha]
    exact Pushed.none rfl rfl rfl

/-- …and so does a wide character at the margin. -/
theorem printWideWrap_le (v : Vt) (w : Nat) :
    Pushes (·.printWideWrap w)
      (if w == 2 && 2 ≤ v.cols && v.cursor.x + 1 ≥ v.cols && v.modes.wrap then 1 else 0) v := by
  intro r t bl m c
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact
      ((keepLike (n := 0) (f := fun x =>
                ((x.putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).mendRow v.cursor.x
                      v.cursor.y).unpadAbove
                  v.cursor.y)
                (v := v) (fun _ => like_unpadAbove _ _ _) fun _ => counts_unpadAbove _ _ _).comp
            (((respects_putCell _ _ _).comp (respects_mendRow _ _)).comp
              (show Respects (·.unpadAbove v.cursor.y) from fun _ => rfl))
            (wrapEnding _ _)).mono
        (by omega) r t bl m c
  · exact Pushed.none rfl rfl rfl

/-- An armed wrap, resolved under autowrap, pushes at most one row, and only by taking the cursor
back from the end of its row to the start of one; nothing is held after it. -/
theorem printWrap_reach {u : Vt} (h : Good u) (hw : u.cursor.armed = true → u.modes.wrap = true) :
    ∃ p,
      Pushes Vt.printWrap p u ∧
        p ≤ 1 ∧
        reach u.printWrap + p * (u.cols - 1) ≤ reach u ∧ u.printWrap.cursor.pending = false := by
  have hcx := h.curX
  refine ⟨_, printWrap_le u, by split <;> omega, ?_⟩
  by_cases ha : u.cursor.armed = true
  · have hw' := hw ha
    have hc : (u.cursor.armed && u.modes.wrap) = true := by simp [ha, hw']
    obtain ⟨h1, h2⟩ := wrapEnding_cursor u .soft
    have e : u.printWrap = u.wrapEnding .soft := by
      unfold Vt.printWrap
      rw [ite_eq_left ha, ite_eq_left hw']
    rw [e, ite_eq_left hc, reach_settled h2, h1, reach_pending (h.armHeld ha)]
    exact ⟨by omega, h2⟩
  · have hc : ¬((u.cursor.armed && u.modes.wrap) = true) := by simp [ha]
    have e : u.printWrap = u.clearPending := by
      unfold Vt.printWrap
      exact ite_eq_right ha
    rw [e, ite_eq_right hc, reach_settled (rfl : u.clearPending.cursor.pending = false)]
    refine ⟨?_, rfl⟩
    show u.cursor.x + 0 * (u.cols - 1) ≤ reach u
    unfold reach
    split <;> omega

/-- A wide character at the margin wraps early, pushing at most one row, and only by taking the
cursor back across its row. -/
theorem printWideWrap_reach {u : Vt} (hp : u.cursor.pending = false) (w : Nat) :
    ∃ p,
      Pushes (·.printWideWrap w) p u ∧
        p ≤ 1 ∧
        reach (u.printWideWrap w) + p * (u.cols - 1) ≤ reach u ∧
        (u.printWideWrap w).cursor.pending = false := by
  refine ⟨_, printWideWrap_le u w, by split <;> omega, ?_⟩
  rw [reach_settled hp]
  by_cases hc : (w == 2 && 2 ≤ u.cols && u.cursor.x + 1 ≥ u.cols && u.modes.wrap) = true
  · have hx : u.cols ≤ u.cursor.x + 1 := by
      have hc' := hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      exact hc'.1.2
    obtain ⟨h1, h2⟩ :=
      wrapEnding_cursor
        (((u.putCell u.cursor.x u.cursor.y (Cell.erased u.pen)).mendRow u.cursor.x
              u.cursor.y).unpadAbove
          u.cursor.y)
        .padded
    have e :
      u.printWideWrap w =
        (((u.putCell u.cursor.x u.cursor.y (Cell.erased u.pen)).mendRow u.cursor.x
                  u.cursor.y).unpadAbove
              u.cursor.y).wrapEnding
          .padded := by
      unfold Vt.printWideWrap
      exact ite_eq_left hc
    rw [e, ite_eq_left hc, reach_settled h2, h1]
    exact ⟨by omega, h2⟩
  · have e : u.printWideWrap w = u := by
      unfold Vt.printWideWrap
      exact ite_eq_right hc
    rw [e, ite_eq_right hc, reach_settled hp]
    exact ⟨by omega, hp⟩

/-- An advance moves the cursor on by at most its width. -/
theorem printAdvance_reach (u : Vt) (w : Nat) : reach (u.printAdvance w) ≤ u.cursor.x + w := by
  have hcol : (u.printAdvance w).cols = u.cols := congrArg OffScreen.cols (off_printAdvance u w)
  by_cases hc : u.cols ≤ u.cursor.x + w
  · have e := cursor_printAdvance_ge u w hc
    have h1 : (u.printAdvance w).cursor.pending = true := congrArg Cursor.pending e
    have h2 : (u.printAdvance w).cursor.x = u.cols - 1 := congrArg Cursor.x e
    unfold reach
    rw [h1, h2, hcol]
    split <;> omega
  · have e := cursor_printAdvance_lt u w (by omega)
    have h1 : (u.printAdvance w).cursor.pending = false := congrArg Cursor.pending e
    have h2 : (u.printAdvance w).cursor.x = u.cursor.x + w := congrArg Cursor.x e
    exact Nat.le_of_eq ((reach_settled h1).trans h2)

/-- A print of a character that takes a cell and joins no flag (`Vt.joinsFlag`), stage by stage,
then rule A at the cursor's row. -/
theorem print_eq {u : Vt} {ch c : Char} (hc : u.printChar ch = c) (hw : charWidth c ≠ 0)
    (hj : u.joinsFlag c = false) :
    u.print ch =
      {
        Vt.unpadAbove
          (((((u.printWrap).printWideWrap (charWidth c)).printShift (charWidth c)).printPut c
                (charWidth c)).printAdvance
            (charWidth c))
          (((((u.printWrap).printWideWrap (charWidth c)).printShift (charWidth c)).printPut c
                  (charWidth c)).printAdvance
              (charWidth c)).cursor.y with
        last := if Vt.repeatable (printableChar ch) then some (printableChar ch) else none } := by
  unfold Vt.print
  rw [hc]
  dsimp only
  exact ite_eq_right (by simp [hw, hj])

/-- A print of a character that takes no cell, or joins a flag, and widens no glyph
(`Vt.widens`), moves nothing and pushes nothing. -/
theorem print_mark {u : Vt} {ch : Char}
    (hm : (charWidth (u.printChar ch) == 0 || u.joinsFlag (u.printChar ch)) = true)
    (hwd : u.widens (u.printChar ch) = false) :
    (u.print ch).sb = u.sb ∧ (u.print ch).cursor = u.cursor := by
  unfold Vt.print
  dsimp only
  rw [ite_eq_left hm, ite_eq_right (show ¬(u.widens (u.printChar ch) = true) by simp [hwd])]
  split
  · exact ⟨sb_printMark _ _, cursor_printMark _ _⟩
  · exact ⟨sb_printMark _ _, cursor_printMark _ _⟩

/-- …and counts nothing. -/
theorem counts_print_mark {u : Vt} {ch : Char}
    (hm : (charWidth (u.printChar ch) == 0 || u.joinsFlag (u.printChar ch)) = true)
    (hwd : u.widens (u.printChar ch) = false) : counts (u.print ch) = counts u := by
  unfold Vt.print
  dsimp only
  rw [ite_eq_left hm, ite_eq_right (show ¬(u.widens (u.printChar ch) = true) by simp [hwd])]
  split
  · exact counts_printMark _ _
  · exact counts_printMark _ _

/-- A print of a mark that widens its glyph (`Vt.widens`) is the widening. -/
theorem print_widen_eq {u : Vt} {ch : Char}
    (hm : (charWidth (u.printChar ch) == 0 || u.joinsFlag (u.printChar ch)) = true)
    (hwd : u.widens (u.printChar ch) = true) :
    u.print ch =
      if isFormatter (u.printChar ch).toNat then { u.printWiden (u.printChar ch) with last := none }
      else u.printWiden (u.printChar ch) := by
  unfold Vt.print
  dsimp only
  rw [ite_eq_left hm, ite_eq_left hwd]

/-- The glyph a mark joins is at the cursor's column or left of it. -/
theorem markCol_le (u : Vt) : u.markCol ≤ u.cursor.x := by
  unfold Vt.markCol
  dsimp only
  repeat' split
  all_goals omega

/-- …left of it when no wrap is pending. -/
theorem markCol_lt {u : Vt} (hp : u.cursor.pending = false) : u.markCol ≤ u.cursor.x - 1 := by
  unfold Vt.markCol
  simp only [hp, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem cursor_layWide (v : Vt) (g : Cell) :
    (v.layWide g).cursor =
      if v.cursor.x + 2 ≥ v.cols then
        { v.cursor with
          x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed }
      else
        { v.cursor with
          x := v.cursor.x + 2, pending := false, armed := false } := by
  unfold Vt.layWide
  dsimp only
  split <;> rfl

/-- A glyph of two columns laid at the cursor leaves it two columns on, or at the last column with
a wrap pending. -/
theorem reach_layWide (v : Vt) (g : Cell) :
    reach (v.layWide g) = if v.cols ≤ v.cursor.x + 2 then v.cols else v.cursor.x + 2 := by
  have hcl : (v.layWide g).cols = v.cols := congrArg OffScreen.cols (off_layWide v g)
  unfold reach
  rw [cursor_layWide, hcl]
  by_cases hc : v.cols ≤ v.cursor.x + 2
  · simp [hc]
  · simp [hc]

/-- A mark that widens its glyph lays it at most two columns past the cursor, or, from the last
column with a wrap pending, wraps early, pushing at most one row, and lays it at the next row's
start. -/
theorem printWiden_reach {u : Vt} (h : Good u) (c : Char) :
    ∃ p,
      Pushes (·.printWiden c) p u ∧
        p ≤ 1 ∧ p * (u.cols - 1) + reach (u.printWiden c) ≤ reach u + 2 := by
  have hcx := h.curX
  have hmc := markCol_le u
  refine ⟨_, printWiden_le u c, by split <;> (try split) <;> omega, ?_⟩
  unfold Vt.printWiden
  dsimp only
  by_cases h1 : u.markCol + 1 < u.cols
  · rw [ite_eq_left h1, ite_eq_left h1, reach_layWide]
    show 0 * (u.cols - 1) + (if u.cols ≤ u.markCol + 2 then u.cols else u.markCol + 2) ≤ reach u + 2
    rcases Bool.eq_false_or_eq_true u.cursor.pending with hp | hp
    · rw [reach_pending hp]
      split <;> omega
    · have hlt := markCol_lt hp
      rw [reach_settled hp]
      split <;> omega
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (2 ≤ u.cols && u.modes.wrap) = true
    · have h2' : 2 ≤ u.cols := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h2.1
      rw [ite_eq_left h2, ite_eq_left h2, reach_layWide, (wrapEarly_cursor _ _).1,
        show ∀ (w : Vt) (p : Pen), (w.wrapEarly p).cols = w.cols from fun w p =>
          congrArg OffScreen.cols (off_wrapEarly w p)]
      dsimp only
      rcases Bool.eq_false_or_eq_true u.cursor.pending with hp | hp
      · rw [reach_pending hp]
        split <;> omega
      · have hlt := markCol_lt hp
        omega
    · rw [ite_eq_right h2, ite_eq_right h2]
      omega

/-- **A print pushes at most two rows, and the cursor crosses its row back for each**: how far
along its row the cursor has gone rises by at most two, less the row's width less one for each
row pushed. -/
theorem print_reach {v : Vt} (h : Good v) (ch : Char) :
    ∃ p, Pushes (·.print ch) p v ∧ p ≤ 2 ∧ p * (v.cols - 1) + reach (v.print ch) ≤ reach v + 2 := by
  have hcol : (v.print ch).cols = v.cols := congrArg OffScreen.cols (off_print v ch)
  by_cases hm : (charWidth (v.printChar ch) == 0 || v.joinsFlag (v.printChar ch)) = true
  · by_cases hwd : v.widens (v.printChar ch) = true
    · obtain ⟨p, P, hp, hr⟩ := printWiden_reach h (v.printChar ch)
      refine ⟨p, fun r t bl m k => ?_, by omega, ?_⟩
      · show Pushed p v r (v.print ch) ((alike v r t bl m k).print ch)
        rw [print_widen_eq hm hwd, print_widen_eq (u := alike v r t bl m k) hm hwd,
          show (alike v r t bl m k).printChar ch = v.printChar ch from rfl]
        split
        · exact (P.comp (respects_printWiden _) (setLast _ _)) r t bl m k
        · exact P r t bl m k
      · rw [print_widen_eq hm hwd]
        split
        · exact hr
        · exact hr
    · have hwd' : v.widens (v.printChar ch) = false := by simpa using hwd
      refine
        ⟨0, fun r t bl m k =>
          Pushed.none (print_mark hm hwd').1 (print_mark (u := alike v r t bl m k) hm hwd').1
            (counts_print_mark hm hwd'),
          by omega, ?_⟩
      have e : reach (v.print ch) = reach v := by
        unfold reach
        rw [(print_mark hm hwd').2, hcol]
      omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hm
    obtain ⟨hw0, hj0⟩ := hm
    obtain ⟨c, hc⟩ : ∃ c, v.printChar ch = c := ⟨_, rfl⟩
    have hw : charWidth c ≠ 0 := by
      rw [← hc]
      exact hw0
    have hj : v.joinsFlag c = false := by
      rw [← hc]
      exact hj0
    have hw2 := charWidth_le c
    have col1 : v.printWrap.cols = v.cols := congrArg OffScreen.cols (off_printWrap v)
    have push :
      ∀ p1 p2,
        Pushes Vt.printWrap p1 v →
          Pushes (·.printWideWrap (charWidth c)) p2 v.printWrap →
          Pushes (·.print ch) (p1 + p2) v := by
      intro p1 p2 P1 P2 r t bl m k
      show Pushed (p1 + p2) v r (v.print ch) ((alike v r t bl m k).print ch)
      rw [print_eq hc hw hj, print_eq (u := alike v r t bl m k) hc hw hj]
      exact
        ((P1.comp respects_printWrap
                (P2.comp (respects_printWideWrap _)
                  ((printShift _ _).comp (respects_printShift _)
                    ((printPut _ _ _).comp (respects_printPut _ _)
                      ((printAdvance _ _).comp (respects_printAdvance _)
                        ((unpadAboveCursor _).comp respects_unpadAboveCursor
                          (setLast _ _))))))).mono
            (by omega))
          r t bl m k
    by_cases hna : v.cursor.armed = true → v.modes.wrap = true
    · obtain ⟨p1, P1, hp1, rr1, pd1⟩ := printWrap_reach h hna
      obtain ⟨p2, P2, hp2, rr2, pd2⟩ := printWideWrap_reach pd1 (charWidth c)
      rw [col1] at rr2
      have rr5 :=
        printAdvance_reach
          (((v.printWrap.printWideWrap (charWidth c)).printShift (charWidth c)).printPut c
            (charWidth c))
          (charWidth c)
      rw [cursor_printPut, cursor_printShift, ← reach_settled pd2] at rr5
      have r6 :
        reach (v.print ch) =
          reach
            ((((v.printWrap.printWideWrap (charWidth c)).printShift (charWidth c)).printPut c
                  (charWidth c)).printAdvance
              (charWidth c)) := by
        rw [print_eq hc hw hj]
        rfl
      refine ⟨p1 + p2, push p1 p2 P1 P2, by omega, ?_⟩
      rw [Nat.add_mul, r6]
      omega
    · have ha : v.cursor.armed = true :=
        Classical.byContradiction fun hx => hna fun h => absurd h hx
      have hnw : v.modes.wrap = false := Bool.eq_false_iff.mpr fun hx => hna fun _ => hx
      have e : v.printWrap = v := by
        unfold Vt.printWrap
        rw [ite_eq_left ha, ite_eq_right (show ¬(v.modes.wrap = true) by simp [hnw])]
      have P1 := printWrap_le v
      simp only [hnw, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at P1
      have P2 := printWideWrap_le v (charWidth c)
      simp only [hnw, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at P2
      rw [← e] at P2
      refine ⟨0, push 0 0 P1 P2, by omega, ?_⟩
      have hle := reach_le (Good.print ch h)
      rw [hcol] at hle
      rw [reach_pending (h.armHeld ha)]
      omega

/-- Prints of one character, as many as a list holds: at most two rows pushed for each, and for
each a row the cursor crosses, two columns a print. -/
theorem prints (c : Char) :
    ∀ (l : List Nat) {v : Vt},
      Good v →
        ∃ p,
          Pushes (fun w => l.foldl (fun x _ => x.print c) w) p v ∧
            p ≤ 2 * l.length ∧ p * (v.cols - 1) ≤ reach v + 2 * l.length
  | [], _, _ => ⟨0, keep (fun _ => rfl) (fun _ => rfl), by omega, by omega⟩
  | _ :: l, v, h => by
    obtain ⟨p1, P1, hp1, rr1⟩ := print_reach h c
    obtain ⟨p2, P2, hp2, rr2⟩ := prints c l (Good.print c h)
    have hcol : (v.print c).cols = v.cols := congrArg OffScreen.cols (off_print v c)
    rw [hcol] at rr2
    refine ⟨p1 + p2, P1.comp (respects_print c) P2, ?_, ?_⟩
    · rw [List.length_cons]
      omega
    · rw [List.length_cons, Nat.add_mul]
      omega

/-- **REP pushes at most four rows for each of the screen's, and two more**: its prints, at most a
screenful, cross at most two columns each. -/
theorem rep {v : Vt} (h : Good v) (c : Char) (n : Nat) :
    Pushes (·.repeatAtMost (v.cols * v.rows) n (·.print c)) (4 * v.rows + 2) v := by
  obtain ⟨p, hP, hp, hr⟩ := prints c (List.range (min n (v.cols * v.rows))) h
  have hk : (List.range (min n (v.cols * v.rows))).length ≤ v.cols * v.rows := by
    rw [List.length_range]
    exact Nat.min_le_right _ _
  generalize (List.range (min n (v.cols * v.rows))).length = k at hp hr hk
  have hre := reach_le h
  have hc1 := h.colsPos
  refine hP.mono ?_
  rcases Nat.lt_or_ge v.cols 2 with hlt | hge
  · have h1 : v.cols = 1 := by omega
    rw [h1, Nat.one_mul] at hk
    omega
  · obtain ⟨d, hd⟩ : ∃ d, v.cols = d + 1 := ⟨v.cols - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel] at hr
    rw [hd] at hre
    rw [hd, Nat.add_mul, Nat.one_mul] at hk
    have hdr : v.rows ≤ d * v.rows := Nat.le_mul_of_pos_left _ (by omega)
    have hm : p * d ≤ (4 * v.rows + 2) * d := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm v.rows d]
      omega
    exact Nat.le_of_mul_le_mul_right hm (by omega)

/-- A dispatch pushes at most 4002 rows, as many as REP's screenful of prints may (`rep`), unless
it is an `ED` whose first parameter is 3. -/
theorem csiDispatch {v : Vt} (h : Good v) (s : CsiState) (final : UInt8)
    (hsafe : final = 0x4A → s.ignore = false → s.arg 0 0 ≠ 3) :
    Pushes (·.csiDispatch s final) 4002 v := by
  intro r t bl m c
  unfold Vt.csiDispatch
  split
  · exact Pushed.none rfl rfl rfl
  · next hi =>
      have hi' : s.ignore = false := (CsiState.of_gate hi).1
      dsimp only
      split
      -- `ED`, the eleventh final, is the one dispatch that may erase the history, and `SU`, the
      -- sixteenth, and `REP`, the twenty-second, the ones that push
      case h_11 =>
        split <;>
          exact
            Pushed.like (like_eraseScreen _ _ (hsafe rfl hi'))
              (like_eraseScreen _ _ (hsafe rfl hi')) (counts_eraseScreen_ne _ _ (hsafe rfl hi'))
      case h_16 =>
        have := h.botLt
        have := h.rowsLe
        exact (repeatAtMost scrollUp respects_scrollUp _ _ v).mono (by omega) r t bl m c
      case h_22 =>
        have := h.rowsLe
        split
        · exact (rep h _ _).mono (by omega) r t bl m c
        · exact Pushed.none rfl rfl rfl
      -- ICH, DCH and ECH, the first, fifteenth and eighteenth, keep the history's rows
      case h_1 =>
        exact
          Pushed.like ((Ring.Like.of_eq (sb_clearPending _)).trans (like_insertChars _ _))
            ((Ring.Like.of_eq (sb_clearPending _)).trans (like_insertChars _ _))
            ((counts_clearPending _).trans (counts_insertChars _ _))
      case h_15 =>
        exact
          Pushed.like ((Ring.Like.of_eq (sb_clearPending _)).trans (like_deleteChars _ _))
            ((Ring.Like.of_eq (sb_clearPending _)).trans (like_deleteChars _ _))
            ((counts_clearPending _).trans (counts_deleteChars _ _))
      case h_18 =>
        exact
          Pushed.like ((Ring.Like.of_eq (sb_clearPending _)).trans (like_eraseChars _ _))
            ((Ring.Like.of_eq (sb_clearPending _)).trans (like_eraseChars _ _))
            ((counts_clearPending _).trans (counts_eraseChars _ _))
      all_goals
        repeat' split
        all_goals
          with_reducible
            first
            | exact Pushed.none rfl rfl rfl
            | exact Pushed.none (sb_setCol _ _) (sb_setCol _ _) (counts_setCol _ _)
            | exact Pushed.none (sb_moveTo _ _ _) (sb_moveTo _ _ _) (counts_moveTo _ _ _)
            | exact Pushed.like (like_eraseLine _ _) (like_eraseLine _ _) (counts_eraseLine _ _)
            |
              exact
                Pushed.like (like_insertLines _ _) (like_insertLines _ _) (counts_insertLines _ _)
            |
              exact
                Pushed.like (like_deleteLines _ _) (like_deleteLines _ _) (counts_deleteLines _ _)
            |
              exact
                Pushed.like ((Ring.Like.of_eq (sb_clearPending _)).trans (like_eraseLine _ _))
                  ((Ring.Like.of_eq (sb_clearPending _)).trans (like_eraseLine _ _))
                  ((counts_clearPending _).trans (counts_eraseLine _ _))
            |
              exact
                Pushed.none ((sb_clearPending _).trans rfl) ((sb_clearPending _).trans rfl)
                  ((counts_clearPending _).trans rfl)
            | exact Pushed.none (sb_applySgr _ _) (sb_applySgr _ _) (counts_applySgr _ _)
            |
              exact
                Pushed.none (sb_setModes _ _ _ _) (sb_setModes _ _ _ _) (counts_setModes _ _ _ _)
            |
              exact
                Pushed.none (sb_repeatAtMost _ _ _ sb_tab) (sb_repeatAtMost _ _ _ sb_tab)
                  (counts_repeatAtMost _ _ _ counts_tab)
            |
              exact
                Pushed.none (sb_repeatAtMost _ _ _ sb_backTab) (sb_repeatAtMost _ _ _ sb_backTab)
                  (counts_repeatAtMost _ _ _ counts_backTab)
            |
              exact
                Pushed.like (like_repeatAtMost _ _ _ like_scrollDown)
                  (like_repeatAtMost _ _ _ like_scrollDown)
                  (counts_repeatAtMost _ _ _ counts_scrollDown)
            |
              exact
                Pushed.none (sb_foldl (fun w (p : Nat × Bool) => sb_restoreMode w p.1) _ _)
                  (sb_foldl (fun w (p : Nat × Bool) => sb_restoreMode w p.1) _ _)
                  (counts_foldl (fun w (p : Nat × Bool) => counts_restoreMode w p.1) _ _)
            |
              exact
                Pushed.none (sb_foldl (fun w (p : Nat × Bool) => sb_saveMode w p.1) _ _)
                  (sb_foldl (fun w (p : Nat × Bool) => sb_saveMode w p.1) _ _)
                  (counts_foldl (fun w (p : Nat × Bool) => counts_saveMode w p.1) _ _)

/-- A final byte dispatches the first parameter its collector held. -/
theorem csiFinish {v : Vt} (h : Good v) (s : CsiState) (final : UInt8)
    (hsafe : final = 0x4A → ¬Grows.Dangerous s) : Pushes (·.csiFinish s final) 4002 v := by
  intro r t bl m c
  unfold Vt.csiFinish
  dsimp only
  refine
    ((csiDispatch h _ _ fun hf hi h3 => hsafe hf ?_).comp (respects_csiDispatch _ _)
          (setPstate _ _)).mono
      (by omega) r t bl m c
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
  intro r t bl m c
  unfold Vt.stepGround
  dsimp only
  -- ESC, a C0 control, DEL and ASCII
  by_cases h1 : (b == 0x1B) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact Pushed.none rfl rfl rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : b < 0x20
  · rw [ite_eq_left h2, ite_eq_left h2]
    exact ctl v b r t bl m c
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (b == 0x7F) = true
  · rw [ite_eq_left h3, ite_eq_left h3]
    exact Pushed.none rfl rfl rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : b < 0x80
  · rw [ite_eq_left h4, ite_eq_left h4]
    exact acceptChar v _ r t bl m c
  rw [ite_eq_right h4, ite_eq_right h4]
  -- a continuation byte, the last one
  by_cases h5 : (v.u8need != 0) = true
  · rw [ite_eq_left h5, ite_eq_left h5]
    by_cases h6 : (v.u8need == 1) = true
    · rw [ite_eq_left h6, ite_eq_left h6]
      exact
        acceptChar
          { v with
            u8need := 0, u8acc := 0 }
          _ r t bl m c
    · rw [ite_eq_right h6, ite_eq_right h6]
      exact Pushed.none rfl rfl rfl
  rw [ite_eq_right h5, ite_eq_right h5]
  -- a byte that begins no character, which prints U+FFFD, and a lead byte
  by_cases h7 : b < 0xC2
  · rw [ite_eq_left h7, ite_eq_left h7]
    exact print v _ r t bl m c
  rw [ite_eq_right h7, ite_eq_right h7]
  repeat' split
  all_goals
    first
    | exact Pushed.none rfl rfl rfl
    | exact print v _ r t bl m c

/-- After ESC, a byte pushes at most two rows unless it reads as the `c` of RIS, which erases the
history. -/
theorem stepEsc (v : Vt) (b : UInt8) (hb : fold b ≠ 0x63) : Pushes (·.stepEsc b) 2 v := by
  intro r t bl m cs
  unfold Vt.stepEsc
  dsimp only
  generalize fold b = c at hb ⊢
  split
  · exact cancel v c r t bl m cs
  split
  · exact Pushed.none rfl rfl rfl
  repeat' split
  all_goals
    with_reducible
      first
      | exact absurd rfl hb
      | exact Pushed.none rfl rfl rfl
      | exact Pushed.like (like_reverseIndex _) (like_reverseIndex _) (counts_reverseIndex _)
      | exact ((lineFeed v).comp respects_lineFeed (setPstate _ _)).mono (by omega) r t bl m cs
      |
        exact
          ((crlf v).comp (respects_carriageReturn.comp respects_lineFeed) (setPstate _ _)).mono
            (by omega) r t bl m cs
      | exact ctl v c r t bl m cs

theorem stepEscInter (v : Vt) (i b : UInt8) : Pushes (·.stepEscInter i b) 2 v := by
  intro r t bl m cs
  unfold Vt.stepEscInter
  dsimp only
  generalize fold b = c
  repeat' split
  all_goals
    with_reducible
      first
      | exact cancel v c r t bl m cs
      | exact Pushed.none rfl rfl rfl
      | exact ctl v c r t bl m cs

theorem stepCsi {v : Vt} (h : Good v) (s : CsiState) (b : UInt8)
    (hsafe : fold b = 0x4A → ¬Grows.Dangerous s) : Pushes (·.stepCsi s b) 4002 v := by
  intro r t bl m cs
  -- the terminal alike stays a variable while `split` runs, which a goal of both terminals'
  -- fields written out takes `simp` past its step limit
  generalize hw : alike v r t bl m cs = w
  unfold Vt.stepCsi
  dsimp only
  generalize fold b = c at hsafe ⊢
  by_cases h1 : (c == 0x18 || c == 0x1A) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    subst hw
    exact (cancel v c).mono (by omega) r t bl m cs
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : 0x80 ≤ c
  · rw [ite_eq_left h2, ite_eq_left h2]
    subst hw
    exact Pushed.none rfl rfl rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  repeat' split
  all_goals
    subst hw
    with_reducible
      first
      | exact Pushed.none rfl rfl rfl
      | exact Pushed.none (sb_csiInterEnd _ _ _) (sb_csiInterEnd _ _ _) (counts_csiInterEnd _ _ _)
      | exact csiFinish h s c hsafe r t bl m cs
      | exact (ctl v c).mono (by omega) r t bl m cs

/-- An OSC's ESC meets a byte: it pushes at most two rows unless the byte reads as the `c` of
RIS. -/
theorem oscEscape (v : Vt) (acc : Array UInt8) (b : UInt8) (hb : fold b ≠ 0x63) :
    Pushes (·.oscEscape acc b) 2 v := by
  intro r t bl m c
  unfold Vt.oscEscape
  split
  · exact Pushed.none rfl rfl rfl
  split
  · exact Pushed.none (sb_oscFinish _ _) (sb_oscFinish _ _) (counts_oscFinish _ _)
  split
  · exact Pushed.none rfl rfl rfl
  split
  · exact ctl v b r t bl m c
  · exact ((setPstate .esc v).comp (respects_setPstate _) (stepEsc _ b hb)) r t bl m c

theorem stepOsc (v : Vt) (acc : Array UInt8) (e : Bool) (b : UInt8)
    (hb : e = true → fold b ≠ 0x63) : Pushes (·.stepOsc acc e b) 2 v := by
  intro r t bl m c
  unfold Vt.stepOsc
  split
  · exact cancel v b r t bl m c
  split
  · next he =>
      exact
        oscEscape v acc _
          (by
            rw [fold_fold]; exact hb he)
          r t bl m c
  repeat' split
  all_goals
    first
    | exact Pushed.none (sb_oscFinish _ _) (sb_oscFinish _ _) (counts_oscFinish _ _)
    | exact Pushed.none rfl rfl rfl

/-- A string's ESC meets a byte: it pushes at most two rows unless the byte reads as the `c` of
RIS. -/
theorem strEscape (v : Vt) (sos : Bool) (b : UInt8) (hb : fold b ≠ 0x63) :
    Pushes (·.strEscape sos b) 2 v := by
  intro r t bl m c
  unfold Vt.strEscape
  split
  · exact Pushed.none rfl rfl rfl
  split
  · exact Pushed.none rfl rfl rfl
  split
  · exact Pushed.none rfl rfl rfl
  split
  · exact ctl v b r t bl m c
  · exact ((setPstate .esc v).comp (respects_setPstate _) (stepEsc _ b hb)) r t bl m c

theorem stepStr (v : Vt) (sos e : Bool) (b : UInt8) (hb : e = true → fold b ≠ 0x63) :
    Pushes (·.stepStr sos e b) 2 v := by
  intro r t bl m c
  unfold Vt.stepStr
  split
  · exact cancel v b r t bl m c
  split
  · next he =>
      exact
        strEscape v sos _
          (by
            rw [fold_fold]; exact hb he)
          r t bl m c
  split
  · exact Pushed.none rfl rfl rfl
  split
  · exact ctl v b r t bl m c
  · exact Pushed.none rfl rfl rfl

/-- **One byte pushes at most 4004 rows**, the same onto the history of every terminal alike,
unless it reads as the `J` of a collector whose first parameter may be 3, or as the `c` of an
`ESC c`, the ESC a string's or with a C1 byte held after it. -/
theorem step {v : Vt} (h : Good v) (b : UInt8)
    (hsafe : ∀ s, csiOf v.pstate = some s → fold b = 0x4A → ¬Grows.Dangerous s)
    (hris : escaped v.pstate = true → fold b ≠ 0x63) : Pushes (·.step b) 4004 v := by
  have hr := Good.resume b h
  have hin := resume_in v b
  intro r t bl m c
  unfold Vt.step
  dsimp only
  rw [resume_alike v b r t bl m c]
  refine Pushed.of_sb (sb_resume v b) (counts_resume v b) (Pushed.settle _ _ ?_)
  generalize v.resume b = u at hr hin ⊢
  have ha := Good.abortUtf8 b hr
  simp only [ps_abortUtf8]
  split
  next =>
    exact ((abortUtf8 u b).comp (respects_abortUtf8 b) (stepGround _ b)).mono (by omega) r t bl m c
  next
    heq =>
    refine
      ((abortUtf8 u b).comp (respects_abortUtf8 b) (stepEsc _ b (hris ?_))).mono (by omega) r t bl m
        c
    rcases hin _ heq nofun with e | e <;> rw [e] <;> rfl
  next i _ =>
    exact
      ((abortUtf8 u b).comp (respects_abortUtf8 b) (stepEscInter _ i b)).mono (by omega) r t bl m c
  next s
    heq =>
    refine ((abortUtf8 u b).comp (respects_abortUtf8 b) (stepCsi ha s b (hsafe s ?_))) r t bl m c
    rcases hin _ heq nofun with e | e <;> rw [e] <;> rfl
  next acc e
    heq =>
    refine
      ((abortUtf8 u b).comp (respects_abortUtf8 b) (stepOsc _ acc e b fun he => hris ?_)).mono
        (by omega) r t bl m c
    subst he
    rcases hin _ heq nofun with e | e <;> rw [e] <;> rfl
  next sos e
    heq =>
    refine
      ((abortUtf8 u b).comp (respects_abortUtf8 b) (stepStr _ sos e b fun he => hris ?_)).mono
        (by omega) r t bl m c
    subst he
    rcases hin _ heq nofun with e | e <;> rw [e] <;> rfl
  next =>
    exact ((abortUtf8 u b).comp (respects_abortUtf8 b) (setPstate _ _)).mono (by omega) r t bl m c

end Pushes

/-! ## A ring at its cap -/

/-- Rows pushed onto a full ring leave it full, its oldest row moved on by as many places. -/
theorem ring_pushAll_full (r : Ring) (h : r.data.size = sbCap) :
    ∀ rows : List (Row × End),
      rows ≠ [] →
        (r.pushAll rows).data.size = sbCap ∧
          (r.pushAll rows).start =
            ((if r.start < r.data.size then r.start else 0) + rows.length) % sbCap
  | [], hne => absurd rfl hne
  | p :: rest, _ => by
    have hc : sbCap = 10000 := rfl
    have h1 : (r.push p.1 p.2).data.size = sbCap := by
      unfold Ring.push
      rw [ite_eq_right (by omega)]
      simp [h]
    have h2 :
      (r.push p.1 p.2).start = ((if r.start < r.data.size then r.start else 0) + 1) % sbCap := by
      unfold Ring.push
      rw [ite_eq_right (by omega)]
    rw [Ring.pushAll_cons]
    cases rest with
    | nil => exact ⟨h1, h2⟩
    | cons p'
      rest' =>
      obtain ⟨e1, e2⟩ := ring_pushAll_full (r.push p.1 p.2) h1 (p' :: rest') (List.cons_ne_nil _ _)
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

/-- A line feed on a terminal of one cell scrolls its blank row into the history, where it ends
hard, as the last row of a screen does, however the screen's rows ended, and counts the push. -/
theorem step_lineFeed_cell (R : Ring) (E : Array End) (p t e : Nat) :
    ∃ E' : Array End,
      Vt.step
          { Vt.init 1 1 with
            sb := R, ends := E, pushed := p, taken := t, erased := e }
          0x0A =
        { Vt.init 1 1 with
          sb := R.push (blankRow 1 {}) .hard, ends := E', pushed := p + 1, taken := t,
          erased := e } := ⟨_, rfl⟩

/-- …so line feeds fill the history of a fresh terminal of one cell with blank rows. -/
theorem feed_lineFeeds_cell (n : Nat) :
    ∃ E : Array End,
      (Vt.init 1 1).feed (List.replicate n 0x0A) =
        { Vt.init 1 1 with
          sb := Ring.pushAll {} (List.replicate n (blankRow 1 {}, .hard)), ends := E,
          pushed := n } := by
  induction n with
  | zero => exact ⟨#[], rfl⟩
  | succ n ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨E', hE'⟩ :=
      step_lineFeed_cell (Ring.pushAll {} (List.replicate n (blankRow 1 {}, .hard))) E n 0 0
    refine ⟨E', ?_⟩
    rw [List.replicate_succ', feed_append, hE, List.replicate_succ', Ring.pushAll_append]
    exact hE'

end Terminal.Vt
