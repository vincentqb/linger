module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Vt.Blind
import all Terminal.Proofs.Render.PendingGlyph
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.Tabs
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Render.Sync

/-! # A repaint restores its terminal

A repaint restores every field of a terminal `bare` keeps (`Terminal.Proofs.Vt.Blind`): the cells,
the cursor with its deferred wrap, the pen, the modes but the mouse protocol and a synchronized
update, the scroll region, the tab ruler, the stashed main screen with its cursor, the DECSC slot,
the alternate screen kept while the main one is shown, with its slot, the charsets and the shift
state, the parser state and the UTF-8 decoder.
`restore_bare_quiesce` says that a live receiver of the repaint of a live terminal of its size
holds each of them as the terminal does once its partial parser state is forgotten, which between
control sequences and characters is the terminal itself (`restore_bare`), but the wait of a cursor,
its own or the stashed main screen's, on a row that ends joining, which a re-arm would join to the
glyph before it and the repaint drops (`unjoin`, `unjoin_self`).
`Terminal.Proofs.Later` reads that through the emulator's accessors, as
`Terminal.Vt.Restores` states it, and carries it through what clients are shown of later output.

The paint's lemmas give the pen and the ruler (`restore_pen_any`, `restore_tabs_any`). This module
adds the rest: the stash and the kept screen the paint leaves (`screens_stash`, `kept_slot`), the
parked cursors and the DECSC slot exactly (`parkAnsi_eq`, `savedAnsi_eq`), a frame that keeps the
stash and the slot through the tail (`Stays`), the slots any receiver keeps with the session's
origin mode and so the modes (`restore_slots_any`, `restore_modes_any`), the cursor, region and
charsets the tail installs (`tail_shows`), and the grid and the history, a cursor outside the region
coming back on its slot's row (`restore_lands`, `restore_grid_any`, `restore_sb_any`). Of the fields
`bare` blanks, the history and the title differ in general, the bell, a synchronized update and what
XTSAVE saved are the receiver's, a mouse protocol outside those a program can set is not replayed,
and the repaint leaves no character for REP (`restore_last_any`). -/

namespace Terminal.Render

open Terminal.Vt

/-- A margin cell of a reproducible row always repaints: deferred wrap pending at the right
margin of a row the painter can express names a glyph that ends there. -/
theorem pendingAnsi_ne_nil {cols rows : Nat} {grid : Array Row} {cur : Cursor} (row : Nat)
    (pen : Pen) (hg : GridOk cols rows grid) (hy : cur.y < rows) (hp : cur.pending = true)
    (hx : cur.x + 1 = cols) : pendingAnsi cols grid cur row pen ≠ [] := by
  have hcells : grid.getD cur.y #[] = grid.getD cur.y (blankRow cols {}) :=
    getD_of_lt grid cur.y _ _ (hg.1 ▸ hy)
  have hrow : RowOk cols (grid.getD cur.y #[]) := hcells ▸ hg.2 cur.y
  have hsize : cur.y < grid.size := hg.1 ▸ hy
  unfold pendingAnsi
  dsimp only
  generalize grid.getD cur.y #[] = cells at hrow ⊢
  obtain ⟨x, hxd, hw, hm⟩ :
    ∃ x,
      (if ((cells.at cur.x).width == 0) = true then cur.x - 1 else cur.x) = x ∧
        (cellFit (cells.at x)).width ≠ 0 ∧ x + (cellFit (cells.at x)).width = cols :=
    by
    by_cases hz : (cells.at cur.x).width = 0
    · obtain ⟨hx0, h2⟩ := (hrow.pairs cur.x).2 hz
      refine ⟨cur.x - 1, by simp [hz], ?_, ?_⟩
      · rw [cellFit_id (hrow.cells _), h2]; decide
      · rw [cellFit_id (hrow.cells _), h2]; omega
    · have hc := hrow.cells cur.x
      have hone : (cells.at cur.x).width = 1 := by
        rcases PendingGlyph.base_width hc hz with h | h
        · exact h
        · have hsh := (hrow.pairs cur.x).1 h
          have hout : cells.at (cur.x + 1) = default := by
            unfold Row.at
            simp [Array.getD, hrow.size, hx]
          rw [hout] at hsh
          exact
            absurd (congrArg Cell.width hsh)
              (by
                simp [Cell.shadow]; decide)
      refine ⟨cur.x, by simp [hz], ?_, ?_⟩
      · rw [cellFit_id hc, hone]; decide
      · rw [cellFit_id hc, hone]; omega
  rw [hxd]
  have hcx : cur.x < cells.size := by
    rw [hrow.size]; omega
  rw [ite_eq_left (by simp [hp, hsize, hcx, hx, hw, hm])]
  simp [csiNum2, csiB]

/-- **A park establishes its saved cursor exactly**, deferred wrap included, on a receiver in the
paint's state whose grid can be repainted, for a cursor that waits only on a row that does not end
joining (`endsJoining`): the cursor, the pen and origin mode, which it turns on with the saved one,
and, its sequences, REP's character, and nothing else but how the rows and the history's rows end,
which the reprint of a deferred wrap's margin glyph may change (`marginEnds`, rule A). -/
theorem parkAnsi_eq (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w) (h0 : w.g0Line = false)
    (h1 : w.g1Line = false) (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true)
    (htop : w.top = 0) (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0)
    (hua : w.u8acc = 0) (hx : sv.cur.x < w.cols) (hy : sv.cur.y < w.rows)
    (hpx : sv.cur.pending = true → sv.cur.x + 1 = w.cols)
    (hax : sv.cur.armed = true → sv.cur.pending = true)
    (hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false) :
    ∃ es se : Array End,
      w.feed (parkAnsi w.cols w.grid sv) =
        { w with
          cursor := sv.cur, pen := sv.pen,
          modes := if sv.origin then { w.modes with origin := true } else w.modes, last := none,
          ends := es, sb := { w.sb with ends := se } } := by
  generalize hm : (if sv.origin then { w.modes with origin := true } else w.modes) = M
  obtain ⟨c1, l1, hw1⟩ :
    ∃ c1 l1,
      w.feed (if sv.origin then modeSet 6 true else []) =
        { w with
          cursor := c1, modes := M, last := l1 } :=
    by
    rw [← hm]
    cases ho : sv.origin
    · exact ⟨w.cursor, w.last, by simp only [Bool.false_eq_true, ↓reduceIte, feed_nil]⟩
    · refine ⟨(Vt.moveTo { w with modes := { w.modes with origin := true } } 0 0).cursor, none, ?_⟩
      simp only [↓reduceIte]
      rw [modeSet_feed_eq 6 true (by decide) (by decide) hps hun]
      simp [Vt.setMode, Vt.moveTo, ← hps]
  have hMins : M.insert = false := by
    rw [← hm]; split <;> exact hins
  have hMwrap : M.wrap = true := by
    rw [← hm]; split <;> exact hwrap
  have hrowsLe := hg.rowsLe
  have hcolsLe := hg.colsLe
  have hw2 :
    w.feed ((if sv.origin then modeSet 6 true else []) ++ penSgr sv.pen) =
      { w with
        cursor := c1, modes := M, pen := sv.pen, last := none } := by
    rw [feed_append, hw1,
      penSgr_feed (v :=
        { w with
          cursor := c1, modes := M, last := l1 })
        sv.pen hps hun]
  have e3 :
    w.feed
        ((if sv.origin then modeSet 6 true else []) ++ penSgr sv.pen ++
          csiNum2 (sv.cur.y + 1) (sv.cur.x + 1) 0x48) =
      { w with
        cursor := { x := sv.cur.x, y := sv.cur.y, pending := false }, modes := M, pen := sv.pen,
        last := none } := by
    rw [feed_append, hw2,
      cup_feed_eq (v :=
        { w with
          cursor := c1, modes := M, pen := sv.pen, last := none })
        (sv.cur.y + 1) (sv.cur.x + 1) (by omega) (by omega) (by omega) (by omega) hps hun]
    simp only [Vt.moveTo, Nat.add_sub_cancel]
    congr 2
    · omega
    · by_cases hM : M.origin <;> simp [hM, htop, hbot] <;> omega
  generalize hu :
    ({ w with
        cursor := { x := sv.cur.x, y := sv.cur.y, pending := false }, modes := M, pen := sv.pen,
        last := none } :
      Vt) =
    u at e3
  have g3 : Good u := e3 ▸ Good.feed _ hg
  have r3 : Renderable u := e3 ▸ renderable_feed hr _
  have huc : u.cols = w.cols := by rw [← hu]
  have hug : u.grid = w.grid := by rw [← hu]
  obtain ⟨es, se, he⟩ :=
    pendingAnsi_feed_eq u sv.cur (sv.cur.y + 1) sv.pen g3 r3
      (by
        rw [← hu]; exact h0)
      (by
        rw [← hu]; exact h1)
      (by
        rw [← hu]; exact hMins)
      (by
        rw [← hu]; exact hMwrap)
      (fun hy => by
        subst hu
        refine
          ⟨by omega, by
            dsimp only at hy; omega, ?_⟩
        dsimp only at hy ⊢
        unfold Vt.moveTo
        by_cases hM : M.origin <;> simp [hM, htop, hbot] <;> omega)
      (fun hp => by
        rw [← hu]; exact hj hp)
      (by
        rw [← hu]; exact hps)
      (by
        rw [← hu]; exact hun)
      (by
        rw [← hu]; exact hua)
  rw [show
      parkAnsi w.cols w.grid sv =
        (if sv.origin then modeSet 6 true else []) ++ penSgr sv.pen ++
          csiNum2 (sv.cur.y + 1) (sv.cur.x + 1) 0x48 ++
          pendingAnsi w.cols w.grid sv.cur (sv.cur.y + 1) sv.pen
      from rfl,
    feed_append, e3, ← huc, ← hug, he]
  by_cases hp : sv.cur.pending = true
  · rw [ite_eq_right
        (pendingAnsi_ne_nil _ _ r3.main
          (by
            rw [← hu]; exact hy)
          hp
          (by
            rw [← hu]; exact hpx hp))]
    subst hu
    exact ⟨es, se, rfl⟩
  · have hnil : pendingAnsi u.cols u.grid sv.cur (sv.cur.y + 1) sv.pen = [] := by
      unfold pendingAnsi
      simp [hp]
    rw [ite_eq_left hnil]
    subst hu
    have hc : ({ x := sv.cur.x, y := sv.cur.y, pending := false } : Cursor) = sv.cur := by
      revert hp hax
      cases sv.cur with
      | mk x y p a => cases p <;> cases a <;> simp
    rw [hc]
    exact ⟨w.ends, w.sb.ends, rfl⟩

/-- `G0` as `charsetsAround` designates it before its save: DEC Special Graphics when the stash
holds it, and nothing otherwise. -/
theorem g0Pre_feed (c : Bool) {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ l,
      X.feed (if c then escCharset 0x28 0x30 else []) =
        { X with
          g0Line := c || X.g0Line, last := l } := by
  cases c
  · exact ⟨X.last, by simp only [Bool.false_eq_true, ↓reduceIte, feed_nil, Bool.false_or]⟩
  · refine ⟨none, ?_⟩
    rw [ite_eq_left rfl, charset_feed_eq 0x28 0x30 (Or.inl rfl) (by decide) (by decide) hg hu]
    rfl

/-- `G1` as `charsetsAround` designates it before its save. -/
theorem g1Pre_feed (c : Bool) {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ l,
      X.feed (if c then escCharset 0x29 0x30 else []) =
        { X with
          g1Line := c || X.g1Line, last := l } := by
  cases c
  · exact ⟨X.last, by simp only [Bool.false_eq_true, ↓reduceIte, feed_nil, Bool.false_or]⟩
  · refine ⟨none, ?_⟩
    rw [ite_eq_left rfl, charset_feed_eq 0x29 0x30 (Or.inr rfl) (by decide) (by decide) hg hu]
    rfl

/-- The shift as `charsetsAround` sends it before its save. -/
theorem soPre_feed (c : Bool) {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ l,
      X.feed (if c then [0x0E] else []) =
        { X with
          shiftOut := c || X.shiftOut, last := l } := by
  cases c
  · exact ⟨X.last, by simp only [Bool.false_eq_true, ↓reduceIte, feed_nil, Bool.false_or]⟩
  · exact ⟨none, shift_feed_eq true hg hu⟩

/-- **The designations `charsetsAround` sends before its save** add the stashed sets and shift to
the receiver's. -/
theorem charsets_pre_feed (s : Saved) {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ l,
      X.feed
          ((if s.g0Line then escCharset 0x28 0x30 else []) ++
            (if s.g1Line then escCharset 0x29 0x30 else []) ++
            (if s.shiftOut then [0x0E] else [])) =
        { X with
          g0Line := s.g0Line || X.g0Line, g1Line := s.g1Line || X.g1Line,
          shiftOut := s.shiftOut || X.shiftOut, last := l } := by
  obtain ⟨l0, e0⟩ := g0Pre_feed s.g0Line hg hu
  obtain ⟨l1, e1⟩ :=
    g1Pre_feed s.g1Line (X :=
      { X with
        g0Line := s.g0Line || X.g0Line, last := l0 })
      hg hu
  obtain ⟨l2, e2⟩ :=
    soPre_feed s.shiftOut (X :=
      { X with
        g0Line := s.g0Line || X.g0Line, g1Line := s.g1Line || X.g1Line, last := l1 })
      hg hu
  rw [feed_append, feed_append, e0, e1, e2]
  exact ⟨l2, rfl⟩

/-- **The stashed character sets around DECSC**, on a receiver in ASCII with no shift: the save
records the stashed sets, the reset after it leaves the receiver's, and the sequences clear REP's
character. -/
theorem charsetsSave_feed (s : Saved) {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0)
    (h0 : X.g0Line = false) (h1 : X.g1Line = false) (hso : X.shiftOut = false) :
    X.feed (charsetsAround s (escSeq 0x37)) =
      { X with
        saved := ⟨X.cursor, X.pen, X.modes.origin, s.g0Line, s.g1Line, s.shiftOut⟩,
        last := none } := by
  unfold charsetsAround
  by_cases hc : (s.g0Line || s.g1Line || s.shiftOut) = true
  · obtain ⟨l, hpre⟩ := charsets_pre_feed s hg hu
    generalize hP :
      ({ X with
          g0Line := s.g0Line || X.g0Line, g1Line := s.g1Line || X.g1Line,
          shiftOut := s.shiftOut || X.shiftOut, last := l } :
        Vt) =
      P at hpre
    have hPg : P.pstate = .ground := by
      rw [← hP]; exact hg
    have hPu : P.u8need = 0 := by
      rw [← hP]; exact hu
    have hsave := save_feed_eq P hPg hPu
    generalize hQ :
      ({ P with
          saved := ⟨P.cursor, P.pen, P.modes.origin, P.g0Line, P.g1Line, P.shiftOut⟩,
          last := none } :
        Vt) =
      Q at hsave
    have hQg : Q.pstate = .ground := by
      rw [← hQ]; exact hPg
    have hQu : Q.u8need = 0 := by
      rw [← hQ]; exact hPu
    rw [ite_eq_left hc,
      show
        ∀ a b c d e f g : Bytes,
          a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c) ++ (d ++ (e ++ f ++ g))
        from fun _ _ _ _ _ _ _ => by simp only [List.append_assoc],
      feed_append, hpre, feed_append, hsave, ascii_feed_eq hQg hQu, ← hQ, ← hP]
    cases X
    dsimp only at h0 h1 hso ⊢
    subst h0 h1 hso
    simp only [Bool.or_false]
  · rw [ite_eq_right hc, save_feed_eq X hg hu]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨⟨a0, a1⟩, a2⟩ := hc
    rw [h0, h1, hso, a0, a1, a2]

/-- **The switch with the stashed character sets around it stashes them**: on a receiver on the
main screen in ASCII with no shift, `?1049h` saves the stashed sets with the cursor and shows an
alternate screen that keeps nothing, the pop of the keyboard flags after it changes nothing
(`charsets_switch_pop`), and the parser ends between sequences and characters. -/
theorem charsetsSwitch_stash (s : Saved) {X : Vt} (halt : X.altGrid = none)
    (hg : X.pstate = .ground) (hu : X.u8need = 0) (h0 : X.g0Line = false) (h1 : X.g1Line = false)
    (hso : X.shiftOut = false) :
    let z := X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes))
    z.altGrid = some (X.grid, ⟨X.cursor, X.pen, X.modes.origin, s.g0Line, s.g1Line, s.shiftOut⟩) ∧
      z.altKept = #[] ∧ z.altSaved = {} ∧ z.pstate = .ground ∧ z.u8need = 0 := by
  intro z
  have hsw :
    ∀ Y : Vt,
      Y.altGrid = none →
        Y.pstate = .ground →
        Y.u8need = 0 →
        Y.feed (csiPriv 1049 0x68) =
            { Y.setMode true 1049 true with
              pstate := .ground, last := none } ∧
          ((Y.setMode true 1049 true).altGrid, (Y.setMode true 1049 true).altKept,
              (Y.setMode true 1049 true).altSaved) =
            (some (Y.grid, ⟨Y.cursor, Y.pen, Y.modes.origin, Y.g0Line, Y.g1Line, Y.shiftOut⟩), #[],
              {}) ∧
          (Y.setMode true 1049 true).u8need = Y.u8need := by
    intro Y ha hYg hYu
    refine
      ⟨modeSet_feed_eq 1049 true (by decide) (by decide) hYg hYu, ?_, un_setMode _ true 1049 true⟩
    show (Y.enterAlt.altGrid, Y.enterAlt.altKept, Y.enterAlt.altSaved) = _
    unfold Vt.enterAlt Vt.cleared Vt.toAlt Vt.saveCursor Vt.cursorSaved
    dsimp only
    rw [ite_eq_right
        (show ¬(Y.altGrid.isSome = true) from by
          rw [ha]; simp)]
  show
    (X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes))).altGrid = _ ∧
      (X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes))).altKept = #[] ∧
      (X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes))).altSaved = {} ∧
      (X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes))).pstate = .ground ∧
      (X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes))).u8need = 0
  rw [charsets_switch_pop s hg hu]
  unfold charsetsAround
  by_cases hc : (s.g0Line || s.g1Line || s.shiftOut) = true
  · obtain ⟨l, hpre⟩ := charsets_pre_feed s hg hu
    generalize hP :
      ({ X with
          g0Line := s.g0Line || X.g0Line, g1Line := s.g1Line || X.g1Line,
          shiftOut := s.shiftOut || X.shiftOut, last := l } :
        Vt) =
      P at hpre
    have hPa : P.altGrid = none := by
      rw [← hP]; exact halt
    have hPg : P.pstate = .ground := by
      rw [← hP]; exact hg
    have hPu : P.u8need = 0 := by
      rw [← hP]; exact hu
    obtain ⟨he, ha3, hn⟩ := hsw P hPa hPg hPu
    simp only [Prod.mk.injEq] at ha3
    obtain ⟨ha, hka, hks⟩ := ha3
    rw [ite_eq_left hc,
      show
        ∀ a b c d e f g : Bytes,
          a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c) ++ (d ++ (e ++ f ++ g))
        from fun _ _ _ _ _ _ _ => by simp only [List.append_assoc],
      feed_append, hpre, feed_append, he,
      ascii_feed_eq (w :=
        { Vt.setMode P true 1049 true with
          pstate := .ground, last := none })
        rfl (hn.trans hPu)]
    refine ⟨?_, hka, hks, rfl, hn.trans hPu⟩
    show (Vt.setMode P true 1049 true).altGrid = _
    rw [ha, ← hP, h0, h1, hso]
    simp only [Bool.or_false]
  · obtain ⟨he, ha3, hn⟩ := hsw X halt hg hu
    simp only [Prod.mk.injEq] at ha3
    obtain ⟨ha, hka, hks⟩ := ha3
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨⟨a0, a1⟩, a2⟩ := hc
    rw [ite_eq_right (by simp [a0, a1, a2]), he]
    refine ⟨?_, hka, hks, rfl, hn.trans hu⟩
    show (X.setMode true 1049 true).altGrid = _
    rw [ha, h0, h1, hso, a0, a1, a2]

/-- **A park and its save install the parked slot exactly** on a receiver in the paint's state,
for a cursor that waits only on a row that does not end joining (`endsJoining`): `ESC 7` saves the
parked cursor, pen and origin mode with the slot's character sets, and nothing else changes but
the cursor, how the rows and the history's rows end and REP's character. -/
theorem parkSave_eq (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w) (h0 : w.g0Line = false)
    (h1 : w.g1Line = false) (hso : w.shiftOut = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false) (htop : w.top = 0)
    (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0)
    (hx : sv.cur.x < w.cols) (hy : sv.cur.y < w.rows)
    (hpx : sv.cur.pending = true → sv.cur.x + 1 = w.cols)
    (hax : sv.cur.armed = true → sv.cur.pending = true)
    (hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false) :
    ∃ c es se,
      w.feed (parkAnsi w.cols w.grid sv ++ charsetsAround sv (escSeq 0x37) ++ originOffAnsi sv) =
        { w with
          cursor := c, pen := sv.pen, saved := sv, last := none, ends := es,
          sb := { w.sb with ends := se } } := by
  obtain ⟨E, S, hpk⟩ :=
    parkAnsi_eq w sv hg hr h0 h1 hins hwrap htop hbot hps hun hua hx hy hpx hax hj
  generalize hM : (if sv.origin then { w.modes with origin := true } else w.modes) = M at hpk
  rw [feed_append, feed_append, hpk,
    charsetsSave_feed sv (X :=
      { w with
        cursor := sv.cur, pen := sv.pen, modes := M, last := none, ends := E,
        sb := { w.sb with ends := S } })
      hps hun h0 h1 hso]
  have hmeq : ({ w.modes with origin := false } : Modes) = w.modes := by rw [← ho]
  have hsv :
    ∀ o, o = sv.origin → (⟨sv.cur, sv.pen, o, sv.g0Line, sv.g1Line, sv.shiftOut⟩ : Saved) = sv := by
    rintro o rfl; rfl
  unfold originOffAnsi
  cases hs : sv.origin
  · rw [hs] at hM
    simp only [Bool.false_eq_true, ↓reduceIte] at hM ⊢
    subst hM
    exact
      ⟨sv.cur, E, S, by
        rw [hsv w.modes.origin (ho.trans hs.symm)]; rfl⟩
  · rw [hs] at hM
    simp only [↓reduceIte] at hM ⊢
    subst hM
    rw [modeSet_feed_eq 6 false (by decide) (by decide) ?hg ?hu]
    · simp only [Vt.setMode, Vt.moveTo, Bool.false_eq_true, ↓reduceIte, ← hps]
      rw [hmeq, hsv true hs.symm]
      exact ⟨_, _, _, rfl⟩
    · exact hps
    · exact hun

/-- **A DECSC slot's replay installs the slot exactly**, cursor with its deferred wrap, pen, origin
mode and character sets, on a receiver in the paint's state that shows the slot's grid: when the
row of a cursor that waits ends joining, the cells it holds back are erased first and written again
after (`slotAnsi`), and nothing else changes but the cursor, the pen, how the rows and the history's
rows end and REP's character. -/
theorem slotAnsi_eq (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w) (h0 : w.g0Line = false)
    (h1 : w.g1Line = false) (hso : w.shiftOut = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false) (htop : w.top = 0)
    (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0)
    (hx : sv.cur.x < w.cols) (hy : sv.cur.y < w.rows)
    (hpx : sv.cur.pending = true → sv.cur.x + 1 = w.cols)
    (hax : sv.cur.armed = true → sv.cur.pending = true) :
    ∃ c p l es se,
      w.feed (slotAnsi w.cols w.grid sv (escSeq 0x37)) =
        { w with
          cursor := c, pen := p, saved := sv, last := l, ends := es,
          sb := { w.sb with ends := se } } := by
  simp only [slotAnsi]
  split
  · rename_i hJ
    simp only [Bool.and_eq_true] at hJ
    obtain ⟨-, hJr⟩ := hJ
    have hyg : sv.cur.y < w.grid.size := by
      rcases Nat.lt_or_ge sv.cur.y w.grid.size with h | h
      · exact h
      · rw [Array.getD, dite_eq_right (by omega), endsJoining_empty] at hJr
        exact absurd hJr (by decide)
    have hrow : RowOk w.cols (w.grid.getD sv.cur.y #[]) := by
      rw [getD_of_lt w.grid sv.cur.y #[] (blankRow w.cols {}) hyg]
      exact hr.main.2 sv.cur.y
    generalize hR : w.grid.getD sv.cur.y #[] = row at hrow hJr ⊢
    have hset : w.grid.setIfInBounds sv.cur.y row = w.grid := by
      rw [← hR]
      exact setIfInBounds_getD_self w.grid sv.cur.y #[]
    have hE :
      (w.grid.setIfInBounds sv.cur.y (erasedTo row (Cell.erased w.pen) row.size)).getD sv.cur.y
          #[] =
        erasedTo row (Cell.erased w.pen) row.size :=
      getD_set_self _ _ _ _ hyg
    have hpk :
      parkAnsi w.cols (w.grid.setIfInBounds sv.cur.y (erasedTo row (Cell.erased w.pen) row.size))
          sv =
        parkAnsi w.cols w.grid sv :=
      parkAnsi_congr _ _ _ sv Array.size_setIfInBounds (by rw [hE, size_erasedTo, hR]) fun j hj =>
        by
        rw [hE, hR]
        exact at_erasedTo_of_false (heldErased_tail row.size hrow hJr hj)
    obtain ⟨c1, l1, es1, se1, he1⟩ := heldErase_feed w sv.cur.y row hR hrow hg ho hps hun hyg hy
    have hg1 := Good.feed (heldEraseAnsi row sv.cur.y) hg
    have hr1 := renderable_feed hr (heldEraseAnsi row sv.cur.y)
    rw [he1] at hg1 hr1
    obtain ⟨c2, es2, se2, he2⟩ :=
      parkSave_eq _ sv hg1 hr1 h0 h1 hso hins hwrap ho htop hbot hps hun hua hx hy hpx hax
        (fun _ => by
          show
            endsJoining
                ((w.grid.setIfInBounds sv.cur.y (erasedTo row (Cell.erased w.pen) row.size)).getD
                  sv.cur.y #[])
                w.cols =
              false
          rw [hE]
          exact endsJoining_erasedTo _ hrow rfl hJr)
    have hgrp :
      heldEraseAnsi row sv.cur.y ++ parkAnsi w.cols w.grid sv ++ charsetsAround sv (escSeq 0x37) ++
          originOffAnsi sv ++
          csiNum2 (sv.cur.y + 1) 1 0x48 ++
          (heldAnsi row sv.pen).1 =
        heldEraseAnsi row sv.cur.y ++
          ((parkAnsi w.cols w.grid sv ++ charsetsAround sv (escSeq 0x37) ++ originOffAnsi sv) ++
            (csiNum2 (sv.cur.y + 1) 1 0x48 ++ (heldAnsi row sv.pen).1)) := by
      simp only [List.append_assoc]
    rw [hgrp, feed_append, he1, feed_append, ← hpk, he2]
    obtain ⟨c3, p3, l3, es3, se3, he3⟩ :=
      heldRestore_feed { w with saved := sv } w.grid row (Cell.erased w.pen) sv.cur.y sv.pen c2 none
        es2 se2 hg.colsPos hg.colsLe hg.rowsLe hrow rfl rfl hy hyg ho hins hps hun hua
    rw [hset] at he3
    exact ⟨c3, p3, l3, es3, se3, he3⟩
  · rename_i hJ
    have hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false := by
      intro hp
      cases he : endsJoining (w.grid.getD sv.cur.y #[]) w.cols
      · rfl
      · exact absurd (by simp only [hp, he, Bool.and_self]) hJ
    obtain ⟨c, es, se, h⟩ :=
      parkSave_eq w sv hg hr h0 h1 hso hins hwrap ho htop hbot hps hun hua hx hy hpx hax hj
    exact ⟨c, sv.pen, none, es, se, h⟩

/-- **The DECSC slot's replay installs the session's slot exactly**, cursor with its deferred
wrap, pen, origin mode and character sets, on a receiver in the paint's state that already shows
the session's grid (`slotAnsi_eq`); it changes nothing else but the cursor, the pen, how the rows
and the history's rows end and REP's character. -/
theorem savedAnsi_eq (v w : Vt) (hgv : Good v) (hg : Good w) (hr : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hgrid : w.grid = v.grid)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hso : w.shiftOut = false)
    (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false)
    (htop : w.top = 0) (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0)
    (hua : w.u8acc = 0) :
    ∃ c p l es se,
      w.feed (savedAnsi v) =
        { w with
          cursor := c, pen := p, saved := v.saved, last := l, ends := es,
          sb := { w.sb with ends := se } } := by
  rw [show savedAnsi v = slotAnsi w.cols w.grid v.saved (escSeq 0x37) from by
      rw [hcols, hgrid]; rfl]
  exact
    slotAnsi_eq w v.saved hg hr h0 h1 hso hins hwrap ho htop hbot hps hun hua (hcols ▸ hgv.savX)
      (hrows ▸ hgv.savY) (fun h => hcols ▸ hgv.savPendX h) hgv.savArmHeld

/-- **The kept screen's stage installs the session's kept screen and its slot exactly.** After
`kept_paint`, the slot's replay installs the slot (`slotAnsi_eq`), and `?47l` keeps the alternate
screen with the slot so made. -/
theorem kept_slot {z v : Vt} (hgv : Good v) (hgood : Good z) (hren : Renderable z)
    (hcols : z.cols = v.cols) (hrows : z.rows = v.rows) (hg : z.pstate = .ground)
    (hun : z.u8need = 0) (hua : z.u8acc = 0) (hins : z.modes.insert = false)
    (hwrap : z.modes.wrap = true) (horg : z.modes.origin = false) (halt : z.altGrid = none)
    (hst : stick z = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩) (hpos : 0 < v.cols)
    (hkok : ∀ y', RowOk v.cols (v.altKept.getD y' (blankRow v.cols {})))
    (hksz : v.altKept.size = v.rows) :
    (z.feed (keptAnsi v)).altKept = v.altKept ∧ (z.feed (keptAnsi v)).altSaved = v.altSaved := by
  obtain ⟨Ac, Ar, At, Ab, Ag, An, Aa, Ains, Awrap, Ao, A0, A1, Aso, Agrid, ⟨mg, ms, Aalt⟩, -⟩ :=
    kept_paint hgood hren hcols hrows hg hun hua hins hwrap horg halt hst hpos hkok hksz
  have gA := Good.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept) hgood
  have rA :=
    renderable_feed hren (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept)
  have hsplit :
    z.feed (keptAnsi v) =
      ((z.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept)).feed
            (slotAnsi v.cols v.altKept v.altSaved (escSeq 0x37))).feed
        (modeSet 47 false) := by
    unfold keptAnsi
    simp only [feed_append]
  generalize hA : z.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept) =
    A at Ac Ar At Ab Ag An Aa Ains Awrap Ao A0 A1 Aso Agrid Aalt gA rA hsplit
  rw [hsplit]
  obtain ⟨c, p, l, es, se, hslot⟩ :
    ∃ c p l es se,
      A.feed (slotAnsi v.cols v.altKept v.altSaved (escSeq 0x37)) =
        { A with
          cursor := c, pen := p, saved := v.altSaved, last := l, ends := es,
          sb := { A.sb with ends := se } } :=
    by
    rw [← Ac, ← Agrid]
    exact
      slotAnsi_eq A v.altSaved gA rA A0 A1 Aso Ains Awrap Ao At Ab Ag An Aa
        (by
          rw [Ac]; exact hgv.keptX)
        (by
          rw [Ar]; exact hgv.keptY)
        (fun h => by
          rw [Ac]; exact hgv.keptPendX h)
        hgv.keptArmHeld
  have Kalt :
    ({ A with
            cursor := c, pen := p, saved := v.altSaved, last := l, ends := es,
            sb := { A.sb with ends := se } } :
          Vt).altGrid =
      some (mg, ms) :=
    Aalt
  rw [hslot, hide47_feed Kalt Ag An]
  exact ⟨Agrid, rfl⟩

/-! ### The tail keeps the stash and the slot

`stash` is the stashed main screen with its cursor, the DECSC slot, and the alternate screen kept
while the main one is shown with its slot: what the paint and the slot's replay establish and
every later stage leaves alone. `Stays` is `Fixes` at it, built from the per-construct facts below
the way `Keeps` is at the grid. -/

/-- The stashed main screen, the DECSC slot and the kept alternate screen with its slot. -/
def stash (v : Vt) : Option (Array Row × Saved) × Saved × Array Row × Saved :=
  (v.altGrid, v.saved, v.altKept, v.altSaved)

theorem psBlind_stash : PsBlind stash := fun _ _ _ => rfl

/-- From ground, `bs` returns to ground with nothing half-decoded and keeps the stash and the slot. -/
abbrev Stays (bs : Bytes) : Prop := Fixes stash bs

theorem Stays.streamPred : StreamPred Stays := Fixes.streamPred stash

theorem stash_cup (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x48) = stash w := by
  rw [frame_csiDispatch_cup]; rfl

theorem stash_cha (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x47) = stash w := by
  rw [frame_csiDispatch_cha]; rfl

theorem stash_sgr (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x6D) = stash w := by
  rw [frame_csiDispatch_sgr]; rfl

theorem stash_tbc (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x67) = stash w := by
  rw [frame_csiDispatch_tbc]; rfl

theorem stash_stbm (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x72) = stash w := by
  cases hp : t.priv == 0x3F
  · rw [frame_csiDispatch_stbm w t hp]; rfl
  · rw [frame_csiDispatch_restore w t hp]; rfl

theorem stash_print (w : Vt) (c : Char) : stash (w.print c) = stash w := by
  exact congrArg (fun o : OffScreen => (o.alt, o.saved, o.kept, o.keptSaved)) (off_print w c)

/-- `ESC =`, `ESC H`, `ESC >` and `ESC \` write a mode flag, the tab ruler or nothing. -/
theorem stays_escSeq (b : UInt8) (hb : b = 0x3D ∨ b = 0x48 ∨ b = 0x3E ∨ b = 0x5C) :
    Stays (escSeq b) := by
  intro v hg hu
  rw [show escSeq b = [0x1B] ++ [b] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [b]) = (w.step 0x1B).step b from fun w => by
      simp [Vt.feed]]
  rw [esc_step_eq hg hu, step_of_esc_quiet b rfl (by simpa using hu)]
  rcases hb with h | h | h | h <;> subst h <;> show _ ∧ _ ∧ _ <;> unfold Vt.stepEsc <;>
    rw [fold_of_lt (by decide)] <;>
    dsimp only <;>
    exact ⟨rfl, by simpa using hu, rfl⟩

/-- `ESC ( x` / `ESC ) x` set a charset flag. -/
theorem stays_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x)
    (hhi : x ≤ 0x7E) : Stays (escCharset i x) := by
  intro v hg hu
  rw [show escCharset i x = [0x1B] ++ [i, x] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [i, x]) = ((w.step 0x1B).step i).step x from fun w => by
      simp [Vt.feed]]
  rw [esc_step_eq hg hu]
  have hinter : (Vt.step { v with pstate := .esc }) i = { v with pstate := .escInter i } := by
    rw [step_of_esc_quiet i rfl (by simpa using hu)]
    unfold Vt.stepEsc
    rcases hi with h | h
    · subst h; rfl
    · subst h; rfl
  rw [hinter, step_of_escInter_quiet x rfl (by simpa using hu)]
  show _ ∧ _ ∧ _
  rw [stepEscInter_final _ i x hlo hhi]
  repeat' split
  all_goals exact ⟨rfl, by simpa using hu, rfl⟩

/-- `SO` sets the shift flag. -/
theorem stays_shiftOut : Stays [0x0E] := fun v hg hu => by
  have h :
    v.feed [0x0E] =
      { v with
        shiftOut := true, last := none } :=
    shift_feed_eq true hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

theorem stays_penSgr (p : Pen) : Stays (penSgr p) := fixes_penSgr psBlind_stash p stash_sgr

theorem stays_cup (a b : Nat) : Stays (csiNum2 a b 0x48) :=
  fixes_csiNum2 psBlind_stash a b 0x48 (by decide) (by decide) stash_cup

theorem stays_cha (n : Nat) : Stays (csiNum n 0x47) :=
  fixes_csiNum psBlind_stash n 0x47 (by decide) (by decide) stash_cha

theorem stays_cursorAnsi (v : Vt) : Stays (cursorAnsi v) := Stays.streamPred.cursorAnsi stays_cup v

theorem stays_regionAnsi (v : Vt) : Stays (regionAnsi v) :=
  Stays.streamPred.regionAnsi
    (fun a b => fixes_csiNum2 psBlind_stash a b 0x72 (by decide) (by decide) stash_stbm) v

theorem stays_tabsAnsi (v : Vt) : Stays (tabsAnsi v) :=
  Stays.streamPred.tabsAnsi (fixes_csiNum psBlind_stash 3 0x67 (by decide) (by decide) stash_tbc)
    stays_cha (stays_escSeq 0x48 (by decide)) v

theorem stays_titleAnsi (v : Vt) : Stays (titleAnsi v) := by
  unfold titleAnsi
  exact
    fixes_osc psBlind_stash _ fun w acc => by
      rw [frame_oscFinish]; rfl

theorem stays_charsetAnsi (v : Vt) : Stays (charsetAnsi v) :=
  Stays.streamPred.charsetAnsi
    (fun _ _ hi hx =>
      stays_escCharset _ _ hi (by rcases hx with h | h <;> subst h <;> decide)
        (by rcases hx with h | h <;> subst h <;> decide))
    stays_shiftOut v

/-- A mode other than the screen switches and the DECSC slot's leaves the stash and the slot. -/
theorem stash_setMode (v : Vt) (priv : Bool) (n : Nat) (on : Bool) (h47 : n ≠ 47) (h1047 : n ≠ 1047)
    (h1048 : n ≠ 1048) (h1049 : n ≠ 1049) : stash (v.setMode priv n on) = stash v := by
  unfold Vt.setMode
  split
  · split
    all_goals
      first
      | rfl
      | (cases on <;> rfl)
      | rw [frame_moveTo]
      | exact absurd rfl h47
      | exact absurd rfl h1047
      | exact absurd rfl h1048
      | exact absurd rfl h1049
  · split
    all_goals rfl

theorem stash_csiDispatch_mode (v : Vt) (s : CsiState) (final : UInt8) (n : Nat) (sub : Bool)
    (hf : final = 0x68 ∨ final = 0x6C) (hp : s.params = #[(n, sub)]) (h47 : n ≠ 47)
    (h1047 : n ≠ 1047) (h1048 : n ≠ 1048) (h1049 : n ≠ 1049) :
    stash (v.csiDispatch s final) = stash v := by
  by_cases hi : (s.ignore || !s.takes final) = true
  · rw [csiDispatch_skipped v hi]
  · rcases hf with rfl | rfl
    · rw [csiDispatch_sm_one v s n sub (CsiState.of_gate hi).1 hp (CsiState.of_gate hi).2]
      exact stash_setMode v _ n true h47 h1047 h1048 h1049
    · rw [csiDispatch_rm_one v s n sub (CsiState.of_gate hi).1 hp (CsiState.of_gate hi).2]
      exact stash_setMode v _ n false h47 h1047 h1048 h1049

/-- `CSI ? n h` / `CSI ? n l` for a mode `stash_setMode` names. -/
theorem stays_modeSet (n : Nat) (on : Bool) (hlt : n < 65535) (h47 : n ≠ 47) (h1047 : n ≠ 1047)
    (h1048 : n ≠ 1048) (h1049 : n ≠ 1049) : Stays (modeSet n on) := by
  have hf :
    (if on then (0x68 : UInt8) else 0x6C) = 0x68 ∨
      (if on then (0x68 : UInt8) else 0x6C) = 0x6C := by
    cases on <;> simp
  have h1 : (0x40 : UInt8) ≤ (if on then 0x68 else 0x6C) := by cases on <;> decide
  have h2 : (if on then (0x68 : UInt8) else 0x6C) ≤ 0x7E := by cases on <;> decide
  intro v hg hu
  rw [show
      modeSet n on = [0x1B, 0x5B] ++ ([(0x3F : UInt8)] ++ (digits n ++ [if on then 0x68 else 0x6C]))
      from by
      unfold modeSet csiPriv csiB; cases on <;> simp]
  rw [feed_append, feed_append]
  rw [keeps_csi_open hg hu]
  rw [show ∀ (w : Vt), w.feed [(0x3F : UInt8)] = w.step 0x3F from fun _ => rfl]
  rw [step_of_csi_quiet (0x3F : UInt8) (v := { v with pstate := .csi {} }) (s := {}) rfl
      (by simpa using hu)]
  unfold Vt.stepCsi
  rw [show fold (0x3F : UInt8) = 0x3F from rfl, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide)]
  exact
    fixes_csi_digits_tail psBlind_stash n _ h1 h2 hlt
      (fun w t sub ha => stash_csiDispatch_mode w t _ n sub hf ha h47 h1047 h1048 h1049) rfl
      (by simpa using hu) rfl rfl rfl

theorem stays_irm (on : Bool) : Stays (csiNum 4 (if on then 0x68 else 0x6C)) := by
  cases on
  · exact
      fixes_csiNum_arg psBlind_stash 4 0x6C (by decide) (by decide) (by omega)
        (fun w t sub ha =>
          stash_csiDispatch_mode w t _ 4 sub (Or.inr rfl) ha (by omega) (by omega) (by omega)
            (by omega))
  · exact
      fixes_csiNum_arg psBlind_stash 4 0x68 (by decide) (by decide) (by omega)
        (fun w t sub ha =>
          stash_csiDispatch_mode w t _ 4 sub (Or.inl rfl) ha (by omega) (by omega) (by omega)
            (by omega))

theorem stays_modesAnsi (v : Vt) : Stays (modesAnsi v) :=
  Stays.streamPred.modesAnsi v
    (fun n on h => stays_modeSet n on (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun h => by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact stays_modeSet _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (stays_modeSet 6 _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (stays_escSeq 0x3D (by decide)) (stays_escSeq 0x3E (by decide)) stays_irm
    (fixes_shapeAnsi (fun _ _ _ => rfl) _)

theorem stays_utf8_safe (ch : Char) : Stays (utf8 (safeChar ch)) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8_feed_ground_need (safeChar ch) (safeChar_printable ch) hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run stash_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8_no_ctl _ (safeChar_ge ch).1 (safeChar_ge ch).2 b hb).1⟩

theorem stays_utf8s (cs : List Char) : Stays (utf8s cs) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8s_feed_ground_need cs hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run stash_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8s_no_ctl cs b hb).1⟩

theorem stays_crlf : Stays [0x0D, 0x0A] := by
  intro w hg hu
  rw [crlf_feed hg hu]
  refine
    ⟨by
      rw [ps_lineFeed]; exact hg, by
      rw [un_lineFeed]; exact hu, ?_⟩
  rw [frame_lineFeed]; rfl

theorem stays_home : Stays (csiB ++ [0x48]) := by
  have h := fixes_csi_seq psBlind_stash [] 0x48 ParamBytes.nil (by decide) (by decide) stash_cup
  rwa [List.append_nil] at h

theorem stays_gridAnsi (g : Array Row) : Stays (gridAnsi g) :=
  Stays.streamPred.gridAnsi (fixes_csiNum psBlind_stash 0 0x6D (by decide) (by decide) stash_sgr)
    stays_home stays_crlf
    (fun row p =>
      Stays.streamPred.rowPaint stays_penSgr stays_utf8_safe stays_utf8s stays_cha row p)
    g

theorem stash_ed (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x4A) = stash w := by
  by_cases hi : (t.ignore || !t.takes 0x4A) = true
  · rw [csiDispatch_skipped w hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]
    show
      stash
          (if t.arg 0 0 ≤ 2 then (w.eraseScreen (t.arg 0 0)).clearPending
          else w.eraseScreen (t.arg 0 0)) =
        stash w
    split <;> (rw [frame_eraseScreen]; rfl)

theorem stash_ech (w : Vt) (t : CsiState) : stash (w.csiDispatch t 0x58) = stash w := by
  by_cases hi : (t.ignore || !t.takes 0x58) = true
  · rw [csiDispatch_skipped w hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    show stash (w.eraseChars (t.arg 0 1)).clearPending = stash w
    rfl

theorem stays_sgr0 : Stays (csiNum 0 0x6D) :=
  fixes_csiNum psBlind_stash 0 0x6D (by decide) (by decide) stash_sgr

theorem stays_cleanAnsi : Stays cleanAnsi := by
  unfold cleanAnsi csiPlain
  exact
    Fixes.append
      (Fixes.append (stays_cup 9999 9999)
        (fixes_csiNum psBlind_stash 1 0x4A (by decide) (by decide) stash_ed))
      stays_home

/-- `SI` clears the shift flag. -/
theorem stays_shiftIn : Stays [0x0F] := fun v hg hu => by
  have h :
    v.feed [0x0F] =
      { v with
        shiftOut := false, last := none } :=
    shift_feed_eq false hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

theorem stays_cellText (c : Cell) : Stays (cellText c) :=
  Fixes.append (stays_utf8_safe _) (stays_utf8s _)

theorem stays_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) :
    Stays (pendingAnsi cols grid cur row pen) :=
  Stays.streamPred.pendingAnsi stays_cup stays_penSgr stays_cellText
    (fun on => stays_modeSet 7 on (by omega) (by omega) (by omega) (by omega) (by omega)) cols grid
    cur row pen

theorem stays_parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) : Stays (parkAnsi cols grid s) :=
  Stays.streamPred.parkAnsi
    (stays_modeSet 6 true (by omega) (by omega) (by omega) (by omega) (by omega)) stays_penSgr
    stays_cup stays_pendingAnsi cols grid s

theorem stays_originOffAnsi (s : Saved) : Stays (originOffAnsi s) :=
  Stays.streamPred.originOffAnsi
    (stays_modeSet 6 false (by omega) (by omega) (by omega) (by omega) (by omega)) s

theorem stays_heldEraseAnsi (row : Row) (y : Nat) : Stays (heldEraseAnsi row y) :=
  Stays.streamPred.heldEraseAnsi stays_cup
    (fixes_csiNum psBlind_stash 2 0x58 (by decide) (by decide) stash_ech) row y

theorem stays_heldAnsi (row : Row) (pen : Pen) : Stays (heldAnsi row pen).1 :=
  Stays.streamPred.heldAnsi stays_cha stays_penSgr stays_cellText row pen

theorem stays_crlfRun (n : Nat) : Stays (List.replicate n crlfB).flatten := by
  induction n with
  | zero => exact Fixes.nil _
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact Fixes.append stays_crlf ih

/-- The history stage keeps the stash and the slot. -/
theorem stays_scrollbackAnsi (v : Vt) : Stays (scrollbackAnsi v) := by
  unfold scrollbackAnsi
  refine
    Fixes.append
      (Fixes.append (Fixes.append ?_ (stays_irm false))
        (stays_modeSet 6 false (by omega) (by omega) (by omega) (by omega) (by omega)))
      (stays_modeSet 7 true (by omega) (by omega) (by omega) (by omega) (by omega))
  refine Stays.streamPred.ite (fun _ => Fixes.nil _) fun _ => ?_
  exact
    Fixes.append
      (Fixes.append (fixes_csiNum psBlind_stash 3 0x4A (by decide) (by decide) stash_ed)
        (Stays.streamPred.historyPaint stays_sgr0 stays_home stays_crlf
          (fun row p =>
            Stays.streamPred.rowPaint stays_penSgr stays_utf8_safe stays_utf8s stays_cha row p)
          _))
      (stays_crlfRun _)

/-! ### Any receiver keeps the origin mode of the session's slots

The prologue's `?1049l` shows any receiver its main screen, so the screens' paint, the DECSC slot's
replay and the tail leave it on the screen the session shows, with each slot of the session that
saves origin mode saved with it (`restore_slots_any`): what the DECRC of a cursor outside the
region (`outsideAnsi`) restores there. -/

/-- A park with origin mode on turns it on. -/
theorem park_origin (cols : Nat) (grid : Array Row) (s : Saved) {X : Vt} (hg : X.pstate = .ground)
    (hu : X.u8need = 0) (ho : s.origin = true) :
    (X.feed (parkAnsi cols grid s)).modes.origin = true := by
  unfold parkAnsi
  rw [ite_eq_left ho]
  have h :=
    ((((mmap_origin true).comp (mmap_id_penSgr s.pen)).comp
            (mmap_id_cup (s.cur.y + 1) (s.cur.x + 1))).comp
        (mmap_pendingAnsi cols grid s.cur (s.cur.y + 1) s.pen) X hg hu).2.2
  rw [h]
  rfl

/-- **The save around a park's character sets**, on any quiet receiver: it keeps both screens and
the alternate screen's slot, and saves the receiver's origin mode. -/
theorem charsetsSave_origin (s : Saved) {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ Y,
      X.feed (charsetsAround s (escSeq 0x37)) = Y ∧
        Y.pstate = .ground ∧
        Y.u8need = 0 ∧
        Y.altGrid = X.altGrid ∧
        Y.altKept = X.altKept ∧ Y.altSaved = X.altSaved ∧ Y.saved.origin = X.modes.origin := by
  have hpre :=
    ((CsFrame.ite (c := s.g0Line = true)
              (csFrame_escCharset 0x28 0x30 (Or.inl rfl) (by decide) (by decide))
              CsFrame.nil).append
          (CsFrame.ite (c := s.g1Line = true)
            (csFrame_escCharset 0x29 0x30 (Or.inr rfl) (by decide) (by decide)) CsFrame.nil)).append
      (CsFrame.ite (c := s.shiftOut = true) csFrame_so CsFrame.nil)
  unfold charsetsAround
  by_cases hc : (s.g0Line || s.g1Line || s.shiftOut) = true
  · rw [ite_eq_left hc]
    obtain ⟨g0, g1, so, sv, l, h⟩ := hpre X hg hu
    rw [show
        ∀ a b c d e f g : Bytes,
          a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c) ++ (d ++ (e ++ f ++ g))
        from fun _ _ _ _ _ _ _ => by simp only [List.append_assoc],
      feed_append, h, feed_append, save_feed_eq _ (by exact hg) (by exact hu),
      ascii_feed_eq (by exact hg) (by exact hu)]
    exact ⟨_, rfl, hg, hu, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hc, save_feed_eq X hg hu]
    exact ⟨_, rfl, hg, hu, rfl, rfl, rfl, rfl⟩

/-- **The switch with the stashed character sets around it**, on any quiet receiver of the main
screen: it shows the alternate screen, with the main screen stashed with the receiver's origin
mode. -/
theorem charsetsSwitch_origin (s : Saved) {X : Vt} (halt : X.altGrid = none)
    (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ Y,
      X.feed (charsetsAround s (csiPriv 1049 0x68 ++ Keys.pop.bytes)) = Y ∧
        Y.pstate = .ground ∧
        Y.u8need = 0 ∧ ∃ g sv, Y.altGrid = some (g, sv) ∧ sv.origin = X.modes.origin := by
  have hsw (Y : Vt) (ha : Y.altGrid = none) (hYg : Y.pstate = .ground) (hYu : Y.u8need = 0) :
    ∃ Z,
      Y.feed (csiPriv 1049 0x68) = Z ∧
        Z.pstate = .ground ∧
        Z.u8need = 0 ∧
        Z.altGrid =
          some (Y.grid, ⟨Y.cursor, Y.pen, Y.modes.origin, Y.g0Line, Y.g1Line, Y.shiftOut⟩) := by
    refine
      ⟨_, modeSet_feed_eq 1049 true (by decide) (by decide) hYg hYu, rfl,
        (un_setMode _ true 1049 true).trans hYu, ?_⟩
    show Y.enterAlt.altGrid = _
    unfold Vt.enterAlt Vt.cleared Vt.toAlt Vt.saveCursor Vt.cursorSaved
    dsimp only
    rw [ite_eq_right
        (show ¬(Y.altGrid.isSome = true) from by
          rw [ha]; simp)]
  have hpre :=
    ((CsFrame.ite (c := s.g0Line = true)
              (csFrame_escCharset 0x28 0x30 (Or.inl rfl) (by decide) (by decide))
              CsFrame.nil).append
          (CsFrame.ite (c := s.g1Line = true)
            (csFrame_escCharset 0x29 0x30 (Or.inr rfl) (by decide) (by decide)) CsFrame.nil)).append
      (CsFrame.ite (c := s.shiftOut = true) csFrame_so CsFrame.nil)
  rw [charsets_switch_pop s hg hu]
  unfold charsetsAround
  by_cases hc : (s.g0Line || s.g1Line || s.shiftOut) = true
  · rw [ite_eq_left hc]
    obtain ⟨g0, g1, so, sv, l, h⟩ := hpre X hg hu
    rw [show
        ∀ a b c d e f g : Bytes,
          a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c) ++ (d ++ (e ++ f ++ g))
        from fun _ _ _ _ _ _ _ => by simp only [List.append_assoc],
      feed_append, h, feed_append]
    obtain ⟨Z, hZ, z1, z2, z3⟩ :=
      hsw
        { X with
          g0Line := g0, g1Line := g1, shiftOut := so, saved := sv, last := l }
        halt hg hu
    rw [hZ, ascii_feed_eq z1 z2]
    exact ⟨_, rfl, z1, z2, _, _, z3, rfl⟩
  · rw [ite_eq_right hc]
    obtain ⟨Z, hZ, z1, z2, z3⟩ := hsw X halt hg hu
    rw [hZ]
    exact ⟨_, rfl, z1, z2, _, _, z3, rfl⟩

/-- **A park and its save**, on any quiet receiver: they keep both screens and the alternate
screen's slot, and save origin mode on with a slot that has it on. -/
theorem parkSave_origin (cols : Nat) (grid : Array Row) (s : Saved) {X : Vt}
    (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ Y,
      X.feed (parkAnsi cols grid s ++ charsetsAround s (escSeq 0x37) ++ originOffAnsi s) = Y ∧
        Y.pstate = .ground ∧
        Y.u8need = 0 ∧
        Y.altGrid = X.altGrid ∧
        Y.altKept = X.altKept ∧
        Y.altSaved = X.altSaved ∧ (s.origin = true → Y.saved.origin = true) := by
  refine ⟨_, rfl, ?_⟩
  simp only [feed_append]
  obtain ⟨p1, p2, p3⟩ := stays_parkAnsi cols grid s X hg hu
  have pm := park_origin cols grid s hg hu
  simp only [stash, Prod.mk.injEq] at p3
  generalize X.feed (parkAnsi cols grid s) = P at p1 p2 p3 pm ⊢
  obtain ⟨Q, hQ, q1, q2, q3, q4, q5, q6⟩ := charsetsSave_origin s p1 p2
  rw [hQ]
  obtain ⟨r1, r2, r3⟩ := stays_originOffAnsi s Q q1 q2
  simp only [stash, Prod.mk.injEq] at r3
  refine
    ⟨r1, r2, r3.1.trans (q3.trans p3.1), r3.2.2.1.trans (q4.trans p3.2.2.1),
      r3.2.2.2.trans (q5.trans p3.2.2.2), fun ho => ?_⟩
  rw [r3.2.1, q6]
  exact pm ho

/-- **A slot's park and save**, on any quiet receiver: they keep both screens and the alternate
screen's slot, and save origin mode on with a slot that has it on. -/
theorem slotAnsi_origin (cols : Nat) (grid : Array Row) (s : Saved) {X : Vt}
    (hg : X.pstate = .ground) (hu : X.u8need = 0) :
    ∃ Y,
      X.feed (slotAnsi cols grid s (escSeq 0x37)) = Y ∧
        Y.pstate = .ground ∧
        Y.u8need = 0 ∧
        Y.altGrid = X.altGrid ∧
        Y.altKept = X.altKept ∧
        Y.altSaved = X.altSaved ∧ (s.origin = true → Y.saved.origin = true) := by
  unfold slotAnsi
  dsimp only
  by_cases hc : (s.cur.pending && endsJoining (grid.getD s.cur.y #[]) cols) = true
  · rw [ite_eq_left hc,
      show ∀ a b c d e f : Bytes, a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ c ++ d) ++ (e ++ f) from
        fun _ _ _ _ _ _ => by simp only [List.append_assoc],
      feed_append, feed_append, feed_append]
    obtain ⟨e1, e2, e3⟩ := stays_heldEraseAnsi (grid.getD s.cur.y #[]) s.cur.y X hg hu
    simp only [stash, Prod.mk.injEq] at e3
    obtain ⟨P, hP, p1, p2, p3, p4, p5, p6⟩ := parkSave_origin cols grid s e1 e2
    rw [hP]
    obtain ⟨t1, t2, t3⟩ :=
      Fixes.append (stays_cup (s.cur.y + 1) 1) (stays_heldAnsi (grid.getD s.cur.y #[]) s.pen) P p1
        p2
    simp only [feed_append, stash, Prod.mk.injEq] at t1 t2 t3
    refine
      ⟨_, rfl, t1, t2, t3.1.trans (p3.trans e3.1), t3.2.2.1.trans (p4.trans e3.2.2.1),
        t3.2.2.2.trans (p5.trans e3.2.2.2), fun ho => ?_⟩
    rw [t3.2.1]
    exact p6 ho
  · rw [ite_eq_right hc]
    exact parkSave_origin cols grid s hg hu

/-- **The kept alternate screen**, on any quiet receiver of the main screen: it leaves the main
screen shown, with the alternate screen's slot saving origin mode on when the session's does. -/
theorem kept_origin (v : Vt) {X : Vt} (halt : X.altGrid = none) (hg : X.pstate = .ground)
    (hu : X.u8need = 0) :
    ∃ K,
      X.feed (keptAnsi v) = K ∧
        K.pstate = .ground ∧
        K.u8need = 0 ∧
        K.altGrid = none ∧ (v.altSaved.origin = true → K.altSaved.origin = true) := by
  refine ⟨_, rfl, ?_⟩
  unfold keptAnsi
  simp only [feed_append]
  have e1 : X.feed (csiPriv 47 0x68) = { X.toAlt with last := none } := show47_eq hg hu
  have ta : X.toAlt.altGrid = some (X.grid, X.saved) := by
    unfold Vt.toAlt
    rw [ite_eq_right
        (show ¬(X.altGrid.isSome = true) from by
          rw [halt]; simp)]
  have a1 : ({ X.toAlt with last := none } : Vt).pstate = .ground := by
    rw [frame_toAlt]; exact hg
  have a2 : ({ X.toAlt with last := none } : Vt).u8need = 0 := by
    rw [frame_toAlt]; exact hu
  rw [e1]
  obtain ⟨c1, c2, c3⟩ :=
    Fixes.append (Fixes.append stays_sgr0 stays_cleanAnsi) (stays_gridAnsi v.altKept)
      { X.toAlt with last := none } a1 a2
  simp only [feed_append, stash, Prod.mk.injEq] at c1 c2 c3
  obtain ⟨Z, hZ, z1, z2, z3, -, -, z6⟩ := slotAnsi_origin v.cols v.altKept v.altSaved c1 c2
  rw [hZ]
  have za : Z.altGrid = some (X.grid, X.saved) := z3.trans (c3.1.trans ta)
  rw [hide47_eq z1 z2]
  unfold Vt.toMain
  rw [za]
  exact ⟨z1, z2, rfl, z6⟩

/-- **The screens**, on any quiet receiver of the main screen: they leave it quiet on the screen
the session shows, with the other screen's slot saving origin mode on when the session's does. -/
theorem screens_origin (v : Vt) {X : Vt} (halt : X.altGrid = none) (hg : X.pstate = .ground)
    (hu : X.u8need = 0) :
    (X.feed (screensAnsi v)).pstate = .ground ∧
      (X.feed (screensAnsi v)).u8need = 0 ∧
      (X.feed (screensAnsi v)).altGrid.isSome = v.altGrid.isSome ∧
      ((Vt.otherOf v.altGrid v.altSaved).origin = true →
        (Vt.otherOf (X.feed (screensAnsi v)).altGrid (X.feed (screensAnsi v)).altSaved).origin =
          true) := by
  obtain ⟨s1, s2, s3⟩ := stays_scrollbackAnsi v X hg hu
  simp only [stash, Prod.mk.injEq] at s3
  have sa : (X.feed (scrollbackAnsi v)).altGrid = none := s3.1.trans halt
  generalize hX1 : X.feed (scrollbackAnsi v) = X1 at s1 s2 sa
  match hv : v.altGrid with
  |
  none =>
    rw [show screensAnsi v = scrollbackAnsi v ++ (keptAnsi v ++ gridAnsi v.grid) from by
        unfold screensAnsi; rw [hv]]
    rw [feed_append, hX1, feed_append]
    obtain ⟨K, hK, k1, k2, k3, k4⟩ := kept_origin v sa s1 s2
    rw [hK]
    obtain ⟨t1, t2, t3⟩ := stays_gridAnsi v.grid K k1 k2
    simp only [stash, Prod.mk.injEq] at t3
    refine ⟨t1, t2, ?_, fun h => ?_⟩
    · rw [t3.1, k3]
    · rw [t3.1, t3.2.2.2, k3]
      exact k4 h
  |
  some
      (mg,
        ms) =>
    rw [show
        screensAnsi v =
          scrollbackAnsi v ++
            (gridAnsi mg ++ parkAnsi v.cols mg (unjoined v.cols mg ms) ++
              charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes) ++
              originOffAnsi ms ++
              gridAnsi v.grid)
        from by
        unfold screensAnsi; rw [hv]]
    rw [feed_append, hX1]
    simp only [feed_append]
    obtain ⟨a1, a2, a3⟩ := stays_gridAnsi mg X1 s1 s2
    simp only [stash, Prod.mk.injEq] at a3
    generalize X1.feed (gridAnsi mg) = X2 at a1 a2 a3 ⊢
    obtain ⟨b1, b2, b3⟩ := stays_parkAnsi v.cols mg (unjoined v.cols mg ms) X2 a1 a2
    have bm := park_origin v.cols mg (unjoined v.cols mg ms) a1 a2
    simp only [stash, Prod.mk.injEq] at b3
    generalize X2.feed (parkAnsi v.cols mg (unjoined v.cols mg ms)) = X3 at b1 b2 b3 bm ⊢
    obtain ⟨X4, h4, c1, c2, g, sv, c3, c4⟩ :=
      charsetsSwitch_origin ms (b3.1.trans (a3.1.trans sa)) b1 b2
    rw [h4]
    obtain ⟨d1, d2, d3⟩ := Fixes.append (stays_originOffAnsi ms) (stays_gridAnsi v.grid) X4 c1 c2
    simp only [feed_append, stash, Prod.mk.injEq] at d1 d2 d3
    refine ⟨d1, d2, ?_, fun h => ?_⟩
    · rw [d3.1, c3]; rfl
    · rw [d3.1, c3]
      show sv.origin = true
      rw [c4]
      exact
        bm
          (by
            unfold unjoined; split <;> exact h)

/-- **The prologue, `SGR 0` and the clean slate**, on any receiver: they leave it quiet on its main
screen. -/
theorem prologue_main (v w : Vt) :
    (((w.feed (prologueAnsi v)).feed (csiNum 0 0x6D)).feed cleanAnsi).pstate = .ground ∧
      (((w.feed (prologueAnsi v)).feed (csiNum 0 0x6D)).feed cleanAnsi).u8need = 0 ∧
      (((w.feed (prologueAnsi v)).feed (csiNum 0 0x6D)).feed cleanAnsi).altGrid = none := by
  simp only [prologueAnsi, lead_eq, feed_append]
  obtain ⟨g1, u1⟩ := st_grounds w
  generalize w.feed (escSeq 0x5C) = w1 at g1 u1 ⊢
  obtain ⟨g2, u2, -⟩ :=
    stays_modeSet 69 false (by omega) (by omega) (by omega) (by omega) (by omega) w1 g1 u1
  generalize w1.feed (modeSet 69 false) = w2 at g2 u2 ⊢
  have e3 := modeSet_feed_eq 1049 false (by decide) (by decide) g2 u2
  have a3 : (w2.feed (modeSet 1049 false)).altGrid = none := by
    rw [e3]
    show w2.toMain.altGrid = none
    unfold Vt.toMain
    split
    · assumption
    · rfl
  have g3 : (w2.feed (modeSet 1049 false)).pstate = .ground := by rw [e3]
  have u3 : (w2.feed (modeSet 1049 false)).u8need = 0 := by
    rw [e3]; exact (un_setMode _ _ _ _).trans u2
  generalize w2.feed (modeSet 1049 false) = w3 at g3 u3 a3 ⊢
  have hrest :
    Stays
      (Write.unlink.bytes ++ Keys.reset.bytes ++ Keys.pop.bytes ++ csiNum 4 0x6C ++
        modeSet 6 false ++
        modeSet 7 true ++
        csiNum2 1 v.rows 0x72 ++
        escCharset 0x28 0x42 ++
        escCharset 0x29 0x42 ++
        [0x0F] ++
        csiNum 0 0x6D ++
        cleanAnsi) := by
    refine Fixes.append ?_ stays_cleanAnsi
    refine Fixes.append ?_ stays_sgr0
    refine Fixes.append ?_ stays_shiftIn
    refine Fixes.append ?_ (stays_escCharset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))
    refine Fixes.append ?_ (stays_escCharset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))
    refine
      Fixes.append ?_ (fixes_csiNum2 psBlind_stash 1 v.rows 0x72 (by decide) (by decide) stash_stbm)
    refine
      Fixes.append ?_ (stays_modeSet 7 true (by omega) (by omega) (by omega) (by omega) (by omega))
    refine
      Fixes.append ?_ (stays_modeSet 6 false (by omega) (by omega) (by omega) (by omega) (by omega))
    refine Fixes.append ?_ (stays_irm false)
    exact
      Fixes.append
        (Fixes.append (fixes_unlink psBlind_stash)
          (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3E) (final := 0x6D) (by decide)
            (by decide) [4] (by decide) (by decide)))
        (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75) (by decide) (by decide)
          [99] (by decide) (by decide))
  obtain ⟨r1, r2, r3⟩ := hrest w3 g3 u3
  simp only [feed_append, stash, Prod.mk.injEq] at r1 r2 r3
  exact ⟨r1, r2, r3.1.trans a3⟩

/-- **The slots, restored into any receiver**: through the final `CUP` the restore leaves it on the
screen the session shows, with each slot of the session that saves origin mode on saved with it
on, the DECSC slot of the screen shown and the other screen's. -/
theorem restore_slots_any (v w : Vt) :
    (w.feed (restoreBody v ++ cursorAnsi v)).altGrid.isSome = v.altGrid.isSome ∧
      (v.saved.origin = true → (w.feed (restoreBody v ++ cursorAnsi v)).saved.origin = true) ∧
      ((Vt.otherOf v.altGrid v.altSaved).origin = true →
        (Vt.otherOf (w.feed (restoreBody v ++ cursorAnsi v)).altGrid
              (w.feed (restoreBody v ++ cursorAnsi v)).altSaved).origin =
          true) := by
  simp only [restoreBody, feed_append]
  obtain ⟨a1, a2, a3⟩ := prologue_main v w
  generalize ((w.feed (prologueAnsi v)).feed (csiNum 0 0x6D)).feed cleanAnsi = X at a1 a2 a3 ⊢
  obtain ⟨b1, b2, b3, b4⟩ := screens_origin v a3 a1 a2
  generalize X.feed (screensAnsi v) = Y at b1 b2 b3 b4 ⊢
  obtain ⟨Z, hZ, c1, c2, c3, -, c5, c6⟩ := slotAnsi_origin v.cols v.grid v.saved b1 b2
  rw [show Y.feed (savedAnsi v) = Z from hZ]
  obtain ⟨-, -, ht⟩ :=
    Fixes.append
      (Fixes.append
        (Fixes.append
          (Fixes.append
            (Fixes.append (Fixes.append (stays_regionAnsi v) (stays_tabsAnsi v))
              (stays_titleAnsi v))
            (stays_modesAnsi v))
          (stays_charsetAnsi v))
        (stays_penSgr v.pen))
      (stays_cursorAnsi v) Z c1 c2
  simp only [feed_append, stash, Prod.mk.injEq] at ht
  rw [ht.1, ht.2.1, ht.2.2.2, c3, c5]
  exact ⟨b3, c6, b4⟩

/-- A slot that keeps a row outside the region saves origin mode. -/
theorem origin_of_anchors {top bot y : Nat} {s : Saved} (h : Vt.anchors top bot y s = true) :
    s.origin = true := by
  unfold Vt.anchors at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- The slot that brings back a cursor outside the region, on a receiver whose slots save origin
mode on where the session's do, saves origin mode as the session has it. -/
theorem anchorFrom_origin {v u : Vt} (ho : outsideRegion v = true)
    (hs : v.saved.origin = true → u.saved.origin = true)
    (hk :
      (Vt.otherOf v.altGrid v.altSaved).origin = true →
        (Vt.otherOf u.altGrid u.altSaved).origin = true) :
    (anchorFrom v u).origin = v.modes.origin := by
  unfold outsideRegion at ho
  simp only [Bool.and_eq_true, Bool.or_eq_true] at ho
  rw [ho.1]
  unfold anchorFrom
  by_cases ha : Vt.anchors v.top v.bot v.cursor.y v.saved = true
  · rw [ite_eq_left ha]
    exact hs (origin_of_anchors ha)
  · rw [ite_eq_right ha]
    rcases ho.2 with h | h
    · exact absurd h ha
    · exact hk (origin_of_anchors h)

/-- **The modes, restored.** For any receiver, `restore` leaves the session's modes, but the mouse
at the protocol `modesAnsi` keeps (`keptMouse`) and the synchronized update the receiver had
through the final `CUP`. -/
theorem restore_modes_any (v w : Vt) :
    (w.feed (restore v)).modes =
      { v.modes with
        mouse := keptMouse v.modes.mouse,
        synchronized := (w.feed (restoreBody v ++ cursorAnsi v)).modes.synchronized } := by
  unfold restore
  rw [feed_append w (restoreBody v ++ cursorAnsi v) (cursorPendingAnsi v)]
  obtain ⟨s1, s2, s3⟩ := restore_slots_any v w
  exact
    modes_cursorPendingAnsi v _ (restore_placed_grounds v w)
      (by
        rw [feed_append]; exact u8_zero_after_cursorAnsi v _)
      (restore_modes_placed v w) rfl rfl fun ho => ⟨s1, anchorFrom_origin ho s2 s3⟩

/-- `v` with its cursor's hold and wait dropped where it is held on a row that ends joining
(`endsJoining`), and the stashed main screen's cursor as `unjoined` leaves it: what a repaint
restores of the two. -/
def unjoin (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        pending := v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols,
        armed :=
          v.cursor.armed &&
            !(v.cursor.pending && endsJoining (v.grid.getD v.cursor.y #[]) v.cols) },
    altGrid := v.altGrid.map fun p => (p.1, unjoined v.cols p.1 p.2) }

/-- The cursor a repaint restores: the session's, held and waiting only where its row does not end
joining (`unjoin`). -/
theorem unjoin_cursor (v : Vt) :
    (unjoin v).cursor =
      { v.cursor with
        pending := v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols,
        armed :=
          v.cursor.armed &&
            !(v.cursor.pending && endsJoining (v.grid.getD v.cursor.y #[]) v.cols) } := rfl

/-- A cursor held on a row that does not end joining is restored as it is (`unjoin`). -/
theorem unjoin_cursor_held (v : Vt)
    (h : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = true) :
    (unjoin v).cursor = v.cursor := by
  rw [unjoin_cursor]
  revert h
  generalize endsJoining (v.grid.getD v.cursor.y #[]) v.cols = J
  cases v.cursor with
  | mk x y p a => cases p <;> cases J <;> simp

/-- A cursor not held, or held on a row that ends joining, is restored without its hold and its
wait (`unjoin`), when its wait comes only with its hold. -/
theorem unjoin_cursor_dropped (v : Vt) (ha : v.cursor.armed = true → v.cursor.pending = true)
    (h : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = false) :
    (unjoin v).cursor =
      { v.cursor with
        pending := false, armed := false } := by
  rw [unjoin_cursor]
  revert h ha
  generalize endsJoining (v.grid.getD v.cursor.y #[]) v.cols = J
  cases v.cursor with
  | mk x y p a => cases p <;> cases a <;> cases J <;> simp

/-- The stash a repaint restores: the session's stashed main screen, its cursor as `unjoined`
leaves it (`unjoin`). -/
theorem unjoin_altGrid (v : Vt) :
    (unjoin v).altGrid = v.altGrid.map fun p => (p.1, unjoined v.cols p.1 p.2) := rfl

/-- A terminal whose cursor, and whose stashed main screen's cursor, wait only on rows that do not
end joining (`endsJoining`) is what a repaint restores of the two (`unjoin`). -/
theorem unjoin_self {v : Vt}
    (hc : (v.cursor.pending && endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = false)
    (hs :
      ∀ g s,
        v.altGrid = some (g, s) →
          (s.cur.pending && endsJoining (g.getD s.cur.y #[]) v.cols) = false) :
    unjoin v = v := by
  have hcur :
    ({ v.cursor with
          pending := v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols,
          armed :=
            v.cursor.armed &&
              !(v.cursor.pending && endsJoining (v.grid.getD v.cursor.y #[]) v.cols) } :
        Cursor) =
      v.cursor := by
    revert hc
    generalize endsJoining (v.grid.getD v.cursor.y #[]) v.cols = J
    cases v.cursor with
    | mk x y p a => cases p <;> cases J <;> simp
  have halt : (v.altGrid.map fun p => (p.1, unjoined v.cols p.1 p.2)) = v.altGrid := by
    cases ha : v.altGrid with
    | none => rfl
    | some p =>
      obtain ⟨g, s⟩ := p
      have h := hs g s ha
      show some (g, unjoined v.cols g s) = some (g, s)
      unfold unjoined
      rw [ite_eq_right
          (by
            rw [h]; decide)]
  unfold unjoin
  rw [hcur, halt]

/-- A cursor without its hold and its wait where it is held on a row that ends joining
(`unjoined`) is the cursor so made, and the slot is otherwise unchanged. -/
theorem unjoined_eq (cols : Nat) (grid : Array Row) (s : Saved) :
    unjoined cols grid s =
      { s with
        cur :=
          { s.cur with
            pending := s.cur.pending && !endsJoining (grid.getD s.cur.y #[]) cols,
            armed :=
              s.cur.armed && !(s.cur.pending && endsJoining (grid.getD s.cur.y #[]) cols) } } := by
  unfold unjoined
  split
  · rename_i h
    have h' := h
    simp only [Bool.and_eq_true] at h'
    simp only [h'.1, h'.2, Bool.not_true, Bool.and_false, Bool.and_true]
  · rename_i h
    have hn : (s.cur.pending && endsJoining (grid.getD s.cur.y #[]) cols) = false :=
      Bool.eq_false_iff.mpr h
    have hb : (s.cur.pending && !endsJoining (grid.getD s.cur.y #[]) cols) = s.cur.pending := by
      cases hp : s.cur.pending
      · rfl
      · cases he : endsJoining (grid.getD s.cur.y #[]) cols
        · rfl
        · rw [hp, he] at h
          exact absurd rfl h
    rw [hb, hn, Bool.not_false, Bool.and_true]

/-- The slot a cursor outside the region comes back from keeps the row of the session's
(`anchorSlot`), on a receiver with the session's DECSC slot, the stash a repaint restores
(`unjoin`) and the kept alternate screen's slot. -/
theorem anchorFrom_cur_y {v c : Vt} (halt : c.altGrid = (unjoin v).altGrid) (hs : c.saved = v.saved)
    (hks : c.altSaved = v.altSaved) : (anchorFrom v c).cur.y = (anchorSlot v).cur.y := by
  unfold anchorFrom anchorSlot
  split
  · rw [hs]
  · rw [halt, hks, unjoin_altGrid]
    cases hv : v.altGrid with
    | none => rfl
    | some p =>
      obtain ⟨g, s⟩ := p
      show (unjoined v.cols g s).cur.y = s.cur.y
      rw [unjoined_eq]

/-- **The paint leaves the session's stash and kept screen**: on the main screen no stash, and
the session's kept alternate screen with its slot, painted and saved between `?47h` and `?47l`;
on the alternate screen the main screen with its cursor as `unjoined` leaves it, its pen and
origin mode, parked and switched with `?1049h`, which keeps nothing, as the session keeps nothing
there. -/
theorem screens_stash (v w : Vt) (hgood : Good w) (hren : Renderable w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0) (hgv : Good v)
    (hvren : Renderable v) :
    (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).altGrid =
        (unjoin v).altGrid ∧
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).altKept = v.altKept ∧
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).altSaved =
        v.altSaved := by
  have hpos : 0 < v.cols := by
    rw [← hcols]; exact hgood.colsPos
  obtain ⟨e1, e2, -, -, e5, -, e7, -, -, -, -, -, -, -, -, est⟩ :=
    paint_entry v w hgood hren hcols hrows hua hun
  match halt : v.altGrid with
  | none =>
    have hs := (smap_screensAnsi v _ e5).2
    rw [est, stScreens_canonical, halt] at hs
    have hns :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).altGrid.isSome =
        false := by
      have h := congrArg Sticky.alt hs
      rw [stick_alt, ← feed_append] at h
      exact h
    obtain ⟨hksz, hkok⟩ := hvren.kept halt
    obtain ⟨f1, f2, -, -, f5, f6, f7, f8, f9, f10, -, -, -, -, f15, f16⟩ :=
      scrollback_entry (u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)) (v := v)
        (Good.feed _ hgood) (renderable_feed hren _) e1 e2 e5 e7 est
    have hgz :=
      Good.feed (scrollbackAnsi v) (Good.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) hgood)
    have hrz :=
      renderable_feed (renderable_feed hren (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi))
        (scrollbackAnsi v)
    obtain ⟨-, -, -, -, k5, k6, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      kept_entry hgz hrz f1 f2 f5 f6 f7 f8 f9 f10 f15 f16 hpos hkok hksz
    obtain ⟨hk1, hk2⟩ := kept_slot hgv hgz hrz f1 f2 f5 f6 f7 f8 f9 f10 f15 f16 hpos hkok hksz
    have hst := (stays_gridAnsi v.grid _ k5 k6).2.2
    simp only [stash, Prod.mk.injEq] at hst
    have hpeel :
      w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v) =
        (((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)).feed
              (keptAnsi v)).feed
          (gridAnsi v.grid) := by
      rw [show screensAnsi v = scrollbackAnsi v ++ (keptAnsi v ++ gridAnsi v.grid) from by
          unfold screensAnsi; rw [halt]]
      simp only [feed_append]
    refine
      ⟨(Option.not_isSome_iff_eq_none.mp
              (by
                rw [hns]; simp)).trans
          (by
            rw [unjoin_altGrid, halt]; rfl),
        ?_, ?_⟩
    · rw [hpeel]; exact hst.2.2.1.trans hk1
    · rw [hpeel]; exact hst.2.2.2.trans hk2
  | some (mainGrid, ms) =>
    obtain ⟨hmsz, hmok⟩ := hvren.alt mainGrid ms halt
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, falt, fst⟩ :=
      scrollback_entry (u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)) (v := v)
        (Good.feed _ hgood) (renderable_feed hren _) e1 e2 e5 e7 est
    have sso :
      (((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)).feed
            (gridAnsi mainGrid)).shiftOut =
        false := by
      have hst :
        stick
            (((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)).feed
              (gridAnsi mainGrid)) =
          stick ((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)) :=
        (smap_id_gridAnsi mainGrid _ f5).2
      exact congrArg Sticky.so (hst.trans fst)
    have hgz :
      Good ((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)) :=
      Good.feed _ (Good.feed _ hgood)
    obtain ⟨sc, sr, st, sbt, salt, sg, sn, sa, sins, swrap, sorg, s0, s1, sgrid, -⟩ :=
      alt_pre_park (z :=
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)) (mg :=
        mainGrid) (cols := v.cols) (rows := v.rows) f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
        falt hgz hpos hmok hmsz
    have hgs := Good.feed (gridAnsi mainGrid) hgz
    have hrs :=
      renderable_feed
        (renderable_feed (renderable_feed hren (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi))
          (scrollbackAnsi v))
        (gridAnsi mainGrid)
    generalize hs :
      ((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)).feed
        (gridAnsi mainGrid) =
      s at sc sr st sbt salt sg sn sa sins swrap sorg s0 s1 sgrid hgs hrs sso
    obtain ⟨hmx, hmy⟩ := hgv.altCur mainGrid ms halt
    have hUx : (unjoined v.cols mainGrid ms).cur.x = ms.cur.x := by rw [unjoined_eq]
    have hUy : (unjoined v.cols mainGrid ms).cur.y = ms.cur.y := by rw [unjoined_eq]
    have hUpen : (unjoined v.cols mainGrid ms).pen = ms.pen := by rw [unjoined_eq]
    have hUo : (unjoined v.cols mainGrid ms).origin = ms.origin := by rw [unjoined_eq]
    have hUp : (unjoined v.cols mainGrid ms).cur.pending = true → ms.cur.pending = true := by
      rw [unjoined_eq]
      intro h
      simp only [Bool.and_eq_true] at h
      exact h.1
    have hUs :
      (⟨(unjoined v.cols mainGrid ms).cur, ms.pen, ms.origin, ms.g0Line, ms.g1Line, ms.shiftOut⟩ :
          Saved) =
        unjoined v.cols mainGrid ms := by
      rw [unjoined_eq]
    have hUa :
      (unjoined v.cols mainGrid ms).cur.armed = true →
        (unjoined v.cols mainGrid ms).cur.pending = true := by
      rw [unjoined_eq]
      have hms := hgv.altArmHeld mainGrid ms halt
      revert hms
      cases ms.cur.armed <;> cases ms.cur.pending <;>
        cases endsJoining (mainGrid.getD ms.cur.y #[]) v.cols <;>
        simp
    have hUj := unjoined_rearms v.cols mainGrid ms
    generalize hU : unjoined v.cols mainGrid ms = U at hUx hUy hUpen hUo hUp hUs hUj hUa
    obtain ⟨es, se, hpark⟩ :
      ∃ es se : Array End,
        s.feed (parkAnsi v.cols mainGrid U) =
          { s with
            cursor := U.cur, pen := U.pen,
            modes := if U.origin then { s.modes with origin := true } else s.modes, last := none,
            ends := es, sb := { s.sb with ends := se } } :=
      by
      rw [← sc, ← sgrid]
      exact
        parkAnsi_eq s U hgs hrs s0 s1 sins swrap st (by rw [sbt, sr]) sg sn sa (by omega) (by omega)
          (fun h => by
            have := hgv.altPendX mainGrid ms halt (hUp h)
            omega)
          hUa
          (fun h => by
            rw [sgrid, sc]; exact hUj h)
    obtain ⟨hsw, hzk, hzks, hzp, hzn⟩ :=
      charsetsSwitch_stash ms (X := s.feed (parkAnsi v.cols mainGrid U))
        (by
          rw [hpark]; exact salt)
        (by
          rw [hpark]; exact sg)
        (by
          rw [hpark]; exact sn)
        (by
          rw [hpark]; exact s0)
        (by
          rw [hpark]; exact s1)
        (by
          rw [hpark]; exact sso)
    have hor :
      (if U.origin then { s.modes with origin := true } else s.modes).origin = U.origin := by
      cases U.origin
      · exact sorg
      · rfl
    have hz :
      ((s.feed (parkAnsi v.cols mainGrid U)).feed
            (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes))).altGrid =
        some (mainGrid, U) := by
      rw [hsw, hpark]
      show
        some
            (s.grid,
              (⟨U.cur, U.pen,
                  (if U.origin then { s.modes with origin := true } else s.modes).origin, ms.g0Line,
                  ms.g1Line, ms.shiftOut⟩ :
                Saved)) =
          some (mainGrid, U)
      rw [sgrid, hor, hUpen, hUo, hUs]
    generalize hzv :
      (s.feed (parkAnsi v.cols mainGrid U)).feed
        (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes)) =
      z at hz hzp hzn hzk hzks
    have hzg : z.pstate = .ground ∧ z.u8need = 0 := ⟨hzp, hzn⟩
    have hk :=
      (Stays.streamPred.append
          (Stays.streamPred.originOffAnsi
            (stays_modeSet 6 false (by omega) (by omega) (by omega) (by omega) (by omega)) ms)
          (stays_gridAnsi v.grid))
        z hzg.1 hzg.2
    have hpeel :
      w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v) =
        z.feed (originOffAnsi ms ++ gridAnsi v.grid) := by
      rw [show
          screensAnsi v =
            scrollbackAnsi v ++ gridAnsi mainGrid ++ parkAnsi v.cols mainGrid U ++
              charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes) ++
              (originOffAnsi ms ++ gridAnsi v.grid)
          from by
          unfold screensAnsi; rw [halt, ← hU]; simp only [List.append_assoc],
        ← hzv, ← hs]
      simp only [feed_append]
    have hst := hk.2.2
    simp only [stash, Prod.mk.injEq] at hst
    rw [hpeel]
    exact
      ⟨hst.1.trans
          (hz.trans
            (by
              rw [unjoin_altGrid, halt, ← hU]; rfl)),
        hst.2.2.1.trans (hzk.trans (hvren.keptEmpty mainGrid ms halt).symm),
        hst.2.2.2.trans (hzks.trans (hgv.keptBlank mainGrid ms halt).symm)⟩

/-- Under origin mode the cursor of a good state that no slot keeps outside the region
(`outsideRegion`) is inside it. -/
theorem inside_of_not_outside {v : Vt} (hgv : Good v) (ho : v.modes.origin = true)
    (hout : outsideRegion v = false) : v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot := by
  simp only [outsideRegion, ho, Bool.true_and, Bool.or_eq_false_iff] at hout
  have h := hgv.originIn ho
  simp only [Vt.originRow, hout.1, hout.2, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **The tail through the final address keeps the stash and installs the session's DECSC slot**,
on a receiver in the state the paint leaves (`savedAnsi_eq`, `Stays`). -/
theorem tail_stash (v u : Vt) (hgv : Good v) (hg : Good u) (hr : Renderable u)
    (hcols : u.cols = v.cols) (hrows : u.rows = v.rows) (hgrid : u.grid = v.grid) (ht : u.top = 0)
    (hb : u.bot = v.rows - 1) (h0 : u.g0Line = false) (h1 : u.g1Line = false)
    (hso : u.shiftOut = false) (hins : u.modes.insert = false) (hwrap : u.modes.wrap = true)
    (ho : u.modes.origin = false) (hp : u.pstate = .ground) (hn : u.u8need = 0) (ha : u.u8acc = 0) :
    stash
        (u.feed
          (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++
            charsetAnsi v ++
            penSgr v.pen ++
            cursorAnsi v)) =
      (u.altGrid, v.saved, u.altKept, u.altSaved) := by
  obtain ⟨_, _, _, _, _, hsa⟩ :=
    savedAnsi_eq v u hgv hg hr hcols hrows hgrid h0 h1 hso hins hwrap ho ht
      (hb.trans (by rw [hrows])) hp hn ha
  have he :=
    ((((((stays_regionAnsi v).append (stays_tabsAnsi v)).append (stays_titleAnsi v)).append
                  (stays_modesAnsi v)).append
              (stays_charsetAnsi v)).append
          (stays_penSgr v.pen)).append
      (stays_cursorAnsi v) (u.feed (savedAnsi v))
      (by
        rw [hsa]; exact hp)
      (by
        rw [hsa]; exact hn)
  have hsplit :
    u.feed
        (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v) =
      (u.feed (savedAnsi v)).feed
        (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v) := by
    simp only [feed_append]
  rw [hsplit, he.2.2, hsa]
  rfl

/-- **The tail establishes the rest exactly.** On a receiver in the state the paint leaves —
the session's grid, its stash as a repaint restores it (`unjoin`), the whole screen as the region,
ASCII charsets with no shift, replacement and origin mode off, the decoder quiet — the tail
installs the session's cursor with its deferred wrap where its row does not end joining
(`unjoin`), its region, its DECSC slot and its charsets, keeps the stash, and, ending in a
sequence, leaves no character for REP. -/
theorem tail_shows (v u : Vt) (hgv : Good v) (hvren : Renderable v) (hg : Good u)
    (hr : Renderable u) (hcols : u.cols = v.cols) (hrows : u.rows = v.rows)
    (hgrid : u.grid = v.grid) (ht : u.top = 0) (hb : u.bot = v.rows - 1) (h0 : u.g0Line = false)
    (h1 : u.g1Line = false) (hso : u.shiftOut = false) (hins : u.modes.insert = false)
    (hwrap : u.modes.wrap = true) (ho : u.modes.origin = false) (hp : u.pstate = .ground)
    (hn : u.u8need = 0) (ha : u.u8acc = 0) (halt : u.altGrid = (unjoin v).altGrid)
    (hkept : u.altKept = v.altKept) (hks : u.altSaved = v.altSaved) :
    let d :=
      u.feed
        (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v ++
          cursorPendingAnsi v)
    d.cursor = (unjoin v).cursor ∧
      d.top = v.top ∧
      d.bot = v.bot ∧
      d.altGrid = (unjoin v).altGrid ∧
      d.saved = v.saved ∧
      d.altKept = v.altKept ∧
      d.altSaved = v.altSaved ∧
      d.g0Line = v.g0Line ∧ d.g1Line = v.g1Line ∧ d.shiftOut = v.shiftOut ∧ d.last = none := by
  intro d
  have hrowsLe : v.rows ≤ 1000 := hrows ▸ hg.rowsLe
  have hcolsLe : v.cols ≤ 1000 := hcols ▸ hg.colsLe
  have hreg : (v.top = 0 ∧ v.bot = v.rows - 1) ∨ (v.top < v.bot ∧ v.bot < v.rows) := by
    rcases hgv.region with h | h
    · exact Or.inr ⟨h, hgv.botLt⟩
    · exact
        Or.inl
          ⟨by
            have := hgv.topLe; have := hgv.botLt; omega, by
            have := hgv.botLt; omega⟩
  have hst :
    stick
        (u.feed
          (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++
            charsetAnsi v ++
            penSgr v.pen ++
            cursorAnsi v)) =
      ⟨v.rows, v.top, v.bot, v.g0Line, v.g1Line, v.shiftOut, v.altGrid.isSome⟩ := by
    have htc : v.top + 1 < 65535 := by rcases hreg with h | h <;> omega
    have hbc : v.bot + 1 < 65535 := by rcases hreg with h | h <;> omega
    have hmid := ((smap_id_tabsAnsi v).append (smap_id_titleAnsi v)).append (smap_id_modesAnsi v)
    have hm :=
      (((smap_savedAnsi v).comp (smap_regionAnsi v htc hbc)).comp hmid).congr (fun _ => rfl)
    have hs :=
      (hm.comp (smap_charsetAnsi v)).comp ((smap_id_penSgr v.pen).append (smap_id_cursorAnsi v))
    have he := (hs u hp).2
    simp only [List.append_assoc, id_eq] at he
    simp only [List.append_assoc]
    rw [he, stAscii_of (s := stick u) (by exact h0) (by exact h1) (by exact hso)]
    have hrg :
      (if v.top == 0 && v.bot == v.rows - 1 then id
          else fun s => stStbm v.top (min (v.bot + 1) s.rows - 1) s)
          (stick u) =
        { stick u with
          top := v.top, bot := v.bot } := by
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        show
          stick u =
            { stick u with
              top := v.top, bot := v.bot }
        unfold stick
        rw [ht, hb, h.1, h.2]
      · rename_i h
        have hh : v.top < v.bot ∧ v.bot < (stick u).rows := by
          rcases hreg with heq | hh
          · exact False.elim (h (by simp [heq.1, heq.2]))
          · exact
              ⟨hh.1, by
                rw [stick_rows, hrows]; exact hh.2⟩
        show stStbm v.top (min (v.bot + 1) (stick u).rows - 1) (stick u) = _
        rw [show min (v.bot + 1) (stick u).rows - 1 = v.bot from by omega, stStbm_of hh.1 hh.2]
    rw [hrg]
    have hsu : stick u = ⟨v.rows, 0, v.rows - 1, false, false, false, v.altGrid.isSome⟩ := by
      show (⟨u.rows, u.top, u.bot, u.g0Line, u.g1Line, u.shiftOut, u.altGrid.isSome⟩ : Sticky) = _
      rw [hrows, ht, hb, h0, h1, hso, halt, unjoin_altGrid, Option.isSome_map]
    rw [hsu]
    cases v.shiftOut <;> rfl
  obtain ⟨c1, p1, l1, e1, se1, hsa⟩ :=
    savedAnsi_eq v u hgv hg hr hcols hrows hgrid h0 h1 hso hins hwrap ho ht
      (hb.trans (by rw [hrows])) hp hn ha
  have hdeq :
    d =
      (((u.feed (savedAnsi v)).feed
                (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
                  penSgr v.pen)).feed
            (cursorAnsi v)).feed
        (cursorPendingAnsi v) := by
    simp only [d, feed_append]
  have hst' :
    stick
        (((u.feed (savedAnsi v)).feed
              (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
                penSgr v.pen)).feed
          (cursorAnsi v)) =
      ⟨v.rows, v.top, v.bot, v.g0Line, v.g1Line, v.shiftOut, v.altGrid.isSome⟩ := by
    simpa only [feed_append] using hst
  have hgood :
    Good
      ((u.feed (savedAnsi v)).feed
        (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen)) :=
    Good.feed _ (Good.feed _ hg)
  have hren :
    Renderable
      ((u.feed (savedAnsi v)).feed
        (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen)) :=
    renderable_feed (renderable_feed hr _) _
  have hdims :
    dims
        ((u.feed (savedAnsi v)).feed
          (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
            penSgr v.pen)) =
      dims u := by
    rw [dims_feed _ (Good.feed _ hg), dims_feed _ hg]
  have hua :
    U8Ok
      ((u.feed (savedAnsi v)).feed
        (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen)) :=
    u8Ok_feed _ (u8Ok_feed _ fun _ => ha)
  generalize hav : u.feed (savedAnsi v) = a at hsa hdeq hst' hgood hren hdims hua
  have ap : a.pstate = .ground := by
    rw [hsa]; exact hp
  have an : a.u8need = 0 := by
    rw [hsa]; exact hn
  have hk :=
    (((((stays_regionAnsi v).append (stays_tabsAnsi v)).append (stays_titleAnsi v)).append
              (stays_modesAnsi v)).append
          (stays_charsetAnsi v)).append
      (stays_penSgr v.pen) a ap an
  have hkg :=
    (((((keeps_regionAnsi v).append (keeps_tabsAnsi v)).append (keeps_titleAnsi v)).append
              (keeps_modesAnsi v)).append
          (keeps_charsetAnsi v)).append
      (keeps_penSgr v.pen) a ap an
  have bo :
    (a.feed
          (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
            penSgr v.pen)).modes.origin =
      v.modes.origin := by
    have h3 := ((stays_regionAnsi v).append (stays_tabsAnsi v)).append (stays_titleAnsi v) a ap an
    have hor := modesAnsi_origin v (a.feed (regionAnsi v ++ tabsAnsi v ++ titleAnsi v)) h3.1 h3.2.1
    have h4 := stays_modesAnsi v (a.feed (regionAnsi v ++ tabsAnsi v ++ titleAnsi v)) h3.1 h3.2.1
    have he :=
      (mmap_id_append (mmap_id_charsetAnsi v) (mmap_id_penSgr v.pen)
          ((a.feed (regionAnsi v ++ tabsAnsi v ++ titleAnsi v)).feed (modesAnsi v)) h4.1 h4.2.1).2.2
    simp only [id_eq] at he
    rw [show
        a.feed
            (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
              penSgr v.pen) =
          ((a.feed (regionAnsi v ++ tabsAnsi v ++ titleAnsi v)).feed (modesAnsi v)).feed
            (charsetAnsi v ++ penSgr v.pen)
        from by simp only [feed_append],
      he, hor]
  generalize hbv :
    a.feed
      (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++ penSgr v.pen) =
    b at hk hkg bo hdeq hst' hgood hren hdims hua
  obtain ⟨bp, bn, bstash⟩ := hk
  have bgrid : b.grid = v.grid := by
    have h := hkg.2.2
    dsimp only at h
    rw [h, hsa]
    exact hgrid
  have bcols : b.cols = v.cols := by rw [← dims_fst, hdims, dims_fst, hcols]
  have brows : b.rows = v.rows := by rw [← dims_snd, hdims, dims_snd, hrows]
  obtain ⟨cc, hcc⟩ :
    ∃ cc,
      b.feed (cursorAnsi v) =
        { b with
          cursor := cc, last := none } :=
    by
    unfold cursorAnsi; split <;> exact cup_frame _ _ bp bn
  rw [hcc] at hst' hdeq
  have hbt : b.top = v.top := congrArg Sticky.top hst'
  have hbb : b.bot = v.bot := congrArg Sticky.bot hst'
  have hb0 : b.g0Line = v.g0Line := congrArg Sticky.g0 hst'
  have hb1 : b.g1Line = v.g1Line := congrArg Sticky.g1 hst'
  have hbso : b.shiftOut = v.shiftOut := congrArg Sticky.so hst'
  have hstash : stash b = ((unjoin v).altGrid, v.saved, v.altKept, v.altSaved) := by
    have : stash b = stash a := bstash
    rw [this, hsa]
    show (u.altGrid, v.saved, u.altKept, u.altSaved) = _
    rw [halt, hkept, hks]
  simp only [stash, Prod.mk.injEq] at hstash
  obtain ⟨balt, bsaved, bkept, bks⟩ := hstash
  have cgood :
    Good
      { b with
        cursor := cc, last := none } :=
    hcc ▸ Good.feed _ hgood
  have cren :
    Renderable
      { b with
        cursor := cc, last := none } :=
    renderable_congr hren rfl rfl rfl rfl rfl
  by_cases hout : outsideRegion v = true
  · have hsome :
      ¬(Vt.anchors v.top v.bot v.cursor.y v.saved || b.altGrid.isNone) = true →
        ∃ g s, v.altGrid = some (g, s) := by
      intro h
      cases hv : v.altGrid with
      | none =>
        refine absurd ?_ h
        simp [balt, unjoin_altGrid, hv]
      | some p => exact ⟨p.1, p.2, rfl⟩
    rw [hdeq, cursorPendingAnsi_of_outside hout]
    obtain ⟨m, es, se, he⟩ :=
      outsideAnsi_feed_eq v
        { b with
          cursor := cc, last := none }
        hgv cgood cren bcols brows bgrid hbt hbb
        (by
          show b.altGrid.isSome = _
          rw [balt, unjoin_altGrid, Option.isSome_map])
        (anchorFrom_cur_y balt bsaved bks) hout bp bn (hua bn)
    rw [he]
    refine ⟨?_, hbt, hbb, balt, bsaved, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · dsimp only
      by_cases hre : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = true
      · have hpend : v.cursor.pending = true := by
          simp only [Bool.and_eq_true] at hre
          exact hre.1
        rw [ite_eq_left
            (And.intro hre
              (pendingColAnsi_ne_nil v.pen hvren.main hgv.curY hpend (hgv.pendX hpend))),
          unjoin_cursor_held v hre]
      · have hcf : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = false :=
          Bool.eq_false_of_ne_true hre
        rw [ite_eq_right (fun h : _ ∧ _ => hre h.1), unjoin_cursor_dropped v hgv.armHeld hcf]
    · dsimp only [anchored]
      split
      · exact bkept
      · rename_i h
        obtain ⟨g, s, hv⟩ := hsome h
        exact (hvren.keptEmpty g s hv).symm
    · dsimp only [anchored]
      split
      · exact bks
      · rename_i h
        obtain ⟨g, s, hv⟩ := hsome h
        exact (hgv.keptBlank g s hv).symm
  have hout' : outsideRegion v = false := Bool.eq_false_of_ne_true hout
  have hccv : cc = { x := v.cursor.x, y := v.cursor.y, pending := false } := by
    have hcx := hgv.curX
    have hcy := hgv.curY
    have h := hcc
    unfold cursorAnsi at h
    split at h
    · rename_i hor
      rw [cup_feed_eq _ _ (by omega) (by omega) (by omega) (by omega) bp bn] at h
      have hcur : (b.moveTo (v.cursor.x + 1 - 1) (v.cursor.y - v.top + 1 - 1)).cursor = cc :=
        congrArg VtRec.cursor h
      rw [← hcur]
      have := inside_of_not_outside hgv hor hout'
      simp only [Vt.moveTo, bo, hor, ↓reduceIte, hbt, hbb, bcols, Nat.add_sub_cancel]
      congr 1 <;> omega
    · rename_i hor
      rw [cup_feed_eq _ _ (by omega) (by omega) (by omega) (by omega) bp bn] at h
      have hcur : (b.moveTo (v.cursor.x + 1 - 1) (v.cursor.y + 1 - 1)).cursor = cc :=
        congrArg VtRec.cursor h
      rw [← hcur]
      simp only [Vt.moveTo, bo, hor, Bool.false_eq_true, ↓reduceIte, bcols, brows,
        Nat.add_sub_cancel, Nat.zero_add]
      congr 1 <;> omega
  subst hccv
  obtain ⟨pe, pse, hpd⟩ :=
    cursorPendingAnsi_feed_eq v
      { b with
        cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, last := none }
      cgood cren bcols bgrid
      (fun hon hy => pending_row_active v _ cgood brows bo (fun _ => ⟨hbt, hbb⟩) hon hy) bp bn
      (hua bn)
  rw [hdeq, hpd]
  by_cases hre : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = true
  · have hpend : v.cursor.pending = true := by
      simp only [Bool.and_eq_true] at hre
      exact hre.1
    have hcond :
      (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols &&
          (!v.modes.origin ||
            (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
              v.top ≤ v.cursor.y &&
              v.cursor.y ≤ v.bot))) =
        true := by
      rw [hre, Bool.true_and]
      cases hor : v.modes.origin
      · simp
      · obtain ⟨hy1, hy2⟩ := inside_of_not_outside hgv hor hout'
        have hcy := hgv.curY
        rcases hreg with h | h
        · simp [h]
          omega
        · simp [h, hy1, hy2]
    rw [ite_eq_left hcond,
      ite_eq_right (pendingAnsi_ne_nil _ _ hvren.main hgv.curY hpend (hgv.pendX hpend))]
    refine ⟨?_, hbt, hbb, balt, bsaved, bkept, bks, rfl, rfl, rfl, rfl⟩
    show v.cursor = (unjoin v).cursor
    exact (unjoin_cursor_held v hre).symm
  · have hcf : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = false :=
      Bool.eq_false_of_ne_true hre
    rw [ite_eq_right
        (by
          rw [hcf, Bool.false_and]; decide),
      outsideAnsi_nil hout', feed_nil]
    refine ⟨?_, hbt, hbb, balt, bsaved, bkept, bks, hb0, hb1, hbso, rfl⟩
    show ({ x := v.cursor.x, y := v.cursor.y, pending := false } : Cursor) = (unjoin v).cursor
    rw [unjoin_cursor_dropped v hgv.armHeld hcf]

/-- **A cursor outside the region comes back on its slot's row**: through the final address the
restore leaves a receiver of the session's size on the screen the session shows, with the slot
the DECRC restores keeping the row of the session's (`anchorSlot`). -/
theorem restore_lands (v w : Vt) (hgood : Good w) (hren : Renderable w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0) (hgv : Good v)
    (hvren : Renderable v) :
    outsideRegion v = true →
      Good v ∧
        (w.feed (restoreBody v ++ cursorAnsi v)).altGrid.isSome = v.altGrid.isSome ∧
        (anchorFrom v (w.feed (restoreBody v ++ cursorAnsi v))).cur.y = (anchorSlot v).cur.y := by
  intro _
  obtain ⟨ups, un, ugrid, uins, uwrap, -⟩ := screens_paint v w hgood hren hcols hrows hua hun hvren
  obtain ⟨uc, ur, ut, ub, u0, u1, uo⟩ := restore_paint_canonical v w hgood hren hcols hrows hua hun
  obtain ⟨ualt, -, uks⟩ := screens_stash v w hgood hren hcols hrows hua hun hgv hvren
  have uso :
    (Vt.feed w (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).shiftOut =
      false := by
    obtain ⟨-, -, -, -, ep, -, -, -, -, -, -, -, -, -, -, es⟩ :=
      paint_entry v w hgood hren hcols hrows hua hun
    have hs := (smap_screensAnsi v _ ep).2
    rw [es, stScreens_canonical] at hs
    have h := congrArg Sticky.so hs
    rw [stick_so, ← feed_append] at h
    exact h
  have ugood := Good.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v) hgood
  have uren := renderable_feed hren (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
  have uua :=
    u8Ok_feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v) (fun _ => hua) un
  have hst := tail_stash v _ hgv ugood uren uc ur ugrid ut ub u0 u1 uso uins uwrap uo ups un uua
  have hc :
    w.feed (restoreBody v ++ cursorAnsi v) =
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).feed
        (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v) := by
    simp only [restoreBody, feed_append]
  rw [hc]
  simp only [stash, Prod.mk.injEq] at hst
  obtain ⟨halt, hsaved, -, hks⟩ := hst
  exact
    ⟨hgv, by rw [halt, ualt, unjoin_altGrid, Option.isSome_map],
      anchorFrom_cur_y (halt.trans ualt) hsaved (hks.trans uks)⟩

/-! ### The grid and the history, restored into any client

The screens are painted by `screens_paint` (`Terminal.Proofs.Render.Grid`), the tail after them
leaves the grid and the ring the history stage built alone (`restore_grid_of_paint`,
`restore_sb_of_paint`), and a cursor outside the region comes back on its slot's row
(`restore_lands`). `hua`/`hun` are the decoder precondition, which the reachable forms discharge
from the stream's own first byte (`feed_restore_aborted`). -/

/-- **The grid, restored into any client — both screens.** The screens are painted by
`screens_paint`; the tail after them leaves the grid alone.

Every hypothesis here is one the claim genuinely needs: the paint's column bounds are derived
from `Good w`, the row count rides `Renderable v`, and the slot a cursor outside the region
comes back from rides `Good v`. Same signature as `restore_sb_of_stage`, and for the same
reason. -/
theorem restore_grid_any (v w : Vt) (hgood : Good w) (hren : Renderable w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0) (hgv : Good v)
    (hvren : Renderable v) : (w.feed (restore v)).grid = v.grid := by
  obtain ⟨hps, hn, hgrid, hins, hwrap, -⟩ := screens_paint v w hgood hren hcols hrows hua hun hvren
  exact
    restore_grid_of_paint v w hgood hren hcols hrows hua hun hps hn hgrid hins hwrap
      (restore_lands v w hgood hren hcols hrows hua hun hgv hvren)

/-- **The grid claim with every hypothesis discharged from reachability.** The receiver's
`Good`, `Renderable` and decoder invariants are not assumptions about a *cooperative* client —
they hold of every state a terminal can reach by being fed bytes, which is every client there
is (`good_of_liveReachable`, `renderable_of_liveReachable`, `u8Ok_of_liveReachable`,
`u8Ground_of_liveReachable`). What is
left in the statement is matching dimensions, on **both** screens, main and alt. The receiver's
`u8need` is not a hypothesis (`feed_restore_aborted`). -/
theorem restore_grid_reachable (v w : Vt) (hw : LiveReachableVt w) (hv : LiveReachableVt v)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) : (w.feed (restore v)).grid = v.grid := by
  rw [feed_restore_aborted v w (u8Ground_of_liveReachable hw)]
  exact
    restore_grid_any v _ (Good.abortUtf8 0x1B (good_of_liveReachable hw))
      (renderable_abortUtf8 (renderable_of_liveReachable hw) 0x1B)
      ((congrArg Prod.fst (dims_abortUtf8 w 0x1B)).trans hcols)
      ((congrArg Prod.snd (dims_abortUtf8 w 0x1B)).trans hrows)
      (ua_abortUtf8_esc (u8Ok_of_liveReachable hw)) (un_abortUtf8_esc w) (good_of_liveReachable hv)
      (renderable_of_liveReachable hv)

/-- **The ring `restore` leaves holds the rows the history stage built.** Everything after
`scrollbackAnsi` — one or two screen paints, the alt switch, the region, the ruler, the DECSC
slot, the title, the modes, the charsets, the pen and the final cursor address — leaves the
receiver's scrollback's rows exactly where the history stage left them. With `push_walk` this is
the whole of what `restore` does to the ring's rows: the walk says what goes in, and this says
nothing else moves them, nor counts a push or an erasure, so that `restore`'s counts are the
stage's.

`Renderable v` is the load-bearing hypothesis: its `.1` pins `v.grid.size = v.rows`, and a
target taller than the receiver keeps emitting separators past the last row, each of which
pushes — which is why `gridAnsi` gets no `Fixes` lemma. `hcols`/`hrows` are the same fact from
the other side: a receiver shorter than the target scrolls. The paint's column bound
(`0 < v.cols`) is **not** a hypothesis — it follows from `Good w`'s
`1 ≤ cols ≤ 1000` through `hcols`; the row bound `v.rows < 65535` is not stated anywhere in
the chain any more, since `prologue_sticky` derives it the same way. -/
theorem restore_sb_of_stage (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (hgv : Good v) (hvren : Renderable v) :
    (w.feed (restore v)).sb.Like
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb ∧
      counts (w.feed (restore v)) =
        counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) := by
  obtain ⟨hps, hn, hgrid, hins, hwrap, hsb, hcnt⟩ :=
    screens_paint v w hgood hren hcols hrows hua hun hvren
  exact
    restore_sb_of_paint v w hgood hren hcols hrows hua hun hps hn hsb hcnt hgrid hins hwrap
      (restore_lands v w hgood hren hcols hrows hua hun hgv hvren)

/-! ### The history claim, and the two branches the guarded `ED 3` forces -/

/-- **The history, restored into any client.** Feeding `restore v` to any `Good`/`Renderable`
receiver of the session's dimensions leaves its scrollback holding exactly the session's
replayed history — including a receiver that arrives with a history of its own, which the
`ED 3` discards rather than stacks onto.

`.toList`, not `.sb`, and that is deliberate rather than a weakening: the session's ring may
have wrapped (`start ≠ 0`) while the receiver's is built from index 0, so the two records differ
in *representation* and agree as *histories*. Comparing the records would be a false claim about
a true capability.

The target is `sbRows v` rather than `v.sb.toList` because the replay is width-fitted and
byte-budgeted; `restore_sb_exact` says when the two coincide, and `fitRow_id_of_rowOk` is why
the fit is the identity on the rows a live session actually stores. -/
theorem restore_sb_any (v w : Vt) (hgood : Good w) (hren : Renderable w) (hgv : Good v)
    (hvren : Renderable v) (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0)
    (hun : w.u8need = 0) (hne : (sbRows v).isEmpty = false) :
    (w.feed (restore v)).sb.toList = (sbRows v).toList := by
  rw [(restore_sb_of_stage v w hgood hren hcols hrows hua hun hgv hvren).1.toList]
  exact restore_sb_stage v w hgood hren hgv hcols hrows hua hun hne

/-- **The history, restored once.** Fed `restore v` between sequences, any `Good`/`Renderable`
receiver of the session's dimensions erases its history once, with the `ED 3`, and pushes each row
of the session's replayed history once, as the walk evicts it: nothing else in the stream counts
an erasure or a push. -/
theorem restore_counts_any (v w : Vt) (hgood : Good w) (hren : Renderable w) (hgv : Good v)
    (hvren : Renderable v) (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0)
    (hun : w.u8need = 0) (hg : w.pstate = .ground) (hne : (sbRows v).isEmpty = false) :
    counts (w.feed (restore v)) = (w.pushed + (sbRows v).size, w.taken, w.erased + 1) := by
  rw [(restore_sb_of_stage v w hgood hren hcols hrows hua hun hgv hvren).2]
  exact restore_counts_stage v w hgood hren hgv hcols hrows hua hun hg hne

/-- **The other branch, hypothesis-free in the receiver's parser state.** With no history to
replay there is no `ED 3`, so nothing from the establishing prefix onward touches the ring.
Stated against the post-prefix state rather than against `w` precisely so it needs no
`w.pstate = .ground`: the prefix itself is what grounds an arbitrary client, and a receiver
mid-sequence when the stream arrives has a *pending sequence* whose effect on the ring no
theorem here bounds. `restore_sb_keeps_of_empty` is the user-facing form, and it pays that
hypothesis openly. -/
theorem restore_sb_of_empty (v w : Vt) (hgood : Good w) (hren : Renderable w) (hgv : Good v)
    (hvren : Renderable v) (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0)
    (hun : w.u8need = 0) (hne : (sbRows v).isEmpty = true) :
    (w.feed (restore v)).sb.Like (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).sb := by
  refine (restore_sb_of_stage v w hgood hren hcols hrows hua hun hgv hvren).1.trans (.of_eq ?_)
  rw [show
      w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v) =
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)
      from by simp only [feed_append]]
  exact
    scrollback_sb_empty (paint_entry v w hgood hren hcols hrows hua hun).2.2.2.2.1
      (paint_entry v w hgood hren hcols hrows hua hun).2.2.2.2.2.1 hne

/-- **A session with no history leaves the client's own scrollback alone**: its rows, where they
are. The user-facing half of the `ED 3` guard: an unconditional erase would discard the history of
any window a session is attached in, including the common case of a session with nothing to put
there. This is what `restore` promises being two branches rather than one buys, and it is why the
guard is a user-facing decision and not an optimization.

`hg : w.pstate = .ground` is real here and is **not** discharged by reachability — a live client
can be mid-sequence. It buys the prefix's own invariance (`fixes_sb_paint_prefix`), which the
grid claim never needs because the grid is overwritten regardless. -/
theorem restore_sb_keeps_of_empty (v w : Vt) (hgood : Good w) (hren : Renderable w) (hgv : Good v)
    (hvren : Renderable v) (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0)
    (hun : w.u8need = 0) (hg : w.pstate = .ground) (hne : (sbRows v).isEmpty = true) :
    (w.feed (restore v)).sb.Like w.sb :=
  (restore_sb_of_empty v w hgood hren hgv hvren hcols hrows hua hun hne).trans
    (like_of_sbPlaced (fixes_sb_paint_prefix v w hg hun).2.2)

/-- **The history claim with the receiver's invariants discharged from reachability.** The
`restore_grid_reachable` shape: `Good`, `Renderable` and the decoder are not assumptions about a
*cooperative* client but facts about every state a terminal can reach by being fed bytes. A
receiver **mid-character** is covered — `restore` opens with `ESC`, which ends the pending
character (`feed_restore_aborted`) — so `u8need = 0` is not a hypothesis, exactly as in the grid
twin.

`Good v` and `Renderable v` come from reachability too, so what is left in the statement is the
genuine part: matching dimensions, and a session that has some history. -/
theorem restore_sb_reachable (v w : Vt) (hw : LiveReachableVt w) (hv : LiveReachableVt v)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hne : (sbRows v).isEmpty = false) :
    (w.feed (restore v)).sb.toList = (sbRows v).toList := by
  rw [feed_restore_aborted v w (u8Ground_of_liveReachable hw)]
  exact
    restore_sb_any v _ (Good.abortUtf8 0x1B (good_of_liveReachable hw))
      (renderable_abortUtf8 (renderable_of_liveReachable hw) 0x1B) (good_of_liveReachable hv)
      (renderable_of_liveReachable hv) ((congrArg Prod.fst (dims_abortUtf8 w 0x1B)).trans hcols)
      ((congrArg Prod.snd (dims_abortUtf8 w 0x1B)).trans hrows)
      (ua_abortUtf8_esc (u8Ok_of_liveReachable hw)) (un_abortUtf8_esc w) hne

/-- **When the budget kept everything, the client's history IS the session's.** The fitted target
is not a weakened one: on a session whose ring fits `sbReplayBytes` and whose rows are already
its own width — which is every ring a live session built, since `scrollUpIn` pushes `v.getRow 0`
— the replay is `v.sb.toList` itself.

`hrok` is asked for rather than derived because neither `Good` nor `Renderable` says anything
about the *contents* of ring rows: `Good` bounds only `sb.size`, and `Renderable` speaks of the
grid. A ring decoded from a checkpoint is exactly the case where the fit has work to do, and
`Checkpoint.load` is total on arbitrary bytes — so this is the same shape as
`restore_tabs_any`'s `hvtabs`, and for the same reason. -/
theorem restore_sb_exact (v w : Vt) (hw : LiveReachableVt w) (hv : LiveReachableVt v)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hne : (sbRows v).isEmpty = false)
    (hall : (sbRows v).size = v.sb.size) (hrok : ∀ r ∈ v.sb.toList, RowOk v.cols r) :
    (w.feed (restore v)).sb.toList = v.sb.toList := by
  rw [restore_sb_reachable v w hw hv hcols hrows hne, sbRows_toList_eq v hall hrok]

/-- **The repaint replays every mode but the mouse protocol and a synchronized update as the
session holds them** (`restore_modes_any`). -/
theorem restore_modes_unmoused (v w : Vt) :
    ({ (w.feed (restore v)).modes with
          mouse := 0, synchronized := false } :
        Modes) =
      { v.modes with
        mouse := 0, synchronized := false } :=
  (congrArg
        (fun m : Modes =>
          ({ m with
              mouse := 0, synchronized := false } :
            Modes))
        (restore_modes_any v w)).trans
    rfl

/-- Two terminals are bare alike when they agree on every field `bare` keeps. -/
theorem bare_eq {r v : Vt} (hc : r.cols = v.cols) (hr : r.rows = v.rows) (hg : r.grid = v.grid)
    (hcur : r.cursor = v.cursor) (hp : r.pen = v.pen)
    (hm :
      ({ r.modes with
            mouse := 0, synchronized := false } :
          Modes) =
        { v.modes with
          mouse := 0, synchronized := false })
    (ht : r.top = v.top) (hb : r.bot = v.bot) (htabs : r.tabs = v.tabs)
    (halt : r.altGrid = v.altGrid) (hs : r.saved = v.saved) (hk : r.altKept = v.altKept)
    (hks : r.altSaved = v.altSaved) (h0 : r.g0Line = v.g0Line) (h1 : r.g1Line = v.g1Line)
    (hso : r.shiftOut = v.shiftOut) (hps : r.pstate = v.pstate) (hun : r.u8need = v.u8need)
    (hua : r.u8acc = v.u8acc) : bare r = bare v := by
  unfold bare
  rw [hc, hr, hg, hcur, hp, hm, ht, hb, htabs, halt, hs, hk, hks, h0, h1, hso, hps, hun, hua]

/-- **The repaint reproduces everything `bare` keeps but a partial sequence.** A live receiver of
a live terminal's size that has parsed the terminal's repaint is bare alike with the terminal with
its partial parser state forgotten, its cursor and its stashed main screen's waiting only where
their rows do not end joining (`unjoin`): the grid and the stashed main screen, the cursor with its
deferred wrap, the DECSC slot, the pen, the modes but the mouse protocol and a synchronized update,
the scroll region, the tab ruler, the charsets and shift state, and a quiet decoder. -/
theorem restore_bare_quiesce (v w : Vt) (hv : LiveReachableVt v) (hw : LiveReachableVt w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) :
    bare (w.feed (restore v)) = bare (unjoin v.quiesce) := by
  rw [feed_restore_aborted v w (u8Ground_of_liveReachable hw)]
  have hgood : Good (w.abortUtf8 0x1B) := Good.abortUtf8 0x1B (good_of_liveReachable hw)
  have hren : Renderable (w.abortUtf8 0x1B) :=
    renderable_abortUtf8 (renderable_of_liveReachable hw) 0x1B
  have hc0 : (w.abortUtf8 0x1B).cols = v.cols :=
    (congrArg Prod.fst (dims_abortUtf8 w 0x1B)).trans hcols
  have hr0 : (w.abortUtf8 0x1B).rows = v.rows :=
    (congrArg Prod.snd (dims_abortUtf8 w 0x1B)).trans hrows
  have hua : (w.abortUtf8 0x1B).u8acc = 0 := ua_abortUtf8_esc (u8Ok_of_liveReachable hw)
  have hun : (w.abortUtf8 0x1B).u8need = 0 := un_abortUtf8_esc w
  generalize w.abortUtf8 0x1B = w0 at hgood hren hc0 hr0 hua hun
  have hgv := good_of_liveReachable hv
  have hvren := renderable_of_liveReachable hv
  have hvtabs := tabsOk_of_liveReachable hv
  obtain ⟨ups, un, ugrid, uins, uwrap, -⟩ := screens_paint v w0 hgood hren hc0 hr0 hua hun hvren
  obtain ⟨uc, ur, ut, ub, u0, u1, uo⟩ := restore_paint_canonical v w0 hgood hren hc0 hr0 hua hun
  obtain ⟨ualt, ukept, uks⟩ := screens_stash v w0 hgood hren hc0 hr0 hua hun hgv hvren
  have uso :
    (Vt.feed w0 (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).shiftOut =
      false := by
    obtain ⟨-, -, -, -, ep, -, -, -, -, -, -, -, -, -, -, es⟩ :=
      paint_entry v w0 hgood hren hc0 hr0 hua hun
    have hs := (smap_screensAnsi v _ ep).2
    rw [es, stScreens_canonical] at hs
    have h := congrArg Sticky.so hs
    rw [stick_so, ← feed_append] at h
    exact h
  have ugood := Good.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v) hgood
  have uren := renderable_feed hren (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
  have uua :=
    u8Ok_feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v) (fun _ => hua) un
  obtain ⟨dcur, dtop, dbot, dalt, dsaved, dkept, dks, d0, d1, dso, -⟩ :=
    tail_shows v _ hgv hvren ugood uren uc ur ugrid ut ub u0 u1 uso uins uwrap uo ups un uua ualt
      ukept uks
  have hrest :
    Vt.feed w0 (restore v) =
      (Vt.feed w0 (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).feed
        (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v ++
          cursorPendingAnsi v) := by
    rw [restore_split, feed_append]
  obtain ⟨qp, qn⟩ := restore_quiesced_any v w0
  apply bare_eq
  · rw [← dims_fst, dims_feed _ hgood, dims_fst]; exact hc0
  · rw [← dims_snd, dims_feed _ hgood, dims_snd]; exact hr0
  · exact restore_grid_any v w0 hgood hren hc0 hr0 hua hun hgv hvren
  · rw [hrest]; exact dcur
  · exact restore_pen_any v w0
  · exact restore_modes_unmoused v w0
  · rw [hrest]; exact dtop
  · rw [hrest]; exact dbot
  · exact restore_tabs_any v w0 hgood hc0 hvtabs
  · rw [hrest]; exact dalt
  · rw [hrest]; exact dsaved
  · rw [hrest]; exact dkept
  · rw [hrest]; exact dks
  · rw [hrest]; exact d0
  · rw [hrest]; exact d1
  · rw [hrest]; exact dso
  · exact qp
  · exact qn
  · exact u8Ok_feed (restore v) (fun _ => hua) qn

/-- A terminal between control sequences and characters, whose decoder keeps no bits once it
expects no byte, has no partial parser state to forget. -/
theorem quiesce_of_atBoundary {v : Vt} (hu : U8Ok v) (hb : v.atBoundary = true) :
    v.quiesce = v := by
  have hvb : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at hb
    simpa using hb
  have ha := hu hvb.2
  cases v
  simp_all [Vt.quiesce]

/-- **DEL between sequences and characters forgets REP's character and nothing else**: from
ground with nothing half-decoded it is ignored, and it is no character. -/
theorem feed_del_quiet {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed [0x7F] = { v with last := none } := by
  show v.step 0x7F = _
  rw [step_of_ground_quiet _ hg hu, prints_ctl v (Or.inr rfl)]
  have h : v.stepGround 0x7F = v := by
    unfold Vt.stepGround
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [h, settle_false hg hu]

/-- **The repaint reproduces everything `bare` keeps.** Taken between control sequences and
characters, the terminal has no partial parser state, and its live receiver is bare alike with
it, its cursor and its stashed main screen's waiting only where their rows do not end joining
(`unjoin`). -/
theorem restore_bare (v w : Vt) (hv : LiveReachableVt v) (hw : LiveReachableVt w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hb : v.atBoundary = true) :
    bare (w.feed (restore v)) = bare (unjoin v) := by
  rw [restore_bare_quiesce v w hv hw hcols hrows,
    quiesce_of_atBoundary (u8Ok_of_liveReachable hv) hb]

/-- Two terminals bare alike show the same screen. -/
theorem shows_bare {u v : Vt} (h : bare u = bare v) :
    Shows Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos stick v u :=
  ⟨(congrArg Vt.colCount h :), (congrArg Vt.rowCount h :), fun y _ =>
    (congrArg (Vt.getRow · y) h :), (congrArg Vt.cursorPos h :), (congrArg stick h :)⟩

/-- A pen replay from ground leaves no character for REP, whatever is half-decoded: its leading
`ESC` abandons that. -/
theorem penSgr_last_of_ground (p : Pen) {X : Vt} (hg : X.pstate = .ground) :
    (X.feed (penSgr p)).last = none := by
  have he : penSgr p = 0x1B :: (penSgr p).drop 1 := by simp [penSgr, sgrOf, csiB]
  have hf : X.feed (penSgr p) = (X.abortUtf8 0x1B).feed (penSgr p) := by
    rw [he]
    exact feed_esc_of_abort X _ hg
  rw [hf, penSgr_feed p ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc X)]

/-- The final address from ground leaves no character for REP and nothing half-decoded. -/
theorem cursorAnsi_last_of_ground (v : Vt) {X : Vt} (hg : X.pstate = .ground) :
    (X.feed (cursorAnsi v)).last = none ∧ (X.feed (cursorAnsi v)).pstate = .ground := by
  have key :
    ∀ a b : Nat,
      (X.feed (csiNum2 a b 0x48)).last = none ∧ (X.feed (csiNum2 a b 0x48)).pstate = .ground := by
    intro a b
    have he : csiNum2 a b 0x48 = 0x1B :: (csiNum2 a b 0x48).drop 1 := by simp [csiNum2, csiB]
    have hf : X.feed (csiNum2 a b 0x48) = (X.abortUtf8 0x1B).feed (csiNum2 a b 0x48) := by
      rw [he]
      exact feed_esc_of_abort X _ hg
    obtain ⟨c, hc⟩ := cup_frame a b ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc X)
    rw [hf, hc]
    exact ⟨rfl, (ps_abortUtf8 _ _).trans hg⟩
  unfold cursorAnsi
  split <;> exact key _ _

/-- The deferred wrap's stage keeps a receiver with no character for REP so: it is empty or ends
in a pen replay. -/
theorem cursorPendingAnsi_last (v : Vt) {Z : Vt} (hg : Z.pstate = .ground) (hl : Z.last = none) :
    (Z.feed (cursorPendingAnsi v)).last = none := by
  unfold cursorPendingAnsi
  split
  · rw [feed_append]
    refine penSgr_last_of_ground v.pen ?_
    refine (Ends.append ?_ (ends_charsetAnsi _)) Z hg
    refine Ends.append ?_ (ends_irm _)
    refine Ends.append ?_ (ends_modeSet 7 _)
    refine Ends.append ?_ (ends_pendingAnsi _ _ _ _ _)
    refine Ends.append ?_ (Ends.text (bs := [0x0F]) (by decide))
    refine Ends.append ?_ (ends_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
    refine Ends.append ?_ (ends_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
    exact (ends_modeSet 7 true).append (ends_irm false)
  · rw [outsideAnsi_eq]
    split
    · rw [← List.append_assoc, feed_append]
      exact penSgr_last_of_ground v.pen (((ends_anchorAnsi v).append (ends_outsideMove v)) Z hg)
    · exact hl

/-- **The repaint leaves no character for REP**, on any receiver: it ends in a sequence. -/
theorem restore_last_any (v w : Vt) : (w.feed (restore v)).last = none := by
  unfold restore
  rw [feed_append, feed_append]
  obtain ⟨hl, hg⟩ := cursorAnsi_last_of_ground v (restoreBody_grounds v w)
  exact cursorPendingAnsi_last v hg hl

/-- Clearing REP's character of a terminal that holds none changes nothing. -/
theorem with_last_none {u : Vt} (h : u.last = none) : ({ u with last := none } : Vt) = u := by
  cases u
  simp only at h
  subst h
  rfl

/-- The repaint as one synchronized update: the closing bracket finds the receiver between
control sequences and characters with no character for REP, and only ends the update
(`feed_syncEnd`, `restore_last_any`). -/
theorem feed_synced (v w : Vt) :
    w.feed (synced v) =
      { (w.feed syncBegin).feed (restore v) with
        modes := { ((w.feed syncBegin).feed (restore v)).modes with synchronized := false } } := by
  unfold synced
  obtain ⟨hp, hn⟩ := restore_quiesced_any v (w.feed syncBegin)
  have hb : ((w.feed syncBegin).feed (restore v)).atBoundary = true := by
    simp [Vt.atBoundary, hp, hn]
  have hl := restore_last_any v (w.feed syncBegin)
  rw [feed_append, feed_append, feed_syncEnd hb]
  generalize (w.feed syncBegin).feed (restore v) = u at hl ⊢
  cases u
  simp only at hl
  subst hl
  rfl

/-- The opening bracket keeps what `Restores` asks of the receiver: its size, and that a session
holds it. -/
theorem syncBegin_keeps (w : Vt) :
    (w.feed syncBegin).cols = w.cols ∧
      (w.feed syncBegin).rows = w.rows ∧
      (LiveReachableVt w → LiveReachableVt (w.feed syncBegin)) := by
  have h := dims_feed_ne_ris syncBegin (v := w) (by decide)
  simp only [dims, Prod.mk.injEq] at h
  exact ⟨h.1, h.2, fun hw => .feed hw syncBegin⟩

end Terminal.Render
