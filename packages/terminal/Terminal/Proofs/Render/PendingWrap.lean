module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.Row
import all Terminal.Proofs.Render.PendingGlyph
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Vt.Pushes

namespace Terminal.Render

open Terminal.Vt

/-- A codepoint a repaint may emit is stored as itself. -/
theorem printableChar_id_of_emittable {c : Char} (h : Emittable c) : printableChar c = c := by
  unfold printableChar Render.scrub
  rw [ite_eq_left (show Render.Printable c from h)]

/-- The fit is the **identity** on a cell a repaint could already reproduce. -/
theorem cellFit_id {c : Cell} (h : CellOk c) : cellFit c = c := by
  have hbase : printableChar c.base = c.base := printableChar_id_of_emittable h.base
  have hmarks : Ref.keptMarks c.base c.marks = c.marks := keptMarks_of_marksOk h.marks h.marksLe
  have hwidth : (if c.width == 0 then 0 else Ref.glyphWidth c.base c.marks) = c.width := by
    by_cases hz : c.width = 0
    · rw [ite_eq_left (show (c.width == 0) = true by simp [hz]), hz]
    · rw [ite_eq_right (show ¬(c.width == 0) = true by simp [hz])]; exact h.width hz
  show
    ({ base := printableChar c.base,
       width :=
         if c.width == 0 then 0
         else Ref.glyphWidth (printableChar c.base) (Ref.keptMarks (printableChar c.base) c.marks),
       marks := Ref.keptMarks (printableChar c.base) c.marks, pen := c.pen } :
        Cell) =
      c
  rw [hbase, hmarks, hwidth]

/-- Safe UTF-8 emission is the original glyph and marks on a canonical cell that takes a
column. -/
theorem cellText_feed_of_cellOk {w : Vt} {c : Cell} (hc : CellOk c) (hw : c.width ≠ 0)
    (hg : w.pstate = .ground) (hu : w.u8need = 0) (ha : w.u8acc = 0) :
    w.feed (cellText c) = c.marks.foldl (fun v m => v.print m) (w.print c.base) := by
  rw [cellText_feed_of_width c
      (charWidth_ne_of_glyphWidth (ms := c.marks)
        (by
          rw [hc.width hw]; exact hw))
      hg hu ha,
    safeChar_of_emittable hc.base]
  have hfold :
    ∀ (ms : List Char) (v : Vt),
      (∀ m ∈ ms, Emittable m) →
        ms.foldl (fun v m => v.print (safeChar m)) v = ms.foldl (fun v m => v.print m) v := by
    intro ms
    induction ms with
    | nil =>
      intros; exact List.foldl_nil.trans List.foldl_nil.symm
    | cons m ms ih =>
      intro v hm
      simp only [List.foldl_cons, safeChar_of_emittable (hm m (by simp))]
      exact ih _ (fun n hn => hm n (by simp [hn]))
  exact hfold _ _ (MarksOk.emittable hc.marks)

/-- The byte-level form of the complete-state margin repaint; REP's character is whatever the
glyph leaves, and only how the rows and the history's rows end may change (`marginEnds`, then
rule A). -/
theorem cellText_reprint_margin (w : Vt) (hg : Good w) (hr : Renderable w) (h0 : w.g0Line = false)
    (h1 : w.g1Line = false) (hins : w.modes.insert = false) (hpend : w.cursor.pending = false)
    (hp : (w.getCell w.cursor.x w.cursor.y).pen = w.pen)
    (hwidth : (w.getCell w.cursor.x w.cursor.y).width ≠ 0)
    (hmargin : w.cursor.x + (w.getCell w.cursor.x w.cursor.y).width = w.cols)
    (hj : w.joinsFlag (w.getCell w.cursor.x w.cursor.y).base = false) (hps : w.pstate = .ground)
    (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ (l : Option Char) (es se : Array End),
      w.feed (cellText (w.getCell w.cursor.x w.cursor.y)) =
        { w with
          cursor :=
            { w.cursor with
              x := w.cols - 1, pending := true, armed := w.modes.wrap },
          last := l, ends := es, sb := { w.sb with ends := se } } := by
  rw [cellText_feed_of_cellOk (cellOk_getCell hr _ _) hwidth hps hun hua]
  exact reprint_margin w hg hr h0 h1 hins hpend hp hwidth hmargin hj

/-- Autowrap can be restored after a repaint without clearing pending wrap. -/
theorem wrap_feed_eq (on : Bool) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (modeSet 7 on) =
      { w with
        modes := { w.modes with wrap := on }, last := none } := by
  rw [modeSet_feed_eq 7 on (by decide) (by decide) hg hu]
  simp [Vt.setMode, ← hg]

/-- The margin repaint as `heldText` writes it for `cur`, under autowrap: the cursor held at the
margin, its wrap armed where `cur`'s is, and autowrap on again after it. -/
theorem heldText_reprint_margin (w : Vt) (cur : Cursor) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (hpend : w.cursor.pending = false)
    (hp : (w.getCell w.cursor.x w.cursor.y).pen = w.pen)
    (hwidth : (w.getCell w.cursor.x w.cursor.y).width ≠ 0)
    (hmargin : w.cursor.x + (w.getCell w.cursor.x w.cursor.y).width = w.cols)
    (hj : w.joinsFlag (w.getCell w.cursor.x w.cursor.y).base = false) (hps : w.pstate = .ground)
    (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ (l : Option Char) (es se : Array End),
      w.feed (heldText cur (w.getCell w.cursor.x w.cursor.y)) =
        { w with
          cursor :=
            { w.cursor with
              x := w.cols - 1, pending := true, armed := cur.armed },
          last := l, ends := es, sb := { w.sb with ends := se } } := by
  unfold heldText
  cases ha : cur.armed
  · rw [ite_eq_right Bool.false_ne_true, feed_append, feed_append, wrap_feed_eq false hps hun]
    let u : Vt :=
      { w with
        modes := { w.modes with wrap := false }, last := none }
    have hgu : Good u := by
      have h := Good.feed (modeSet 7 false) hg
      rwa [wrap_feed_eq false hps hun] at h
    have hru : Renderable u := by
      have h := renderable_feed hr (modeSet 7 false)
      rwa [wrap_feed_eq false hps hun] at h
    obtain ⟨l, es, se, he⟩ :=
      cellText_reprint_margin u hgu hru h0 h1 hins hpend hp hwidth hmargin hj hps hun hua
    refine ⟨none, es, se, ?_⟩
    change (u.feed (cellText (u.getCell u.cursor.x u.cursor.y))).feed (modeSet 7 true) = _
    rw [he,
      wrap_feed_eq true (w :=
        { u with
          cursor :=
            { u.cursor with
              x := u.cols - 1, pending := true, armed := u.modes.wrap },
          last := l, ends := es, sb := { u.sb with ends := se } })
        hps hun]
    have hm : ({ w.modes with wrap := true } : Modes) = w.modes := by rw [← hwrap]
    show
      ({ w with
            modes := { w.modes with wrap := true },
            cursor :=
              { w.cursor with
                x := w.cols - 1, pending := true, armed := false },
            last := none, ends := es, sb := { w.sb with ends := se } } :
          Vt) =
        _
    rw [hm]
  · rw [ite_eq_left rfl]
    obtain ⟨l, es, se, he⟩ :=
      cellText_reprint_margin w hg hr h0 h1 hins hpend hp hwidth hmargin hj hps hun hua
    refine ⟨l, es, se, ?_⟩
    rw [he, hwrap]

/-- Changing the current pen does not change an existing row's cells. -/
theorem getCell_set_pen (w : Vt) (p : Pen) (x y : Nat) (hy : y < w.grid.size) :
    (Vt.getCell { w with pen := p }) x y = w.getCell x y := by
  unfold Vt.getCell Vt.getRow
  rw [getD_of_lt w.grid y (blankRow w.cols p) (blankRow w.cols w.pen) hy]

/-- A glyph that ends a canonical row, repainted from its own column, joins no flag unless the row
ends joining (`endsJoining`). -/
theorem joinsFlag_margin (u : Vt) (hr : Renderable u) (hp : u.cursor.pending = false)
    (hwidth : (u.getCell u.cursor.x u.cursor.y).width ≠ 0)
    (hmargin : u.cursor.x + (u.getCell u.cursor.x u.cursor.y).width = u.cols)
    (hj : endsJoining (u.getRow u.cursor.y) u.cols = false) :
    u.joinsFlag (u.getCell u.cursor.x u.cursor.y).base = false := by
  have hrow := rowOk_getRow hr u.cursor.y
  have hat : ∀ a, u.getCell a u.cursor.y = (u.getRow u.cursor.y).at a := fun _ => rfl
  simp only [Vt.joinsFlag]
  cases hreg : Ref.regional (u.getCell u.cursor.x u.cursor.y).base
  · rfl
  have hw2 : charWidth (u.getCell u.cursor.x u.cursor.y).base = 2 := width_regional hreg
  have hne : charWidth (u.getCell u.cursor.x u.cursor.y).base ≠ 1 := by
    rw [hw2]; decide
  have h2 : (u.getCell u.cursor.x u.cursor.y).width = 2 := by
    rw [← (cellOk_getCell hr _ _).width hwidth, glyphWidth_of_ne_one hne, hw2]
  by_cases hx0 : u.cursor.x = 0
  · simp [hp, hx0]
  obtain ⟨t, ht⟩ : ∃ t, u.cursor.x = t + 1 := ⟨u.cursor.x - 1, by omega⟩
  by_cases hz : ((u.getRow u.cursor.y).at t).width = 0
  · have ht0 : t ≠ 0 := ((hrow.pairs t).2 hz).1
    have hmc : u.markCol = t - 1 := by
      unfold Vt.markCol
      simp only [hp, ht, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [ite_eq_left
          (show ((u.getCell t u.cursor.y).width == 0 && t != 0) = true by
            rw [hat]; simp [hz, ht0])]
    have hreg' : Ref.regional ((u.getRow u.cursor.y).at (t + 1)).base = true := by
      rw [← ht]; exact hreg
    have hjA :
      (Ref.regional (u.getCell (t - 1) u.cursor.y).base &&
          (u.getCell (t - 1) u.cursor.y).marks.isEmpty) =
        false := by
      unfold endsJoining at hj
      rw [show u.cols - 2 = t + 1 by omega, show u.cols - 3 = t by omega,
        show u.cols - 4 = t - 1 by omega, hreg', hz] at hj
      rw [hat]
      simpa [show 4 ≤ u.cols by omega] using hj
    rw [hmc, Bool.and_assoc, hjA, Bool.and_false]
  · have hmc : u.markCol = t :=
      PendingGlyph.markCol_settled hp ht
        (by
          rw [hat]; exact hz)
    have hrt : Ref.regional (u.getCell t u.cursor.y).base = false := by
      cases hrt : Ref.regional (u.getCell t u.cursor.y).base
      · rfl
      · exfalso
        have hw2t : charWidth (u.getCell t u.cursor.y).base = 2 := width_regional hrt
        have hne2 : charWidth (u.getCell t u.cursor.y).base ≠ 1 := by
          rw [hw2t]; decide
        have hwt : (u.getCell t u.cursor.y).width = 2 := by
          rw [←
            (cellOk_getCell hr t u.cursor.y).width
              (by
                rw [hat]; exact hz),
            glyphWidth_of_ne_one hne2, hw2t]
        have hsh := (hrow.pairs t).1 hwt
        apply hwidth
        rw [ht]
        exact (congrArg Cell.width hsh).trans rfl
    rw [hmc, hrt, Bool.and_false, Bool.false_and]

/-- Address, set the cell's pen, repaint it, then restore the requested pen; only how the rows
and the history's rows end may change besides. The row hypothesis states exactly where
origin-relative CUP must land, and the row must not end joining (`endsJoining`). -/
theorem reprintAnsi_feed_eq (w : Vt) (cur : Cursor) (x y row : Nat) (pen : Pen) (hg : Good w)
    (hr : Renderable w) (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true) (hx : x < w.cols)
    (hy : y < w.rows) (hr0 : 0 < row) (hrcap : row ≤ 65535)
    (hrow : (w.moveTo x (row - 1)).cursor.y = y) (hwidth : (w.getCell x y).width ≠ 0)
    (hmargin : x + (w.getCell x y).width = w.cols) (hj : endsJoining (w.getRow y) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ es se : Array End,
      w.feed
          (csiNum2 row (x + 1) 0x48 ++ penSgr (w.getCell x y).pen ++ heldText cur (w.getCell x y) ++
            penSgr pen) =
        { w with
          cursor := { x := w.cols - 1, y := y, pending := true, armed := cur.armed }, pen := pen,
          last := none, ends := es, sb := { w.sb with ends := se } } := by
  let u : Vt :=
    { w.moveTo x (row - 1) with
      pen := (w.getCell x y).pen, last := none }
  have hux : u.cursor.x = x := by
    dsimp [u, Vt.moveTo]
    omega
  have huy : u.cursor.y = y := hrow
  have hcell : u.getCell u.cursor.x u.cursor.y = w.getCell x y := by
    rw [hux, huy]
    exact getCell_set_pen (w.moveTo x (row - 1)) _ x y (by simpa [Vt.moveTo, hr.main.1] using hy)
  have hgu : Good u := Good.set_last_none (Good.set_pen (w.getCell x y).pen (Good.moveTo _ _ hg))
  have hru : Renderable u :=
    renderable_congr (v := w.moveTo x (row - 1)) (renderable_moveTo hr x (row - 1)) rfl rfl rfl rfl
      rfl
  have hwu : (u.getCell u.cursor.x u.cursor.y).width ≠ 0 := by
    rw [hcell]; exact hwidth
  have hmu : u.cursor.x + (u.getCell u.cursor.x u.cursor.y).width = u.cols := by
    rw [hcell, hux]; exact hmargin
  have hju : endsJoining (u.getRow u.cursor.y) u.cols = false := by
    have hrw : u.getRow y = w.getRow y :=
      getD_of_lt w.grid y _ _
        (by
          rw [hr.main.1]; exact hy)
    rw [huy, hrw]
    exact hj
  obtain ⟨l, es, se, hrep⟩ :=
    heldText_reprint_margin u cur hgu hru h0 h1 hins hwrap rfl (by rw [hcell]) hwu hmu
      (joinsFlag_margin u hru rfl hwu hmu hju) hps hun hua
  rw [hcell] at hrep
  refine ⟨es, se, ?_⟩
  rw [feed_append, feed_append, feed_append,
    cup_feed_eq row (x + 1) hr0 (by omega) hrcap
      (by
        have := hg.colsLe; omega)
      hps hun]
  simp only [Nat.add_sub_cancel]
  rw [penSgr_feed (v := { w.moveTo x (row - 1) with last := none }) _ hps hun]
  change (u.feed (heldText cur (w.getCell x y))).feed (penSgr pen) = _
  rw [hrep,
    penSgr_feed (v :=
      { u with
        cursor :=
          { u.cursor with
            x := u.cols - 1, pending := true, armed := cur.armed },
        last := l, ends := es, sb := { u.sb with ends := se } })
      _ hps hun]
  change
    ({ w with
          cursor := { x := w.cols - 1, y := u.cursor.y, pending := true, armed := cur.armed },
          pen := pen, last := none, ends := es, sb := { w.sb with ends := se } } :
        Vt) =
      _
  rw [huy]

/-- The guarded margin replay either emits nothing, or restores the supplied
cursor and pen while preserving every other field but how the rows and the history's rows end.
The receiver owns the canonical grid, whose row of a cursor that waits must not end joining
(`endsJoining`); no source cursor bounds are assumed when the guard rejects it. -/
theorem pendingAnsi_feed_eq (w : Vt) (cur : Cursor) (row : Nat) (pen : Pen) (hg : Good w)
    (hr : Renderable w) (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true)
    (hrow : cur.y < w.rows → 0 < row ∧ row ≤ 65535 ∧ (w.moveTo 0 (row - 1)).cursor.y = cur.y)
    (hj : cur.pending = true → endsJoining (w.grid.getD cur.y #[]) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ es se : Array End,
      w.feed (Terminal.Render.pendingAnsi w.cols w.grid cur row pen) =
        if pendingAnsi w.cols w.grid cur row pen = [] then w
        else
          { w with
            cursor := cur, pen := pen, last := none, ends := es,
            sb := { w.sb with ends := se } } := by
  let cells := w.grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let c := cellFit (cells.at x)
  let bs := csiNum2 row (x + 1) 0x48 ++ penSgr c.pen ++ heldText cur c ++ penSgr pen
  change
    ∃ es se : Array End,
      w.feed
          (if
              cur.pending && cur.y < w.grid.size && cur.x < cells.size && cur.x + 1 == w.cols &&
                c.width != 0 &&
                x + c.width == w.cols then
            bs
          else []) =
        if
            (if
                  cur.pending && cur.y < w.grid.size && cur.x < cells.size && cur.x + 1 == w.cols &&
                    c.width != 0 &&
                    x + c.width == w.cols then
                bs
              else []) =
              [] then
          w
        else
          { w with
            cursor := cur, pen := pen, last := none, ends := es, sb := { w.sb with ends := se } }
  by_cases h :
    (cur.pending && cur.y < w.grid.size && cur.x < cells.size && cur.x + 1 == w.cols &&
        c.width != 0 &&
        x + c.width == w.cols) =
      true
  · rw [ite_eq_left h]
    have hh := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hh
    have hy : cur.y < w.rows := by
      rw [← hr.main.1]; omega
    have hm : cur.x + 1 = w.cols := hh.1.1.2
    have hp : cur.pending = true := hh.1.1.1.1.1
    have hcells : cells = w.getRow cur.y := by
      exact
        getD_of_lt w.grid cur.y #[] (blankRow w.cols w.pen)
          (by
            rw [hr.main.1]; exact hy)
    have hfit : cellFit (cells.at x) = w.getCell x cur.y := by
      rw [hcells]
      exact cellFit_id (cellOk_getCell hr x cur.y)
    have hx : x < w.cols := by
      dsimp [x]
      split <;> omega
    have hwidth : (w.getCell x cur.y).width ≠ 0 := by
      rw [← hfit]
      exact hh.1.2
    have hmargin : x + (w.getCell x cur.y).width = w.cols := by
      rw [← hfit]
      exact hh.2
    have hj' : endsJoining (w.getRow cur.y) w.cols = false := by
      rw [← hcells]
      exact hj hp
    obtain ⟨hr0, hrcap, hry⟩ := hrow hy
    obtain ⟨es, se, he⟩ :=
      reprintAnsi_feed_eq w cur x cur.y row pen hg hr h0 h1 hins hwrap hx hy hr0 hrcap hry hwidth
        hmargin hj' hps hun hua
    refine ⟨es, se, ?_⟩
    simp only [bs, c, hfit]
    rw [he]
    simp only [csiNum2, csiB, List.cons_append, List.nil_append, List.cons_ne_nil, ↓reduceIte]
    congr 1
    obtain ⟨cx, cy, cp, ca⟩ := cur
    simp only at hm hp ⊢
    rw [hp, show w.cols - 1 = cx from by omega]
  · rw [ite_eq_right h]
    exact ⟨w.ends, w.sb.ends, rfl⟩

/-- Charset replay is exact after SI, including the unshifted case's empty tail. -/
theorem charsetAnsi_feed_eq (v w : Vt) (hs : w.shiftOut = false) (hg : w.pstate = .ground)
    (hu : w.u8need = 0) :
    w.feed (charsetAnsi v) =
      { w with
        g0Line := v.g0Line, g1Line := v.g1Line, shiftOut := v.shiftOut, last := none } := by
  have h0 :
    w.feed (if v.g0Line then escCharset 0x28 0x30 else escCharset 0x28 0x42) =
      { w with
        g0Line := v.g0Line, last := none } := by
    cases v.g0Line <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [charset_feed_eq _ _ (Or.inl rfl) (by decide) (by decide) hg hu] <;>
      rfl
  have h1 :
    (Vt.feed
          { w with
            g0Line := v.g0Line, last := none })
        (if v.g1Line then escCharset 0x29 0x30 else escCharset 0x29 0x42) =
      { w with
        g0Line := v.g0Line, g1Line := v.g1Line, last := none } := by
    cases v.g1Line <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [charset_feed_eq (w :=
          { w with
            g0Line := v.g0Line, last := none })
          _ _ (Or.inr rfl) (by decide) (by decide) hg hu] <;>
      rfl
  unfold charsetAnsi
  rw [feed_append, feed_append, h0, h1]
  cases hso : v.shiftOut
  · simp only [Bool.false_eq_true, ↓reduceIte, Vt.feed, List.foldl_nil]
    rw [← hs]
  · exact
      shift_feed_eq true (w :=
        { w with
          g0Line := v.g0Line, g1Line := v.g1Line, last := none })
        hg hu

/-- The active repaint establishes only the modes and charsets it reads. -/
theorem pending_prepare_feed (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed
        (modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++
          [0x0F]) =
      { w with
        modes :=
          { w.modes with
            wrap := true, insert := false },
        g0Line := false, g1Line := false, shiftOut := false, last := none } := by
  simp only [feed_append]
  have hi :=
    irm_feed_eq (w :=
      { w with
        modes := { w.modes with wrap := true }, last := none })
      false hg hu
  simp only [Bool.false_eq_true, ↓reduceIte] at hi
  rw [wrap_feed_eq true hg hu, hi,
    charset_feed_eq (w :=
      { w with
        modes :=
          { w.modes with
            wrap := true, insert := false },
        last := none })
      0x28 0x42 (Or.inl rfl) (by decide) (by decide) hg hu]
  simp only [beq_self_eq_true, show ((0x42 : UInt8) == 0x30) = false from rfl, ↓reduceIte]
  rw [charset_feed_eq (w :=
      { w with
        modes :=
          { w.modes with
            wrap := true, insert := false },
        g0Line := false, last := none })
      0x29 0x42 (Or.inr rfl) (by decide) (by decide) hg hu]
  simp only [show ((0x29 : UInt8) == 0x28) = false from rfl,
    show ((0x42 : UInt8) == 0x30) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact
    shift_feed_eq false (w :=
      { w with
        modes :=
          { w.modes with
            wrap := true, insert := false },
        g0Line := false, g1Line := false, last := none })
      hg hu

/-- Finishing the active repaint preserves the cursor, including pending wrap. -/
theorem pending_finish_feed (v w : Vt) (hs : w.shiftOut = false) (hg : w.pstate = .ground)
    (hu : w.u8need = 0) :
    w.feed
        (modeSet 7 v.modes.wrap ++ csiNum 4 (if v.modes.insert then 0x68 else 0x6C) ++
          charsetAnsi v ++
          penSgr v.pen) =
      { w with
        modes :=
          { w.modes with
            wrap := v.modes.wrap, insert := v.modes.insert },
        g0Line := v.g0Line, g1Line := v.g1Line, shiftOut := v.shiftOut, pen := v.pen,
        last := none } := by
  simp only [feed_append]
  rw [wrap_feed_eq _ hg hu,
    irm_feed_eq (w :=
      { w with
        modes := { w.modes with wrap := v.modes.wrap }, last := none })
      _ hg hu,
    charsetAnsi_feed_eq v
      { w with
        modes :=
          { w.modes with
            wrap := v.modes.wrap, insert := v.modes.insert },
        last := none }
      hs hg hu,
    penSgr_feed (v :=
      { w with
        modes :=
          { w.modes with
            wrap := v.modes.wrap, insert := v.modes.insert },
        g0Line := v.g0Line, g1Line := v.g1Line, shiftOut := v.shiftOut, last := none })
      _ hg hu]

/-- Position restoration on a receiver that holds the canonical grid, whose row of a cursor that
waits does not end joining (`endsJoining`): the cursor of `pendingAnsi_feed_eq`. -/
theorem pendingAnsi_cursor_eq (w : Vt) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen)
    (hg : Good w) (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (hr0 : 0 < row) (hrcap : row ≤ 65535)
    (hrow : (w.moveTo 0 (row - 1)).cursor.y = cur.y) (hps : w.pstate = .ground) (hun : w.u8need = 0)
    (hr : Renderable w) (hgrid : w.grid = grid)
    (hj : cur.pending = true → endsJoining (grid.getD cur.y #[]) w.cols = false)
    (hua : w.u8acc = 0) :
    (w.feed (pendingAnsi w.cols grid cur row pen)).cursor =
      if pendingAnsi w.cols grid cur row pen = [] then w.cursor else cur := by
  subst hgrid
  obtain ⟨es, se, he⟩ :=
    pendingAnsi_feed_eq w cur row pen hg hr h0 h1 hins hwrap (fun _ => ⟨hr0, hrcap, hrow⟩) hj hps
      hun hua
  rw [he]
  by_cases hb : pendingAnsi w.cols w.grid cur row pen = []
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]

/-- CUU of `n` rows, fed whole on a quiet decoder: `Vt.moveRel` up `n` rows. -/
theorem cuu_feed_eq {v : Vt} (n : Nat) (hg : v.pstate = .ground) (hu : v.u8need = 0) (hn : 0 < n)
    (hlt : n < 65535) :
    v.feed (csiNum n 0x41) = { v.moveRel 0 (-(Int.ofNat n)) with last := none } := by
  rw [show csiNum n 0x41 = [0x1B, 0x5B] ++ (digits n ++ [(0x41 : UInt8)]) from by
      simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq n 0x41 (by decide) (by decide) (v := { v with pstate := .csi {} }) rfl hu rfl
      rfl (by decide),
    show min n 65535 = n from by omega]
  change
    {
        (Vt.moveRel { v with pstate := .csi { cur := n, haveCur := true } } 0
          (-(Int.ofNat (({ params := #[(n, false)] } : CsiState).arg 0 1)))) with
        pstate := .ground, last := none } =
      _
  rw [arg_of_one_of 1 rfl, ite_eq_right (by omega)]
  unfold Vt.moveRel
  rw [hg]

/-- CUD of `n` rows, fed whole on a quiet decoder: `Vt.moveRel` down `n` rows. -/
theorem cud_feed_eq {v : Vt} (n : Nat) (hg : v.pstate = .ground) (hu : v.u8need = 0) (hn : 0 < n)
    (hlt : n < 65535) :
    v.feed (csiNum n 0x42) = { v.moveRel 0 (Int.ofNat n) with last := none } := by
  rw [show csiNum n 0x42 = [0x1B, 0x5B] ++ (digits n ++ [(0x42 : UInt8)]) from by
      simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq n 0x42 (by decide) (by decide) (v := { v with pstate := .csi {} }) rfl hu rfl
      rfl (by decide),
    show min n 65535 = n from by omega]
  change
    {
        (Vt.moveRel { v with pstate := .csi { cur := n, haveCur := true } } 0
          (Int.ofNat (({ params := #[(n, false)] } : CsiState).arg 0 1))) with
        pstate := .ground, last := none } =
      _
  rw [arg_of_one_of 1 rfl, ite_eq_right (by omega)]
  unfold Vt.moveRel
  rw [hg]

/-- `rowMoveAnsi` from the cursor's row `a` to row `b`, both on one side of the region, then CHA to
column `x`: the cursor at `x` on row `b`, not waiting. -/
theorem rowMove_cha_feed_eq {w : Vt} (a b x : Nat) (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (hgw : Good w) (hy : w.cursor.y = a) (hx : x < w.cols) (hb : b < w.rows)
    (hside : a < w.top ∧ b < w.top ∨ w.bot < a ∧ w.bot < b) :
    w.feed (rowMoveAnsi a b ++ csiNum (x + 1) 0x47) =
      { w with
        cursor := { x := x, y := b, pending := false }, last := none } := by
  have hrl := hgw.rowsLe
  have hcl := hgw.colsLe
  have htb := hgw.topLe
  have hbr := hgw.botLt
  have hay : a < w.rows := hy ▸ hgw.curY
  have hcha (u : Vt) (hug : u.pstate = .ground) (huu : u.u8need = 0) (hcu : u.cols = w.cols)
    (huy : u.cursor.y = b) :
    u.feed (csiNum (x + 1) 0x47) =
      { u with
        cursor := { x := x, y := b, pending := false }, last := none } := by
    rw [cha_feed_eq (x + 1) hug huu (by omega) (by omega)]
    unfold Vt.setCol
    rw [Nat.add_sub_cancel, hcu, Nat.min_eq_left (show x ≤ w.cols - 1 by omega), ← huy]
  rw [feed_append]
  unfold rowMoveAnsi
  split
  · rename_i hba
    rw [cuu_feed_eq (a - b) hg hu (by omega) (by omega),
      hcha { w.moveRel 0 (-(Int.ofNat (a - b))) with last := none } hg hu rfl ?_]
    · rfl
    · unfold Vt.moveRel
      dsimp only
      rw [hy]
      rcases hside with h | h
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [Int.ofNat_eq_natCast]
        omega
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        simp only [Int.ofNat_eq_natCast]
        omega
  · split
    · rename_i hba hab
      rw [cud_feed_eq (b - a) hg hu (by omega) (by omega),
        hcha { w.moveRel 0 (Int.ofNat (b - a)) with last := none } hg hu rfl ?_]
      · rfl
      · unfold Vt.moveRel
        dsimp only
        rw [hy]
        rcases hside with h | h
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Int.ofNat_eq_natCast]
          omega
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          simp only [Int.ofNat_eq_natCast]
          omega
    · rename_i hba hab
      rw [show w.feed [] = w from rfl, hcha w hg hu rfl (by omega)]

/-- `reprintAnsi_feed_eq` with CHA in place of CUP, from a cursor on row `y`: the column's CHA,
the cell's pen, the cell, then the requested pen. -/
theorem reprintColAnsi_feed_eq (w : Vt) (cur : Cursor) (x y : Nat) (pen : Pen) (hg : Good w)
    (hr : Renderable w) (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true) (hx : x < w.cols)
    (hy : w.cursor.y = y) (hwidth : (w.getCell x y).width ≠ 0)
    (hmargin : x + (w.getCell x y).width = w.cols) (hj : endsJoining (w.getRow y) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ es se : Array End,
      w.feed
          (csiNum (x + 1) 0x47 ++ penSgr (w.getCell x y).pen ++ heldText cur (w.getCell x y) ++
            penSgr pen) =
        { w with
          cursor := { x := w.cols - 1, y := y, pending := true, armed := cur.armed }, pen := pen,
          last := none, ends := es, sb := { w.sb with ends := se } } := by
  have hyr : y < w.grid.size := by
    rw [hr.main.1, ← hy]; exact hg.curY
  let u : Vt :=
    { w.setCol x with
      pen := (w.getCell x y).pen, last := none }
  have hux : u.cursor.x = x := by
    dsimp [u, Vt.setCol]
    omega
  have huy : u.cursor.y = y := hy
  have hcell : u.getCell u.cursor.x u.cursor.y = w.getCell x y := by
    rw [hux, huy]
    exact getCell_set_pen (w.setCol x) _ x y hyr
  have hgu : Good u := Good.set_last_none (Good.set_pen (w.getCell x y).pen (Good.setCol _ hg))
  have hru : Renderable u := renderable_congr hr rfl rfl rfl rfl rfl
  have hwu : (u.getCell u.cursor.x u.cursor.y).width ≠ 0 := by
    rw [hcell]; exact hwidth
  have hmu : u.cursor.x + (u.getCell u.cursor.x u.cursor.y).width = u.cols := by
    rw [hcell, hux]; exact hmargin
  have hju : endsJoining (u.getRow u.cursor.y) u.cols = false := by
    have hrw : u.getRow y = w.getRow y := getD_of_lt w.grid y _ _ hyr
    rw [huy, hrw]
    exact hj
  obtain ⟨l, es, se, hrep⟩ :=
    heldText_reprint_margin u cur hgu hru h0 h1 hins hwrap rfl (by rw [hcell]) hwu hmu
      (joinsFlag_margin u hru rfl hwu hmu hju) hps hun hua
  rw [hcell] at hrep
  refine ⟨es, se, ?_⟩
  rw [feed_append, feed_append, feed_append,
    cha_feed_eq (x + 1) hps hun (by omega)
      (by
        have := hg.colsLe; omega)]
  simp only [Nat.add_sub_cancel]
  rw [penSgr_feed (v := { w.setCol x with last := none }) _ hps hun]
  change (u.feed (heldText cur (w.getCell x y))).feed (penSgr pen) = _
  rw [hrep,
    penSgr_feed (v :=
      { u with
        cursor :=
          { u.cursor with
            x := u.cols - 1, pending := true, armed := cur.armed },
        last := l, ends := es, sb := { u.sb with ends := se } })
      _ hps hun]
  change
    ({ w with
          cursor := { x := w.cols - 1, y := u.cursor.y, pending := true, armed := cur.armed },
          pen := pen, last := none, ends := es, sb := { w.sb with ends := se } } :
        Vt) =
      _
  rw [huy]

/-- `pendingAnsi_feed_eq` for `pendingColAnsi`, on a receiver whose cursor stands on the row of the
cursor that waits. -/
theorem pendingColAnsi_feed_eq (w : Vt) (cur : Cursor) (pen : Pen) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (hy : w.cursor.y = cur.y)
    (hj : cur.pending = true → endsJoining (w.grid.getD cur.y #[]) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ es se : Array End,
      w.feed (Terminal.Render.pendingColAnsi w.cols w.grid cur pen) =
        if pendingColAnsi w.cols w.grid cur pen = [] then w
        else
          { w with
            cursor := cur, pen := pen, last := none, ends := es,
            sb := { w.sb with ends := se } } := by
  let cells := w.grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let c := cellFit (cells.at x)
  let bs := csiNum (x + 1) 0x47 ++ penSgr c.pen ++ heldText cur c ++ penSgr pen
  change
    ∃ es se : Array End,
      w.feed
          (if
              cur.pending && cur.y < w.grid.size && cur.x < cells.size && cur.x + 1 == w.cols &&
                c.width != 0 &&
                x + c.width == w.cols then
            bs
          else []) =
        if
            (if
                  cur.pending && cur.y < w.grid.size && cur.x < cells.size && cur.x + 1 == w.cols &&
                    c.width != 0 &&
                    x + c.width == w.cols then
                bs
              else []) =
              [] then
          w
        else
          { w with
            cursor := cur, pen := pen, last := none, ends := es, sb := { w.sb with ends := se } }
  by_cases h :
    (cur.pending && cur.y < w.grid.size && cur.x < cells.size && cur.x + 1 == w.cols &&
        c.width != 0 &&
        x + c.width == w.cols) =
      true
  · rw [ite_eq_left h]
    have hh := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hh
    have hyr : cur.y < w.rows := by
      rw [← hr.main.1]; omega
    have hm : cur.x + 1 = w.cols := hh.1.1.2
    have hp : cur.pending = true := hh.1.1.1.1.1
    have hcells : cells = w.getRow cur.y := by
      exact
        getD_of_lt w.grid cur.y #[] (blankRow w.cols w.pen)
          (by
            rw [hr.main.1]; exact hyr)
    have hfit : cellFit (cells.at x) = w.getCell x cur.y := by
      rw [hcells]
      exact cellFit_id (cellOk_getCell hr x cur.y)
    have hx : x < w.cols := by
      dsimp [x]
      split <;> omega
    have hwidth : (w.getCell x cur.y).width ≠ 0 := by
      rw [← hfit]
      exact hh.1.2
    have hmargin : x + (w.getCell x cur.y).width = w.cols := by
      rw [← hfit]
      exact hh.2
    have hj' : endsJoining (w.getRow cur.y) w.cols = false := by
      rw [← hcells]
      exact hj hp
    obtain ⟨es, se, he⟩ :=
      reprintColAnsi_feed_eq w cur x cur.y pen hg hr h0 h1 hins hwrap hx hy hwidth hmargin hj' hps
        hun hua
    refine ⟨es, se, ?_⟩
    simp only [bs, c, hfit]
    rw [he]
    simp only [csiNum, csiB, List.cons_append, List.nil_append, List.cons_ne_nil, ↓reduceIte]
    congr 1
    obtain ⟨cx, cy, cp, ca⟩ := cur
    simp only at hm hp ⊢
    rw [hp, show w.cols - 1 = cx from by omega]
  · rw [ite_eq_right h]
    exact ⟨w.ends, w.sb.ends, rfl⟩

/-- `pendingAnsi_ne_nil` for `pendingColAnsi`: a margin cell of a reproducible row always repaints
when the cursor waits at the margin. -/
theorem pendingColAnsi_ne_nil {cols rows : Nat} {grid : Array Row} {cur : Cursor} (pen : Pen)
    (hg : GridOk cols rows grid) (hy : cur.y < rows) (hp : cur.pending = true)
    (hx : cur.x + 1 = cols) : pendingColAnsi cols grid cur pen ≠ [] := by
  have hcells : grid.getD cur.y #[] = grid.getD cur.y (blankRow cols {}) :=
    getD_of_lt grid cur.y _ _ (hg.1 ▸ hy)
  have hrow : RowOk cols (grid.getD cur.y #[]) := hcells ▸ hg.2 cur.y
  have hsize : cur.y < grid.size := hg.1 ▸ hy
  unfold pendingColAnsi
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
  simp [csiNum, csiB]

/-- **A cursor outside the region, brought back from its slot**, on a receiver that holds the
session's grid and region and shows the screen the session shows, whose slot `anchorFrom` names
keeps the row of the one `anchorSlot` names: the cursor at its column of its row, waiting when the
margin glyph is painted again, the pen and the character sets as the session holds them, and
besides only the modes and how the rows and the history's rows end. -/
theorem outsideAnsi_feed_eq (v w : Vt) (hgv : Good v) (hgw : Good w) (hrw : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hgrid : w.grid = v.grid)
    (htop : w.top = v.top) (hbot : w.bot = v.bot) (hal : w.altGrid.isSome = v.altGrid.isSome)
    (hland : (anchorFrom v w).cur.y = (anchorSlot v).cur.y) (hout : outsideRegion v = true)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ (m : Modes) (es se : Array End),
      w.feed (outsideAnsi v) =
        { anchored v w with
          cursor :=
            if
                (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = true ∧
                  pendingColAnsi v.cols v.grid v.cursor v.pen ≠ [] then
              v.cursor
            else
              { v.cursor with
                pending := false, armed := false },
          modes := m, pen := v.pen, g0Line := v.g0Line, g1Line := v.g1Line, shiftOut := v.shiftOut,
          last := none, ends := es, sb := { w.sb with ends := se } } := by
  have hk := anchors_anchorSlot hout
  unfold Vt.anchors at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
  have ha := anchorAnsi_feed_eq v w hps hun hal
  have hga : Good (anchored v w) := ha ▸ Good.feed _ hgw
  have hra : Renderable (anchored v w) := ha ▸ renderable_feed hrw _
  have hb :
    (anchored v w).feed
        (rowMoveAnsi (anchorSlot v).cur.y v.cursor.y ++ csiNum (v.cursor.x + 1) 0x47) =
      { anchored v w with
        cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, last := none } := by
    refine rowMove_cha_feed_eq _ _ _ hps hun hga hland ?_ ?_ ?_
    · show v.cursor.x < w.cols
      rw [hcols]; exact hgv.curX
    · show v.cursor.y < w.rows
      rw [hrows]; exact hgv.curY
    · show _ < w.top ∧ _ < w.top ∨ w.bot < _ ∧ w.bot < _
      rw [htop, hbot]
      rcases hk.2 with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
  have hgb :
    Good
      { anchored v w with
        cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, last := none } :=
    hb ▸ Good.feed _ hga
  by_cases hre : (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = true
  · have hjv : endsJoining (v.grid.getD v.cursor.y #[]) v.cols = false := by
      cases hje : endsJoining (v.grid.getD v.cursor.y #[]) v.cols
      · rfl
      · rw [hje] at hre
        simp at hre
    have hbytes :
      outsideAnsi v =
        anchorAnsi v ++
          (rowMoveAnsi (anchorSlot v).cur.y v.cursor.y ++ csiNum (v.cursor.x + 1) 0x47) ++
          (modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++
            [0x0F]) ++
          pendingColAnsi v.cols v.grid v.cursor v.pen ++
          (modeSet 7 v.modes.wrap ++ csiNum 4 (if v.modes.insert then 0x68 else 0x6C) ++
            charsetAnsi v ++
            penSgr v.pen) := by
      unfold outsideAnsi
      rw [ite_eq_left hout, ite_eq_left hre]
      simp only [List.append_assoc]
    let p : Vt :=
      { anchored v w with
        cursor := { x := v.cursor.x, y := v.cursor.y, pending := false },
        modes :=
          { (anchored v w).modes with
            wrap := true, insert := false },
        g0Line := false, g1Line := false, shiftOut := false, last := none }
    have hprep :
      Vt.feed
          { anchored v w with
            cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, last := none }
          (modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++
            [0x0F]) =
        p :=
      pending_prepare_feed _ (by exact hps) (by exact hun)
    have hgp : Good p := hprep ▸ Good.feed _ hgb
    have hrp : Renderable p := renderable_congr hra rfl rfl rfl rfl rfl
    obtain ⟨es, se, hp⟩ :=
      pendingColAnsi_feed_eq p v.cursor v.pen hgp hrp rfl rfl rfl rfl rfl
        (fun _ =>
          show endsJoining (w.grid.getD v.cursor.y #[]) w.cols = false by
            rw [hgrid, hcols]; exact hjv)
        hps hun hua
    have hcg :
      pendingColAnsi v.cols v.grid v.cursor v.pen =
        pendingColAnsi p.cols p.grid v.cursor v.pen := by
      show _ = pendingColAnsi w.cols w.grid v.cursor v.pen
      rw [hcols, hgrid]
    rw [hbytes, feed_append w, feed_append w, feed_append w, feed_append w, ha, hb, hprep, hcg, hp]
    by_cases hbs : pendingColAnsi p.cols p.grid v.cursor v.pen = []
    · refine
        ⟨{ (anchored v w).modes with
            wrap := v.modes.wrap, insert := v.modes.insert },
          w.ends, w.sb.ends, ?_⟩
      rw [ite_eq_left hbs, pending_finish_feed v p rfl hps hun, ite_eq_right (fun h => h.2 hbs)]
      rfl
    · refine
        ⟨{ (anchored v w).modes with
            wrap := v.modes.wrap, insert := v.modes.insert },
          es, se, ?_⟩
      rw [ite_eq_right hbs,
        pending_finish_feed v
          { p with
            cursor := v.cursor, pen := v.pen, last := none, ends := es,
            sb := { p.sb with ends := se } }
          rfl hps hun,
        ite_eq_left ⟨hre, hbs⟩]
      rfl
  · have hbytes :
      outsideAnsi v =
        anchorAnsi v ++
          (rowMoveAnsi (anchorSlot v).cur.y v.cursor.y ++ csiNum (v.cursor.x + 1) 0x47) ++
          [0x0F] ++
          charsetAnsi v ++
          penSgr v.pen := by
      unfold outsideAnsi
      rw [ite_eq_left hout, ite_eq_right hre]
      simp only [List.append_assoc]
    have hsi :=
      shift_feed_eq false (w :=
        { anchored v w with
          cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, last := none })
        hps hun
    simp only [Bool.false_eq_true, ↓reduceIte] at hsi
    refine ⟨(anchored v w).modes, w.ends, w.sb.ends, ?_⟩
    rw [hbytes, feed_append w, feed_append w, feed_append w, feed_append w, ha, hb, hsi,
      charsetAnsi_feed_eq v
        { anchored v w with
          cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, shiftOut := false,
          last := none }
        rfl hps hun,
      penSgr_feed (v :=
        { anchored v w with
          cursor := { x := v.cursor.x, y := v.cursor.y, pending := false }, g0Line := v.g0Line,
          g1Line := v.g1Line, shiftOut := v.shiftOut, last := none })
        _ hps hun,
      ite_eq_right (fun h => hre h.1)]
    rfl

/-- A good state's region is the whole screen, or two rows or more on the screen. -/
theorem region_of_good {v : Vt} (hgv : Good v) :
    (v.top = 0 ∧ v.bot = v.rows - 1) ∨ (v.top < v.bot ∧ v.bot < v.rows) := by
  rcases hgv.region with h | h
  · exact Or.inr ⟨h, hgv.botLt⟩
  · exact
      Or.inl
        ⟨by
          have := hgv.topLe; have := hgv.botLt; omega, by
          have := hgv.botLt; omega⟩

/-- The active wrapper restores its temporary modes and charsets after the exact
margin repaint. Its only cursor change is the supplied pending cursor when the
guarded glyph can be emitted on a row that does not end joining (`endsJoining`); every other field
but how the rows and the history's rows end is given explicitly. Any other cursor is brought back
from its slot (`outsideAnsi`). -/
theorem cursorPendingAnsi_feed_eq (v w : Vt) (hg : Good w) (hr : Renderable w)
    (hcols : w.cols = v.cols) (hgrid : w.grid = v.grid)
    (hrow :
      (v.cursor.pending &&
            (!v.modes.origin ||
              (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
                v.top ≤ v.cursor.y &&
                v.cursor.y ≤ v.bot))) =
          true →
        v.cursor.y < w.rows →
          let row := if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1
          0 < row ∧ row ≤ 65535 ∧ (w.moveTo 0 (row - 1)).cursor.y = v.cursor.y)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ es se : Array End,
      w.feed (Terminal.Render.cursorPendingAnsi v) =
        if
            v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols &&
              (!v.modes.origin ||
                (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
                  v.top ≤ v.cursor.y &&
                  v.cursor.y ≤ v.bot)) then
          { w with
            cursor :=
              if
                  pendingAnsi v.cols v.grid v.cursor
                      (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen =
                    [] then
                w.cursor
              else v.cursor,
            modes :=
              { w.modes with
                wrap := v.modes.wrap, insert := v.modes.insert },
            g0Line := v.g0Line, g1Line := v.g1Line, shiftOut := v.shiftOut, pen := v.pen,
            last := none, ends := es, sb := { w.sb with ends := se } }
        else w.feed (outsideAnsi v) := by
  unfold cursorPendingAnsi
  split
  · rename_i hon
    have hjv : endsJoining (v.grid.getD v.cursor.y #[]) v.cols = false := by
      cases hje : endsJoining (v.grid.getD v.cursor.y #[]) v.cols
      · rfl
      · rw [hje] at hon
        simp at hon
    have hon' :
      (v.cursor.pending &&
          (!v.modes.origin ||
            (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
              v.top ≤ v.cursor.y &&
              v.cursor.y ≤ v.bot))) =
        true := by
      rw [hjv, Bool.not_false, Bool.and_true] at hon
      exact hon
    let a : Vt :=
      { w with
        modes :=
          { w.modes with
            wrap := true, insert := false },
        g0Line := false, g1Line := false, shiftOut := false, last := none }
    have hprep :
      w.feed
          (modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++
            [0x0F]) =
        a :=
      pending_prepare_feed w hps hun
    have hga : Good a := by
      rw [← hprep]; exact Good.feed _ hg
    have hra : Renderable a := renderable_congr hr rfl rfl rfl rfl rfl
    obtain ⟨es, se, hp⟩ :=
      pendingAnsi_feed_eq a v.cursor
        (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen hga hra rfl rfl
        rfl rfl (hrow hon')
        (fun _ =>
          show endsJoining (w.grid.getD v.cursor.y #[]) w.cols = false by
            rw [hgrid, hcols]; exact hjv)
        hps hun hua
    change
      a.feed
          (pendingAnsi w.cols w.grid v.cursor
            (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen) =
        _ at hp
    have hp' :
      a.feed
          (pendingAnsi v.cols v.grid v.cursor
            (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen) =
        if
            pendingAnsi v.cols v.grid v.cursor
                (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen =
              [] then
          a
        else
          { a with
            cursor := v.cursor, pen := v.pen, last := none, ends := es,
            sb := { a.sb with ends := se } } := by
      simpa only [← hcols, ← hgrid] using hp
    have hsplit :
      ∀ p f g h i j : Bytes,
        w.feed (p ++ f ++ g ++ h ++ i ++ j) = ((w.feed p).feed f).feed (g ++ h ++ i ++ j) := by
      intro p f g h i j
      simp only [feed_append]
    rw [hsplit, hprep, hp']
    by_cases hbs :
      pendingAnsi v.cols v.grid v.cursor
          (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen =
        []
    · simp only [hbs, ↓reduceIte]
      exact ⟨w.ends, w.sb.ends, pending_finish_feed v a rfl hps hun⟩
    · simp only [hbs, ↓reduceIte]
      exact
        ⟨es, se,
          pending_finish_feed v
            { a with
              cursor := v.cursor, pen := v.pen, last := none, ends := es,
              sb := { a.sb with ends := se } }
            rfl hps hun⟩
  · exact ⟨w.ends, w.sb.ends, rfl⟩

/-- Absolute pending addresses, including the rejected out-of-bounds case. -/
theorem pending_row_absolute (w : Vt) (cur : Cursor) (hg : Good w) (ho : w.modes.origin = false)
    (hy : cur.y < w.rows) :
    0 < cur.y + 1 ∧ cur.y + 1 ≤ 65535 ∧ (w.moveTo 0 (cur.y + 1 - 1)).cursor.y = cur.y := by
  refine
    ⟨by omega, by
      have := hg.rowsLe; omega, ?_⟩
  simp only [Vt.moveTo, ho, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel]
  omega

/-- The origin-relative row is used only when the source region was installed
and contains the cursor. No `Good` or grid hypothesis on the source is needed. -/
theorem pending_row_active (v w : Vt) (hg : Good w) (hrows : w.rows = v.rows)
    (ho : w.modes.origin = v.modes.origin)
    (hreg :
      (v.top = 0 ∧ v.bot = v.rows - 1) ∨ (v.top < v.bot ∧ v.bot < v.rows) →
        w.top = v.top ∧ w.bot = v.bot)
    (hon :
      (v.cursor.pending &&
          (!v.modes.origin ||
            (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
              v.top ≤ v.cursor.y &&
              v.cursor.y ≤ v.bot))) =
        true)
    (hy : v.cursor.y < w.rows) :
    let row := if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1
    0 < row ∧ row ≤ 65535 ∧ (w.moveTo 0 (row - 1)).cursor.y = v.cursor.y := by
  cases hv : v.modes.origin
  · simpa only [hv, Bool.false_eq_true, ↓reduceIte] using
      pending_row_absolute w v.cursor hg (ho.trans hv) hy
  · simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hon
    obtain ⟨ht, hb⟩ := hreg hon.2.1.1
    have hw : w.modes.origin = true := ho.trans hv
    simp only [↓reduceIte, Vt.moveTo, hw, ht, hb, Nat.add_sub_cancel]
    have := hg.rowsLe
    have := hon.2.1.2
    have := hon.2.2
    omega

/-- DECSC saves the complete cursor, including deferred wrap, the pen, origin mode and the
character sets, and, a sequence, clears REP's character. -/
theorem save_feed_eq (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (escSeq 0x37) =
      { w with
        saved := ⟨w.cursor, w.pen, w.modes.origin, w.g0Line, w.g1Line, w.shiftOut⟩,
        last := none } := by
  rw [show escSeq 0x37 = [0x1B, 0x37] from rfl,
    show w.feed [0x1B, 0x37] = (w.step 0x1B).step 0x37 from by simp [Vt.feed], esc_step_eq hg hu,
    step_of_esc_quiet (v := { w with pstate := .esc }) 0x37 rfl hu]
  have h :
    Vt.stepEsc { w with pstate := .esc } 0x37 =
      { w with saved := ⟨w.cursor, w.pen, w.modes.origin, w.g0Line, w.g1Line, w.shiftOut⟩ } := by
    simp [Vt.stepEsc, Vt.saveCursor, Vt.cursorSaved, ← hg,
      show fold (0x37 : UInt8) = 0x37 by decide]
  rw [h]
  exact settle_false (by exact hg) (by exact hu)

/-- A complete CSI sequence of two parameters clears REP's character, whatever the parameters:
its final byte returns the parser to ground. -/
theorem csiNum2_last (a b : Nat) (final : UInt8) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) {w : Vt}
    (hg : w.pstate = .ground) (hu : w.u8need = 0) : (w.feed (csiNum2 a b final)).last = none := by
  rw [show csiNum2 a b final = [0x1B, 0x5B] ++ (digits a ++ [0x3B] ++ digits b) ++ [final] from by
      unfold csiNum2 csiB; simp,
    feed_append, feed_append, keeps_csi_open hg hu]
  obtain ⟨s', hs', hsi⟩ :=
    csi_param_run_inter (digits a ++ [0x3B] ++ digits b) (v := { w with pstate := .csi {} }) (s :=
      {}) rfl hu (paramBytes_digits2 a b)
  rw [hs', show ∀ u : Vt, u.feed [final] = u.step final from fun _ => rfl,
    csi_final_step_eq final (v := { w with pstate := .csi s' }) (s := s') rfl hu (hsi.trans rfl) h1
      h2]

/-- **A cursor address writes the cursor, clears REP's character and does nothing else**, whatever
its parameters: the walk to the final byte moves only the parser state, and `CUP` only the
cursor. -/
theorem cup_frame (a b : Nat) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    ∃ c,
      w.feed (csiNum2 a b 0x48) =
        { w with
          cursor := c, last := none } := by
  obtain ⟨hp, -, he⟩ :=
    fixes_csiNum2 (π := fun u : Vt =>
      ({ u with
          cursor := {}, pstate := .ground, last := none } :
        Vt))
      (fun _ _ _ => rfl) a b 0x48 (by decide) (by decide)
      (fun u t => by rw [frame_csiDispatch_cup u t]) w hg hu
  have hl := csiNum2_last a b 0x48 (by decide) (by decide) hg hu
  refine ⟨(w.feed (csiNum2 a b 0x48)).cursor, ?_⟩
  generalize w.feed (csiNum2 a b 0x48) = w' at hp he hl ⊢
  cases w
  cases w'
  simp only [VtRec.mk.injEq] at he hp hg ⊢
  simp_all

/-- **A park changes only the cursor, origin mode and how the rows and the history's rows end, and
leaves the saved pen in effect**: it turns origin mode on with the saved one and clears REP's
character, on a receiver whose region is the whole screen, with ASCII charsets and replacement
mode, and the deferred-wrap repaint reprints an existing cell, which may change how rows end
(`marginEnds`, rule A), on a row that does not end joining (`endsJoining`) when the saved cursor
waits. No bound on the saved cursor is needed. -/
theorem parkAnsi_frame_pen (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (htop : w.top = 0) (hbot : w.bot = w.rows - 1)
    (hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ c es se,
      w.feed (parkAnsi w.cols w.grid sv) =
        { w with
          cursor := c, pen := sv.pen,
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
  have hw2 :
    w.feed ((if sv.origin then modeSet 6 true else []) ++ penSgr sv.pen) =
      { w with
        cursor := c1, modes := M, pen := sv.pen, last := none } := by
    rw [feed_append, hw1,
      penSgr_feed (v :=
        { w with
          cursor := c1, modes := M, last := l1 })
        sv.pen hps hun]
  obtain ⟨c3, hw3⟩ :=
    cup_frame (sv.cur.y + 1) (sv.cur.x + 1) (w :=
      { w with
        cursor := c1, modes := M, pen := sv.pen, last := none })
      hps hun
  have e3 :
    w.feed
        ((if sv.origin then modeSet 6 true else []) ++ penSgr sv.pen ++
          csiNum2 (sv.cur.y + 1) (sv.cur.x + 1) 0x48) =
      { w with
        cursor := c3, modes := M, pen := sv.pen, last := none } := by
    rw [feed_append, hw2, hw3]
  have g3 :
    Good
      { w with
        cursor := c3, modes := M, pen := sv.pen, last := none } :=
    e3 ▸ Good.feed _ hg
  have r3 :
    Renderable
      { w with
        cursor := c3, modes := M, pen := sv.pen, last := none } :=
    e3 ▸ renderable_feed hr _
  have hMins : M.insert = false := by
    rw [← hm]; split <;> exact hins
  have hMwrap : M.wrap = true := by
    rw [← hm]; split <;> exact hwrap
  have hrowsLe := hg.rowsLe
  obtain ⟨es, se, he⟩ :=
    pendingAnsi_feed_eq
      { w with
        cursor := c3, modes := M, pen := sv.pen, last := none }
      sv.cur (sv.cur.y + 1) sv.pen g3 r3 h0 h1 hMins hMwrap
      (fun hy => by
        refine
          ⟨by omega, by
            dsimp only at hy; omega, ?_⟩
        dsimp only at hy ⊢
        unfold Vt.moveTo
        by_cases hM : M.origin <;> simp [hM, htop, hbot] <;> omega)
      hj hps hun hua
  rw [show
      parkAnsi w.cols w.grid sv =
        (if sv.origin then modeSet 6 true else []) ++ penSgr sv.pen ++
          csiNum2 (sv.cur.y + 1) (sv.cur.x + 1) 0x48 ++
          pendingAnsi w.cols w.grid sv.cur (sv.cur.y + 1) sv.pen
      from rfl,
    feed_append, e3]
  rw [he]
  split
  · exact ⟨c3, _, _, rfl⟩
  · exact ⟨sv.cur, es, se, rfl⟩

/-- **A park changes only the cursor, the pen, origin mode and how the rows and the history's rows
end**: `parkAnsi_frame_pen`, with the pen it leaves in effect left open. -/
theorem parkAnsi_frame (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (htop : w.top = 0) (hbot : w.bot = w.rows - 1)
    (hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ c p es se,
      w.feed (parkAnsi w.cols w.grid sv) =
        { w with
          cursor := c, pen := p,
          modes := if sv.origin then { w.modes with origin := true } else w.modes, last := none,
          ends := es, sb := { w.sb with ends := se } } := by
  obtain ⟨c, es, se, h⟩ := parkAnsi_frame_pen w sv hg hr h0 h1 hins hwrap htop hbot hj hps hun hua
  exact ⟨c, sv.pen, es, se, h⟩

/-- A cursor without its wait where its row ends joining (`unjoined`) waits only on a row that does
not end joining. -/
theorem unjoined_rearms (cols : Nat) (grid : Array Row) (s : Saved) :
    (unjoined cols grid s).cur.pending = true →
      endsJoining (grid.getD (unjoined cols grid s).cur.y #[]) cols = false := by
  unfold unjoined
  split
  · intro h
    simp at h
  · rename_i h
    intro hp
    cases he : endsJoining (grid.getD s.cur.y #[]) cols
    · rfl
    · exact absurd (by simp only [hp, he, Bool.and_self]) h

theorem mmap_id_save : MMap id (escSeq 0x37) := by
  intro w hg hu
  rw [save_feed_eq w hg hu]
  exact ⟨hg, hu, rfl⟩

theorem mmap_id_hts : MMap id (escSeq 0x48) := by
  intro w hg hu
  rw [show escSeq 0x48 = [0x1B, 0x48] from rfl,
    show w.feed [0x1B, 0x48] = (w.step 0x1B).step 0x48 from by simp [Vt.feed], esc_step_eq hg hu,
    step_of_esc_quiet (v := { w with pstate := .esc }) 0x48 rfl hu]
  exact ⟨rfl, hu, rfl⟩

/-- Bytes that write at most the character sets, the shift state, the saved slot and REP's
character, from a quiet emulator. -/
def CsFrame (bs : Bytes) : Prop :=
  ∀ X : Vt,
    X.pstate = .ground →
      X.u8need = 0 →
      ∃ g0 g1 so sv l,
        X.feed bs =
          { X with
            g0Line := g0, g1Line := g1, shiftOut := so, saved := sv, last := l }

/-- No bytes write nothing. -/
theorem CsFrame.nil : CsFrame [] := fun X _ _ =>
  ⟨X.g0Line, X.g1Line, X.shiftOut, X.saved, X.last, rfl⟩

/-- Two such runs make one. -/
theorem CsFrame.append {a b : Bytes} (ha : CsFrame a) (hb : CsFrame b) : CsFrame (a ++ b) := by
  intro X hg hu
  obtain ⟨g0, g1, so, sv, l, hx⟩ := ha X hg hu
  obtain ⟨g0', g1', so', sv', l', hy⟩ :=
    hb
      { X with
        g0Line := g0, g1Line := g1, shiftOut := so, saved := sv, last := l }
      hg hu
  exact ⟨g0', g1', so', sv', l', by rw [feed_append, hx, hy]⟩

/-- Either of two such runs is one. -/
theorem CsFrame.ite {c : Prop} [Decidable c] {a b : Bytes} (ha : CsFrame a) (hb : CsFrame b) :
    CsFrame (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A designation writes a character set. -/
theorem csFrame_escCharset (i b : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ b)
    (hhi : b ≤ 0x7E) : CsFrame (escCharset i b) := by
  intro X hg hu
  rw [charset_feed_eq i b hi hlo hhi hg hu]
  by_cases h : (i == 0x28) = true
  · rw [ite_eq_left h]
    exact ⟨_, _, _, _, _, rfl⟩
  · rw [ite_eq_right h]
    exact ⟨_, _, _, _, _, rfl⟩

/-- SO writes the shift state. -/
theorem csFrame_so : CsFrame [0x0E] := fun _ hg hu => ⟨_, _, _, _, _, shift_feed_eq true hg hu⟩

/-- SI writes the shift state. -/
theorem csFrame_si : CsFrame [0x0F] := fun _ hg hu => ⟨_, _, _, _, _, shift_feed_eq false hg hu⟩

/-- DECSC writes the saved slot. -/
theorem csFrame_save : CsFrame (escSeq 0x37) := by
  intro X hg hu
  exact ⟨_, _, _, _, _, save_feed_eq X hg hu⟩

/-- The save that carries a parked cursor's character sets writes no more than they do. -/
theorem csFrame_charsetsAround (s : Saved) : CsFrame (charsetsAround s (escSeq 0x37)) := by
  have hd0 := csFrame_escCharset 0x28 0x30 (Or.inl rfl) (by decide) (by decide)
  have hd1 := csFrame_escCharset 0x29 0x30 (Or.inr rfl) (by decide) (by decide)
  have ha0 := csFrame_escCharset 0x28 0x42 (Or.inl rfl) (by decide) (by decide)
  have ha1 := csFrame_escCharset 0x29 0x42 (Or.inr rfl) (by decide) (by decide)
  unfold charsetsAround
  exact
    CsFrame.ite
      (((((((CsFrame.ite hd0 CsFrame.nil).append (CsFrame.ite hd1 CsFrame.nil)).append
                        (CsFrame.ite csFrame_so CsFrame.nil)).append
                    csFrame_save).append
                ha0).append
            ha1).append
        csFrame_si)
      csFrame_save

/-- **A park and its save change only the cursor, the saved slot, the character sets, how the rows
and the history's rows end and REP's character, and leave the saved pen in effect**, on a receiver
in the paint's state whose row of a saved cursor that waits does not end joining: the park turns
origin mode on with the saved one, and the reset after `ESC 7` turns it off again. -/
theorem parkSave_frame (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false) (htop : w.top = 0)
    (hbot : w.bot = w.rows - 1)
    (hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0) :
    ∃ c s g0 g1 so l es se,
      w.feed (parkAnsi w.cols w.grid sv ++ charsetsAround sv (escSeq 0x37) ++ originOffAnsi sv) =
        { w with
          cursor := c, pen := sv.pen, saved := s, g0Line := g0, g1Line := g1, shiftOut := so,
          last := l, ends := es, sb := { w.sb with ends := se } } := by
  obtain ⟨c, es, se, hpk⟩ := parkAnsi_frame_pen w sv hg hr h0 h1 hins hwrap htop hbot hj hps hun hua
  generalize hM : (if sv.origin then { w.modes with origin := true } else w.modes) = M at hpk
  obtain ⟨g0, g1, so, s, l, hcs⟩ :=
    csFrame_charsetsAround sv
      { w with
        cursor := c, pen := sv.pen, modes := M, last := none, ends := es,
        sb := { w.sb with ends := se } }
      hps hun
  rw [feed_append, feed_append, hpk, hcs]
  have hmeq : ({ w.modes with origin := false } : Modes) = w.modes := by rw [← ho]
  unfold originOffAnsi
  cases hs : sv.origin
  · rw [hs] at hM
    simp only [Bool.false_eq_true, ↓reduceIte] at hM ⊢
    subst hM
    exact ⟨c, s, g0, g1, so, l, es, se, rfl⟩
  · rw [hs] at hM
    simp only [↓reduceIte] at hM ⊢
    subst hM
    rw [modeSet_feed_eq 6 false (by decide) (by decide) ?hg ?hu]
    · simp only [Vt.setMode, Vt.moveTo, Bool.false_eq_true, ↓reduceIte, ← hps]
      rw [hmeq]
      exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    · exact hps
    · exact hun

/-- Whether the row holds back the cell at column `x`, left of column `t`. -/
def heldLeft (row : Row) (t x : Nat) : Bool := heldBack row x && decide (x < t)

/-- Whether `erasedTo row b t` erases column `x`: a cell the row holds back left of `t`, or its
shadow. -/
def heldErased (row : Row) (t x : Nat) : Bool :=
  heldLeft row t x || x != 0 && heldLeft row t (x - 1)

/-- The row with each cell it holds back left of column `t`, and that cell's shadow, the cell `b`:
what the erase before a joining row's park leaves of it while its held cells are written again. -/
def erasedTo (row : Row) (b : Cell) (t : Nat) : Row :=
  Array.ofFn (n := row.size) fun x => if heldErased row t x.val then b else row.at x.val

/-- One step of `heldAnsi`: move to the held cell's column, set its pen, and write it. -/
def restoreStep (row : Row) (acc : Bytes × Pen) (x : Nat) : Bytes × Pen :=
  (acc.1 ++ csiNum (x + 1) 0x47 ++
      (if (row.at x).pen == acc.2 then [] else penSgr (row.at x).pen) ++
      cellText (row.at x),
    (row.at x).pen)

/-- `heldAnsi` as the fold of `restoreStep`. -/
theorem heldAnsi_restore (row : Row) (p : Pen) :
    heldAnsi row p =
      ((List.range row.size).reverse.filter (heldBack row)).foldl (restoreStep row) ([], p) := rfl

/-- `restoreStep`'s fold appends to the bytes before it, and reads only their pen. -/
theorem restoreStep_fold (row : Row) :
    ∀ (L : List Nat) (acc : Bytes × Pen),
      (L.foldl (restoreStep row) acc).1 = acc.1 ++ (L.foldl (restoreStep row) ([], acc.2)).1
  | [], acc => by simp
  | x :: L, acc => by
    have h0 := restoreStep_fold row L (restoreStep row acc x)
    have h1 := restoreStep_fold row L (restoreStep row ([], acc.2) x)
    have hb : (restoreStep row acc x).1 = acc.1 ++ (restoreStep row ([], acc.2) x).1 := by
      simp only [restoreStep, List.nil_append, List.append_assoc]
    have hq : (restoreStep row acc x).2 = (restoreStep row ([], acc.2) x).2 := rfl
    rw [List.foldl_cons, List.foldl_cons, h0, h1, hb, hq, List.append_assoc]

/-- `erasedTo` keeps a row's length. -/
theorem size_erasedTo (row : Row) (b : Cell) (t : Nat) : (erasedTo row b t).size = row.size := by
  unfold erasedTo
  exact Array.size_ofFn

/-- The cell `erasedTo` holds at a column of the row: `b` where `heldErased` says so, else the
row's. -/
theorem at_erasedTo {row : Row} {b : Cell} {t x : Nat} (hx : x < row.size) :
    (erasedTo row b t).at x = if heldErased row t x then b else row.at x := by
  have hs : x < (erasedTo row b t).size := by
    rw [size_erasedTo]; exact hx
  show (erasedTo row b t).getD x default = _
  rw [Array.getD, dite_eq_left hs]
  exact Array.getElem_ofFn hs

/-- A cell `erasedTo` keeps. -/
theorem at_erasedTo_of_false {row : Row} {b : Cell} {t x : Nat} (h : heldErased row t x = false) :
    (erasedTo row b t).at x = row.at x := by
  by_cases hx : x < row.size
  · rw [at_erasedTo hx]
    exact
      ite_eq_right
        (by
          rw [h]; decide)
  · rw [at_of_size_le (erasedTo row b t) x
        (by
          rw [size_erasedTo]; omega),
      at_of_size_le row x (by omega)]

/-- A cell `erasedTo` erases. -/
theorem at_erasedTo_of_true {row : Row} {b : Cell} {t x : Nat} (hx : x < row.size)
    (h : heldErased row t x = true) : (erasedTo row b t).at x = b := by
  rw [at_erasedTo hx]
  exact ite_eq_left h

/-- `erasedTo row b 0` is the row. -/
theorem erasedTo_zero (row : Row) (b : Cell) : erasedTo row b 0 = row :=
  PendingGlyph.row_ext (size_erasedTo row b 0) fun _ =>
    at_erasedTo_of_false
      (by
        unfold heldErased heldLeft; simp)

/-- Raising `erasedTo`'s bound past `t` changes only the cell at `t` and its shadow, and those only
when the row holds `t` back. -/
theorem at_erasedTo_succ {row : Row} {b : Cell} {t j : Nat}
    (h : (j ≠ t ∧ j ≠ t + 1) ∨ heldBack row t = false) :
    (erasedTo row b (t + 1)).at j = (erasedTo row b t).at j := by
  have hs : ∀ x, (x ≠ t ∨ heldBack row t = false) → heldLeft row (t + 1) x = heldLeft row t x := by
    intro x hx
    unfold heldLeft
    by_cases hxt : x = t
    · rw [hxt, hx.resolve_left fun h => h hxt, Bool.false_and, Bool.false_and]
    · by_cases hlt : x < t
      · rw [decide_eq_true hlt, decide_eq_true (show x < t + 1 by omega)]
      · rw [decide_eq_false hlt, decide_eq_false (show ¬x < t + 1 by omega)]
  have hb : heldErased row (t + 1) j = heldErased row t j := by
    unfold heldErased
    rcases h with ⟨h0, h1⟩ | h
    · rw [hs j (Or.inl h0), hs (j - 1) (Or.inl (by omega))]
    · rw [hs j (Or.inr h), hs (j - 1) (Or.inr h)]
  by_cases hj : j < row.size
  · rw [at_erasedTo (t := t + 1) hj, at_erasedTo (t := t) hj, hb]
  · rw [at_of_size_le (erasedTo row b (t + 1)) j
        (by
          rw [size_erasedTo]; omega),
      at_of_size_le (erasedTo row b t) j
        (by
          rw [size_erasedTo]; omega)]

/-- Past a cell the row does not hold back, raising `erasedTo`'s bound changes nothing. -/
theorem erasedTo_succ_of_false {row : Row} {b : Cell} {t : Nat} (h : heldBack row t = false) :
    erasedTo row b (t + 1) = erasedTo row b t :=
  PendingGlyph.row_ext (by rw [size_erasedTo, size_erasedTo]) fun _ => at_erasedTo_succ (Or.inr h)

/-- A cell the row holds back has two columns of the row after it. -/
theorem heldBack_lt {cols : Nat} {row : Row} {t : Nat} (hrow : RowOk cols row)
    (ht : heldBack row t = true) : t + 2 < cols := by
  rcases Nat.lt_or_ge (t + 2) cols with h | h
  · exact h
  · rw [heldBack_of_size_le (row := row) (x := t)
        (by
          rw [hrow.size]; exact h)] at ht
    exact absurd ht (by decide)

/-- A cell the row holds back, and its shadow, are as the row has them in `erasedTo row b t`. -/
theorem erasedTo_self {cols : Nat} {row : Row} (b : Cell) {t : Nat} (hrow : RowOk cols row)
    (ht : heldBack row t = true) :
    (erasedTo row b t).at t = row.at t ∧ (erasedTo row b t).at (t + 1) = row.at (t + 1) := by
  have hlt : decide (t < t) = false := decide_eq_false (Nat.lt_irrefl t)
  have hlt1 : decide (t + 1 < t) = false := decide_eq_false (by omega)
  have hb1 : t = 0 ∨ heldBack row (t - 1) = false := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · exact Or.inl h0
    · refine Or.inr (heldBack_of_width fun hw => ?_)
      have hsh := (hrow.pairs (t - 1)).1 hw
      rw [show t - 1 + 1 = t by omega] at hsh
      have hw0 : (row.at t).width = 0 := (congrArg Cell.width hsh).trans rfl
      rw [width_of_heldBack ht] at hw0
      exact absurd hw0 (by decide)
  refine ⟨at_erasedTo_of_false ?_, at_erasedTo_of_false ?_⟩
  · unfold heldErased heldLeft
    rw [hlt, Bool.and_false, Bool.false_or]
    rcases hb1 with h0 | h0
    · subst h0; rfl
    · rw [h0, Bool.false_and, Bool.and_false]
  · unfold heldErased heldLeft
    rw [hlt1, Bool.and_false, Bool.false_or, Nat.add_sub_cancel, hlt, Bool.and_false,
      Bool.and_false]

/-- Erasing the cell the row holds back at `t`, and its shadow, raises `erasedTo`'s bound past
`t`. -/
theorem erasedTo_succ_erase {row : Row} {b : Cell} {t : Nat} (ht : heldBack row t = true)
    (hs : t + 1 < row.size) :
    ((erasedTo row b t).setIfInBounds t b).setIfInBounds (t + 1) b = erasedTo row b (t + 1) := by
  have hsz : (erasedTo row b t).size = row.size := size_erasedTo row b t
  have h0 : heldErased row (t + 1) t = true := by
    unfold heldErased heldLeft
    rw [ht, decide_eq_true (show t < t + 1 by omega), Bool.true_and, Bool.true_or]
  have h1 : heldErased row (t + 1) (t + 1) = true := by
    unfold heldErased heldLeft
    rw [Nat.add_sub_cancel, ht, decide_eq_true (show t < t + 1 by omega), Bool.true_and,
      show (t + 1 != 0) = true from bne_iff_ne.mpr (by omega), Bool.true_and, Bool.or_true]
  refine PendingGlyph.row_ext (by simp only [Array.size_setIfInBounds, size_erasedTo]) fun j => ?_
  by_cases hj1 : j = t + 1
  · rw [hj1, at_erasedTo_of_true hs h1]
    exact
      getD_set_self _ _ _ _
        (by
          rw [Array.size_setIfInBounds, hsz]; exact hs)
  · refine (getD_set_ne _ _ _ _ _ hj1).trans ?_
    by_cases hj0 : j = t
    · rw [hj0, at_erasedTo_of_true (by omega) h0]
      exact
        getD_set_self _ _ _ _
          (by
            rw [hsz]; omega)
    · exact (getD_set_ne _ _ _ _ _ hj0).trans (at_erasedTo_succ (Or.inl ⟨hj0, hj1⟩)).symm

/-- Writing the cell the row holds back at `t`, and its shadow, again lowers `erasedTo`'s bound
to `t`. -/
theorem erasedTo_restore {cols : Nat} {row : Row} {b : Cell} {t : Nat} (hrow : RowOk cols row)
    (ht : heldBack row t = true) :
    ((erasedTo row b (t + 1)).setIfInBounds t (row.at t)).setIfInBounds (t + 1) (row.at (t + 1)) =
      erasedTo row b t := by
  have hlt := heldBack_lt hrow ht
  have hsz : (erasedTo row b (t + 1)).size = cols := by rw [size_erasedTo, hrow.size]
  obtain ⟨hs0, hs1⟩ := erasedTo_self b hrow ht
  refine PendingGlyph.row_ext (by simp only [Array.size_setIfInBounds, size_erasedTo]) fun j => ?_
  by_cases hj1 : j = t + 1
  · rw [hj1, hs1]
    exact
      getD_set_self _ _ _ _
        (by
          rw [Array.size_setIfInBounds, hsz]; omega)
  · refine (getD_set_ne _ _ _ _ _ hj1).trans ?_
    by_cases hj0 : j = t
    · rw [hj0, hs0]
      exact
        getD_set_self _ _ _ _
          (by
            rw [hsz]; omega)
    · exact (getD_set_ne _ _ _ _ _ hj0).trans (at_erasedTo_succ (Or.inl ⟨hj0, hj1⟩))

/-- A cell of `erasedTo` other than one column wide is one it keeps, when `b` is one column
wide. -/
theorem kept_of_erasedTo {row : Row} {b : Cell} {t x : Nat} (hb : b.width = 1)
    (hw : ((erasedTo row b t).at x).width ≠ 1) : heldErased row t x = false := by
  cases hc : heldErased row t x
  · rfl
  · by_cases hs : x < row.size
    · rw [at_erasedTo_of_true hs hc, hb] at hw
      exact (hw rfl).elim
    · rw [at_of_size_le (erasedTo row b t) x
          (by
            rw [size_erasedTo]; omega)] at hw
      exact (hw rfl).elim

/-- **`erasedTo` keeps a row's pairs whole** when `b` is one column wide: a held cell and its
shadow become two cells `b`, and every other pair stays. -/
theorem pairs_erasedTo {row : Row} {b : Cell} (t : Nat) (hpairs : ∀ x, PairOk row x)
    (hb : b.width = 1) (x : Nat) : PairOk (erasedTo row b t) x := by
  refine ⟨fun h2 => ?_, fun h0 => ?_⟩
  · have hx : heldErased row t x = false :=
      kept_of_erasedTo hb
        (by
          rw [h2]; decide)
    have hx' : (heldLeft row t x || x != 0 && heldLeft row t (x - 1)) = false := hx
    rw [at_erasedTo_of_false hx] at h2 ⊢
    have hn : heldLeft row t x = false := (Bool.or_eq_false_iff.mp hx').1
    have h1 : heldErased row t (x + 1) = false := by
      unfold heldErased
      rw [Nat.add_sub_cancel, hn, Bool.and_false, Bool.or_false]
      unfold heldLeft
      rw [heldBack_of_width (row := row) (x := x + 1)
          (by
            rw [(hpairs x).1 h2]; exact (show (0 : Nat) ≠ 2 by decide)),
        Bool.false_and]
    rw [at_erasedTo_of_false h1]
    exact (hpairs x).1 h2
  · have hx : heldErased row t x = false :=
      kept_of_erasedTo hb
        (by
          rw [h0]; decide)
    have hx' : (heldLeft row t x || x != 0 && heldLeft row t (x - 1)) = false := hx
    rw [at_erasedTo_of_false hx] at h0
    obtain ⟨hne, h2⟩ := (hpairs x).2 h0
    refine ⟨hne, ?_⟩
    have hb1 : heldLeft row t (x - 1) = false := by
      have h := (Bool.or_eq_false_iff.mp hx').2
      rw [show (x != 0) = true from bne_iff_ne.mpr hne, Bool.true_and] at h
      exact h
    have h1 : heldErased row t (x - 1) = false := by
      unfold heldErased
      rw [hb1, Bool.false_or]
      by_cases hx1 : x - 1 = 0
      · rw [hx1, show (0 != 0) = false from rfl, Bool.false_and]
      · have hw2 : (row.at (x - 1 - 1)).width ≠ 2 := by
          intro h22
          have hsh := (hpairs (x - 1 - 1)).1 h22
          rw [show x - 1 - 1 + 1 = x - 1 by omega] at hsh
          rw [hsh] at h2
          exact absurd h2 (show (0 : Nat) ≠ 2 by decide)
        unfold heldLeft
        rw [heldBack_of_width hw2, Bool.false_and, Bool.and_false]
    rw [at_erasedTo_of_false h1]
    exact h2

/-- The last two columns of a row that ends joining are none `erasedTo` erases: the cell before
them is a shadow, and neither holds a cell the row holds back. -/
theorem heldErased_tail {cols : Nat} {row : Row} (t : Nat) (hrow : RowOk cols row)
    (hJ : endsJoining row cols = true) {j : Nat} (hj : cols - 2 ≤ j) :
    heldErased row t j = false := by
  unfold endsJoining at hJ
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hJ
  obtain ⟨⟨⟨⟨h4, -⟩, h3⟩, -⟩, -⟩ := hJ
  have hsz := hrow.size
  have hb0 : heldBack row j = false := heldBack_of_size_le (row := row) (x := j) (by omega)
  have hb1 : heldBack row (j - 1) = false := by
    by_cases hj2 : j = cols - 2
    · apply heldBack_of_width
      rw [show j - 1 = cols - 3 by omega, h3]
      decide
    · exact heldBack_of_size_le (row := row) (x := j - 1) (by omega)
  unfold heldErased heldLeft
  simp only [hb0, hb1, Bool.false_and, Bool.and_false, Bool.false_or]

/-- A row that ends joining stops doing so once `erasedTo` erases the cells it holds back, with
an erased cell that is no regional indicator: the flag's first half is one of them. -/
theorem endsJoining_erasedTo {cols : Nat} {row : Row} (b : Cell) (hrow : RowOk cols row)
    (hbr : Ref.regional b.base = false) (hJ : endsJoining row cols = true) :
    endsJoining (erasedTo row b row.size) cols = false := by
  have hJ' := hJ
  unfold endsJoining at hJ'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hJ'
  obtain ⟨⟨⟨⟨h4, hr2⟩, h3⟩, hr4⟩, hm4⟩ := hJ'
  have hsz := hrow.size
  have hw4 : (row.at (cols - 4)).width = 2 := by
    have h := ((hrow.pairs (cols - 3)).2 h3).2
    rwa [show cols - 3 - 1 = cols - 4 by omega] at h
  have hw2 : (row.at (cols - 2)).width ≠ 0 := by
    intro h0
    have h := ((hrow.pairs (cols - 2)).2 h0).2
    rw [show cols - 2 - 1 = cols - 3 by omega, h3] at h
    exact absurd h (by decide)
  have hheld : heldBack row (cols - 4) = true := by
    rw [heldBack_eq, show cols - 4 + 2 = cols - 2 by omega, hw4, hr4, hm4, hr2]
    simp [hw2]
  have he : heldErased row row.size (cols - 4) = true := by
    unfold heldErased heldLeft
    rw [hheld, Bool.true_and, decide_eq_true (show cols - 4 < row.size by omega), Bool.true_or]
  unfold endsJoining
  rw [at_erasedTo_of_true (by omega) he, hbr]
  simp

/-- No row is ends joining that holds no cell. -/
theorem endsJoining_empty (cols : Nat) : endsJoining #[] cols = false := by
  unfold endsJoining
  rw [at_of_size_le #[] (cols - 2) (Nat.zero_le _)]
  have h : Ref.regional (default : Cell).base = false := by decide
  simp only [h, Bool.and_false, Bool.false_and]

/-- `pendingAnsi` reads of the grid its size, and of the cursor's row its size and its last two
columns. -/
theorem pendingAnsi_congr (cols : Nat) (G G' : Array Row) (cur : Cursor) (r : Nat) (pen : Pen)
    (hs : G'.size = G.size) (hz : (G'.getD cur.y #[]).size = (G.getD cur.y #[]).size)
    (hc : ∀ j, cols - 2 ≤ j → (G'.getD cur.y #[]).at j = (G.getD cur.y #[]).at j) :
    pendingAnsi cols G' cur r pen = pendingAnsi cols G cur r pen := by
  unfold pendingAnsi
  dsimp only
  by_cases hx : cur.x + 1 = cols
  · rw [hs, hz, hc cur.x (by omega)]
    generalize hX : (if ((G.getD cur.y #[]).at cur.x).width == 0 then cur.x - 1 else cur.x) = X
    have hX2 : cols - 2 ≤ X := by
      rw [← hX]; split <;> omega
    rw [hc X hX2]
  · simp only [beq_false_of_ne hx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `parkAnsi` reads the grid as `pendingAnsi` does (`pendingAnsi_congr`). -/
theorem parkAnsi_congr (cols : Nat) (G G' : Array Row) (s : Saved) (hs : G'.size = G.size)
    (hz : (G'.getD s.cur.y #[]).size = (G.getD s.cur.y #[]).size)
    (hc : ∀ j, cols - 2 ≤ j → (G'.getD s.cur.y #[]).at j = (G.getD s.cur.y #[]).at j) :
    parkAnsi cols G' s = parkAnsi cols G s := by
  unfold parkAnsi
  rw [pendingAnsi_congr cols G G' s.cur (s.cur.y + 1) s.pen hs hz hc]

/-- **`ECH` as a state equation**: feeding it erases from the cursor on (`eraseChars`), drops the
cursor's hold and its wrap and REP's character, and changes nothing else. -/
theorem ech_feed_eq {v : Vt} (n : Nat) (hg : v.pstate = .ground) (hu : v.u8need = 0) (hn : 0 < n)
    (hlt : n < 65535) :
    v.feed (csiNum n 0x58) =
      { v with
        grid := (v.eraseChars n).grid,
        cursor :=
          { v.cursor with
            pending := false, armed := false },
        last := none, ends := (v.eraseChars n).ends,
        sb := { v.sb with ends := (v.eraseChars n).sb.ends } } := by
  rw [show csiNum n 0x58 = [0x1B, 0x5B] ++ (digits n ++ [(0x58 : UInt8)]) from by
      simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq n 0x58 (by decide) (by decide) (v := { v with pstate := .csi {} }) rfl hu rfl
      rfl (by decide),
    show min n 65535 = n from by omega]
  change
    {
        (Vt.eraseChars { v with pstate := .csi { cur := n, haveCur := true } }
            (({ params := #[(n, false)] } : CsiState).arg 0 1)).clearPending with
        pstate := .ground, last := none } =
      _
  rw [arg_of_one_of 1 rfl, ite_eq_right (by omega), hg]
  rfl

/-- `ECH 2` at column `x` of row `y`, whose row is `R`, erases `x` and `x + 1` with the erased
cell `b`, when the row it leaves is paired. -/
theorem ech_pair_grid (u : Vt) (G : Array Row) (R : Row) (b : Cell) (x y : Nat)
    (hcx : u.cursor.x = x) (hcy : u.cursor.y = y) (hG : u.grid = G.setIfInBounds y R)
    (hgs : y < G.size) (hx : x + 2 ≤ u.cols) (hb : Cell.erased u.pen = b)
    (hpair : ∀ j, PairOk ((R.setIfInBounds x b).setIfInBounds (x + 1) b) j) :
    (u.eraseChars 2).grid = G.setIfInBounds y ((R.setIfInBounds x b).setIfInBounds (x + 1) b) := by
  have he : u.eraseChars 2 = u.eraseRowSpan y x (x + 2) := by
    show u.eraseRowSpan u.cursor.y u.cursor.x (min (u.cursor.x + 2) u.cols) = _
    rw [hcx, hcy, Nat.min_eq_left hx]
  rw [he, eraseRowSpan_eq, grid_unpadAbove]
  show
    u.grid.setIfInBounds y
        ((List.range (x + 2 - x)).foldl
            (fun (r : Row) i => r.setIfInBounds (x + i) (Cell.erased u.pen)) (u.getRow y)).mend =
      _
  rw [Nat.add_sub_cancel_left, PendingGlyph.getRow_of_grid hG hgs, hb]
  show u.grid.setIfInBounds y (Row.mend ((R.setIfInBounds x b).setIfInBounds (x + 1) b)) = _
  rw [mend_of_pairOk hpair, hG, Array.setIfInBounds_setIfInBounds]

/-- `setCol` to a column of the screen moves the cursor there and drops its hold and its wrap. -/
theorem setCol_eq_of_lt (v : Vt) (x : Nat) (h : x < v.cols) :
    v.setCol x =
      { v with
        cursor :=
          { v.cursor with
            x := x, pending := false, armed := false } } := by
  unfold Vt.setCol
  rw [Nat.min_eq_left (by omega)]

/-- `CUP` to a cell of the screen, with origin mode off, moves the cursor there and changes
nothing else but REP's character. -/
theorem cup_origin_off (u : Vt) (x y : Nat) (ho : u.modes.origin = false) (hps : u.pstate = .ground)
    (hun : u.u8need = 0) (hx : x < u.cols) (hy : y < u.rows) (hcl : u.cols ≤ 1000)
    (hrl : u.rows ≤ 1000) :
    u.feed (csiNum2 (y + 1) (x + 1) 0x48) =
      { u with
        cursor := { x := x, y := y, pending := false }, last := none } := by
  rw [cup_feed_eq (y + 1) (x + 1) (by omega) (by omega) (by omega) (by omega) hps hun]
  have h1 : min x (u.cols - 1) = x := Nat.min_eq_left (by omega)
  have h2 : min y (u.rows - 1) = y := Nat.min_eq_left (by omega)
  simp only [Vt.moveTo, ho, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.zero_add, h1,
    h2]

/-- `CUP` to the first column of a row of the screen, with origin mode off (`cup_origin_off`). -/
theorem cup_col_one (u : Vt) (y : Nat) (ho : u.modes.origin = false) (hps : u.pstate = .ground)
    (hun : u.u8need = 0) (hpos : 1 ≤ u.cols) (hy : y < u.rows) (hcl : u.cols ≤ 1000)
    (hrl : u.rows ≤ 1000) :
    u.feed (csiNum2 (y + 1) 1 0x48) =
      { u with
        cursor := { x := 0, y := y, pending := false }, last := none } :=
  cup_origin_off u 0 y ho hps hun (by omega) hy hcl hrl

/-- A print's advance that stays inside the row moves the cursor on and drops a pending wrap. -/
theorem printAdvance_lt (v : Vt) (n : Nat) (h : v.cursor.x + n < v.cols) :
    v.printAdvance n =
      { v with
        cursor :=
          { v.cursor with
            x := v.cursor.x + n, pending := false, armed := false },
        ends := (v.printEnds n).ends } := by
  unfold Vt.printAdvance
  dsimp only
  rw [ite_eq_right (by omega)]

/-- The list of the first `n + 1` columns, from the right. -/
theorem range_succ_reverse (n : Nat) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- A regional indicator prints as itself under any character sets. -/
theorem printChar_regional (v : Vt) {ch : Char} (h : Ref.regional ch = true) :
    v.printChar ch = ch := by
  have hr : 0x1F1E6 ≤ ch.toNat ∧ ch.toNat ≤ 0x1F1FF := by
    unfold Ref.regional at h
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  unfold Vt.printChar
  rw [decGraphic_high ch (by omega), ite_self, printableChar_id_of_emittable (emittable_regional h)]

/-- **A held cell written again joins nothing**: on the row with each cell held back up to it
erased, the cell before the cursor is erased, or a shadow of a cell the row does not hold back,
or one column wide, so no regional indicator without marks is there for a flag to join. -/
theorem joinsFlag_held (U : Vt) (G : Array Row) {cols : Nat} (row : Row) (b : Cell) (t y : Nat)
    (hrow : RowOk cols row) (hbr : Ref.regional b.base = false) (hbw : b.width = 1)
    (ht : heldBack row t = true) (hG : U.grid = G.setIfInBounds y (erasedTo row b (t + 1)))
    (hgs : y < G.size) (hx : U.cursor.x = t) (hy : U.cursor.y = y) (hp : U.cursor.pending = false) :
    U.joinsFlag (row.at t).base = false := by
  have hlt := heldBack_lt hrow ht
  have hsz := hrow.size
  have hcell : ∀ j, U.getCell j U.cursor.y = (erasedTo row b (t + 1)).at j := by
    intro j
    show (U.getRow U.cursor.y).getD j default = (erasedTo row b (t + 1)).getD j default
    rw [hy, PendingGlyph.getRow_of_grid hG hgs]
  have key : ∀ a e c d : Bool, (c && d) = false → (a && e && c && d) = false := by decide
  have key2 :
    ∀ c d : Bool,
      ((2 : Nat) == 2 && c && d && (2 : Nat) != 0 && true) = false → (c && d) = false := by
    decide
  show
    (Ref.regional (row.at t).base && (U.cursor.pending || U.cursor.x != 0) &&
        Ref.regional (U.getCell U.markCol U.cursor.y).base &&
        (U.getCell U.markCol U.cursor.y).marks.isEmpty) =
      false
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [hp, hx, h0]
    simp
  · apply key
    have hm1 :
      U.markCol =
        if ((erasedTo row b (t + 1)).at (t - 1)).width == 0 && t - 1 != 0 then t - 1 - 1
        else t - 1 := by
      unfold Vt.markCol
      simp only [hp, hx, Bool.false_eq_true, ↓reduceIte, hcell]
    rw [hm1, hcell]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
      obtain ⟨hz, hne⟩ := hcond
      have hk : heldErased row (t + 1) (t - 1) = false := by
        cases hk : heldErased row (t + 1) (t - 1)
        · rfl
        · rw [at_erasedTo_of_true (by omega) hk, hbw] at hz
          exact absurd hz (by decide)
      rw [at_erasedTo_of_false hk] at hz
      have h2 := ((hrow.pairs (t - 1)).2 hz).2
      cases hk2 : heldErased row (t + 1) (t - 1 - 1)
      · rw [at_erasedTo_of_false hk2]
        have hk2' :
          (heldLeft row (t + 1) (t - 1 - 1) ||
              t - 1 - 1 != 0 && heldLeft row (t + 1) (t - 1 - 1 - 1)) =
            false :=
          hk2
        have hb2 : heldBack row (t - 1 - 1) = false := by
          have h := (Bool.or_eq_false_iff.mp hk2').1
          unfold heldLeft at h
          rwa [decide_eq_true (show t - 1 - 1 < t + 1 by omega), Bool.and_true] at h
        rw [heldBack_eq, show t - 1 - 1 + 2 = t by omega, h2, width_of_heldBack ht,
          regional_of_heldBack ht] at hb2
        exact key2 _ _ hb2
      · rw [at_erasedTo_of_true (by omega) hk2, hbr, Bool.false_and]
    · rename_i hcond
      cases hk : heldErased row (t + 1) (t - 1)
      · rw [at_erasedTo_of_false hk]
        have hw0 : (row.at (t - 1)).width ≠ 0 := by
          intro hz
          have hne := ((hrow.pairs (t - 1)).2 hz).1
          apply hcond
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          exact
            ⟨by
              rw [at_erasedTo_of_false hk]; exact hz, hne⟩
        have hw2 : (row.at (t - 1)).width ≠ 2 := by
          intro h2
          have hsh := (hrow.pairs (t - 1)).1 h2
          rw [show t - 1 + 1 = t by omega] at hsh
          have hwt := width_of_heldBack ht
          rw [hsh] at hwt
          exact absurd hwt (show (0 : Nat) ≠ 2 by decide)
        have hreg : Ref.regional (row.at (t - 1)).base = false := by
          cases hr : Ref.regional (row.at (t - 1)).base
          · rfl
          · have hcw : charWidth (row.at (t - 1)).base = 2 := width_regional hr
            have h := (hrow.cells (t - 1)).width hw0
            rw [glyphWidth_of_ne_one (b := (row.at (t - 1)).base) (ms := (row.at (t - 1)).marks)
                (by
                  rw [hcw]; decide),
              hcw] at h
            exact absurd h.symm hw2
        rw [hreg, Bool.false_and]
      · rw [at_erasedTo_of_true (by omega) hk, hbr, Bool.false_and]

/-- **A wide glyph printed with room after it**, as a frame: the grid is the print's write and
repair of the cursor's row, the cursor moves two columns on, and besides only REP's character and
how the rows and the history's rows end change. -/
theorem print_wide_frame (W : Vt) (ch : Char) (hpc : W.printChar ch = ch) (hw : charWidth ch = 2)
    (hins : W.modes.insert = false) (harm : W.cursor.armed = false) (hfit : W.cursor.x + 2 < W.cols)
    (hj : W.joinsFlag ch = false) :
    ∃ es se,
      W.print ch =
        { W with
          grid :=
            (((W.clearPending.putCell W.cursor.x W.cursor.y
                        { base := ch, marks := [], width := 2, pen := W.pen }).putCell
                    (W.cursor.x + 1) W.cursor.y
                    (Cell.shadow { base := ch, marks := [], width := 2, pen := W.pen })).mendRow
                W.cursor.x W.cursor.y).grid,
          cursor :=
            { W.cursor with
              x := W.cursor.x + 2, pending := false, armed := false },
          last := some (printableChar ch), ends := es, sb := { W.sb with ends := se } } := by
  rw [print_wide_eq hpc hw hins harm (by omega) hj, printAdvance_lt _ 2 (by exact hfit)]
  exact ⟨_, _, rfl⟩

/-- **A held cell lands at its column**: on a receiver at the column with the cell's pen, whose
row `y` is the row with each cell held back up to the cell erased, the cell's text writes it and
its shadow, leaving the row with each cell held back left of it erased. -/
theorem held_cell_feed (W V : Vt) (G : Array Row) (row : Row) (b : Cell) (y t : Nat)
    (l : Option Char) (es se : Array End) (hrow : RowOk V.cols row)
    (hbr : Ref.regional b.base = false) (hbw : b.width = 1) (ht : heldBack row t = true)
    (hgs : y < G.size) (hins : V.modes.insert = false) (hps : V.pstate = .ground)
    (hun : V.u8need = 0) (hua : V.u8acc = 0)
    (hW :
      W =
        { V with
          grid := G.setIfInBounds y (erasedTo row b (t + 1)),
          cursor := { x := t, y := y, pending := false }, pen := (row.at t).pen, last := l,
          ends := es, sb := { V.sb with ends := se } }) :
    ∃ l' es' se',
      W.feed (cellText (row.at t)) =
        { V with
          grid := G.setIfInBounds y (erasedTo row b t),
          cursor := { x := t + 2, y := y, pending := false }, pen := (row.at t).pen, last := l',
          ends := es', sb := { V.sb with ends := se' } } := by
  have hlt := heldBack_lt hrow ht
  have hw2 := width_of_heldBack ht
  have hreg := regional_of_heldBack ht
  have hmk := marks_of_heldBack ht
  have hcw : charWidth (row.at t).base = 2 := width_regional hreg
  have hWg : W.grid = G.setIfInBounds y (erasedTo row b (t + 1)) := by
    subst hW; rfl
  have hWx : W.cursor.x = t := by
    subst hW; rfl
  have hWy : W.cursor.y = y := by
    subst hW; rfl
  have hWp : W.cursor.pending = false := by
    subst hW; rfl
  have hWa : W.cursor.armed = false := by
    subst hW; rfl
  have hWpen : W.pen = (row.at t).pen := by
    subst hW; rfl
  have hWc : W.cols = V.cols := by
    subst hW; rfl
  have hWi : W.modes.insert = false := by
    subst hW; exact hins
  have hWps : W.pstate = .ground := by
    subst hW; exact hps
  have hWun : W.u8need = 0 := by
    subst hW; exact hun
  have hWua : W.u8acc = 0 := by
    subst hW; exact hua
  have hcell :
    ({ base := (row.at t).base, marks := [], width := 2, pen := W.pen } : Cell) = row.at t :=
    Cell.ext rfl hmk.symm hw2.symm hWpen
  obtain ⟨es', se', hP⟩ :=
    print_wide_frame W (row.at t).base (printChar_regional W hreg) hcw hWi hWa
      (by
        rw [hWx, hWc]; exact hlt)
      (joinsFlag_held W G row b t y hrow hbr hbw ht hWg hgs hWx hWy hWp)
  have hgrid :
    (((W.clearPending.putCell W.cursor.x W.cursor.y
                  { base := (row.at t).base, marks := [], width := 2, pen := W.pen }).putCell
              (W.cursor.x + 1) W.cursor.y
              (Cell.shadow
                { base := (row.at t).base, marks := [], width := 2, pen := W.pen })).mendRow
          W.cursor.x W.cursor.y).grid =
      G.setIfInBounds y (erasedTo row b t) := by
    rw [hWx, hWy, hcell, PendingGlyph.grid_widen (a := W.clearPending) t (row.at t) hWg hgs, ←
      (hrow.pairs t).1 hw2, erasedTo_restore hrow ht]
    have hp := pairs_erasedTo (b := b) t hrow.pairs hbw
    rw [Row.mendNear, mendAt_of_pairOk hp, mendAt_of_pairOk hp, mendAt_of_pairOk hp,
      mendAt_of_pairOk hp]
  rw [cellText_feed_of_cellOk (hrow.cells t)
      (by
        rw [hw2]; decide)
      hWps hWun hWua,
    hmk, List.foldl_nil, hP, hgrid]
  subst hW
  exact ⟨_, _, _, rfl⟩

/-- **One held cell written again**: `restoreStep` moves the cursor to the cell's column, sets
its pen and writes the cell, on a receiver whose row `y` is the row with each cell held back up to
the cell erased; the row is then the row with each cell held back left of it erased. -/
theorem held_restore_step (V : Vt) (G : Array Row) (row : Row) (b : Cell) (y t cx : Nat) (cp : Bool)
    (q : Pen) (l : Option Char) (es se : Array End) (hcl : V.cols ≤ 1000) (hrow : RowOk V.cols row)
    (hbr : Ref.regional b.base = false) (hbw : b.width = 1) (ht : heldBack row t = true)
    (hgs : y < G.size) (hins : V.modes.insert = false) (hps : V.pstate = .ground)
    (hun : V.u8need = 0) (hua : V.u8acc = 0) :
    ∃ l' es' se',
      Vt.feed
          { V with
            grid := G.setIfInBounds y (erasedTo row b (t + 1)),
            cursor := { x := cx, y := y, pending := cp }, pen := q, last := l, ends := es,
            sb := { V.sb with ends := se } }
          (restoreStep row ([], q) t).1 =
        { V with
          grid := G.setIfInBounds y (erasedTo row b t),
          cursor := { x := t + 2, y := y, pending := false }, pen := (row.at t).pen, last := l',
          ends := es', sb := { V.sb with ends := se' } } := by
  have hlt := heldBack_lt hrow ht
  have hbytes :
    (restoreStep row ([], q) t).1 =
      csiNum (t + 1) 0x47 ++
        ((if (row.at t).pen == q then [] else penSgr (row.at t).pen) ++ cellText (row.at t)) := by
    simp only [restoreStep, List.nil_append, List.append_assoc]
  rw [hbytes, feed_append, cha_feed_eq (t + 1) (by exact hps) (by exact hun) (by omega) (by omega),
    Nat.add_sub_cancel,
    setCol_eq_of_lt _ t
      (by
        show t < V.cols; omega)]
  by_cases hpe : (row.at t).pen = q
  · rw [ite_eq_left (beq_iff_eq.mpr hpe), List.nil_append]
    subst hpe
    exact held_cell_feed _ V G row b y t none es se hrow hbr hbw ht hgs hins hps hun hua rfl
  · rw [ite_eq_right
        (show ¬((row.at t).pen == q) = true by
          rw [beq_iff_eq]; exact hpe),
      feed_append, penSgr_feed (row.at t).pen (by exact hps) (by exact hun)]
    exact held_cell_feed _ V G row b y t none es se hrow hbr hbw ht hgs hins hps hun hua rfl

/-- **The held cells written again, from the right**: from the row with each cell held back left of
`n` erased, `restoreStep`'s fold over those cells leaves the row, and changes nothing else but the
cursor, the pen, REP's character and how the rows and the history's rows end. -/
theorem held_restore_all (V : Vt) (G : Array Row) (row : Row) (b : Cell) (y : Nat)
    (hcl : V.cols ≤ 1000) (hrow : RowOk V.cols row) (hbr : Ref.regional b.base = false)
    (hbw : b.width = 1) (hgs : y < G.size) (hins : V.modes.insert = false)
    (hps : V.pstate = .ground) (hun : V.u8need = 0) (hua : V.u8acc = 0) :
    ∀ (n cx : Nat) (cp : Bool) (q : Pen) (l : Option Char) (es se : Array End),
      ∃ c' p' l' es' se',
        Vt.feed
            { V with
              grid := G.setIfInBounds y (erasedTo row b n),
              cursor := { x := cx, y := y, pending := cp }, pen := q, last := l, ends := es,
              sb := { V.sb with ends := se } }
            (((List.range n).reverse.filter (heldBack row)).foldl (restoreStep row) ([], q)).1 =
          { V with
            grid := G.setIfInBounds y row, cursor := c', pen := p', last := l', ends := es',
            sb := { V.sb with ends := se' } } := by
  intro n
  induction n with
  | zero =>
    intro cx cp q l es se
    rw [erasedTo_zero]
    exact ⟨_, _, _, _, _, rfl⟩
  | succ n ih =>
    intro cx cp q l es se
    rw [range_succ_reverse]
    by_cases hb : heldBack row n = true
    · rw [List.filter_cons_of_pos hb, List.foldl_cons, restoreStep_fold, feed_append]
      obtain ⟨l1, es1, se1, h1⟩ :=
        held_restore_step V G row b y n cx cp q l es se hcl hrow hbr hbw hb hgs hins hps hun hua
      rw [h1]
      exact ih (n + 2) false (row.at n).pen l1 es1 se1
    · rw [List.filter_cons_of_neg hb, erasedTo_succ_of_false (Bool.eq_false_iff.mpr hb)]
      exact ih cx cp q l es se

/-- **The cells a joining row holds back, written again**: from the row with each of them erased,
`CUP` to the row's first column and `heldAnsi` leave the row, and change nothing else but the
cursor, the pen, REP's character and how the rows and the history's rows end. -/
theorem heldRestore_feed (V : Vt) (G : Array Row) (row : Row) (b : Cell) (y : Nat) (p : Pen)
    (c : Cursor) (l : Option Char) (es se : Array End) (hpos : 1 ≤ V.cols) (hcl : V.cols ≤ 1000)
    (hrl : V.rows ≤ 1000) (hrow : RowOk V.cols row) (hbr : Ref.regional b.base = false)
    (hbw : b.width = 1) (hyr : y < V.rows) (hgs : y < G.size) (ho : V.modes.origin = false)
    (hins : V.modes.insert = false) (hps : V.pstate = .ground) (hun : V.u8need = 0)
    (hua : V.u8acc = 0) :
    ∃ c' p' l' es' se',
      Vt.feed
          { V with
            grid := G.setIfInBounds y (erasedTo row b row.size), cursor := c, pen := p, last := l,
            ends := es, sb := { V.sb with ends := se } }
          (csiNum2 (y + 1) 1 0x48 ++ (heldAnsi row p).1) =
        { V with
          grid := G.setIfInBounds y row, cursor := c', pen := p', last := l', ends := es',
          sb := { V.sb with ends := se' } } := by
  rw [feed_append,
    cup_col_one _ y (by exact ho) (by exact hps) (by exact hun) (by exact hpos) (by exact hyr)
      (by exact hcl) (by exact hrl),
    heldAnsi_restore]
  exact
    held_restore_all V G row b y hcl hrow hbr hbw hgs hins hps hun hua row.size 0 false p none es se

/-- **The cells a joining row holds back are erased**: on a receiver in the ground state with
origin mode off, whose row `y` is `row`, `heldEraseAnsi row y` erases each cell the row holds back,
with its shadow, and changes nothing else but the cursor, REP's character and how the rows and the
history's rows end. -/
theorem heldErase_feed (w : Vt) (y : Nat) (row : Row) (hR : w.grid.getD y #[] = row)
    (hrow : RowOk w.cols row) (hg : Good w) (ho : w.modes.origin = false) (hps : w.pstate = .ground)
    (hun : w.u8need = 0) (hy : y < w.grid.size) (hyr : y < w.rows) :
    ∃ c l es se,
      w.feed (heldEraseAnsi row y) =
        { w with
          grid := w.grid.setIfInBounds y (erasedTo row (Cell.erased w.pen) row.size), cursor := c,
          last := l, ends := es, sb := { w.sb with ends := se } } := by
  have hset : w.grid.setIfInBounds y row = w.grid := by
    rw [← hR]; exact setIfInBounds_getD_self w.grid y #[]
  have hsz := hrow.size
  suffices key :
    ∀ n,
      n ≤ row.size →
        ∃ c l es se,
          w.feed
              (((List.range n).filter (heldBack row)).flatMap fun x =>
                csiNum2 (y + 1) (x + 1) 0x48 ++ csiNum 2 0x58) =
            { w with
              grid := w.grid.setIfInBounds y (erasedTo row (Cell.erased w.pen) n), cursor := c,
              last := l, ends := es, sb := { w.sb with ends := se } }
    from key row.size (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro _
    rw [erasedTo_zero, hset]
    exact ⟨w.cursor, w.last, w.ends, w.sb.ends, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨c, l, es, se, h⟩ := ih (by omega)
    rw [List.range_succ, List.filter_append, List.flatMap_append, feed_append, h]
    by_cases hb : heldBack row n = true
    · have hlt := heldBack_lt hrow hb
      simp only [List.filter_cons_of_pos hb, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [feed_append,
        cup_origin_off _ n y (by exact ho) (by exact hps) (by exact hun)
          (by
            show n < w.cols; omega)
          (by exact hyr) (by exact hg.colsLe) (by exact hg.rowsLe),
        ech_feed_eq 2 (by exact hps) (by exact hun) (by decide) (by decide),
        ech_pair_grid _ w.grid (erasedTo row (Cell.erased w.pen) n) (Cell.erased w.pen) n y (by rfl)
          (by rfl) (by rfl) hy
          (by
            show n + 2 ≤ w.cols; omega)
          (by rfl)
          (by
            rw [erasedTo_succ_erase hb (by omega)]
            exact pairs_erasedTo (n + 1) hrow.pairs rfl),
        erasedTo_succ_erase hb (by omega)]
      exact ⟨_, _, _, _, rfl⟩
    · rw [List.filter_cons_of_neg hb, List.filter_nil, List.flatMap_nil, feed_nil,
        erasedTo_succ_of_false (Bool.eq_false_iff.mpr hb)]
      exact ⟨c, l, es, se, rfl⟩

/-- The joining case of `slotAnsi_frame`: erasing the cells the row holds back, the park, its save,
DECOM off and the held cells written again change only what the slot's replay may. -/
theorem slotAnsi_joining (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false) (htop : w.top = 0)
    (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0)
    (hJ : (sv.cur.pending && endsJoining (w.grid.getD sv.cur.y #[]) w.cols) = true) :
    ∃ c p s g0 g1 so l es se,
      w.feed
          (heldEraseAnsi (w.grid.getD sv.cur.y #[]) sv.cur.y ++ parkAnsi w.cols w.grid sv ++
            charsetsAround sv (escSeq 0x37) ++
            originOffAnsi sv ++
            csiNum2 (sv.cur.y + 1) 1 0x48 ++
            (heldAnsi (w.grid.getD sv.cur.y #[]) sv.pen).1) =
        { w with
          cursor := c, pen := p, saved := s, g0Line := g0, g1Line := g1, shiftOut := so, last := l,
          ends := es, sb := { w.sb with ends := se } } := by
  simp only [Bool.and_eq_true] at hJ
  obtain ⟨-, hJr⟩ := hJ
  have hy : sv.cur.y < w.grid.size := by
    rcases Nat.lt_or_ge sv.cur.y w.grid.size with h | h
    · exact h
    · rw [Array.getD, dite_eq_right (by omega), endsJoining_empty] at hJr
      exact absurd hJr (by decide)
  have hrow : RowOk w.cols (w.grid.getD sv.cur.y #[]) := by
    rw [getD_of_lt w.grid sv.cur.y #[] (blankRow w.cols {}) hy]
    exact hr.main.2 sv.cur.y
  have hyr : sv.cur.y < w.rows := by
    have := hr.main.1
    omega
  generalize hR : w.grid.getD sv.cur.y #[] = row at hrow hJr ⊢
  have hset : w.grid.setIfInBounds sv.cur.y row = w.grid := by
    rw [← hR]
    exact setIfInBounds_getD_self w.grid sv.cur.y #[]
  have hE :
    (w.grid.setIfInBounds sv.cur.y (erasedTo row (Cell.erased w.pen) row.size)).getD sv.cur.y #[] =
      erasedTo row (Cell.erased w.pen) row.size :=
    getD_set_self _ _ _ _ hy
  have hpk :
    parkAnsi w.cols (w.grid.setIfInBounds sv.cur.y (erasedTo row (Cell.erased w.pen) row.size)) sv =
      parkAnsi w.cols w.grid sv :=
    parkAnsi_congr _ _ _ sv Array.size_setIfInBounds (by rw [hE, size_erasedTo, hR]) fun j hj => by
      rw [hE, hR]
      exact at_erasedTo_of_false (heldErased_tail row.size hrow hJr hj)
  obtain ⟨c1, l1, es1, se1, he1⟩ := heldErase_feed w sv.cur.y row hR hrow hg ho hps hun hy hyr
  have hg1 := Good.feed (heldEraseAnsi row sv.cur.y) hg
  have hr1 := renderable_feed hr (heldEraseAnsi row sv.cur.y)
  rw [he1] at hg1 hr1
  obtain ⟨c2, s2, g0, g1, so, l2, es2, se2, he2⟩ :=
    parkSave_frame _ sv hg1 hr1 h0 h1 hins hwrap ho htop hbot
      (fun _ => by
        show
          endsJoining
              ((w.grid.setIfInBounds sv.cur.y (erasedTo row (Cell.erased w.pen) row.size)).getD
                sv.cur.y #[])
              w.cols =
            false
        rw [hE]
        exact endsJoining_erasedTo _ hrow rfl hJr)
      hps hun hua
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
    heldRestore_feed
      { w with
        saved := s2, g0Line := g0, g1Line := g1, shiftOut := so }
      w.grid row (Cell.erased w.pen) sv.cur.y sv.pen c2 l2 es2 se2 hg.colsPos hg.colsLe hg.rowsLe
      hrow rfl rfl hyr hy ho hins hps hun hua
  rw [hset] at he3
  exact ⟨c3, p3, s2, g0, g1, so, l3, es3, se3, he3⟩

/-- **A DECSC slot's replay changes only the cursor, the pen, the saved slot, the character sets,
how the rows and the history's rows end and REP's character** on a receiver that holds the slot's
grid, in the paint's state: its park turns origin mode on with the saved one, and the reset after
`ESC 7` turns it off again; when the row of a saved cursor that waits ends joining, the cells it
holds back are erased first and written again after. -/
theorem slotAnsi_frame (w : Vt) (sv : Saved) (hg : Good w) (hr : Renderable w)
    (h0 : w.g0Line = false) (h1 : w.g1Line = false) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false) (htop : w.top = 0)
    (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0)
    (hua : w.u8acc = 0) :
    ∃ c p s g0 g1 so l es se,
      w.feed (slotAnsi w.cols w.grid sv (escSeq 0x37)) =
        { w with
          cursor := c, pen := p, saved := s, g0Line := g0, g1Line := g1, shiftOut := so, last := l,
          ends := es, sb := { w.sb with ends := se } } := by
  simp only [slotAnsi]
  split
  · rename_i hJ
    exact slotAnsi_joining w sv hg hr h0 h1 hins hwrap ho htop hbot hps hun hua hJ
  · rename_i hJ
    have hj : sv.cur.pending = true → endsJoining (w.grid.getD sv.cur.y #[]) w.cols = false := by
      intro hp
      cases he : endsJoining (w.grid.getD sv.cur.y #[]) w.cols
      · rfl
      · exact absurd (by simp only [hp, he, Bool.and_self]) hJ
    obtain ⟨c, s, g0, g1, so, l, es, se, h⟩ :=
      parkSave_frame w sv hg hr h0 h1 hins hwrap ho htop hbot hj hps hun hua
    exact ⟨c, sv.pen, s, g0, g1, so, l, es, se, h⟩

/-- **The DECSC slot's replay changes only the cursor, the pen, the saved slot, the character sets,
how the rows and the history's rows end and REP's character** on a receiver in the paint's state
(`slotAnsi_frame`). -/
theorem savedAnsi_frame (v w : Vt) (hg : Good w) (hr : Renderable w) (hcols : w.cols = v.cols)
    (hgrid : w.grid = v.grid) (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true) (ho : w.modes.origin = false)
    (htop : w.top = 0) (hbot : w.bot = w.rows - 1) (hps : w.pstate = .ground) (hun : w.u8need = 0)
    (hua : w.u8acc = 0) :
    ∃ c p sv g0 g1 so l es se,
      w.feed (savedAnsi v) =
        { w with
          cursor := c, pen := p, saved := sv, g0Line := g0, g1Line := g1, shiftOut := so, last := l,
          ends := es, sb := { w.sb with ends := se } } := by
  rw [show savedAnsi v = slotAnsi w.cols w.grid v.saved (escSeq 0x37) from by
      rw [hcols, hgrid]; rfl]
  exact slotAnsi_frame w v.saved hg hr h0 h1 hins hwrap ho htop hbot hps hun hua

theorem mmap_id_regionAnsi (v : Vt) : MMap id (regionAnsi v) :=
  mmap_id_streamPred.regionAnsi
    (fun _ _ =>
      fixes_csiNum2_plain psBlind_modes _ _ 0x72 (by decide) (by decide) modes_csiDispatch_stbm)
    v

theorem mmap_id_tabsAnsi (v : Vt) : MMap id (tabsAnsi v) := by
  have htbc : MMap id (csiNum 3 0x67) := by
    refine mmap_id_csi_seq (digits 3) 0x67 (paramBytes_digits 3) (by decide) (by decide) ?_
    intro w s
    by_cases hi : (s.ignore || !s.takes 0x67) = true
    · rw [csiDispatch_skipped _ hi]
    · unfold Vt.csiDispatch
      rw [ite_eq_right hi]
      change
        (match s.arg 0 0 with
            | 0 => { w with tabs := w.tabs.setIfInBounds w.cursor.x false }
            | 3 => { w with tabs := Array.replicate w.cols false }
            | _ => w).modes =
          w.modes
      split <;> rfl
  have hcha (i : Nat) : MMap id (csiNum (i + 1) 0x47) := by
    refine mmap_id_csi_seq (digits (i + 1)) 0x47 (paramBytes_digits _) (by decide) (by decide) ?_
    intro w s
    by_cases hi : (s.ignore || !s.takes 0x47) = true
    · rw [csiDispatch_skipped _ hi]
    · unfold Vt.csiDispatch
      rw [ite_eq_right hi]
      change (w.setCol (s.arg 0 1 - 1)).modes = w.modes
      rw [frame_setCol]
  have hrun :
    ∀ is : List Nat, MMap id (is.flatMap (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48)) := by
    intro is
    induction is with
    | nil => exact MMap.nil
    | cons i is ih => exact mmap_id_append (mmap_id_append (hcha i) mmap_id_hts) ih
  exact mmap_id_append htbc (hrun _)

/-- Origin is replayed whatever the mouse mode. -/
theorem modesAnsi_origin (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (w.feed (modesAnsi v)).modes.origin = v.modes.origin := by rw [(mmap_modesAnsi v w hg hu).2.2]

/-- The active repair's cursor equation on a receiver that holds the source's canonical grid: the
cursor of `cursorPendingAnsi_feed_eq`. -/
theorem cursorPendingAnsi_cursor_eq (v w : Vt) (hg : Good w) (hcols : w.cols = v.cols)
    (hrow :
      (v.cursor.pending &&
            (!v.modes.origin ||
              (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
                v.top ≤ v.cursor.y &&
                v.cursor.y ≤ v.bot))) =
          true →
        let row := if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1
        0 < row ∧ row ≤ 65535 ∧ (w.moveTo 0 (row - 1)).cursor.y = v.cursor.y)
    (hps : w.pstate = .ground) (hun : w.u8need = 0) (hr : Renderable w) (hgrid : w.grid = v.grid)
    (hua : w.u8acc = 0) :
    (w.feed (Terminal.Render.cursorPendingAnsi v)).cursor =
      if
          v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols &&
            (!v.modes.origin ||
              (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
                v.top ≤ v.cursor.y &&
                v.cursor.y ≤ v.bot)) then
        if
            pendingAnsi v.cols v.grid v.cursor
                (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen =
              [] then
          w.cursor
        else v.cursor
      else (w.feed (outsideAnsi v)).cursor := by
  obtain ⟨es, se, he⟩ :=
    cursorPendingAnsi_feed_eq v w hg hr hcols hgrid (fun hon _ => hrow hon) hps hun hua
  rw [he]
  by_cases hG :
    (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols &&
        (!v.modes.origin ||
          (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
            v.top ≤ v.cursor.y &&
            v.cursor.y ≤ v.bot))) =
      true
  · rw [ite_eq_left hG, ite_eq_left hG]
  · rw [ite_eq_right hG, ite_eq_right hG]

/-- The active repair leaves the cursor where the session has it, on a receiver at the session's
cursor that holds the session's canonical grid, with DECOM off on both. -/
theorem cursorPendingAnsi_position (v w : Vt) (hg : Good w) (hcols : w.cols = v.cols)
    (ho : v.modes.origin = false) (hwo : w.modes.origin = false) (hx : w.cursor.x = v.cursor.x)
    (hy : w.cursor.y = v.cursor.y) (hps : w.pstate = .ground) (hun : w.u8need = 0)
    (hr : Renderable w) (hgrid : w.grid = v.grid) (hua : w.u8acc = 0) :
    (w.feed (cursorPendingAnsi v)).cursor.x = v.cursor.x ∧
      (w.feed (cursorPendingAnsi v)).cursor.y = v.cursor.y := by
  have he :=
    cursorPendingAnsi_cursor_eq v w hg hcols
      (fun _ => by
        simpa only [ho, Bool.false_eq_true, ↓reduceIte] using
          pending_row_absolute w v.cursor hg hwo (hy ▸ hg.curY))
      hps hun hr hgrid hua
  simp only [ho, Bool.false_eq_true, ↓reduceIte] at he
  rw [he]
  split
  · split
    · exact ⟨hx, hy⟩
    · exact ⟨rfl, rfl⟩
  · rw [outsideAnsi_nil (outsideRegion_of_origin ho)]
    exact ⟨hx, hy⟩

theorem restore_placed_ground_need (v w : Vt) :
    (w.feed (restoreBody v ++ cursorAnsi v)).pstate = .ground ∧
      (w.feed (restoreBody v ++ cursorAnsi v)).u8need = 0 := by
  have hu : (w.feed (restoreBody v)).u8need = 0 := restoreBody_u8need v w
  obtain ⟨hp, hn, -⟩ := mmap_id_cursorAnsi v _ (restoreBody_grounds v w) hu
  simpa only [feed_append] using And.intro hp hn

/-- Receiver-quantified cursor position. Besides `Good v`, the session needs only DECOM off; the
receiver must be canonical and hold the session's grid once the body and the cursor are painted
(`hpaint`), since the margin repaint of a regional indicator reads the row it lands on. The extra
margin bytes may restore pending wrap, but cannot move an already placed cursor. -/
theorem restore_cursor_any (v w : Vt) (hgood : Good v) (hgw : Good w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (ho : v.modes.origin = false) (hrw : Renderable w) (hua : w.u8acc = 0)
    (hpaint : (w.feed (restoreBody v ++ cursorAnsi v)).grid = v.grid) :
    ((w.feed (restore v)).cursor.x = v.cursor.x) ∧
      ((w.feed (restore v)).cursor.y = v.cursor.y) := by
  let u := w.feed (restoreBody v ++ cursorAnsi v)
  have hgu : Good u := Good.feed _ hgw
  have hc : u.cols = v.cols := by
    rw [← dims_fst, dims_feed _ hgw, dims_fst]
    exact hcols
  have hp : u.pstate = .ground := (restore_placed_ground_need v w).1
  have hn : u.u8need = 0 := (restore_placed_ground_need v w).2
  have hx : u.cursor.x = v.cursor.x := by
    simpa only [u] using (restore_cursor_placed_any v w hgood hgw hcols hrows ho).1
  have hy : u.cursor.y = v.cursor.y := by
    simpa only [u] using (restore_cursor_placed_any v w hgood hgw hcols hrows ho).2
  have hu : (w.feed (restoreBody v)).u8need = 0 := restoreBody_u8need v w
  have hmo := (mmap_id_cursorAnsi v _ (restoreBody_grounds v w) hu).2.2
  simp only [id_eq] at hmo
  have horg : u.modes.origin = false := by
    dsimp only [u]
    rw [feed_append]
    exact (congrArg Modes.origin hmo).trans (restoreBody_origin v w ho)
  have hru : Renderable u := renderable_feed hrw _
  have hau : u.u8acc = 0 := u8Ok_feed _ (fun _ => hua) hn
  rw [show restore v = (restoreBody v ++ cursorAnsi v) ++ cursorPendingAnsi v from by
      simp only [restore, List.append_assoc],
    feed_append]
  exact cursorPendingAnsi_position v u hgu hc ho horg hx hy hp hn hru hpaint hau

/-- Even an out-of-range decoded scroll region cannot designate a character bank. -/
theorem regionAnsi_charsets (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (w.feed (regionAnsi v)).g0Line = w.g0Line ∧ (w.feed (regionAnsi v)).g1Line = w.g1Line := by
  unfold regionAnsi
  split
  · exact ⟨rfl, rfl⟩
  · have hf (u : Vt) (s : CsiState) :
      ((u.csiDispatch s 0x72).g0Line, (u.csiDispatch s 0x72).g1Line) = (u.g0Line, u.g1Line) := by
      by_cases hi : (s.ignore || !s.takes 0x72) = true
      · rw [csiDispatch_skipped _ hi]
      · unfold Vt.csiDispatch
        rw [ite_eq_right hi]
        dsimp only
        split <;>
          first
          | (rename_i he; exact absurd he (by decide))
          |
            ((repeat' split) <;>
                first
                | rfl
                |
                  exact
                    restoreModes_keeps (fun u => (u.g0Line, u.g1Line))
                      (fun w n => by
                        unfold Vt.restoreMode; split <;> rfl)
                      _ _)
    rw [show
        csiNum2 (v.top + 1) (v.bot + 1) 0x72 =
          [0x1B, 0x5B] ++ (joinSemi [v.top + 1, v.bot + 1] ++ [0x72])
        from by simp [csiNum2, csiB, joinSemi, List.append_assoc],
      feed_append, keeps_csi_open hg hu]
    have h :=
      (csi_tail_proj (π := fun u : Vt => (u.g0Line, u.g1Line)) (fun _ _ _ => rfl)
          (joinSemi [v.top + 1, v.bot + 1]) 0x72 (paramBytes_joinSemi _) (by decide) (by decide) hf
          (v := { w with pstate := .csi {} }) rfl hu rfl).1
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The ASCII reset after a save leaves the region where it was. -/
theorem stAscii_top (c : Bool) (s : Sticky) : (stAscii c s).top = s.top := by
  unfold stAscii; split <;> rfl

/-- The ASCII reset after a save leaves the region where it was. -/
theorem stAscii_bot (c : Bool) (s : Sticky) : (stAscii c s).bot = s.bot := by
  unfold stAscii; split <;> rfl

/-- The ASCII reset after a save leaves the screen's height. -/
theorem stAscii_rows (c : Bool) (s : Sticky) : (stAscii c s).rows = s.rows := by
  unfold stAscii; split <;> rfl

/-- A region that the source can address is still installed after the metadata
tail. Invalid decoded regions do not acquire a new fidelity premise. -/
theorem pending_tail_region (v u : Vt) (hg : Good u) (hrows : u.rows = v.rows) (ht : u.top = 0)
    (hb : u.bot = v.rows - 1) (hp : u.pstate = .ground)
    (hreg : (v.top = 0 ∧ v.bot = v.rows - 1) ∨ (v.top < v.bot ∧ v.bot < v.rows)) :
    let c :=
      u.feed
        (savedAnsi v ++ regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v)
    c.top = v.top ∧ c.bot = v.bot := by
  have hcap : v.rows ≤ 1000 := by
    rw [← hrows]; exact hg.rowsLe
  have htc : v.top + 1 < 65535 := by rcases hreg with h | h <;> omega
  have hbc : v.bot + 1 < 65535 := by rcases hreg with h | h <;> omega
  have hmid := ((smap_id_tabsAnsi v).append (smap_id_titleAnsi v)).append (smap_id_modesAnsi v)
  have hm := (((smap_savedAnsi v).comp (smap_regionAnsi v htc hbc)).comp hmid).congr (fun _ => rfl)
  have hs :=
    (hm.comp (smap_charsetAnsi v)).comp ((smap_id_penSgr v.pen).append (smap_id_cursorAnsi v))
  have he := (hs u hp).2
  simp only [List.append_assoc, id_eq] at he
  generalize hT : stAscii (v.saved.g0Line || v.saved.g1Line || v.saved.shiftOut) (stick u) = T at he
  have hTt : T.top = u.top := by rw [← hT, stAscii_top, stick_top]
  have hTb : T.bot = u.bot := by rw [← hT, stAscii_bot, stick_bot]
  have hTr : T.rows = u.rows := by rw [← hT, stAscii_rows, stick_rows]
  have hfun :
    (if v.top == 0 && v.bot == v.rows - 1 then id
        else fun s => stStbm v.top (min (v.bot + 1) s.rows - 1) s)
        T =
      if v.top == 0 && v.bot == v.rows - 1 then T else stStbm v.top v.bot T := by
    split
    · rfl
    · show stStbm v.top (min (v.bot + 1) T.rows - 1) T = stStbm v.top v.bot T
      rw [hTr, hrows,
        show min (v.bot + 1) v.rows - 1 = v.bot from by rcases hreg with h | h <;> omega]
  rw [hfun] at he
  dsimp only
  simp only [List.append_assoc]
  have htop := congrArg Sticky.top he
  have hbot := congrArg Sticky.bot he
  change _ = (if v.top == 0 && v.bot == v.rows - 1 then T else stStbm v.top v.bot T).top at htop
  change _ = (if v.top == 0 && v.bot == v.rows - 1 then T else stStbm v.top v.bot T).bot at hbot
  rw [stick_top] at htop
  rw [stick_bot] at hbot
  rw [htop, hbot]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨hTt.trans (ht.trans h.1.symm), hTb.trans (hb.trans h.2.symm)⟩
  · rename_i h
    have hh : v.top < v.bot ∧ v.bot < T.rows := by
      rcases hreg with heq | hh
      · exact False.elim (h (by simp [heq.1, heq.2]))
      · exact
          ⟨hh.1, by
            rw [hTr, hrows]; exact hh.2⟩
    rw [stStbm_of hh.1 hh.2]
    exact ⟨rfl, rfl⟩

/-- The two printable tail stages repaint existing cells: the DECSC slot's park, first, and the
active cursor's deferred wrap, last; each keeps the history's rows where they are, however they
end. The intervening metadata stages may move cursors and set modes, but supply the exact geometry
and decoder state needed by the second repaint. A cursor outside the region under origin mode
comes back from its slot, and so needs the receiver's slot to land on the session's row. -/
theorem pending_tail_frames (v u : Vt) (hg : Good u) (hr : Renderable u) (hcols : u.cols = v.cols)
    (hrows : u.rows = v.rows) (hgrid : u.grid = v.grid) (ht : u.top = 0) (hb : u.bot = v.rows - 1)
    (h0 : u.g0Line = false) (h1 : u.g1Line = false) (hins : u.modes.insert = false)
    (hwrap : u.modes.wrap = true) (ho : u.modes.origin = false) (hp : u.pstate = .ground)
    (hn : u.u8need = 0) (ha : u.u8acc = 0) :
    let a := u.feed (savedAnsi v)
    let c :=
      a.feed
        (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v)
    let d := c.feed (cursorPendingAnsi v)
    a.pstate = .ground ∧
      a.u8need = 0 ∧
      a.grid = u.grid ∧
      a.sb.Like u.sb ∧
      counts a = counts u ∧
      c.pstate = .ground ∧
      c.u8need = 0 ∧
      ((outsideRegion v = true →
          Good v ∧
            c.altGrid.isSome = v.altGrid.isSome ∧ (anchorFrom v c).cur.y = (anchorSlot v).cur.y) →
        d.grid = c.grid ∧ d.sb.Like c.sb ∧ counts d = counts c) := by
  intro a c d
  obtain ⟨c0, p0, s0, g0, g1, so0, l0, e0, se0, hsa⟩ :=
    savedAnsi_frame v u hg hr hcols hgrid h0 h1 hins hwrap ho ht (hb.trans (by rw [hrows])) hp hn ha
  have ap : a.pstate = .ground := by
    simp only [a, hsa]; exact hp
  have an : a.u8need = 0 := by
    simp only [a, hsa]; exact hn
  have aa : a.u8acc = 0 := by
    simp only [a, hsa]; exact ha
  have ag : a.grid = u.grid := by simp only [a, hsa]
  have asb : a.sb.Like u.sb := by
    simp only [a, hsa]; exact Ring.like_ends u.sb se0
  have acnt : counts a = counts u := by
    show counts (u.feed (savedAnsi v)) = counts u
    rw [hsa]
  have hpost :=
    ((((((keeps_regionAnsi v).append (keeps_tabsAnsi v)).append (keeps_titleAnsi v)).append
                  (keeps_modesAnsi v)).append
              (keeps_charsetAnsi v)).append
          (keeps_penSgr v.pen)).append
      (keeps_cursorAnsi v)
  obtain ⟨cp, cn, cg⟩ := hpost a ap an
  have ca : c.u8acc = 0 := u8Ok_feed _ (fun _ => aa) cn
  have cgood : Good c := Good.feed _ (Good.feed _ hg)
  have cren : Renderable c := renderable_feed (renderable_feed hr _) _
  have cc : c.cols = v.cols := by
    rw [← dims_fst, dims_feed _ (Good.feed _ hg), dims_feed _ hg, dims_fst]
    exact hcols
  have cr : c.rows = v.rows := by
    rw [← dims_snd, dims_feed _ (Good.feed _ hg), dims_feed _ hg, dims_snd]
    exact hrows
  have cgrid : c.grid = v.grid := cg.trans (ag.trans hgrid)
  have co : c.modes.origin = v.modes.origin := by
    have hb' := ((keeps_regionAnsi v).append (keeps_tabsAnsi v)) a ap an
    have htitle := keeps_titleAnsi v (a.feed (regionAnsi v ++ tabsAnsi v)) hb'.1 hb'.2.1
    have hmode :=
      keeps_modesAnsi v ((a.feed (regionAnsi v ++ tabsAnsi v)).feed (titleAnsi v)) htitle.1
        htitle.2.1
    have hlast :=
      mmap_id_append (mmap_id_append (mmap_id_charsetAnsi v) (mmap_id_penSgr v.pen))
        (mmap_id_cursorAnsi v)
    have he :=
      (hlast (((a.feed (regionAnsi v ++ tabsAnsi v)).feed (titleAnsi v)).feed (modesAnsi v)) hmode.1
          hmode.2.1).2.2
    have hor :=
      modesAnsi_origin v ((a.feed (regionAnsi v ++ tabsAnsi v)).feed (titleAnsi v)) htitle.1
        htitle.2.1
    simp only [id_eq, feed_append] at he hor
    dsimp only [c]
    simp only [feed_append]
    rw [he]
    exact hor
  have creg :
    (v.top = 0 ∧ v.bot = v.rows - 1) ∨ (v.top < v.bot ∧ v.bot < v.rows) →
      c.top = v.top ∧ c.bot = v.bot := by
    intro hv
    have hh := pending_tail_region v u hg hrows ht hb hp hv
    simpa only [a, c, feed_append] using hh
  obtain ⟨es, se, ce⟩ :=
    cursorPendingAnsi_feed_eq v c cgood cren cc cgrid
      (fun hon hy => pending_row_active v c cgood cr co creg hon hy) cp cn ca
  have dframe :
    (outsideRegion v = true →
        Good v ∧
          c.altGrid.isSome = v.altGrid.isSome ∧ (anchorFrom v c).cur.y = (anchorSlot v).cur.y) →
      d.grid = c.grid ∧ d.sb.Like c.sb ∧ counts d = counts c := by
    intro hland
    dsimp only [d]
    rw [ce]
    split
    · exact ⟨rfl, Ring.like_ends c.sb se, rfl⟩
    · cases hout : outsideRegion v
      · rw [outsideAnsi_nil hout]
        exact ⟨rfl, .refl c.sb, rfl⟩
      · obtain ⟨hgv, hal, hl⟩ := hland hout
        obtain ⟨ct, cb⟩ := creg (region_of_good hgv)
        obtain ⟨m, es', se', he⟩ :=
          outsideAnsi_feed_eq v c hgv cgood cren cc cr cgrid ct cb hal hl hout cp cn ca
        rw [he]
        exact ⟨rfl, Ring.like_ends c.sb se', rfl⟩
  exact ⟨ap, an, ag, asb, acnt, cp, cn, dframe⟩

end Terminal.Render
