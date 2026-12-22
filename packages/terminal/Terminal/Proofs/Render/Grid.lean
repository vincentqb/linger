module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Row
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Vt.Pushes

/-! # The grid

`OffRow` (a row's paint leaves the other rows alone), the row fold assembled
(`rowAnsi_writes_row`) and the held cells painted after it (`rowPaint_writes_row`), the
`joinCRLF` row walk (`Walking`, `paint_rows`),
`gridAnsi_writes_grid`, the prologue's canonical entry state, and the screens painted on both
screens, which `Terminal.Proofs.Render.Shows` composes to `restore_grid_any`. -/

namespace Terminal.Render

open Terminal.Vt

/-! ## The grid

`Terminal.Proofs.Render.Row` proves a row's paint one cell at a time. A grid is not a list of
independent rows: the walk's invariant is "the rows below `y` are already painted", so each
later row's paint must leave them alone — and `Matches`, a statement about **one** row, cannot
say that. `OffRow` is the missing half, and it is the cross-row catastrophe `RowOk` was guarding
against stated positively. -/

/-- **What a row's paint owes the grid walk**: it changes no cell outside row `y`, resizes
no row, and changes neither dimension. Composable by `trans`, which is the whole point —
the row's bytes arrive in pieces (a pen prefix, a glyph, its marks) and each piece
must be transparent off row `y`. -/
structure OffRow (y : Nat) (u u' : Vt) : Prop where
  /-- Bounded to rows the grid actually has, and that bound is load-bearing: out of range
  `getRow` returns `blankRow cols pen`, so a **pen change** alters it. The grid walk only
  ever reads rows in the grid. -/
  cells : ∀ i y', y' ≠ y → y' < u.grid.size → u'.getCell i y' = u.getCell i y'
  sizes : ∀ y', (u'.getRow y').size = (u.getRow y').size
  gridSize : u'.grid.size = u.grid.size
  cols : u'.cols = u.cols
  /-- A row's paint pushes nothing to scrollback: the history keeps its rows where they are,
  however they end. `cells` cannot supply this: at `rows = 1` a scroll rewrites only row `y`, so
  `cells` is vacuous while the ring grows — which is exactly the confusion this field exists to
  make impossible. -/
  sb : u'.sb.Like u.sb
  /-- Nor does it push a row or erase the history, which the ring alone cannot say of a full one:
  its counts stay as they were. -/
  counted : counts u' = counts u

theorem OffRow.refl (y : Nat) (u : Vt) : OffRow y u u :=
  ⟨fun _ _ _ _ => rfl, fun _ => rfl, rfl, rfl, .refl _, rfl⟩

/-- REP's character is no cell's: setting it keeps a row frame. -/
theorem OffRow.set_last {y : Nat} {u u' : Vt} (l : Option Char) (h : OffRow y u u') :
    OffRow y u { u' with last := l } := ⟨h.cells, h.sizes, h.gridSize, h.cols, h.sb, h.counted⟩

/-- How the rows end is no cell's either: setting it with REP's character keeps a row frame. -/
theorem OffRow.set_last_ends {y : Nat} {u u' : Vt} (l : Option Char) (e : Array End)
    (h : OffRow y u u') : OffRow y u { u' with last := l, ends := e } :=
  ⟨h.cells, h.sizes, h.gridSize, h.cols, h.sb, h.counted⟩

/-- Rule A keeps a row frame. -/
theorem OffRow.unpadAbove {y : Nat} {u u' : Vt} (y' : Nat) (on : Bool) (h : OffRow y u u') :
    OffRow y u (u'.unpadAbove y' on) :=
  ⟨h.cells, h.sizes, h.gridSize, h.cols, (like_unpadAbove u' y' on).trans h.sb, h.counted⟩

theorem OffRow.trans {y : Nat} {u u' u'' : Vt} (h1 : OffRow y u u') (h2 : OffRow y u' u'') :
    OffRow y u u'' :=
  ⟨fun i y' hne hlt =>
    (h2.cells i y' hne
          (by
            rw [h1.gridSize]; exact hlt)).trans
      (h1.cells i y' hne hlt),
    fun y' => (h2.sizes y').trans (h1.sizes y'), h2.gridSize.trans h1.gridSize,
    h2.cols.trans h1.cols, h2.sb.trans h1.sb, h2.counted.trans h1.counted⟩

/-- A stream that writes no cell at all is transparent off every row. Covers the pen
prefix. -/
theorem OffRow.of_grid_eq {y : Nat} {u u' : Vt} (hg : u'.grid = u.grid) (hc : u'.cols = u.cols)
    (hsb : u'.sb = u.sb) (hcounts : counts u' = counts u) : OffRow y u u' := by
  refine ⟨fun i y' _ hlt => ?_, fun y' => ?_, by rw [hg], hc, .of_eq hsb, hcounts⟩
  · show
      Array.getD (u'.grid.getD y' (blankRow u'.cols u'.pen)) i default =
        Array.getD (u.grid.getD y' (blankRow u.cols u.pen)) i default
    rw [hg, getD_of_lt u.grid y' (blankRow u'.cols u'.pen) (blankRow u.cols u.pen) hlt]
  · show
      (u'.grid.getD y' (blankRow u'.cols u'.pen)).size =
        (u.grid.getD y' (blankRow u.cols u.pen)).size
    rw [hg]
    by_cases hlt : y' < u.grid.size
    · rw [getD_of_lt u.grid y' (blankRow u'.cols u'.pen) (blankRow u.cols u.pen) hlt]
    · rw [Array.getD, dite_eq_right hlt, Array.getD, dite_eq_right hlt]
      show (blankRow u'.cols u'.pen).size = (blankRow u.cols u.pen).size
      simp [blankRow, hc]

theorem offRow_penSgr {w : Vt} (y : Nat) (p : Pen) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    OffRow y w (w.feed (penSgr p)) :=
  OffRow.of_grid_eq (by rw [penSgr_feed p hg hu]) (by rw [penSgr_feed p hg hu])
    (by rw [penSgr_feed p hg hu]) (by rw [penSgr_feed p hg hu])

theorem offRow_pen_prefix {w : Vt} (y : Nat) (c : Cell) (p : Pen) (hg : w.pstate = .ground)
    (hu : w.u8need = 0) :
    OffRow y w (w.feed (if c.pen == p then ([] : Bytes) else penSgr c.pen)) := by
  by_cases hpe : c.pen == p
  · rw [ite_eq_left hpe]; exact OffRow.refl y w
  · rw [ite_eq_right hpe]; exact offRow_penSgr y c.pen hg hu

/-! ### `OffRow` for the cell rungs

Each mirrors a rung's hypotheses, because each needs the same reduction of the print to
its write — the general statement for `print` would have to reason through `printWrap`'s
scroll, which is precisely the cross-row catastrophe these hypotheses rule out. -/

/-- **A narrow cell's bytes touch no other row.** Serves both the interior and the margin
rung: the advance differs, `getCell_printAdvance` does not care. -/
theorem offRow_narrow {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hpend : P.pending = false) (hwid : (g.at k).width = 1)
    (hmk : (g.at k).marks = []) : OffRow P.y w (w.feed (cellText (g.at k))) := by
  have hem : Emittable (g.at k).base := (hrow.cells k).base
  have hpc : w.printChar (g.at k).base = (g.at k).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hem
  have hcw : charWidth (g.at k).base = 1 :=
    charWidth_of_glyphWidth_one (((hrow.cells k).width (by omega)).trans hwid)
  have harm : w.cursor.armed = false := by rw [hm.arm, hpend]
  have hfeed : w.feed (cellText (g.at k)) = w.print (g.at k).base := by
    rw [cellText_feed_of_width (g.at k) (by omega) hm.ground hm.u8need hm.u8acc, hmk,
      safeChar_of_emittable hem]
    rfl
  have hgs : w.cursor.y < w.clearPending.grid.size := by
    show w.cursor.y < w.grid.size
    rw [hm.curY]; exact hm.inGrid
  rw [hfeed, print_narrow_eq hpc hcw hm.ins harm]
  refine OffRow.set_last _ (OffRow.unpadAbove _ _ ?_)
  obtain ⟨hc, hgz, hr⟩ :=
    write_shape w.clearPending w.cursor.x w.cursor.y
      { base := (g.at k).base, marks := [], width := 1, pen := w.pen } 1 hgs
  refine ⟨fun i y' hne _ => ?_, fun y' => ?_, ?_, ?_, .of_eq ?_, ?_⟩
  · rw [getCell_write_off w.clearPending w.cursor.x w.cursor.y _ 1 i y'
        (by
          rw [hm.curY]; exact hne)]
    exact getCell_clearPending w i y'
  · rw [hr y']
    show (w.clearPending.getRow y').size = (w.getRow y').size
    unfold Vt.getRow; rw [frame_clearPending]
  · rw [hgz]; exact congrArg Array.size (grid_clearPending w)
  · rw [hc]; rw [frame_clearPending]
  · rw [frame_printAdvance, frame_mendRow, frame_putCell, frame_clearPending]
  · rw [frame_printAdvance, frame_mendRow, frame_putCell, frame_clearPending]

/-- **A wide glyph's bytes touch no other row**, base and shadow together. The glyph joins no
flag before it (`hj`). -/
theorem offRow_wide {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hmk : (g.at k).marks = [])
    (hj : w.joinsFlag (g.at k).base = false) : OffRow P.y w (w.feed (cellText (g.at k))) := by
  have hem : Emittable (g.at k).base := (hrow.cells k).base
  have hpc : w.printChar (g.at k).base = (g.at k).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hem
  have hcw : charWidth (g.at k).base = 2 := by
    have h := (hrow.cells k).width (by rw [hwid]; omega)
    rw [hmk, glyphWidth_nil, hwid] at h
    exact h
  have harm : w.cursor.armed = false := by rw [hm.arm, hpend]
  have hx : w.cursor.x = k := by rw [hm.curX, hPx]
  have hfitc : w.cursor.x + 1 < w.cols := by
    rw [hx]; exact hfit
  have hfeed : w.feed (cellText (g.at k)) = w.print (g.at k).base := by
    rw [cellText_feed_of_width (g.at k) (by omega) hm.ground hm.u8need hm.u8acc, hmk,
      safeChar_of_emittable hem]
    rfl
  have hgs : w.cursor.y < w.clearPending.grid.size := by
    show w.cursor.y < w.grid.size
    rw [hm.curY]; exact hm.inGrid
  rw [hfeed, print_wide_eq hpc hcw hm.ins harm hfitc hj]
  refine OffRow.set_last _ (OffRow.unpadAbove _ _ ?_)
  obtain ⟨hc, hgz, hr⟩ :=
    write_shape2 w.clearPending w.cursor.x w.cursor.y
      { base := (g.at k).base, marks := [], width := 2, pen := w.pen }
      (Cell.shadow { base := (g.at k).base, marks := [], width := 2, pen := w.pen }) 2 hgs
  refine ⟨fun i y' hne _ => ?_, fun y' => ?_, ?_, ?_, .of_eq ?_, ?_⟩
  · rw [getCell_write2_off w.clearPending w.cursor.x w.cursor.y _ _ 2 i y'
        (by
          rw [hm.curY]; exact hne)]
    exact getCell_clearPending w i y'
  · rw [hr y']
    show (w.clearPending.getRow y').size = (w.getRow y').size
    unfold Vt.getRow; rw [frame_clearPending]
  · rw [hgz]; exact congrArg Array.size (grid_clearPending w)
  · rw [hc]; rw [frame_clearPending]
  · rw [frame_printAdvance]; dsimp only; rw [frame_mendRow]; dsimp only
    rw [frame_putCell]; dsimp only; rw [frame_putCell]; dsimp only; rw [frame_clearPending]
  · simp only [counts]; rw [frame_printAdvance]; dsimp only; rw [frame_mendRow]; dsimp only
    rw [frame_putCell]; dsimp only; rw [frame_putCell]; dsimp only; rw [frame_clearPending]

/-- **A combining mark's bytes touch no other row.** Mirrors `mark_step`: `mark_print` reduces
the print to its write in each of its four cases (`Aims`). -/
theorem offRow_mark {cols : Nat} {w : Vt} {Q : PaintState} {g : Row} {wcol kf : Nat}
    {done : List Char} (hrow : RowOk cols g) (hwid : (g.at wcol).width ≠ 0) (hwcol : wcol < cols)
    (hlt : wcol < kf) (hdisj : Aims g wcol kf Q) (hm : Matches w Q (withMarks g wcol done) kf)
    (m : Char) (hc : CellOk { g.at wcol with marks := done ++ [m] }) :
    OffRow Q.y w (w.print (safeChar m)) := by
  have hkg : wcol < g.size := by
    rw [hrow.size]; exact hwcol
  have hgs : Q.y < w.grid.size := hm.inGrid
  rw [safeChar_of_emittable
      (MarksOk.emittable hc.marks m (List.mem_append_right _ List.mem_cons_self)),
    (mark_print hwid hkg hlt hdisj hm hc).1]
  refine OffRow.set_last_ends _ _ ?_
  refine
    ⟨fun i y' hne _ => getCell_mark_off w wcol Q.y _ i y' hne, fun y' => ?_, ?_, ?_, .of_eq ?_, ?_⟩
  · rw [size_getRow_mendRow _ Q.y
        (by
          rw [grid_size_putCell]; exact hgs)
        y',
      size_getRow_putCell_any w wcol Q.y _ hgs y']
  · rw [grid_size_mendRow, grid_size_putCell]
  · rw [frame_mendRow, frame_putCell]
  · rw [frame_mendRow, frame_putCell]
  · rw [frame_mendRow, frame_putCell]

/-- **The mark loop is transparent off its row.** Runs the same recursion as `marks_fold`,
carrying `Matches` alongside so each step's `offRow_mark` has its hypotheses. -/
theorem offRow_marks_fold {cols : Nat} {Q : PaintState} {g : Row} {wcol kf : Nat}
    (hrow : RowOk cols g) (hwid : (g.at wcol).width ≠ 0) (hwcol : wcol < cols) (hlt : wcol < kf)
    (hdisj : Aims g wcol kf Q) :
    ∀ (rest : List Char) (u : Vt) (acc : List Char),
      (∀ pre, pre <+: rest → CellOk { g.at wcol with marks := acc ++ pre }) →
        u.cols = cols →
        Matches u Q (withMarks g wcol acc) kf →
        OffRow Q.y u (rest.foldl (fun w c => w.print (safeChar c)) u)
  | [], u, _, _, _, _ => OffRow.refl Q.y u
  | m :: rest, u, acc, hok, hucols, hu => by
    have hc1 : CellOk { g.at wcol with marks := acc ++ [m] } := hok [m] ⟨rest, rfl⟩
    have hsafe : safeChar m = m :=
      safeChar_of_emittable
        (MarksOk.emittable hc1.marks m (List.mem_append_right _ List.mem_cons_self))
    have hoff := offRow_mark hrow hwid hwcol hlt hdisj hu m hc1
    have hstep := mark_step (w := u) hrow hucols hwid hwcol hlt hdisj hu m hc1
    have hucols' : (u.print (safeChar m)).cols = cols := by
      rw [cols_print]; exact hucols
    have hrec :=
      offRow_marks_fold hrow hwid hwcol hlt hdisj rest (u.print (safeChar m)) (acc ++ [safeChar m])
        (fun pre hp => by
          obtain ⟨t, ht⟩ := hp
          rw [hsafe, List.append_assoc, List.singleton_append]
          exact hok (m :: pre) ⟨t, by rw [List.cons_append, ht]⟩)
        hucols' hstep
    rw [List.foldl_cons]
    exact hoff.trans hrec

/-- **A narrow cell with its marks is transparent off its row**, for either base step: the base
glyph (`offRow_narrow`) then the loop (`offRow_marks_fold`), composed by `trans`. Its hypotheses
are `step_narrow_marks_gen`'s. -/
theorem offRow_narrow_marks_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat}
    (hrow : RowOk w.cols g) (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false)
    (hwid : (g.at k).width = 1) (hpen : (g.at k).pen = P.pen) (hy : P'.y = P.y)
    (hp : P'.pen = P.pen)
    (hadv :
      (k + 1 < w.cols ∧ P'.x = k + 1 ∧ P'.pending = false) ∨
        (k < w.cols ∧ w.cols ≤ k + 1 ∧ P'.x = k ∧ P'.pending = true)) :
    OffRow P.y w (w.feed (cellText (g.at k))) := by
  have hk : k < w.cols := by rcases hadv with h | h <;> omega
  have hc := hrow.cells k
  have hbw : charWidth (g.at k).base = 1 :=
    charWidth_of_glyphWidth_one ((hc.width (by omega)).trans hwid)
  obtain ⟨hrow0, hwid0, hmk0, hpen0, hm0, hbtext⟩ :=
    strip_marks hrow hm hk hwid hbw (by decide) hpen
  have hoffbase : OffRow P.y w (w.feed (cellText ((withMarks g k []).at k))) :=
    offRow_narrow hrow0 hm0 hpend hwid0 hmk0
  have hbase := step_narrow_gen hrow0 hm0 hPx hpend hwid0 hmk0 hpen0 hy hp hadv
  rw [hbtext] at hoffbase hbase
  have hucols : (w.feed (utf8 (safeChar (g.at k).base))).cols = w.cols := by
    rw [utf8_feed (safeChar (g.at k).base) (safeChar_printable (g.at k).base) hm.ground hm.u8need
        hm.u8acc]
    exact cols_print w (safeChar (g.at k).base)
  have hoffmarks :=
    offRow_marks_fold (Q := P') hrow (by omega) hk (by omega : k < k + 1)
      (hadv.elim (fun h => Or.inl ⟨h.2.1, h.2.2⟩) fun h => Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2⟩))
      (g.at k).marks (w.feed (utf8 (safeChar (g.at k).base))) []
      (fun pre hp => by
        rw [List.nil_append]
        exact cellOk_of_prefix hc hp fun h0 => glyphWidth_prefix hc hp (hbw.trans hwid.symm) h0)
      hucols hbase
  rw [hy] at hoffmarks
  rw [cellText_of_width hrow (by omega), feed_append,
    utf8s_feed (g.at k).marks hbase.ground hbase.u8need hbase.u8acc]
  exact hoffbase.trans hoffmarks

/-- `offRow_narrow_marks_gen` in the interior. -/
theorem offRow_narrow_marks {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 1) (hpen : (g.at k).pen = P.pen) :
    OffRow P.y w (w.feed (cellText (g.at k))) :=
  offRow_narrow_marks_gen (P' := { P with x := k + 1, pending := false }) hrow hm hPx hpend hwid
    hpen rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)

/-- At the right margin the base print clamps and arms wrap-pending. -/
theorem offRow_narrow_margin_marks {w : Vt} {P : PaintState} {g : Row} {k : Nat}
    (hrow : RowOk w.cols g) (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false)
    (hk : k < w.cols) (hmar : w.cols ≤ k + 1) (hwid : (g.at k).width = 1)
    (hpen : (g.at k).pen = P.pen) : OffRow P.y w (w.feed (cellText (g.at k))) :=
  offRow_narrow_marks_gen (P' := { P with pending := true }) hrow hm hPx hpend hwid hpen rfl rfl
    (Or.inr ⟨hk, hmar, hPx, rfl⟩)

/-- **A wide glyph carrying marks is transparent off its row**, for either base step: the base
glyph and its shadow (`offRow_wide`) then the loop (`offRow_marks_fold`), composed by `trans`.
The marks aim at the shadow, which `printMark` follows back to the glyph. Its hypotheses are
`step_wide_marks_gen`'s. -/
theorem offRow_wide_marks_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat}
    (hrow : RowOk w.cols g) (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false)
    (hfit : k + 1 < w.cols) (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 2)
    (hpen : (g.at k).pen = P.pen) (hy : P'.y = P.y) (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true))
    (hj : w.joinsFlag (g.at k).base = false) :
    OffRow P.y w (w.feed (cellText (g.at k))) := by
  have hc := hrow.cells k
  obtain ⟨hrow0, hwid0, hmk0, hpen0, hm0, hbtext⟩ :=
    strip_marks hrow hm (by omega) hwid hbw (by decide) hpen
  have hj0 : w.joinsFlag ((withMarks g k []).at k).base = false := by
    rw [(withMarks_keeps g k [] k).1]; exact hj
  have hoffbase : OffRow P.y w (w.feed (cellText ((withMarks g k []).at k))) :=
    offRow_wide hrow0 hm0 hPx hpend hfit hwid0 hmk0 hj0
  have hbase := step_wide_gen hrow0 hm0 hPx hpend hfit hwid0 hmk0 hpen0 hy hp hadv hj0
  rw [hbtext] at hoffbase hbase
  have hucols : (w.feed (utf8 (safeChar (g.at k).base))).cols = w.cols := by
    rw [utf8_feed (safeChar (g.at k).base) (safeChar_printable (g.at k).base) hm.ground hm.u8need
        hm.u8acc]
    exact cols_print w (safeChar (g.at k).base)
  have hsh : (g.at (k + 1)).width = 0 := by
    rw [(hrow.pairs k).1 hwid]; rfl
  have haim : Aims g k (k + 2) P' := by
    refine Or.inr (Or.inr ⟨hsh, by omega, ?_⟩)
    rcases hadv with ⟨-, hx, hpd⟩ | ⟨hmar, hx, hpd⟩
    · exact Or.inl ⟨hx, hpd⟩
    · exact Or.inr ⟨by omega, hpd⟩
  have hoffmarks :=
    offRow_marks_fold (Q := P') hrow (by omega) (by omega : k < w.cols) (by omega : k < k + 2)
      haim (g.at k).marks (w.feed (utf8 (safeChar (g.at k).base))) []
      (fun pre hp => by
        rw [List.nil_append]
        exact cellOk_of_prefix hc hp fun h0 => glyphWidth_prefix hc hp (hbw.trans hwid.symm) h0)
      hucols hbase
  rw [hy] at hoffmarks
  rw [cellText_of_width hrow (by omega), feed_append,
    utf8s_feed (g.at k).marks hbase.ground hbase.u8need hbase.u8acc]
  exact hoffbase.trans hoffmarks

/-- The print `print_widen` describes pushes nothing to the history and counts nothing. -/
theorem print_widen_history {v : Vt} {k : Nat} {c : Cell} {m : Char} (hpc : v.printChar m = m)
    (hmw : charWidth m = 0) (hx : v.cursor.x = k + 1) (hpd : v.cursor.pending = false)
    (hc : v.getCell k v.cursor.y = c) (hcw : c.width = 1) (hcap : c.marks.length < 8)
    (hg : Ref.glyphWidth c.base (c.marks ++ [m]) = 2) (hfit : k + 1 < v.cols) :
    (v.print m).sb.Like v.sb ∧ counts (v.print m) = counts v := by
  have hx1 : v.cursor.x - 1 = k := by omega
  have hmc : v.markCol = k := by
    rw [markCol_back hpd (by rw [hx1, hc, hcw]; decide), hx1]
  have hwd : v.widens m = true := by
    unfold Vt.widens
    dsimp only
    rw [hmc, hc, hcw, hg]
    simp [hcap]
  have hpw :
      v.printWiden m =
        Vt.layWide { v with cursor := { v.cursor with x := k, pending := false, armed := false } }
          { c with marks := c.marks ++ [m], width := 2 } := by
    unfold Vt.printWiden
    simp only [hmc, hc]
    exact ite_eq_left hfit
  have hpr :
      (v.print m).sb = (v.printWiden m).sb ∧ counts (v.print m) = counts (v.printWiden m) := by
    unfold Vt.print
    simp only [hpc]
    rw [ite_eq_left (show (charWidth m == 0 || v.joinsFlag m) = true by simp [hmw]),
      ite_eq_left hwd]
    split <;> exact ⟨rfl, rfl⟩
  rw [hpr.1, hpr.2, hpw]
  unfold Vt.layWide
  dsimp only
  refine ⟨(like_unpadAbove _ _ _).trans (.of_eq ?_), ?_⟩
  · split <;> rfl
  · split <;> rfl

/-- **The print VS16 widens a glyph with touches no other row**: `print_widen` writes the glyph
and its shadow on the cursor's row, and the print pushes nothing to the history. -/
theorem offRow_widen {v : Vt} {k : Nat} {c : Cell} {m : Char} (hpc : v.printChar m = m)
    (hmw : charWidth m = 0) (hx : v.cursor.x = k + 1) (hpd : v.cursor.pending = false)
    (hc : v.getCell k v.cursor.y = c) (hcw : c.width = 1) (hcap : c.marks.length < 8)
    (hg : Ref.glyphWidth c.base (c.marks ++ [m]) = 2) (hfit : k + 1 < v.cols)
    (hy : v.cursor.y < v.grid.size) : OffRow v.cursor.y v (v.print m) := by
  obtain ⟨G, hG⟩ : ∃ G : Cell, { c with marks := c.marks ++ [m], width := 2 } = G := ⟨_, rfl⟩
  have hgrid := (print_widen hpc hmw hx hpd hc hcw hcap hg hfit hG).1
  have hcols : (v.print m).cols = v.cols := cols_print v m
  have hpen : (v.print m).pen = v.pen := pen_print v m
  have hgs1 : v.cursor.y < (v.putCell k v.cursor.y G).grid.size := by
    rw [grid_size_putCell]; exact hy
  have hgs2 :
      v.cursor.y <
        ((v.putCell k v.cursor.y G).putCell (k + 1) v.cursor.y (Cell.shadow G)).grid.size := by
    rw [grid_size_putCell]; exact hgs1
  refine
    ⟨fun i y' hne _ => ?_, fun y' => ?_, ?_, hcols,
      (print_widen_history hpc hmw hx hpd hc hcw hcap hg hfit).1,
      (print_widen_history hpc hmw hx hpd hc hcw hcap hg hfit).2⟩
  · rw [getCell_congr hgrid (hcols.trans rfl) (hpen.trans rfl)]
    exact
      (getCell_printAdvance _ 0 i y').symm.trans
        (getCell_write2_off v k v.cursor.y G (Cell.shadow G) 0 i y' hne)
  · rw [getRow_congr hgrid (hcols.trans rfl) (hpen.trans rfl), size_getRow_mendRow _ _ hgs2,
      size_getRow_putCell_any _ _ _ _ hgs1, size_getRow_putCell_any _ _ _ _ hy]
  · rw [hgrid, grid_size_mendRow, grid_size_putCell, grid_size_putCell]

/-- **A narrow glyph VS16 widens is transparent off its row**: the base glyph (`offRow_narrow`),
the marks before VS16 (`offRow_marks_fold`), VS16 laying the glyph and its shadow
(`offRow_widen`), and the marks after it, composed by `trans`. Its hypotheses are
`step_vs16_gen`'s. -/
theorem offRow_vs16_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 1) (hpen : (g.at k).pen = P.pen)
    (hy : P'.y = P.y) (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true)) :
    OffRow P.y w (w.feed (cellText (g.at k))) := by
  have hkg : k < g.size := by
    rw [hrow.size]; omega
  have hk1 : k + 1 < g.size := by
    rw [hrow.size]; exact hfit
  have hc := hrow.cells k
  have hgw : Ref.glyphWidth (g.at k).base (g.at k).marks = 2 := (hc.width (by omega)).trans hwid
  have hvin : '\uFE0F' ∈ (g.at k).marks := by
    rcases charWidth_of_glyphWidth_two hgw with h | h
    · rw [hbw] at h
      exact absurd h (by decide)
    · exact h.2
  obtain ⟨before, after, hsplit, hnot⟩ := split_first hvin
  have hpb : before <+: (g.at k).marks := ⟨'\uFE0F' :: after, hsplit.symm⟩
  have hem : ∀ m ∈ (g.at k).marks, Emittable m := MarksOk.emittable hc.marks
  have hv0 : charWidth '\uFE0F' = 0 :=
    MarksOk.width_zero (regional_of_width (by rw [hbw]; decide)) hc.marks _ hvin
  have hve : Emittable '\uFE0F' := hem _ hvin
  have hkN : k < (narrowRow g k).size := by
    rw [size_narrowRow]; exact hkg
  have hrowN : RowOk w.cols (narrowRow g k) := rowOk_narrowRow hrow hwid hbw hk1
  have hwidN : ((narrowRow g k).at k).width = 1 :=
    (congrArg Cell.width (at_narrowRow_self hk1)).trans rfl
  have hmkN : ((narrowRow g k).at k).marks = [] :=
    (congrArg Cell.marks (at_narrowRow_self hk1)).trans rfl
  have hpenN : ((narrowRow g k).at k).pen = P.pen :=
    (congrArg Cell.pen (at_narrowRow_self hk1)).trans hpen
  have hm0 : Matches w P (narrowRow g k) k :=
    matches_below (fun j hj => at_narrowRow_ne (by omega) (by omega)) hm
  have hoffbase : OffRow P.y w (w.feed (cellText ((narrowRow g k).at k))) :=
    offRow_narrow hrowN hm0 hpend hwidN hmkN
  have hbase :=
    step_narrow_gen (P' := { P with x := k + 1, pending := false }) hrowN hm0 hPx hpend hwidN hmkN
      hpenN rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)
  have hbt : cellText ((narrowRow g k).at k) = utf8 (safeChar (g.at k).base) := by
    rw [at_narrowRow_self hk1]
    show utf8 (safeChar (baseGlyph (g.at k).base)) ++ utf8s [] = utf8 (safeChar (g.at k).base)
    rw [baseGlyph_of_width (by rw [hbw]; decide)]
    simp [utf8s]
  rw [hbt] at hbase hoffbase
  have hucols : (w.feed (utf8 (safeChar (g.at k).base))).cols = w.cols := by
    rw [utf8_feed (safeChar (g.at k).base) (safeChar_printable (g.at k).base) hm.ground hm.u8need
        hm.u8acc]
    exact cols_print w (safeChar (g.at k).base)
  have hNW : ∀ j, (narrowRow g k).at j = (withMarks (narrowRow g k) k []).at j := by
    intro j
    by_cases hj : j = k
    · rw [hj, at_withMarks_self _ _ _ hkN]
      exact Cell.ext rfl hmkN rfl rfl
    · rw [at_withMarks_ne _ _ _ _ hj]
  have hokB :
      ∀ pre, pre <+: before → CellOk { (narrowRow g k).at k with marks := [] ++ pre } := by
    intro pre hp
    rw [List.nil_append, at_narrowRow_self hk1]
    exact
      cellOk_of_prefix (c := g.at k) (ms := pre) (n := 1) hc (hp.trans hpb) fun _ =>
        (glyphWidth_of_not_mem fun hv => hnot (hp.subset hv)).trans hbw
  have hoff1 :=
    offRow_marks_fold (Q := { P with x := k + 1, pending := false }) hrowN (by omega)
      (by omega : k < w.cols) (by omega : k < k + 1) (Or.inl ⟨rfl, rfl⟩) before
      (w.feed (utf8 (safeChar (g.at k).base))) [] hokB hucols (matches_row_congr hNW hbase)
  have hfold1 :=
    marks_fold (Q := { P with x := k + 1, pending := false }) hrowN (by omega)
      (by omega : k < w.cols) (by omega : k < k + 1) (Or.inl ⟨rfl, rfl⟩) before
      (w.feed (utf8 (safeChar (g.at k).base))) [] hokB hucols (matches_row_congr hNW hbase)
  rw [map_safeChar_id before (fun x hx => hem x (hpb.subset hx)), List.nil_append] at hfold1
  have hcols1 :
      (before.foldl (fun w c => w.print (safeChar c))
            (w.feed (utf8 (safeChar (g.at k).base)))).cols =
        w.cols :=
    (foldl_print_cols before _).trans hucols
  have hcT : CellOk { g.at k with marks := before ++ ['\uFE0F'] } :=
    cellOk_of_prefix (ms := before ++ ['\uFE0F']) (n := (g.at k).width) hc
      ⟨after, by rw [hsplit, List.append_assoc, List.singleton_append]⟩ fun _ =>
      (glyphWidth_of_mem hbw (List.mem_append_right _ List.mem_cons_self)).trans hwid.symm
  have hrowT : RowOk w.cols (withMarks g k (before ++ ['\uFE0F'])) :=
    rowOk_withMarks hrow (by omega) hcT
  have hkeepT := withMarks_keeps g k (before ++ ['\uFE0F']) k
  have hm2 :=
    step_vs16_gen hrowT
      (matches_below (fun j hj => at_withMarks_ne g k (before ++ ['\uFE0F']) j (by omega)) hm)
      hPx hpend hfit (hkeepT.2.1.trans hwid) (by rw [hkeepT.1]; exact hbw)
      (hkeepT.2.2.trans hpen) hy hp hadv
  have htext :
      cellText ((withMarks g k (before ++ ['\uFE0F'])).at k) =
        utf8 (safeChar (g.at k).base) ++ utf8s (before ++ ['\uFE0F']) := by
    rw [cellText_of_width hrowT (by rw [hkeepT.2.1]; omega), hkeepT.1]
    exact
      congrArg (fun c : Cell => utf8 (safeChar (g.at k).base) ++ utf8s c.marks)
        (at_withMarks_self g k _ hkg)
  rw [htext, feed_append, utf8s_feed _ hbase.ground hbase.u8need hbase.u8acc] at hm2
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hm2
  rw [safeChar_of_emittable hve] at hm2
  rw [cellText_of_width hrow (by omega), feed_append,
    utf8s_feed (g.at k).marks hbase.ground hbase.u8need hbase.u8acc, hsplit]
  simp only [List.foldl_append, List.foldl_cons]
  rw [safeChar_of_emittable hve]
  generalize
    before.foldl (fun w c => w.print (safeChar c)) (w.feed (utf8 (safeChar (g.at k).base))) =
      w1 at hfold1 hcols1 hoff1 hm2 ⊢
  have hc1 : w1.getCell k w1.cursor.y = { g.at k with marks := before, width := 1 } :=
    (congrArg (w1.getCell k) hfold1.curY).trans
      ((hfold1.cells k (by omega)).trans
        ((at_withMarks_self _ _ _ hkN).trans
          (congrArg (fun c : Cell => { c with marks := before }) (at_narrowRow_self hk1))))
  have hcapb : before.length < 8 := by
    have h8 := hc.marksLe
    rw [hsplit, List.length_append, List.length_cons] at h8
    omega
  have hy1 : w1.cursor.y < w1.grid.size := by
    rw [hfold1.curY]; exact hfold1.inGrid
  have hoffV :=
    offRow_widen (k := k) (printChar_id_of_ascii hfold1.ascii0 hfold1.ascii1 hve) hv0 hfold1.curX
      hfold1.pend hc1 rfl hcapb
      (glyphWidth_of_mem hbw (List.mem_append_right _ List.mem_cons_self)) (by omega) hy1
  have hyw : w1.cursor.y = P.y := hfold1.curY
  rw [hyw] at hoffV
  have hsh : (g.at (k + 1)).width = 0 := by
    rw [(hrow.pairs k).1 hwid]; rfl
  have haim : Aims g k (k + 2) P' := by
    refine Or.inr (Or.inr ⟨hsh, by omega, ?_⟩)
    rcases hadv with ⟨-, hx, hpd⟩ | ⟨hmar, hx, hpd⟩
    · exact Or.inl ⟨hx, hpd⟩
    · exact Or.inr ⟨by omega, hpd⟩
  have hoff2 :=
    offRow_marks_fold (Q := P') hrow (by omega) (by omega : k < w.cols) (by omega : k < k + 2) haim
      after (w1.print '\uFE0F') (before ++ ['\uFE0F'])
      (fun pre hp => by
        obtain ⟨t, ht⟩ := hp
        exact
          cellOk_of_prefix (ms := (before ++ ['\uFE0F']) ++ pre) (n := (g.at k).width) hc
            ⟨t, by rw [hsplit, ← ht]; simp⟩ fun _ =>
            (glyphWidth_of_mem hbw (by simp)).trans hwid.symm)
      ((cols_print w1 _).trans hcols1) hm2
  rw [hy] at hoff2
  exact ((hoffbase.trans hoff1).trans hoffV).trans hoff2

/-- **A cell of two columns is transparent off its row, whichever way it is two columns wide**:
a base of two columns with its marks, which joins no flag before it (`hj`), or a base of one
column VS16 widens. Its hypotheses are `step_two_gen`'s. -/
theorem offRow_two_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hpen : (g.at k).pen = P.pen) (hy : P'.y = P.y)
    (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true))
    (hj : w.joinsFlag (g.at k).base = false) :
    OffRow P.y w (w.feed (cellText (g.at k))) := by
  rcases charWidth_of_glyphWidth_two (((hrow.cells k).width (by omega)).trans hwid) with h2 | h1
  · exact offRow_wide_marks_gen hrow hm hPx hpend hfit hwid h2 hpen hy hp hadv hj
  · exact offRow_vs16_gen hrow hm hPx hpend hfit hwid h1.1 hpen hy hp hadv

/-- `offRow_two_gen` in the interior (`k + 2 < cols`). -/
theorem offRow_two {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit2 : k + 2 < w.cols)
    (hwid : (g.at k).width = 2) (hpen : (g.at k).pen = P.pen)
    (hj : w.joinsFlag (g.at k).base = false) : OffRow P.y w (w.feed (cellText (g.at k))) :=
  offRow_two_gen (P' := { P with x := k + 2, pending := false }) hrow hm hPx hpend (by omega) hwid
    hpen rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩) hj

/-- `offRow_two_gen` for a cell whose shadow is the final column. -/
theorem offRow_two_margin {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hmar : w.cols ≤ k + 2) (hwid : (g.at k).width = 2) (hpen : (g.at k).pen = P.pen)
    (hj : w.joinsFlag (g.at k).base = false) : OffRow P.y w (w.feed (cellText (g.at k))) :=
  offRow_two_gen (P' := { P with x := w.cols - 1, pending := true }) hrow hm hPx hpend hfit hwid
    hpen rfl rfl (Or.inr ⟨hmar, rfl, rfl⟩) hj

/-- **The row walk.** Feeding `rowSlot` folded over the cells from column `n` onward carries
the receiver from frontier `n` to the full row. Peels a narrow cell (advance one) or a wide
pair (advance two) each step; `Matches.frontier` rules out ever landing on a shadow. The
final pen is `rowAnsi`'s returned pen, so a grid can thread it into the next row. The row holds
no cell back (`Joinless`), so no glyph of two columns joins a flag before it. -/
theorem paint_range {cols : Nat} {g : Row} {Y : Nat} (hrow : RowOk cols g) (hjl : Joinless g) :
    ∀ (m n : Nat) (w : Vt) (pen : Pen),
      w.cols = cols →
        n + m = cols →
        0 < m →
        Matches w { x := n, y := Y, pen := pen, pending := false } g n →
        ∃ pd : Bool,
          Matches (w.feed (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).1)
              { x := cols - 1, y := Y,
                pen := (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).2,
                pending := pd }
              g cols ∧
            OffRow Y w
              (w.feed
                (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n w pen hcols hsum hm0 hmatch
    have hncols : n < cols := by omega
    rw [range_map_cons g n m hm0, List.foldl_cons]
    by_cases hw0 : (g.at n).width = 0
    · exfalso
      obtain ⟨hne0, hprev⟩ := (hrow.pairs n).2 hw0
      rcases hmatch.frontier with hz | hne
      · exact hne0 hz
      · exact hne hprev
    have hwle : (g.at n).width ≤ 2 := by
      have h := glyphWidth_le (g.at n).base (g.at n).marks
      rw [(hrow.cells n).width hw0] at h
      exact h
    rw [rowSlot_eq_glyph (g.at n) pen hw0]
    have hm1 := pen_prefix_matches hmatch (g.at n)
    have hw1c :
      (w.feed (if (g.at n).pen == pen then ([] : Bytes) else penSgr (g.at n).pen)).cols = cols := by
      rw [pen_prefix_cols (g.at n) pen hmatch.ground hmatch.u8need]; exact hcols
    by_cases hw1 : (g.at n).width = 1
    ·
      by_cases hmar : n + 1 < cols
      ·
        obtain ⟨hs1, hs2⟩ :=
          rowSlot_fold_split ((List.range (m - 1)).map (fun i => g.at (n + 1 + i)))
            ((if (g.at n).pen == pen then [] else penSgr (g.at n).pen) ++ cellText (g.at n))
            (g.at n).pen
        rw [hs1, hs2, feed_append, feed_append]
        have hstep :=
          step_narrow_marks (hw1c ▸ hrow) hm1 rfl rfl
            (by
              rw [hw1c]; exact hmar)
            hw1 rfl
        obtain ⟨pd, hM, hO⟩ :=
          ih (m - 1) (by omega) (n + 1) _ (g.at n).pen
            (by
              rw [cellText_cols (g.at n) hm1.ground hm1.u8need hm1.u8acc]; exact hw1c)
            (by omega) (by omega) hstep
        exact
          ⟨pd, hM,
            ((offRow_pen_prefix Y (g.at n) pen hmatch.ground hmatch.u8need).trans
                  (offRow_narrow_marks (hw1c ▸ hrow) hm1 rfl rfl
                    (by
                      rw [hw1c]; exact hmar)
                    hw1 rfl)).trans
              hO⟩
      ·
        have hmeq : n + 1 = cols := by omega
        have hm2 : m = 1 := by omega
        subst hm2
        simp only [Nat.sub_self, List.range_zero, List.map_nil, List.foldl_nil]
        rw [feed_append]
        have hcell :
          OffRow Y w
            ((w.feed (if (g.at n).pen == pen then ([] : Bytes) else penSgr (g.at n).pen)).feed
              (cellText (g.at n))) :=
          (offRow_pen_prefix Y (g.at n) pen hmatch.ground hmatch.u8need).trans
            (offRow_narrow_margin_marks (hw1c ▸ hrow) hm1 rfl rfl
              (by
                rw [hw1c]; exact hncols)
              (by
                rw [hw1c]; omega)
              hw1 rfl)
        refine ⟨true, ?_, hcell⟩
        have hstep :=
          step_narrow_margin_marks (hw1c ▸ hrow) hm1 rfl rfl
            (by
              rw [hw1c]; exact hncols)
            (by
              rw [hw1c]; omega)
            hw1 rfl
        rw [show cols - 1 = n from by omega, ← hmeq]
        exact hstep
    ·
      have hw2 : (g.at n).width = 2 := by omega
      have hshadow : g.at (n + 1) = Cell.shadow (g.at n) := (hrow.pairs n).1 hw2
      have hn1 : n + 1 < cols := by
        rcases Nat.lt_or_ge (n + 1) cols with h | h
        · exact h
        · exfalso
          have hd : g.at (n + 1) = default :=
            at_of_size_le g (n + 1)
              (by
                rw [hrow.size]; omega)
          rw [hd] at hshadow
          have hcw := congrArg Cell.width hshadow
          rw [show (default : Cell).width = 1 from rfl,
            show (Cell.shadow (g.at n)).width = 0 from rfl] at hcw
          exact absurd hcw (by decide)
      have hshw0 : (g.at (n + 1)).width = 0 := by
        rw [hshadow]; rfl
      have hj := joinsFlag_of_matches (hw1c ▸ hrow) hm1 rfl rfl hw0 fun _ => hjl _
      rw [range_map_cons g (n + 1) (m - 1) (by omega), List.foldl_cons,
        rowSlot_eq_shadow (g.at (n + 1)) _ (g.at n).pen hshw0]
      obtain ⟨hs1, hs2⟩ :=
        rowSlot_fold_split ((List.range (m - 1 - 1)).map (fun i => g.at (n + 1 + 1 + i)))
          ((if (g.at n).pen == pen then [] else penSgr (g.at n).pen) ++ cellText (g.at n))
          (g.at n).pen
      rw [hs1, hs2, feed_append, feed_append]
      by_cases hmar2 : n + 2 < cols
      ·
        have hstep :=
          step_two (hw1c ▸ hrow) hm1 rfl rfl
            (by
              rw [hw1c]; exact hmar2)
            hw2 rfl hj
        obtain ⟨pd, hM, hO⟩ :=
          ih (m - 2) (by omega) (n + 2) _ (g.at n).pen
            (by
              rw [cellText_cols (g.at n) hm1.ground hm1.u8need hm1.u8acc]; exact hw1c)
            (by omega) (by omega) hstep
        exact
          ⟨pd, hM,
            ((offRow_pen_prefix Y (g.at n) pen hmatch.ground hmatch.u8need).trans
                  (offRow_two (hw1c ▸ hrow) hm1 rfl rfl
                    (by
                      rw [hw1c]; exact hmar2)
                    hw2 rfl hj)).trans
              hO⟩
      ·
        have hmeq2 : n + 2 = cols := by omega
        rw [show m - 1 - 1 = 0 from by omega]
        simp only [List.range_zero, List.map_nil, List.foldl_nil, feed_nil]
        have hcell :
          OffRow Y w
            ((w.feed (if (g.at n).pen == pen then ([] : Bytes) else penSgr (g.at n).pen)).feed
              (cellText (g.at n))) :=
          (offRow_pen_prefix Y (g.at n) pen hmatch.ground hmatch.u8need).trans
            (offRow_two_margin (hw1c ▸ hrow) hm1 rfl rfl
              (by
                rw [hw1c]; exact hn1)
              (by
                rw [hw1c]; omega)
              hw2 rfl hj)
        refine ⟨true, ?_, hcell⟩
        have hstep :=
          step_two_margin (hw1c ▸ hrow) hm1 rfl rfl
            (by
              rw [hw1c]; exact hn1)
            (by
              rw [hw1c]; omega)
            hw2 rfl hj
        rw [hw1c] at hstep
        rw [← hmeq2, show n + 2 - 1 = cols - 1 from by omega]
        exact hstep

/-! ### Blank columns past a short paint

A history line that ends hard is written without its trailing blank cells, onto a row whose cells
are all the blank cell `{}`. `Clear` says the columns past the line stay so: every write a cell's
text makes lands before them, and the repair after it keeps a narrow cell. -/

/-- Row `y` of `u` holds the blank cell `{}` at every column from `k` on. -/
def Clear (y k : Nat) (u : Vt) : Prop :=
  ∀ j, k ≤ j → u.getCell j y = {}

theorem Clear.mono {y k k' : Nat} {u : Vt} (h : Clear y k u) (hk : k ≤ k') : Clear y k' u :=
  fun j hj => h j (by omega)

/-- A write before column `k` keeps the row blank from `k` on. -/
theorem clear_putCell {u : Vt} {y k x : Nat} (c : Cell) (hx : x < k) (hy : y < u.grid.size)
    (hC : Clear y k u) : Clear y k (u.putCell x y c) := fun j hj => by
  show ((u.putCell x y c).getRow y).at j = ({} : Cell)
  rw [at_putCell_ne u x y c j (by omega) hy]
  exact hC j hj

/-- A repair of the row keeps it blank from `k` on: it keeps every narrow cell. -/
theorem clear_mendRow {u : Vt} {y k : Nat} (x0 : Nat) (hy : y < u.grid.size) (hC : Clear y k u) :
    Clear y k (u.mendRow x0 y) := fun j hj => by
  have hj' : (u.getRow y).at j = ({} : Cell) := hC j hj
  rw [getCell_mendRow_same u y j hy,
    mend_keeps_narrow (u.getRow y) j (x0 := x0) (by rw [hj']), hj']

/-- A pen change writes no cell. -/
theorem clear_pen_prefix {w : Vt} {y k : Nat} (c : Cell) (p : Pen) (hg : w.pstate = .ground)
    (hu : w.u8need = 0) (hy : y < w.grid.size) (hC : Clear y k w) :
    Clear y k (w.feed (if c.pen == p then ([] : Bytes) else penSgr c.pen)) := by
  by_cases hpe : c.pen == p
  · rw [ite_eq_left hpe]; exact hC
  · rw [ite_eq_right hpe, penSgr_feed c.pen hg hu]
    intro j hj
    show (w.grid.getD y (blankRow w.cols c.pen)).getD j default = {}
    rw [getD_of_lt w.grid y (blankRow w.cols c.pen) (blankRow w.cols w.pen) hy]
    exact hC j hj

/-- A narrow print before column `k`, with wrap-pending clear, keeps the cursor's row blank from
`k` on. -/
theorem clear_print_narrow {v : Vt} {ch : Char} {k : Nat} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 1) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hx : v.cursor.x < k) (hy : v.cursor.y < v.grid.size) (hC : Clear v.cursor.y k v) :
    Clear v.cursor.y k (v.print ch) := by
  have hy' : v.cursor.y < v.clearPending.grid.size := hy
  have hC' : Clear v.cursor.y k v.clearPending := fun j hj =>
    (getCell_clearPending v j v.cursor.y).trans (hC j hj)
  intro j hj
  rw [print_narrow_eq hpc hw hins harm, getCell_last, getCell_unpadAbove, getCell_printAdvance]
  exact
    clear_mendRow _
      (by
        rw [grid_size_putCell]; exact hy')
      (clear_putCell _ hx hy' hC') j hj

/-- A wide print whose shadow lands before column `k`, with wrap-pending clear, keeps the
cursor's row blank from `k` on. The glyph joins no flag before it (`hj`). -/
theorem clear_print_wide {v : Vt} {ch : Char} {k : Nat} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 2) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hfit : v.cursor.x + 1 < v.cols) (hj : v.joinsFlag ch = false) (hx : v.cursor.x + 1 < k)
    (hy : v.cursor.y < v.grid.size) (hC : Clear v.cursor.y k v) :
    Clear v.cursor.y k (v.print ch) := by
  have hy' : v.cursor.y < v.clearPending.grid.size := hy
  have hC' : Clear v.cursor.y k v.clearPending := fun j hkj =>
    (getCell_clearPending v j v.cursor.y).trans (hC j hkj)
  intro j hkj
  rw [print_wide_eq hpc hw hins harm hfit hj, getCell_last, getCell_unpadAbove,
    getCell_printAdvance]
  exact
    clear_mendRow _
      (by
        rw [grid_size_putCell, grid_size_putCell]; exact hy')
      (clear_putCell _ hx
        (by
          rw [grid_size_putCell]; exact hy')
        (clear_putCell _ (by omega) hy' hC'))
      j hkj

/-- A mark written to a column before `k` keeps the row blank from `k` on. -/
theorem clear_mark {cols : Nat} {w : Vt} {Q : PaintState} {g : Row} {wcol kf k : Nat}
    {done : List Char} (hrow : RowOk cols g) (hwid : (g.at wcol).width ≠ 0) (hwcol : wcol < cols)
    (hlt : wcol < kf) (hdisj : Aims g wcol kf Q) (hm : Matches w Q (withMarks g wcol done) kf)
    (m : Char) (hc : CellOk { g.at wcol with marks := done ++ [m] }) (hk : wcol < k)
    (hC : Clear Q.y k w) : Clear Q.y k (w.print (safeChar m)) := by
  have hkg : wcol < g.size := by
    rw [hrow.size]; exact hwcol
  rw [safeChar_of_emittable
      (MarksOk.emittable hc.marks m (List.mem_append_right _ List.mem_cons_self))]
  intro j hj
  rw [(mark_print hwid hkg hlt hdisj hm hc).1, getCell_lastEnds]
  exact
    clear_mendRow _
      (by
        rw [grid_size_putCell]; exact hm.inGrid)
      (clear_putCell _ hk hm.inGrid hC) j hj

/-- The marks of a cell before column `k` keep the row blank from `k` on. -/
theorem clear_marks_fold {cols : Nat} {Q : PaintState} {g : Row} {wcol kf k : Nat}
    (hrow : RowOk cols g) (hwid : (g.at wcol).width ≠ 0) (hwcol : wcol < cols) (hlt : wcol < kf)
    (hdisj : Aims g wcol kf Q) (hk : wcol < k) :
    ∀ (rest : List Char) (u : Vt) (acc : List Char),
      (∀ pre, pre <+: rest → CellOk { g.at wcol with marks := acc ++ pre }) →
        u.cols = cols →
        Matches u Q (withMarks g wcol acc) kf →
        Clear Q.y k u → Clear Q.y k (rest.foldl (fun w c => w.print (safeChar c)) u)
  | [], _, _, _, _, _, hC => hC
  | m :: rest, u, acc, hok, hucols, hu, hC => by
    have hc1 : CellOk { g.at wcol with marks := acc ++ [m] } := hok [m] ⟨rest, rfl⟩
    have hsafe : safeChar m = m :=
      safeChar_of_emittable
        (MarksOk.emittable hc1.marks m (List.mem_append_right _ List.mem_cons_self))
    have hstep := mark_step (w := u) hrow hucols hwid hwcol hlt hdisj hu m hc1
    have hC1 := clear_mark hrow hwid hwcol hlt hdisj hu m hc1 hk hC
    have hucols' : (u.print (safeChar m)).cols = cols := by
      rw [cols_print]; exact hucols
    rw [List.foldl_cons]
    exact
      clear_marks_fold hrow hwid hwcol hlt hdisj hk rest (u.print (safeChar m))
        (acc ++ [safeChar m])
        (fun pre hp => by
          obtain ⟨t, ht⟩ := hp
          rw [hsafe, List.append_assoc, List.singleton_append]
          exact hok (m :: pre) ⟨t, by rw [List.cons_append, ht]⟩)
        hucols' hstep hC1

/-- A narrow cell's text, at column `c` in the interior, keeps its row blank from `k > c` on. -/
theorem clear_narrow_marks {w : Vt} {P : PaintState} {g : Row} {c k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g c) (hPx : P.x = c) (hpend : P.pending = false) (hfit : c + 1 < w.cols)
    (hwid : (g.at c).width = 1) (hpen : (g.at c).pen = P.pen) (hk : c < k) (hC : Clear P.y k w) :
    Clear P.y k (w.feed (cellText (g.at c))) := by
  have hc : c < w.cols := by omega
  have hcok := hrow.cells c
  have hem : Emittable (g.at c).base := hcok.base
  have hbw : charWidth (g.at c).base = 1 :=
    charWidth_of_glyphWidth_one ((hcok.width (by omega)).trans hwid)
  obtain ⟨hrow0, hwid0, hmk0, hpen0, hm0, hbtext⟩ :=
    strip_marks hrow hm hc hwid hbw (by decide) hpen
  have hbase :=
    step_narrow_gen (P' := { P with x := c + 1, pending := false }) hrow0 hm0 hPx hpend hwid0 hmk0
      hpen0 rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)
  rw [hbtext] at hbase
  rw [cellText_of_width hrow (by omega), feed_append]
  have hfeed1 : w.feed (utf8 (safeChar (g.at c).base)) = w.print (g.at c).base := by
    rw [utf8_feed _ (safeChar_printable _) hm.ground hm.u8need hm.u8acc, safeChar_of_emittable hem]
  have hpc : w.printChar (g.at c).base = (g.at c).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hem
  have hC1 : Clear P.y k (w.feed (utf8 (safeChar (g.at c).base))) := by
    rw [hfeed1, ← hm.curY]
    exact
      clear_print_narrow hpc hbw hm.ins
        (by
          rw [hm.arm, hpend])
        (by
          rw [hm.curX, hPx]; exact hk)
        (by
          rw [hm.curY]; exact hm.inGrid)
        (by
          rw [hm.curY]; exact hC)
  have hucols : (w.feed (utf8 (safeChar (g.at c).base))).cols = w.cols := by
    rw [hfeed1]; exact cols_print w _
  rw [utf8s_feed (g.at c).marks hbase.ground hbase.u8need hbase.u8acc]
  exact
    clear_marks_fold (Q := { P with x := c + 1, pending := false }) hrow (by omega) hc
      (by omega : c < c + 1) (Or.inl ⟨rfl, rfl⟩) hk (g.at c).marks _ []
      (fun pre hp => by
        rw [List.nil_append]
        exact cellOk_of_prefix hcok hp fun h0 => glyphWidth_prefix hcok hp (hbw.trans hwid.symm) h0)
      hucols hbase hC1

/-- A glyph of two columns, at column `c` in the interior, keeps its row blank from `k > c + 1`
on. The glyph joins no flag before it (`hj`). -/
theorem clear_wide_marks {w : Vt} {P : PaintState} {g : Row} {c k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g c) (hPx : P.x = c) (hpend : P.pending = false) (hfit : c + 1 < w.cols)
    (hfit2 : c + 2 < w.cols) (hwid : (g.at c).width = 2) (hbw : charWidth (g.at c).base = 2)
    (hpen : (g.at c).pen = P.pen) (hj : w.joinsFlag (g.at c).base = false) (hk : c + 1 < k)
    (hC : Clear P.y k w) : Clear P.y k (w.feed (cellText (g.at c))) := by
  have hcok := hrow.cells c
  have hem : Emittable (g.at c).base := hcok.base
  obtain ⟨hrow0, hwid0, hmk0, hpen0, hm0, hbtext⟩ :=
    strip_marks hrow hm (by omega) hwid hbw (by decide) hpen
  have hj0 : w.joinsFlag ((withMarks g c []).at c).base = false := by
    rw [(withMarks_keeps g c [] c).1]; exact hj
  have hbase :=
    step_wide_gen (P' := { P with x := c + 2, pending := false }) hrow0 hm0 hPx hpend hfit hwid0
      hmk0 hpen0 rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩) hj0
  rw [hbtext] at hbase
  rw [cellText_of_width hrow (by omega), feed_append]
  have hfeed1 : w.feed (utf8 (safeChar (g.at c).base)) = w.print (g.at c).base := by
    rw [utf8_feed _ (safeChar_printable _) hm.ground hm.u8need hm.u8acc, safeChar_of_emittable hem]
  have hpc : w.printChar (g.at c).base = (g.at c).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hem
  have hC1 : Clear P.y k (w.feed (utf8 (safeChar (g.at c).base))) := by
    rw [hfeed1, ← hm.curY]
    exact
      clear_print_wide hpc hbw hm.ins
        (by
          rw [hm.arm, hpend])
        (by
          rw [hm.curX, hPx]; exact hfit)
        hj
        (by
          rw [hm.curX, hPx]; exact hk)
        (by
          rw [hm.curY]; exact hm.inGrid)
        (by
          rw [hm.curY]; exact hC)
  have hucols : (w.feed (utf8 (safeChar (g.at c).base))).cols = w.cols := by
    rw [hfeed1]; exact cols_print w _
  rw [utf8s_feed (g.at c).marks hbase.ground hbase.u8need hbase.u8acc]
  have hsh : (g.at (c + 1)).width = 0 := by
    rw [(hrow.pairs c).1 hwid]; rfl
  exact
    clear_marks_fold (Q := { P with x := c + 2, pending := false }) hrow (by omega)
      (by omega : c < w.cols) (by omega : c < c + 2)
      (Or.inr (Or.inr ⟨hsh, by omega, Or.inl ⟨rfl, rfl⟩⟩)) (by omega : c < k) (g.at c).marks _ []
      (fun pre hp => by
        rw [List.nil_append]
        exact cellOk_of_prefix hcok hp fun h0 => glyphWidth_prefix hcok hp (hbw.trans hwid.symm) h0)
      hucols hbase hC1

/-- The print VS16 widens a glyph with keeps its row blank from `k` on when the glyph's shadow
lands before `k`. -/
theorem clear_widen {v : Vt} {kc k : Nat} {c : Cell} {m : Char} (hpc : v.printChar m = m)
    (hmw : charWidth m = 0) (hx : v.cursor.x = kc + 1) (hpd : v.cursor.pending = false)
    (hc : v.getCell kc v.cursor.y = c) (hcw : c.width = 1) (hcap : c.marks.length < 8)
    (hg : Ref.glyphWidth c.base (c.marks ++ [m]) = 2) (hfit : kc + 1 < v.cols)
    (hy : v.cursor.y < v.grid.size) (hk : kc + 1 < k) (hC : Clear v.cursor.y k v) :
    Clear v.cursor.y k (v.print m) := by
  obtain ⟨G, hG⟩ : ∃ G : Cell, { c with marks := c.marks ++ [m], width := 2 } = G := ⟨_, rfl⟩
  have hgrid := (print_widen hpc hmw hx hpd hc hcw hcap hg hfit hG).1
  have hgs1 : v.cursor.y < (v.putCell kc v.cursor.y G).grid.size := by
    rw [grid_size_putCell]; exact hy
  have hgs2 :
      v.cursor.y <
        ((v.putCell kc v.cursor.y G).putCell (kc + 1) v.cursor.y (Cell.shadow G)).grid.size := by
    rw [grid_size_putCell]; exact hgs1
  intro j hj
  rw [getCell_congr hgrid ((cols_print v m).trans rfl) ((pen_print v m).trans rfl)]
  exact clear_mendRow _ hgs2 (clear_putCell _ hk hgs1 (clear_putCell _ (by omega) hy hC)) j hj

/-- A narrow glyph VS16 widens, at column `c` in the interior, keeps its row blank from
`k > c + 1` on: its base, the marks before VS16, VS16 laying the glyph and its shadow, and the
marks after it each write before `k`. -/
theorem clear_vs16_marks {w : Vt} {P : PaintState} {g : Row} {c k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g c) (hPx : P.x = c) (hpend : P.pending = false) (hfit2 : c + 2 < w.cols)
    (hwid : (g.at c).width = 2) (hbw : charWidth (g.at c).base = 1) (hpen : (g.at c).pen = P.pen)
    (hk : c + 1 < k) (hC : Clear P.y k w) : Clear P.y k (w.feed (cellText (g.at c))) := by
  have hfit : c + 1 < w.cols := by omega
  have hkg : c < g.size := by
    rw [hrow.size]; omega
  have hk1 : c + 1 < g.size := by
    rw [hrow.size]; exact hfit
  have hcok := hrow.cells c
  have hgw : Ref.glyphWidth (g.at c).base (g.at c).marks = 2 :=
    (hcok.width (by omega)).trans hwid
  have hvin : '\uFE0F' ∈ (g.at c).marks := by
    rcases charWidth_of_glyphWidth_two hgw with h | h
    · rw [hbw] at h
      exact absurd h (by decide)
    · exact h.2
  obtain ⟨before, after, hsplit, hnot⟩ := split_first hvin
  have hpb : before <+: (g.at c).marks := ⟨'\uFE0F' :: after, hsplit.symm⟩
  have hem : ∀ m ∈ (g.at c).marks, Emittable m := MarksOk.emittable hcok.marks
  have hv0 : charWidth '\uFE0F' = 0 :=
    MarksOk.width_zero (regional_of_width (by rw [hbw]; decide)) hcok.marks _ hvin
  have hve : Emittable '\uFE0F' := hem _ hvin
  have hkN : c < (narrowRow g c).size := by
    rw [size_narrowRow]; exact hkg
  have hrowN : RowOk w.cols (narrowRow g c) := rowOk_narrowRow hrow hwid hbw hk1
  have hwidN : ((narrowRow g c).at c).width = 1 :=
    (congrArg Cell.width (at_narrowRow_self hk1)).trans rfl
  have hmkN : ((narrowRow g c).at c).marks = [] :=
    (congrArg Cell.marks (at_narrowRow_self hk1)).trans rfl
  have hpenN : ((narrowRow g c).at c).pen = P.pen :=
    (congrArg Cell.pen (at_narrowRow_self hk1)).trans hpen
  have hm0 : Matches w P (narrowRow g c) c :=
    matches_below (fun j hj => at_narrowRow_ne (by omega) (by omega)) hm
  have hbase :=
    step_narrow_gen (P' := { P with x := c + 1, pending := false }) hrowN hm0 hPx hpend hwidN hmkN
      hpenN rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)
  have hbt : cellText ((narrowRow g c).at c) = utf8 (safeChar (g.at c).base) := by
    rw [at_narrowRow_self hk1]
    show utf8 (safeChar (baseGlyph (g.at c).base)) ++ utf8s [] = utf8 (safeChar (g.at c).base)
    rw [baseGlyph_of_width (by rw [hbw]; decide)]
    simp [utf8s]
  rw [hbt] at hbase
  have hfeed1 : w.feed (utf8 (safeChar (g.at c).base)) = w.print (g.at c).base := by
    rw [utf8_feed _ (safeChar_printable _) hm.ground hm.u8need hm.u8acc,
      safeChar_of_emittable hcok.base]
  have hpc : w.printChar (g.at c).base = (g.at c).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hcok.base
  have hC0 : Clear P.y k (w.feed (utf8 (safeChar (g.at c).base))) := by
    rw [hfeed1, ← hm.curY]
    exact
      clear_print_narrow hpc hbw hm.ins
        (by
          rw [hm.arm, hpend])
        (by
          rw [hm.curX, hPx]; omega)
        (by
          rw [hm.curY]; exact hm.inGrid)
        (by
          rw [hm.curY]; exact hC)
  have hucols : (w.feed (utf8 (safeChar (g.at c).base))).cols = w.cols := by
    rw [hfeed1]; exact cols_print w _
  have hNW : ∀ j, (narrowRow g c).at j = (withMarks (narrowRow g c) c []).at j := by
    intro j
    by_cases hj : j = c
    · rw [hj, at_withMarks_self _ _ _ hkN]
      exact Cell.ext rfl hmkN rfl rfl
    · rw [at_withMarks_ne _ _ _ _ hj]
  have hokB :
      ∀ pre, pre <+: before → CellOk { (narrowRow g c).at c with marks := [] ++ pre } := by
    intro pre hp
    rw [List.nil_append, at_narrowRow_self hk1]
    exact
      cellOk_of_prefix (c := g.at c) (ms := pre) (n := 1) hcok (hp.trans hpb) fun _ =>
        (glyphWidth_of_not_mem fun hv => hnot (hp.subset hv)).trans hbw
  have hC1 :=
    clear_marks_fold (Q := { P with x := c + 1, pending := false }) hrowN (by omega)
      (by omega : c < w.cols) (by omega : c < c + 1) (Or.inl ⟨rfl, rfl⟩) (by omega : c < k) before
      (w.feed (utf8 (safeChar (g.at c).base))) [] hokB hucols (matches_row_congr hNW hbase) hC0
  have hfold1 :=
    marks_fold (Q := { P with x := c + 1, pending := false }) hrowN (by omega)
      (by omega : c < w.cols) (by omega : c < c + 1) (Or.inl ⟨rfl, rfl⟩) before
      (w.feed (utf8 (safeChar (g.at c).base))) [] hokB hucols (matches_row_congr hNW hbase)
  rw [map_safeChar_id before (fun x hx => hem x (hpb.subset hx)), List.nil_append] at hfold1
  have hcols1 :
      (before.foldl (fun w c => w.print (safeChar c))
            (w.feed (utf8 (safeChar (g.at c).base)))).cols =
        w.cols :=
    (foldl_print_cols before _).trans hucols
  have hcT : CellOk { g.at c with marks := before ++ ['\uFE0F'] } :=
    cellOk_of_prefix (ms := before ++ ['\uFE0F']) (n := (g.at c).width) hcok
      ⟨after, by rw [hsplit, List.append_assoc, List.singleton_append]⟩ fun _ =>
      (glyphWidth_of_mem hbw (List.mem_append_right _ List.mem_cons_self)).trans hwid.symm
  have hrowT : RowOk w.cols (withMarks g c (before ++ ['\uFE0F'])) :=
    rowOk_withMarks hrow (by omega) hcT
  have hkeepT := withMarks_keeps g c (before ++ ['\uFE0F']) c
  have hm2 :=
    step_vs16_gen (P' := { P with x := c + 2, pending := false }) hrowT
      (matches_below (fun j hj => at_withMarks_ne g c (before ++ ['\uFE0F']) j (by omega)) hm)
      hPx hpend hfit (hkeepT.2.1.trans hwid) (by rw [hkeepT.1]; exact hbw)
      (hkeepT.2.2.trans hpen) rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩)
  have htext :
      cellText ((withMarks g c (before ++ ['\uFE0F'])).at c) =
        utf8 (safeChar (g.at c).base) ++ utf8s (before ++ ['\uFE0F']) := by
    rw [cellText_of_width hrowT (by rw [hkeepT.2.1]; omega), hkeepT.1]
    exact
      congrArg (fun d : Cell => utf8 (safeChar (g.at c).base) ++ utf8s d.marks)
        (at_withMarks_self g c _ hkg)
  rw [htext, feed_append, utf8s_feed _ hbase.ground hbase.u8need hbase.u8acc] at hm2
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hm2
  rw [safeChar_of_emittable hve] at hm2
  rw [cellText_of_width hrow (by omega), feed_append,
    utf8s_feed (g.at c).marks hbase.ground hbase.u8need hbase.u8acc, hsplit]
  simp only [List.foldl_append, List.foldl_cons]
  rw [safeChar_of_emittable hve]
  generalize
    before.foldl (fun w c => w.print (safeChar c)) (w.feed (utf8 (safeChar (g.at c).base))) =
      w1 at hfold1 hcols1 hC1 hm2 ⊢
  have hc1 : w1.getCell c w1.cursor.y = { g.at c with marks := before, width := 1 } :=
    (congrArg (w1.getCell c) hfold1.curY).trans
      ((hfold1.cells c (by omega)).trans
        ((at_withMarks_self _ _ _ hkN).trans
          (congrArg (fun d : Cell => { d with marks := before }) (at_narrowRow_self hk1))))
  have hcapb : before.length < 8 := by
    have h8 := hcok.marksLe
    rw [hsplit, List.length_append, List.length_cons] at h8
    omega
  have hy1 : w1.cursor.y < w1.grid.size := by
    rw [hfold1.curY]; exact hfold1.inGrid
  have hyw : w1.cursor.y = P.y := hfold1.curY
  have hCV : Clear P.y k (w1.print '\uFE0F') := by
    rw [← hyw]
    exact
      clear_widen (kc := c) (printChar_id_of_ascii hfold1.ascii0 hfold1.ascii1 hve) hv0
        hfold1.curX hfold1.pend hc1 rfl hcapb
        (glyphWidth_of_mem hbw (List.mem_append_right _ List.mem_cons_self)) (by omega) hy1 hk
        (by
          rw [hyw]; exact hC1)
  have hsh : (g.at (c + 1)).width = 0 := by
    rw [(hrow.pairs c).1 hwid]; rfl
  exact
    clear_marks_fold (Q := { P with x := c + 2, pending := false }) hrow (by omega)
      (by omega : c < w.cols) (by omega : c < c + 2)
      (Or.inr (Or.inr ⟨hsh, by omega, Or.inl ⟨rfl, rfl⟩⟩)) (by omega : c < k) after
      (w1.print '\uFE0F') (before ++ ['\uFE0F'])
      (fun pre hp => by
        obtain ⟨t, ht⟩ := hp
        exact
          cellOk_of_prefix (ms := (before ++ ['\uFE0F']) ++ pre) (n := (g.at c).width) hcok
            ⟨t, by rw [hsplit, ← ht]; simp⟩ fun _ =>
            (glyphWidth_of_mem hbw (by simp)).trans hwid.symm)
      ((cols_print w1 _).trans hcols1) hm2 hCV

/-- A cell of two columns, at column `c` in the interior, keeps its row blank from `k > c + 1`
on, whichever way it is two columns wide. The glyph joins no flag before it (`hj`). -/
theorem clear_two {w : Vt} {P : PaintState} {g : Row} {c k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g c) (hPx : P.x = c) (hpend : P.pending = false) (hfit2 : c + 2 < w.cols)
    (hwid : (g.at c).width = 2) (hpen : (g.at c).pen = P.pen)
    (hj : w.joinsFlag (g.at c).base = false) (hk : c + 1 < k) (hC : Clear P.y k w) :
    Clear P.y k (w.feed (cellText (g.at c))) := by
  rcases charWidth_of_glyphWidth_two (((hrow.cells c).width (by omega)).trans hwid) with h2 | h1
  · exact clear_wide_marks hrow hm hPx hpend (by omega) hfit2 hwid h2 hpen hj hk hC
  · exact clear_vs16_marks hrow hm hPx hpend hfit2 hwid h1.1 hpen hk hC

/-- **A paint that stops short of the last column.** Feeding `rowSlot` folded over the cells of
`[n, n + m)` carries the receiver from frontier `n` to frontier `n + m`, with wrap-pending clear,
when the cell at `n + m` is no shadow; it leaves every other row and keeps the row blank from
`n + m` on. The row holds no cell back (`Joinless`). -/
theorem paint_upto {cols : Nat} {g : Row} {Y : Nat} (hrow : RowOk cols g) (hjl : Joinless g) :
    ∀ (m n : Nat) (w : Vt) (pen : Pen),
      w.cols = cols →
        n + m < cols →
        (g.at (n + m)).width ≠ 0 →
        Matches w { x := n, y := Y, pen := pen, pending := false } g n →
        Clear Y (n + m) w →
        Matches (w.feed (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).1)
            { x := n + m, y := Y,
              pen := (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).2,
              pending := false }
            g (n + m) ∧
          OffRow Y w
            (w.feed (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).1) ∧
          Clear Y (n + m)
            (w.feed (((List.range m).map (fun i => g.at (n + i))).foldl rowSlot ([], pen)).1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n w pen hcols hsum hend hmatch hclear
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.add_zero, feed_nil]
      exact ⟨hmatch, OffRow.refl Y w, hclear⟩
    rw [range_map_cons g n m hm0, List.foldl_cons]
    by_cases hw0 : (g.at n).width = 0
    · exfalso
      obtain ⟨hne0, hprev⟩ := (hrow.pairs n).2 hw0
      rcases hmatch.frontier with hz | hne
      · exact hne0 hz
      · exact hne hprev
    have hwle : (g.at n).width ≤ 2 := by
      have h := glyphWidth_le (g.at n).base (g.at n).marks
      rw [(hrow.cells n).width hw0] at h
      exact h
    rw [rowSlot_eq_glyph (g.at n) pen hw0]
    have hm1 := pen_prefix_matches hmatch (g.at n)
    have hw1c :
      (w.feed (if (g.at n).pen == pen then ([] : Bytes) else penSgr (g.at n).pen)).cols = cols := by
      rw [pen_prefix_cols (g.at n) pen hmatch.ground hmatch.u8need]; exact hcols
    have hc1 :
      Clear Y (n + m) (w.feed (if (g.at n).pen == pen then ([] : Bytes) else penSgr (g.at n).pen)) :=
      clear_pen_prefix (g.at n) pen hmatch.ground hmatch.u8need hmatch.inGrid hclear
    by_cases hw1 : (g.at n).width = 1
    · have hmar : n + 1 < cols := by omega
      obtain ⟨hs1, hs2⟩ :=
        rowSlot_fold_split ((List.range (m - 1)).map (fun i => g.at (n + 1 + i)))
          ((if (g.at n).pen == pen then [] else penSgr (g.at n).pen) ++ cellText (g.at n))
          (g.at n).pen
      rw [hs1, hs2, feed_append, feed_append]
      have hstep :=
        step_narrow_marks (hw1c ▸ hrow) hm1 rfl rfl
          (by
            rw [hw1c]; exact hmar)
          hw1 rfl
      have hcstep :=
        clear_narrow_marks (hw1c ▸ hrow) hm1 rfl rfl
          (by
            rw [hw1c]; exact hmar)
          hw1 rfl (by omega : n < n + m) hc1
      have he : n + 1 + (m - 1) = n + m := by omega
      obtain ⟨hM, hO, hC⟩ :=
        ih (m - 1) (by omega) (n + 1) _ (g.at n).pen
          (by
            rw [cellText_cols (g.at n) hm1.ground hm1.u8need hm1.u8acc]; exact hw1c)
          (by omega)
          (by
            rw [he]; exact hend)
          hstep
          (by
            rw [he]; exact hcstep)
      rw [he] at hM hC
      exact
        ⟨hM,
          ((offRow_pen_prefix Y (g.at n) pen hmatch.ground hmatch.u8need).trans
                (offRow_narrow_marks (hw1c ▸ hrow) hm1 rfl rfl
                  (by
                    rw [hw1c]; exact hmar)
                  hw1 rfl)).trans
            hO,
          hC⟩
    · have hw2 : (g.at n).width = 2 := by omega
      have hshadow : g.at (n + 1) = Cell.shadow (g.at n) := (hrow.pairs n).1 hw2
      have hshw0 : (g.at (n + 1)).width = 0 := by
        rw [hshadow]; rfl
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · exfalso
          have hm1' : m = 1 := by omega
          subst hm1'
          exact hend hshw0
        · exact h
      have hmar2 : n + 2 < cols := by omega
      have hj := joinsFlag_of_matches (hw1c ▸ hrow) hm1 rfl rfl hw0 fun _ => hjl _
      rw [range_map_cons g (n + 1) (m - 1) (by omega), List.foldl_cons,
        rowSlot_eq_shadow (g.at (n + 1)) _ (g.at n).pen hshw0]
      obtain ⟨hs1, hs2⟩ :=
        rowSlot_fold_split ((List.range (m - 1 - 1)).map (fun i => g.at (n + 1 + 1 + i)))
          ((if (g.at n).pen == pen then [] else penSgr (g.at n).pen) ++ cellText (g.at n))
          (g.at n).pen
      rw [hs1, hs2, feed_append, feed_append]
      have hstep :=
        step_two (hw1c ▸ hrow) hm1 rfl rfl
          (by
            rw [hw1c]; exact hmar2)
          hw2 rfl hj
      have hcstep :=
        clear_two (hw1c ▸ hrow) hm1 rfl rfl
          (by
            rw [hw1c]; exact hmar2)
          hw2 rfl hj (by omega : n + 1 < n + m) hc1
      have he : n + 2 + (m - 2) = n + m := by omega
      obtain ⟨hM, hO, hC⟩ :=
        ih (m - 2) (by omega) (n + 2) _ (g.at n).pen
          (by
            rw [cellText_cols (g.at n) hm1.ground hm1.u8need hm1.u8acc]; exact hw1c)
          (by omega)
          (by
            rw [he]; exact hend)
          hstep
          (by
            rw [he]; exact hcstep)
      rw [he] at hM hC
      exact
        ⟨hM,
          ((offRow_pen_prefix Y (g.at n) pen hmatch.ground hmatch.u8need).trans
                (offRow_two (hw1c ▸ hrow) hm1 rfl rfl
                  (by
                    rw [hw1c]; exact hmar2)
                  hw2 rfl hj)).trans
            hO,
          hC⟩

/-- **A painted row lands, for any receiver.** Feeding `rowAnsi g startPen` into a receiver
that matches `g` on nothing yet (frontier 0), with `startPen` in effect, paints the whole
row: the receiver ends matching `g` at every column, with `rowAnsi`'s returned pen in
effect so a grid can thread it into the next row. `pending` is left existential — it depends
on the last cell's shape and the joining `CR` discards it. The row holds no cell back
(`Joinless`): `rowPaint_writes_row` paints any row. -/
theorem rowAnsi_writes_row {w : Vt} {g : Row} {startPen : Pen} {Y : Nat} (hrow : RowOk w.cols g)
    (hjl : Joinless g) (hpos : 0 < w.cols)
    (hm : Matches w { x := 0, y := Y, pen := startPen, pending := false } g 0) :
    ∃ pd : Bool,
      Matches (w.feed (rowAnsi g startPen).1)
          { x := w.cols - 1, y := Y, pen := (rowAnsi g startPen).2, pending := pd } g w.cols ∧
        OffRow Y w (w.feed (rowAnsi g startPen).1) := by
  have key := paint_range (cols := w.cols) hrow hjl w.cols 0 w startPen rfl (by omega) hpos hm
  have hlist :
    ((List.range w.cols).map (fun i => g.at (0 + i))).foldl rowSlot ([], startPen) =
      g.foldl rowSlot ([], startPen) := by
    rw [foldl_rowSlot_range g ([], startPen), hrow.size]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [Nat.zero_add]
  rw [hlist] at key
  rw [show rowAnsi g startPen = g.foldl rowSlot ([], startPen) from rfl]
  exact key

/-! ### The cells a row holds back, painted after the row

`rowPaint` paints the row with each cell it holds back blank (`withHeld`), then writes each held
cell at its column, from the right (`heldAnsi`). Between those writes the receiver holds
`heldFrom g t`: the row with each cell held back left of column `t`, and its shadow, still
blank. -/

/-- Whether the row holds back the cell at column `x`, left of column `t`. -/
def heldBelow (g : Row) (t x : Nat) : Bool :=
  heldBack g x && decide (x < t)

/-- Whether `heldFrom g t` blanks column `x`: a cell held back left of `t`, or its shadow. -/
def blankAt (g : Row) (t x : Nat) : Bool :=
  heldBelow g t x || x != 0 && heldBelow g t (x - 1)

/-- The row with each cell it holds back left of column `t`, and that cell's shadow, a blank of
one column in the cell's pen. -/
def heldFrom (g : Row) (t : Nat) : Row :=
  Array.ofFn (n := g.size) fun x =>
    if blankAt g t x.val then { base := ' ', marks := [], width := 1, pen := (g.at x.val).pen }
    else g.at x.val

/-- One step of `heldAnsi`: move to the held cell's column, set its pen, and write it. -/
def heldStep (g : Row) (acc : Bytes × Pen) (x : Nat) : Bytes × Pen :=
  (acc.1 ++ csiNum (x + 1) 0x47 ++ (if (g.at x).pen == acc.2 then [] else penSgr (g.at x).pen) ++
      cellText (g.at x),
    (g.at x).pen)

/-- `heldAnsi` as the fold of `heldStep`. -/
theorem heldAnsi_eq (g : Row) (p : Pen) :
    heldAnsi g p = ((List.range g.size).reverse.filter (heldBack g)).foldl (heldStep g) ([], p) :=
  rfl

/-- The bytes `rowPaint` writes: the row with its held cells blank, then the held cells. -/
theorem rowPaint_fst (g : Row) (p : Pen) :
    (rowPaint g p).1 = (rowAnsi (withHeld g) p).1 ++ (heldAnsi g (rowAnsi (withHeld g) p).2).1 :=
  rfl

/-- The pen `rowPaint` leaves in effect, the one `heldAnsi` leaves. -/
theorem rowPaint_snd (g : Row) (p : Pen) :
    (rowPaint g p).2 = (heldAnsi g (rowAnsi (withHeld g) p).2).2 :=
  rfl

/-- `heldStep`'s fold appends to the bytes before it, and reads only their pen. -/
theorem heldStep_fold (g : Row) :
    ∀ (L : List Nat) (acc : Bytes × Pen),
      (L.foldl (heldStep g) acc).1 = acc.1 ++ (L.foldl (heldStep g) ([], acc.2)).1 ∧
        (L.foldl (heldStep g) acc).2 = (L.foldl (heldStep g) ([], acc.2)).2
  | [], acc => ⟨by simp, rfl⟩
  | x :: L, acc => by
    have h0 := heldStep_fold g L (heldStep g acc x)
    have h1 := heldStep_fold g L (heldStep g ([], acc.2) x)
    have hb : (heldStep g acc x).1 = acc.1 ++ (heldStep g ([], acc.2) x).1 := by
      simp only [heldStep, List.nil_append, List.append_assoc]
    have hq : (heldStep g acc x).2 = (heldStep g ([], acc.2) x).2 := rfl
    rw [List.foldl_cons, List.foldl_cons, h0.1, h0.2, h1.1, h1.2, hb, hq, List.append_assoc]
    exact ⟨rfl, rfl⟩

/-- `heldFrom` keeps a row's length. -/
theorem size_heldFrom (g : Row) (t : Nat) : (heldFrom g t).size = g.size := by
  unfold heldFrom
  exact Array.size_ofFn

/-- The cell `heldFrom` holds at a column of the row: a blank of one column in the cell's pen where
`blankAt` says so, else the cell. -/
theorem at_heldFrom {g : Row} {t x : Nat} (hx : x < g.size) :
    (heldFrom g t).at x =
      if blankAt g t x then { base := ' ', marks := [], width := 1, pen := (g.at x).pen }
      else g.at x := by
  have hs : x < (heldFrom g t).size := by
    rw [size_heldFrom]; exact hx
  show (heldFrom g t).getD x default = _
  rw [Array.getD, dite_eq_left hs]
  exact Array.getElem_ofFn hs

/-- A cell `heldFrom` keeps. -/
theorem at_heldFrom_of_false {g : Row} {t x : Nat} (h : blankAt g t x = false) :
    (heldFrom g t).at x = g.at x := by
  by_cases hx : x < g.size
  · rw [at_heldFrom hx]
    exact ite_eq_right (by rw [h]; decide)
  · rw [at_of_size_le (heldFrom g t) x (by rw [size_heldFrom]; omega),
      at_of_size_le g x (by omega)]

/-- A cell `heldFrom` blanks. -/
theorem at_heldFrom_of_true {g : Row} {t x : Nat} (hx : x < g.size) (h : blankAt g t x = true) :
    (heldFrom g t).at x = { base := ' ', marks := [], width := 1, pen := (g.at x).pen } := by
  rw [at_heldFrom hx]
  exact ite_eq_left h

/-- A cell of `heldFrom` other than one column wide is one `heldFrom` keeps. -/
theorem kept_of_heldFrom {g : Row} {t x : Nat} (hw : ((heldFrom g t).at x).width ≠ 1) :
    blankAt g t x = false := by
  cases hc : blankAt g t x
  · rfl
  · by_cases hs : x < g.size
    · rw [at_heldFrom_of_true hs hc] at hw
      exact (hw rfl).elim
    · rw [at_of_size_le (heldFrom g t) x (by rw [size_heldFrom]; omega)] at hw
      exact (hw rfl).elim

/-- **`heldFrom` keeps a row one a repaint reproduces**, as `withHeld` does: a held cell and its
shadow become two blanks of one column, and every other cell and pair stays. -/
theorem rowOk_heldFrom {cols : Nat} {g : Row} (t : Nat) (hrow : RowOk cols g) :
    RowOk cols (heldFrom g t) := by
  refine ⟨by rw [size_heldFrom]; exact hrow.size, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x < g.size
    · rw [at_heldFrom hx]
      split
      · exact ⟨emittable_space, fun _ => rfl, Nat.zero_le _, trivial⟩
      · exact hrow.cells x
    · rw [at_of_size_le (heldFrom g t) x (by rw [size_heldFrom]; omega)]
      exact cellOk_default
  · refine ⟨fun h2 => ?_, fun h0 => ?_⟩
    · have hx := kept_of_heldFrom (by rw [h2]; decide)
      have hx' : (heldBelow g t x || x != 0 && heldBelow g t (x - 1)) = false := hx
      rw [at_heldFrom_of_false hx] at h2 ⊢
      have hb : heldBelow g t x = false := (Bool.or_eq_false_iff.mp hx').1
      have h1 : blankAt g t (x + 1) = false := by
        unfold blankAt
        rw [Nat.add_sub_cancel, hb, Bool.and_false, Bool.or_false]
        unfold heldBelow
        rw [heldBack_of_width (row := g) (x := x + 1)
            (by rw [(hrow.pairs x).1 h2]; exact (show (0 : Nat) ≠ 2 by decide)),
          Bool.false_and]
      rw [at_heldFrom_of_false h1]
      exact (hrow.pairs x).1 h2
    · have hx := kept_of_heldFrom (by rw [h0]; decide)
      have hx' : (heldBelow g t x || x != 0 && heldBelow g t (x - 1)) = false := hx
      rw [at_heldFrom_of_false hx] at h0
      obtain ⟨hne, h2⟩ := (hrow.pairs x).2 h0
      refine ⟨hne, ?_⟩
      have hb1 : heldBelow g t (x - 1) = false := by
        have h := (Bool.or_eq_false_iff.mp hx').2
        rw [show (x != 0) = true from bne_iff_ne.mpr hne, Bool.true_and] at h
        exact h
      have h1 : blankAt g t (x - 1) = false := by
        unfold blankAt
        rw [hb1, Bool.false_or]
        by_cases hx1 : x - 1 = 0
        · rw [hx1, show (0 != 0) = false from rfl, Bool.false_and]
        · have hw2 : (g.at (x - 1 - 1)).width ≠ 2 := by
            intro h22
            have hsh := (hrow.pairs (x - 1 - 1)).1 h22
            rw [show x - 1 - 1 + 1 = x - 1 by omega] at hsh
            rw [hsh] at h2
            exact absurd h2 (show (0 : Nat) ≠ 2 by decide)
          unfold heldBelow
          rw [heldBack_of_width hw2, Bool.false_and, Bool.and_false]
      rw [at_heldFrom_of_false h1]
      exact h2

/-- Left of `s`, and past the row's end, `heldFrom g s` is `withHeld g`. -/
theorem at_heldFrom_withHeld {g : Row} {s j : Nat} (h : j < s ∨ g.size ≤ j) :
    (heldFrom g s).at j = (withHeld g).at j := by
  by_cases hj : j < g.size
  · have hs : j < s := h.resolve_right (by omega)
    rw [at_heldFrom hj, at_withHeld hj]
    unfold blankAt heldBelow
    rw [decide_eq_true hs, decide_eq_true (show j - 1 < s by omega), Bool.and_true, Bool.and_true]
  · rw [at_of_size_le (heldFrom g s) j (by rw [size_heldFrom]; omega),
      at_of_size_le (withHeld g) j (by rw [size_withHeld]; omega)]

/-- `heldFrom g 0` is the row. -/
theorem at_heldFrom_zero (g : Row) (j : Nat) : (heldFrom g 0).at j = g.at j :=
  at_heldFrom_of_false (by unfold blankAt heldBelow; simp)

/-- Raising `heldFrom`'s bound past `t` changes only the cell at `t` and its shadow, and those only
when the row holds `t` back. -/
theorem at_heldFrom_succ {g : Row} {t j : Nat} (h : (j ≠ t ∧ j ≠ t + 1) ∨ heldBack g t = false) :
    (heldFrom g (t + 1)).at j = (heldFrom g t).at j := by
  have hs : ∀ x, (x ≠ t ∨ heldBack g t = false) → heldBelow g (t + 1) x = heldBelow g t x := by
    intro x hx
    unfold heldBelow
    by_cases hxt : x = t
    · rw [hxt, hx.resolve_left fun h => h hxt, Bool.false_and, Bool.false_and]
    · by_cases hlt : x < t
      · rw [decide_eq_true hlt, decide_eq_true (show x < t + 1 by omega)]
      · rw [decide_eq_false hlt, decide_eq_false (show ¬x < t + 1 by omega)]
  have hb : blankAt g (t + 1) j = blankAt g t j := by
    unfold blankAt
    rcases h with ⟨h0, h1⟩ | h
    · rw [hs j (Or.inl h0), hs (j - 1) (Or.inl (by omega))]
    · rw [hs j (Or.inr h), hs (j - 1) (Or.inr h)]
  by_cases hj : j < g.size
  · rw [at_heldFrom (t := t + 1) hj, at_heldFrom (t := t) hj, hb]
  · rw [at_of_size_le (heldFrom g (t + 1)) j (by rw [size_heldFrom]; omega),
      at_of_size_le (heldFrom g t) j (by rw [size_heldFrom]; omega)]

/-- A cell the row holds back, and its shadow, are as the row has them in `heldFrom g t`: no cell
held back left of it is its column's or the one before. -/
theorem heldFrom_self {cols : Nat} {g : Row} {t : Nat} (hrow : RowOk cols g)
    (ht : heldBack g t = true) :
    (heldFrom g t).at t = g.at t ∧ (heldFrom g t).at (t + 1) = g.at (t + 1) := by
  have hlt : decide (t < t) = false := decide_eq_false (Nat.lt_irrefl t)
  have hlt1 : decide (t + 1 < t) = false := decide_eq_false (by omega)
  have hb1 : t = 0 ∨ heldBack g (t - 1) = false := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · exact Or.inl h0
    · refine Or.inr (heldBack_of_width fun hw => ?_)
      have hsh := (hrow.pairs (t - 1)).1 hw
      rw [show t - 1 + 1 = t by omega] at hsh
      have hw0 : (g.at t).width = 0 := (congrArg Cell.width hsh).trans rfl
      rw [width_of_heldBack ht] at hw0
      exact absurd hw0 (by decide)
  refine ⟨at_heldFrom_of_false ?_, at_heldFrom_of_false ?_⟩
  · unfold blankAt heldBelow
    rw [hlt, Bool.and_false, Bool.false_or]
    rcases hb1 with h0 | h0
    · subst h0; rfl
    · rw [h0, Bool.false_and, Bool.and_false]
  · unfold blankAt heldBelow
    rw [hlt1, Bool.and_false, Bool.false_or, Nat.add_sub_cancel, hlt, Bool.and_false,
      Bool.and_false]

/-- The frontier past a row's last column is a glyph-group boundary. -/
theorem frontier_cols {cols : Nat} {g : Row} (hrow : RowOk cols g) :
    cols = 0 ∨ (g.at (cols - 1)).width ≠ 2 := by
  rcases Nat.eq_zero_or_pos cols with h0 | hpos
  · exact Or.inl h0
  · refine Or.inr fun h2 => ?_
    have hsh := (hrow.pairs (cols - 1)).1 h2
    rw [show cols - 1 + 1 = cols by omega, at_of_size_le g cols (Nat.le_of_eq hrow.size)] at hsh
    have hw : (1 : Nat) = 0 := congrArg Cell.width hsh
    exact absurd hw (by decide)

/-- A column holding a cell of non-zero width is a glyph-group boundary. -/
theorem frontier_of_pairs {cols : Nat} {g : Row} {k : Nat} (hrow : RowOk cols g)
    (hk : (g.at k).width ≠ 0) : k = 0 ∨ (g.at (k - 1)).width ≠ 2 := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · exact Or.inl h0
  · refine Or.inr fun h2 => hk ?_
    have hsh := (hrow.pairs (k - 1)).1 h2
    rw [show k - 1 + 1 = k by omega] at hsh
    exact (congrArg Cell.width hsh).trans rfl

/-- A receiver matching a row up to `n` matches, up to a glyph-group boundary `k ≤ n`, a row that
agrees with that one left of `k`. -/
theorem matches_lower {w : Vt} {P : PaintState} {g g' : Row} {n k : Nat} (hm : Matches w P g n)
    (hk : k ≤ n) (h : ∀ j, j < k → g'.at j = g.at j)
    (hfront : k = 0 ∨ (g'.at (k - 1)).width ≠ 2) : Matches w P g' k :=
  ⟨hm.curX, hm.curY, hm.pend, hm.arm, hm.pen, hm.ground, hm.u8need, hm.u8acc, hm.ins, hm.wrap,
    hm.ascii0, hm.ascii1, hm.rowLen, hm.inGrid, hfront,
    fun j hj => (hm.cells j (by omega)).trans (h j hj).symm⟩

/-- A cell the row holds back has two columns of the row after it. -/
theorem held_lt {cols : Nat} {g : Row} {t : Nat} (hrow : RowOk cols g)
    (ht : heldBack g t = true) : t + 2 < cols := by
  rcases Nat.lt_or_ge (t + 2) cols with h | h
  · exact h
  · rw [heldBack_of_size_le (row := g) (x := t) (by rw [hrow.size]; exact h)] at ht
    exact absurd ht (by decide)

/-- **A wide glyph printed at the cursor leaves its row as `T`** where the receiver held `T`
but at the glyph's two columns, when `T` holds the glyph there. -/
theorem wide_print_cells {v : Vt} {ch : Char} {T : Row} {x : Nat} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 2) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hfit : v.cursor.x + 1 < v.cols) (hj : v.joinsFlag ch = false) (hrow : RowOk v.cols T)
    (hx : v.cursor.x = x) (hy : v.cursor.y < v.grid.size)
    (hlen : (v.getRow v.cursor.y).size = v.cols)
    (hT : T.at x = { base := ch, marks := [], width := 2, pen := v.pen })
    (hcells : ∀ j, j < v.cols → j ≠ x → j ≠ x + 1 → v.getCell j v.cursor.y = T.at j) :
    ∀ j, j < v.cols → (v.print ch).getCell j v.cursor.y = T.at j := by
  intro j hjc
  have hsh := (hrow.pairs x).1 ((congrArg Cell.width hT).trans rfl)
  rw [print_wide_eq hpc hw hins harm hfit hj, getCell_last, getCell_unpadAbove,
    getCell_printAdvance, hx]
  rw [hT] at hsh
  generalize ({ base := ch, marks := [], width := 2, pen := v.pen } : Cell) = c at hT hsh ⊢
  have hgs0 : v.cursor.y < v.clearPending.grid.size := hy
  have hlen0 : (v.clearPending.getRow v.cursor.y).size = v.cols := hlen
  have hgs1 : v.cursor.y < (v.clearPending.putCell x v.cursor.y c).grid.size := by
    rw [grid_size_putCell]; exact hgs0
  have hgs2 :
      v.cursor.y <
        ((v.clearPending.putCell x v.cursor.y c).putCell (x + 1) v.cursor.y
            (Cell.shadow c)).grid.size := by
    rw [grid_size_putCell]; exact hgs1
  refine
    mend_keeps_prefix
      (u := (v.clearPending.putCell x v.cursor.y c).putCell (x + 1) v.cursor.y (Cell.shadow c))
      (y := v.cursor.y) (k := v.cols) hrow (fun i hi => ?_) (frontier_cols hrow) hgs2 j hjc
  change
    (((v.clearPending.putCell x v.cursor.y c).putCell (x + 1) v.cursor.y (Cell.shadow c)).getRow
          v.cursor.y).at i =
      T.at i
  by_cases hi1 : i = x + 1
  · have hx1 : x + 1 < ((v.clearPending.putCell x v.cursor.y c).getRow v.cursor.y).size := by
      rw [size_getRow_putCell_any _ _ _ _ hgs0, hlen0]; omega
    rw [hi1, getRow_putCell_self _ _ _ _ hgs1 hx1]
    exact hsh.symm
  · rw [at_putCell_ne _ _ _ _ i hi1 hgs1]
    by_cases hi0 : i = x
    · have hx0 : x < (v.clearPending.getRow v.cursor.y).size := by
        rw [hlen0]; omega
      rw [hi0, getRow_putCell_self _ _ _ _ hgs0 hx0]
      exact hT.symm
    · rw [at_putCell_ne _ _ _ _ i hi0 hgs0]
      exact (getCell_clearPending v i v.cursor.y).trans (hcells i hi hi0 hi1)

/-- **A held cell lands at its column.** A receiver at the cell's column, matching the row with
each cell held back from that column on still blank, paints the cell with its shadow: it then
matches the row with each cell held back left of the column blank, and the bytes touch no other
row. -/
theorem held_print {w : Vt} {g : Row} {cols t Y : Nat} (hcols : w.cols = cols)
    (hrow : RowOk cols g) (ht : heldBack g t = true)
    (hm :
      Matches w { x := t, y := Y, pen := (g.at t).pen, pending := false } (heldFrom g (t + 1))
        cols) :
    Matches (w.feed (cellText (g.at t)))
        { x := t + 2, y := Y, pen := (g.at t).pen, pending := false } (heldFrom g t) cols ∧
      OffRow Y w (w.feed (cellText (g.at t))) := by
  have hlt := held_lt hrow ht
  have hw2 := width_of_heldBack ht
  have hmk := marks_of_heldBack ht
  obtain ⟨hself, -⟩ := heldFrom_self hrow ht
  have hrowT : RowOk w.cols (heldFrom g t) := by
    rw [hcols]; exact rowOk_heldFrom t hrow
  have hwT : ((heldFrom g t).at t).width ≠ 0 := by
    rw [hself, hw2]; decide
  have hmT :
      Matches w { x := t, y := Y, pen := (g.at t).pen, pending := false } (heldFrom g t) t :=
    matches_lower hm (by omega)
      (fun j hj => (at_heldFrom_succ (g := g) (t := t) (j := j) (Or.inl ⟨by omega, by omega⟩)).symm)
      (frontier_of_pairs hrowT hwT)
  have hj : w.joinsFlag (g.at t).base = false :=
    joinsFlag_of_matches_char (g.at t).base hrowT hmT rfl rfl fun h2 hw hr hmk' => by
      have he := at_heldFrom_withHeld (g := g) (s := t) (j := t - 2) (Or.inl (by omega))
      rw [he] at hw hr hmk'
      exact (withHeld_before_held ht h2 hw hr hmk').elim
  have hjT : w.joinsFlag ((heldFrom g t).at t).base = false := by
    rw [hself]; exact hj
  have hstep :=
    step_wide_gen (P' := { x := t + 2, y := Y, pen := (g.at t).pen, pending := false }) hrowT hmT
      rfl rfl (by omega) ((congrArg Cell.width hself).trans hw2)
      ((congrArg Cell.marks hself).trans hmk) (congrArg Cell.pen hself) rfl rfl
      (Or.inl ⟨by omega, rfl, rfl⟩) hjT
  have hoff :=
    offRow_wide hrowT hmT rfl rfl (by omega) ((congrArg Cell.width hself).trans hw2)
      ((congrArg Cell.marks hself).trans hmk) hjT
  rw [hself] at hstep hoff
  have hem : Emittable (g.at t).base := (hrow.cells t).base
  have hcw : charWidth (g.at t).base = 2 := by
    have h := (hrow.cells t).width (by omega)
    rw [hmk, glyphWidth_nil, hw2] at h
    exact h
  have hfeed : w.feed (cellText (g.at t)) = w.print (g.at t).base := by
    rw [cellText_feed_of_width (g.at t) (by omega) hm.ground hm.u8need hm.u8acc, hmk,
      safeChar_of_emittable hem]
    rfl
  have hx0 : w.cursor.x = t := hm.curX
  have hy0 : w.cursor.y = Y := hm.curY
  have hT :
      (heldFrom g t).at t = { base := (g.at t).base, marks := [], width := 2, pen := w.pen } :=
    hself.trans (Cell.ext rfl hmk hw2 hm.pen.symm)
  have hcellsP :=
    wide_print_cells (x := t) (printChar_id_of_ascii hm.ascii0 hm.ascii1 hem) hcw hm.ins hm.arm
      (by rw [hx0, hcols]; omega) hj hrowT hx0 (by rw [hy0]; exact hm.inGrid)
      (by rw [hy0]; exact hm.rowLen) hT
      (fun j hjc hj0 hj1 => by
        rw [hy0]
        exact (hm.cells j (by omega)).trans (at_heldFrom_succ (Or.inl ⟨hj0, hj1⟩)))
  rw [hy0] at hcellsP
  have hfull :
      Matches (w.feed (cellText (g.at t)))
        { x := t + 2, y := Y, pen := (g.at t).pen, pending := false } (heldFrom g t) cols :=
    ⟨hstep.curX, hstep.curY, hstep.pend, hstep.arm, hstep.pen, hstep.ground, hstep.u8need,
      hstep.u8acc, hstep.ins, hstep.wrap, hstep.ascii0, hstep.ascii1, hstep.rowLen, hstep.inGrid,
      frontier_cols (rowOk_heldFrom t hrow), fun j hjc => by
        rw [hfeed]; exact hcellsP j (by omega)⟩
  exact ⟨hfull, hoff⟩

/-- **One held cell lands.** `heldStep` moves the receiver to the cell's column (`CHA`), sets the
cell's pen and writes the cell: the receiver then matches the row with each cell held back left of
the column blank, and the bytes touch no other row. -/
theorem held_step {u : Vt} {g : Row} {cols t X Y : Nat} {p : Pen} {pd : Bool}
    (hucols : u.cols = cols) (hrow : RowOk cols g) (hcl : cols < 65535) (ht : heldBack g t = true)
    (hm : Matches u { x := X, y := Y, pen := p, pending := pd } (heldFrom g (t + 1)) cols) :
    Matches (u.feed (heldStep g ([], p) t).1)
        { x := t + 2, y := Y, pen := (g.at t).pen, pending := false } (heldFrom g t) cols ∧
      OffRow Y u (u.feed (heldStep g ([], p) t).1) := by
  have hlt := held_lt hrow ht
  have hcha := cha_feed_eq (v := u) (t + 1) hm.ground hm.u8need (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hcha
  have hm1 :
      Matches ({ u.setCol t with last := none } : Vt)
        { x := t, y := Y, pen := p, pending := false } (heldFrom g (t + 1)) cols := by
    refine ⟨?_, hm.curY, rfl, rfl, hm.pen, hm.ground, hm.u8need, hm.u8acc, hm.ins, hm.wrap,
      hm.ascii0, hm.ascii1, hm.rowLen, hm.inGrid, hm.frontier, hm.cells⟩
    show min t (u.cols - 1) = t
    omega
  have hm2 := pen_prefix_matches hm1 (g.at t)
  have hw2c :
      (Vt.feed ({ u.setCol t with last := none } : Vt)
          (if (g.at t).pen == p then ([] : Bytes) else penSgr (g.at t).pen)).cols = cols := by
    rw [pen_prefix_cols (g.at t) p hm1.ground hm1.u8need]; exact hucols
  obtain ⟨hM, hO⟩ := held_print hw2c hrow ht hm2
  rw [show (heldStep g ([], p) t).1 =
        csiNum (t + 1) 0x47 ++ (if (g.at t).pen == p then ([] : Bytes) else penSgr (g.at t).pen) ++
          cellText (g.at t) from rfl,
    feed_append, feed_append, hcha]
  have hO0 : OffRow Y u ({ u.setCol t with last := none } : Vt) := OffRow.of_grid_eq rfl rfl rfl rfl
  exact ⟨hM, (hO0.trans (offRow_pen_prefix Y (g.at t) p hm1.ground hm1.u8need)).trans hO⟩

/-- **The held cells land, from the right.** From a receiver matching the row with each cell held
back left of `t` blank, `heldStep`'s fold over those cells from the right leaves the receiver
matching the row, and the bytes touch no other row. -/
theorem held_fold {g : Row} {cols Y : Nat} (hrow : RowOk cols g) (hcl : cols < 65535) :
    ∀ (t : Nat) (u : Vt) (X : Nat) (pd : Bool) (p : Pen),
      u.cols = cols →
        Matches u { x := X, y := Y, pen := p, pending := pd } (heldFrom g t) cols →
        ∃ (X' : Nat) (pd' : Bool),
          Matches
              (u.feed (((List.range t).reverse.filter (heldBack g)).foldl (heldStep g) ([], p)).1)
              { x := X', y := Y,
                pen := (((List.range t).reverse.filter (heldBack g)).foldl (heldStep g) ([], p)).2,
                pending := pd' }
              g cols ∧
            OffRow Y u
              (u.feed (((List.range t).reverse.filter (heldBack g)).foldl (heldStep g) ([], p)).1)
  | 0, u, X, pd, p, _, hm => by
    simp only [List.range_zero, List.reverse_nil, List.filter_nil, List.foldl_nil, feed_nil]
    exact ⟨X, pd, matches_row_congr (at_heldFrom_zero g) hm, OffRow.refl Y u⟩
  | t + 1, u, X, pd, p, hucols, hm => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases ht : heldBack g t = true
    · rw [List.filter_cons_of_pos ht, List.foldl_cons]
      obtain ⟨hM1, hO1⟩ := held_step hucols hrow hcl ht hm
      have hsplit :=
        heldStep_fold g ((List.range t).reverse.filter (heldBack g)) (heldStep g ([], p) t)
      rw [hsplit.1, hsplit.2, feed_append, show (heldStep g ([], p) t).2 = (g.at t).pen from rfl]
      obtain ⟨X', pd', hM, hO⟩ :=
        held_fold hrow hcl t (u.feed (heldStep g ([], p) t).1) (t + 2) false (g.at t).pen
          (hO1.cols.trans hucols) hM1
      exact ⟨X', pd', hM, hO1.trans hO⟩
    · rw [List.filter_cons_of_neg ht]
      exact
        held_fold hrow hcl t u X pd p hucols
          (matches_row_congr (fun _ => at_heldFrom_succ (Or.inr (Bool.eq_false_iff.mpr ht))) hm)

/-- **A painted row lands, held cells and all.** Feeding `rowPaint g startPen` into a receiver that
matches `g` on nothing yet, with `startPen` in effect, paints the whole row: `rowAnsi` paints it
with the cells it holds back blank, and `heldAnsi` writes each at its column. The receiver ends
matching `g` at every column with `rowPaint`'s returned pen in effect, its cursor and `pending`
left existential, and the bytes touch no other row. -/
theorem rowPaint_writes_row {w : Vt} {g : Row} {startPen : Pen} {Y : Nat} (hrow : RowOk w.cols g)
    (hpos : 0 < w.cols) (hcl : w.cols < 65535)
    (hm : Matches w { x := 0, y := Y, pen := startPen, pending := false } g 0) :
    ∃ (X : Nat) (pd : Bool),
      Matches (w.feed (rowPaint g startPen).1)
          { x := X, y := Y, pen := (rowPaint g startPen).2, pending := pd } g w.cols ∧
        OffRow Y w (w.feed (rowPaint g startPen).1) := by
  obtain ⟨pd, hM, hO⟩ :=
    rowAnsi_writes_row (rowOk_withHeld hrow) (joinless_withHeld g) hpos
      (matches_below (fun _ hj => absurd hj (Nat.not_lt_zero _)) hm)
  have hM' :
      Matches (w.feed (rowAnsi (withHeld g) startPen).1)
        { x := w.cols - 1, y := Y, pen := (rowAnsi (withHeld g) startPen).2, pending := pd }
        (heldFrom g g.size) w.cols :=
    matches_row_congr (fun j => (at_heldFrom_withHeld (Nat.lt_or_ge j g.size)).symm) hM
  rw [rowPaint_fst, rowPaint_snd, feed_append, heldAnsi_eq]
  obtain ⟨X', pd', hM2, hO2⟩ := held_fold hrow hcl g.size _ (w.cols - 1) pd _ hO.cols hM'
  exact ⟨X', pd', hM2, hO.trans hO2⟩

/-! ### The grid walk — `joinCRLF` over the rows

`rowPaint_writes_row` paints one row; `OffRow` says it leaves the others alone. The grid
walk threads them with `CRLF` separators, and the whole no-scroll argument is one fact:
between rows the cursor sits at `y < bot`, so the `LF` moves down rather than scrolling
(`lineFeed_interior`). `joinCRLF` emits no *trailing* separator, so the last row's `LF`
— the only one that could scroll — never happens. -/

/-- **`CRLF` between rows: cursor to the next row's start, every cell untouched.** The `CR`
discards any wrap-`pending` the row's last cell armed, and the `LF` (below `bot`) does not
scroll — so the whole `CRLF` is one clean cursor move on `v`, leaving grid, dims and modes,
and, controls, clearing REP's character. -/
theorem crlf_step {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (hy : v.cursor.y < v.bot)
    (hlt : v.bot < v.rows) :
    v.feed [0x0D, 0x0A] =
      { v with
        cursor := { x := 0, y := v.cursor.y + 1, pending := false }, last := none } := by
  rw [crlf_feed hg hu, lineFeed_interior v.carriageReturn (by exact hy) (by exact hlt)]
  rfl

/-- The per-row byte list `gridAnsi` builds, with the pen threaded — head-first, so the row
walk can peel it. Reversing `gridAnsi`'s accumulated rows produces this same list. -/
def rowsAnsi : List Row → Pen → List Bytes
  | [], _ => []
  | r :: rs, p => (rowPaint r p).1 :: rowsAnsi rs (rowPaint r p).2

/-- The reference left-appending fold produces exactly `rowsAnsi`. -/
theorem gridFold_eq_rowsAnsi :
    ∀ (rs : List Row) (pre : List Bytes) (p : Pen),
      (rs.foldl
            (fun (acc : List Bytes × Pen) row =>
              ((acc.1 ++ [(rowPaint row acc.2).1]), (rowPaint row acc.2).2))
            (pre, p)).1 =
        pre ++ rowsAnsi rs p
  | [], pre, p => by simp [rowsAnsi]
  | r :: rs, pre, p => by
    rw [List.foldl_cons, gridFold_eq_rowsAnsi rs (pre ++ [(rowPaint r p).1]) (rowPaint r p).2]
    rw [List.append_assoc]
    rfl

theorem gridAnsi_eq (grid : Array Row) :
    gridAnsi grid = csiNum 0 0x6D ++ (csiB ++ [0x48] ++ joinCRLF (rowsAnsi grid.toList {})) := by
  let rev := fun (acc : List Bytes × Pen) => (acc.1.reverse, acc.2)
  have h :=
    Array.foldl_hom rev (g₁ := fun acc row =>
      (acc.1 ++ [(rowPaint row acc.2).1], (rowPaint row acc.2).2)) (g₂ := fun acc row =>
      ((rowPaint row acc.2).1 :: acc.1, (rowPaint row acc.2).2)) (xs := grid) (init :=
      ([], ({} : Pen)))
      (by
        rintro ⟨bs, p⟩ row; simp [rev, List.reverse_append])
  have hr := congrArg (fun acc : List Bytes × Pen => acc.1.reverse) h
  simp only [rev, List.reverse_nil, List.reverse_reverse] at hr
  unfold gridAnsi
  dsimp only
  rw [hr]
  rw [show
      (grid.foldl
            (fun (acc : List Bytes × Pen) row =>
              ((acc.1 ++ [(rowPaint row acc.2).1]), (rowPaint row acc.2).2))
            ([], ({} : Pen))).1 =
        rowsAnsi grid.toList {}
      from by
      rw [← Array.foldl_toList, gridFold_eq_rowsAnsi grid.toList [] {}]; rfl]

/-- In range, `getD` returns the element whatever the default is. -/
theorem getD_lt' {α} (a : Array α) (i : Nat) (d : α) (h : i < a.size) : a.getD i d = a[i] := by
  rw [Array.getD, dite_eq_left h]; rfl

/-- Row length depends only on the grid and the column count, not the pen (which sets the
out-of-range default's *content*, never its size). -/
theorem size_getRow_congr {v w : Vt} (hg : v.grid = w.grid) (hc : v.cols = w.cols) (y : Nat) :
    (v.getRow y).size = (w.getRow y).size := by
  unfold Vt.getRow
  rw [hg]
  by_cases h : y < w.grid.size
  · rw [getD_lt' w.grid y (blankRow v.cols v.pen) h, getD_lt' w.grid y (blankRow w.cols w.pen) h]
  · rw [Array.getD, dite_eq_right h, Array.getD, dite_eq_right h]; simp [blankRow, hc]

/-- **A grid equals its target when every in-range cell agrees and the rows are the right
length.** The array-`ext` plumbing the grid claim needs, done once: grid `ext` over rows,
then row `ext` over columns, both bounded to what's actually there. -/
theorem grid_eq_of_cells {w : Vt} {tg : Array Row} {cols rows : Nat} (hwsz : w.grid.size = rows)
    (htgsz : tg.size = rows)
    (hcell :
      ∀ y', y' < rows → ∀ x, x < cols → w.getCell x y' = (tg.getD y' (blankRow cols {})).at x)
    (hwlen : ∀ y', y' < rows → (w.getRow y').size = cols)
    (htglen : ∀ y', y' < rows → (tg.getD y' (blankRow cols {})).size = cols) : w.grid = tg := by
  apply Array.ext
  · rw [hwsz, htgsz]
  · intro y' hy _
    have hyr : y' < rows := by
      rw [hwsz] at hy; exact hy
    have hrow : w.getRow y' = tg.getD y' (blankRow cols {}) := by
      apply Array.ext
      · rw [hwlen y' hyr, htglen y' hyr]
      · intro x hx _
        have hxc : x < cols := by
          rw [hwlen y' hyr] at hx; exact hx
        have := hcell y' hyr x hxc
        rw [show w.getCell x y' = (w.getRow y')[x] from by
            unfold Vt.getCell;
            rw [getD_lt' _ x default
                (by
                  rw [hwlen y' hyr]; exact hxc)],
          show (tg.getD y' (blankRow cols {})).at x = (tg.getD y' (blankRow cols {}))[x] from by
            unfold Row.at;
            rw [getD_lt' _ x default
                (by
                  rw [htglen y' hyr]; exact hxc)]] at this
        exact this
    rw [show w.grid[y'] = w.getRow y' from by
        unfold Vt.getRow;
        rw [getD_lt' _ y' _
            (by
              rw [hwsz]; exact hyr)],
      show tg[y'] = tg.getD y' (blankRow cols {}) from
        (getD_lt' tg y' (blankRow cols {})
            (by
              rw [htgsz]; exact hyr)).symm]
    exact hrow

/-- Build the frontier-0 `Matches` a row's paint starts from, out of the receiver's plain
state. Every field is a hypothesis the grid walk already carries; the `cells` obligation is
vacuous at frontier 0. -/
theorem matches_zero {w : Vt} {g : Row} {Y : Nat} {p : Pen} (hx : w.cursor.x = 0)
    (hy : w.cursor.y = Y) (hpd : w.cursor.pending = false) (harm : w.cursor.armed = false)
    (hpen : w.pen = p)
    (hg : w.pstate = .ground) (hu : w.u8need = 0) (ha : w.u8acc = 0) (hins : w.modes.insert = false)
    (hwrap : w.modes.wrap = true) (h0 : w.g0Line = false) (h1 : w.g1Line = false)
    (hrl : (w.getRow Y).size = w.cols) (hin : Y < w.grid.size) :
    Matches w { x := 0, y := Y, pen := p, pending := false } g 0 :=
  ⟨hx, hy, hpd, harm, hpen, hg, hu, ha, hins, hwrap, h0, h1, hrl, hin, Or.inl rfl, fun j hj =>
    absurd hj (by omega)⟩

/-- A painted row *is* the source row, as arrays: `Matches` at the full width plus both
being `cols` long makes them equal cell for cell and length for length, wherever the cursor
ends. -/
theorem row_eq_of_paint {w : Vt} {g : Row} {X Y cols : Nat} {pp : Pen} {pd : Bool}
    (hcols : w.cols = cols) (hrok : RowOk cols g)
    (hm : Matches w { x := X, y := Y, pen := pp, pending := pd } g cols) :
    w.getRow Y = g := by
  have hsz : (w.getRow Y).size = cols := by
    have := hm.rowLen; rw [hcols] at this; exact this
  apply Array.ext
  · rw [hsz, hrok.size]
  · intro j hj1 hj2
    have hjc : j < cols := by
      rw [hsz] at hj1; exact hj1
    have hjr : j < (w.getRow Y).size := by
      rw [hsz]; exact hjc
    have hjg : j < g.size := by
      rw [hrok.size]; exact hjc
    have hc : (w.getRow Y).getD j default = g.getD j default := hm.cells j hjc
    rw [getD_lt' (w.getRow Y) j default hjr, getD_lt' g j default hjg] at hc
    exact hc

/-- The receiver, poised to paint row `Y` of a `rows × cols` grid onto the target `tg`.
Bundled so the row walk's twenty-odd invariants read as one hypothesis and re-establish as
one. `done` is the running invariant: rows below `Y` already match `tg`. -/
structure Walking (cols rows : Nat) (tg : Array Row) (w : Vt) (Y : Nat) (p : Pen) : Prop where
  colsEq : w.cols = cols
  rowsEq : w.rows = rows
  top : w.top = 0
  bot : w.bot = rows - 1
  ground : w.pstate = .ground
  u8need : w.u8need = 0
  u8acc : w.u8acc = 0
  ins : w.modes.insert = false
  wrap : w.modes.wrap = true
  g0 : w.g0Line = false
  g1 : w.g1Line = false
  curx : w.cursor.x = 0
  cury : w.cursor.y = Y
  cpend : w.cursor.pending = false
  carm : w.cursor.armed = false
  pen : w.pen = p
  gsz : w.grid.size = rows
  rlens : ∀ y', (w.getRow y').size = cols
  done : ∀ y' x, y' < Y → w.getCell x y' = (tg.getD y' (blankRow cols {})).at x

/-- **The grid walk.** Painting the source rows `rs` from row `Y` onward carries the
receiver to a grid that matches `tg` on every row: rows below `Y` were already right and are
left alone (`OffRow`), row `Y` is painted (`rowPaint_writes_row`), and the `CRLF` between rows
moves down without scrolling (`crlf_step`, since `Y < bot`). `joinCRLF`'s missing trailing
separator is why the last row's line feed — the only one that could scroll — never fires. -/
theorem paint_rows {cols rows : Nat} {tg : Array Row} (hpos : 0 < cols) (hcl : cols < 65535) :
    ∀ (rs : List Row) (Y : Nat) (w : Vt) (p : Pen),
      Walking cols rows tg w Y p →
        Y + rs.length = rows →
        (∀ i (hi : i < rs.length), RowOk cols rs[i]) →
        (∀ i (hi : i < rs.length), rs[i] = tg.getD (Y + i) (blankRow cols {})) →
        (∀ y' x,
            y' < rows →
              (w.feed (joinCRLF (rowsAnsi rs p))).getCell x y' =
                (tg.getD y' (blankRow cols {})).at x) ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).grid.size = rows ∧
          (∀ y', ((w.feed (joinCRLF (rowsAnsi rs p))).getRow y').size = cols) ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).pstate = .ground ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).u8need = 0 ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).u8acc = 0 ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).modes.insert = false ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).modes.wrap = true ∧
          (w.feed (joinCRLF (rowsAnsi rs p))).sb.Like w.sb ∧
          counts (w.feed (joinCRLF (rowsAnsi rs p))) = counts w
  | [], Y, w, p, hw, hsum, _, _ => by
    have hYrows : Y = rows := by simpa using hsum
    subst hYrows
    show
      (∀ y' x,
          y' < Y →
            (w.feed (joinCRLF (rowsAnsi [] p))).getCell x y' =
              (tg.getD y' (blankRow cols {})).at x) ∧
        _ ∧ _
    rw [show rowsAnsi ([] : List Row) p = [] from rfl,
      show joinCRLF ([] : List Bytes) = [] from rfl, feed_nil]
    exact
      ⟨fun y' x h => hw.done y' x h, hw.gsz, hw.rlens, hw.ground, hw.u8need, hw.u8acc, hw.ins,
        hw.wrap, .refl _, rfl⟩
  | r :: rest, Y, w, p, hw, hsum, hrsok, hrstg => by
    have hYrows : Y < rows := by
      simp only [List.length_cons] at hsum; omega
    have hr0 : r = tg.getD Y (blankRow cols {}) := by
      have := hrstg 0 (by simp); simpa using this
    have hrok0 : RowOk cols r := by
      have := hrsok 0 (by simp); simpa using this
    have hgsY : Y < w.grid.size := by
      rw [hw.gsz]; exact hYrows
    have hm0 : Matches w { x := 0, y := Y, pen := p, pending := false } r 0 :=
      matches_zero hw.curx hw.cury hw.cpend hw.carm hw.pen hw.ground hw.u8need hw.u8acc hw.ins
        hw.wrap hw.g0 hw.g1 (by rw [hw.rlens Y, hw.colsEq]) hgsY
    have hrow_w : RowOk w.cols r := by
      rw [hw.colsEq]; exact hrok0
    obtain ⟨xr, pd, hM, hO⟩ :=
      rowPaint_writes_row hrow_w
        (by
          rw [hw.colsEq]; exact hpos)
        (by
          rw [hw.colsEq]; exact hcl)
        hm0
    have hrowY : (w.feed (rowPaint r p).1).getRow Y = r :=
      row_eq_of_paint (cols := w.cols) hO.cols hrow_w hM
    cases rest with
    | nil =>
      have hYlast : Y + 1 = rows := by simpa using hsum
      rw [show rowsAnsi [r] p = [(rowPaint r p).1] from rfl,
        show joinCRLF [(rowPaint r p).1] = (rowPaint r p).1 from rfl]
      refine ⟨fun y' x hy' => ?_, ?_, ?_, hM.ground, hM.u8need, hM.u8acc, hM.ins, hM.wrap, hO.sb,
        hO.counted⟩
      · by_cases hyY : y' = Y
        · subst hyY
          rw [show
                (w.feed (rowPaint r p).1).getCell x y' = ((w.feed (rowPaint r p).1).getRow y').at x
              from rfl,
            hrowY, hr0]
        · rw [hO.cells x y' hyY
              (by
                rw [hw.gsz]; omega)]
          exact hw.done y' x (by omega)
      · rw [hO.gridSize, hw.gsz]
      · intro y'; rw [hO.sizes y', hw.rlens y']
    | cons r' rest' =>
      have hstick : stick (w.feed (rowPaint r p).1) = stick w :=
        (smap_id_rowPaint r p w hw.ground).2
      have hbot1 : (w.feed (rowPaint r p).1).bot = rows - 1 := by
        have := congrArg Sticky.bot hstick; rw [stick_bot, stick_bot] at this; rw [this];
        exact hw.bot
      have hrows1 : (w.feed (rowPaint r p).1).rows = rows := by
        have := congrArg Sticky.rows hstick; rw [stick_rows, stick_rows] at this
        rw [this]; exact hw.rowsEq
      have htop1 : (w.feed (rowPaint r p).1).top = 0 := by
        have := congrArg Sticky.top hstick; rw [stick_top, stick_top] at this; rw [this];
        exact hw.top
      have hg01 : (w.feed (rowPaint r p).1).g0Line = false := by
        have := congrArg Sticky.g0 hstick; rw [stick_g0, stick_g0] at this; rw [this]; exact hw.g0
      have hg11 : (w.feed (rowPaint r p).1).g1Line = false := by
        have := congrArg Sticky.g1 hstick; rw [stick_g1, stick_g1] at this; rw [this]; exact hw.g1
      have hcuryY : (w.feed (rowPaint r p).1).cursor.y = Y := hM.curY
      have hcrlfy : (w.feed (rowPaint r p).1).cursor.y < (w.feed (rowPaint r p).1).bot := by
        rw [hcuryY, hbot1]; simp only [List.length_cons] at hsum; omega
      have hcrlf :=
        crlf_step hM.ground hM.u8need hcrlfy
          (by
            rw [hbot1]; omega)
      rw [show
          joinCRLF (rowsAnsi (r :: r' :: rest') p) =
            (rowPaint r p).1 ++ [0x0D, 0x0A] ++ joinCRLF (rowsAnsi (r' :: rest') (rowPaint r p).2)
          from rfl,
        feed_append, feed_append, hcrlf, hcuryY]
      have hwalk :
        Walking cols rows tg
          { (w.feed (rowPaint r p).1) with
            cursor := { x := 0, y := Y + 1, pending := false }, last := none }
          (Y + 1) (rowPaint r p).2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · show (w.feed (rowPaint r p).1).cols = cols
          rw [hO.cols, hw.colsEq]
        · exact hrows1
        · exact htop1
        · exact hbot1
        · exact hM.ground
        · exact hM.u8need
        · exact hM.u8acc
        · exact hM.ins
        · exact hM.wrap
        · exact hg01
        · exact hg11
        · exact hM.pen
        · show (w.feed (rowPaint r p).1).grid.size = rows
          rw [hO.gridSize, hw.gsz]
        · intro y'
          show ((w.feed (rowPaint r p).1).getRow y').size = cols
          rw [hO.sizes y', hw.rlens y']
        · intro y' x hy'
          show ((w.feed (rowPaint r p).1).getCell x y') = (tg.getD y' (blankRow cols {})).at x
          by_cases hyY : y' = Y
          · subst hyY
            rw [show
                (w.feed (rowPaint r p).1).getCell x y' = ((w.feed (rowPaint r p).1).getRow y').at x
                from rfl,
              hrowY, hr0]
          · rw [hO.cells x y' hyY
                (by
                  rw [hw.gsz]; omega)]
            exact hw.done y' x (by omega)
      obtain ⟨hcellR, hgszR, hrlR, hgrR, hunR, huaR, hinsR, hwrapR, hsbR, hcR⟩ :=
        paint_rows hpos hcl (r' :: rest') (Y + 1)
          { (w.feed (rowPaint r p).1) with
            cursor := { x := 0, y := Y + 1, pending := false }, last := none }
          (rowPaint r p).2 hwalk
          (by
            simp only [List.length_cons] at hsum ⊢; omega)
          (fun i hi => by
            have :=
              hrsok (i + 1)
                (by
                  simp only [List.length_cons] at hi ⊢; omega)
            simpa using this)
          (fun i hi => by
            have :=
              hrstg (i + 1)
                (by
                  simp only [List.length_cons] at hi ⊢; omega)
            rw [show Y + (i + 1) = Y + 1 + i from by omega] at this
            simpa using this)
      exact
        ⟨hcellR, hgszR, hrlR, hgrR, hunR, huaR, hinsR, hwrapR, hsbR.trans hO.sb,
          hcR.trans hO.counted⟩

/-! ### `gridAnsi`, painted into a receiver — the grid claim's core

`gridAnsi` is `SGR 0 · CSI H · joinCRLF (rows)`: reset the pen to default, home the cursor,
paint. The `SGR 0` and the home are what let the walk start from a *known* `(0, 0, {})`
whatever the receiver's cursor and pen were; `paint_rows` does the rest. -/

/-- **A bare `CSI H` is `moveTo 0 0`**, as a state equation. With no parameters both
arguments fall back to `1`, and with DECOM off `moveTo 0 0` is the true origin rather than
the scroll region's top, which is why `prologueAnsi` resets `?6l` before the paint.
`csiFinish` returns to ground and `moveTo` keeps it, so every non-cursor field frames
through at once, but REP's character, which a sequence clears. -/
theorem home_feed_eq {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (csiB ++ [0x48]) = { v.moveTo 0 0 with last := none } := by
  rw [show (csiB ++ [0x48] : Bytes) = [0x1B, 0x5B] ++ [(0x48 : UInt8)] from by simp [csiB]]
  rw [feed_append, keeps_csi_open hg hu,
    show ∀ (u : Vt), u.feed [(0x48 : UInt8)] = u.step 0x48 from fun _ => rfl]
  rw [csi_final_step_eq 0x48 (v := { v with pstate := .csi ({} : CsiState) }) (s := ({} : CsiState))
      rfl (by simpa using hu) rfl (by decide) (by decide)]
  unfold Vt.csiFinish
  rw [ite_eq_right (by decide)]
  dsimp only
  rw [show
      (Vt.csiDispatch { v with pstate := .csi ({} : CsiState) }) ({} : CsiState) 0x48 =
        (Vt.moveTo { v with pstate := .csi ({} : CsiState) }) 0 0
      from by
      unfold Vt.csiDispatch; rw [ite_eq_right (by decide)]; rfl]
  show
    ({ (Vt.moveTo { v with pstate := .csi ({} : CsiState) }) 0 0 with
          pstate := .ground, last := none } :
        Vt) =
      { v.moveTo 0 0 with last := none }
  unfold Vt.moveTo
  rw [hg]

/-- **The grid, painted.** From a receiver established by the prologue (ground, the right
modes, `top = 0`, `bot = rows - 1`, no alt screen) and of matching dimensions with
reproducible rows, `gridAnsi v.grid` reproduces `v.grid` exactly — array for array, cell for
cell. This is the heart of the grid claim; `restore_grid_of_paint` bolts the clear and the
tail onto it. Origin mode may be either: with the region the whole screen, the home is the
screen's first cell under DECOM as without it.

The seventh conjunct is the **history**, its rows where they are however they end, and it is here
rather than in a `Fixes (·.sb)` lemma because `gridAnsi` cannot have one: the stage ends in
`joinCRLF`, and a `CRLF` with the cursor at the region bottom scrolls with `allowSb := true` and
pushes the evicted row. Invariance is therefore conditional on the row count, which this
hypothesis list already carries — `hvsz` is the load-bearing one, and the claim is false without
it (a target taller than the receiver pushes exactly `v.grid.size - v.rows` rows). `hcl` is
`CHA`'s parameter cap, which each held cell's column move consumes. -/
theorem gridAnsi_writes_grid {u v : Vt} (hcols : u.cols = v.cols) (hrows : u.rows = v.rows)
    (hpos : 0 < v.cols) (hcl : v.cols < 65535) (htop : u.top = 0) (hbot : u.bot = v.rows - 1)
    (hg : u.pstate = .ground)
    (hun : u.u8need = 0) (hua : u.u8acc = 0) (hins : u.modes.insert = false)
    (hwrap : u.modes.wrap = true) (hg0 : u.g0Line = false) (hg1 : u.g1Line = false)
    (hgsz : u.grid.size = v.rows) (hrlens : ∀ y', (u.getRow y').size = v.cols)
    (hvok : ∀ y', RowOk v.cols (v.grid.getD y' (blankRow v.cols {})))
    (hvsz : v.grid.size = v.rows) :
    (u.feed (gridAnsi v.grid)).grid = v.grid ∧
      (u.feed (gridAnsi v.grid)).pstate = .ground ∧
      (u.feed (gridAnsi v.grid)).u8need = 0 ∧
      (u.feed (gridAnsi v.grid)).u8acc = 0 ∧
      (u.feed (gridAnsi v.grid)).modes.insert = false ∧
      (u.feed (gridAnsi v.grid)).modes.wrap = true ∧ (u.feed (gridAnsi v.grid)).sb.Like u.sb ∧
        counts (u.feed (gridAnsi v.grid)) = counts u := by
  rw [gridAnsi_eq]
  have hsgr :
    u.feed (csiNum 0 0x6D) =
      { u with
        pen := {}, last := none } := by
    rw [show csiNum 0 0x6D = sgrOf [0] from by simp [csiNum, sgrOf, joinSemi],
      sgrOf_feed [0] (by decide) (by decide) (by decide) hg hun,
      show penAfter u.pen [0] = ({} : Pen) from by
        simp [penAfter, sgrParamsOf, Vt.applySgr.go, Vt.sgrAttr]]
  rw [feed_append, feed_append, hsgr,
    home_feed_eq (v :=
      { u with
        pen := ({} : Pen), last := none })
      hg hun,
    show
      ({
            Vt.moveTo
              { u with
                pen := ({} : Pen), last := none }
              0 0 with
            last := none } :
          Vt) =
        Vt.moveTo
          { u with
            pen := ({} : Pen), last := none }
          0 0
      from rfl]
  have hu2cursor :
    ((Vt.moveTo
            { u with
              pen := ({} : Pen), last := none }
            0 0)).cursor.x =
        0 ∧
      ((Vt.moveTo
            { u with
              pen := ({} : Pen), last := none }
            0 0)).cursor.y =
        0 ∧
      ((Vt.moveTo
            { u with
              pen := ({} : Pen), last := none }
            0 0)).cursor.pending =
        false ∧
      ((Vt.moveTo
            { u with
              pen := ({} : Pen), last := none }
            0 0)).cursor.armed =
        false := by
    simp [Vt.moveTo, htop]
  have hwalk :
    Walking v.cols v.rows v.grid
      ((Vt.moveTo
        { u with
          pen := ({} : Pen), last := none }
        0 0))
      0 {} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [frame_moveTo]; exact hcols
    · rw [frame_moveTo]; exact hrows
    · rw [frame_moveTo]; exact htop
    · rw [frame_moveTo]; exact hbot
    · rw [frame_moveTo]; exact hg
    · rw [frame_moveTo]; exact hun
    · rw [frame_moveTo]; exact hua
    · rw [frame_moveTo]; exact hins
    · rw [frame_moveTo]; exact hwrap
    · rw [frame_moveTo]; exact hg0
    · rw [frame_moveTo]; exact hg1
    · exact hu2cursor.1
    · exact hu2cursor.2.1
    · exact hu2cursor.2.2.1
    · exact hu2cursor.2.2.2
    · rw [frame_moveTo]
    · rw [frame_moveTo]; exact hgsz
    · intro y'
      exact
        (size_getRow_congr (v :=
              (Vt.moveTo
                { u with
                  pen := ({} : Pen), last := none }
                0 0))
              (w := u) (by rw [frame_moveTo]) (by rw [frame_moveTo]) y').trans
          (hrlens y')
    · intro y' x h; exact absurd h (by omega)
  have hrs_len : v.grid.toList.length = v.rows := by
    rw [← hvsz]; simp
  have htlist :
    ∀ i (hi : i < v.grid.toList.length), v.grid.toList[i] = v.grid.getD i (blankRow v.cols {}) :=
    fun i hi => by
    rw [Array.getElem_toList, getD_lt' v.grid i (blankRow v.cols {}) (by simpa using hi)]
  obtain ⟨hcell, hgsz', hrl', hpg', hpu', hpa', hpi', hpw', hpsb, hpc⟩ :=
    paint_rows hpos hcl v.grid.toList 0
      ((Vt.moveTo
        { u with
          pen := ({} : Pen), last := none }
        0 0))
      {} hwalk
      (by
        rw [Nat.zero_add]; exact hrs_len)
      (fun i hi => by
        rw [htlist i hi]; exact hvok i)
      (fun i hi => by rw [htlist i hi, Nat.zero_add])
  refine
    ⟨grid_eq_of_cells (cols := v.cols) (rows := v.rows) hgsz' hvsz ?_ (fun y' _ => hrl' y') ?_,
      hpg', hpu', hpa', hpi', hpw', hpsb.trans (.of_eq (by rw [frame_moveTo])),
      hpc.trans (by rw [frame_moveTo])⟩
  · intro y' hyr x _; exact hcell y' x hyr
  · intro y' _; exact (hvok y').size

/-- **`gridAnsi_writes_grid` with the target grid as a bare `Array Row`.** The stashed main
grid in `screensAnsi`'s alt branch is not any `Vt`'s `.grid`, so the paint theorem is restated
over an explicit `tg : Array Row` and its `cols`/`rows`. Threading them through a receiver
record whose own dimensions are set to `cols`/`rows` makes every hypothesis line up
definitionally. -/
theorem gridAnsi_writes_rows {u : Vt} {tg : Array Row} {cols rows : Nat} (hcols : u.cols = cols)
    (hrows : u.rows = rows) (hpos : 0 < cols) (hcl : cols < 65535) (htop : u.top = 0)
    (hbot : u.bot = rows - 1)
    (hg : u.pstate = .ground) (hun : u.u8need = 0) (hua : u.u8acc = 0)
    (hins : u.modes.insert = false) (hwrap : u.modes.wrap = true) (hg0 : u.g0Line = false)
    (hg1 : u.g1Line = false) (hgsz : u.grid.size = rows) (hrlens : ∀ y', (u.getRow y').size = cols)
    (hvok : ∀ y', RowOk cols (tg.getD y' (blankRow cols {}))) (hvsz : tg.size = rows) :
    (u.feed (gridAnsi tg)).grid = tg ∧
      (u.feed (gridAnsi tg)).pstate = .ground ∧
      (u.feed (gridAnsi tg)).u8need = 0 ∧
      (u.feed (gridAnsi tg)).u8acc = 0 ∧
      (u.feed (gridAnsi tg)).modes.insert = false ∧
      (u.feed (gridAnsi tg)).modes.wrap = true ∧ (u.feed (gridAnsi tg)).sb.Like u.sb ∧
        counts (u.feed (gridAnsi tg)) = counts u :=
  gridAnsi_writes_grid (u := u) (v :=
    { u with
      grid := tg, cols := cols, rows := rows })
    hcols hrows hpos hcl htop hbot hg hun hua hins hwrap hg0 hg1 hgsz hrlens hvok hvsz

/-! ### The prologue's canonical mid-stream state — the entry `gridAnsi_writes_grid` assumes

`restore_sticky_any` computes the sticky bundle at the *end* of the stream (the session's
values, set by the tail). The grid walk needs it *after the prologue* — canonical: region
whole, no alt screen, ASCII charsets — which is the same chain stopped early. `rows ≥ 2` is
`DECSTBM`'s own constraint (a one-row region is degenerate); the one-row grid is handled
without it, since a single row cannot scroll. `DECSTBM`'s *parameter* cap
(`v.rows < 65535`) is not a hypothesis: this is the only place in the chain that consumes it,
and `Good w`'s `rowsLe` plus `hrows` supply it, so it is derived rather than stated. -/

theorem prologue_sticky (v w : Vt) (hgood : Good w) (hrows : w.rows = v.rows) :
    (w.feed (prologueAnsi v)).pstate = .ground ∧
      stick (w.feed (prologueAnsi v)) = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩ := by
  have hfits : v.rows < 65535 := by
    have := hgood.rowsLe; rw [hrows] at this; omega
  have hpos1 : 1 ≤ v.rows := hrows ▸ hgood.rowsPos
  rw [show
      prologueAnsi v =
        escSeq 0x5C ++ modeSet 69 false ++ modeSet 1049 false ++ Write.unlink.bytes ++
          Keys.reset.bytes ++
          Keys.pop.bytes ++
          csiNum 4 0x6C ++
          modeSet 6 false ++
          modeSet 7 true ++
          csiNum2 1 v.rows 0x72 ++
          escCharset 0x28 0x42 ++
          escCharset 0x29 0x42 ++
          [0x0F]
      from by simp only [prologueAnsi, lead_eq]]
  have h00 :
    (w.feed (escSeq 0x5C)).pstate = .ground ∧
      stick (w.feed (escSeq 0x5C)) = stick (w.feed (escSeq 0x5C)) :=
    ⟨(st_grounds w).1, rfl⟩
  have h0 :=
    sput_congr (sput_step h00 (smap_modeSet 69 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  obtain ⟨c0, c1, cso, h1''⟩ := sput_leave1049 h0
  obtain ⟨A, hA⟩ :
    ∃ y : Sticky,
      { stAlt false (stick (w.feed (escSeq 0x5C))) with
          g0 := c0, g1 := c1, so := cso } =
        y :=
    ⟨_, rfl⟩
  have hArows : A.rows = v.rows := by
    rw [← hA]
    exact (stAlt_rows false _).trans ((rows_st_lead w).trans hrows)
  have hAalt : A.alt = false := by
    rw [← hA]; exact stAlt_alt false _
  obtain ⟨Ar, At, Ab, Ag0, Ag1, Aso, Aal⟩ := A
  simp only at hArows hAalt
  subst hArows hAalt
  have hAtb : v.rows = 1 → At = 0 ∧ Ab = 0 := by
    intro hr1
    have hgoodE : Good (w.feed (escSeq 0x5C)) := Good.feed _ hgood
    have hrE : (w.feed (escSeq 0x5C)).rows = 1 := by
      rw [rows_st_lead, hrows]; exact hr1
    have key :
      (stAlt false (stick (w.feed (escSeq 0x5C)))).top = 0 ∧
        (stAlt false (stick (w.feed (escSeq 0x5C)))).bot = 0 := by
      have hb0 : (w.feed (escSeq 0x5C)).bot = 0 := by
        have := hgoodE.botLt; rw [hrE] at this; omega
      have ht0 : (w.feed (escSeq 0x5C)).top = 0 := by
        have := hgoodE.topLe; omega
      rw [stAlt_top, stAlt_bot, stick_top, stick_bot]
      exact ⟨ht0, hb0⟩
    exact ⟨(congrArg Sticky.top hA).symm.trans key.1, (congrArg Sticky.bot hA).symm.trans key.2⟩
  have h1' := sput_congr h1'' hA
  have h1 := sput_congr (sput_step h1' smap_id_unlink) (id_eq _)
  have hq1 := sput_congr (sput_step h1 smap_id_reset) (id_eq _)
  have hq2 := sput_congr (sput_step hq1 smap_id_pop) (id_eq _)
  have h2s := sput_congr (sput_step hq2 smap_id_irm_reset) (id_eq _)
  have h3 :=
    sput_congr (sput_step h2s (smap_modeSet 6 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have h4 :=
    sput_congr (sput_step h3 (smap_modeSet 7 true (by decide) (by decide)))
      (stSetMode_of_not_screen true _)
  have h5 :=
    sput_congr (sput_step h4 (smap_stbm 1 v.rows (by decide) (by omega) (by decide) (by omega)))
      (show
        stStbm (1 - 1) (min v.rows v.rows - 1) (⟨v.rows, At, Ab, Ag0, Ag1, Aso, false⟩ : Sticky) =
          ⟨v.rows, 0, v.rows - 1, Ag0, Ag1, Aso, false⟩
        from by
        rw [Nat.min_self]
        by_cases hrge : 0 < v.rows - 1
        · rw [stStbm_of (by omega)
              (show v.rows - 1 < (⟨v.rows, At, Ab, Ag0, Ag1, Aso, false⟩ : Sticky).rows from by
                simp only; omega)]
        · have hr1 : v.rows = 1 := by omega
          obtain ⟨hat0, hab0⟩ := hAtb hr1
          rw [hr1, hat0, hab0]; rfl)
  have h6 :=
    sput_congr (sput_step h5 (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide)))
      (show
        stCharset 0x28 0x42 (⟨v.rows, 0, v.rows - 1, Ag0, Ag1, Aso, false⟩ : Sticky) =
          ⟨v.rows, 0, v.rows - 1, false, Ag1, Aso, false⟩
        from by
        unfold stCharset; rw [ite_eq_left (by decide)]; rfl)
  have h7 :=
    sput_congr (sput_step h6 (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide)))
      (show
        stCharset 0x29 0x42 (⟨v.rows, 0, v.rows - 1, false, Ag1, Aso, false⟩ : Sticky) =
          ⟨v.rows, 0, v.rows - 1, false, false, Aso, false⟩
        from by
        unfold stCharset; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl)
  have h8 :=
    sput_congr (sput_step h7 smap_si)
      (show
        ({ (⟨v.rows, 0, v.rows - 1, false, false, Aso, false⟩ : Sticky) with so := false }) =
          ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩
        from rfl)
  exact h8

/-- The prologue's `DECSTBM` (`CSI 1 ; rows r`) writes no `Modes` field — it moves the
region and homes the cursor, both outside `Modes`. -/
theorem mmap_id_stbm2 (a b : Nat) : MMap id (csiNum2 a b 0x72) := by
  rw [show csiNum2 a b 0x72 = csiB ++ (digits a ++ [0x3B] ++ digits b) ++ [0x72] from by
      simp [csiNum2, csiB, List.append_assoc]]
  exact
    fixes_csi_seq_plain psBlind_modes _ 0x72 (paramBytes_digits2 a b) (by decide) (by decide)
      (fun w t hp => modes_csiDispatch_stbm w t hp)

/-- `DECAWM`/`DECOM` on the abstract modes: each sets exactly its field. `DECOM` goes
through `moveTo`, which frames away. -/
theorem smMod_daw7 (X : Modes) (on : Bool) : smMod 7 on X = { X with wrap := on } := by rfl

theorem smMod_dom6 (X : Modes) (on : Bool) : smMod 6 on X = { X with origin := on } := by
  show
    ((Vt.moveTo { Vt.init 1 1 with modes := { X with origin := on } } 0 0)).modes =
      { X with origin := on }
  rw [frame_moveTo]

/-- **The prologue leaves insert off, wrap on, origin off** — the three `Modes` facts the
grid walk needs, established absolutely by `IRM 4l`, `DECAWM ?7h`, `DECOM ?6l`, and untouched
by the region set, the charsets and the shift state that follow. -/
theorem prologue_modes (v w : Vt) :
    (w.feed (prologueAnsi v)).modes.insert = false ∧
      (w.feed (prologueAnsi v)).modes.wrap = true ∧
      (w.feed (prologueAnsi v)).modes.origin = false := by
  obtain ⟨g2', u2'⟩ :=
    unlink_grounds (((w.feed (escSeq 0x5C)).feed (modeSet 69 false)).feed (modeSet 1049 false))
  obtain ⟨g2, u2⟩ := quiet_grounds g2' u2'
  have hmm :
    MMap (fun m => smMod 7 true (smMod 6 false ({ m with insert := false })))
      (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++ csiNum2 1 v.rows 0x72 ++
        escCharset 0x28 0x42 ++
        escCharset 0x29 0x42 ++
        [0x0F]) := by
    have :=
      ((((((mmap_irm false).comp (mmap_modeSet 6 false (by decide) (by decide) (by simp))).comp
                        (mmap_modeSet 7 true (by decide) (by decide) (by simp))).comp
                    (mmap_id_stbm2 1 v.rows)).comp
                (mmap_id_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
            (mmap_id_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
        mmap_id_si
    refine this.congr (fun m => ?_)
    simp only [id_eq]
  rw [show
      prologueAnsi v =
        escSeq 0x5C ++
          (modeSet 69 false ++
            (modeSet 1049 false ++
              (Write.unlink.bytes ++
                (Keys.reset.bytes ++
                  (Keys.pop.bytes ++
                    (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++ csiNum2 1 v.rows 0x72 ++
                      escCharset 0x28 0x42 ++
                      escCharset 0x29 0x42 ++
                      [0x0F]))))))
      from by simp only [prologueAnsi, lead_eq, List.append_assoc],
    feed_append w (escSeq 0x5C), feed_append (w.feed (escSeq 0x5C)) (modeSet 69 false),
    feed_append _ (modeSet 1049 false), feed_append _ Write.unlink.bytes,
    feed_append _ Keys.reset.bytes, feed_append _ Keys.pop.bytes]
  obtain ⟨-, -, hmodes⟩ := hmm _ g2 u2
  rw [hmodes]
  dsimp only
  rw [smMod_daw7, smMod_dom6]
  exact ⟨rfl, rfl, rfl⟩

/-! ### The paint's entry state, assembled

`gridAnsi_writes_grid` asks for a receiver already established. `restore` establishes it with
`prologueAnsi ++ SGR 0 ++ cleanAnsi`, and every fact it needs is now available: the sticky bundle
and the modes from the prologue, the dimensions from `dims_feed`, the reproducible rows from
`renderable_feed`, and the decoder from `uaz_feed` — the last being the one that needed its
own argument, since a CSI final byte zeroes `u8need` but not `u8acc`. -/

/-- **All bytes ASCII** — the side condition `uaz_feed` reads. Composable like `Ends`,
`Quiet` and `ParamBytes`, so each emitter stage discharges it once. -/
def Ascii (bs : Bytes) : Prop := ∀ b ∈ bs, b < 0x80

theorem Ascii.nil : Ascii [] := fun _ h => absurd h (by simp)

theorem Ascii.append {a b : Bytes} (ha : Ascii a) (hb : Ascii b) : Ascii (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem Ascii.cons {x : UInt8} {l : Bytes} (hx : x < 0x80) (hl : Ascii l) : Ascii (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · subst h; exact hx
  · exact hl y h

theorem ascii_digits (n : Nat) : Ascii (digits n) := by
  intro b hb; have := digits_range n b hb; grind

theorem ascii_csiB : Ascii csiB := Ascii.cons (by decide) (Ascii.cons (by decide) Ascii.nil)

theorem ascii_escB : Ascii escB := Ascii.cons (by decide) Ascii.nil

theorem ascii_csiNum (n : Nat) (f : UInt8) (hf : f < 0x80) : Ascii (csiNum n f) := by
  rw [show csiNum n f = csiB ++ digits n ++ [f] from rfl]
  exact (ascii_csiB.append (ascii_digits n)).append (Ascii.cons hf Ascii.nil)

theorem ascii_csiNum2 (a b : Nat) (f : UInt8) (hf : f < 0x80) : Ascii (csiNum2 a b f) := by
  rw [show csiNum2 a b f = csiB ++ digits a ++ [0x3B] ++ digits b ++ [f] from rfl]
  exact
    (((ascii_csiB.append (ascii_digits a)).append (Ascii.cons (by decide) Ascii.nil)).append
          (ascii_digits b)).append
      (Ascii.cons hf Ascii.nil)

theorem ascii_cleanAnsi : Ascii cleanAnsi := by
  unfold cleanAnsi csiPlain
  exact
    ((ascii_csiNum2 9999 9999 0x48 (by decide)).append (ascii_csiNum 1 0x4A (by decide))).append
      (ascii_csiB.append (Ascii.cons (by decide) Ascii.nil))

theorem ascii_csiPriv (n : Nat) (f : UInt8) (hf : f < 0x80) : Ascii (csiPriv n f) := by
  rw [show csiPriv n f = csiB ++ [0x3F] ++ digits n ++ [f] from rfl]
  exact
    ((ascii_csiB.append (Ascii.cons (by decide) Ascii.nil)).append (ascii_digits n)).append
      (Ascii.cons hf Ascii.nil)

theorem ascii_modeSet (n : Nat) (on : Bool) : Ascii (modeSet n on) := by
  unfold modeSet
  exact ascii_csiPriv n _ (by cases on <;> decide)

theorem ascii_escSeq (f : UInt8) (hf : f < 0x80) : Ascii (escSeq f) := by
  rw [show escSeq f = escB ++ [f] from rfl]
  exact ascii_escB.append (Ascii.cons hf Ascii.nil)

/-- What linger writes first, ST, the margins off, the main screen, the end of a hyperlink and
keyboard quiet, is ASCII. -/
theorem ascii_lead : Ascii (lead.flatMap Write.bytes) := by
  rw [lead_eq]
  have reset : Ascii Keys.reset.bytes := by
    rw [show Keys.reset.bytes = [0x1B, 0x5B, 0x3E, 0x34, 0x6D] by decide +kernel]
    show ∀ b ∈ ([0x1B, 0x5B, 0x3E, 0x34, 0x6D] : List UInt8), b < 0x80
    decide
  have pop : Ascii Keys.pop.bytes := by
    rw [show Keys.pop.bytes = [0x1B, 0x5B, 0x3C, 0x39, 0x39, 0x75] by decide +kernel]
    show ∀ b ∈ ([0x1B, 0x5B, 0x3C, 0x39, 0x39, 0x75] : List UInt8), b < 0x80
    decide
  exact
    (((((ascii_escSeq 0x5C (by decide)).append (ascii_modeSet 69 false)).append
                  (ascii_modeSet 1049 false)).append
              (by
                show ∀ b ∈ ([0x1B, 0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C] : List UInt8), b < 0x80
                decide)).append
          reset).append
      pop

theorem ascii_escCharset (i x : UInt8) (hi : i < 0x80) (hx : x < 0x80) :
    Ascii (escCharset i x) := by
  rw [show escCharset i x = escB ++ [i, x] from rfl]
  exact ascii_escB.append (Ascii.cons hi (Ascii.cons hx Ascii.nil))

theorem ascii_joinSemi : ∀ (l : List Nat), Ascii (joinSemi l)
  | [] => Ascii.nil
  | [n] => by
    rw [show joinSemi [n] = digits n from rfl]; exact ascii_digits n
  | n :: m :: l => by
    rw [show joinSemi (n :: m :: l) = digits n ++ [0x3B] ++ joinSemi (m :: l) from rfl]
    exact
      (ascii_digits n |>.append (Ascii.cons (by decide) Ascii.nil)).append (ascii_joinSemi (m :: l))

theorem ascii_sgrOf (codes : List Nat) : Ascii (sgrOf codes) := by
  rw [show sgrOf codes = csiB ++ joinSemi codes ++ [0x6D] from rfl]
  exact (ascii_csiB.append (ascii_joinSemi codes)).append (Ascii.cons (by decide) Ascii.nil)

theorem ascii_sgrColorSeq (c : Color) (isFg : Bool) : Ascii (sgrColorSeq c isFg) := by
  unfold sgrColorSeq
  split
  · exact Ascii.nil
  · exact ascii_sgrOf _

theorem ascii_penSgr (p : Pen) : Ascii (penSgr p) := by
  unfold penSgr
  exact ((ascii_sgrOf _).append (ascii_sgrColorSeq _ _)).append (ascii_sgrColorSeq _ _)

/-- The establishing prefix — prologue, SGR reset, clear — is all ASCII. -/
theorem ascii_paint_prefix (v : Vt) : Ascii (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) := by
  refine (Ascii.append ?_ (ascii_csiNum 0 0x6D (by decide))).append ascii_cleanAnsi
  unfold prologueAnsi
  exact
    ((((((ascii_lead.append (ascii_csiNum 4 0x6C (by decide))).append
                          (ascii_modeSet 6 false)).append
                      (ascii_modeSet 7 true)).append
                  (ascii_csiNum2 1 v.rows 0x72 (by decide))).append
              (ascii_escCharset 0x28 0x42 (by decide) (by decide))).append
          (ascii_escCharset 0x29 0x42 (by decide) (by decide))).append
      (Ascii.cons (by decide) Ascii.nil)

/-- **The paint's entry state.** After the establishing prefix, a `Good`/`Renderable` receiver
of the session's dimensions — whose decoder is quiesced, which is the `u8acc` precondition —
satisfies every hypothesis `gridAnsi_writes_grid` asks for. -/
theorem paint_entry (v w : Vt) (hgood : Good w) (hren : Renderable w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0) :
    let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)
    u.cols = v.cols ∧
      u.rows = v.rows ∧
      u.top = 0 ∧
      u.bot = v.rows - 1 ∧
      u.pstate = .ground ∧
      u.u8need = 0 ∧
      u.u8acc = 0 ∧
      u.modes.insert = false ∧
      u.modes.wrap = true ∧
      u.modes.origin = false ∧
      u.g0Line = false ∧
      u.g1Line = false ∧
      u.grid.size = v.rows ∧
      (∀ y', (u.getRow y').size = v.cols) ∧
      u.altGrid = none ∧ stick u = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩ := by
  intro u
  have hd : dims u = dims w := dims_feed _ hgood
  have hucols : u.cols = v.cols := by
    rw [← dims_fst u, hd, dims_fst]; exact hcols
  have hurows : u.rows = v.rows := by
    rw [← dims_snd u, hd, dims_snd]; exact hrows
  have hurend : Renderable u := renderable_feed hren _
  obtain ⟨hgsz, hrok⟩ := hurend.main
  have hpro := prologue_sticky v w hgood hrows
  have hst :
    (u.pstate = .ground ∧ stick u = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩) := by
    have e1 := sput_congr (sput_step hpro (smap_id_sgrNum 0)) (id_eq _)
    have e2 := sput_congr (sput_step e1 smap_id_cleanAnsi) (id_eq _)
    exact e2
  have hmod : u.modes.insert = false ∧ u.modes.wrap = true ∧ u.modes.origin = false := by
    obtain ⟨hi, hw, ho⟩ := prologue_modes v w
    have hm : MMap id (csiNum 0 0x6D ++ cleanAnsi) := mmap_id_append mmap_id_sgr mmap_id_cleanAnsi
    have hpg : (w.feed (prologueAnsi v)).pstate = .ground := prologue_grounds v w
    have hpu : (w.feed (prologueAnsi v)).u8need = 0 :=
      (uaz_feed (prologueAnsi v)
          (fun b hb =>
            ascii_paint_prefix v b (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hb)))))
          hun hua).1
    obtain ⟨-, -, hmm⟩ := hm (w.feed (prologueAnsi v)) hpg hpu
    have : u.modes = (w.feed (prologueAnsi v)).modes := by
      show (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).modes = _
      rw [show
          prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi =
            prologueAnsi v ++ (csiNum 0 0x6D ++ cleanAnsi)
          from by simp only [List.append_assoc],
        feed_append, hmm, id_eq]
    rw [this]
    exact ⟨hi, hw, ho⟩
  obtain ⟨huun, huua⟩ := uaz_feed _ (ascii_paint_prefix v) hun hua
  refine
    ⟨hucols, hurows, ?_, ?_, hst.1, huun, huua, hmod.1, hmod.2.1, hmod.2.2, ?_, ?_, by
      rw [hgsz, hurows], fun y' => ?_, ?_, hst.2⟩
  case refine_6 =>
    have : u.altGrid.isSome = false := by rw [← stick_alt u, hst.2]
    exact
      Option.not_isSome_iff_eq_none.mp
        (by
          rw [this]; simp)
  · rw [← stick_top u, hst.2]
  · rw [← stick_bot u, hst.2]
  · rw [← stick_g0 u, hst.2]
  · rw [← stick_g1 u, hst.2]
  · have := (hrok y').size
    rw [show u.getRow y' = u.grid.getD y' (blankRow u.cols u.pen) from rfl]
    by_cases hy : y' < u.grid.size
    · rw [getD_lt' u.grid y' _ hy, ← getD_lt' u.grid y' (blankRow u.cols {}) hy, hucols] at *
      exact this
    · rw [Array.getD, dite_eq_right hy]
      show (blankRow u.cols u.pen).size = v.cols
      rw [show (blankRow u.cols u.pen).size = u.cols from by simp [blankRow]]; exact hucols

/-! ### The history stage, between the prefix and the paint

`screensAnsi` now leads with `scrollbackAnsi v`, so the paint's entry state has to
survive it. It does, and — the point of the whole staged design —
**with no hypothesis about the ring**: none of `paint_entry`'s sixteen conjuncts is
about cells, and `Good`/`Renderable` are preserved by feeding *any* bytes. A
`RowOk`/`fitRow`/`v.sb` hypothesis in a *screen* proof would mean the staging broke. -/

/-- **The bridge.** Feeding the history stage after `paint_entry`'s prefix
re-establishes all sixteen of `paint_entry`'s conjuncts, so
`gridAnsi_writes_grid` can be applied at the later state unchanged.

Where each comes from: dims by `dims_feed`; the region, charsets, shift state and
which-screen from `smap_id_scrollbackAnsi` (`SMap` carries no `u8need` side
condition, which is what makes those one line each); `grid.size`/row lengths from
`renderable_feed`; and `u8need` plus the three modes from `sbTail_modes`, i.e. from
the stage's ESC-leading mode tail — **not** from "the stage ends in ASCII", which
is not a route: `uaz_feed` needs every byte below 0x80 and the ring paint emits
glyphs. `u8acc` then follows from `u8Ok_feed`. -/
theorem scrollback_entry {u v : Vt} (hgood : Good u) (hren : Renderable u) (hcols : u.cols = v.cols)
    (hrows : u.rows = v.rows) (hg : u.pstate = .ground) (hua : u.u8acc = 0)
    (hst : stick u = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩) :
    let z := u.feed (scrollbackAnsi v)
    z.cols = v.cols ∧
      z.rows = v.rows ∧
      z.top = 0 ∧
      z.bot = v.rows - 1 ∧
      z.pstate = .ground ∧
      z.u8need = 0 ∧
      z.u8acc = 0 ∧
      z.modes.insert = false ∧
      z.modes.wrap = true ∧
      z.modes.origin = false ∧
      z.g0Line = false ∧
      z.g1Line = false ∧
      z.grid.size = v.rows ∧
      (∀ y', (z.getRow y').size = v.cols) ∧
      z.altGrid = none ∧ stick z = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩ := by
  intro z
  obtain ⟨hzg, hzst⟩ := smap_id_scrollbackAnsi v u hg
  have hstz : stick z = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩ := by
    show stick (u.feed (scrollbackAnsi v)) = _
    rw [hzst, id_eq, hst]
  have hd : dims z = dims u := dims_feed _ hgood
  have hzcols : z.cols = v.cols := by
    rw [← dims_fst z, hd, dims_fst]; exact hcols
  have hzrows : z.rows = v.rows := by
    rw [← dims_snd z, hd, dims_snd]; exact hrows
  obtain ⟨hgsz, hrok⟩ := (renderable_feed hren (scrollbackAnsi v)).main
  have hsplit :
    scrollbackAnsi v =
      (if (sbRows v).isEmpty then []
        else
          csiNum 3 0x4A ++
              (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {})) ++
            (List.replicate (v.rows - 1) crlfB).flatten) ++
        (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true) := by
    unfold scrollbackAnsi; simp only [List.append_assoc]
  obtain ⟨-, hzun, hzins, hzwrap, hzorg⟩ := sbTail_modes (smap_id_sbPush v u hg).1
  have hzun' : z.u8need = 0 := by
    show (u.feed (scrollbackAnsi v)).u8need = 0
    rw [hsplit, feed_append]
    exact hzun
  have hzua : z.u8acc = 0 := u8Ok_feed (scrollbackAnsi v) (fun _ => hua) hzun'
  refine
    ⟨hzcols, hzrows, ?_, ?_, hzg, hzun', hzua, ?_, ?_, ?_, ?_, ?_, by rw [hgsz, hzrows], fun y' =>
      ?_, ?_, hstz⟩
  · rw [← stick_top z, hstz]
  · rw [← stick_bot z, hstz]
  · show (u.feed (scrollbackAnsi v)).modes.insert = false
    rw [hsplit, feed_append]; exact hzins
  · show (u.feed (scrollbackAnsi v)).modes.wrap = true
    rw [hsplit, feed_append]; exact hzwrap
  · show (u.feed (scrollbackAnsi v)).modes.origin = false
    rw [hsplit, feed_append]; exact hzorg
  · rw [← stick_g0 z, hstz]
  · rw [← stick_g1 z, hstz]
  · have := (hrok y').size
    rw [show z.getRow y' = z.grid.getD y' (blankRow z.cols z.pen) from rfl]
    by_cases hy : y' < z.grid.size
    · rw [getD_lt' z.grid y' _ hy, ← getD_lt' z.grid y' (blankRow z.cols {}) hy, hzcols] at *
      exact this
    · rw [Array.getD, dite_eq_right hy]
      show (blankRow z.cols z.pen).size = v.cols
      rw [show (blankRow z.cols z.pen).size = z.cols from by simp [blankRow]]; exact hzcols
  · have hns : z.altGrid.isSome = false := by rw [← stick_alt z, hstz]
    exact
      Option.not_isSome_iff_eq_none.mp
        (by
          rw [hns]; simp)

end Terminal.Render

/-! ## The clean slate keeps the ring — and why the generic CSI walk cannot say so

`fixes_csiNum`'s dispatch obligation is quantified over **every** `CsiState`, and at
`final = 0x4A` that obligation is false: `eraseScreen 3` sets `sb := {}`. So the slate's `ED 1`
needs the emitted parameter identified with the parsed one — the digit bridge,
`fixes_csiNum_arg`. -/

namespace Terminal.Vt

/-- An erase keeps the history's rows where they are, however they end. -/
theorem sb_eraseRowSpan (v : Vt) (y f t : Nat) : (v.eraseRowSpan y f t).sb.Like v.sb := by
  rw [frame_eraseRowSpan]; exact Ring.like_ends v.sb _

theorem foldl_eraseRowSpan_sb :
    ∀ (l : List Nat) (v : Vt),
      (l.foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) v).sb.Like v.sb
  | [], v => .refl v.sb
  | i :: is, v => by
    rw [List.foldl_cons]
    exact (foldl_eraseRowSpan_sb is (v.eraseRowSpan i 0 v.cols)).trans (sb_eraseRowSpan v i 0 _)

/-- `ED 1` is the `1` arm of the match, so this is definitional. Having the equation as a lemma
keeps the match out of callers' proofs, where an in-tactic split leaves an unreduced
`match 1 with …` that `rw` cannot see through. -/
theorem eraseScreen_one_eq (v : Vt) :
    v.eraseScreen 1 =
      (List.range (v.eraseLine 1).cursor.y).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols)
        (v.eraseLine 1) := by
  rfl

/-- **`ED 1` clears cells and keeps history**, its rows where they are however they end, which is
the whole difference between it and `ED 3` and the reason `restore` can start with a clean slate
without discarding the ring it is about to replay. -/
theorem sb_eraseScreen_one (v : Vt) : (v.eraseScreen 1).sb.Like v.sb := by
  rw [eraseScreen_one_eq]
  refine (foldl_eraseRowSpan_sb _ _).trans ?_
  show (v.eraseRowSpan v.cursor.y 0 (v.cursor.x + 1)).sb.Like v.sb
  exact sb_eraseRowSpan v v.cursor.y 0 (v.cursor.x + 1)

end Terminal.Vt

namespace Terminal.Render

open Terminal.Vt

/-- The history's rows in their places, however they end: the projection whose equality is
`Ring.Like`. -/
def sbPlaced (v : Vt) : Array Row × Nat := (v.sb.data, v.sb.start)

theorem psBlind_sbPlaced : PsBlind sbPlaced := fun _ _ _ => rfl

/-- Rings alike place their rows alike. -/
theorem sbPlaced_eq {v w : Vt} (h : v.sb.Like w.sb) : sbPlaced v = sbPlaced w := by
  unfold sbPlaced; rw [h.1, h.2]

/-- Rows placed alike are rings alike. -/
theorem like_of_sbPlaced {v w : Vt} (h : sbPlaced v = sbPlaced w) : v.sb.Like w.sb :=
  Prod.mk.inj h

/-- What keeps the history keeps its rows in their places. -/
theorem Fixes.placed {bs : Bytes} (h : Fixes (fun v : Vt => v.sb) bs) : Fixes sbPlaced bs :=
  fun v hg hu =>
    let ⟨h1, h2, h3⟩ := h v hg hu
    ⟨h1, h2, sbPlaced_eq (.of_eq h3)⟩

theorem sb_csiDispatch_ed1 (v : Vt) (s : CsiState) (ha : s.arg 0 0 = 1) :
    (v.csiDispatch s 0x4A).sb.Like v.sb := by
  by_cases hi : (s.ignore || !s.takes 0x4A) = true
  · rw [csiDispatch_skipped _ hi]; exact .refl _
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    show
      (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
          else v.eraseScreen (s.arg 0 0)).sb.Like
        v.sb
    rw [ha, ite_eq_left (show 1 ≤ 2 by decide)]
    exact sb_eraseScreen_one v

theorem fixes_sb_ed1 : Fixes sbPlaced (csiNum 1 0x4A) :=
  fixes_csiNum_arg psBlind_sbPlaced 1 0x4A (by decide) (by decide) (by omega) fun w t sub ha =>
    sbPlaced_eq
      (sb_csiDispatch_ed1 w t
        (by
          rw [arg_of_one_of 0 (by simpa using ha)]; rfl))

/-- **The clean slate keeps the ring's rows**: its CUPs move the cursor and its `ED 1` erases
cells. -/
theorem fixes_sb_cleanAnsi : Fixes sbPlaced cleanAnsi := by
  unfold cleanAnsi
  refine
    ((fixes_csiNum2 psBlind_sb 9999 9999 0x48 (by decide) (by decide)
            sb_csiDispatch_cup).placed.append
          fixes_sb_ed1).append
      ?_
  rw [show csiPlain 0x48 = csiB ++ [] ++ [0x48] from by simp [csiPlain]]
  exact
    (fixes_csi_seq psBlind_sb [] 0x48 ParamBytes.nil (by decide) (by decide)
        sb_csiDispatch_cup).placed

/-- The history's counts are blind to the parser state. -/
theorem psBlind_counts : PsBlind counts := fun _ _ _ => rfl

/-- A CUP counts nothing. -/
theorem counts_csiDispatch_cup (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x48) = counts v := by
  rw [frame_csiDispatch_cup]

/-- An SGR counts nothing. -/
theorem counts_csiDispatch_sgr (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x6D) = counts v := by
  rw [frame_csiDispatch_sgr]

/-- `ED 1` counts nothing: only mode 3 counts an erasure. -/
theorem counts_csiDispatch_ed1 (v : Vt) (s : CsiState) (ha : s.arg 0 0 = 1) :
    counts (v.csiDispatch s 0x4A) = counts v := by
  by_cases hi : (s.ignore || !s.takes 0x4A) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    show
      counts
          (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
          else v.eraseScreen (s.arg 0 0)) =
        counts v
    rw [ha, ite_eq_left (show 1 ≤ 2 by decide)]
    exact Pushes.counts_eraseScreen_ne v 1 (by decide)

theorem fixes_counts_ed1 : Fixes counts (csiNum 1 0x4A) :=
  fixes_csiNum_arg psBlind_counts 1 0x4A (by decide) (by decide) (by omega) fun w t sub ha =>
    counts_csiDispatch_ed1 w t
      (by
        rw [arg_of_one_of 0 (by simpa using ha)]; rfl)

/-- **The clean slate counts nothing**: its CUPs move the cursor and its `ED 1` erases cells, not
the history. -/
theorem fixes_counts_cleanAnsi : Fixes counts cleanAnsi := by
  unfold cleanAnsi
  refine
    ((fixes_csiNum2 psBlind_counts 9999 9999 0x48 (by decide) (by decide)
            counts_csiDispatch_cup).append
          fixes_counts_ed1).append
      ?_
  rw [show csiPlain 0x48 = csiB ++ [] ++ [0x48] from by simp [csiPlain]]
  exact
    fixes_csi_seq psBlind_counts [] 0x48 ParamBytes.nil (by decide) (by decide)
      counts_csiDispatch_cup

/-! ### The kept alternate screen, between the history and the main paint

On the main screen `screensAnsi` paints the alternate screen the session keeps before the main
one (`keptAnsi`). `?47h` stashes the main screen and shows the receiver's own kept one, the slate
erases it, the paint writes the session's over it, the park, the save and DECOM off write only
the cursor, the pen, origin mode, the slot and the character sets, and `?47l` shows the main
screen again, so the main paint's entry state is the one `scrollback_entry` left. -/

/-- **DECOM off after a park that turned it on**: the reset homes the cursor, clears REP's
character and writes nothing else; without the saved origin mode there is nothing to emit. -/
theorem originOffAnsi_frame (z : Vt) (sv : Saved) (hg : z.pstate = .ground) (hun : z.u8need = 0) :
    ∃ c l,
      z.feed (originOffAnsi sv) =
        { z with
          cursor := c, modes := if sv.origin then { z.modes with origin := false } else z.modes,
          last := l } := by
  unfold originOffAnsi
  cases hs : sv.origin
  · exact ⟨z.cursor, z.last, by simp only [Bool.false_eq_true, ↓reduceIte, feed_nil]⟩
  · simp only [↓reduceIte]
    rw [modeSet_feed_eq 6 false (by decide) (by decide) hg hun]
    simp only [Vt.setMode, Vt.moveTo, Bool.false_eq_true, ↓reduceIte, ← hg]
    exact ⟨_, _, rfl⟩

/-- `?47h` on the main screen shows the alternate screen as the receiver keeps it, with its slot and
how its rows end, and stashes the main one with its own. -/
theorem show47_feed {z : Vt} (halt : z.altGrid = none) (hg : z.pstate = .ground)
    (hun : z.u8need = 0) :
    z.feed (csiPriv 47 0x68) =
      { z with
        altGrid := some (z.grid, z.saved), grid := z.altKept, saved := z.altSaved, altKept := #[],
        altSaved := {}, stashEnds := z.ends, ends := z.keptEnds, keptEnds := #[], pstate := .ground,
        last := none } := by
  rw [show csiPriv 47 0x68 = modeSet 47 true from rfl,
    modeSet_feed_eq 47 true (by decide) (by decide) hg hun]
  show
    { z.toAlt with
        pstate := .ground, last := none } =
      _
  unfold Vt.toAlt
  rw [ite_eq_right
      (show ¬(z.altGrid.isSome = true) from by
        rw [halt]; simp)]

/-- `?47l` on the alternate screen shows the main screen as it was stashed, with its slot and how
its rows end, and keeps the alternate one with its own. -/
theorem hide47_feed {k : Vt} {g : Array Row} {s : Saved} (halt : k.altGrid = some (g, s))
    (hg : k.pstate = .ground) (hun : k.u8need = 0) :
    k.feed (modeSet 47 false) =
      { k with
        altGrid := none, grid := g, saved := s, altKept := k.grid, altSaved := k.saved,
        ends := k.stashEnds, keptEnds := k.ends, stashEnds := #[], pstate := .ground,
        last := none } := by
  have hto :
    k.toMain =
      { k with
        altGrid := none, grid := g, saved := s, altKept := k.grid, altSaved := k.saved,
        ends := k.stashEnds, keptEnds := k.ends, stashEnds := #[] } := by
    unfold Vt.toMain
    split
    · rename_i h
      rw [halt] at h
      exact absurd h (by simp)
    · rename_i g' s' h
      rw [halt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  rw [modeSet_feed_eq 47 false (by decide) (by decide) hg hun]
  show
    { k.toMain with
        pstate := .ground, last := none } =
      _
  rw [hto]

/-- **The kept screen's paint keeps the main paint's entry state, on the alternate screen.** Fed
`?47h`, `SGR 0`, the slate and the paint of the session's kept screen, a receiver in the state
`scrollback_entry` leaves shows the alternate screen holding that screen, whose rows
`Renderable v`'s `kept` sizes, in the paint modes with the whole screen as the region and ASCII
character sets, and keeps its history. -/
theorem kept_paint {z v : Vt} (hgood : Good z) (hren : Renderable z) (hcols : z.cols = v.cols)
    (hrows : z.rows = v.rows) (hg : z.pstate = .ground) (hun : z.u8need = 0) (hua : z.u8acc = 0)
    (hins : z.modes.insert = false) (hwrap : z.modes.wrap = true) (horg : z.modes.origin = false)
    (halt : z.altGrid = none) (hst : stick z = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩)
    (hpos : 0 < v.cols) (hkok : ∀ y', RowOk v.cols (v.altKept.getD y' (blankRow v.cols {})))
    (hksz : v.altKept.size = v.rows) :
    let A := z.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept)
    A.cols = v.cols ∧
      A.rows = v.rows ∧
      A.top = 0 ∧
      A.bot = A.rows - 1 ∧
      A.pstate = .ground ∧
      A.u8need = 0 ∧
      A.u8acc = 0 ∧
      A.modes.insert = false ∧
      A.modes.wrap = true ∧
      A.modes.origin = false ∧
      A.g0Line = false ∧
      A.g1Line = false ∧
      A.shiftOut = false ∧
      A.grid = v.altKept ∧ (∃ g s, A.altGrid = some (g, s)) ∧ A.sb.Like z.sb ∧ counts A = counts z := by
  intro A
  have ht : z.top = 0 := by rw [← stick_top, hst]
  have hb : z.bot = v.rows - 1 := by rw [← stick_bot, hst]
  have h0 : z.g0Line = false := by rw [← stick_g0, hst]
  have h1 : z.g1Line = false := by rw [← stick_g1, hst]
  have hso : z.shiftOut = false := by rw [← stick_so, hst]
  have e1 := show47_feed halt hg hun
  have g1 : Good (z.feed (csiPriv 47 0x68)) := Good.feed _ hgood
  have r1 : Renderable (z.feed (csiPriv 47 0x68)) := renderable_feed hren _
  generalize hz1 : z.feed (csiPriv 47 0x68) = z1 at e1 g1 r1
  have z1g : z1.pstate = .ground := by rw [e1]
  have z1n : z1.u8need = 0 := by
    rw [e1]; exact hun
  have z1a : z1.u8acc = 0 := by
    rw [e1]; exact hua
  have z1c : z1.cols = v.cols := by
    rw [e1]; exact hcols
  have z1r : z1.rows = v.rows := by
    rw [e1]; exact hrows
  have z1m : z1.modes = z.modes := by rw [e1]
  have z1sb : z1.sb = z.sb := by rw [e1]
  have z1cnt : counts z1 = counts z := by rw [e1]
  have z1st : stick z1 = { stick z with alt := true } := by
    subst e1; rfl
  have hF :=
    ((fixes_csiNum psBlind_sb 0 0x6D (by decide) (by decide) sb_csiDispatch_sgr).placed.append
        fixes_sb_cleanAnsi)
      z1 z1g z1n
  have hS := (SMap.append (smap_id_sgrNum 0) smap_id_cleanAnsi) z1 z1g
  have hM := (mmap_id_append mmap_id_sgr mmap_id_cleanAnsi) z1 z1g z1n
  have r2 := renderable_feed r1 (csiNum 0 0x6D ++ cleanAnsi)
  have d2 := dims_feed (csiNum 0 0x6D ++ cleanAnsi) g1
  have u2 : U8Ok (z1.feed (csiNum 0 0x6D ++ cleanAnsi)) := u8Ok_feed _ (fun _ => z1a)
  have hC :=
    ((fixes_csiNum psBlind_counts 0 0x6D (by decide) (by decide) counts_csiDispatch_sgr).append
        fixes_counts_cleanAnsi)
      z1 z1g z1n
  generalize hz2 : z1.feed (csiNum 0 0x6D ++ cleanAnsi) = z2 at hF hS hM r2 d2 u2 hC
  obtain ⟨z2g, z2n, z2sb⟩ := hF
  obtain ⟨-, -, z2cnt⟩ := hC
  have z2c : z2.cols = v.cols := by
    rw [← dims_fst z2, d2, dims_fst]; exact z1c
  have z2r : z2.rows = v.rows := by
    rw [← dims_snd z2, d2, dims_snd]; exact z1r
  have z2st : stick z2 = { stick z with alt := true } := by rw [hS.2, id_eq, z1st]
  have z2m : z2.modes = z.modes := by rw [hM.2.2, id_eq, z1m]
  have z2t : z2.top = 0 := by
    rw [← stick_top, z2st]; exact ht
  have z2b : z2.bot = v.rows - 1 := by
    rw [← stick_bot, z2st]; exact hb
  have z20 : z2.g0Line = false := by
    rw [← stick_g0, z2st]; exact h0
  have z21 : z2.g1Line = false := by
    rw [← stick_g1, z2st]; exact h1
  have z2rows : ∀ y', (z2.getRow y').size = v.cols := fun y' => by
    have hrow := (r2.main.2 y').size
    rw [show z2.getRow y' = z2.grid.getD y' (blankRow z2.cols z2.pen) from rfl]
    by_cases hy : y' < z2.grid.size
    · rw [getD_lt' z2.grid y' _ hy]
      rw [getD_lt' z2.grid y' _ hy, z2c] at hrow
      exact hrow
    · rw [Array.getD, dite_eq_right hy]
      show (blankRow z2.cols z2.pen).size = v.cols
      rw [show (blankRow z2.cols z2.pen).size = z2.cols from by simp [blankRow]]; exact z2c
  obtain ⟨hAgrid, hAg, hAn, hAa, hAins, hAwrap, hAsb, hAcnt⟩ :=
    gridAnsi_writes_rows (u := z2) (tg := v.altKept) (cols := v.cols) (rows := v.rows) z2c z2r hpos
      (by have := hgood.colsLe; omega) z2t z2b z2g z2n (u2 z2n)
      (by
        rw [z2m]; exact hins)
      (by
        rw [z2m]; exact hwrap)
      z20 z21 (by rw [r2.main.1, z2r]) z2rows hkok hksz
  have hAo : (z2.feed (gridAnsi v.altKept)).modes.origin = false :=
    (quiet_gridAnsi v.altKept z2 z2g
        (by
          rw [z2m]; exact horg)).2
  have hAst : stick (z2.feed (gridAnsi v.altKept)) = stick z2 :=
    (smap_id_gridAnsi v.altKept z2 z2g).2
  have dA := dims_feed (gridAnsi v.altKept) (Good.feed (csiNum 0 0x6D ++ cleanAnsi) g1)
  rw [hz2] at dA
  generalize hA : z2.feed (gridAnsi v.altKept) =
    A' at hAgrid hAg hAn hAa hAins hAwrap hAsb hAo hAcnt
  rw [hA] at hAst dA
  have hpeel : A = A' := by
    rw [← hA, ← hz2, ← hz1]
    show z.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept) = _
    simp only [feed_append]
  rw [hpeel]
  have Ar : A'.rows = v.rows := by
    rw [← dims_snd A', dA, dims_snd]; exact z2r
  have Asb : A'.sb.Like z.sb := hAsb.trans ((like_of_sbPlaced z2sb).trans (.of_eq z1sb))
  refine
    ⟨by
      rw [← dims_fst A', dA, dims_fst]; exact z2c, Ar, by rw [← stick_top, hAst, stick_top, z2t], by
      rw [← stick_bot, hAst, stick_bot, z2b, Ar], hAg, hAn, hAa, hAins, hAwrap, hAo, by
      rw [← stick_g0, hAst, stick_g0, z20], by rw [← stick_g1, hAst, stick_g1, z21], by
      rw [← stick_so, hAst, z2st]; exact hso, hAgrid, ?_, Asb, hAcnt.trans (z2cnt.trans z1cnt)⟩
  have hi : A'.altGrid.isSome = true := by rw [← stick_alt, hAst, z2st]
  obtain ⟨⟨g, s⟩, h⟩ := Option.isSome_iff_exists.mp hi
  exact ⟨g, s, h⟩

/-- **The kept alternate screen keeps the main paint's entry state.** Fed `keptAnsi v`, a receiver
in the state `scrollback_entry` leaves holds all sixteen of its conjuncts again and keeps its
history: after `kept_paint`, the DECSC slot's replay writes only the cursor, the pen, the slot
and the character sets (`slotAnsi_frame`), and `?47l` shows the main screen again. -/
theorem kept_entry {z v : Vt} (hgood : Good z) (hren : Renderable z) (hcols : z.cols = v.cols)
    (hrows : z.rows = v.rows) (hg : z.pstate = .ground) (hun : z.u8need = 0) (hua : z.u8acc = 0)
    (hins : z.modes.insert = false) (hwrap : z.modes.wrap = true) (horg : z.modes.origin = false)
    (halt : z.altGrid = none) (hst : stick z = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩)
    (hpos : 0 < v.cols) (hkok : ∀ y', RowOk v.cols (v.altKept.getD y' (blankRow v.cols {})))
    (hksz : v.altKept.size = v.rows) :
    let k := z.feed (keptAnsi v)
    k.cols = v.cols ∧
      k.rows = v.rows ∧
      k.top = 0 ∧
      k.bot = v.rows - 1 ∧
      k.pstate = .ground ∧
      k.u8need = 0 ∧
      k.u8acc = 0 ∧
      k.modes.insert = false ∧
      k.modes.wrap = true ∧
      k.modes.origin = false ∧
      k.g0Line = false ∧
      k.g1Line = false ∧
      k.grid.size = v.rows ∧
      (∀ y', (k.getRow y').size = v.cols) ∧
      k.altGrid = none ∧
      stick k = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩ ∧ k.sb.Like z.sb ∧
        counts k = counts z := by
  intro k
  obtain ⟨hkg, hks⟩ := smap_keptAnsi v z hg
  have hstk : stick k = ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩ := by
    show stick (z.feed (keptAnsi v)) = _
    rw [hks, hst]
    exact stScreens_canonical none v.altSaved v.rows
  have hko : k.modes.origin = false := (quiet_keptAnsi v z hg horg).2
  have hd : dims k = dims z := dims_feed _ hgood
  have hkc : k.cols = v.cols := by
    rw [← dims_fst k, hd, dims_fst]; exact hcols
  have hkr : k.rows = v.rows := by
    rw [← dims_snd k, hd, dims_snd]; exact hrows
  have hkren : Renderable k := renderable_feed hren _
  obtain ⟨Ac, -, At, Ab, Ag, An, Aa, Ains, Awrap, Aorg, A0, A1, -, Agrid, ⟨mg, ms, Aalt⟩, Asb,
      Acnt⟩ :=
    kept_paint hgood hren hcols hrows hg hun hua hins hwrap horg halt hst hpos hkok hksz
  have gA := Good.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept) hgood
  have rA :=
    renderable_feed hren (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept)
  have hsplit :
    k =
      ((z.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept)).feed
            (slotAnsi v.cols v.altKept v.altSaved (escSeq 0x37))).feed
        (modeSet 47 false) := by
    show z.feed (keptAnsi v) = _
    unfold keptAnsi
    simp only [feed_append]
  generalize hA : z.feed (csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept) =
    A at Ac At Ab Ag An Aa Ains Awrap Aorg A0 A1 Agrid Aalt Asb Acnt gA rA hsplit
  obtain ⟨sc, sp, ss, s0, s1, sso, sl, ses, sse, hsl⟩ :=
    slotAnsi_frame A v.altSaved gA rA A0 A1 Ains Awrap Aorg At Ab Ag An Aa
  have hslot :
    A.feed (slotAnsi v.cols v.altKept v.altSaved (escSeq 0x37)) =
      { A with
        cursor := sc, pen := sp, saved := ss, g0Line := s0, g1Line := s1, shiftOut := sso,
        last := sl, ends := ses, sb := { A.sb with ends := sse } } := by
    rw [← Ac, ← Agrid]; exact hsl
  rw [hslot] at hsplit
  generalize hR :
    ({ A with
        cursor := sc, pen := sp, saved := ss, g0Line := s0, g1Line := s1, shiftOut := sso,
        last := sl, ends := ses, sb := { A.sb with ends := sse } } :
      Vt) =
    R at hsplit
  have Rg : R.pstate = .ground := by
    rw [← hR]; exact Ag
  have Rn : R.u8need = 0 := by
    rw [← hR]; exact An
  have Ralt : R.altGrid = some (mg, ms) := by
    rw [← hR]; exact Aalt
  rw [hide47_feed Ralt Rg Rn] at hsplit
  have hkn : k.u8need = 0 := by
    rw [hsplit]; exact Rn
  have hkm : k.modes.insert = false ∧ k.modes.wrap = true := by
    rw [hsplit, ← hR]
    exact ⟨Ains, Awrap⟩
  refine
    ⟨hkc, hkr, by rw [← stick_top, hstk], by rw [← stick_bot, hstk], hkg, hkn,
      u8Ok_feed (keptAnsi v) (fun _ => hua) hkn, hkm.1, hkm.2, hko, by rw [← stick_g0, hstk], by
      rw [← stick_g1, hstk], by rw [hkren.main.1, hkr], fun y' => ?_, by rw [hsplit], hstk, ?_, ?_⟩
  · have hrow := (hkren.main.2 y').size
    rw [show k.getRow y' = k.grid.getD y' (blankRow k.cols k.pen) from rfl]
    by_cases hy : y' < k.grid.size
    · rw [getD_lt' k.grid y' _ hy]
      rw [getD_lt' k.grid y' _ hy, hkc] at hrow
      exact hrow
    · rw [Array.getD, dite_eq_right hy]
      show (blankRow k.cols k.pen).size = v.cols
      rw [show (blankRow k.cols k.pen).size = k.cols from by simp [blankRow]]; exact hkc
  · rw [hsplit, ← hR]
    exact (Ring.like_ends A.sb sse).trans Asb
  · rw [hsplit, ← hR]
    exact Acnt

/-- The post-paint receiver retains the prologue's geometry, region and ASCII
translation. The alt branch resets the same full-screen region at its switch. -/
theorem restore_paint_canonical (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0) :
    let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
    u.cols = v.cols ∧
      u.rows = v.rows ∧
      u.top = 0 ∧
      u.bot = v.rows - 1 ∧ u.g0Line = false ∧ u.g1Line = false ∧ u.modes.origin = false := by
  intro u
  obtain ⟨-, -, -, -, ep, -, -, -, -, eo, -, -, -, -, -, es⟩ :=
    paint_entry v w hgood hren hcols hrows hua hun
  have hs := (smap_screensAnsi v _ ep).2
  rw [es, stScreens_canonical] at hs
  have hsu : stick u = ⟨v.rows, 0, v.rows - 1, false, false, false, v.altGrid.isSome⟩ := by
    simpa only [u, feed_append] using hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← dims_fst, dims_feed _ hgood, dims_fst]; exact hcols
  · rw [← dims_snd, dims_feed _ hgood, dims_snd]; exact hrows
  · rw [← stick_top, hsu]
  · rw [← stick_bot, hsu]
  · rw [← stick_g0, hsu]
  · rw [← stick_g1, hsu]
  · dsimp only [u]
    rw [feed_append]
    exact (quiet_screensAnsi v _ ep eo).2

/-- Existing-cell replay replaces the metadata-only grid frame for the full
tail. All receiver facts are supplied by the original paint proof. -/
theorem restore_grid_of_paint (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (hps :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).pstate = .ground)
    (hn : (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).u8need = 0)
    (hgrid : (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).grid = v.grid)
    (hins :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).modes.insert =
        false)
    (hwrap :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).modes.wrap = true)
    (hland :
      outsideRegion v = true →
        Good v ∧ (w.feed (restoreBody v ++ cursorAnsi v)).altGrid.isSome = v.altGrid.isSome ∧
          (anchorFrom v (w.feed (restoreBody v ++ cursorAnsi v))).cur.y = (anchorSlot v).cur.y) :
    (w.feed (restore v)).grid = v.grid := by
  let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
  obtain ⟨uc, ur, ut, ub, u0, u1, uo⟩ := restore_paint_canonical v w hgood hren hcols hrows hua hun
  have ua : u.u8acc = 0 := u8Ok_feed _ (fun _ => hua) hn
  have hf :=
    pending_tail_frames v u (Good.feed _ hgood) (renderable_feed hren _) uc ur hgrid ut ub u0 u1
      hins hwrap uo hps hn ua
  let a := u.feed (savedAnsi v)
  let c :=
    a.feed
      (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++ penSgr v.pen ++
        cursorAnsi v)
  have hc :=
    ((((((keeps_regionAnsi v).append (keeps_tabsAnsi v)).append (keeps_titleAnsi v)).append
                  (keeps_modesAnsi v)).append
              (keeps_charsetAnsi v)).append
          (keeps_penSgr v.pen)).append
      (keeps_cursorAnsi v) a hf.1 hf.2.1
  have hl :
      outsideRegion v = true →
        Good v ∧ c.altGrid.isSome = v.altGrid.isSome ∧
          (anchorFrom v c).cur.y = (anchorSlot v).cur.y := by
    simpa only [restoreBody, u, a, c, feed_append] using hland
  have he : (c.feed (cursorPendingAnsi v)).grid = v.grid :=
    (hf.2.2.2.2.2.2.2 hl).1.trans (hc.2.2.trans (hf.2.2.1.trans hgrid))
  simpa only [restore_split, u, a, c, feed_append] using he

/-! ### The screens, painted into any client, for `restore_grid_any`

`screensAnsi` has two branches; on the main screen it is the history, the kept
alternate screen and `gridAnsi v.grid`, so `paint_entry`, `scrollback_entry`, `kept_entry`,
`gridAnsi_writes_grid` and `restore_grid_of_paint` close it, with where the tail lands
(`restore_lands`, in `Terminal.Proofs.Render.Shows`). `hua`/`hun` are the decoder
precondition — real here, and **not** hypotheses of `restore_grid_reachable`: the stream itself
discharges both, since `restore` opens with `ESC`, whose decoder step leaves nothing pending
(`feed_restore_aborted`, with `U8Ok` and `U8Ground` from reachability). -/

/-- **The screens, painted — main screen.** After the clear-and-paint prefix and
`screensAnsi`, any `Good`/`Renderable` receiver of the session's dimensions is ground and
quiesced, holds `v.grid` in the paint modes, and holds the rows of the ring the history stage
built where it put them, however rule A then ends the newest: the paint's last `CRLF` does not
scroll because `hvren.main.1` pins the row count. -/
theorem screens_paint_main (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (halt : v.altGrid = none) (hpos : 0 < v.cols) (hvren : Renderable v) :
    let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
    u.pstate = .ground ∧
      u.u8need = 0 ∧
      u.grid = v.grid ∧
      u.modes.insert = false ∧
      u.modes.wrap = true ∧
      u.sb.Like (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb ∧
        counts u =
          counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) := by
  intro u
  obtain ⟨e1, e2, -, -, e5, -, e7, -, -, -, -, -, -, -, -, est⟩ :=
    paint_entry v w hgood hren hcols hrows hua hun
  obtain ⟨f1, f2, -, -, f5, f6, f7, f8, f9, f10, -, -, -, -, f15, f16⟩ :=
    scrollback_entry (u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)) (v := v)
      (Good.feed _ hgood) (renderable_feed hren _) e1 e2 e5 e7 est
  obtain ⟨hksz, hkok⟩ := hvren.kept halt
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, -, k11, k12, k13, k14, -, -, ksb, kcnt⟩ :=
    kept_entry (z :=
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)) (v := v)
      (Good.feed _ (Good.feed _ hgood)) (renderable_feed (renderable_feed hren _) _) f1 f2 f5 f6 f7
      f8 f9 f10 f15 f16 hpos hkok hksz
  have hw :=
    gridAnsi_writes_grid k1 k2 hpos (by have := hgood.colsLe; omega) k3 k4 k5 k6 k7 k8 k9 k11 k12
      (by rw [k13]) k14 hvren.main.2 hvren.main.1
  have hpeel :
    u =
      (((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)).feed
            (keptAnsi v)).feed
        (gridAnsi v.grid) := by
    dsimp only [u]
    rw [show screensAnsi v = scrollbackAnsi v ++ (keptAnsi v ++ gridAnsi v.grid) from by
        unfold screensAnsi; rw [halt]]
    simp only [feed_append]
  rw [hpeel,
    show
      w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v) =
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)
      from by simp only [feed_append]]
  exact
    ⟨hw.2.1, hw.2.2.1, hw.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1.trans ksb,
      hw.2.2.2.2.2.2.2.trans kcnt⟩

/-! ### The alt screen — `restore_grid_any`'s other branch

On the alt screen `screensAnsi` paints main, parks the stashed cursor/pen, switches with
`?1049h`, then paints the alt grid. The switch is the useful part: `Vt.enterAlt` saves the parked
cursor in the main screen's slot, then shows the client's alternate screen and clears it to a blank
of the right shape, whatever the client kept there, and keeps the region, which the prologue made
whole, so the second paint's entry state is established by the switch rather than inherited from
the main paint — which makes this branch cleaner than the main one, not harder. What it needs is
the switch as a **state** equation, which the modes-only `modeSet_modes` did not give. -/

/-- **The alt switch establishes the second paint's entry state.** `enterAlt` clears the alternate
screen to a blank of the receiver's shape in the pen it holds, with no wrap pending, and keeps the
region, as the family keeps it across the switch, so a whole region stays whole; the second paint
homes the cursor itself. The `altGrid = none` hypothesis is what makes the switch fire, and the
prologue's `?1049l` is what supplies it. -/
theorem alt_switch_entry {u : Vt} (halt : u.altGrid = none) (hg : u.pstate = .ground)
    (hun : u.u8need = 0) (htop : u.top = 0) (hbot : u.bot = u.rows - 1) :
    let z := u.feed (csiPriv 1049 0x68)
    z.cols = u.cols ∧
      z.rows = u.rows ∧
      z.top = 0 ∧
      z.bot = u.rows - 1 ∧
      z.pstate = .ground ∧
      z.u8need = u.u8need ∧
      z.u8acc = u.u8acc ∧
      z.modes = u.modes ∧
      z.g0Line = u.g0Line ∧
      z.g1Line = u.g1Line ∧
      z.grid = Array.replicate u.rows (blankRow u.cols u.pen) ∧
      z.cursor.pending = false ∧ z.sb = u.sb ∧ counts z = counts u := by
  intro z
  have heq :
    z =
      { u.enterAlt with
        pstate := .ground, last := none } := by
    show u.feed (csiPriv 1049 0x68) = _
    rw [show csiPriv 1049 0x68 = modeSet 1049 true from rfl,
      modeSet_feed_eq 1049 true (by decide) (by decide) hg hun,
      show u.setMode true 1049 true = u.enterAlt from rfl]
  have hent :
    u.enterAlt =
      { u with
        altGrid := some (u.grid, u.cursorSaved),
        grid := Array.replicate u.rows (blankRow u.cols u.pen),
        cursor := { u.cursor with pending := false, armed := false }, saved := u.altSaved,
        altKept := #[], altSaved := {}, stashEnds := u.ends, ends := #[], keptEnds := #[] } := by
    unfold Vt.enterAlt Vt.cleared Vt.toAlt Vt.saveCursor
    dsimp only
    rw [ite_eq_right
        (show ¬(u.altGrid.isSome = true) from by
          rw [halt]; simp)]
  rw [heq, hent]
  exact ⟨rfl, rfl, htop, hbot, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Resetting both character sets to ASCII and shifting in writes only them and clears REP's
character. -/
theorem ascii_feed_eq {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F]) =
      { w with
        g0Line := false, g1Line := false, shiftOut := false, last := none } := by
  simp only [feed_append]
  rw [charset_feed_eq 0x28 0x42 (Or.inl rfl) (by decide) (by decide) hg hu]
  simp only [beq_self_eq_true, show ((0x42 : UInt8) == 0x30) = false from rfl, ↓reduceIte]
  rw [charset_feed_eq (w :=
      { w with
        g0Line := false, last := none })
      0x29 0x42 (Or.inr rfl) (by decide) (by decide) hg hu]
  simp only [show ((0x29 : UInt8) == 0x28) = false from rfl,
    show ((0x42 : UInt8) == 0x30) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact
    shift_feed_eq false (w :=
      { w with
        g0Line := false, g1Line := false, last := none })
      hg hu

/-- The pop of the keyboard flags after the switch changes nothing the switch leaves: `?1049h`
forgets REP's character already. -/
theorem switch_pop_feed {w : Vt} (hg : w.pstate = .ground) (hun : w.u8need = 0) :
    (w.feed (csiPriv 1049 0x68)).feed Keys.pop.bytes = w.feed (csiPriv 1049 0x68) := by
  rw [show csiPriv 1049 0x68 = modeSet 1049 true from rfl,
    modeSet_feed_eq 1049 true (by decide) (by decide) hg hun]
  exact Vt.Marked.feed_pop rfl ((un_setMode _ true 1049 true).trans hun)

/-- **The pop after the switch changes nothing**, with the stashed character sets around both:
the save feeds as the switch alone does. -/
theorem charsets_switch_pop (ms : Saved) {u : Vt} (hg : u.pstate = .ground) (hun : u.u8need = 0) :
    u.feed (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes)) =
      u.feed (charsetsAround ms (csiPriv 1049 0x68)) := by
  unfold charsetsAround
  split
  · obtain ⟨g0, g1, so, sv, l, hpre⟩ :=
      ((CsFrame.ite (c := ms.g0Line = true)
                (csFrame_escCharset 0x28 0x30 (Or.inl rfl) (by decide) (by decide))
                CsFrame.nil).append
            (CsFrame.ite (c := ms.g1Line = true)
              (csFrame_escCharset 0x29 0x30 (Or.inr rfl) (by decide) (by decide))
              CsFrame.nil)).append
        (CsFrame.ite (c := ms.shiftOut = true) csFrame_so CsFrame.nil) u hg hun
    generalize hR :
      { u with
        g0Line := g0, g1Line := g1, shiftOut := so, saved := sv, last := l } =
      R at hpre
    have hRg : R.pstate = .ground := hR ▸ hg
    have hRu : R.u8need = 0 := hR ▸ hun
    simp only [feed_append] at hpre
    simp only [List.append_assoc, feed_append]
    rw [hpre, switch_pop_feed hRg hRu]
  · rw [feed_append, switch_pop_feed hg hun]

/-- **The alt switch with the stashed character sets around it.** The designations before
`?1049h` reach only the stash, the pop of the keyboard flags after it changes nothing
(`charsets_switch_pop`), and the reset after them leaves both sets ASCII, so the second paint's
entry state is the one `alt_switch_entry` gives. -/
theorem alt_switch_charsets {u : Vt} (ms : Saved) (halt : u.altGrid = none)
    (hg : u.pstate = .ground) (hun : u.u8need = 0) (h0 : u.g0Line = false) (h1 : u.g1Line = false)
    (htop : u.top = 0) (hbot : u.bot = u.rows - 1) :
    let z := u.feed (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes))
    z.cols = u.cols ∧
      z.rows = u.rows ∧
      z.top = 0 ∧
      z.bot = u.rows - 1 ∧
      z.pstate = .ground ∧
      z.u8need = u.u8need ∧
      z.u8acc = u.u8acc ∧
      z.modes = u.modes ∧
      z.g0Line = false ∧
      z.g1Line = false ∧
        z.grid = Array.replicate u.rows (blankRow u.cols u.pen) ∧ z.sb = u.sb ∧ counts z = counts u := by
  intro z
  by_cases hc : (ms.g0Line || ms.g1Line || ms.shiftOut) = true
  · obtain ⟨g0, g1, so, sv, l, hpre⟩ :=
      ((CsFrame.ite (c := ms.g0Line = true)
                (csFrame_escCharset 0x28 0x30 (Or.inl rfl) (by decide) (by decide))
                CsFrame.nil).append
            (CsFrame.ite (c := ms.g1Line = true)
              (csFrame_escCharset 0x29 0x30 (Or.inr rfl) (by decide) (by decide))
              CsFrame.nil)).append
        (CsFrame.ite (c := ms.shiftOut = true) csFrame_so CsFrame.nil) u hg hun
    obtain ⟨qc, qr, qt, qb, qg, qn, qa, qm, -, -, qgrid, -, qsb, qcnt⟩ :=
      alt_switch_entry (u :=
        { u with
          g0Line := g0, g1Line := g1, shiftOut := so, saved := sv, last := l })
        halt hg hun htop hbot
    have hz :
      z =
        {
          Vt.feed
            { u with
              g0Line := g0, g1Line := g1, shiftOut := so, saved := sv, last := l }
            (csiPriv 1049 0x68) with
          g0Line := false, g1Line := false, shiftOut := false, last := none } := by
      show u.feed (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes)) = _
      rw [charsets_switch_pop ms hg hun]
      unfold charsetsAround
      rw [ite_eq_left hc,
        show
          ∀ a b c d e f g : Bytes,
            a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c) ++ (d ++ (e ++ f ++ g))
          from fun _ _ _ _ _ _ _ => by simp only [List.append_assoc],
        feed_append, hpre, feed_append, ascii_feed_eq qg (qn.trans hun)]
    rw [hz]
    exact ⟨qc, qr, qt, qb, qg, qn, qa, qm, rfl, rfl, qgrid, qsb, qcnt⟩
  · have hz : z = u.feed (csiPriv 1049 0x68) := by
      show u.feed (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes)) = _
      rw [charsets_switch_pop ms hg hun]
      unfold charsetsAround
      rw [ite_eq_right hc]
    obtain ⟨qc, qr, qt, qb, qg, qn, qa, qm, q0, q1, qgrid, -, qsb, qcnt⟩ :=
      alt_switch_entry halt hg hun htop hbot
    rw [hz]
    exact ⟨qc, qr, qt, qb, qg, qn, qa, qm, q0.trans h0, q1.trans h1, qgrid, qsb, qcnt⟩

/-- Every row of a freshly-blanked grid (what `enterAlt` installs) is `cols` cells long,
whatever the default the `getRow` lookup would fall back to. -/
theorem getRow_size_replicate {u : Vt} {n c : Nat} {p : Pen}
    (hg : u.grid = Array.replicate n (blankRow c p)) (hc : u.cols = c) (y' : Nat) :
    (u.getRow y').size = c := by
  show (u.grid.getD y' (blankRow u.cols u.pen)).size = c
  rw [hg]
  by_cases hy : y' < n
  · rw [show (Array.replicate n (blankRow c p)).getD y' (blankRow u.cols u.pen) = blankRow c p from
        by simp [Array.getD, Array.size_replicate, Array.getElem_replicate, hy]]
    simp [blankRow, Array.size_replicate]
  · rw [show
        (Array.replicate n (blankRow c p)).getD y' (blankRow u.cols u.pen) = blankRow u.cols u.pen
        from by simp [Array.getD, Array.size_replicate, hy]]
    simp only [blankRow, Array.size_replicate]; exact hc

/-- **The state the discarded main paint leaves.** Feed a receiver `z` in the prologue's
canonical entry state the main paint `gridAnsi mg`: the grid becomes `mg` and every field the
park and the second paint read is left intact — dimensions, region, no alt screen, the decoder
quiesced, the three paint modes and the ASCII charsets — and the history keeps its rows where
they are. -/
theorem alt_pre_park {z : Vt} {mg : Array Row} {cols rows : Nat} (hcols : z.cols = cols)
    (hrows : z.rows = rows) (htop : z.top = 0) (hbot : z.bot = rows - 1) (hg : z.pstate = .ground)
    (hun : z.u8need = 0) (hua : z.u8acc = 0) (hins : z.modes.insert = false)
    (hwrap : z.modes.wrap = true) (horg : z.modes.origin = false) (hg0 : z.g0Line = false)
    (hg1 : z.g1Line = false) (hgsz : z.grid.size = rows) (hrlens : ∀ y', (z.getRow y').size = cols)
    (halt : z.altGrid = none) (hgood : Good z) (hpos : 0 < cols)
    (hmok : ∀ y', RowOk cols (mg.getD y' (blankRow cols {}))) (hmsz : mg.size = rows) :
    let s := z.feed (gridAnsi mg)
    s.cols = cols ∧
      s.rows = rows ∧
      s.top = 0 ∧
      s.bot = rows - 1 ∧
      s.altGrid = none ∧
      s.pstate = .ground ∧
      s.u8need = 0 ∧
      s.u8acc = 0 ∧
      s.modes.insert = false ∧
      s.modes.wrap = true ∧
      s.modes.origin = false ∧
      s.g0Line = false ∧ s.g1Line = false ∧ s.grid = mg ∧ s.sb.Like z.sb ∧ counts s = counts z := by
  intro s
  obtain ⟨hAgrid, -, hAun, hAua, hAins, hAwrap, hAsb, hAcnt⟩ :=
    gridAnsi_writes_rows (u := z) (tg := mg) hcols hrows hpos (by have := hgood.colsLe; omega)
      htop hbot hg hun hua hins hwrap hg0 hg1 hgsz hrlens hmok hmsz
  have hAg : s.pstate = .ground := (quiet_gridAnsi mg z hg horg).1
  have hAorg : s.modes.origin = false := (quiet_gridAnsi mg z hg horg).2
  have hAstick : stick s = stick z := (smap_id_gridAnsi mg z hg).2
  have hAdims : dims s = dims z := dims_feed _ hgood
  refine ⟨?_, ?_, ?_, ?_, ?_, hAg, hAun, hAua, hAins, hAwrap, hAorg, ?_, ?_, hAgrid, hAsb, hAcnt⟩
  · rw [← dims_fst, hAdims, dims_fst, hcols]
  · rw [← dims_snd, hAdims, dims_snd, hrows]
  · rw [← stick_top, hAstick, stick_top, htop]
  · rw [← stick_bot, hAstick, stick_bot, hbot]
  · have hnone : s.altGrid.isSome = false := by
      rw [← stick_alt, hAstick, stick_alt, halt]; rfl
    exact
      Option.not_isSome_iff_eq_none.mp
        (by
          rw [hnone]; simp)
  · rw [← stick_g0, hAstick, stick_g0, hg0]
  · rw [← stick_g1, hAstick, stick_g1, hg1]

/-- **The screens, painted — alt screen.** `screensAnsi` paints the stashed main grid, parks
the stashed cursor, without its wait where its row ends joining (`unjoined`), pen and origin mode
(reprinting its margin cell), switches with `?1049h`
between the stashed character sets and ASCII, turns DECOM back off, then paints the visible
grid. `alt_pre_park` carries the entry state
across the discarded paint, `parkAnsi_frame` across the park, and `alt_switch_entry` hands the
second paint a blank grid of the receiver's shape. **The discarded paint's row count is
load-bearing for the ring**: a stashed grid taller than the receiver pushes before the switch
runs, so `hvren.alt`'s `mainGrid.size = v.rows` is needed. -/
theorem screens_paint_alt (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    {mainGrid : Array Row} {ms : Saved} (halt : v.altGrid = some (mainGrid, ms)) (hpos : 0 < v.cols)
    (hvren : Renderable v) :
    let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
    u.pstate = .ground ∧
      u.u8need = 0 ∧
      u.grid = v.grid ∧
      u.modes.insert = false ∧
      u.modes.wrap = true ∧
      u.sb.Like (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb ∧
        counts u =
          counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) := by
  intro u
  obtain ⟨e1, e2, -, -, e5, -, e7, -, -, -, -, -, -, -, -, est⟩ :=
    paint_entry v w hgood hren hcols hrows hua hun
  obtain ⟨hmsz, hmok⟩ := hvren.alt mainGrid ms halt
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, falt, -⟩ :=
    scrollback_entry (u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)) (v := v)
      (Good.feed _ hgood) (renderable_feed hren _) e1 e2 e5 e7 est
  have hgz :
    Good ((w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)) :=
    Good.feed _ (Good.feed _ hgood)
  obtain ⟨sc, sr, st, sbt, salt, sg, sn, sa, sins, swrap, sorg, s0, s1, sgrid, ssb, scnt⟩ :=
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
    s at sc sr st sbt salt sg sn sa sins swrap sorg s0 s1 sgrid ssb scnt hgs hrs
  obtain ⟨mu, hmu⟩ : ∃ mu, unjoined v.cols mainGrid ms = mu := ⟨_, rfl⟩
  have hmo : mu.origin = ms.origin := by
    rw [← hmu]; unfold unjoined; split <;> rfl
  have hmj :
      mu.cur.pending = true → endsJoining (mainGrid.getD mu.cur.y #[]) v.cols = false := by
    rw [← hmu]; exact unjoined_rearms v.cols mainGrid ms
  obtain ⟨pc, pp, pes, pse, hpk⟩ :=
    parkAnsi_frame s mu hgs hrs s0 s1 sins swrap st (by rw [sbt, sr])
      (by
        rw [sc, sgrid]; exact hmj)
      sg sn sa
  have hpark :
    s.feed (parkAnsi v.cols mainGrid mu) =
      { s with
        cursor := pc, pen := pp,
        modes := if ms.origin then { s.modes with origin := true } else s.modes, last := none,
        ends := pes, sb := { s.sb with ends := pse } } := by
    rw [← sc, ← sgrid, ← hmo]; exact hpk
  obtain ⟨hZcols, hZrows, hZtop, hZbot, hZg, hZun, hZua, hZmodes, hZg0, hZg1, hZgrid, hZsb, hZcnt⟩ :=
    alt_switch_charsets (u := s.feed (parkAnsi v.cols mainGrid mu)) ms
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
        rw [hpark]; exact st)
      (by
        rw [hpark]
        show s.bot = s.rows - 1
        rw [sbt, sr])
  generalize hz :
    (s.feed (parkAnsi v.cols mainGrid mu)).feed
      (charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes)) =
    z at hZcols hZrows hZtop hZbot hZg hZun hZua hZmodes hZg0 hZg1 hZgrid hZsb hZcnt
  obtain ⟨oc, ol, hoff⟩ :=
    originOffAnsi_frame z ms hZg
      (hZun.trans
        (by
          rw [hpark]; exact sn))
  have hpm :
    (s.feed (parkAnsi v.cols mainGrid mu)).modes =
      if ms.origin then { s.modes with origin := true } else s.modes := by
    rw [hpark]
  have zins : z.modes.insert = false := by
    rw [hZmodes, hpm]; split <;> exact sins
  have zwrap : z.modes.wrap = true := by
    rw [hZmodes, hpm]; split <;> exact swrap
  have hpc : (s.feed (parkAnsi v.cols mainGrid mu)).cols = v.cols := by
    rw [hpark]; exact sc
  have hpr : (s.feed (parkAnsi v.cols mainGrid mu)).rows = v.rows := by
    rw [hpark]; exact sr
  have hpa : (s.feed (parkAnsi v.cols mainGrid mu)).u8acc = 0 := by
    rw [hpark]; exact sa
  have hpn : (s.feed (parkAnsi v.cols mainGrid mu)).u8need = 0 := by
    rw [hpark]; exact sn
  have hpsb : (s.feed (parkAnsi v.cols mainGrid mu)).sb.Like s.sb := by
    rw [hpark]; exact Ring.like_ends s.sb pse
  have hpcnt : counts (s.feed (parkAnsi v.cols mainGrid mu)) = counts s := by rw [hpark]
  have hfin :=
    gridAnsi_writes_rows (u := z.feed (originOffAnsi ms)) (tg := v.grid) (cols := v.cols) (rows :=
      v.rows)
      (by
        rw [hoff]; exact hZcols.trans hpc)
      (by
        rw [hoff]; exact hZrows.trans hpr)
      hpos (by have := hgood.colsLe; omega)
      (by
        rw [hoff]; exact hZtop)
      (by
        rw [hoff]; exact hZbot.trans (by rw [hpr]))
      (by
        rw [hoff]; exact hZg)
      (by
        rw [hoff]; exact hZun.trans hpn)
      (by
        rw [hoff]; exact hZua.trans hpa)
      (by
        rw [hoff]; dsimp only; split <;> exact zins)
      (by
        rw [hoff]; dsimp only; split <;> exact zwrap)
      (by
        rw [hoff]; exact hZg0)
      (by
        rw [hoff]; exact hZg1)
      (by
        rw [hoff]; dsimp only; rw [hZgrid, Array.size_replicate]; exact hpr)
      (fun y' => by
        rw [hoff]
        exact (getRow_size_replicate hZgrid hZcols y').trans hpc)
      hvren.main.2 hvren.main.1
  have hpeel : u = ((z.feed (originOffAnsi ms)).feed (gridAnsi v.grid)) := by
    dsimp only [u]
    rw [show
        screensAnsi v =
          scrollbackAnsi v ++ gridAnsi mainGrid ++ parkAnsi v.cols mainGrid mu ++
            charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes) ++
            originOffAnsi ms ++
            gridAnsi v.grid
        from by
        unfold screensAnsi; rw [halt, ← hmu]; simp only [List.append_assoc],
      ← hz, ← hs]
    simp only [feed_append]
  rw [hpeel,
    show
      w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v) =
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed (scrollbackAnsi v)
      from by simp only [feed_append]]
  have hoffsb : (z.feed (originOffAnsi ms)).sb = z.sb := by rw [hoff]
  have hoffcnt : counts (z.feed (originOffAnsi ms)) = counts z := by rw [hoff]
  exact
    ⟨hfin.2.1, hfin.2.2.1, hfin.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1,
      hfin.2.2.2.2.2.2.1.trans ((Ring.Like.of_eq (hoffsb.trans hZsb)).trans (hpsb.trans ssb)),
      hfin.2.2.2.2.2.2.2.trans (hoffcnt.trans (hZcnt.trans (hpcnt.trans scnt)))⟩

/-- **The screens, painted**, on either screen; the paint's column bounds come from `Good w`
through `hcols`. -/
theorem screens_paint (v w : Vt) (hgood : Good w) (hren : Renderable w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0) (hvren : Renderable v) :
    let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
    u.pstate = .ground ∧
      u.u8need = 0 ∧
      u.grid = v.grid ∧
      u.modes.insert = false ∧
      u.modes.wrap = true ∧
      u.sb.Like (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb ∧
        counts u =
          counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) := by
  have hpos : 0 < v.cols := by
    rw [← hcols]; exact hgood.colsPos
  match halt : v.altGrid with
  | none => exact screens_paint_main v w hgood hren hcols hrows hua hun halt hpos hvren
  | some (mainGrid, ms) =>
    exact screens_paint_alt v w hgood hren hcols hrows hua hun halt hpos hvren

/-- **The grid, restored into any client, before the cursor's deferred wrap**: the body and the
cursor's position write the session's grid, on either screen. The screens are painted by
`screens_paint`, the DECSC slot's replay keeps the grid (`pending_tail_frames`), and the stages
after it write no cell (`Keeps`). -/
theorem restore_placed_grid_any (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (hvren : Renderable v) : (w.feed (restoreBody v ++ cursorAnsi v)).grid = v.grid := by
  obtain ⟨hps, hn, hgrid, hins, hwrap, -⟩ := screens_paint v w hgood hren hcols hrows hua hun hvren
  let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
  obtain ⟨uc, ur, ut, ub, u0, u1, uo⟩ := restore_paint_canonical v w hgood hren hcols hrows hua hun
  have ua : u.u8acc = 0 := u8Ok_feed _ (fun _ => hua) hn
  have hf :=
    pending_tail_frames v u (Good.feed _ hgood) (renderable_feed hren _) uc ur hgrid ut ub u0 u1
      hins hwrap uo hps hn ua
  have hc :=
    ((((((keeps_regionAnsi v).append (keeps_tabsAnsi v)).append (keeps_titleAnsi v)).append
                  (keeps_modesAnsi v)).append
              (keeps_charsetAnsi v)).append
          (keeps_penSgr v.pen)).append
      (keeps_cursorAnsi v) (u.feed (savedAnsi v)) hf.1 hf.2.1
  have he := hc.2.2.trans (hf.2.2.1.trans hgrid)
  simpa only [restoreBody, u, feed_append] using he

/-! ### The receiver's decoder is not a hypothesis — the stream's own first byte settles it

Reachability does **not** supply `u8need = 0`: `((Vt.init 80 24).feed [0xC3]).u8need = 1`.
`restore` begins with `ESC`, and a stray `ESC` ends a pending character as Unicode §3.9 has a
decoder end one, with a U+FFFD for the bytes read (`Vt.abortUtf8`), so the receiver may be
mid-character and the repaint, which paints every cell, still lands.

A pending character is read in ground (`U8Ground`, from reachability), so the `ESC` meets the
decoder before anything else; and `U8Ok` is still load-bearing: the abort zeroes the accumulator
only when a character was pending, so without `U8Ok` an idle decoder could keep a stale `u8acc`.
Both come free from reachability (`u8Ground_of_liveReachable`, `u8Ok_of_liveReachable`), which is
the difference between an assumption about a cooperative client and a fact about every client
there is. -/

theorem restore_cons (v : Vt) : restore v = 0x1B :: (restore v).tail := rfl

/-- **A `restore` replay reads the receiver as its first byte's decoder leaves it.** -/
theorem feed_restore_aborted (v w : Vt) (hw : U8Ground w) :
    w.feed (restore v) = (w.abortUtf8 0x1B).feed (restore v) := by
  rw [restore_cons v, feed_cons, feed_cons]
  rcases hw with h0 | hg
  · rw [abortUtf8_idle 0x1B h0]
  · rw [step_esc_eq hg]

/-- What the first byte of a `restore` replay leaves of the decoder: nothing pending. -/
theorem ua_abortUtf8_esc {w : Vt} (hok : U8Ok w) : (w.abortUtf8 0x1B).u8acc = 0 := by
  unfold Vt.abortUtf8
  split
  · exact (ua_print _ _).trans rfl
  · rename_i hne
    apply hok
    simp only [fits_of_lt w (show (0x1B : UInt8) < 0x80 by decide), Bool.not_false, Bool.and_true,
      decide_eq_true_eq] at hne
    omega

end Terminal.Render
