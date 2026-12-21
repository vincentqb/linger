module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.History

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The row painter

`PaintState` and `Matches` (the row induction's invariant), one step lemma per cell
shape, the mark loop, and the facts about `rowSlot`'s fold that `rowAnsi_writes_row`, in
`Terminal.Proofs.Render.Grid`, uses to assemble them. -/

namespace Terminal.Render

open Terminal.Vt

/-! ## `PaintState` and `Matches`, the row induction's invariant

The row induction runs over a named invariant, which is what makes the
exact claim affordable. `rowAnsi` already threads `(bytes, pen)`; what the invariant
adds is the cursor and the two things a receiver has that the emitter cannot see —
wrap-`pending`, which is load-bearing because no absolute cursor move can express it, and the
decoder triple.

Design constraints, each a way the obvious statement would be wrong:

* the parser component is a **triple** (`pstate`, `u8need`, `u8acc`), not a pair —
  `cellText_feed` needs the third, so every rung re-establishes it rather than assuming it once;
* the frontier `k` must be a **glyph-group boundary**. If `k` ever sat between a width-2
  base and its shadow, `halfPair (k-1)` would be true at that moment and the re-mend
  would blank the base the previous rung had just painted. Hence `frontier`;
* `Matches` asserts **nothing** about columns `≥ k`. That is what lets the theorem
  quantify over an arbitrary client: every unpainted column still holds the previous
  occupant's junk, half pairs included.
-/

/-- Where the painter believes the receiver is. -/
structure PaintState where
  x : Nat
  y : Nat
  pen : Pen
  pending : Bool

/-- `Matches w P g k` — the receiver agrees with row `g` on columns `< k`, its cursor and pen are
`P`, the wrap armed where it holds, its decoder is quiet, and the receiver-side context every rung
needs (autowrap on, IRM off, ASCII charsets, a full-length row) holds. The context travels inside
the invariant rather than beside it so that one step lemma re-establishes everything the next one
needs. -/
structure Matches (w : Vt) (P : PaintState) (g : Row) (k : Nat) : Prop where
  curX : w.cursor.x = P.x
  curY : w.cursor.y = P.y
  pend : w.cursor.pending = P.pending
  arm : w.cursor.armed = P.pending
  pen : w.pen = P.pen
  ground : w.pstate = .ground
  u8need : w.u8need = 0
  u8acc : w.u8acc = 0
  ins : w.modes.insert = false
  wrap : w.modes.wrap = true
  ascii0 : w.g0Line = false
  ascii1 : w.g1Line = false
  rowLen : (w.getRow P.y).size = w.cols
  inGrid : P.y < w.grid.size
  /-- `k` is a glyph-group boundary: it never splits a wide pair. -/
  frontier : k = 0 ∨ (g.at (k - 1)).width ≠ 2
  cells : ∀ j, j < k → w.getCell j P.y = g.at j

/-- **The repair sweep keeps the painted prefix.**

Separating this from "the writes missed the prefix" is what lets one lemma serve every
cell shape: the narrow rung has one write, the wide rung two, the mark rung one at a
lower column. Each rung shows its own writes are invisible below the frontier (one
`at_putCell_ne` per write) and then applies this.

The case analysis is on the *source* row's shape at each column — which the induction
knows, because the prefix already equals the source there — and `RowOk.pairs` is what
turns "width 0 at `j`" into "a whole pair at `j-1`", so `mend_keeps_wide` applies to the
pair rather than to half of it. It cannot be done per *row*: `mend_of_pairOk` needs the
whole row pair-consistent, and mid-paint it is not — every column above the frontier
still holds the previous occupant's junk, half pairs included. The window's position
does not matter: the repair keeps a whole pair or a narrow cell wherever it runs.

`hfront` rules out the one bad split. Without it `j = k-1` could be a width-2 base whose
shadow sits at `k`, unpainted, so the sweep would see a half pair and blank the base the
previous rung just painted. Verified load-bearing: replacing it with `True` collapses
exactly the width-2 case. -/
theorem mend_keeps_prefix {u : Vt} {g : Row} {y k : Nat} (hrow : RowOk u.cols g)
    (hcells : ∀ j, j < k → u.getCell j y = g.at j) (hfront : k = 0 ∨ (g.at (k - 1)).width ≠ 2)
    (hy : y < u.grid.size) {x0 : Nat} : ∀ j, j < k → (u.mendRow x0 y).getCell j y = g.at j := by
  intro j hj
  -- `getCell x y` *is* `(getRow y).at x`; ascribing once keeps every `rw` syntactic
  have hat : ∀ i, i < k → (u.getRow y).at i = g.at i := fun i hi => hcells i hi
  have hwj : (u.getRow y).at j = g.at j := hat j hj
  -- a stored width is 0, 1 or 2: `CellOk` ties a non-zero one to `charWidth`
  have hw3 : (g.at j).width = 0 ∨ (g.at j).width = 1 ∨ (g.at j).width = 2 := by
    by_cases hz : (g.at j).width = 0
    · exact Or.inl hz
    · have hle := glyphWidth_le (g.at j).base (g.at j).marks
      rw [(hrow.cells j).width hz] at hle
      omega
  rw [getCell_mendRow_same _ _ _ hy]
  rcases hw3 with hz | hz | hz
  · -- a shadow: `PairOk` puts its base at `j-1`, so the whole pair is in the prefix
    obtain ⟨hne0, hbase⟩ := (hrow.pairs j).2 hz
    have hj1eq : j - 1 + 1 = j := by omega
    have hj1 : j - 1 < k := by omega
    obtain ⟨-, h1⟩ :=
      mend_keeps_wide (x0 := x0) (u.getRow y) (j - 1)
        (by
          rw [hat (j - 1) hj1]; exact hbase)
        (by
          rw [hj1eq, hat j hj, hat (j - 1) hj1, ← hj1eq]
          exact (hrow.pairs (j - 1)).1 hbase)
    rw [hj1eq] at h1
    rw [h1]; exact hwj
  · rw [mend_keeps_narrow _ j (by rw [hwj, hz])]; exact hwj
  · -- a base: `hfront` is what puts its shadow inside the prefix too
    have hshIn : j + 1 < k := by
      rcases hfront with h | h
      · omega
      · rcases Nat.lt_or_ge (j + 1) k with hh | hh
        · exact hh
        · exact
            absurd
              (by
                rw [show k - 1 = j from by omega]; exact hz)
              h
    obtain ⟨h0, -⟩ :=
      mend_keeps_wide (x0 := x0) (u.getRow y) j (by rw [hwj, hz])
        (by
          rw [hat (j + 1) hshIn, hat j hj]; exact (hrow.pairs j).1 hz)
    rw [h0]; exact hwj

/-! ### Glyph widths and marks

A cell of two columns is a base of two columns or a base of one that VS16 (U+FE0F) among its
marks widens (`Ref.glyphWidth`), and a prefix of a cell's marks keeps it one a repaint reproduces
as long as the width it claims is the one those marks give its base. -/

/-- A glyph of one column has a base of one column. -/
theorem charWidth_of_glyphWidth_one {b : Char} {ms : List Char} (h : Ref.glyphWidth b ms = 1) :
    charWidth b = 1 := by
  unfold Ref.glyphWidth at h
  by_cases hv : Ref.width b = 1 ∧ '\uFE0F' ∈ ms
  · rw [ite_eq_left hv] at h
    exact absurd h (by decide)
  · rw [ite_eq_right hv] at h
    exact h

/-- A glyph that takes a column has a base that takes one. -/
theorem charWidth_ne_of_glyphWidth {b : Char} {ms : List Char} (h : Ref.glyphWidth b ms ≠ 0) :
    charWidth b ≠ 0 := by
  unfold Ref.glyphWidth at h
  by_cases hv : Ref.width b = 1 ∧ '\uFE0F' ∈ ms
  · show Ref.width b ≠ 0
    rw [hv.1]
    decide
  · rw [ite_eq_right hv] at h
    exact h

/-- A base not of one column is as wide as its glyph, whatever its marks. -/
theorem glyphWidth_of_ne_one {b : Char} {ms : List Char} (h : charWidth b ≠ 1) :
    Ref.glyphWidth b ms = charWidth b := by
  unfold Ref.glyphWidth
  exact ite_eq_right fun h' => h h'.1

/-- Marks without VS16 leave a glyph as wide as its base. -/
theorem glyphWidth_of_not_mem {b : Char} {ms : List Char} (h : '\uFE0F' ∉ ms) :
    Ref.glyphWidth b ms = charWidth b := by
  unfold Ref.glyphWidth
  exact ite_eq_right fun h' => h h'.2

/-- VS16 among the marks of a base of one column makes the glyph two columns wide. -/
theorem glyphWidth_of_mem {b : Char} {ms : List Char} (hb : charWidth b = 1) (h : '\uFE0F' ∈ ms) :
    Ref.glyphWidth b ms = 2 := by
  unfold Ref.glyphWidth
  exact ite_eq_left ⟨hb, h⟩

/-- A glyph of two columns has a base of two columns, or a base of one with VS16 among its marks. -/
theorem charWidth_of_glyphWidth_two {b : Char} {ms : List Char} (h : Ref.glyphWidth b ms = 2) :
    charWidth b = 2 ∨ (charWidth b = 1 ∧ '\uFE0F' ∈ ms) := by
  unfold Ref.glyphWidth at h
  by_cases hv : Ref.width b = 1 ∧ '\uFE0F' ∈ ms
  · exact Or.inr hv
  · rw [ite_eq_right hv] at h
    exact Or.inl h

/-- The marks a glyph keeps keep that property on any prefix. -/
theorem MarksOk.of_append {b : Char} {ms t : List Char} (h : MarksOk b (ms ++ t)) :
    MarksOk b ms := by
  cases ms with
  | nil => trivial
  | cons a l => exact ⟨h.1, h.2.1, fun m' hm' => h.2.2 m' (List.mem_append_left t hm')⟩

/-- The marks of a glyph whose base is no regional indicator are each of no width. -/
theorem MarksOk.width_zero {b : Char} (hb : Ref.regional b = false) :
    ∀ {ms : List Char}, MarksOk b ms → ∀ m ∈ ms, charWidth m = 0
  | [], _, _, hm => nomatch hm
  | _ :: _, h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · rcases h.2.1 with h0 | ⟨hr, -⟩
      · exact h0
      · exact absurd (hb.symm.trans hr) (by decide)
    · exact (h.2.2 m hm).1

/-- A cell with a prefix of the marks of a cell a repaint reproduces, claiming the width those
marks give its base, is one a repaint reproduces. -/
theorem cellOk_of_prefix {c : Cell} {ms : List Char} {n : Nat} (hc : CellOk c) (hp : ms <+: c.marks)
    (hn : n ≠ 0 → Ref.glyphWidth c.base ms = n) :
    CellOk
      { c with
        marks := ms, width := n } := by
  obtain ⟨t, ht⟩ := hp
  have hmk : MarksOk c.base (ms ++ t) := by
    rw [ht]; exact hc.marks
  have hlen : (ms ++ t).length ≤ 8 := by
    rw [ht]; exact hc.marksLe
  rw [List.length_append] at hlen
  exact
    ⟨hc.base, hn, by
      show ms.length ≤ 8; omega, MarksOk.of_append hmk⟩

/-- A prefix of the marks of a glyph as wide as its base leaves the glyph as wide. -/
theorem glyphWidth_prefix {c : Cell} {ms : List Char} (hc : CellOk c) (hp : ms <+: c.marks)
    (hb : charWidth c.base = c.width) (h0 : c.width ≠ 0) : Ref.glyphWidth c.base ms = c.width := by
  by_cases h1 : charWidth c.base = 1
  · have hv : '\uFE0F' ∉ c.marks := fun hv => by
      have hg := hc.width h0
      rw [glyphWidth_of_mem h1 hv] at hg
      omega
    rw [glyphWidth_of_not_mem fun h => hv (hp.subset h)]
    exact hb
  · rw [glyphWidth_of_ne_one h1]
    exact hb

/-- A list holding `a` is a prefix without `a`, then `a`, then the rest. -/
theorem split_first {a : Char} : ∀ {l : List Char}, a ∈ l → ∃ s t, l = s ++ a :: t ∧ a ∉ s
  | [], h => nomatch h
  | b :: l, h => by
    by_cases hb : b = a
    · exact
        ⟨[], l, by
          rw [hb]; rfl, fun h' => nomatch h'⟩
    · obtain ⟨s, t, hst, hns⟩ := split_first (List.mem_of_ne_of_mem (Ne.symm hb) h)
      refine
        ⟨b :: s, t, by
          rw [hst]; rfl, fun h' => ?_⟩
      rcases List.mem_cons.1 h' with e | e
      · exact hb e.symm
      · exact hns e

/-! ### The step lemmas

One per cell shape. Each takes `Matches … k` and returns `Matches … (k+1)` (or `(k+2)`
for a pair), so the row walk is a fold rather than a case analysis, and each
re-establishes every field of the invariant the next rung reads.

`hfit : k + 1 < w.cols` is the *interior* case. The final column is deliberately a
separate rung: there the advance clamps and arms wrap-pending, which is the state no
absolute cursor move can express. -/

/-- **One narrow cell with no marks.** The write is the same in the interior and at the
right margin; only the advance differs, and `hadv` says which one ran: in the interior the
cursor moves one column right, at the margin it clamps and arms wrap-pending, which the
following `carriageReturn` discards. -/
theorem step_narrow_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hwid : (g.at k).width = 1)
    (hmk : (g.at k).marks = []) (hpen : (g.at k).pen = P.pen) (hy : P'.y = P.y)
    (hp : P'.pen = P.pen)
    (hadv :
      (k + 1 < w.cols ∧ P'.x = k + 1 ∧ P'.pending = false) ∨
        (k < w.cols ∧ w.cols ≤ k + 1 ∧ P'.x = k ∧ P'.pending = true)) :
    Matches (w.feed (cellText (g.at k))) P' g (k + 1) := by
  have hk : k < w.cols := by rcases hadv with h | h <;> omega
  have hem : Emittable (g.at k).base := (hrow.cells k).base
  have hpc : w.printChar (g.at k).base = (g.at k).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hem
  have hcw : charWidth (g.at k).base = 1 := by
    have h :=
      (hrow.cells k).width
        (by
          rw [hwid]; omega)
    rw [hmk, glyphWidth_nil, hwid] at h
    exact h
  have harm : w.cursor.armed = false := by rw [hm.arm, hpend]
  -- the bytes of one cell are one `print`
  have hfeed : w.feed (cellText (g.at k)) = w.print (g.at k).base := by
    rw [cellText_feed_of_width (g.at k) (by omega) hm.ground hm.u8need hm.u8acc, hmk,
      safeChar_of_emittable hem]
    rfl
  -- …and one `print` is one write plus an advance
  have hx : w.cursor.x = k := by rw [hm.curX, hPx]
  have hwrite := print_narrow_eq hpc hcw hm.ins harm
  have hcur :
    (w.print (g.at k).base).cursor.x = P'.x ∧
      (w.print (g.at k).base).cursor.y = w.cursor.y ∧
      (w.print (g.at k).base).cursor.pending = P'.pending ∧
      (w.print (g.at k).base).cursor.armed = P'.pending := by
    rcases hadv with ⟨hfit, hx', hp'⟩ | ⟨-, hmar, hx', hp'⟩
    · rw [cursor_print_narrow_fits hpc hcw hm.ins harm
          (by
            rw [hx]; exact hfit)]
      exact
        ⟨by
          show w.cursor.x + 1 = P'.x; rw [hx', hx], rfl, hp'.symm, hp'.symm⟩
    · rw [cursor_print_narrow_margin hpc hcw hm.ins harm
          (by
            rw [hx]; exact hmar)]
      exact
        ⟨by
          show w.cols - 1 = P'.x; omega, rfl, hp'.symm, hm.wrap.trans hp'.symm⟩
  have hgs : w.cursor.y < w.clearPending.grid.size := by
    show w.cursor.y < w.grid.size
    rw [hm.curY]; exact hm.inGrid
  have hrl : w.cursor.x < (w.clearPending.getRow w.cursor.y).size := by
    show w.cursor.x < (w.getRow w.cursor.y).size
    rw [hm.curY, hm.rowLen, hx]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfeed]; exact hcur.1
  · rw [hfeed, hcur.2.1, hy]; exact hm.curY
  · rw [hfeed]; exact hcur.2.2.1
  · rw [hfeed]; exact hcur.2.2.2
  · rw [hfeed, pen_print, hp]; exact hm.pen
  · rw [hfeed, Terminal.Vt.ps_print]; exact hm.ground
  · rw [hfeed, Terminal.Vt.un_print]; exact hm.u8need
  · rw [hfeed, ua_print]; exact hm.u8acc
  · rw [hfeed, ins_print]; exact hm.ins
  · rw [hfeed, wrap_print]; exact hm.wrap
  · rw [hfeed, g0_print]; exact hm.ascii0
  · rw [hfeed, g1_print]; exact hm.ascii1
  · -- the painted row is still `cols` long: a write and a sweep resize nothing
    rw [hy]
    show ((w.feed (cellText (g.at k))).getRow P.y).size = (w.feed (cellText (g.at k))).cols
    rw [hfeed, cols_print, hwrite, getRow_last, getRow_unpadAbove]
    obtain ⟨-, -, hrw⟩ :=
      write_shape w.clearPending w.cursor.x w.cursor.y
        { base := (g.at k).base, marks := [], width := 1, pen := w.pen } 1 hgs
    rw [hrw P.y]
    show (w.getRow P.y).size = w.cols
    exact hm.rowLen
  · rw [hy]
    show P.y < (w.feed (cellText (g.at k))).grid.size
    rw [hfeed, hwrite, grid_last, grid_unpadAbove]
    obtain ⟨-, hgz, -⟩ :=
      write_shape w.clearPending w.cursor.x w.cursor.y
        { base := (g.at k).base, marks := [], width := 1, pen := w.pen } 1 hgs
    rw [hgz]
    show P.y < w.grid.size
    exact hm.inGrid
  · exact
      Or.inr
        (by
          rw [show k + 1 - 1 = k from by omega, hwid]; decide)
  · -- the cells: the prefix by `mend_keeps_prefix`, column `k` by the write itself
    intro j hj
    rw [hy]
    show (w.feed (cellText (g.at k))).getCell j P.y = g.at j
    rw [hfeed, hwrite, getCell_last, getCell_unpadAbove, getCell_printAdvance,
      show P.y = w.cursor.y from hm.curY.symm]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have hcellsW :
        ∀ i,
          i < k →
            (w.clearPending.putCell w.cursor.x w.cursor.y
                    { base := (g.at k).base, marks := [], width := 1, pen := w.pen }).getCell
                i w.cursor.y =
              g.at i := by
        intro i hi
        show
          ((w.clearPending.putCell w.cursor.x w.cursor.y
                      { base := (g.at k).base, marks := [], width := 1, pen := w.pen }).getRow
                  w.cursor.y).at
              i =
            g.at i
        rw [at_putCell_ne _ _ _ _ i (by omega) hgs]
        show w.getCell i w.cursor.y = g.at i
        rw [hm.curY]
        exact hm.cells i hi
      have hgsW :
        w.cursor.y <
          (w.clearPending.putCell w.cursor.x w.cursor.y
              { base := (g.at k).base, marks := [], width := 1, pen := w.pen }).grid.size := by
        rw [grid_size_putCell]; exact hgs
      exact
        mend_keeps_prefix (u :=
          w.clearPending.putCell w.cursor.x w.cursor.y
            { base := (g.at k).base, marks := [], width := 1, pen := w.pen })
          hrow hcellsW hm.frontier hgsW j hjk
    · have hje : j = k := by omega
      subst hje
      -- the write's index is the receiver's cursor; `hx` is what identifies it with `j`
      rw [hx] at hrl ⊢
      rw [getCell_write_mendRow_narrow _ _ _ _ rfl hgs hrl]
      exact Cell.ext rfl hmk.symm hwid.symm (hm.pen.trans hpen.symm)

/-- **One narrow cell with no marks, in the interior of a row.** The first rung. -/
theorem step_narrow {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 1) (hmk : (g.at k).marks = []) (hpen : (g.at k).pen = P.pen) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := k + 1, pending := false }
      g (k + 1) := step_narrow_gen hrow hm hPx hpend hwid hmk hpen rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)

/-- **One narrow cell at the right margin.** `x` does not move (it is already `cols - 1`);
what changes is `pending`, which is why the row-exit shape is `x = cols - 1` and not a claim
about `pending`. -/
theorem step_narrow_margin {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hk : k < w.cols)
    (hmar : w.cols ≤ k + 1) (hwid : (g.at k).width = 1) (hmk : (g.at k).marks = [])
    (hpen : (g.at k).pen = P.pen) :
    Matches (w.feed (cellText (g.at k))) { P with pending := true } g (k + 1) :=
  step_narrow_gen hrow hm hPx hpend hwid hmk hpen rfl rfl (Or.inr ⟨hk, hmar, hPx, rfl⟩)

/-- **A wide glyph and its shadow — one rung, `k` to `k+2`.**

The pair is consumed together, and that is a correctness requirement rather than a
convenience: if the frontier ever sat between a base and its shadow, `halfPair (k-1)`
would be true at that moment and the repair sweep would blank the base the rung had just
painted. The shadow's own slot in `rowAnsi`'s fold emits nothing, so there is no second
rung to give it. -/
theorem step_wide_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hmk : (g.at k).marks = []) (hpen : (g.at k).pen = P.pen)
    (hy : P'.y = P.y) (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true))
    (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k))) P' g (k + 2) := by
  have hem : Emittable (g.at k).base := (hrow.cells k).base
  have hpc : w.printChar (g.at k).base = (g.at k).base :=
    printChar_id_of_ascii hm.ascii0 hm.ascii1 hem
  have hcw : charWidth (g.at k).base = 2 := by
    have h :=
      (hrow.cells k).width
        (by
          rw [hwid]; omega)
    rw [hmk, glyphWidth_nil, hwid] at h
    exact h
  have harm : w.cursor.armed = false := by rw [hm.arm, hpend]
  have hsh : g.at (k + 1) = Cell.shadow (g.at k) := (hrow.pairs k).1 hwid
  have hfeed : w.feed (cellText (g.at k)) = w.print (g.at k).base := by
    rw [cellText_feed_of_width (g.at k) (by omega) hm.ground hm.u8need hm.u8acc, hmk,
      safeChar_of_emittable hem]
    rfl
  have hx : w.cursor.x = k := by rw [hm.curX, hPx]
  have hfitc : w.cursor.x + 1 < w.cols := by
    rw [hx]; exact hfit
  have hwrite := print_wide_eq hpc hcw hm.ins harm hfitc hj
  have hcur :
    (w.print (g.at k).base).cursor.x = P'.x ∧
      (w.print (g.at k).base).cursor.y = w.cursor.y ∧
      (w.print (g.at k).base).cursor.pending = P'.pending ∧
      (w.print (g.at k).base).cursor.armed = P'.pending := by
    rcases hadv with ⟨hfit2, hx', hp'⟩ | ⟨hmar, hx', hp'⟩
    · rw [cursor_print_wide_fits hpc hcw hm.ins harm hfitc
          (by
            rw [hx]; exact hfit2)
          hj]
      exact
        ⟨by
          show w.cursor.x + 2 = P'.x; rw [hx', hx], rfl, hp'.symm, hp'.symm⟩
    · rw [cursor_print_wide_margin hpc hcw hm.ins harm hfitc
          (by
            rw [hx]; exact hmar)
          hj]
      exact ⟨hx'.symm, rfl, hp'.symm, hm.wrap.trans hp'.symm⟩
  have hgs : w.cursor.y < w.clearPending.grid.size := by
    show w.cursor.y < w.grid.size
    rw [hm.curY]; exact hm.inGrid
  have hrl : w.cursor.x + 1 < (w.clearPending.getRow w.cursor.y).size := by
    show w.cursor.x + 1 < (w.getRow w.cursor.y).size
    rw [hm.curY, hm.rowLen, hx]; omega
  have hpenW :
    ({ base := (g.at k).base, marks := [], width := 2, pen := w.pen } : Cell).pen = (g.at k).pen :=
    hm.pen.trans hpen.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfeed]; exact hcur.1
  · rw [hfeed, hcur.2.1, hy]; exact hm.curY
  · rw [hfeed]; exact hcur.2.2.1
  · rw [hfeed]; exact hcur.2.2.2
  · rw [hfeed, pen_print, hp]; exact hm.pen
  · rw [hfeed, Terminal.Vt.ps_print]; exact hm.ground
  · rw [hfeed, Terminal.Vt.un_print]; exact hm.u8need
  · rw [hfeed, ua_print]; exact hm.u8acc
  · rw [hfeed, ins_print]; exact hm.ins
  · rw [hfeed, wrap_print]; exact hm.wrap
  · rw [hfeed, g0_print]; exact hm.ascii0
  · rw [hfeed, g1_print]; exact hm.ascii1
  · rw [hy]
    show ((w.feed (cellText (g.at k))).getRow P.y).size = (w.feed (cellText (g.at k))).cols
    rw [hfeed, cols_print, hwrite, getRow_last, getRow_unpadAbove]
    obtain ⟨-, -, hrw⟩ :=
      write_shape2 w.clearPending w.cursor.x w.cursor.y
        { base := (g.at k).base, marks := [], width := 2, pen := w.pen }
        (Cell.shadow { base := (g.at k).base, marks := [], width := 2, pen := w.pen }) 2 hgs
    rw [hrw P.y]
    show (w.getRow P.y).size = w.cols
    exact hm.rowLen
  · rw [hy]
    show P.y < (w.feed (cellText (g.at k))).grid.size
    rw [hfeed, hwrite, grid_last, grid_unpadAbove]
    obtain ⟨-, hgz, -⟩ :=
      write_shape2 w.clearPending w.cursor.x w.cursor.y
        { base := (g.at k).base, marks := [], width := 2, pen := w.pen }
        (Cell.shadow { base := (g.at k).base, marks := [], width := 2, pen := w.pen }) 2 hgs
    rw [hgz]
    show P.y < w.grid.size
    exact hm.inGrid
  · -- the frontier moves past the shadow, whose width is 0
    refine Or.inr ?_
    rw [show k + 2 - 1 = k + 1 from by omega, hsh]
    show (0 : Nat) ≠ 2
    decide
  · intro j hj
    rw [hy]
    show (w.feed (cellText (g.at k))).getCell j P.y = g.at j
    rw [hfeed, hwrite, getCell_last, getCell_unpadAbove, getCell_printAdvance,
      show P.y = w.cursor.y from hm.curY.symm]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · -- the prefix: both writes are above it, then the sweep keeps it
      have hcellsW :
        ∀ i,
          i < k →
            ((w.clearPending.putCell w.cursor.x w.cursor.y
                        { base := (g.at k).base, marks := [], width := 2, pen := w.pen }).putCell
                    (w.cursor.x + 1) w.cursor.y
                    (Cell.shadow
                      { base := (g.at k).base, marks := [], width := 2, pen := w.pen })).getCell
                i w.cursor.y =
              g.at i := by
        intro i hi
        show
          (((w.clearPending.putCell w.cursor.x w.cursor.y
                          { base := (g.at k).base, marks := [], width := 2, pen := w.pen }).putCell
                      (w.cursor.x + 1) w.cursor.y
                      (Cell.shadow
                        { base := (g.at k).base, marks := [], width := 2, pen := w.pen })).getRow
                  w.cursor.y).at
              i =
            g.at i
        rw [at_putCell_ne _ _ _ _ i (by omega)
            (by
              rw [grid_size_putCell]; exact hgs),
          at_putCell_ne _ _ _ _ i (by omega) hgs]
        show w.getCell i w.cursor.y = g.at i
        rw [hm.curY]
        exact hm.cells i hi
      have hgsW :
        w.cursor.y <
          ((w.clearPending.putCell w.cursor.x w.cursor.y
                  { base := (g.at k).base, marks := [], width := 2, pen := w.pen }).putCell
              (w.cursor.x + 1) w.cursor.y
              (Cell.shadow
                { base := (g.at k).base, marks := [], width := 2, pen := w.pen })).grid.size := by
        rw [grid_size_putCell, grid_size_putCell]; exact hgs
      exact
        mend_keeps_prefix (u :=
          (w.clearPending.putCell w.cursor.x w.cursor.y
                { base := (g.at k).base, marks := [], width := 2, pen := w.pen }).putCell
            (w.cursor.x + 1) w.cursor.y
            (Cell.shadow { base := (g.at k).base, marks := [], width := 2, pen := w.pen }))
          hrow hcellsW hm.frontier hgsW j hjk
    · -- the pair itself
      rw [hx] at hrl ⊢
      obtain ⟨h0, h1⟩ :=
        getCell_write_mendRow_wide w.clearPending k w.cursor.y
          { base := (g.at k).base, marks := [], width := 2, pen := w.pen } rfl hgs hrl
      rcases Nat.lt_or_ge j (k + 1) with hj1 | hj1
      · have hjk0 : j = k := by omega
        subst hjk0
        rw [h0]
        exact Cell.ext rfl hmk.symm hwid.symm (hm.pen.trans hpen.symm)
      · have hjk1 : j = k + 1 := by omega
        subst hjk1
        rw [h1]
        exact (shadow_congr hpenW).trans hsh.symm

/-- **A wide glyph and its shadow — one rung, `k` to `k+2`**, in the interior. -/
theorem step_wide {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hfit2 : k + 2 < w.cols) (hwid : (g.at k).width = 2) (hmk : (g.at k).marks = [])
    (hpen : (g.at k).pen = P.pen) (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := k + 2, pending := false }
      g (k + 2) :=
  step_wide_gen hrow hm hPx hpend hfit hwid hmk hpen rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩) hj

/-- **A pen change.** `rowAnsi` emits `penSgr c.pen` before a cell whose pen differs from
the one it is carrying, and that is the whole of the SGR handling: the glyph bytes carry no
colour, so the cell the receiver *stores* takes the receiver's current pen
(`Vt.printPut`). This rung is what makes the cell rungs' `hpen` hypothesis discharegable,
and it is where the invariant's `pen` field earns its keep. -/
theorem step_pen {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hm : Matches w P g k) (p : Pen) :
    Matches (w.feed (penSgr p)) { P with pen := p } g k := by
  have heq :
    w.feed (penSgr p) =
      { w with
        pen := p, last := none } :=
    penSgr_feed p hm.ground hm.u8need
  -- the pen is in `getRow`'s *default* row, so a cell read only survives because the
  -- invariant says the row index is in the grid
  have hcell :
    ∀ j,
      (Vt.getCell
            { w with
              pen := p, last := none })
          j P.y =
        w.getCell j P.y := by
    intro j
    show
      (((({ w with
                    pen := p, last := none } :
                  Vt)).grid.getD
              P.y
              (blankRow
                ({ w with
                      pen := p, last := none } :
                    Vt).cols
                p)).getD
          j default) =
        ((w.grid.getD P.y (blankRow w.cols w.pen)).getD j default)
    rw [getD_of_lt w.grid P.y (blankRow w.cols p) (blankRow w.cols w.pen) hm.inGrid]
  have hrow :
    ((Vt.getRow
          { w with
            pen := p, last := none })
        P.y) =
      w.getRow P.y := by
    show
      ((({ w with
                pen := p, last := none } :
              Vt)).grid.getD
          P.y
          (blankRow
            ({ w with
                  pen := p, last := none } :
                Vt).cols
            p)) =
        w.grid.getD P.y (blankRow w.cols w.pen)
    rw [getD_of_lt w.grid P.y (blankRow w.cols p) (blankRow w.cols w.pen) hm.inGrid]
  rw [heq]
  exact
    ⟨hm.curX, hm.curY, hm.pend, hm.arm, rfl, hm.ground, hm.u8need, hm.u8acc, hm.ins, hm.wrap,
      hm.ascii0, hm.ascii1, hrow ▸ hm.rowLen, hm.inGrid, hm.frontier, fun j hj =>
      (hcell j).trans (hm.cells j hj)⟩

/-! ### The mark loop

A cell's marks are printed one at a time *after* its base glyph, and each one lands on
a cell the previous rung already painted. So the loop does not move the frontier — it
refines what sits below it, and the honest way to say that is to move the **source
row**: after `n` marks the receiver agrees with `withMarks g k (ms.take n)`, and after
all of them with `g` itself. Reusing `Matches` this way is what keeps the sixteen-field
bookkeeping out of the loop; a bespoke mid-cell invariant would have restated it. -/

/-- The source row with column `k`'s marks replaced. -/
def withMarks (g : Row) (k : Nat) (ms : List Char) : Row :=
  g.setIfInBounds k { g.at k with marks := ms }

theorem size_withMarks (g : Row) (k : Nat) (ms : List Char) : (withMarks g k ms).size = g.size := by
  simp [withMarks]

/-- Out of range it is the identity, which is why no lemma here needs a column bound
except the one that reads column `k` back. -/
theorem withMarks_of_ge (g : Row) (k : Nat) (ms : List Char) (h : g.size ≤ k) :
    withMarks g k ms = g := by simp [withMarks, Array.setIfInBounds, Nat.not_lt.mpr h]

theorem at_withMarks_self (g : Row) (k : Nat) (ms : List Char) (hk : k < g.size) :
    (withMarks g k ms).at k = { g.at k with marks := ms } := by
  unfold withMarks Row.at
  exact getD_set_self g k _ default hk

theorem at_withMarks_ne (g : Row) (k : Nat) (ms : List Char) (j : Nat) (h : j ≠ k) :
    (withMarks g k ms).at j = g.at j := by
  unfold withMarks Row.at
  exact getD_set_ne g k j _ default h

/-- **`withMarks` rewrites nothing but a mark list.** Every column keeps its base, its
width and its pen — which is what makes the truncated row still pair-consistent, and
`Cell.shadow` (a blank carrying the base's pen) unchanged. -/
theorem withMarks_keeps (g : Row) (k : Nat) (ms : List Char) (x : Nat) :
    ((withMarks g k ms).at x).base = (g.at x).base ∧
      ((withMarks g k ms).at x).width = (g.at x).width ∧
      ((withMarks g k ms).at x).pen = (g.at x).pen := by
  by_cases hx : x = k
  · subst hx
    by_cases hk : x < g.size
    · rw [at_withMarks_self g x ms hk]
      exact ⟨rfl, rfl, rfl⟩
    · rw [withMarks_of_ge g x ms (by omega)]
      exact ⟨rfl, rfl, rfl⟩
  · rw [at_withMarks_ne g k ms x hx]
    exact ⟨rfl, rfl, rfl⟩

/-- The truncated row is still one a repaint can reproduce, when the cell at `k` with the marks
`ms` is (`hc`).

`hwid` is what the pair clause needs: column
`k` is a glyph — never a shadow — so it is not the second half of anything, and the
only column whose *content* the pair rule constrains is a shadow. Its own shadow (if
it has one) is untouched and still canonical, because `Cell.shadow` reads the pen and
nothing else. -/
theorem rowOk_withMarks {cols : Nat} {g : Row} {k : Nat} {ms : List Char} (hrow : RowOk cols g)
    (hwid : (g.at k).width ≠ 0) (hc : CellOk { g.at k with marks := ms }) :
    RowOk cols (withMarks g k ms) := by
  refine
    ⟨by
      rw [size_withMarks]; exact hrow.size, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = k
    · subst hx
      by_cases hk : x < g.size
      · rw [at_withMarks_self g x ms hk]
        exact hc
      · rw [withMarks_of_ge g x ms (by omega)]
        exact hrow.cells x
    · rw [at_withMarks_ne g k ms x hx]
      exact hrow.cells x
  · obtain ⟨-, hw, hp⟩ := withMarks_keeps g k ms x
    refine ⟨fun h2 => ?_, fun h0 => ?_⟩
    · have h2' : (g.at x).width = 2 := by
        rw [← hw]; exact h2
      have hsh : g.at (x + 1) = Cell.shadow (g.at x) := (hrow.pairs x).1 h2'
      -- column `k` is a glyph, so it is not this pair's shadow — hence untouched
      have hne : x + 1 ≠ k := by
        intro hc
        rw [← hc, hsh] at hwid
        exact hwid rfl
      rw [at_withMarks_ne g k ms (x + 1) hne, hsh]
      exact (shadow_congr hp).symm
    · have h0' : (g.at x).width = 0 := by
        rw [← hw]; exact h0
      obtain ⟨hne0, hpr⟩ := (hrow.pairs x).2 h0'
      exact
        ⟨hne0, by
          rw [(withMarks_keeps g k ms (x - 1)).2.1]; exact hpr⟩

/-- **`Matches … k` reads the source row only below `k`.** So a rung may swap the row
out from under it for any row that agrees there — which is how the mark loop enters
(against `withMarks g k []`, the cell as the base glyph alone leaves it) and how it
leaves (against `g`, once every mark is on). -/
theorem matches_below {w : Vt} {P : PaintState} {g g' : Row} {k : Nat}
    (h : ∀ j, j < k → g'.at j = g.at j) (hm : Matches w P g k) : Matches w P g' k := by
  refine
    ⟨hm.curX, hm.curY, hm.pend, hm.arm, hm.pen, hm.ground, hm.u8need, hm.u8acc, hm.ins, hm.wrap,
      hm.ascii0, hm.ascii1, hm.rowLen, hm.inGrid, ?_, ?_⟩
  · by_cases hk : k = 0
    · exact Or.inl hk
    · rcases hm.frontier with hz | hne
      · exact Or.inl hz
      · exact
          Or.inr
            (by
              rw [h (k - 1) (by omega)]; exact hne)
  · intro j hj
    rw [h j hj]
    exact hm.cells j hj

/-- Full pointwise agreement, for the loop's *exit*: after every mark is on, the
receiver matches `withMarks g k (g.at k).marks`, which reads back as `g` at every
column. -/
theorem matches_row_congr {w : Vt} {P : PaintState} {g g' : Row} {k : Nat}
    (h : ∀ j, g'.at j = g.at j) (hm : Matches w P g' k) : Matches w P g k := by
  refine
    ⟨hm.curX, hm.curY, hm.pend, hm.arm, hm.pen, hm.ground, hm.u8need, hm.u8acc, hm.ins, hm.wrap,
      hm.ascii0, hm.ascii1, hm.rowLen, hm.inGrid, ?_, ?_⟩
  · rcases hm.frontier with hz | hne
    · exact Or.inl hz
    · exact
        Or.inr
          (by
            rw [← h (k - 1)]; exact hne)
  · intro j hj
    rw [← h j]
    exact hm.cells j hj

/-- **The cell at `k` with its marks stripped**, as a base rung paints it: still a row a repaint
can reproduce, the same width and pen, no marks, the base glyph's bytes, and matched below `k`.
Both mark rungs and both of their `OffRow` mirrors enter the mark loop through it. The cell is as
wide as its base (`hbw`): VS16 widens no glyph here. -/
theorem strip_marks {w : Vt} {P : PaintState} {g : Row} {k n : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hk : k < w.cols) (hwid : (g.at k).width = n)
    (hbw : charWidth (g.at k).base = n) (hn : n ≠ 0) (hpen : (g.at k).pen = P.pen) :
    RowOk w.cols (withMarks g k []) ∧
      ((withMarks g k []).at k).width = n ∧
      ((withMarks g k []).at k).marks = [] ∧
      ((withMarks g k []).at k).pen = P.pen ∧
      Matches w P (withMarks g k []) k ∧
      cellText ((withMarks g k []).at k) = utf8 (safeChar (g.at k).base) := by
  have hkg : k < g.size := by
    rw [hrow.size]; exact hk
  have hc0 : CellOk { g.at k with marks := [] } :=
    ⟨(hrow.cells k).base, fun _ => by
      show Ref.glyphWidth (g.at k).base [] = (g.at k).width
      rw [glyphWidth_nil, hwid]
      exact hbw, Nat.zero_le _, trivial⟩
  refine
    ⟨rowOk_withMarks hrow
        (by
          rw [hwid]; exact hn)
        hc0,
      ?_, ?_, ?_, matches_below (fun j hj => at_withMarks_ne g k [] j (by omega)) hm, ?_⟩
  all_goals rw [at_withMarks_self g k [] hkg]
  · exact hwid
  · exact hpen
  · show utf8 (safeChar (baseGlyph (g.at k).base)) ++ utf8s [] = utf8 (safeChar (g.at k).base)
    rw [baseGlyph_of_width
        (by
          rw [hbw]; exact hn)]
    simp [utf8s]

/-- A cell of a row a repaint can reproduce, but for a shadow, writes its base as itself, then
its marks. -/
theorem cellText_of_width {cols : Nat} {g : Row} {k : Nat} (hrow : RowOk cols g)
    (hw : (g.at k).width ≠ 0) :
    cellText (g.at k) = utf8 (safeChar (g.at k).base) ++ utf8s (g.at k).marks := by
  unfold cellText
  rw [baseGlyph_of_width
      (charWidth_ne_of_glyphWidth
        (by
          rw [(hrow.cells k).width hw]; exact hw))]

/-- …and the loop's exit: the row with column `k`'s own marks back on reads as `g`. -/
theorem withMarks_own (g : Row) {k : Nat} (hkg : k < g.size) (j : Nat) :
    (withMarks g k (g.at k).marks).at j = g.at j := by
  by_cases hjk : j = k
  · subst hjk; rw [at_withMarks_self g j (g.at j).marks hkg]
  · exact at_withMarks_ne g k (g.at k).marks j hjk

/-- The marks fold preserves the column count — each `print` does (`cols_print`), so the
whole walk does. -/
theorem foldl_print_cols (l : List Char) (u : Vt) :
    (l.foldl (fun w c => w.print (safeChar c)) u).cols = u.cols := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]; exact cols_print u (safeChar a)

/-- `safeChar` is the identity on a list of emittable marks, so the marks the painter
re-emits are exactly the ones the cell stored. -/
theorem map_safeChar_id (l : List Char) (h : ∀ x ∈ l, Emittable x) : l.map safeChar = l :=
  (List.map_congr_left fun x hx => safeChar_of_emittable (h x hx)).trans (List.map_id l)

/-- **Where a mark for column `wcol` finds the cursor**, each place one from which
`Vt.printMark` writes the cell at `wcol`: one column right of it with wrap-pending clear, or on
it with wrap-pending (a narrow glyph's advance, in the interior or at the margin); or, for a
wide glyph whose shadow at `wcol + 1` the frontier `kf` covers, the same around the shadow (the
wide glyph's own advance), which `printMark` follows back to its glyph. -/
def Aims (g : Row) (wcol kf : Nat) (Q : PaintState) : Prop :=
  (Q.x = wcol + 1 ∧ Q.pending = false) ∨
    (Q.x = wcol ∧ Q.pending = true) ∨
    ((g.at (wcol + 1)).width = 0 ∧
      wcol + 1 < kf ∧ ((Q.x = wcol + 2 ∧ Q.pending = false) ∨ (Q.x = wcol + 1 ∧ Q.pending = true)))

/-- With no wrap pending, a mark joins the glyph before the cursor (`Vt.markCol`) when that cell
is no shadow. -/
theorem markCol_back {v : Vt} (hpd : v.cursor.pending = false)
    (hnw : (v.getCell (v.cursor.x - 1) v.cursor.y).width ≠ 0) : v.markCol = v.cursor.x - 1 := by
  have hb : ((v.getCell (v.cursor.x - 1) v.cursor.y).width == 0) = false :=
    beq_eq_false_iff_ne.mpr hnw
  unfold Vt.markCol
  simp only [hpd, Bool.false_eq_true, ↓reduceIte, hb, Bool.false_and]

/-- …and past a shadow, the glyph two columns before the cursor. -/
theorem markCol_back_shadow {v : Vt} (hpd : v.cursor.pending = false)
    (hsh : (v.getCell (v.cursor.x - 1) v.cursor.y).width = 0) (hne : v.cursor.x - 1 ≠ 0) :
    v.markCol = v.cursor.x - 1 - 1 := by
  have hb : ((v.getCell (v.cursor.x - 1) v.cursor.y).width == 0) = true := beq_iff_eq.mpr hsh
  have hc : (v.cursor.x - 1 != 0) = true := bne_iff_ne.mpr hne
  unfold Vt.markCol
  simp only [hpd, Bool.false_eq_true, ↓reduceIte, hb, hc, Bool.and_self]

/-- **Where `Aims` finds the cursor, a mark joins column `wcol`.** The glyph a mark joins
(`Vt.markCol`) is the one at `wcol`, and the cursor wraps or is past the first column. -/
theorem markCol_of_aims {w : Vt} {Q : PaintState} {g : Row} {wcol kf : Nat} {done : List Char}
    (hwid : (g.at wcol).width ≠ 0) (hkg : wcol < g.size) (hlt : wcol < kf)
    (hdisj : Aims g wcol kf Q) (hm : Matches w Q (withMarks g wcol done) kf) :
    w.markCol = wcol ∧ (w.cursor.pending || w.cursor.x != 0) = true := by
  have hyk : w.cursor.y = Q.y := hm.curY
  have hwq : (w.getCell wcol Q.y).width ≠ 0 := by
    rw [hm.cells wcol hlt, at_withMarks_self g wcol done hkg]; exact hwid
  rcases hdisj with ⟨hQx, hQp⟩ | ⟨hQx, hQp⟩ | ⟨hsw, hsk, ⟨hQx, hQp⟩ | ⟨hQx, hQp⟩⟩
  · have hx : w.cursor.x = wcol + 1 := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = false := by rw [hm.pend, hQp]
    refine ⟨?_, by simp [hpd, hx]⟩
    unfold Vt.markCol
    simp [hpd, hx, hyk, hwq]
  · have hx : w.cursor.x = wcol := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = true := by rw [hm.pend, hQp]
    refine ⟨?_, by simp [hpd]⟩
    unfold Vt.markCol
    simp [hpd, hx, hyk, hwq]
  · have hx : w.cursor.x = wcol + 2 := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = false := by rw [hm.pend, hQp]
    have hsq : (w.getCell (wcol + 1) Q.y).width = 0 := by
      rw [hm.cells (wcol + 1) hsk, at_withMarks_ne g wcol done (wcol + 1) (by omega)]; exact hsw
    refine ⟨?_, by simp [hpd, hx]⟩
    unfold Vt.markCol
    simp [hpd, hx, hyk, hsq]
  · have hx : w.cursor.x = wcol + 1 := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = true := by rw [hm.pend, hQp]
    have hsq : (w.getCell (wcol + 1) Q.y).width = 0 := by
      rw [hm.cells (wcol + 1) hsk, at_withMarks_ne g wcol done (wcol + 1) (by omega)]; exact hsw
    refine ⟨?_, by simp [hpd]⟩
    unfold Vt.markCol
    simp [hpd, hx, hyk, hsq]

/-- **A mark the cell keeps is one `print` writes as a mark.** Where `Aims` finds the cursor, a
mark that the cell at `wcol` keeps after the marks `done` (`hc`) is of no width or joins a flag,
and widens nothing (`Vt.widens`): a narrow cell keeps its width with it. -/
theorem mark_joins {w : Vt} {Q : PaintState} {g : Row} {wcol kf : Nat} {done : List Char}
    (hwid : (g.at wcol).width ≠ 0) (hkg : wcol < g.size) (hlt : wcol < kf)
    (hdisj : Aims g wcol kf Q) (hm : Matches w Q (withMarks g wcol done) kf) {m : Char}
    (hc : CellOk { g.at wcol with marks := done ++ [m] }) :
    (charWidth m = 0 ∨ w.joinsFlag m = true) ∧ w.widens m = false := by
  obtain ⟨hmc, hpx⟩ := markCol_of_aims hwid hkg hlt hdisj hm
  have hgetk : w.getCell w.markCol w.cursor.y = { g.at wcol with marks := done } := by
    rw [hmc, hm.curY, hm.cells wcol hlt, at_withMarks_self g wcol done hkg]
  refine ⟨?_, ?_⟩
  · cases done with
    | nil =>
      rcases hc.marks.2.1 with h0 | ⟨hb, hr⟩
      · exact Or.inl h0
      · refine Or.inr ?_
        have hb' : Ref.regional (g.at wcol).base = true := hb
        unfold Vt.joinsFlag
        dsimp only
        rw [hgetk, hr, hpx]
        simp [hb']
    | cons d ds => exact Or.inl (hc.marks.2.2 m (List.mem_append_right _ List.mem_cons_self)).1
  · have hg : Ref.glyphWidth (g.at wcol).base (done ++ [m]) = (g.at wcol).width := hc.width hwid
    unfold Vt.widens
    dsimp only
    rw [hgetk]
    by_cases h1 : (g.at wcol).width = 1
    · simp [h1, hg]
    · simp [h1]

/-- **One mark on column `wcol`, as a print.** Where `Aims` finds the cursor, a mark the cell at
`wcol` keeps after the marks `done` (`hc`) is written onto that cell, the row mended there, and the
cursor left where it was. Each place `Aims` names has its `printMark` equation
(`print_mark_eq`, `print_mark_pending_eq`, `print_mark_shadow_eq`,
`print_mark_pending_shadow_eq`), and all four write `wcol`. -/
theorem mark_print {w : Vt} {Q : PaintState} {g : Row} {wcol kf : Nat} {done : List Char}
    (hwid : (g.at wcol).width ≠ 0) (hkg : wcol < g.size) (hlt : wcol < kf)
    (hdisj : Aims g wcol kf Q) (hm : Matches w Q (withMarks g wcol done) kf) {m : Char}
    (hc : CellOk { g.at wcol with marks := done ++ [m] }) :
    w.print m =
        { (w.putCell wcol Q.y { g.at wcol with marks := done ++ [m] }).mendRow wcol
            Q.y with
          last := if isFormatter m.toNat then none else w.last
          ends := w.markEnds wcol } ∧
      (w.print m).cursor = w.cursor := by
  obtain ⟨hw, hwd⟩ := mark_joins hwid hkg hlt hdisj hm hc
  have hme : Emittable m :=
    MarksOk.emittable hc.marks m (List.mem_append_right _ List.mem_cons_self)
  have hpc : w.printChar m = m := printChar_id_of_ascii hm.ascii0 hm.ascii1 hme
  have hgetk : w.getCell wcol Q.y = { g.at wcol with marks := done } := by
    rw [hm.cells wcol hlt, at_withMarks_self g wcol done hkg]
  have hyk : w.cursor.y = Q.y := hm.curY
  have hwk0 : (w.getCell wcol Q.y).width ≠ 0 := by
    rw [hgetk]; exact hwid
  have hcapk : (w.getCell wcol Q.y).marks.length < 8 := by
    have h8 : (done ++ [m]).length ≤ 8 := hc.marksLe
    rw [List.length_append, List.length_singleton] at h8
    rw [hgetk]; show done.length < 8; omega
  have hcelleq :
    ({ w.getCell wcol Q.y with marks := (w.getCell wcol Q.y).marks ++ [m] } : Cell) =
      { g.at wcol with marks := done ++ [m] } := by
    rw [hgetk]
  rcases hdisj with ⟨hQx, hQp⟩ | ⟨hQx, hQp⟩ | ⟨hsw, hsk, ⟨hQx, hQp⟩ | ⟨hQx, hQp⟩⟩
  · have hx : w.cursor.x = wcol + 1 := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = false := by rw [hm.pend, hQp]
    have hx1 : w.cursor.x - 1 = wcol := by omega
    have hnw : (w.getCell (w.cursor.x - 1) w.cursor.y).width ≠ 0 := by
      rw [hx1, hyk]; exact hwk0
    have hcapp : (w.getCell (w.cursor.x - 1) w.cursor.y).marks.length < 8 := by
      rw [hx1, hyk]; exact hcapk
    exact
      ⟨by rw [print_mark_eq hpc hw hwd hpd hnw hcapp, hx1, hyk, hcelleq],
        cursor_print_mark hpc hw hwd hpd hnw hcapp⟩
  · have hx : w.cursor.x = wcol := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = true := by rw [hm.pend, hQp]
    have hnw : (w.getCell w.cursor.x w.cursor.y).width ≠ 0 := by
      rw [hx, hyk]; exact hwk0
    have hcapp : (w.getCell w.cursor.x w.cursor.y).marks.length < 8 := by
      rw [hx, hyk]; exact hcapk
    exact
      ⟨by rw [print_mark_pending_eq hpc hw hwd hpd hnw hcapp, hx, hyk, hcelleq],
        cursor_print_mark_pending hpc hw hwd hpd hnw hcapp⟩
  · have hx : w.cursor.x = wcol + 2 := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = false := by rw [hm.pend, hQp]
    have hx1 : w.cursor.x - 1 = wcol + 1 := by omega
    have hx2 : w.cursor.x - 1 - 1 = wcol := by omega
    have hsh : (w.getCell (w.cursor.x - 1) w.cursor.y).width = 0 := by
      rw [hx1, hyk, hm.cells (wcol + 1) hsk, at_withMarks_ne g wcol done (wcol + 1) (by omega)]
      exact hsw
    have hcapp : (w.getCell (w.cursor.x - 1 - 1) w.cursor.y).marks.length < 8 := by
      rw [hx2, hyk]; exact hcapk
    exact
      ⟨by rw [print_mark_shadow_eq hpc hw hwd hpd hsh (by omega) hcapp, hx2, hyk, hcelleq],
        cursor_print_mark_shadow hpc hw hwd hpd hsh (by omega) hcapp⟩
  · have hx : w.cursor.x = wcol + 1 := by rw [hm.curX, hQx]
    have hpd : w.cursor.pending = true := by rw [hm.pend, hQp]
    have hx1 : w.cursor.x - 1 = wcol := by omega
    have hsh : (w.getCell w.cursor.x w.cursor.y).width = 0 := by
      rw [hx, hyk, hm.cells (wcol + 1) hsk, at_withMarks_ne g wcol done (wcol + 1) (by omega)]
      exact hsw
    have hcapp : (w.getCell (w.cursor.x - 1) w.cursor.y).marks.length < 8 := by
      rw [hx1, hyk]; exact hcapk
    exact
      ⟨by rw [print_mark_pending_shadow_eq hpc hw hwd hpd hsh (by omega) hcapp, hx1, hyk, hcelleq],
        cursor_print_mark_pending_shadow hpc hw hwd hpd hsh (by omega) hcapp⟩

/-- **One mark lands on column `wcol` and moves nothing.** The receiver's row already
agrees with `withMarks g wcol done` (the source cell with only the marks seen so far, at a
frontier `kf` already past it); one more `print (safeChar m)` extends that to
`withMarks g wcol (done ++ [safeChar m])`, when the cell keeps `m` after `done` (`hc`).

The write column `wcol` is separate from the frontier `kf` so that this one lemma serves
both the narrow cell (`wcol = k`, `kf = k + 1`) and the marks of a **wide** glyph
(`wcol = k`, `kf = k + 2`), whose frontier already covers the shadow. `mark_print` is the
write itself. -/
theorem mark_step {cols : Nat} {w : Vt} {Q : PaintState} {g : Row} {wcol kf : Nat}
    {done : List Char} (hrow : RowOk cols g) (hcols : w.cols = cols) (hwid : (g.at wcol).width ≠ 0)
    (hwcol : wcol < cols) (hlt : wcol < kf) (hdisj : Aims g wcol kf Q)
    (hm : Matches w Q (withMarks g wcol done) kf) (m : Char)
    (hc : CellOk { g.at wcol with marks := done ++ [m] }) :
    Matches (w.print (safeChar m)) Q (withMarks g wcol (done ++ [safeChar m])) kf := by
  rw [safeChar_of_emittable
      (MarksOk.emittable hc.marks m (List.mem_append_right _ List.mem_cons_self))]
  have hkg : wcol < g.size := by
    rw [hrow.size]; exact hwcol
  have hgs : Q.y < w.grid.size := hm.inGrid
  obtain ⟨hpm, hcur⟩ := mark_print hwid hkg hlt hdisj hm hc
  have hrowW : RowOk w.cols (withMarks g wcol (done ++ [m])) := by
    rw [hcols]; exact rowOk_withMarks hrow hwid hc
  have hgsW : Q.y < (w.putCell wcol Q.y { g.at wcol with marks := done ++ [m] }).grid.size := by
    rw [grid_size_putCell]; exact hgs
  have hfront : kf = 0 ∨ ((withMarks g wcol (done ++ [m])).at (kf - 1)).width ≠ 2 := by
    rcases hm.frontier with hz | hne
    · exact Or.inl hz
    · refine Or.inr ?_
      rw [(withMarks_keeps g wcol (done ++ [m]) (kf - 1)).2.1]
      rw [(withMarks_keeps g wcol done (kf - 1)).2.1] at hne
      exact hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfront, ?_⟩
  · rw [hcur]; exact hm.curX
  · rw [hcur]; exact hm.curY
  · rw [hcur]; exact hm.pend
  · rw [hcur]; exact hm.arm
  · rw [pen_print]; exact hm.pen
  · rw [Terminal.Vt.ps_print]; exact hm.ground
  · rw [Terminal.Vt.un_print]; exact hm.u8need
  · rw [ua_print]; exact hm.u8acc
  · rw [ins_print]; exact hm.ins
  · rw [wrap_print]; exact hm.wrap
  · rw [g0_print]; exact hm.ascii0
  · rw [g1_print]; exact hm.ascii1
  · show ((w.print m).getRow Q.y).size = (w.print m).cols
    rw [hpm, getRow_lastEnds,
      show
        ((w.putCell wcol Q.y { g.at wcol with marks := done ++ [m] }).mendRow wcol Q.y).cols =
          w.cols
        from by rw [frame_mendRow, frame_putCell],
      size_getRow_mendRow _ Q.y hgsW Q.y,
      size_getRow_putCell_any w wcol Q.y { g.at wcol with marks := done ++ [m] } hgs Q.y]
    exact hm.rowLen
  · show Q.y < (w.print m).grid.size
    rw [hpm, grid_size_mendRow, grid_size_putCell]; exact hgs
  · intro j hj
    show (w.print m).getCell j Q.y = (withMarks g wcol (done ++ [m])).at j
    rw [hpm, getCell_lastEnds]
    have hcellsW :
      ∀ i,
        i < kf →
          (w.putCell wcol Q.y { g.at wcol with marks := done ++ [m] }).getCell i Q.y =
            (withMarks g wcol (done ++ [m])).at i := by
      intro i hi
      show
        ((w.putCell wcol Q.y { g.at wcol with marks := done ++ [m] }).getRow Q.y).at i =
          (withMarks g wcol (done ++ [m])).at i
      by_cases hiw : i = wcol
      · rw [hiw,
          getRow_putCell_self w wcol Q.y { g.at wcol with marks := done ++ [m] } hgs
            (by
              rw [hm.rowLen, hcols]; exact hwcol),
          at_withMarks_self g wcol (done ++ [m]) hkg]
      · rw [at_putCell_ne w wcol Q.y { g.at wcol with marks := done ++ [m] } i hiw hgs]
        show w.getCell i Q.y = _
        rw [hm.cells i hi, at_withMarks_ne g wcol done i hiw,
          at_withMarks_ne g wcol (done ++ [m]) i hiw]
    exact
      mend_keeps_prefix (u := w.putCell wcol Q.y { g.at wcol with marks := done ++ [m] }) hrowW
        hcellsW hfront hgsW j hj

/-- **The mark loop.** Fold `mark_step` over the marks not yet emitted: the receiver's
row grows from `withMarks g wcol acc` to `withMarks g wcol (acc ++ rest.map safeChar)`, and
the paint state `Q` never moves because a mark moves no cursor. Each prefix of `rest` after
`acc` is one the cell keeps. `cols` is fixed once; each step's receiver keeps it
(`cols_print`), which is what lets the one `RowOk cols g` serve the whole fold. -/
theorem marks_fold {cols : Nat} {Q : PaintState} {g : Row} {wcol kf : Nat} (hrow : RowOk cols g)
    (hwid : (g.at wcol).width ≠ 0) (hwcol : wcol < cols) (hlt : wcol < kf)
    (hdisj : Aims g wcol kf Q) :
    ∀ (rest : List Char) (u : Vt) (acc : List Char),
      (∀ pre, pre <+: rest → CellOk { g.at wcol with marks := acc ++ pre }) →
        u.cols = cols →
        Matches u Q (withMarks g wcol acc) kf →
        Matches (rest.foldl (fun w c => w.print (safeChar c)) u) Q
          (withMarks g wcol (acc ++ rest.map safeChar)) kf
  | [], u, acc, _, _, hu => by simpa using hu
  | m :: rest, u, acc, hok, hucols, hu => by
    have hc1 : CellOk { g.at wcol with marks := acc ++ [m] } := hok [m] ⟨rest, rfl⟩
    have hsafe : safeChar m = m :=
      safeChar_of_emittable
        (MarksOk.emittable hc1.marks m (List.mem_append_right _ List.mem_cons_self))
    have hstep := mark_step (w := u) hrow hucols hwid hwcol hlt hdisj hu m hc1
    have hucols' : (u.print (safeChar m)).cols = cols := by
      rw [cols_print]; exact hucols
    have hrec :=
      marks_fold hrow hwid hwcol hlt hdisj rest (u.print (safeChar m)) (acc ++ [safeChar m])
        (fun pre hp => by
          obtain ⟨t, ht⟩ := hp
          rw [hsafe, List.append_assoc, List.singleton_append]
          exact hok (m :: pre) ⟨t, by rw [List.cons_append, ht]⟩)
        hucols' hstep
    simpa [List.foldl_cons, List.map_cons, List.append_assoc, hsafe] using hrec

/-- **One narrow cell with its marks.** `step_narrow_gen` paints the base glyph, leaving the
receiver matching `withMarks g k []`; `marks_fold` then walks the marks on. In the interior
they attach one column left of the cursor; at the margin, *on* it, under wrap-pending. -/
theorem step_narrow_marks_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat}
    (hrow : RowOk w.cols g) (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false)
    (hwid : (g.at k).width = 1) (hpen : (g.at k).pen = P.pen) (hy : P'.y = P.y)
    (hp : P'.pen = P.pen)
    (hadv :
      (k + 1 < w.cols ∧ P'.x = k + 1 ∧ P'.pending = false) ∨
        (k < w.cols ∧ w.cols ≤ k + 1 ∧ P'.x = k ∧ P'.pending = true)) :
    Matches (w.feed (cellText (g.at k))) P' g (k + 1) := by
  have hk : k < w.cols := by rcases hadv with h | h <;> omega
  have hkg : k < g.size := by
    rw [hrow.size]; omega
  have hc := hrow.cells k
  have hbw : charWidth (g.at k).base = 1 :=
    charWidth_of_glyphWidth_one ((hc.width (by omega)).trans hwid)
  obtain ⟨hrow0, hwid0, hmk0, hpen0, hm0, hbtext⟩ :=
    strip_marks hrow hm hk hwid hbw (by decide) hpen
  have hbase := step_narrow_gen hrow0 hm0 hPx hpend hwid0 hmk0 hpen0 hy hp hadv
  rw [hbtext] at hbase
  rw [cellText_of_width hrow (by omega), feed_append]
  have hucols : (w.feed (utf8 (safeChar (g.at k).base))).cols = w.cols := by
    rw [utf8_feed (safeChar (g.at k).base) (safeChar_printable (g.at k).base) hm.ground hm.u8need
        hm.u8acc]
    exact cols_print w (safeChar (g.at k).base)
  rw [utf8s_feed (g.at k).marks hbase.ground hbase.u8need hbase.u8acc]
  have hfold :=
    marks_fold (Q := P') hrow (by omega) hk (by omega : k < k + 1)
      (hadv.elim (fun h => Or.inl ⟨h.2.1, h.2.2⟩) fun h => Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2⟩))
      (g.at k).marks (w.feed (utf8 (safeChar (g.at k).base))) []
      (fun pre hp => by
        rw [List.nil_append]
        exact cellOk_of_prefix hc hp fun h0 => glyphWidth_prefix hc hp (hbw.trans hwid.symm) h0)
      hucols hbase
  rw [map_safeChar_id (g.at k).marks (MarksOk.emittable hc.marks)] at hfold
  simp only [List.nil_append] at hfold
  exact matches_row_congr (withMarks_own g hkg) hfold

/-- **One narrow cell with its marks, in the interior.** `step_narrow` is its `marks = []`
special case. -/
theorem step_narrow_marks {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 1) (hpen : (g.at k).pen = P.pen) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := k + 1, pending := false }
      g (k + 1) :=
  step_narrow_marks_gen hrow hm hPx hpend hwid hpen rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)

/-- **A wide glyph carrying its own marks.** `step_wide_gen` paints the base glyph and its
shadow, leaving the receiver matching `withMarks g k []` at the frontier `k + 2`; `marks_fold`
then walks the marks on. Each mark aims at the shadow — the cell before the cursor in the
interior, the cursor's own under wrap-pending at the margin — and `printMark` follows the shadow
back to the glyph at `k`. The base is two columns wide itself (`hbw`) and joins no flag before
it (`hj`). -/
theorem step_wide_marks_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 2) (hpen : (g.at k).pen = P.pen)
    (hy : P'.y = P.y) (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true))
    (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k))) P' g (k + 2) := by
  have hkg : k < g.size := by
    rw [hrow.size]; omega
  have hc := hrow.cells k
  obtain ⟨hrow0, hwid0, hmk0, hpen0, hm0, hbtext⟩ :=
    strip_marks hrow hm (by omega) hwid hbw (by decide) hpen
  have hbase :=
    step_wide_gen hrow0 hm0 hPx hpend hfit hwid0 hmk0 hpen0 hy hp hadv
      (by
        rw [(withMarks_keeps g k [] k).1]; exact hj)
  rw [hbtext] at hbase
  rw [cellText_of_width hrow (by omega), feed_append]
  have hucols : (w.feed (utf8 (safeChar (g.at k).base))).cols = w.cols := by
    rw [utf8_feed (safeChar (g.at k).base) (safeChar_printable (g.at k).base) hm.ground hm.u8need
        hm.u8acc]
    exact cols_print w (safeChar (g.at k).base)
  rw [utf8s_feed (g.at k).marks hbase.ground hbase.u8need hbase.u8acc]
  have hsh : (g.at (k + 1)).width = 0 := by
    rw [(hrow.pairs k).1 hwid]; rfl
  have haim : Aims g k (k + 2) P' := by
    refine Or.inr (Or.inr ⟨hsh, by omega, ?_⟩)
    rcases hadv with ⟨-, hx, hpd⟩ | ⟨hmar, hx, hpd⟩
    · exact Or.inl ⟨hx, hpd⟩
    · exact Or.inr ⟨by omega, hpd⟩
  have hfold :=
    marks_fold (Q := P') hrow (by omega) (by omega : k < w.cols) (by omega : k < k + 2) haim
      (g.at k).marks (w.feed (utf8 (safeChar (g.at k).base))) []
      (fun pre hp => by
        rw [List.nil_append]
        exact cellOk_of_prefix hc hp fun h0 => glyphWidth_prefix hc hp (hbw.trans hwid.symm) h0)
      hucols hbase
  rw [map_safeChar_id (g.at k).marks (MarksOk.emittable hc.marks)] at hfold
  simp only [List.nil_append] at hfold
  exact matches_row_congr (withMarks_own g hkg) hfold

/-- **A wide glyph carrying its own marks**, in the interior (`k + 2 < cols`). `step_wide` is
its `marks = []` special case. -/
theorem step_wide_marks {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hfit2 : k + 2 < w.cols) (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 2)
    (hpen : (g.at k).pen = P.pen) (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := k + 2, pending := false }
      g (k + 2) :=
  step_wide_marks_gen hrow hm hPx hpend hfit hwid hbw hpen rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩) hj

/-- **A marked narrow cell at the right margin.** Row-exit shape: `x = P.x` (unchanged,
already `cols - 1`) with `pending := true`, left for the following `carriageReturn` to
discard. -/
theorem step_narrow_margin_marks {w : Vt} {P : PaintState} {g : Row} {k : Nat}
    (hrow : RowOk w.cols g) (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false)
    (hk : k < w.cols) (hmar : w.cols ≤ k + 1) (hwid : (g.at k).width = 1)
    (hpen : (g.at k).pen = P.pen) :
    Matches (w.feed (cellText (g.at k))) { P with pending := true } g (k + 1) :=
  step_narrow_marks_gen hrow hm hPx hpend hwid hpen rfl rfl (Or.inr ⟨hk, hmar, hPx, rfl⟩)

/-- **A wide glyph whose shadow is the final column.** The pair fits (`k + 1 < cols`) but
ends at the margin (`cols ≤ k + 2`), so the advance clamps to `cols - 1` and arms
wrap-pending. -/
theorem step_wide_margin {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hmar : w.cols ≤ k + 2) (hwid : (g.at k).width = 2) (hmk : (g.at k).marks = [])
    (hpen : (g.at k).pen = P.pen) (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := w.cols - 1, pending := true }
      g (k + 2) :=
  step_wide_gen hrow hm hPx hpend hfit hwid hmk hpen rfl rfl (Or.inr ⟨hmar, rfl, rfl⟩) hj

/-- **A wide glyph carrying marks, whose shadow is the final column.** Row-exit: `x = cols - 1`
with `pending := true`, as `step_wide_margin` leaves it, since a mark moves no cursor. -/
theorem step_wide_margin_marks {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hmar : w.cols ≤ k + 2) (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 2)
    (hpen : (g.at k).pen = P.pen) (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := w.cols - 1, pending := true }
      g (k + 2) :=
  step_wide_marks_gen hrow hm hPx hpend hfit hwid hbw hpen rfl rfl (Or.inr ⟨hmar, rfl, rfl⟩) hj

/-! ### A glyph at the frontier joins no flag

A regional indicator joins the glyph a mark joins (`Vt.markCol`) when that glyph is a regional
indicator with no marks (`Vt.joinsFlag`). At the frontier the cell before the cursor is a narrow
glyph, which is no regional indicator, or the shadow of the glyph two columns left of the frontier,
so a glyph painted there joins no flag unless the row holds that glyph back (`heldBack`). -/

/-- **A character printed at the frontier joins no flag** unless the glyph two columns left of the
frontier is a regional indicator of two columns with no marks (`hheld`). -/
theorem joinsFlag_of_matches_char {w : Vt} {P : PaintState} {g : Row} {k : Nat} (c : Char)
    (hrow : RowOk w.cols g) (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false)
    (hheld :
      2 ≤ k →
        (g.at (k - 2)).width = 2 →
        Ref.regional (g.at (k - 2)).base = true →
        (g.at (k - 2)).marks = [] → Ref.regional c = false) :
    w.joinsFlag c = false := by
  have hx : w.cursor.x = k := by rw [hm.curX, hPx]
  have hpd : w.cursor.pending = false := by rw [hm.pend, hpend]
  have hyk : w.cursor.y = P.y := hm.curY
  rw [Bool.eq_false_iff]
  intro hj
  obtain ⟨hrc, hrb, hmk⟩ := joined_of_joinsFlag hj
  have hpx : (w.cursor.pending || w.cursor.x != 0) = true := by
    unfold Vt.joinsFlag at hj
    simp only [Bool.and_eq_true] at hj
    exact hj.1.1.2
  have hk0 : k ≠ 0 := by
    rw [hpd, Bool.false_or, hx] at hpx
    exact bne_iff_ne.mp hpx
  have hcell1 : w.getCell (k - 1) w.cursor.y = g.at (k - 1) := by
    rw [hyk]; exact hm.cells (k - 1) (by omega)
  by_cases h0 : (g.at (k - 1)).width = 0
  · obtain ⟨hne, h2⟩ := (hrow.pairs (k - 1)).2 h0
    have hmc : w.markCol = k - 1 - 1 := by
      rw [markCol_back_shadow hpd
          (by
            rw [hx, hcell1]; exact h0)
          (by
            rw [hx]; exact hne),
        hx]
    have hcell2 : w.getCell (k - 1 - 1) w.cursor.y = g.at (k - 2) := by
      rw [hyk, hm.cells (k - 1 - 1) (by omega), show k - 1 - 1 = k - 2 by omega]
    rw [hmc, hcell2] at hrb hmk
    rw [show k - 1 - 1 = k - 2 by omega] at h2
    rw [hheld (by omega) h2 hrb hmk] at hrc
    exact absurd hrc (by decide)
  · have hmc : w.markCol = k - 1 := by
      rw [markCol_back hpd
          (by
            rw [hx, hcell1]; exact h0),
        hx]
    rw [hmc, hcell1] at hrb
    have hw1 : (g.at (k - 1)).width = 1 := by
      have hle := glyphWidth_le (g.at (k - 1)).base (g.at (k - 1)).marks
      rw [(hrow.cells (k - 1)).width h0] at hle
      have hf := hm.frontier
      omega
    have hb1 : charWidth (g.at (k - 1)).base = 1 :=
      charWidth_of_glyphWidth_one (((hrow.cells (k - 1)).width h0).trans hw1)
    rw [regional_of_width (c := (g.at (k - 1)).base)
        (by
          rw [hb1]; decide)] at hrb
    exact absurd hrb (by decide)

/-- `heldBack` as the conjunction it computes. -/
theorem heldBack_eq (row : Row) (x : Nat) :
    heldBack row x =
      ((row.at x).width == 2 && Ref.regional (row.at x).base && (row.at x).marks.isEmpty &&
        (row.at (x + 2)).width != 0 &&
        Ref.regional (row.at (x + 2)).base) := rfl

/-- **A glyph painted at the frontier joins no flag** when the row holds back no glyph two columns
left of it (`heldBack`). -/
theorem joinsFlag_of_matches {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hwid : (g.at k).width ≠ 0)
    (hheld : 2 ≤ k → heldBack g (k - 2) = false) : w.joinsFlag (g.at k).base = false := by
  refine joinsFlag_of_matches_char (g.at k).base hrow hm hPx hpend fun hk h2 hr hmk => ?_
  have h := hheld hk
  rw [heldBack_eq, show k - 2 + 2 = k by omega, h2, hr, hmk] at h
  cases hrk : Ref.regional (g.at k).base
  · rfl
  · rw [hrk, show ((g.at k).width != 0) = true from bne_iff_ne.mpr hwid] at h
    exact absurd h (by decide)

/-! ### A narrow glyph VS16 widens

A cell of two columns whose base is one column wide holds VS16 (U+FE0F) among its marks
(`Ref.glyphWidth`). The painter writes its base, which lays a narrow glyph; the marks before the
first VS16, which join it; VS16, which widens it to two columns (`Vt.printWiden`); and the marks
after it, which join the wide glyph. Until VS16 the receiver matches `narrowRow g k`: the row with
the cell at `k` narrow without marks and its shadow a default cell. -/

/-- The row `g` with the cell at `k` one column wide without marks and the cell after it a default
cell: what the receiver holds of a glyph VS16 widens before VS16 arrives. -/
def narrowRow (g : Row) (k : Nat) : Row :=
  (g.setIfInBounds k
        { g.at k with
          marks := [], width := 1 }).setIfInBounds
    (k + 1) default

/-- `narrowRow` keeps a row's length. -/
theorem size_narrowRow (g : Row) (k : Nat) : (narrowRow g k).size = g.size := by simp [narrowRow]

/-- The cell `narrowRow` holds at `k`. -/
theorem at_narrowRow_self {g : Row} {k : Nat} (hk : k + 1 < g.size) :
    (narrowRow g k).at k =
      { g.at k with
        marks := [], width := 1 } := by
  unfold narrowRow Row.at
  rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]

/-- The cell `narrowRow` holds after `k`. -/
theorem at_narrowRow_next {g : Row} {k : Nat} (hk : k + 1 < g.size) :
    (narrowRow g k).at (k + 1) = default := by
  unfold narrowRow Row.at
  rw [getD_set_self _ _ _ _ (by simpa using hk)]

/-- Every other cell `narrowRow` keeps. -/
theorem at_narrowRow_ne {g : Row} {k x : Nat} (h0 : x ≠ k) (h1 : x ≠ k + 1) :
    (narrowRow g k).at x = g.at x := by
  unfold narrowRow Row.at
  rw [getD_set_ne _ _ _ _ _ h1, getD_set_ne _ _ _ _ _ h0]

/-- **`narrowRow` is a row a repaint reproduces** when the cell at `k` is two columns wide with a
base of one column. -/
theorem rowOk_narrowRow {cols : Nat} {g : Row} {k : Nat} (hrow : RowOk cols g)
    (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 1) (hk : k + 1 < g.size) :
    RowOk cols (narrowRow g k) := by
  have hsh : g.at (k + 1) = Cell.shadow (g.at k) := (hrow.pairs k).1 hwid
  refine
    ⟨by
      rw [size_narrowRow]; exact hrow.size, fun x => ?_, fun x => ?_⟩
  · by_cases h0 : x = k
    · rw [h0, at_narrowRow_self hk]
      exact
        ⟨(hrow.cells k).base, fun _ => by
          show Ref.glyphWidth (g.at k).base [] = 1
          rw [glyphWidth_nil]
          exact hbw, Nat.zero_le _, trivial⟩
    · by_cases h1 : x = k + 1
      · rw [h1, at_narrowRow_next hk]; exact cellOk_default
      · rw [at_narrowRow_ne h0 h1]; exact hrow.cells x
  · refine ⟨fun h2 => ?_, fun h0 => ?_⟩
    · by_cases hxk : x = k
      · rw [hxk, at_narrowRow_self hk] at h2
        exact absurd (show (1 : Nat) = 2 from h2) (by decide)
      · by_cases hxk1 : x = k + 1
        · rw [hxk1, at_narrowRow_next hk] at h2
          exact absurd (show (1 : Nat) = 2 from h2) (by decide)
        · rw [at_narrowRow_ne hxk hxk1] at h2 ⊢
          have hs := (hrow.pairs x).1 h2
          have hx1k : x + 1 ≠ k := by
            intro he
            rw [he] at hs
            rw [hs] at hwid
            exact absurd (show (0 : Nat) = 2 from hwid) (by decide)
          rw [at_narrowRow_ne hx1k (by omega)]
          exact hs
    · by_cases hxk : x = k
      · rw [hxk, at_narrowRow_self hk] at h0
        exact absurd (show (1 : Nat) = 0 from h0) (by decide)
      · by_cases hxk1 : x = k + 1
        · rw [hxk1, at_narrowRow_next hk] at h0
          exact absurd (show (1 : Nat) = 0 from h0) (by decide)
        · rw [at_narrowRow_ne hxk hxk1] at h0
          obtain ⟨hne, h2⟩ := (hrow.pairs x).2 h0
          refine ⟨hne, ?_⟩
          have hx2 : x - 1 ≠ k + 1 := by
            intro he
            rw [he, hsh] at h2
            exact absurd (show (0 : Nat) = 2 from h2) (by decide)
          rw [at_narrowRow_ne (by omega) hx2]
          exact h2

/-- Two terminals with the same grid, width and pen read the same rows. -/
theorem getRow_congr {u v : Vt} (hg : u.grid = v.grid) (hc : u.cols = v.cols) (hp : u.pen = v.pen)
    (y : Nat) : u.getRow y = v.getRow y := by
  unfold Vt.getRow
  rw [hg, hc, hp]

/-- Two terminals with the same grid, width and pen read the same cells. -/
theorem getCell_congr {u v : Vt} (hg : u.grid = v.grid) (hc : u.cols = v.cols) (hp : u.pen = v.pen)
    (x y : Nat) : u.getCell x y = v.getCell x y := by
  unfold Vt.getCell
  rw [getRow_congr hg hc hp]

/-- **A mark that widens a narrow glyph, as a print.** With the cursor just past the narrow glyph
`c` at `k`, no wrap pending and a column after `k`, a mark of no width that makes `c` two columns
wide (`Vt.widens`) lays `c` with the mark at `k` and its shadow at `k + 1`, mends the row there
(`Vt.printWiden`, `Vt.layWide`), and leaves the cursor past the pair, or on the shadow with a wrap
pending at the margin. -/
theorem print_widen {v : Vt} {k : Nat} {c G : Cell} {m : Char} (hpc : v.printChar m = m)
    (hmw : charWidth m = 0) (hx : v.cursor.x = k + 1) (hpd : v.cursor.pending = false)
    (hc : v.getCell k v.cursor.y = c) (hcw : c.width = 1) (hcap : c.marks.length < 8)
    (hg : Ref.glyphWidth c.base (c.marks ++ [m]) = 2) (hfit : k + 1 < v.cols)
    (hG :
      { c with
          marks := c.marks ++ [m], width := 2 } =
        G) :
    (v.print m).grid =
        (((v.putCell k v.cursor.y G).putCell (k + 1) v.cursor.y (Cell.shadow G)).mendRow k
            v.cursor.y).grid ∧
      (v.print m).cursor =
        if k + 2 ≥ v.cols then
          { v.cursor with
            x := v.cols - 1, pending := true, armed := v.modes.wrap }
        else
          { v.cursor with
            x := k + 2, pending := false, armed := false } := by
  subst hG
  have hx1 : v.cursor.x - 1 = k := by omega
  have hmc : v.markCol = k := by
    rw [markCol_back hpd
        (by
          rw [hx1, hc, hcw]; decide),
      hx1]
  have hwd : v.widens m = true := by
    unfold Vt.widens
    dsimp only
    rw [hmc, hc, hcw, hg]
    simp [hcap]
  have hpw :
    v.printWiden m =
      Vt.layWide
        { v with
          cursor :=
            { v.cursor with
              x := k, pending := false, armed := false } }
        { c with
          marks := c.marks ++ [m], width := 2 } := by
    unfold Vt.printWiden
    simp only [hmc, hc]
    exact ite_eq_left hfit
  have hpr :
    (v.print m).grid = (v.printWiden m).grid ∧ (v.print m).cursor = (v.printWiden m).cursor := by
    unfold Vt.print
    simp only [hpc]
    rw [ite_eq_left (show (charWidth m == 0 || v.joinsFlag m) = true by simp [hmw]),
      ite_eq_left hwd]
    split <;> exact ⟨rfl, rfl⟩
  rw [hpr.1, hpr.2, hpw]
  unfold Vt.layWide
  dsimp only
  by_cases h2 : k + 2 ≥ v.cols
  · rw [ite_eq_left h2, ite_eq_left h2]
    refine ⟨rfl, ?_⟩
    show
      ({ v.cursor with
            x := v.cols - 1, pending := true, armed := v.modes.wrap || false } :
          Cursor) =
        _
    rw [Bool.or_false]
  · rw [ite_eq_right h2, ite_eq_right h2]
    exact ⟨rfl, rfl⟩

/-- **A pair written at the frontier keeps the painted prefix**: after the glyph of two columns at
`k` and its shadow are written and the row mended, the row reads as `g` below `k + 2`. -/
theorem cells_write_wide {u : Vt} {g : Row} {y k : Nat} (hrow : RowOk u.cols g)
    (hcells : ∀ j, j < k → u.getCell j y = g.at j) (hfront : k = 0 ∨ (g.at (k - 1)).width ≠ 2)
    (hy : y < u.grid.size) (hk : k + 1 < (u.getRow y).size) (hwid : (g.at k).width = 2) :
    ∀ j,
      j < k + 2 →
        (((u.putCell k y (g.at k)).putCell (k + 1) y (Cell.shadow (g.at k))).mendRow k y).getCell j
            y =
          g.at j := by
  intro j hj
  have hgs1 : y < (u.putCell k y (g.at k)).grid.size := by
    rw [grid_size_putCell]; exact hy
  have hgs2 :
    y < ((u.putCell k y (g.at k)).putCell (k + 1) y (Cell.shadow (g.at k))).grid.size := by
    rw [grid_size_putCell]; exact hgs1
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have hcellsW :
      ∀ i,
        i < k →
          ((u.putCell k y (g.at k)).putCell (k + 1) y (Cell.shadow (g.at k))).getCell i y =
            g.at i := by
      intro i hi
      show
        (((u.putCell k y (g.at k)).putCell (k + 1) y (Cell.shadow (g.at k))).getRow y).at i = g.at i
      rw [at_putCell_ne _ _ _ _ i (by omega) hgs1, at_putCell_ne _ _ _ _ i (by omega) hy]
      exact hcells i hi
    exact
      mend_keeps_prefix (u := (u.putCell k y (g.at k)).putCell (k + 1) y (Cell.shadow (g.at k)))
        hrow hcellsW hfront hgs2 j hjk
  · obtain ⟨h0, h1⟩ := getCell_write_mendRow_wide u k y (g.at k) hwid hy hk
    rcases Nat.lt_or_ge j (k + 1) with hj1 | hj1
    · rw [show j = k by omega, h0]
    · rw [show j = k + 1 by omega, h1, (hrow.pairs k).1 hwid]

/-- **A narrow glyph VS16 widens — one rung, `k` to `k + 2`.** `step_narrow_gen` lays the base on
`narrowRow g k`, `marks_fold` walks the marks before the first VS16 onto it, VS16 widens it to the
pair `withMarks g k (before ++ [VS16])` holds (`print_widen`, `cells_write_wide`), and `marks_fold`
walks the marks after VS16 onto the pair, aimed at its shadow. -/
theorem step_vs16_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 1) (hpen : (g.at k).pen = P.pen)
    (hy : P'.y = P.y) (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true)) :
    Matches (w.feed (cellText (g.at k))) P' g (k + 2) := by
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
    MarksOk.width_zero
      (regional_of_width
        (by
          rw [hbw]; decide))
      hc.marks _ hvin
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
  have hbase :=
    step_narrow_gen (P' :=
      { P with
        x := k + 1, pending := false })
      hrowN hm0 hPx hpend hwidN hmkN hpenN rfl rfl (Or.inl ⟨hfit, rfl, rfl⟩)
  have hbt : cellText ((narrowRow g k).at k) = utf8 (safeChar (g.at k).base) := by
    rw [at_narrowRow_self hk1]
    show utf8 (safeChar (baseGlyph (g.at k).base)) ++ utf8s [] = utf8 (safeChar (g.at k).base)
    rw [baseGlyph_of_width
        (by
          rw [hbw]; decide)]
    simp [utf8s]
  rw [hbt] at hbase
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
  have hfold1 :=
    marks_fold (Q :=
      { P with
        x := k + 1, pending := false })
      hrowN (by omega) (by omega : k < w.cols) (by omega : k < k + 1) (Or.inl ⟨rfl, rfl⟩) before
      (w.feed (utf8 (safeChar (g.at k).base))) []
      (fun pre hp => by
        rw [List.nil_append, at_narrowRow_self hk1]
        exact
          cellOk_of_prefix (c := g.at k) (ms := pre) (n := 1) hc (hp.trans hpb) fun _ =>
            (glyphWidth_of_not_mem fun hv => hnot (hp.subset hv)).trans hbw)
      hucols (matches_row_congr hNW hbase)
  rw [map_safeChar_id before (fun x hx => hem x (hpb.subset hx)), List.nil_append] at hfold1
  have hcols1 :
    (before.foldl (fun w c => w.print (safeChar c)) (w.feed (utf8 (safeChar (g.at k).base)))).cols =
      w.cols :=
    (foldl_print_cols before _).trans hucols
  rw [cellText_of_width hrow (by omega), feed_append,
    utf8s_feed (g.at k).marks hbase.ground hbase.u8need hbase.u8acc, hsplit]
  simp only [List.foldl_append, List.foldl_cons]
  rw [safeChar_of_emittable hve]
  generalize
    before.foldl (fun w c => w.print (safeChar c)) (w.feed (utf8 (safeChar (g.at k).base))) =
    w1 at hfold1 hcols1 ⊢
  have hT :
    (withMarks g k (before ++ ['\uFE0F'])).at k = { g.at k with marks := before ++ ['\uFE0F'] } :=
    at_withMarks_self g k _ hkg
  have hcT : CellOk { g.at k with marks := before ++ ['\uFE0F'] } :=
    cellOk_of_prefix (ms := before ++ ['\uFE0F']) (n := (g.at k).width) hc
      ⟨after, by rw [hsplit, List.append_assoc, List.singleton_append]⟩ fun _ =>
      (glyphWidth_of_mem hbw (List.mem_append_right _ List.mem_cons_self)).trans hwid.symm
  have hrowT : RowOk w1.cols (withMarks g k (before ++ ['\uFE0F'])) := by
    rw [hcols1]; exact rowOk_withMarks hrow (by omega) hcT
  have hwidT : ((withMarks g k (before ++ ['\uFE0F'])).at k).width = 2 := by
    rw [(withMarks_keeps g k _ k).2.1]; exact hwid
  have hc1 :
    w1.getCell k w1.cursor.y =
      { g.at k with
        marks := before, width := 1 } :=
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
  obtain ⟨hgrid, hcur⟩ :=
    print_widen (k := k) (G := (withMarks g k (before ++ ['\uFE0F'])).at k)
      (printChar_id_of_ascii hfold1.ascii0 hfold1.ascii1 hve) hv0 hfold1.curX hfold1.pend hc1 rfl
      hcapb (glyphWidth_of_mem hbw (List.mem_append_right _ List.mem_cons_self)) (by omega)
      (by
        rw [hT]; exact Cell.ext rfl rfl hwid.symm rfl)
  have hgs1 :
    w1.cursor.y <
      (w1.putCell k w1.cursor.y ((withMarks g k (before ++ ['\uFE0F'])).at k)).grid.size := by
    rw [grid_size_putCell]; exact hy1
  have hgs2 :
    w1.cursor.y <
      ((w1.putCell k w1.cursor.y ((withMarks g k (before ++ ['\uFE0F'])).at k)).putCell (k + 1)
          w1.cursor.y (Cell.shadow ((withMarks g k (before ++ ['\uFE0F'])).at k))).grid.size := by
    rw [grid_size_putCell]; exact hgs1
  have hU :=
    cells_write_wide (y := w1.cursor.y) (k := k) hrowT
      (fun j hj => by
        rw [hfold1.curY, hfold1.cells j (by omega),
          at_withMarks_ne (narrowRow g k) k before j (by omega),
          at_withMarks_ne g k (before ++ ['\uFE0F']) j (by omega),
          at_narrowRow_ne (by omega) (by omega)])
      (by
        rcases hm.frontier with hz | hne
        · exact Or.inl hz
        · exact
            Or.inr
              (by
                rw [(withMarks_keeps g k _ (k - 1)).2.1]; exact hne))
      hy1
      (by
        rw [hfold1.curY, hfold1.rowLen]; omega)
      hwidT
  have hgcols : (w1.print '\uFE0F').cols = w1.cols := cols_print w1 _
  have hgpen : (w1.print '\uFE0F').pen = w1.pen := pen_print w1 _
  have hyy : P'.y = w1.cursor.y := hy.trans hfold1.curY.symm
  have hcur2 :
    (w1.print '\uFE0F').cursor.x = P'.x ∧
      (w1.print '\uFE0F').cursor.y = w1.cursor.y ∧
      (w1.print '\uFE0F').cursor.pending = P'.pending ∧
      (w1.print '\uFE0F').cursor.armed = P'.pending := by
    rw [hcur]
    rcases hadv with ⟨h2, hx', hp'⟩ | ⟨h2, hx', hp'⟩
    · rw [ite_eq_right (show ¬(k + 2 ≥ w1.cols) by omega)]
      exact ⟨hx'.symm, rfl, hp'.symm, hp'.symm⟩
    · rw [ite_eq_left (show k + 2 ≥ w1.cols by omega)]
      exact
        ⟨by
          show w1.cols - 1 = P'.x; rw [hx', hcols1], rfl, hp'.symm, hfold1.wrap.trans hp'.symm⟩
  have hm2 : Matches (w1.print '\uFE0F') P' (withMarks g k (before ++ ['\uFE0F'])) (k + 2) := by
    refine
      ⟨hcur2.1, hcur2.2.1.trans hyy.symm, hcur2.2.2.1, hcur2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
    · rw [hgpen, hp]; exact hfold1.pen
    · rw [Terminal.Vt.ps_print]; exact hfold1.ground
    · rw [Terminal.Vt.un_print]; exact hfold1.u8need
    · rw [ua_print]; exact hfold1.u8acc
    · rw [ins_print]; exact hfold1.ins
    · rw [wrap_print]; exact hfold1.wrap
    · rw [g0_print]; exact hfold1.ascii0
    · rw [g1_print]; exact hfold1.ascii1
    · rw [hyy, getRow_congr hgrid (hgcols.trans rfl) (hgpen.trans rfl), hgcols,
        size_getRow_mendRow _ _ hgs2, size_getRow_putCell_any _ _ _ _ hgs1,
        size_getRow_putCell_any _ _ _ _ hy1, hfold1.curY]
      exact hfold1.rowLen
    · rw [hyy, hgrid, grid_size_mendRow, grid_size_putCell, grid_size_putCell]; exact hy1
    · refine Or.inr ?_
      rw [show k + 2 - 1 = k + 1 by omega,
        at_withMarks_ne g k (before ++ ['\uFE0F']) (k + 1) (by omega), (hrow.pairs k).1 hwid]
      exact (show (0 : Nat) ≠ 2 by decide)
    · intro j hj
      rw [hyy, getCell_congr hgrid (hgcols.trans rfl) (hgpen.trans rfl)]
      exact hU j hj
  have hsh : (g.at (k + 1)).width = 0 := by
    rw [(hrow.pairs k).1 hwid]; rfl
  have haim : Aims g k (k + 2) P' := by
    refine Or.inr (Or.inr ⟨hsh, by omega, ?_⟩)
    rcases hadv with ⟨-, hx, hpd⟩ | ⟨hmar, hx, hpd⟩
    · exact Or.inl ⟨hx, hpd⟩
    · exact Or.inr ⟨by omega, hpd⟩
  have hfold2 :=
    marks_fold (Q := P') hrow (by omega) (by omega : k < w.cols) (by omega : k < k + 2) haim after
      (w1.print '\uFE0F') (before ++ ['\uFE0F'])
      (fun pre hp => by
        obtain ⟨t, ht⟩ := hp
        exact
          cellOk_of_prefix (ms := (before ++ ['\uFE0F']) ++ pre) (n := (g.at k).width) hc
            ⟨t, by
              rw [hsplit, ← ht]; simp⟩
            fun _ => (glyphWidth_of_mem hbw (by simp)).trans hwid.symm)
      (hgcols.trans hcols1) hm2
  rw [map_safeChar_id after
      (fun x hx =>
        hem x
          (by
            rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))),
    List.append_assoc, List.singleton_append, ← hsplit] at hfold2
  exact matches_row_congr (withMarks_own g hkg) hfold2

/-- **A narrow glyph VS16 widens, in the interior** (`k + 2 < cols`). -/
theorem step_vs16 {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit2 : k + 2 < w.cols)
    (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 1) (hpen : (g.at k).pen = P.pen) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := k + 2, pending := false }
      g (k + 2) :=
  step_vs16_gen hrow hm hPx hpend (by omega) hwid hbw hpen rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩)

/-- **A narrow glyph VS16 widens, whose shadow is the final column.** Row-exit: `x = cols - 1`
with `pending := true`, as `step_wide_margin` leaves it. -/
theorem step_vs16_margin {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hmar : w.cols ≤ k + 2) (hwid : (g.at k).width = 2) (hbw : charWidth (g.at k).base = 1)
    (hpen : (g.at k).pen = P.pen) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := w.cols - 1, pending := true }
      g (k + 2) :=
  step_vs16_gen hrow hm hPx hpend hfit hwid hbw hpen rfl rfl (Or.inr ⟨hmar, rfl, rfl⟩)

/-- **A cell of two columns, whichever way it is two columns wide**: a base of two columns with
its marks, which joins no flag before it (`hj`), or a base of one column VS16 widens. -/
theorem step_two_gen {w : Vt} {P P' : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hwid : (g.at k).width = 2) (hpen : (g.at k).pen = P.pen) (hy : P'.y = P.y)
    (hp : P'.pen = P.pen)
    (hadv :
      (k + 2 < w.cols ∧ P'.x = k + 2 ∧ P'.pending = false) ∨
        (w.cols ≤ k + 2 ∧ P'.x = w.cols - 1 ∧ P'.pending = true))
    (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k))) P' g (k + 2) := by
  rcases charWidth_of_glyphWidth_two (((hrow.cells k).width (by omega)).trans hwid) with h2 | h1
  · exact step_wide_marks_gen hrow hm hPx hpend hfit hwid h2 hpen hy hp hadv hj
  · exact step_vs16_gen hrow hm hPx hpend hfit hwid h1.1 hpen hy hp hadv

/-- **A cell of two columns, in the interior** (`k + 2 < cols`). -/
theorem step_two {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit2 : k + 2 < w.cols)
    (hwid : (g.at k).width = 2) (hpen : (g.at k).pen = P.pen)
    (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := k + 2, pending := false }
      g (k + 2) :=
  step_two_gen hrow hm hPx hpend (by omega) hwid hpen rfl rfl (Or.inl ⟨hfit2, rfl, rfl⟩) hj

/-- **A cell of two columns whose shadow is the final column.** Row-exit: `x = cols - 1` with
`pending := true`. -/
theorem step_two_margin {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hrow : RowOk w.cols g)
    (hm : Matches w P g k) (hPx : P.x = k) (hpend : P.pending = false) (hfit : k + 1 < w.cols)
    (hmar : w.cols ≤ k + 2) (hwid : (g.at k).width = 2) (hpen : (g.at k).pen = P.pen)
    (hj : w.joinsFlag (g.at k).base = false) :
    Matches (w.feed (cellText (g.at k)))
      { P with
        x := w.cols - 1, pending := true }
      g (k + 2) :=
  step_two_gen hrow hm hPx hpend hfit hwid hpen rfl rfl (Or.inr ⟨hmar, rfl, rfl⟩) hj

/-! ### The row fold's lemmas

The rungs above are one cell (or one pair) each; `rowAnsi_writes_row`, in
`Terminal.Proofs.Render.Grid`, folds them over the row. It rests on two structural facts
about `rowSlot`: it only ever *appends* to the byte accumulator, and its pen evolution
ignores the bytes already there. That lets the fold be peeled a cell at a time (or a pair at
a time for a wide glyph) with the receiver threaded through. -/

/-- `rowSlot` appends to the byte accumulator and its pen output ignores the bytes already
accumulated. -/
theorem rowSlot_split (B : Bytes) (p : Pen) (c : Cell) :
    (rowSlot (B, p) c).1 = B ++ (rowSlot ([], p) c).1 ∧
      (rowSlot (B, p) c).2 = (rowSlot ([], p) c).2 := by
  unfold rowSlot
  dsimp only
  by_cases hw : c.width == 0
  · rw [ite_eq_left hw, ite_eq_left hw]; exact ⟨by simp, rfl⟩
  · rw [ite_eq_right hw, ite_eq_right hw]
    by_cases hp : c.pen == p
    · rw [ite_eq_left hp, ite_eq_left hp]; exact ⟨by simp, rfl⟩
    · rw [ite_eq_right hp, ite_eq_right hp]; exact ⟨by simp [List.append_assoc], rfl⟩

/-- …and therefore so does the whole fold. -/
theorem rowSlot_fold_split :
    ∀ (cs : List Cell) (B : Bytes) (p : Pen),
      (cs.foldl rowSlot (B, p)).1 = B ++ (cs.foldl rowSlot ([], p)).1 ∧
        (cs.foldl rowSlot (B, p)).2 = (cs.foldl rowSlot ([], p)).2
  | [], B, p => ⟨by simp, rfl⟩
  | c :: cs, B, p => by
    rw [List.foldl_cons, List.foldl_cons]
    obtain ⟨hb, hpx⟩ := rowSlot_split B p c
    have h0 := rowSlot_fold_split cs (rowSlot (B, p) c).1 (rowSlot (B, p) c).2
    have h1 := rowSlot_fold_split cs (rowSlot ([], p) c).1 (rowSlot ([], p) c).2
    -- the one-step output is its own components (product eta), so `h0`/`h1` are about the
    -- same accumulators the goal folds over
    rw [show ((rowSlot (B, p) c).1, (rowSlot (B, p) c).2) = rowSlot (B, p) c from rfl] at h0
    rw [show ((rowSlot ([], p) c).1, (rowSlot ([], p) c).2) = rowSlot ([], p) c from rfl] at h1
    -- the pens after one step agree, so the two tails fold the same
    rw [hpx] at h0
    refine ⟨?_, ?_⟩
    · rw [h0.1, h1.1, hb, List.append_assoc]
    · rw [h0.2, h1.2]

/-- Peel the head of a `range`-indexed cell list: `g.at n` followed by the same shape at
`n + 1`. This is how the row walk advances one column without ever materializing
`g.toList`. -/
theorem range_map_cons (g : Row) (n m : Nat) (hm : 0 < m) :
    (List.range m).map (fun i => g.at (n + i)) =
      g.at n :: (List.range (m - 1)).map (fun i => g.at (n + 1 + i)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Nat.add_sub_cancel]
  congr 1
  apply List.map_congr_left
  intro i _
  show g.at (n + (i + 1)) = g.at (n + 1 + i)
  rw [show n + (i + 1) = n + 1 + i from by omega]

/-- The array fold `rowAnsi` runs is the fold over `g`'s cells read positionally, which is
the shape `paint_range` inducts on. -/
theorem foldl_rowSlot_range (g : Row) (acc : Bytes × Pen) :
    g.foldl rowSlot acc = ((List.range g.size).map (fun i => g.at i)).foldl rowSlot acc := by
  rw [← Array.foldl_toList]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < g.size := by simpa using h1
    rw [List.getElem_map, List.getElem_range]
    show g.toList[i] = g.at i
    unfold Row.at
    rw [Array.getElem_toList, Array.getD, dite_eq_left hi]
    rfl

/-- The optional `SGR` `rowSlot` emits before a cell whose pen differs from the one in
effect: either empty (pens match) or `penSgr`, and in both cases the receiver's pen ends at
the cell's. Wraps `step_pen` so the row walk need not case on the pen at every cell. -/
theorem pen_prefix_matches {w : Vt} {P : PaintState} {g : Row} {k : Nat} (hm : Matches w P g k)
    (c : Cell) :
    Matches (w.feed (if c.pen == P.pen then ([] : Bytes) else penSgr c.pen)) { P with pen := c.pen }
      g k := by
  by_cases hpe : c.pen == P.pen
  · rw [ite_eq_left hpe]
    rw [show (w.feed ([] : Bytes)) = w from rfl]
    rw [show ({ P with pen := c.pen } : PaintState) = P from by
        rw [beq_iff_eq] at hpe; rw [hpe]]
    exact hm
  · rw [ite_eq_right hpe]
    exact step_pen hm c.pen

/-! ### `rowSlot`'s output per cell shape, folding from empty bytes. -/

/-- A cell that takes a column writes its pen's `SGR` when the pen changes, then its text. -/
theorem rowSlot_eq_glyph (c : Cell) (p : Pen) (hw : c.width ≠ 0) :
    rowSlot ([], p) c = ((if c.pen == p then [] else penSgr c.pen) ++ cellText c, c.pen) := by
  unfold rowSlot
  dsimp only
  rw [ite_eq_right (show ¬(c.width == 0) = true from by simp [hw])]
  by_cases hpe : c.pen == p
  · rw [ite_eq_left hpe, ite_eq_left hpe]
  · rw [ite_eq_right hpe, ite_eq_right hpe]; simp

/-- A shadow writes nothing. -/
theorem rowSlot_eq_shadow (c : Cell) (B : Bytes) (p : Pen) (hw : c.width = 0) :
    rowSlot (B, p) c = (B, p) := by
  unfold rowSlot
  dsimp only
  rw [ite_eq_left (show (c.width == 0) = true from by simp [hw])]

/-! ### Column count is preserved across a cell's bytes (for the row walk's recursion). -/

theorem penSgr_cols {w : Vt} (p : Pen) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (w.feed (penSgr p)).cols = w.cols := by rw [penSgr_feed p hg hu]

theorem pen_prefix_cols {w : Vt} (c : Cell) (p : Pen) (hg : w.pstate = .ground)
    (hu : w.u8need = 0) :
    (w.feed (if c.pen == p then ([] : Bytes) else penSgr c.pen)).cols = w.cols := by
  by_cases hpe : c.pen == p
  · rw [ite_eq_left hpe]; rfl
  · rw [ite_eq_right hpe]; exact penSgr_cols c.pen hg hu

theorem cellText_cols {w : Vt} (c : Cell) (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (ha : w.u8acc = 0) : (w.feed (cellText c)).cols = w.cols := by
  rw [cellText_feed c hg hu ha, foldl_print_cols]
  exact cols_print w _

theorem utf8s_cols {w : Vt} (ms : List Char) (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (ha : w.u8acc = 0) : (w.feed (utf8s ms)).cols = w.cols := by
  rw [utf8s_feed ms hg hu ha, foldl_print_cols]

theorem foldl_print_quiet :
    ∀ (l : List Char) (w : Vt),
      w.pstate = .ground →
        w.u8need = 0 →
        w.u8acc = 0 →
        (l.foldl (fun w c => w.print (safeChar c)) w).pstate = .ground ∧
          (l.foldl (fun w c => w.print (safeChar c)) w).u8need = 0 ∧
          (l.foldl (fun w c => w.print (safeChar c)) w).u8acc = 0
  | [], w, hg, hu, ha => ⟨hg, hu, ha⟩
  | a :: l, w, hg, hu, ha => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := print_quiet (safeChar a) hg hu ha
    exact foldl_print_quiet l (w.print (safeChar a)) h1 h2 h3

theorem utf8s_quiet (ms : List Char) {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (ha : w.u8acc = 0) :
    (w.feed (utf8s ms)).pstate = .ground ∧
      (w.feed (utf8s ms)).u8need = 0 ∧ (w.feed (utf8s ms)).u8acc = 0 := by
  rw [utf8s_feed ms hg hu ha]; exact foldl_print_quiet ms w hg hu ha

/-! ### The cells a row holds back

The renderer holds back each regional indicator of two columns with no marks before a glyph whose
base is a regional indicator (`heldBack`): it paints the row with each such cell and its shadow
blank (`withHeld`), a row a repaint reproduces (`rowOk_withHeld`) that holds no cell back
(`joinless_withHeld`), and then writes each held cell at its column (`heldAnsi`). -/

/-- A row that holds no cell back (`heldBack`). -/
def Joinless (g : Row) : Prop := ∀ x, heldBack g x = false

/-- A cell is held back only before a glyph whose base is a regional indicator. -/
theorem heldBack_of_regional {row : Row} {x : Nat}
    (h : Ref.regional (row.at (x + 2)).base = false) : heldBack row x = false := by
  rw [heldBack_eq, h, Bool.and_false]

/-- No cell is held back within two columns of a row's end. -/
theorem heldBack_of_size_le {row : Row} {x : Nat} (h : row.size ≤ x + 2) :
    heldBack row x = false := by
  have hd : Ref.regional (row.at (x + 2)).base = false := by
    rw [at_of_size_le row (x + 2) h]
    decide
  exact heldBack_of_regional hd

/-- A cell held back is two columns wide. -/
theorem width_of_heldBack {row : Row} {x : Nat} (h : heldBack row x = true) :
    (row.at x).width = 2 := by
  rw [heldBack_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

/-- A cell held back has a regional indicator for its base. -/
theorem regional_of_heldBack {row : Row} {x : Nat} (h : heldBack row x = true) :
    Ref.regional (row.at x).base = true := by
  rw [heldBack_eq] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- A cell held back has no marks. -/
theorem marks_of_heldBack {row : Row} {x : Nat} (h : heldBack row x = true) :
    (row.at x).marks = [] := by
  rw [heldBack_eq] at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.2

/-- A cell not two columns wide is not held back. -/
theorem heldBack_of_width {row : Row} {x : Nat} (h : (row.at x).width ≠ 2) :
    heldBack row x = false := by
  cases hb : heldBack row x
  · rfl
  · exact absurd (width_of_heldBack hb) h

/-- `withHeld` keeps a row's length. -/
theorem size_withHeld (row : Row) : (withHeld row).size = row.size := by
  unfold withHeld
  exact Array.size_ofFn

/-- The cell `withHeld` holds at a column of the row: a blank of one column in the cell's pen where
the row holds the cell or the one before it back, else the cell. -/
theorem at_withHeld {row : Row} {x : Nat} (hx : x < row.size) :
    (withHeld row).at x =
      if heldBack row x || x != 0 && heldBack row (x - 1) then
        { base := ' ', marks := [], width := 1, pen := (row.at x).pen }
      else row.at x := by
  have hs : x < (withHeld row).size := by
    rw [size_withHeld]; exact hx
  show (withHeld row).getD x default = _
  rw [Array.getD, dite_eq_left hs]
  exact Array.getElem_ofFn hs

/-- A cell `withHeld` keeps. -/
theorem at_withHeld_of_false {row : Row} {x : Nat}
    (h : (heldBack row x || x != 0 && heldBack row (x - 1)) = false) :
    (withHeld row).at x = row.at x := by
  by_cases hx : x < row.size
  · rw [at_withHeld hx]
    exact
      ite_eq_right
        (by
          rw [h]; decide)
  · rw [at_of_size_le (withHeld row) x
        (by
          rw [size_withHeld]; omega),
      at_of_size_le row x (by omega)]

/-- A cell `withHeld` blanks. -/
theorem at_withHeld_of_true {row : Row} {x : Nat} (hx : x < row.size)
    (h : (heldBack row x || x != 0 && heldBack row (x - 1)) = true) :
    (withHeld row).at x = { base := ' ', marks := [], width := 1, pen := (row.at x).pen } := by
  rw [at_withHeld hx]
  exact ite_eq_left h

/-- A cell of `withHeld` other than one column wide is one `withHeld` keeps. -/
theorem kept_of_withHeld {row : Row} {x : Nat} (hw : ((withHeld row).at x).width ≠ 1) :
    (heldBack row x || x != 0 && heldBack row (x - 1)) = false := by
  cases hc : (heldBack row x || x != 0 && heldBack row (x - 1))
  · rfl
  · by_cases hs : x < row.size
    · rw [at_withHeld_of_true hs hc] at hw
      exact (hw rfl).elim
    · rw [at_of_size_le (withHeld row) x
          (by
            rw [size_withHeld]; omega)] at hw
      exact (hw rfl).elim

/-- **`withHeld` keeps a row one a repaint reproduces**: a held cell and its shadow become two
blanks of one column, and every other cell and pair stays. -/
theorem rowOk_withHeld {cols : Nat} {g : Row} (hrow : RowOk cols g) : RowOk cols (withHeld g) := by
  refine
    ⟨by
      rw [size_withHeld]; exact hrow.size, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x < g.size
    · rw [at_withHeld hx]
      split
      · exact ⟨emittable_space, fun _ => rfl, Nat.zero_le _, trivial⟩
      · exact hrow.cells x
    · rw [at_of_size_le (withHeld g) x
          (by
            rw [size_withHeld]; omega)]
      exact cellOk_default
  · refine ⟨fun h2 => ?_, fun h0 => ?_⟩
    · have hx :=
        kept_of_withHeld
          (by
            rw [h2]; decide)
      rw [at_withHeld_of_false hx] at h2 ⊢
      have hb : heldBack g x = false := (Bool.or_eq_false_iff.mp hx).1
      have h1 : (heldBack g (x + 1) || x + 1 != 0 && heldBack g (x + 1 - 1)) = false := by
        rw [heldBack_of_width (row := g) (x := x + 1)
            (by
              rw [(hrow.pairs x).1 h2]; exact (show (0 : Nat) ≠ 2 by decide)),
          Nat.add_sub_cancel, hb, Bool.and_false, Bool.or_false]
      rw [at_withHeld_of_false h1]
      exact (hrow.pairs x).1 h2
    · have hx :=
        kept_of_withHeld
          (by
            rw [h0]; decide)
      rw [at_withHeld_of_false hx] at h0
      obtain ⟨hne, h2⟩ := (hrow.pairs x).2 h0
      refine ⟨hne, ?_⟩
      have hb1 : heldBack g (x - 1) = false := by
        have h := (Bool.or_eq_false_iff.mp hx).2
        rw [show (x != 0) = true from bne_iff_ne.mpr hne, Bool.true_and] at h
        exact h
      have h1 : (heldBack g (x - 1) || x - 1 != 0 && heldBack g (x - 1 - 1)) = false := by
        rw [hb1, Bool.false_or]
        by_cases hx1 : x - 1 = 0
        · rw [hx1, show (0 != 0) = false from rfl, Bool.false_and]
        · have hw2 : (g.at (x - 1 - 1)).width ≠ 2 := by
            intro h22
            have hsh := (hrow.pairs (x - 1 - 1)).1 h22
            rw [show x - 1 - 1 + 1 = x - 1 by omega] at hsh
            rw [hsh] at h2
            exact absurd h2 (show (0 : Nat) ≠ 2 by decide)
          rw [heldBack_of_width hw2, Bool.and_false]
      rw [at_withHeld_of_false h1]
      exact h2

/-- **`withHeld` holds no cell back**: a cell it keeps held back in it would be held back in the
row, and so blank in it. -/
theorem joinless_withHeld (g : Row) : Joinless (withHeld g) := by
  intro x
  by_cases hs : x + 2 < g.size
  · cases hx : (heldBack g x || x != 0 && heldBack g (x - 1))
    · cases hx2 : (heldBack g (x + 2) || x + 2 != 0 && heldBack g (x + 2 - 1))
      · rw [heldBack_eq, at_withHeld_of_false hx, at_withHeld_of_false hx2, ← heldBack_eq]
        exact (Bool.or_eq_false_iff.mp hx).1
      · refine heldBack_of_regional ?_
        rw [at_withHeld_of_true hs hx2]
        exact (show Ref.regional ' ' = false by decide)
    · refine heldBack_of_width ?_
      rw [at_withHeld_of_true (by omega) hx]
      exact (show (1 : Nat) ≠ 2 by decide)
  · exact
      heldBack_of_size_le
        (by
          rw [size_withHeld]; omega)

/-- **A held cell has no regional indicator of two columns with no marks two columns left of it in
`withHeld`**: the row would hold that cell back too, and `withHeld` blank it. -/
theorem withHeld_before_held {g : Row} {x : Nat} (hx : heldBack g x = true) (h2 : 2 ≤ x)
    (hw : ((withHeld g).at (x - 2)).width = 2)
    (hr : Ref.regional ((withHeld g).at (x - 2)).base = true)
    (hmk : ((withHeld g).at (x - 2)).marks = []) : False := by
  have hxs : x < g.size := by
    by_cases hlt : x < g.size
    · exact hlt
    · have hd := width_of_heldBack hx
      rw [at_of_size_le g x (by omega)] at hd
      exact absurd hd (by decide)
  have hH : (heldBack g (x - 2) || x - 2 != 0 && heldBack g (x - 2 - 1)) = false := by
    cases hc : (heldBack g (x - 2) || x - 2 != 0 && heldBack g (x - 2 - 1))
    · rfl
    · rw [at_withHeld_of_true (by omega) hc] at hw
      exact absurd hw (show (1 : Nat) ≠ 2 by decide)
  rw [at_withHeld_of_false hH] at hw hr hmk
  have hb := (Bool.or_eq_false_iff.mp hH).1
  rw [heldBack_eq, hw, hr, hmk, show x - 2 + 2 = x by omega,
    show ((g.at x).width != 0) = true from
      bne_iff_ne.mpr
        (by
          rw [width_of_heldBack hx]; decide),
    regional_of_heldBack hx] at hb
  exact absurd hb (by decide)

end Terminal.Render
