module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Rows
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Conform.Screen

/-! # The print probe reads the wait

Whether the cursor waits to wrap (`Vt.cursorWaits`) is what a print tells of it (`Ref.pends`): on
a live state between sequences, on a terminal two columns wide or more, a character printed under
autowrap with insert mode off lands on the cursor's cell exactly when the cursor does not wait at
the last column (`cursorWaits_pends`). -/

namespace Terminal.Vt.Pends

open Terminal.Render

/-! ## The probe's bytes -/

/-- The probe of `Ref.pends`: DECAWM on, IRM off, then `ch`. -/
def probeI (ch : Char) : List UInt8 :=
  Vt.Ref.Seq.bytes (.set .wrap true) ++ [0x1B, 0x5B, 0x34, 0x6C] ++ Vt.Ref.Seq.bytes (.print ch)

theorem wrap_bytes : Vt.Ref.Seq.bytes (.set .wrap true) = Render.modeSet 7 true := by decide +kernel

theorem irm_bytes :
    ([0x1B, 0x5B, 0x34, 0x6C] : List UInt8) = csiNum 4 (if false then 0x68 else 0x6C) := by
  decide +kernel

theorem print_bytes (ch : Char) (hch : ch = 'A' ∨ ch = 'B') :
    Vt.Ref.Seq.bytes (.print ch) = [ch.toNat.toUInt8] := by
  rcases hch with rfl | rfl <;> decide +kernel

theorem boundary {v : Vt} (hb : v.atBoundary = true) : v.pstate = .ground ∧ v.u8need = 0 := by
  unfold Vt.atBoundary at hb
  simpa using hb

/-- The state the probe's character is printed on. -/
def probed (v : Vt) : Vt :=
  {
    { v with
      modes := { v.modes with wrap := true }, last := none } with
    modes :=
      {
        ({ v with
              modes := { v.modes with wrap := true }, last := none } :
            Vt).modes with
        insert := false },
    last := none }

theorem probeI_feed (v : Vt) (hb : v.atBoundary = true) (ch : Char) (hch : ch = 'A' ∨ ch = 'B') :
    v.feed (probeI ch) = (probed v).print ch := by
  have hg := (boundary hb).1
  have hu := (boundary hb).2
  have h1 : (0x20 : UInt8) ≤ ch.toNat.toUInt8 := by rcases hch with rfl | rfl <;> decide
  have h2 : ch.toNat.toUInt8 < 0x7F := by rcases hch with rfl | rfl <;> decide
  unfold probeI
  rw [feed_append, feed_append, wrap_bytes, wrap_feed_eq true hg hu, irm_bytes,
    irm_feed_eq false ?_ ?_, print_bytes ch hch, Conform.print_feed _ h1 h2 ?_ ?_]
  · unfold Vt.acceptChar
    rcases hch with rfl | rfl <;> rfl
  all_goals
    first
    | exact hg
    | exact hu

/-- `Ref.pends Vt.feed Vt.colCount Vt.cursorPos Vt.getRow`, written out. -/
def pendsT (v : Vt) : Bool :=
  let x := v.cursor.x
  let y := v.cursor.y
  let c := if ((v.getRow y).getD x default).base = 'A' then 'B' else 'A'
  let w :=
    v.feed
      (Vt.Ref.Seq.bytes (.set .wrap true) ++ Vt.Ref.csi [4] 0x6C ++ Vt.Ref.Seq.bytes (.print c))
  x + 1 == v.cols && ((w.getRow y).getD x default).base != c

/-! ### A row's repair keeps a base or blanks it -/

theorem mendAt_base (row : Row) (z x : Nat) :
    ((row.mendAt z).at x).base = (row.at x).base ∨ ((row.mendAt z).at x).base = ' ' := by
  by_cases hz : x = z
  · subst hz
    by_cases hx : x < row.size
    · cases hh : row.halfPair x
      · by_cases hw : (row.at x).width = 0
        · right
          rw [mendAt_self_shadow row x hx hh hw]
          rfl
        · left
          rw [mendAt_self_id row x hh hw]
      · right
        rw [mendAt_self_blank row x hx hh]
        rfl
    · left
      have he : row.mendAt x = row := by
        unfold Row.mendAt
        split
        · simp [Array.setIfInBounds, hx]
        · split
          · simp [Array.setIfInBounds, hx]
          · rfl
      rw [he]
  · left
    rw [mendAt_ne row z x hz]

theorem mendAt_keeps (row : Row) (z x : Nat) (b : Char)
    (h : (row.at x).base = b ∨ (row.at x).base = ' ') :
    ((row.mendAt z).at x).base = b ∨ ((row.mendAt z).at x).base = ' ' := by
  rcases mendAt_base row z x with e | e
  · rw [e]
    exact h
  · exact Or.inr e

theorem mendNear_base (row : Row) (z x : Nat) :
    ((row.mendNear z).at x).base = (row.at x).base ∨ ((row.mendNear z).at x).base = ' ' := by
  unfold Row.mendNear
  exact
    mendAt_keeps _ _ _ _
      (mendAt_keeps _ _ _ _ (mendAt_keeps _ _ _ _ (mendAt_keeps _ _ _ _ (Or.inl rfl))))

/-! ### A narrow print, reduced to its write -/

theorem printChar_AB (u : Vt) (ch : Char) (hch : ch = 'A' ∨ ch = 'B') : u.printChar ch = ch := by
  unfold Vt.printChar
  rcases hch with rfl | rfl <;> split <;> decide +kernel

theorem charWidth_AB (ch : Char) (hch : ch = 'A' ∨ ch = 'B') : charWidth ch = 1 := by
  rcases hch with rfl | rfl <;> decide +kernel

theorem csi4_bytes : Vt.Ref.csi [4] 0x6C = [0x1B, 0x5B, 0x34, 0x6C] := by decide +kernel

theorem getRow_withLast (w : Vt) (l : Option Char) (y : Nat) :
    Vt.getRow { w with last := l } y = w.getRow y := rfl

theorem getRow_printAdvance (P : Vt) (w j : Nat) : (P.printAdvance w).getRow j = P.getRow j := by
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

/-- A narrow print with insert mode off writes one cell at the cursor its wrap leaves, and
repairs the row. -/
theorem print_getRow {u : Vt} {ch : Char} (hpc : u.printChar ch = ch) (hw : charWidth ch = 1)
    (hins : u.modes.insert = false) (j : Nat) :
    (u.print ch).getRow j =
      ((u.printWrap.putCell u.printWrap.cursor.x u.printWrap.cursor.y
                { base := ch, marks := [], width := 1, pen := u.printWrap.pen }).mendRow
            u.printWrap.cursor.x u.printWrap.cursor.y).getRow
        j := by
  unfold Vt.print
  simp only [hpc, hw]
  rw [ite_eq_right
      (by
        rw [joinsFlag_of_regional
            (regional_of_width
              (by
                rw [hw]; decide))];
        decide)]
  have h4 :
    ∀ (w : Vt) (c : Char),
      w.printPut c 1 =
        (w.putCell w.cursor.x w.cursor.y
              { base := c, marks := [], width := 1, pen := w.pen }).mendRow
          w.cursor.x w.cursor.y := by
    intro w c
    unfold Vt.printPut
    dsimp only
    rw [ite_eq_right (by simp), ite_eq_right (by decide)]
  rw [Conform.printWideWrap_one,
    Conform.printShift_off (v := u.printWrap)
      (by
        rw [Conform.printWrap_modes]; exact hins),
    h4, getRow_withLast, getRow_unpadAbove, getRow_printAdvance]

/-- The write and its repair leave each other column of every row its base, or a blank. -/
theorem write_base (s : Vt) (cell : Cell) (y x : Nat) (hx : x ≠ s.cursor.x) :
    ((((s.putCell s.cursor.x s.cursor.y cell).mendRow s.cursor.x s.cursor.y).getRow y).getD x
            default).base =
        ((s.getRow y).getD x default).base ∨
      ((((s.putCell s.cursor.x s.cursor.y cell).mendRow s.cursor.x s.cursor.y).getRow y).getD x
            default).base =
        ' ' := by
  rw [mendRow_eq, putCell_eq]
  unfold Vt.getRow
  dsimp only
  by_cases hy : y = s.cursor.y
  · subst hy
    by_cases hs : s.cursor.y < s.grid.size
    · simp only [getD_setIfInBounds', Array.size_setIfInBounds, hs, and_self, ite_true]
      have :=
        mendNear_base
          ((s.grid.getD s.cursor.y (blankRow s.cols s.pen)).setIfInBounds s.cursor.x cell)
          s.cursor.x x
      unfold Row.at at this
      rw [getD_set_ne _ _ _ _ _ hx] at this
      exact this
    · simp only [getD_setIfInBounds', Array.size_setIfInBounds, hs, and_false, ite_false, true_or]
  · simp only [getD_setIfInBounds', Array.size_setIfInBounds, hy, false_and, ite_false, true_or]

/-- A line feed leaves the cursor's row its base at each column, or a blank: a scroll blanks the
region's last row. -/
theorem lineFeed_base (s : Vt) (x : Nat) (hbot : s.bot < s.grid.size) (hx : x < s.cols) :
    ((s.lineFeed.getRow s.cursor.y).getD x default).base =
        ((s.getRow s.cursor.y).getD x default).base ∨
      ((s.lineFeed.getRow s.cursor.y).getD x default).base = ' ' := by
  by_cases h : s.cursor.y = s.bot
  · right
    have e : s.lineFeed.getRow s.cursor.y = blankRow s.cols s.pen := by
      unfold Vt.lineFeed Vt.clearPending
      dsimp only
      rw [ite_eq_left (by simp [h]), Vt.scrollUp, Conform.getRow_scrollUpIn]
      dsimp only
      rw [ite_eq_left (by exact ⟨h, hbot⟩)]
    rw [e]
    have hb := at_blankRow s.cols s.pen x
    unfold Row.at at hb
    rw [hb, ite_eq_left hx]
    rfl
  · left
    have e : s.lineFeed.getRow s.cursor.y = s.getRow s.cursor.y := by
      unfold Vt.lineFeed Vt.clearPending
      dsimp only
      rw [ite_eq_right (by simp [h])]
      split <;> rfl
    rw [e]

theorem getRow_setEnd (w : Vt) (y : Nat) (e : End) (j : Nat) :
    (w.setEnd y e).getRow j = w.getRow j := rfl

/-- A CR and LF leave the cursor at the start of a row with nothing pending (`crlf_cursor`). -/
theorem crlf_cursor' (u : Vt) :
    u.carriageReturn.lineFeed.cursor.x = 0 ∧ u.carriageReturn.lineFeed.cursor.pending = false := by
  unfold Vt.carriageReturn Vt.lineFeed Vt.clearPending Vt.scrollUp Vt.scrollUpIn
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- A wrap leaves the cursor at the start of a row with nothing pending (`wrapEnding_cursor`). -/
theorem wrapEnding_cursor' (u : Vt) (e : End) :
    (u.wrapEnding e).cursor.x = 0 ∧ (u.wrapEnding e).cursor.pending = false := by
  unfold Vt.wrapEnding
  split
  · split
    · exact crlf_cursor' u
    · exact ⟨rfl, rfl⟩
  · split
    · exact crlf_cursor' u
    · exact crlf_cursor' u

/-- A wrap leaves the cursor's row its base at each column, or a blank: a scroll blanks the
region's last row, and how a row ends is not its cells. -/
theorem wrapEnding_base (s : Vt) (e : End) (x : Nat) (hbot : s.bot < s.grid.size)
    (hx : x < s.cols) :
    (((s.wrapEnding e).getRow s.cursor.y).getD x default).base =
        ((s.getRow s.cursor.y).getD x default).base ∨
      (((s.wrapEnding e).getRow s.cursor.y).getD x default).base = ' ' := by
  have hl := lineFeed_base s.carriageReturn x hbot hx
  unfold Vt.wrapEnding
  split
  · split
    · rw [getRow_setEnd]
      exact hl
    · rename_i h _
      right
      rw [Conform.getRow_scrollUpPush]
      unfold Vt.carriageReturn
      dsimp only
      rw [ite_eq_left (by exact ⟨by simpa using h, hbot⟩)]
      have hb := at_blankRow s.cols s.pen x
      unfold Row.at at hb
      rw [hb, ite_eq_left hx]
      rfl
  · split
    · rw [getRow_setEnd]
      exact hl
    · exact hl

/-- A base that a write keeps or blanks, from one a line feed kept or blanked, is not a character
that is neither the first nor a blank. -/
theorem ne_of_keeps {a b o c : Char} (h1 : a = b ∨ a = ' ') (h2 : b = o ∨ b = ' ') (ho : o ≠ c)
    (hs : c ≠ ' ') : a ≠ c := by
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · exact ho
    · exact fun h => hs h.symm
  · exact fun h => hs h.symm

/-! ### The probe on a live state -/

/-- **On a state whose grid and rows are whole, two columns wide or more, between sequences, the
probe reads the wait**: `Good` and `Renderable`, which every live state has. -/
theorem pendsT_good (v : Vt) (hb : v.atBoundary = true) (hg : Good v) (hr : Renderable v)
    (hc : 2 ≤ v.cols) : pendsT v = v.cursor.armed := by
  have hgrid : v.grid.size = v.rows := hr.main.1
  have hrow : (v.getRow v.cursor.y).size = v.cols := (rowOk_getRow hr v.cursor.y).size
  have hx := hg.curX
  have hy := hg.curY
  unfold pendsT
  dsimp only
  generalize hch :
    (if ((v.getRow v.cursor.y).getD v.cursor.x default).base = 'A' then 'B' else 'A') = c
  have hcAB : c = 'A' ∨ c = 'B' := by
    rw [← hch]
    split <;> simp
  have hcne : ((v.getRow v.cursor.y).getD v.cursor.x default).base ≠ c := by
    rw [← hch]
    split
    · rename_i h
      rw [h]
      decide
    · rename_i h
      exact h
  have hsp : c ≠ ' ' := by rcases hcAB with rfl | rfl <;> decide
  rw [show
      Vt.Ref.Seq.bytes (.set .wrap true) ++ Vt.Ref.csi [4] 0x6C ++ Vt.Ref.Seq.bytes (.print c) =
        probeI c
      by
      rw [csi4_bytes]; rfl,
    probeI_feed v hb c hcAB]
  have hpc : (probed v).printChar c = c := printChar_AB _ c hcAB
  have hw : charWidth c = 1 := charWidth_AB c hcAB
  have hins : (probed v).modes.insert = false := rfl
  rw [print_getRow hpc hw hins]
  cases ha : v.cursor.armed
  · have hpw : (probed v).printWrap = (probed v).clearPending := by
      unfold Vt.printWrap
      rw [ite_eq_right (by simp [probed, ha])]
    rw [hpw, show (probed v).clearPending.cursor.x = v.cursor.x from rfl,
      show (probed v).clearPending.cursor.y = v.cursor.y from rfl]
    have e :=
      getCell_write_mendRow_narrow (probed v).clearPending v.cursor.x v.cursor.y
        { base := c, marks := [], width := 1, pen := (probed v).clearPending.pen } rfl
        (by
          show v.cursor.y < v.grid.size; omega)
        (by
          show v.cursor.x < (v.getRow v.cursor.y).size; omega)
    unfold Vt.getCell at e
    rw [e]
    simp
  · have hx1 : v.cursor.x + 1 = v.cols := hg.pendX (hg.armHeld ha)
    have hpw : (probed v).printWrap = (probed v).wrapEnding .soft := by
      unfold Vt.printWrap
      rw [ite_eq_left (by simp [probed, ha]),
        ite_eq_left (show (probed v).modes.wrap = true from rfl)]
    rw [hpw]
    have hx0 : v.cursor.x ≠ ((probed v).wrapEnding .soft).cursor.x := by
      rw [(wrapEnding_cursor' (probed v) .soft).1]
      omega
    have h1 :=
      write_base ((probed v).wrapEnding .soft)
        { base := c, marks := [], width := 1, pen := ((probed v).wrapEnding .soft).pen } v.cursor.y
        v.cursor.x hx0
    have h2 :
      ((((probed v).wrapEnding .soft).getRow v.cursor.y).getD v.cursor.x default).base =
          ((v.getRow v.cursor.y).getD v.cursor.x default).base ∨
        ((((probed v).wrapEnding .soft).getRow v.cursor.y).getD v.cursor.x default).base = ' ' :=
      wrapEnding_base (probed v) .soft v.cursor.x
        (by
          show v.bot < v.grid.size; have := hg.botLt; omega)
        (by
          show v.cursor.x < v.cols; omega)
    have hres := ne_of_keeps h1 h2 hcne hsp
    have hx1' : (v.cursor.x + 1 == v.cols) = true := by simp [hx1]
    rw [hx1', Bool.true_and]
    exact bne_iff_ne.mpr hres

/-- **On a live state, between sequences, on a terminal two columns wide or more, the probe reads
the wait.** -/
theorem pendsT_live (v : Vt) (hv : LiveReachableVt v) (hb : v.atBoundary = true) (hc : 2 ≤ v.cols) :
    pendsT v = v.cursor.armed :=
  pendsT_good v hb (good_of_liveReachable hv) (renderable_of_liveReachable hv) hc

/-- **On a live state, between sequences, on a terminal two columns wide or more, the cursor waits
to wrap exactly when the print probe says it waits** (`Ref.pends`). -/
theorem cursorWaits_pends (v : Vt) (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    (hc : 2 ≤ v.colCount) :
    v.cursorWaits = Ref.pends Vt.feed Vt.colCount Vt.cursorPos Vt.getRow v :=
  (pendsT_live v hv hb hc).symm

end Terminal.Vt.Pends
