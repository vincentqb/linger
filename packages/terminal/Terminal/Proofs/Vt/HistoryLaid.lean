module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Relaid
import all Terminal.Proofs.Vt.Judged

/-! # A live terminal's history is laid out, no wider than a screen, and its ends judged

A row output pushes onto the history is a row of the screen, which the emulator lays out as the
spec's widths lay glyphs out (`laid_of_rowOk`), as wide as the screen, at most 1000 cells; a
resize pushes the screen's top rows and drops the history's newest; `ED 3` and RIS empty it; and
the door's states are fits, which lay every row out (`laidOut_fit`), of a history the door holds
to 1000 cells (`ofDecoded_narrow`). So every state a live session can hold has its history laid
out and narrow (`historyRows_of_liveReachable`) and its ends judged (`judged_of_liveReachable`),
and is its own fit (`fit_of_renderable`): what a live emulator saves loads as itself
(`quiesce_decodable`). -/

namespace Terminal.Vt

/-! ## Rows a ring holds -/

/-- A row of a ring's history after a push is one it held, or the one pushed. -/
theorem ring_mem_push {r : Ring} {row x : Row} {e : End} (h : x ∈ (r.push row e).toList) :
    x ∈ r.toList ∨ x = row := by
  rw [ring_mem_toList] at h
  unfold Ring.push at h
  split at h
  · split at h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      exact h.imp_left ring_mem_toList.2
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      exact h
  · simp only [Array.toList_setIfInBounds] at h
    exact (List.mem_or_eq_of_mem_set h).imp_left ring_mem_toList.2

/-- A row of a ring's history after rows are pushed is one it held, or one of those pushed. -/
theorem ring_mem_pushAll {r : Ring} {rows : List (Row × End)} {x : Row}
    (h : x ∈ (r.pushAll rows).toList) : x ∈ r.toList ∨ ∃ e, (x, e) ∈ rows := by
  induction rows generalizing r with
  | nil => exact .inl h
  | cons p rows ih =>
    rw [Ring.pushAll_cons] at h
    rcases ih h with h | ⟨e, he⟩
    · rcases ring_mem_push h with h | h
      · exact .inl h
      · exact
          .inr
            ⟨p.2, by
              rw [h]; exact List.mem_cons_self⟩
    · exact .inr ⟨e, List.mem_cons_of_mem _ he⟩

/-- A ring that drops its newest rows holds no row it did not. -/
theorem ring_mem_dropNewest {r : Ring} {p : Nat} {x : Row} (h : x ∈ (r.dropNewest p).toList) :
    x ∈ r.toList := by
  unfold Ring.dropNewest at h
  split at h
  · exact h
  · rw [ring_mem_toList] at h
    simp only at h
    exact List.mem_of_mem_take h

/-- An empty ring holds no row. -/
theorem ring_not_mem_empty (x : Row) : x ∉ ({} : Ring).toList := by simp [Ring.toList]

/-! ## The bound on a screen's width -/

/-- An operation that keeps the screen's size keeps it at most 1000 columns. -/
theorem colsLe_of_dims {v w : Vt} (hd : dims w = dims v) (hc : v.cols ≤ 1000) : w.cols ≤ 1000 :=
  Nat.le_trans (Nat.le_of_eq (congrArg Prod.fst hd)) hc

/-- …and so does one that keeps every field off the screen. -/
theorem colsLe_of_off {v w : Vt} (ho : offScreen w = offScreen v) (hc : v.cols ≤ 1000) :
    w.cols ≤ 1000 := Nat.le_trans (Nat.le_of_eq (congrArg OffScreen.cols ho)) hc

/-- A row of a screen at most 1000 columns wide is at most 1000 cells. -/
theorem narrow_of_rowOk {cols : Nat} {row : Row} (h : RowOk cols row) (hc : cols ≤ 1000) :
    row.size ≤ 1000 := Nat.le_trans (Nat.le_of_eq h.size) hc

/-! ## The invariant -/

/-- **Every row of a terminal's history is laid out** as the spec's widths lay glyphs out
(`Ref.laid`), **and is at most 1000 cells**, as wide as the widest screen (`clampDim`). A
structure, so that an invariant of the history that needs it can extend it. -/
structure HistoryRows (v : Vt) : Prop where
  /-- Each row of the history is laid out. -/
  laid : ∀ r ∈ v.sb.toList, Ref.laid r = true
  /-- Each row of the history is at most 1000 cells: the history keeps a row at the width of the
  screen it left. -/
  narrow : ∀ r ∈ v.sb.toList, r.size ≤ 1000

namespace HistoryRows

/-- A history each of whose rows is one of a laid-out history's, or is laid out and at most 1000
cells, is laid out. -/
theorem of_mem {v w : Vt} (hh : HistoryRows v)
    (hm : ∀ r ∈ w.sb.toList, r ∈ v.sb.toList ∨ (Ref.laid r = true ∧ r.size ≤ 1000)) :
    HistoryRows w :=
  ⟨fun r hr => (hm r hr).elim (hh.laid r) And.left, fun r hr =>
    (hm r hr).elim (hh.narrow r) And.right⟩

/-- An operation that keeps the history keeps it laid out. -/
theorem of_sb {v w : Vt} (hh : HistoryRows v) (hsb : w.sb = v.sb) : HistoryRows w :=
  hh.of_mem fun _ hr => .inl (hsb ▸ hr)

/-- An operation that keeps the history's rows, changing at most how they end, keeps it laid
out. -/
theorem of_like {v w : Vt} (hh : HistoryRows v) (hsb : w.sb.Like v.sb) : HistoryRows w :=
  hh.of_mem fun _ hr =>
    .inl
      (by
        rw [← hsb.toList]; exact hr)

/-- An empty history is laid out. -/
theorem of_empty {w : Vt} (hsb : w.sb = {}) : HistoryRows w :=
  ⟨fun r hr => absurd (hsb ▸ hr) (ring_not_mem_empty r), fun r hr =>
    absurd (hsb ▸ hr) (ring_not_mem_empty r)⟩

/-- Pushing a laid-out row of at most 1000 cells keeps the history laid out. -/
theorem push {v w : Vt} (hh : HistoryRows v) {row : Row} {e : End} (hrow : Ref.laid row = true)
    (hsize : row.size ≤ 1000) (hsb : w.sb = v.sb.push row e) : HistoryRows w :=
  hh.of_mem fun r hr => by
    rw [hsb] at hr
    rcases ring_mem_push hr with hr | hr
    · exact .inl hr
    · exact .inr (hr ▸ And.intro hrow hsize)

/-- …and so does a step whose history holds the rows of such a push, however they end. -/
theorem push_like {v w : Vt} (hh : HistoryRows v) {row : Row} {e : End} (hrow : Ref.laid row = true)
    (hsize : row.size ≤ 1000) (hsb : w.sb.Like (v.sb.push row e)) : HistoryRows w :=
  hh.of_mem fun r hr => by
    rw [hsb.toList] at hr
    rcases ring_mem_push hr with hr | hr
    · exact .inl hr
    · exact .inr (hr ▸ And.intro hrow hsize)

/-- Rule A keeps the history laid out. -/
theorem unpadAbove {v : Vt} (hh : HistoryRows v) (y : Nat) (on : Bool) :
    HistoryRows (v.unpadAbove y on) := hh.of_like (like_unpadAbove v y on)

/-- The end of a print keeps the history laid out, whatever character it keeps for REP. -/
theorem printEnd {u : Vt} {l : Option Char} (hh : HistoryRows u) :
    HistoryRows { u.unpadAbove u.cursor.y with last := l } :=
  (hh.unpadAbove u.cursor.y true).of_sb rfl

/-- Dropping a pending wrap keeps the history laid out. -/
theorem clearPending {v : Vt} (hh : HistoryRows v) : HistoryRows v.clearPending := hh.of_sb rfl

/-- Steps that keep both invariants and the screen's size keep the history laid out over a
list. -/
theorem foldl {α : Type} {f : Vt → α → Vt}
    (hf : ∀ w a, Renderable w → HistoryRows w → w.cols ≤ 1000 → HistoryRows (f w a))
    (hg : ∀ w a, Renderable w → Renderable (f w a)) (hd : ∀ w a, dims (f w a) = dims w) (l : List α)
    {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) :
    HistoryRows (l.foldl f v) := by
  induction l generalizing v with
  | nil => exact hh
  | cons a l ih => exact ih (hg v a h) (hf v a h hh hc) (colsLe_of_dims (hd v a) hc)

/-- Steps that keep the history keep it laid out over a list. -/
theorem foldl_sb {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, (f w a).sb = w.sb) (l : List α) {v : Vt}
    (hh : HistoryRows v) : HistoryRows (l.foldl f v) := hh.of_sb (Pushes.sb_foldl hf l v)

/-! ### The scrolls -/

/-- A scroll up pushes the screen's row it evicts, which the emulator lays out, as wide as the
screen, or keeps the history's rows, changing at most how they end. -/
theorem scrollUpPush {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (t b : Nat) (a : Bool) (e : End) : HistoryRows (v.scrollUpPush t b a e) := by
  have hl := like_scrollUpPush v t b a e
  by_cases hp : (t == 0 && v.altGrid.isNone && a) = true
  · rw [ite_eq_left hp] at hl
    exact hh.push_like (laid_of_rowOk (rowOk_getRow h t)) (narrow_of_rowOk (rowOk_getRow h t) hc) hl
  · rw [ite_eq_right hp] at hl
    exact hh.of_like hl

theorem scrollUpIn {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (t b : Nat)
    (a : Bool) : HistoryRows (v.scrollUpIn t b a) := scrollUpPush h hh hc t b a _

theorem scrollUp {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) :
    HistoryRows v.scrollUp := scrollUpIn h hh hc _ _ _

theorem scrollDown {v : Vt} (hh : HistoryRows v) : HistoryRows v.scrollDown :=
  hh.of_like (Pushes.like_scrollDown v)

theorem lineFeed {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) :
    HistoryRows v.lineFeed := by
  have hr := renderable_clearPending h
  have hhc : HistoryRows v.clearPending := hh.of_sb rfl
  unfold Vt.lineFeed
  dsimp only
  split
  · exact scrollUp hr hhc hc
  · split
    · exact hhc.of_sb rfl
    · exact hhc

theorem reverseIndex {v : Vt} (hh : HistoryRows v) : HistoryRows v.reverseIndex :=
  hh.of_like (like_reverseIndex v)

theorem insertLines {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.insertLines n) :=
  hh.of_like (like_insertLines v n)

theorem deleteLines {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.deleteLines n) :=
  hh.of_like (like_deleteLines v n)

/-! ### The operations that keep the history -/

theorem backspace {v : Vt} (hh : HistoryRows v) : HistoryRows v.backspace :=
  hh.of_sb (Pushes.sb_backspace v)

theorem tab {v : Vt} (hh : HistoryRows v) : HistoryRows v.tab := hh.of_sb (Pushes.sb_tab v)

theorem backTab {v : Vt} (hh : HistoryRows v) : HistoryRows v.backTab :=
  hh.of_sb (Pushes.sb_backTab v)

theorem moveTo {v : Vt} (hh : HistoryRows v) (x y : Nat) : HistoryRows (v.moveTo x y) :=
  hh.of_sb (Pushes.sb_moveTo v x y)

theorem eraseLine {v : Vt} (hh : HistoryRows v) (m : Nat) : HistoryRows (v.eraseLine m) :=
  hh.of_like (Pushes.like_eraseLine v m)

/-- An erase of the screen keeps the history, or, for `ED 3`, empties it. -/
theorem eraseScreen {v : Vt} (hh : HistoryRows v) (m : Nat) : HistoryRows (v.eraseScreen m) := by
  by_cases hm : m = 3
  · exact
      of_empty
        (by
          rw [frame_eraseScreen]; simp [hm])
  · exact hh.of_like (Pushes.like_eraseScreen v m hm)

theorem deleteChars {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.deleteChars n) :=
  hh.of_like (Pushes.like_deleteChars v n)

theorem insertChars {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.insertChars n) :=
  hh.of_like (Pushes.like_insertChars v n)

theorem eraseChars {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.eraseChars n) :=
  hh.of_like (Pushes.like_eraseChars v n)

theorem applySgr {v : Vt} (hh : HistoryRows v) (ps : List (Nat × Bool)) :
    HistoryRows (v.applySgr ps) := hh.of_sb (Pushes.sb_applySgr v ps)

theorem setModes {v : Vt} (hh : HistoryRows v) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    HistoryRows (v.setModes priv ps on) := hh.of_sb (Pushes.sb_setModes v priv ps on)

theorem restoreMode {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.restoreMode n) :=
  hh.of_sb (Pushes.sb_restoreMode v n)

theorem saveMode {v : Vt} (hh : HistoryRows v) (n : Nat) : HistoryRows (v.saveMode n) :=
  hh.of_sb (Pushes.sb_saveMode v n)

theorem oscFinish {v : Vt} (hh : HistoryRows v) (acc : Array UInt8) :
    HistoryRows (v.oscFinish acc) := hh.of_sb (Pushes.sb_oscFinish v acc)

/-! ### Printing -/

/-- A wrap moves to the next row, scrolling at the region's bottom, which pushes the row the
scroll evicts. -/
theorem wrapEnding {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (e : End) :
    HistoryRows (v.wrapEnding e) := by
  have hr := renderable_carriageReturn h
  have hhc : HistoryRows v.carriageReturn := hh.of_sb rfl
  have hl := lineFeed hr hhc hc
  unfold Vt.wrapEnding
  split
  · split
    · exact hl.of_sb rfl
    · exact scrollUpPush hr hhc hc _ _ _ _
  · split
    · exact hl.of_sb rfl
    · exact hl

theorem printWrap {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) :
    HistoryRows v.printWrap := by
  unfold Vt.printWrap
  split
  · split
    · exact wrapEnding h hh hc _
    · exact hh
  · exact hh.of_sb rfl

theorem printWideWrap {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (w : Nat) : HistoryRows (v.printWideWrap w) := by
  unfold Vt.printWideWrap
  split
  · have hm :
      Renderable
        ((v.putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).mendRow v.cursor.x v.cursor.y) :=
      renderable_write_mend h v.cursor.x v.cursor.y
        (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased v.pen))
        (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ (cellOk_erased v.pen))
        (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
    exact
      wrapEnding (renderable_unpadAbove hm _ _)
        ((hh.of_sb (by rw [frame_mendRow, frame_putCell])).unpadAbove _ _)
        (colsLe_of_off (off_unpadAbove _ _ _) hc) _
  · exact hh

/-- An early wrap pushes at most the row its wrap evicts. -/
theorem wrapEarly {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (p : Pen) :
    HistoryRows (v.wrapEarly p) := by
  have hm :
    Renderable ((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y) :=
    renderable_write_mend h v.cursor.x v.cursor.y
      (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased p))
      (gridOkExcept_putCell (gridOkExcept_of_gridOk _ h.main) _ _ (cellOk_erased p))
      (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  exact
    wrapEnding (renderable_unpadAbove hm _ _)
      ((hh.of_sb (by rw [frame_mendRow, frame_putCell])).unpadAbove _ _)
      (colsLe_of_off (off_unpadAbove _ _ _) hc) _

/-- Laying a glyph two columns wide keeps the history laid out. -/
theorem layWide {v : Vt} (hh : HistoryRows v) (g : Cell) : HistoryRows (v.layWide g) := by
  unfold Vt.layWide
  dsimp only
  split
  · refine HistoryRows.unpadAbove ?_ _ _
    exact hh.of_sb rfl
  · refine HistoryRows.unpadAbove ?_ _ _
    exact hh.of_sb rfl

/-- A mark that widens its glyph pushes at most the row an early wrap evicts. -/
theorem printWiden {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (c : Char) : HistoryRows (v.printWiden c) := by
  have hr :
    Renderable
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    renderable_congr h rfl rfl rfl rfl rfl
  have hw :
    HistoryRows
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    hh.of_sb rfl
  unfold Vt.printWiden
  dsimp only
  split
  · exact hw.layWide _
  · split
    · exact (wrapEarly hr hw hc _).layWide _
    · exact hh

/-- Printing pushes at most the rows its wraps evict. -/
theorem print {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (ch : Char) :
    HistoryRows (v.print ch) := by
  have hj :
    HistoryRows
      (if v.widens (v.printChar ch) then v.printWiden (v.printChar ch)
      else v.printMark (v.printChar ch)) := by
    split
    · exact printWiden h hh hc _
    · exact hh.of_sb (Pushes.sb_printMark v _)
  unfold Vt.print
  dsimp only
  split
  · split
    · exact hj.of_sb rfl
    · exact hj
  · have hw :=
      printWideWrap (renderable_printWrap h) (printWrap h hh hc)
        (colsLe_of_off (off_printWrap v) hc) (charWidth (v.printChar ch))
    exact printEnd (hw.of_sb (by rw [frame_printAdvance, frame_printPut, frame_printShift]))

theorem acceptChar {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (n : Nat) :
    HistoryRows (v.acceptChar n) := by
  unfold Vt.acceptChar
  split
  · exact hh
  · split <;> exact print h hh hc _

/-! ### The parser -/

/-- Every dispatch keeps the history laid out: `ED 3` empties it, and a scroll pushes a row of the
screen. -/
theorem csiDispatch {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (s : CsiState) (final : UInt8) : HistoryRows (v.csiDispatch s final) := by
  unfold Vt.csiDispatch Vt.repeatAtMost
  split
  · exact hh
  · split
    all_goals
      with_reducible
        first
        | exact hh
        | exact foldl_sb (fun w _ => Pushes.sb_tab w) _ hh
        |
          exact
            foldl (fun _ _ hw hwh hwc => scrollUp hw hwh hwc) (fun _ _ hw => renderable_scrollUp hw)
              (fun w _ => dims_scrollUp w) _ h hh hc
        |
          exact
            foldl (fun _ _ _ hwh _ => scrollDown hwh) (fun _ _ hw => renderable_scrollDown hw)
              (fun w _ => dims_scrollDown w) _ h hh hc
        | exact foldl_sb (fun w _ => Pushes.sb_backTab w) _ hh
        | exact hh.of_sb rfl
        | exact (insertChars hh _).clearPending
        | exact (deleteChars hh _).clearPending
        | exact (eraseChars hh _).clearPending
        | exact insertChars hh _
        | exact moveTo hh _ _
        | exact eraseScreen hh _
        | exact eraseLine hh _
        | exact insertLines hh _
        | exact deleteLines hh _
        | exact deleteChars hh _
        | exact eraseChars hh _
        |
          (split <;>
              with_reducible
                first
                | exact (eraseScreen hh _).of_sb rfl
                | exact eraseScreen hh _
                | exact (eraseLine hh _).of_sb rfl
                | exact eraseLine hh _)
        | exact setModes hh _ _ _
        | exact applySgr hh _
        |
          (split <;>
              with_reducible
                first
                | exact hh.of_sb rfl
                | exact hh
                |
                  exact
                    foldl (fun _ _ hw hwh hwc => print hw hwh hwc _)
                      (fun _ _ hw => renderable_print hw _) (fun w _ => dims_print w _) _ h hh hc)
        | ( dsimp only
            split
            · exact foldl_sb (fun w (p : Nat × Bool) => Pushes.sb_restoreMode w p.1) _ hh
            · split
              · exact hh.of_sb rfl
              · exact hh)
        | ( dsimp only
            split
            · exact foldl_sb (fun w (p : Nat × Bool) => Pushes.sb_saveMode w p.1) _ hh
            · split
              · exact hh.of_sb rfl
              · exact hh)
        | ( dsimp only
            split <;>
              with_reducible
                first
                | exact hh.of_sb rfl
                | exact hh
                |
                  exact
                    foldl (fun _ _ _ hwh _ => scrollDown hwh)
                      (fun _ _ hw => renderable_scrollDown hw) (fun w _ => dims_scrollDown w) _ h hh
                      hc)

theorem ctl {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (b : UInt8) :
    HistoryRows (v.ctl b) := by
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | exact hh.of_sb rfl
      | exact backspace hh
      | exact tab hh
      | exact lineFeed h hh hc
      | exact print h hh hc _

theorem cancel {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (b : UInt8) :
    HistoryRows (v.cancel b) := by
  unfold Vt.cancel
  refine ctl ?_ ?_ ?_ b
  · exact renderable_congr h rfl rfl rfl rfl rfl
  · exact hh.of_sb rfl
  · exact hc

theorem csiFinish {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (s : CsiState) (final : UInt8) : HistoryRows (v.csiFinish s final) := by
  unfold Vt.csiFinish
  exact (csiDispatch h hh hc _ _).of_sb rfl

theorem stepGround {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (b : UInt8) : HistoryRows (v.stepGround b) := by
  unfold Vt.stepGround
  split
  · exact hh.of_sb rfl
  split
  · exact ctl h hh hc _
  split
  · exact hh
  split
  · exact acceptChar h hh hc _
  split
  · dsimp only
    split
    · refine acceptChar ?_ ?_ ?_ _
      · exact renderable_congr h rfl rfl rfl rfl rfl
      · exact hh.of_sb rfl
      · exact hc
    · exact hh.of_sb rfl
  split
  · exact print h hh hc _
  split
  · exact hh.of_sb rfl
  split
  · exact hh.of_sb rfl
  split
  · exact hh.of_sb rfl
  · exact print h hh hc _

/-- After ESC, a byte keeps the history laid out: RIS empties it. -/
theorem stepEsc {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (b : UInt8) :
    HistoryRows (v.stepEsc b) := by
  have hcr : v.carriageReturn.cols ≤ 1000 := colsLe_of_dims (dims_carriageReturn v) hc
  unfold Vt.stepEsc
  dsimp only
  split
  · exact cancel h hh hc _
  split
  · exact hh.of_sb rfl
  split
  all_goals
    with_reducible
      first
      | exact hh
      | exact hh.of_sb rfl
      | exact (lineFeed h hh hc).of_sb rfl
      | exact (lineFeed (renderable_carriageReturn h) (hh.of_sb rfl) hcr).of_sb rfl
      | exact (reverseIndex hh).of_sb rfl
      | exact of_empty rfl
      | ( repeat' split
          all_goals
            first
            | exact hh.of_sb rfl
            | exact ctl h hh hc _)

theorem stepEscInter {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (i b : UInt8) : HistoryRows (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals
    first
    | exact hh.of_sb rfl
    | exact cancel h hh hc _
    | exact ctl h hh hc _

theorem stepCsi {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (s : CsiState)
    (b : UInt8) : HistoryRows (v.stepCsi s b) := by
  fun_cases Vt.stepCsi v s b
  all_goals
    with_reducible
      first
      | exact hh.of_sb rfl
      | exact csiFinish h hh hc _ _
      | exact hh.of_sb (sb_csiInterEnd _ _ _)
      | exact ctl h hh hc _
      | exact cancel h hh hc _

theorem oscEscape {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (acc : Array UInt8) (b : UInt8) : HistoryRows (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact hh.of_sb rfl
  split
  · exact oscFinish hh _
  split
  · exact hh
  split
  · exact ctl h hh hc _
  · refine stepEsc ?_ ?_ ?_ _
    · exact renderable_congr h rfl rfl rfl rfl rfl
    · exact hh.of_sb rfl
    · exact hc

theorem stepOsc {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (acc : Array UInt8) (e : Bool) (b : UInt8) : HistoryRows (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact cancel h hh hc _
  split
  · exact oscEscape h hh hc _ _
  repeat' split
  all_goals
    with_reducible
      first
      | exact oscFinish hh _
      | exact hh.of_sb rfl

theorem strEscape {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (sos : Bool)
    (b : UInt8) : HistoryRows (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact hh.of_sb rfl
  split
  · exact hh.of_sb rfl
  split
  · exact hh
  split
  · exact ctl h hh hc _
  · refine stepEsc ?_ ?_ ?_ _
    · exact renderable_congr h rfl rfl rfl rfl rfl
    · exact hh.of_sb rfl
    · exact hc

theorem stepStr {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (sos e : Bool)
    (b : UInt8) : HistoryRows (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact cancel h hh hc _
  split
  · exact strEscape h hh hc _ _
  repeat' split
  all_goals
    first
    | exact hh.of_sb rfl
    | exact ctl h hh hc _

theorem abortUtf8 {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (b : UInt8) : HistoryRows (v.abortUtf8 b) := by
  unfold Vt.abortUtf8
  split
  · refine print ?_ ?_ ?_ _
    · exact renderable_congr h rfl rfl rfl rfl rfl
    · exact hh.of_sb rfl
    · exact hc
  · exact hh

/-- REP's character, the one field a step settles after its arm, is no part of the history. -/
theorem settle {w : Vt} (p : Bool) (hh : HistoryRows w) : HistoryRows (Vt.settle p w) :=
  hh.of_sb rfl

/-- **One byte keeps the history laid out.** -/
theorem step {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000) (b : UInt8) :
    HistoryRows (v.step b) := by
  have hr := renderable_resume h b
  have hrc : (v.resume b).cols ≤ 1000 := colsLe_of_dims (dims_resume v b) hc
  have h' : Renderable ((v.resume b).abortUtf8 b) := renderable_abortUtf8 hr b
  have hh' : HistoryRows ((v.resume b).abortUtf8 b) :=
    abortUtf8 hr (hh.of_sb (Pushes.sb_resume v b)) hrc b
  have hc' : ((v.resume b).abortUtf8 b).cols ≤ 1000 :=
    colsLe_of_dims (dims_abortUtf8 (v.resume b) b) hrc
  unfold Vt.step
  dsimp only
  apply settle
  split
  all_goals
    with_reducible
      first
      | exact stepGround h' hh' hc' _
      | exact stepEsc h' hh' hc' _
      | exact stepEscInter h' hh' hc' _ _
      | exact stepCsi h' hh' hc' _ _
      | exact stepOsc h' hh' hc' _ _ _
      | exact stepStr h' hh' hc' _ _ _
      | exact hh'.of_sb rfl

/-- …and so does output, of a screen at most 1000 columns wide, as every one is (`Good`). -/
theorem feed {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hg : Good v) (bytes : List UInt8) :
    HistoryRows (v.feed bytes) := by
  induction bytes generalizing v with
  | nil => exact hh
  | cons b bs ih => exact ih (renderable_step h b) (step h hh hg.colsLe b) (Good.step b hg)

/-- A resize keeps the history laid out: it drops its newest rows onto the screen, and pushes the
rows that leave the screen's top, which the emulator lays out, as wide as the screen. -/
theorem resize {v : Vt} (h : Renderable v) (hh : HistoryRows v) (hc : v.cols ≤ 1000)
    (cols rows : Nat) : HistoryRows (v.resize cols rows) := by
  unfold Vt.resize
  dsimp only
  split
  · exact hh
  · split
    · refine hh.of_mem fun x hx => ?_
      rcases ring_mem_pushAll hx with hx | ⟨e, hx⟩
      · exact .inl (ring_mem_dropNewest hx)
      · have hx := rowOk_of_mem h.main (List.mem_of_mem_take (List.of_mem_zip hx).1)
        exact .inr ⟨laid_of_rowOk hx, narrow_of_rowOk hx hc⟩
    · next g s hv =>
        refine hh.of_mem fun x hx => ?_
        rcases ring_mem_pushAll hx with hx | ⟨e, hx⟩
        · exact .inl (ring_mem_dropNewest hx)
        · have hx := rowOk_of_mem (h.alt g s hv) (List.mem_of_mem_take (List.of_mem_zip hx).1)
          exact .inr ⟨laid_of_rowOk hx, narrow_of_rowOk hx hc⟩

/-- Forgetting partial parser state keeps the history. -/
theorem quiesce {v : Vt} (hh : HistoryRows v) : HistoryRows v.quiesce := hh.of_sb rfl

/-- A fresh terminal has no history. -/
theorem init (cols rows : Nat) : HistoryRows (Vt.init cols rows) := of_empty rfl

/-- The door's states are fits, which lay every row out, of a history it holds to 1000 cells. -/
theorem ofDecoded {v : Vt} (hd : v.Decodable) : HistoryRows v := by
  have h : HistoryRows v.quiesce := by
    obtain ⟨-, hv, -⟩ := ofDecoded_eq_some hd.1
    refine ⟨?_, ofDecoded_narrow hd.1⟩
    rw [hv]
    exact sb_laid_of_laidOut ((laidOut_confine _).trans (laidOut_fit _))
  exact h.of_sb rfl

end HistoryRows

/-- **Every state a live session can hold has its history laid out**, no row of it wider than
1000 cells. -/
theorem historyRows_of_liveReachable {v : Vt} (h : LiveReachableVt v) : HistoryRows v := by
  induction h with
  | init c r => exact HistoryRows.init c r
  | feed hv bytes ih =>
    exact HistoryRows.feed (renderable_of_liveReachable hv) ih (good_of_liveReachable hv) bytes
  | resize hv c r ih =>
    exact
      HistoryRows.resize (renderable_of_liveReachable hv) ih (good_of_liveReachable hv).colsLe c r
  | quiesce _ ih => exact HistoryRows.quiesce ih
  | ofDecoded hd => exact HistoryRows.ofDecoded hd

/-- **A terminal's history is laid out and narrow** (`HistoryRows`), **and the rows of every grid
it holds end as the decoder's door judges them** (`Vt.endsJudged`): the main screen's after the
history's, whether shown or stashed, and the alternate screen's, whether shown or kept. -/
structure HistoryLaid (v : Vt) : Prop extends HistoryRows v where
  /-- Every grid's rows end as the door judges them. -/
  judged : v.endsJudged = true

/-- **Every state a live session can hold has its history laid out**, no row of it wider than
1000 cells, **and its ends judged**. -/
theorem historyLaid_of_liveReachable {v : Vt} (h : LiveReachableVt v) : HistoryLaid v :=
  { historyRows_of_liveReachable h with judged := judged_of_liveReachable h }

/-- **A live state is its own fit**: the door lays out no row of a state a session holds. -/
theorem fit_of_liveReachable {v : Vt} (h : LiveReachableVt v) : v.fit = v :=
  fit_of_renderable (renderable_of_liveReachable h) (good_of_liveReachable h)
    (historyLaid_of_liveReachable h).laid (historyLaid_of_liveReachable h).judged

/-- **A checkpoint can hold every terminal a session can hold**, with its partial parser state
forgotten: the decoder's door accepts it. -/
theorem quiesce_decodable {v : Vt} (h : LiveReachableVt v) : v.quiesce.Decodable :=
  decodable_of_ofDecoded
    (ofDecoded_of_good (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h).laid
      (historyLaid_of_liveReachable h).narrow (historyLaid_of_liveReachable h).judged)

/-- **What a terminal a session can hold holds of a sequence or a character begun fits**
(`Begun.fits`), so that `Vt.recall` gives it back. -/
theorem begun_fits {v : Vt} (h : LiveReachableVt v) : v.begun.fits = true := by
  have good := good_of_liveReachable h
  simp only [Begun.fits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨PState.fits_of good.capped (csiOk_of_liveReachable h), good.u8Le⟩, ?_⟩
  by_cases none : v.u8need = 0
  · simp [Vt.begun, none, u8Ok_of_liveReachable h none]
  · simp [Vt.begun, none, (u8Ground_of_liveReachable h).resolve_left none]

/-- **A terminal recalls what it held**: a terminal a session can hold, its partial parser state
forgotten, recalls the sequence or the character it held as itself. -/
theorem recall_begun {v : Vt} (h : LiveReachableVt v) : v.quiesce.recall v.begun = some v := by
  unfold Vt.recall
  rw [ite_eq_left (begun_fits h)]
  rfl

/-- What a terminal recalls it forgets again, and is as it was with its partial parser state
forgotten. -/
theorem recall_quiesce {v w : Vt} {b : Begun} (recalled : v.recall b = some w) :
    w.quiesce = v.quiesce := by
  unfold Vt.recall at recalled
  split at recalled
  · cases recalled
    rfl
  · cases recalled

/-- A terminal with its partial parser state forgotten that recalls none is as it was. -/
theorem recall_none {v w : Vt} (recalled : v.quiesce.recall {} = some w) : w = v.quiesce := by
  cases recalled
  rfl

/-- **What a terminal a session can hold recalls is a terminal a session can hold**: the decoder's
door admits it, whatever sequence or character it recalls. -/
theorem recall_live {v w : Vt} {b : Begun} (h : LiveReachableVt v)
    (recalled : v.recall b = some w) : LiveReachableVt w := by
  unfold Vt.recall at recalled
  split at recalled
  · rename_i fits
    cases recalled
    exact .ofDecoded ⟨(quiesce_decodable h).1, fits⟩
  · cases recalled

/-- **The fit reads neither the title, REP's character nor the parser's state, and keeps them**:
fitting a state with them replaced is fitting it, then replacing them. -/
theorem fit_withParser (v : Vt) (t : String) (l : Option Char) (p : PState) (n a : Nat) :
    Vt.fit
        { v with
          title := t, last := l, pstate := p, u8need := n, u8acc := a } =
      { v.fit with
        title := t, last := l, pstate := p, u8need := n, u8acc := a } := by
  unfold Vt.fit
  have hl :
    Vt.laidOut
        { v with
          title := t, last := l, pstate := p, u8need := n, u8acc := a } =
      v.laidOut :=
    rfl
  rw [hl]
  split
  · rfl
  · unfold Vt.relayout
    dsimp only
    split <;> rfl

/-- **The door reads a terminal's record as it reads its fit's**: it lays the record out first
(`Vt.fit`), and a fit is laid out already (`laidOut_fit`). So the record of a terminal whose fit
holds what the door checks, as every fit a session can hold does, reads as that fit, its parser
state forgotten. -/
theorem ofDecoded_fit {v : Vt} (h : Good v.fit) (hren : Renderable v.fit) (htabs : TabsOk v.fit)
    (hh : HistoryLaid v.fit) :
    Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
        v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
        v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased =
      some v.fit.quiesce := by
  rw [← ofDecoded_of_good h hren htabs hh.laid hh.narrow hh.judged]
  have hd' : Vt.dimsOk v.fit.cols v.fit.rows = true := by
    simp only [Vt.dimsOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.colsPos, h.colsLe⟩, h.rowsPos⟩, h.rowsLe⟩
  have hd : Vt.dimsOk v.cols v.rows = true := by rwa [fit_cols, fit_rows] at hd'
  have hq :
    Vt.fit
        { v.fit with
          title := Vt.titleFit v.fit.title, last := v.fit.last.filter Vt.repeatable,
          pstate := .ground, u8need := 0, u8acc := 0 } =
      { v.fit with
        title := Vt.titleFit v.fit.title, last := v.fit.last.filter Vt.repeatable,
        pstate := .ground, u8need := 0, u8acc := 0 } :=
    Eq.trans (fit_of_laidOut (laidOut_fit v))
      (settleCursors_eq_self h.armHeld h.savArmHeld h.altArmHeld h.keptArmHeld)
  unfold Vt.ofDecoded Vt.fitWithin
  simp only [hd, hd', ↓reduceDIte]
  rw [fit_withParser, hq, fit_last, fit_title]

/-- **The record of a terminal whose fit a session can hold reads as that fit**, its parser state
forgotten. -/
theorem ofDecoded_fit_live {v : Vt} (h : LiveReachableVt v.fit) :
    Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
        v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
        v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased =
      some v.fit.quiesce :=
  ofDecoded_fit (good_of_liveReachable h) (renderable_of_liveReachable h)
    (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)

/-- **The door reads a record's title alone**: a record of another title loads as the record does,
with that title as the door cuts one (`Vt.titleFit`). -/
theorem ofDecoded_retitle (v : Vt) (t : String) :
    Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
        v.saved t v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved v.ends
        v.stashEnds v.keptEnds v.pushed v.taken v.erased =
      (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
            v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
            v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased).map
        fun w => { w with title := Vt.titleFit t } := by
  unfold Vt.ofDecoded Vt.fitWithin
  generalize Vt.titleFit t = s
  generalize Vt.titleFit v.title = s'
  by_cases hd : Vt.dimsOk v.cols v.rows = true
  · simp only [hd, ↓reduceDIte]
    rw [fit_withParser v s, fit_withParser v s', Option.map_ite]
    generalize Vt.fit v = w
    rfl
  · rw [dite_eq_right hd, dite_eq_right hd, Option.map_none]

end Terminal.Vt
