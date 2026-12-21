module

public import Terminal.CoreCode.Vt
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
public import Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Unfinished
import all Terminal.Proofs.Vt.Pads
import all Terminal.Proofs.Vt.Judged
import all Terminal.Proofs.Vt.HistoryLaid
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Shows
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Title
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Screen
import all Terminal.Proofs.Conform.Types
import all Terminal.Proofs.Columns
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Controls
import all Terminal.Proofs.Decode
import all Terminal.Proofs.Held
import all Terminal.Proofs.Lockstep
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden
import all Terminal.Proofs.Softens

/-! # Part 5 of `Challenge.lean`: the screen, the pen and the modes, as the reference reads them

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem vt_conforms :
    ∃ screen : Vt.Vt → Vt.Ref.Screen,
      (∀ v,
          Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
            (screen v)) ∧
        ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
            v.atBoundary = true →
            Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
              s →
            s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) :=
  ⟨Vt.Conform.screenOf, Vt.Conform.reads_screenOf, fun _ s hv hb hp hs =>
    Vt.Conform.conforms hv hb s hp hs
      ((Vt.padsOk_of_liveReachable Vt.padsOk_of_decodable hv).padsKept
        (Vt.renderable_of_liveReachable hv))⟩

theorem vt_conforms_rejects_elWhole :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.elWhole Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.elWhole Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- EL 0 at column 2 of `ab` leaves the `a` that a whole-line erase blanks
  rintro ⟨scr, hR, hS⟩
  have h :=
    hS _ (.el 0) (.feed (.init 3 1) [0x61, 0x62]) (by decide +kernel)
      (Vt.Conform.plain_of_ascii _ (by decide +kernel)) trivial
  have hc :=
    Vt.Conform.Same.cell_at h (x := 0) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel)] at hc
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.erase, (hR _).2.2.2.1,
    (hR _).2.2.2.2.1, (hR _).2.2.2.2.2.1] at hc
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel)] at hc
  exact absurd (congrArg Vt.Cell.base hc) (by decide +kernel)

theorem vt_conforms_rejects_cupFromZero :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.cupFromZero Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.cupFromZero Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `CSI 1 ; 1 H` homes the cursor; read from 0 it lands on the second column
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.cup 1 1) (.init 3 3) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.1, (hR _).1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_stbmBeyondIgnored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.stbmBeyondIgnored Vt.Vt.feed Vt.Vt.rowCount) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.stbmBeyondIgnored Vt.Vt.feed Vt.Vt.rowCount) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- on two rows with the cursor at the second column, `CSI 1 ; 3 r` makes the region the whole
  -- screen and homes the cursor, where ignoring it leaves the cursor at the second column
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hrows : ∀ w, (scr w).rows = w.rowCount := fun w => (hR w).2.1
  have h :=
    (hS _ (.decstbm 1 3) (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.cup 2 2))) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, apply_ite Vt.Ref.Screen.x, Vt.Ref.Screen.home, hx,
    hrows] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_eagerWrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.eagerWrap Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.eagerWrap Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a print into the last column holds the cursor there; wrapping at once moves it
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.print 'b') (.feed (.init 2 2) [0x61]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply] at h
  rw [Vt.Conform.print_x _ _
      (by
        rw [(hR _).1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.1]; decide +kernel),
    (hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_bsHolds :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.bsHolds Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.bsHolds Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- after `abc` on three columns a wrap is pending, and BS goes back a column, to the second,
  -- where dropping the wrap alone leaves the cursor in the last
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have h :=
    (hS _ .bs (.feed (.init 3 2) [0x61, 0x62, 0x63]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.backspace, hx] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_tabUnwraps :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.tabUnwraps Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.tabUnwraps Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- after `ab` on two columns a wrap is pending, which HT keeps, so `X` wraps to the second row,
  -- where dropping it leaves `X` on the first
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hr : ∀ w, (scr w).rows = w.rowCount := fun w => (hR w).2.1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have hb : ∀ w, (scr w).bot = (Vt.stick w).bot := fun w => (hR w).2.2.2.2.2.2.2.2.1
  have h0 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'a') (.init 2 2) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h1 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'b') (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a'))) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h2 :=
    Vt.Conform.same_armed_eq
      (hS _ .ht
        (.feed (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a'))) (Vt.Ref.Seq.bytes (.print 'b')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h3 :=
    (hS _ (.print 'X')
        (.feed
          (.feed (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a')))
            (Vt.Ref.Seq.bytes (.print 'b')))
          (Vt.Ref.Seq.bytes .ht))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply] at h0 h1 h3
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.tab] at h2
  rw [Vt.Conform.print_armed_short _ _
      (by
        rw [hx, hc]; decide +kernel)] at h0
  rw [Vt.Conform.print_armed _ _
      (by
        rw [h0]; simp)
      (by
        rw [hx, hc]; decide +kernel),
    h0, hm, Bool.or_false] at h1
  rw [h1] at h2
  rw [Vt.Conform.print_wrap_y _ _ (h2.trans (by decide +kernel))
      (by
        rw [hm]; decide +kernel)
      (by
        rw [hy, hb]; decide +kernel)
      (by
        rw [hy, hr]; decide +kernel),
    hy, hy] at h3
  exact absurd h3 (by decide +kernel)

theorem vt_conforms_rejects_erase_keeps_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapKept (.el 0) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.wrapKept (.el 0) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `A` in the last column arms a wrap, which EL drops, so `B` overwrites `A` on the first row,
  -- where keeping it wraps `B` to the second
  rintro ⟨scr, hR, hS⟩
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have h2 :=
    Vt.Conform.same_armed_eq
      (hS _ (.el 0) (.feed (.init 10 3) (Vt.Ref.Seq.bytes (.cup 1 10) ++ [0x41]))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h3 :=
    (hS _ (.print 'B')
        (.feed (.feed (.init 10 3) (Vt.Ref.Seq.bytes (.cup 1 10) ++ [0x41]))
          (Vt.Ref.Seq.bytes (.el 0)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.erase] at h2
  simp only [Vt.Ref.Seq.apply] at h3
  rw [Vt.Conform.print_y _ _
      (by
        rw [h2]; simp),
    hy, hy] at h3
  exact absurd h3 (by decide +kernel)

theorem vt_conforms_rejects_edit_keeps_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapKept (.dch 1) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.wrapKept (.dch 1) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `A` in the last column arms a wrap, which DCH drops, so `B` overwrites the blank DCH left on
  -- the first row, where keeping it wraps `B` to the second
  rintro ⟨scr, hR, hS⟩
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have h2 :=
    Vt.Conform.same_armed_eq
      (hS _ (.dch 1) (.feed (.init 10 3) (Vt.Ref.Seq.bytes (.cup 1 10) ++ [0x41]))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h3 :=
    (hS _ (.print 'B')
        (.feed (.feed (.init 10 3) (Vt.Ref.Seq.bytes (.cup 1 10) ++ [0x41]))
          (Vt.Ref.Seq.bytes (.dch 1)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h2
  simp only [Vt.Ref.Seq.apply] at h3
  rw [Vt.Conform.print_y _ _
      (by
        rw [h2]; simp),
    hy, hy] at h3
  exact absurd h3 (by decide +kernel)

theorem vt_conforms_rejects_autowrap_off_drops_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapDropped (.set .wrap false) Vt.Vt.feed Vt.Vt.cursorPos)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.wrapDropped (.set .wrap false) Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hr : ∀ w, (scr w).rows = w.rowCount := fun w => (hR w).2.1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have hb : ∀ w, (scr w).bot = (Vt.stick w).bot := fun w => (hR w).2.2.2.2.2.2.2.2.1
  have h0 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'a') (.init 2 2) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h1 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'b') (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a'))) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h2 :=
    Vt.Conform.same_armed_eq
      (hS _ (.set .wrap false)
        (.feed (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a'))) (Vt.Ref.Seq.bytes (.print 'b')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h3 :=
    Vt.Conform.same_armed_eq
      (hS _ (.set .wrap true)
        (.feed
          (.feed (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a')))
            (Vt.Ref.Seq.bytes (.print 'b')))
          (Vt.Ref.Seq.bytes (.set .wrap false)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h4 :=
    (hS _ (.print 'X')
        (.feed
          (.feed
            (.feed (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a')))
              (Vt.Ref.Seq.bytes (.print 'b')))
            (Vt.Ref.Seq.bytes (.set .wrap false)))
          (Vt.Ref.Seq.bytes (.set .wrap true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply] at h0 h1 h4
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h2 h3
  rw [Vt.Conform.print_armed_short _ _
      (by
        rw [hx, hc]; decide +kernel)] at h0
  rw [Vt.Conform.print_armed _ _
      (by
        rw [h0]; simp)
      (by
        rw [hx, hc]; decide +kernel),
    h0, hm, Bool.or_false] at h1
  rw [h1] at h2
  rw [h2] at h3
  rw [Vt.Conform.print_wrap_y _ _ (h3.trans (by decide +kernel))
      (by
        rw [hm]; decide +kernel)
      (by
        rw [hy, hb]; decide +kernel)
      (by
        rw [hy, hr]; decide +kernel),
    hy, hy] at h4
  exact absurd h4 (by decide +kernel)

theorem vt_conforms_rejects_sub_drops_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapDropped .sub Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.wrapDropped .sub Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hr : ∀ w, (scr w).rows = w.rowCount := fun w => (hR w).2.1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have hb : ∀ w, (scr w).bot = (Vt.stick w).bot := fun w => (hR w).2.2.2.2.2.2.2.2.1
  have h0 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'a') (.init 2 2) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h1 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'b') (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a'))) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h2 :=
    (hS _ .sub
        (.feed (.feed (.init 2 2) (Vt.Ref.Seq.bytes (.print 'a'))) (Vt.Ref.Seq.bytes (.print 'b')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply] at h0 h1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h2
  rw [Vt.Conform.print_armed_short _ _
      (by
        rw [hx, hc]; decide +kernel)] at h0
  rw [Vt.Conform.print_armed _ _
      (by
        rw [h0]; simp)
      (by
        rw [hx, hc]; decide +kernel),
    h0, hm, Bool.or_false] at h1
  rw [Vt.Conform.print_wrap_y _ _ (h1.trans (by decide +kernel))
      (by
        rw [hm]; decide +kernel)
      (by
        rw [hy, hb]; decide +kernel)
      (by
        rw [hy, hr]; decide +kernel),
    hy, hy] at h2
  exact absurd h2 (by decide +kernel)

theorem vt_conforms_rejects_unarmed :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.unarmed Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.unarmed Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hr : ∀ w, (scr w).rows = w.rowCount := fun w => (hR w).2.1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have hb : ∀ w, (scr w).bot = (Vt.stick w).bot := fun w => (hR w).2.2.2.2.2.2.2.2.1
  have h0 :=
    Vt.Conform.same_armed_eq
      (hS _ .cr (.init 1 2) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h1 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'A') (.feed (.init 1 2) (Vt.Ref.Seq.bytes .cr)) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h2 :=
    Vt.Conform.same_armed_eq
      (hS _ (.set .wrap false)
        (.feed (.feed (.init 1 2) (Vt.Ref.Seq.bytes .cr)) (Vt.Ref.Seq.bytes (.print 'A')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h3 :=
    Vt.Conform.same_armed_eq
      (hS _ (.set .wrap true)
        (.feed (.feed (.feed (.init 1 2) (Vt.Ref.Seq.bytes .cr)) (Vt.Ref.Seq.bytes (.print 'A')))
          (Vt.Ref.Seq.bytes (.set .wrap false)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h4 :=
    (hS _ (.print 'B')
        (.feed
          (.feed (.feed (.feed (.init 1 2) (Vt.Ref.Seq.bytes .cr)) (Vt.Ref.Seq.bytes (.print 'A')))
            (Vt.Ref.Seq.bytes (.set .wrap false)))
          (Vt.Ref.Seq.bytes (.set .wrap true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.cr] at h0
  simp only [Vt.Ref.Seq.apply] at h1 h4
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h2 h3
  rw [Vt.Conform.print_armed _ _
      (by
        rw [h0]; simp)
      (by
        rw [hx, hc]; decide +kernel),
    h0, hm, Bool.or_false] at h1
  rw [h1] at h2
  rw [h2] at h3
  rw [Vt.Conform.print_wrap_y _ _ (h3.trans (by decide +kernel))
      (by
        rw [hm]; decide +kernel)
      (by
        rw [hy, hb]; decide +kernel)
      (by
        rw [hy, hr]; decide +kernel),
    hy, hy] at h4
  exact absurd h4 (by decide +kernel)

theorem vt_conforms_rejects_unarmedPrint :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.unarmedPrint Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.repeats)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.unarmedPrint Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes Vt.Vt.repeats)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have h1 :=
    (hS _ (.print 'A')
        (.feed (.init 2 1) (Vt.Ref.Seq.bytes (.set .wrap false) ++ Vt.Ref.Seq.bytes (.print 'A')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.1
  have h2 :=
    congrArg Vt.Ref.Saved.pending
      (hS _ .decsc
          (.feed
            (.feed (.init 2 1)
              (Vt.Ref.Seq.bytes (.set .wrap false) ++ Vt.Ref.Seq.bytes (.print 'A')))
            (Vt.Ref.Seq.bytes (.print 'A')))
          (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
          (by
            unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply] at h1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.cursor,
    (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h2
  rw [Vt.Conform.print_holds _ _
      (fun h =>
        absurd h.2
          (by
            rw [hm]; decide +kernel))
      (by
        rw [hx, hc]; decide +kernel)] at h1
  rw [h1] at h2
  exact absurd h2 (by decide +kernel)

theorem vt_conforms_rejects_armsUnwrapped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.armsUnwrapped Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes
                  Vt.Vt.repeats)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.armsUnwrapped Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes
                      Vt.Vt.repeats)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have hh : ∀ w, (scr w).history.map Prod.fst = w.scrollback := fun w =>
    (hR w).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 :=
    Vt.Conform.same_armed_eq
      (hS _ .cr (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h1 :=
    Vt.Conform.same_armed_eq
      (hS _ (.set .wrap false) (.feed (.init 1 1) (Vt.Ref.Seq.bytes .cr)) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h2 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'A')
        (.feed (.feed (.init 1 1) (Vt.Ref.Seq.bytes .cr)) (Vt.Ref.Seq.bytes (.set .wrap false)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h3 :=
    Vt.Conform.same_armed_eq
      (hS _ (.set .wrap true)
        (.feed
          (.feed (.feed (.init 1 1) (Vt.Ref.Seq.bytes .cr)) (Vt.Ref.Seq.bytes (.set .wrap false)))
          (Vt.Ref.Seq.bytes (.print 'A')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h4 :=
    congrArg (List.map Prod.fst)
      (hS _ (.print 'B')
          (.feed
            (.feed
              (.feed (.feed (.init 1 1) (Vt.Ref.Seq.bytes .cr))
                (Vt.Ref.Seq.bytes (.set .wrap false)))
              (Vt.Ref.Seq.bytes (.print 'A')))
            (Vt.Ref.Seq.bytes (.set .wrap true)))
          (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
          (by
            unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.cr] at h0
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h1 h3
  simp only [Vt.Ref.Seq.apply] at h2 h4
  rw [h0] at h1
  rw [Vt.Conform.print_armed _ _
      (by
        rw [h1]; simp)
      (by
        rw [hx, hc]; decide +kernel),
    h1, hm, Bool.or_false] at h2
  rw [h2] at h3
  rw [Vt.Conform.print_history _ _ (fun h => absurd (h3.symm.trans h.1) (by decide +kernel)), hh,
    hh] at h4
  exact absurd h4 (by decide +kernel)

theorem vt_conforms_rejects_resetKeepsBold :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.resetKeepsBold Vt.Vt.feed Vt.Vt.getPen) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.resetKeepsBold Vt.Vt.feed Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SGR 0 turns bold off
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.sgr [.reset]) (.feed (.init 1 1) (Vt.Ref.Seq.sgr [.bold]).bytes) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.bold h) (by decide +kernel)

theorem vt_conforms_rejects_ilKeepsColumn :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.ilKeepsColumn Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.ilKeepsColumn Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- IL moves the cursor to the line home position
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.il 1) (.feed (.init 3 2) [0x61, 0x62]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  rw [Vt.Conform.il_x _ _
      (by
        rw [(hR _).2.2.2.2.1, (hR _).2.2.2.2.2.2.2.1, (hR _).2.2.2.2.2.2.2.2.1]
        decide +kernel),
    (hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_rep_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 1)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 1)) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `a` printed with autowrap off, which REP repeats a column on and DEL leaves where it is
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.rep 1) (.feed (.init 4 1) [0x1B, 0x5B, 0x3F, 0x37, 0x6C, 0x61]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  rw [Vt.Conform.rep_x _ 1 (c := 'a')
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.1, (hR _).1]; decide +kernel)
      (by
        rw [(hR _).1, (hR _).2.1]; decide +kernel)] at h
  simp only [(hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_rep_once :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 2)) (Vt.Ref.Seq.bytes (.rep 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 2)) (Vt.Ref.Seq.bytes (.rep 1))
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `a` printed with autowrap off, which REP 2 repeats twice and REP 1 once
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.rep 2) (.feed (.init 4 1) [0x1B, 0x5B, 0x3F, 0x37, 0x6C, 0x61]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  rw [Vt.Conform.rep_x _ 2 (c := 'a')
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.1, (hR _).1]; decide +kernel)
      (by
        rw [(hR _).1, (hR _).2.1]; decide +kernel)] at h
  simp only [(hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_rep_uncapped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 3))
                  (Vt.Ref.Seq.bytes (.rep 2) ++ [0x61, 0x7F]) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 3))
                      (Vt.Ref.Seq.bytes (.rep 2) ++ [0x61, 0x7F]) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `a` on a fresh row of two columns, which leaves no wrap pending: REP 3 prints it a screenful
  -- of times, twice, wrapping once and leaving the second column blank, where three prints fill it
  rintro ⟨scr, hR, hS⟩
  have hp :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'a') (.init 2 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  rw [show Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) (.print 'a') = (scr (Vt.Vt.init 2 1)).print 'a'
      from rfl,
    Vt.Conform.print_armed_short _ _
      (by
        rw [(hR _).2.2.2.1, (hR _).1]; decide +kernel)] at hp
  have h :=
    Vt.Conform.Same.cell_at
      (hS _ (.rep 3) (.feed (.init 2 1) (Vt.Ref.Seq.bytes (.print 'a'))) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
      (x := 1) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel),
    Vt.Conform.rep_wraps _ (c := 'a')
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.1]; decide +kernel)
      hp
      (by
        rw [(hR _).2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.1]; decide +kernel),
    (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Cell.base h) (by decide +kernel)

theorem vt_conforms_rejects_decstr_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a bold pen, which DECSTR resets and DEL keeps
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .decstr (.feed (.init 1 1) (Vt.Ref.Seq.sgr [.bold]).bytes) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.bold h) (by decide +kernel)

theorem vt_conforms_rejects_decstr_keeps_faint :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.decstrKeepsFaint Vt.Vt.feed Vt.Vt.getPen) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.decstrKeepsFaint Vt.Vt.feed Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a faint pen, which DECSTR resets
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .decstr (.feed (.init 1 1) (Vt.Ref.Seq.sgr [.faint]).bytes) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.dim h) (by decide +kernel)

theorem vt_conforms_rejects_decstr_unwraps :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                  (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .wrap false)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                      (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .wrap false)) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- DECSTR turns autowrap on, as the terminfo entry declares it
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .decstr (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Modes.wrap h) (by decide +kernel)

theorem vt_conforms_rejects_conceal_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.conceal])) [0x7F] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.conceal])) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SGR 8 conceals, where DEL changes nothing
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.sgr [.conceal]) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.conceal h) (by decide +kernel)

theorem vt_conforms_rejects_reveal_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.reveal])) [0x7F] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.reveal])) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SGR 28 reveals a concealed pen, where DEL keeps it concealed
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.sgr [.reveal]) (.feed (.init 1 1) (Vt.Ref.Seq.sgr [.conceal]).bytes) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.conceal h) (by decide +kernel)

theorem vt_conforms_rejects_double_underline_unbolds :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.doubleUnderline])) (Vt.Ref.csi [22] 0x6D)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.doubleUnderline]))
                      (Vt.Ref.csi [22] 0x6D) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SGR 21 underlines doubly, which SGR 22 does not
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.sgr [.doubleUnderline]) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.doubleUnderline h) (by decide +kernel)

theorem vt_conforms_rejects_sub_parameters :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.underlineStyle 2)) (Vt.Ref.csi [4, 2] 0x6D)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.underlineStyle 2)) (Vt.Ref.csi [4, 2] 0x6D)
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `4:2` underlines doubly, where `4;2` underlines singly and fades
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.underlineStyle 2) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.doubleUnderline h) (by decide +kernel)

theorem vt_conforms_rejects_thirty_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr (List.replicate 29 .reset ++ [.bold]))) []
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr (List.replicate 29 .reset ++ [.bold])))
                      [] Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SGR 0 29 times and then 1, thirty parameters, which the terminal keeps, read as nothing, as
  -- a terminal that keeps fewer reads it: the pen then stays as it was, not bold
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.sgr (List.replicate 29 .reset ++ [.bold])) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.1] at h
  exact absurd (congrArg Vt.Pen.bold h) (by decide +kernel)

theorem vt_conforms_rejects_graphics_block :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '0')) [0xE2, 0x96, 0x88] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '0')) [0xE2, 0x96, 0x88] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `0`, which DEC Special Graphics leaves as it is, where the wrong part draws a block
  rintro ⟨scr, hR, hS⟩
  have h :=
    Vt.Conform.Same.cell_at
      (hS _ (.print '0') (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
      (x := 0) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel),
    show Vt.Ref.Seq.apply (scr (Vt.Vt.init 1 1)) (.print '0') = (scr (Vt.Vt.init 1 1)).print '0'
      from rfl] at h
  have hc := congrArg Vt.Cell.base h
  rw [Vt.Conform.print_origin _ _ rfl
      (by
        rw [(hR _).2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.1]; decide +kernel)] at hc
  exact absurd hc (by decide +kernel)

theorem vt_conforms_rejects_scosc_parameter :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scosc [1])) (Vt.Ref.Seq.bytes .decsc)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scosc [1])) (Vt.Ref.Seq.bytes .decsc)
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- after `a` and DECSTR, which saves nothing, `CSI 1 s` saves nothing either, so DECRC homes the
  -- cursor; read as DECSC, it saves the cursor after `a`, where DECRC then leaves it
  rintro ⟨scr, hR, hS⟩
  have h1 :=
    (hS _ .decstr (.feed (.init 2 1) [0x61]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  have h2 :=
    (hS _ (.scosc [1]) (.feed (.feed (.init 2 1) [0x61]) (Vt.Ref.Seq.bytes .decstr))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  have h3 :=
    (hS _ .decrc
        (.feed (.feed (.feed (.init 2 1) [0x61]) (Vt.Ref.Seq.bytes .decstr))
          (Vt.Ref.Seq.bytes (.scosc [1])))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, List.cons_ne_nil, ↓reduceIte] at h1 h2
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.restore, h2, h1, (hR _).2.2.2.1] at h3
  exact absurd h3 (by decide +kernel)

theorem vt_conforms_rejects_scorc_parameter_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scorc [1])) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scorc [1])) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have h1 :=
    (hS _ .decstr (.feed (.init 2 1) [0x61]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  have h2 :=
    (hS _ (.scorc [1]) (.feed (.feed (.init 2 1) [0x61]) (Vt.Ref.Seq.bytes .decstr))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.restore, h1, (hR _).2.2.2.1] at h2
  exact absurd h2 (by decide +kernel)

theorem vt_conforms_rejects_restore_keeps_charsets :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.stick) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- DECSC saves ASCII as G0, `ESC ( 0` designates DEC Special Graphics, and DECRC restores ASCII,
  -- where restoring the cursor alone keeps the graphics
  rintro ⟨scr, hR, hS⟩
  have h1 :=
    (hS _ .decsc (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  have h2 :=
    (hS _ (.designate false true) (.feed (.init 1 1) (Vt.Ref.Seq.bytes .decsc)) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  have h3 :=
    (hS _ .decrc
        (.feed (.feed (.init 1 1) (Vt.Ref.Seq.bytes .decsc))
          (Vt.Ref.Seq.bytes (.designate false true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Bool.false_eq_true, ↓reduceIte] at h1 h2
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.restore, h2, h1, Vt.Ref.Screen.cursor,
    (hR _).2.2.2.2.2.2.2.2.2.2.2.2.1] at h3
  exact absurd h3 (by decide +kernel)

theorem vt_conforms_rejects_leave_keeps_charsets :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.stick) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- entering the alternate screen stashes ASCII as G0, `ESC ( 0` designates DEC Special Graphics,
  -- and leaving restores ASCII, where restoring the screen alone keeps the graphics
  rintro ⟨scr, hR, hS⟩
  have m0 : (scr (Vt.Vt.init 1 1)).main = none := by
    have h0 : (scr (Vt.Vt.init 1 1)).main.isSome = false := by
      rw [(hR _).2.2.2.2.2.2.2.2.2.1]
      decide +kernel
    cases hm : (scr (Vt.Vt.init 1 1)).main with
    | none => rfl
    | some p =>
      rw [hm] at h0
      simp at h0
  obtain ⟨g1, e1, hm1⟩ :=
    Vt.Conform.Same.main_some
      (hS _ (.set .alt true) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      (scr (Vt.Vt.init 1 1)).cell (scr (Vt.Vt.init 1 1)).ends (scr (Vt.Vt.init 1 1)).cursor
      (by
        simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, ↓reduceIte, Vt.Ref.Screen.enterAlt,
          Vt.Ref.Screen.toAlt, m0])
  obtain ⟨g2, e2, hm2⟩ :=
    Vt.Conform.Same.main_some
      (hS _ (.designate false true) (.feed (.init 1 1) (Vt.Ref.Seq.bytes (.set .alt true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      g1 e1 (scr (Vt.Vt.init 1 1)).cursor
      (by simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Bool.false_eq_true, ↓reduceIte, hm1])
  have h :=
    (hS _ (.set .alt false)
        (.feed (.feed (.init 1 1) (Vt.Ref.Seq.bytes (.set .alt true)))
          (Vt.Ref.Seq.bytes (.designate false true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Bool.false_eq_true, ↓reduceIte,
    Vt.Ref.Screen.leaveAlt, Vt.Ref.Screen.toMain, Vt.Ref.Screen.restore, hm2, Vt.Ref.Screen.cursor,
    (hR _).2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_restore_confined :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.confined (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getModes
                  Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.confined (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.Vt.cursorPos
                      Vt.Vt.getModes Vt.stick)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .decrc
        (.feed
          (.feed (.feed (.init 1 3) (Vt.Ref.Seq.bytes (.set .origin true)))
            (Vt.Ref.Seq.bytes .decsc))
          (Vt.Ref.Seq.bytes (.decstbm 2 3)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.restore, (hR _).2.2.2.2.1,
    (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_leave_confined :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.confined (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.confined (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.Vt.cursorPos
                      Vt.Vt.getModes Vt.stick)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have key :
    ∀ V,
      (Vt.stick V).alt = true →
        (Vt.Ref.Seq.apply (scr V) (.set .alt false)).y =
          ((Vt.Vt.stashedCursor V).map (·.y)).getD 0 := by
    intro V ha
    obtain ⟨⟨g, e, c⟩, hm⟩ := Option.isSome_iff_exists.mp (((hR V).2.2.2.2.2.2.2.2.2.1).trans ha)
    rw [← (hR V).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.leaveAlt, Vt.Ref.Screen.toMain,
      Vt.Ref.Screen.restore, hm]
  have h :=
    (hS _ (.set .alt false)
        (.feed
          (.feed (.feed (.init 1 3) (Vt.Ref.Seq.bytes (.set .origin true)))
            (Vt.Ref.Seq.bytes (.set .alt true)))
          (Vt.Ref.Seq.bytes (.decstbm 2 3)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.1
  rw [key, (hR _).2.2.2.2.1] at h
  · exact absurd h (by decide +kernel)
  · decide +kernel

theorem vt_conforms_rejects_alt_idle :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.altIdle Vt.Vt.feed Vt.stick) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.altIdle Vt.Vt.feed Vt.stick) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `A` on the alternate screen 1049 shows, which a second 1049 clears
  rintro ⟨scr, hR, hS⟩
  have h :=
    hS _ (.set .alt true) (.feed (.init 1 1) [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68, 0x41])
      (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
      (by
        unfold Vt.Ref.Seq.Ok; decide)
  have hc :=
    Vt.Conform.Same.cell_at h (x := 0) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel)] at hc
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, ↓reduceIte, Vt.Ref.Screen.enterAlt] at hc
  exact
    absurd (congrArg Vt.Cell.base hc)
      (by
        simp only [Vt.Ref.blank]; decide +kernel)

theorem vt_conforms_rejects_slot_shared :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.slotShared Vt.Vt.feed Vt.stick Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.slotShared Vt.Vt.feed Vt.stick Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- DECSC on the alternate screen after `A` saves column 1 there, where 1049 saved column 0 for
  -- the main screen, and DECRC restores column 1
  rintro ⟨scr, hR, hS⟩
  have h1 :=
    (hS _ .decsc (.feed (.init 2 1) [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68, 0x41])
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.1
  have h2 :=
    (hS _ .decrc
        (.feed (.feed (.init 2 1) [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68, 0x41])
          (Vt.Ref.Seq.bytes .decsc))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act] at h1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.restore, h1, Vt.Ref.Screen.cursor,
    (hR _).2.2.2.1] at h2
  exact absurd h2 (by decide +kernel)

theorem vt_conforms_rejects_alt47_fresh :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.alt47Fresh Vt.Vt.feed Vt.stick) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.alt47Fresh Vt.Vt.feed Vt.stick) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `A` leaves the cursor at column 1, where 47 keeps it
  rintro ⟨scr, hR, hS⟩
  have hx (s : Vt.Ref.Screen) : s.toAlt.x = s.x := by
    unfold Vt.Ref.Screen.toAlt
    split <;> rfl
  have h :=
    (hS _ (.set .altScreen true) (.feed (.init 2 1) [0x41]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, ↓reduceIte, hx, (hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_utf8_replaced :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '\u00E9')) [0xEF, 0xBF, 0xBD] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '\u00E9')) [0xEF, 0xBF, 0xBD]
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `é`, the character REP then repeats, where a terminal that read its bytes as U+FFFD would
  -- repeat U+FFFD
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.print '\u00E9') (.init 2 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide +kernel)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl : ∀ (s : Vt.Ref.Screen) (c : Char), (s.print c).last = some c := by
    intro s c
    unfold Vt.Ref.Screen.print
    dsimp only
    repeat' split
    all_goals rfl
  rw [show
      Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) (.print '\u00E9') =
        (scr (Vt.Vt.init 2 1)).print '\u00E9'
      from rfl,
    hl, (hR _).2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_sub_cancels :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0x18] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0x18] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SUB, which the terminal draws as `␦`, where one that read it as CAN would leave the cell blank
  rintro ⟨scr, hR, hS⟩
  have h :=
    Vt.Conform.Same.cell_at
      (hS _ .sub (.init 2 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        trivial)
      (x := 0) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel),
    show
      (Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) .sub).cell 0 0 =
        ((scr (Vt.Vt.init 2 1)).print '\u2426').cell 0 0
      from rfl] at h
  have hb :=
    Vt.Conform.print_origin (scr (Vt.Vt.init 2 1)) '\u2426' (by decide +kernel)
      (by
        rw [(hR _).2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.1]; decide +kernel)
  rw [← h] at hb
  exact absurd hb (by decide +kernel)

theorem vt_conforms_rejects_sub_replaced :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xEF, 0xBF, 0xBD, 0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xEF, 0xBF, 0xBD, 0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SUB, which the terminal draws as `␦`, where one that printed U+FFFD for it would draw that
  rintro ⟨scr, hR, hS⟩
  have h :=
    Vt.Conform.Same.cell_at
      (hS _ .sub (.init 2 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        trivial)
      (x := 0) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel),
    show
      (Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) .sub).cell 0 0 =
        ((scr (Vt.Vt.init 2 1)).print '\u2426').cell 0 0
      from rfl] at h
  have hb :=
    Vt.Conform.print_origin (scr (Vt.Vt.init 2 1)) '\u2426' (by decide +kernel)
      (by
        rw [(hR _).2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.1]; decide +kernel)
  rw [← h] at hb
  exact absurd hb (by decide +kernel)

theorem vt_conforms_rejects_sub_repeated :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xE2, 0x90, 0xA6] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xE2, 0x90, 0xA6] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- SUB, a control, after which REP repeats nothing, where a terminal that printed `␦` for it as a
  -- character would repeat that
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .sub (.init 2 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [(hR _).2.2.2.2.2.2.2.2.2.2.2.1,
    show (Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) .sub).last = none from rfl] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_format_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200D')) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200D')) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `a`, then ZWJ, which attaches to the `a`, where a terminal that read ZWJ as DEL would leave
  -- the `a` bare
  rintro ⟨scr, hR, hS⟩
  have ha :
    ∀ (s : Vt.Ref.Screen) (c : Char),
      s.pending = false →
        s.x = 1 →
        s.y = 0 →
        (s.cell 0 0).marks = [] → ((Vt.Ref.Seq.apply s (.format c)).cell 0 0).marks = [c] := by
    intro s c hp hx hy hm
    show ((s.attach c).cell 0 0).marks = [c]
    unfold Vt.Ref.Screen.attach Vt.Ref.Screen.put
    simp [hp, hx, hy, hm]
  have hp :=
    (hS _ (.print 'a') (.init 2 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.1
  rw [show Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) (.print 'a') = (scr (Vt.Vt.init 2 1)).print 'a'
      from rfl,
    Vt.Conform.print_pending _ _
      (by
        rw [(hR _).2.2.2.1, (hR _).1]; decide +kernel)] at hp
  have hm :=
    ha _ '\u200D' hp
      (by
        rw [(hR _).2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.1]; decide +kernel)
      (by
        rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel)]
        decide +kernel)
  have h :=
    Vt.Conform.Same.cell_at
      (hS _ (.format '\u200D') (.feed (.init 2 1) (Vt.Ref.Seq.bytes (.print 'a')))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide +kernel))
      (x := 0) (y := 0)
      (by
        rw [(hR _).2.1]; decide +kernel)
      (by
        rw [(hR _).1]; decide +kernel)
  rw [Vt.Conform.Reads.cell_at (hR _) (by decide +kernel) (by decide +kernel)] at h
  rw [← h] at hm
  exact absurd hm (by decide +kernel)

theorem vt_conforms_rejects_format_printed :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200E')) [0x20] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200E')) [0x20] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- U+200E, which takes no column, where a terminal that printed it as a space would move the
  -- cursor
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.format '\u200E') (.init 2 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide +kernel)).2.2.2.1
  have hx : ∀ (s : Vt.Ref.Screen) (c : Char), (Vt.Ref.Seq.apply s (.format c)).x = s.x := by
    intro s c
    show (s.attach c).x = s.x
    unfold Vt.Ref.Screen.attach
    dsimp only
    repeat' split
    all_goals rfl
  rw [hx, (hR _).2.2.2.1, (hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_rep_ascii :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.asciiRep Vt.Vt.feed Vt.Vt.repeats) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.asciiRep Vt.Vt.feed Vt.Vt.repeats) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `é` printed with autowrap off, which REP repeats a column on, where a terminal that repeated
  -- only ASCII would read REP as DEL and leave the cursor where it is
  rintro ⟨scr, hR, hS⟩
  have hp :
    Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats
      (Vt.Ref.asciiRep Vt.Vt.feed Vt.Vt.repeats (Vt.Vt.init 4 1)
        [0x1B, 0x5B, 0x3F, 0x37, 0x6C, 0xC3, 0xA9])
      (.rep 1) := by
    refine ⟨by decide +kernel, by decide +kernel, .inl fun c hc => ?_⟩
    have he :
      Vt.Vt.repeats
          (Vt.Ref.asciiRep Vt.Vt.feed Vt.Vt.repeats (Vt.Vt.init 4 1)
            [0x1B, 0x5B, 0x3F, 0x37, 0x6C, 0xC3, 0xA9]) =
        some '\u00E9' := by
      decide +kernel
    rw [he] at hc
    cases hc
    exact ⟨by decide, by decide +kernel⟩
  have h :=
    (hS _ (.rep 1) (.feed (.init 4 1) [0x1B, 0x5B, 0x3F, 0x37, 0x6C, 0xC3, 0xA9])
        (by decide +kernel) hp
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  rw [Vt.Conform.rep_x _ 1 (c := '\u00E9')
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.2.2.2.1]; decide +kernel)
      (by
        rw [(hR _).2.2.2.1, (hR _).1]; decide +kernel)
      (by
        rw [(hR _).1, (hR _).2.1]; decide +kernel)] at h
  simp only [(hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_x10_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 9) true)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 9) true)) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- X10 mouse reports, which a terminal that reads their setting as DEL leaves off
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.set (.mouse 9) true) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_reset_keeps_mouse :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 1000) false)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 1000) false)) [0x7F] Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- normal mouse tracking on, which a terminal that reads its reset as DEL leaves on
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.set (.mouse 1000) false)
        (.feed (.init 1 1) [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x30, 0x68]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_reset_any_encoding :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.encoding .sgr) false))
                  (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.encoding .sgr) false))
                      (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- urxvt's encoding selected, which DECRST 1006 keeps, as xterm resets an
  -- encoding only when it is the one selected, where a terminal that resets any encoding drops it
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.set (.encoding .sgr) false)
        (.feed (.init 1 1) [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x31, 0x35, 0x68]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_keypad_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.keypad true)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.keypad true)) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- DECKPAM, which a terminal that reads it as DEL leaves numeric
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.keypad true) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_shape_keeps_blink :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 1))
                  (Vt.Ref.Seq.bytes (.shape 1) ++ Vt.Ref.Seq.bytes (.set .blink false)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 1))
                      (Vt.Ref.Seq.bytes (.shape 1) ++ Vt.Ref.Seq.bytes (.set .blink false))
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a blinking block, which a terminal that keeps the blinking it had draws steady
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.shape 1) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_decstr_keeps_blink :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                  (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .blink true)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                      (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .blink true)) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- DECSTR, which stops the cursor blinking, where a terminal that keeps it blinking
  -- after DECSTR does not
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .decstr (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_save_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [1])) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [1])) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- application cursor keys set, which XTSAVE saves, where a terminal that reads it as
  -- DEL saves nothing
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.save [1]) (.feed (.init 1 1) [0x1B, 0x5B, 0x3F, 0x31, 0x68]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1,
    (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_x10_saved_as_mouse :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [9])) (Vt.Ref.Seq.bytes (.save [1000]))
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [9])) (Vt.Ref.Seq.bytes (.save [1000]))
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- X10 mouse reports on, which XTSAVE 9 saves in X10's slot, where a terminal that
  -- reads it as XTSAVE 1000 saves them in normal tracking's
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.save [9]) (.feed (.init 1 1) [0x1B, 0x5B, 0x3F, 0x39, 0x68]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1,
    (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_ris_saves :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .ris)
                  (Vt.Ref.Seq.bytes .ris ++ Vt.Ref.Seq.bytes (.save [7])) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .ris)
                      (Vt.Ref.Seq.bytes .ris ++ Vt.Ref.Seq.bytes (.save [7])) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .ris (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_ris_keeps_slots :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .ris (.feed (.init 1 1) (Vt.Ref.Seq.bytes (.save [7]))) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_reverse_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .reverse true)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .reverse true)) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- reverse video, which a terminal that reads its setting as DEL leaves off
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.set .reverse true) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_sync_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .sync true)) [0x7F] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .sync true)) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a synchronized update, which a terminal that reads its start as DEL never opens
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.set .sync true) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_shape_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 2)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 2)) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a steady block, which a terminal that reads DECSCUSR 2 as DEL leaves the default
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.shape 2) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_hard_ends :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
              (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.hard) Vt.Vt.cursorPos Vt.Vt.getPen Vt.Vt.getModes
              Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.scrollback
              Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  rintro ⟨scr, hR, hS⟩
  have hy : ∀ w, (scr w).y = w.cursorPos.2 := fun w => (hR w).2.2.2.2.1
  have hx : ∀ w, (scr w).x = w.cursorPos.1 := fun w => (hR w).2.2.2.1
  have hc : ∀ w, (scr w).cols = w.colCount := fun w => (hR w).1
  have hr : ∀ w, (scr w).rows = w.rowCount := fun w => (hR w).2.1
  have hm : ∀ w, (scr w).modes = w.getModes := fun w => (hR w).2.2.2.2.2.2.1
  have hb : ∀ w, (scr w).bot = (Vt.stick w).bot := fun w => (hR w).2.2.2.2.2.2.2.2.1
  have he : ∀ w, ∀ y < (scr w).rows, (scr w).ends y = .hard := fun w =>
    (hR w).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 :=
    Vt.Conform.same_armed_eq
      (hS _ .cr (.init 1 2) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h1 :=
    Vt.Conform.same_armed_eq
      (hS _ (.print 'A') (.feed (.init 1 2) (Vt.Ref.Seq.bytes .cr)) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
  have h2 :=
    (hS _ (.print 'B')
          (.feed (.feed (.init 1 2) (Vt.Ref.Seq.bytes .cr)) (Vt.Ref.Seq.bytes (.print 'A')))
          (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
          (by
            unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      0
      (by
        rw [hr]; decide +kernel)
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Vt.Ref.Screen.cr] at h0
  simp only [Vt.Ref.Seq.apply] at h1 h2
  rw [Vt.Conform.print_armed _ _
      (by
        rw [h0]; simp)
      (by
        rw [hx, hc]; decide +kernel),
    h0, hm, Bool.or_false] at h1
  rw [Vt.Conform.print_wrap_end _ _ (y := 0) (h1.trans (by decide +kernel))
      (by
        rw [hm]; decide +kernel)
      (by
        rw [hy]; decide +kernel)
      (by
        rw [hb]; decide +kernel)
      (by
        rw [hr]; decide +kernel),
    he _ 0
      (by
        rw [hr]; decide +kernel)] at h2
  exact absurd h2 (by decide)

theorem vt_conforms_rejects_hard_history :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback (Vt.Ref.hardHistory Vt.Vt.scrollback) Vt.Vt.savedCursor
              Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  -- `abc` on two columns wraps `c` onto the second row, which ends the first soft, and a line feed
  -- there pushes the first row into the history with how it ends, which reading every row of the
  -- history hard reads hard
  rintro ⟨scr, hR, hS⟩
  have hv := hR (Vt.Vt.feed (.init 2 2) [0x61, 0x62, 0x63])
  have h1 :
    (Vt.Ref.Seq.apply (scr (Vt.Vt.feed (.init 2 2) [0x61, 0x62, 0x63])) .lf).history.map Prod.snd =
      [(Vt.Vt.feed (.init 2 2) [0x61, 0x62, 0x63]).rowEnd 0] := by
    rw [Vt.Conform.lf_history (scr (Vt.Vt.feed (.init 2 2) [0x61, 0x62, 0x63]))
        (by
          rw [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]; decide +kernel)
        (by
          rw [hv.2.2.2.2.2.2.2.1]; decide +kernel)
        (by
          rw [hv.2.2.2.2.2.2.2.2.2.1]; decide +kernel),
      List.map_eq_nil_iff.mp (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by decide +kernel)),
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
        (by
          rw [hv.2.1]; decide +kernel),
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [Vt.newest, Vt.sbCap]
  have h2 :=
    (hS _ .lf (.feed (.init 2 2) [0x61, 0x62, 0x63]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← h2, (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
  exact absurd h1 (by decide +kernel)

theorem vt_conforms_rejects_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              (Vt.Ref.droppedNewest Vt.Vt.scrollback) Vt.Vt.historyEnds Vt.Vt.savedCursor
              Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  -- a line feed on a terminal of one row pushes its row into the history, which dropping the
  -- history's newest row loses
  rintro ⟨scr, hR, hS⟩
  have hv := hR (Vt.Vt.init 1 1)
  have h1 : ((Vt.Ref.Seq.apply (scr (Vt.Vt.init 1 1)) .lf).history.map Prod.fst).length = 1 := by
    rw [Vt.Conform.lf_history (scr (Vt.Vt.init 1 1))
        (by
          rw [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]; decide +kernel)
        (by
          rw [hv.2.2.2.2.2.2.2.1]; decide +kernel)
        (by
          rw [hv.2.2.2.2.2.2.2.2.2.1]; decide +kernel),
      List.map_eq_nil_iff.mp (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by decide +kernel)),
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [Vt.newest, Vt.sbCap]
  have h2 :=
    (hS _ .lf (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← h2, (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
  exact absurd h1 (by decide +kernel)

theorem vt_conforms_rejects_newest_soft :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback (Vt.Ref.newestSoft Vt.Vt.getRow Vt.Vt.historyEnds) Vt.Vt.savedCursor
              Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  -- a line feed on a terminal of one row pushes its row into the history, ending hard, and blanks
  -- the row, where reading the history's newest row soft reads it soft
  rintro ⟨scr, hR, hS⟩
  have hv := hR (Vt.Vt.init 1 1)
  have h1 :
    (Vt.Ref.Seq.apply (scr (Vt.Vt.init 1 1)) .lf).history.map Prod.snd =
      [(Vt.Vt.init 1 1).rowEnd 0] := by
    rw [Vt.Conform.lf_history (scr (Vt.Vt.init 1 1))
        (by
          rw [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]; decide +kernel)
        (by
          rw [hv.2.2.2.2.2.2.2.1]; decide +kernel)
        (by
          rw [hv.2.2.2.2.2.2.2.2.2.1]; decide +kernel),
      List.map_eq_nil_iff.mp (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by decide +kernel)),
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
        (by
          rw [hv.2.1]; decide +kernel),
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [Vt.newest, Vt.sbCap]
  have h2 :=
    (hS _ .lf (.init 1 1) (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← h2, (hR _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Vt.Ref.newestSoft, ←
    Array.all_toList] at h1
  exact absurd h1 (by decide +kernel)

theorem vt_types :
    ∃ screen : Vt.Vt → Vt.Ref.Screen,
      (∀ v,
          Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
            (screen v)) ∧
        ∀ (v : Vt.Vt) (text : List Char),
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
            v.atBoundary = true →
            (∀ c ∈ text, Render.Printable c) →
            Vt.Ref.Same (screen (v.feed (text.flatMap String.utf8EncodeChar)))
              (text.foldl Vt.Ref.Screen.type (screen v)) :=
  ⟨Vt.Conform.screenOf, Vt.Conform.reads_screenOf, fun _ _ hv hb hp =>
    Vt.Conform.types_feed hv hb hp⟩

theorem vt_types_rejects_lone_narrow :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB])
                  (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB])
                      (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  rintro ⟨scr, hR, hS⟩
  have h := (hS _ [Char.ofNat 0x1F1EB] (.init 8 1) (by decide +kernel) (by decide +kernel)).2.2.2.1
  rw [(hR _).2.2.2.1, List.foldl_cons, List.foldl_nil,
    Vt.Conform.types_init_x (hR _) (by decide +kernel) (by decide +kernel)] at h
  exact absurd h (by decide +kernel)

theorem vt_types_rejects_flag_apart :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB, 0x1F1F7])
                  (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cuf 1) ++ Vt.Ref.utf8 [0x1F1F7])
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB, 0x1F1F7])
                      (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cuf 1) ++ Vt.Ref.utf8 [0x1F1F7])
                      Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ [Char.ofNat 0x1F1EB, Char.ofNat 0x1F1F7] (.init 8 1) (by decide +kernel)
        (by decide +kernel)).2.2.2.1
  rw [(hR _).2.2.2.1, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    Vt.Conform.types_flag_x (hR _)] at h
  exact absurd h (by decide +kernel)

theorem vt_types_rejects_two_em_narrow :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3A])
                  (Vt.Ref.utf8 [0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3A])
                      (Vt.Ref.utf8 [0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  rintro ⟨scr, hR, hS⟩
  have h := (hS _ [Char.ofNat 0x2E3A] (.init 8 1) (by decide +kernel) (by decide +kernel)).2.2.2.1
  rw [(hR _).2.2.2.1, List.foldl_cons, List.foldl_nil,
    Vt.Conform.types_init_x (hR _) (by decide +kernel) (by decide +kernel)] at h
  exact absurd h (by decide +kernel)

theorem vt_types_rejects_three_em_narrow :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3B])
                  (Vt.Ref.utf8 [0x2E3B] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3B])
                      (Vt.Ref.utf8 [0x2E3B] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  rintro ⟨scr, hR, hS⟩
  have h := (hS _ [Char.ofNat 0x2E3B] (.init 8 1) (by decide +kernel) (by decide +kernel)).2.2.2.1
  rw [(hR _).2.2.2.1, List.foldl_cons, List.foldl_nil,
    Vt.Conform.types_init_x (hR _) (by decide +kernel) (by decide +kernel)] at h
  exact absurd h (by decide +kernel)

theorem vt_types_rejects_vs16_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x2764]) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x2764]) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ [Char.ofNat 0x2764, Char.ofNat 0xFE0F] (.init 8 1) (by decide +kernel)
        (by decide +kernel)).2.2.2.1
  rw [(hR _).2.2.2.1, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    Vt.Conform.types_vs16_x (hR _)] at h
  exact absurd h (by decide +kernel)

theorem vt_never_narrower (sp : Vt.Ref.Split) (listed : sp ∈ Vt.Ref.splits) (a : Nat)
    (member : a ∈ sp.advances) : a ≤ ((Vt.Vt.init 8 1).feed sp.bytes).cursorPos.1 := by
  have all :
    ∀ sp ∈ Vt.Ref.splits, ∀ a ∈ sp.advances, a ≤ ((Vt.Vt.init 8 1).feed sp.bytes).cursorPos.1 := by
    decide +kernel
  exact all sp listed a member

theorem vt_never_narrower_rejects_lone_narrow :
    ¬∀ (sp : Vt.Ref.Split),
        sp ∈ Vt.Ref.splits →
          ∀ (a : Nat),
            a ∈ sp.advances →
              a ≤
                ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB, 0x78])
                      (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1) ++ Vt.Ref.utf8 [0x78])
                      Vt.Vt.feed)
                    (Vt.Vt.init 8 1) sp.bytes).cursorPos.1 := by
  intro h
  have m : (⟨[0x1F1EB, 0x78], 3, 3, 2, 2, 2⟩ : Vt.Ref.Split) ∈ Vt.Ref.splits := by
    simp [Vt.Ref.splits]
  exact absurd (h _ m 3 (by simp [Vt.Ref.Split.advances])) (by decide +kernel)

theorem vt_never_narrower_rejects_two_em_narrow :
    ¬∀ (sp : Vt.Ref.Split),
        sp ∈ Vt.Ref.splits →
          ∀ (a : Nat),
            a ∈ sp.advances →
              a ≤
                ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3A])
                      (Vt.Ref.utf8 [0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    (Vt.Vt.init 8 1) sp.bytes).cursorPos.1 := by
  intro h
  have m : (⟨[0x2E3A], 2, 1, 1, 1, 1⟩ : Vt.Ref.Split) ∈ Vt.Ref.splits := by simp [Vt.Ref.splits]
  exact absurd (h _ m 2 (by simp [Vt.Ref.Split.advances])) (by decide +kernel)

theorem vt_never_narrower_rejects_vs16_dropped :
    ¬∀ (sp : Vt.Ref.Split),
        sp ∈ Vt.Ref.splits →
          ∀ (a : Nat),
            a ∈ sp.advances →
              a ≤
                ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x2764]) Vt.Vt.feed)
                    (Vt.Vt.init 8 1) sp.bytes).cursorPos.1 := by
  intro h
  have m : (⟨[0x2764, 0xFE0F], 2, 2, 1, 2, 1⟩ : Vt.Ref.Split) ∈ Vt.Ref.splits := by
    simp [Vt.Ref.splits]
  exact absurd (h _ m 2 (by simp [Vt.Ref.Split.advances])) (by decide +kernel)

theorem vt_columns (text : List Char) (printable : ∀ c ∈ text, Render.Printable c) (n : Nat)
    (room : 1 + Vt.Ref.columns text < Vt.clampDim n) :
    ((Vt.Vt.init n 1).feed ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
      1 + Vt.Ref.columns text := by
  have hS :=
    Vt.Conform.types_feed (text := ' ' :: text) (Vt.Live.init n 1) rfl fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact printable c hc
  rw [← (Vt.Conform.reads_screenOf _).2.2.2.1, hS.2.2.2.1]
  exact Vt.Conform.typed_x rfl rfl rfl rfl rfl room

theorem vt_columns_rejects_vs16_dropped :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x20, 0x2764])
                      Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  intro h
  exact
    absurd (h [Char.ofNat 0x2764, Char.ofNat 0xFE0F] (by decide +kernel) 8 (by decide +kernel))
      (by decide +kernel)

theorem vt_columns_rejects_two_em_narrow :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x2E3A])
                      (Vt.Ref.utf8 [0x20, 0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  intro h
  exact absurd (h [Char.ofNat 0x2E3A] (by decide +kernel) 8 (by decide +kernel)) (by decide +kernel)

theorem vt_columns_rejects_three_em_narrow :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x2E3B])
                      (Vt.Ref.utf8 [0x20, 0x2E3B] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  intro h
  exact absurd (h [Char.ofNat 0x2E3B] (by decide +kernel) 8 (by decide +kernel)) (by decide +kernel)

theorem vt_columns_rejects_lone_narrow :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x1F1EB, 0x78])
                      (Vt.Ref.utf8 [0x20, 0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1) ++
                        Vt.Ref.utf8 [0x78])
                      Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  intro h
  exact
    absurd (h [Char.ofNat 0x1F1EB, Char.ofNat 0x78] (by decide +kernel) 8 (by decide +kernel))
      (by decide +kernel)

theorem vt_columns_rejects_flag_apart :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x1F1EB, 0x1F1F7])
                      (Vt.Ref.utf8 [0x20, 0x1F1EB] ++ Vt.Ref.Seq.bytes (.cuf 1) ++
                        Vt.Ref.utf8 [0x1F1F7])
                      Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  intro h
  exact
    absurd (h [Char.ofNat 0x1F1EB, Char.ofNat 0x1F1F7] (by decide +kernel) 8 (by decide +kernel))
      (by decide +kernel)

theorem vt_keeps (v : Vt.Vt) (k : Vt.Ref.Kept) (between : v.atBoundary = true) (ok : k.Ok) :
    (∀ y, (v.feed k.bytes).getRow y = v.getRow y) ∧
      (∀ y, (v.feed k.bytes).rowEnd y = v.rowEnd y) ∧
      (v.feed k.bytes).cursorPos = v.cursorPos ∧
      (v.feed k.bytes).getPen = v.getPen ∧
      (v.feed k.bytes).getModes = v.getModes ∧
      (v.feed k.bytes).getSlots = v.getSlots ∧
      Vt.stick (v.feed k.bytes) = Vt.stick v ∧
      (v.feed k.bytes).windowTitle = v.windowTitle ∧ (v.feed k.bytes).atBoundary = true :=
  Vt.Conform.keeps_all between k ok

theorem vt_keeps_rejects_unescaped :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).atBoundary = true := by
  -- a sixel image's data prints once its ESCs are gone
  intro h
  have row :=
    (h (Vt.Vt.init 4 1) (.sixel [0x41]) (by decide +kernel)
          (by
            unfold Vt.Ref.Kept.Ok; decide)).1
      0
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem vt_keeps_rejects_sixel_moves :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- a sixel image, after which the wrong emulator moves the cursor to the next line
  have kept :=
    (h (Vt.Vt.init 4 2) (.sixel [0x41]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_link_underlines :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- a hyperlink, after which the wrong emulator underlines
  have kept :=
    (h (Vt.Vt.init 4 2) (.hyperlink [] [0x78]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_data_runs :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- an APC string holding SO, which the wrong emulator runs, shifting out
  have kept :=
    (h (Vt.Vt.init 4 2) (.apc [0x0E]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.2.2.2.1
  exact absurd (congrArg Vt.Sticky.so kept) (by decide +kernel)

theorem vt_keeps_rejects_link_titles :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- a hyperlink, which the wrong emulator reads as a title
  have kept :=
    (h (Vt.Vt.init 4 2) (.hyperlink [] [0x78]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.2.2.2.2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- an empty APC string, whose ST the wrong emulator leaves without its backslash
  have kept :=
    (h (Vt.Vt.init 4 2) (.apc []) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.2.2.2.2.2
  exact absurd kept (by decide +kernel)

theorem wraps_early (v : Vt.Vt) (c : Char) (y : Nat)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (wide : Vt.Ref.width c = 2) (wrap : v.getModes.wrap = true)
    (absolute : v.getModes.origin = false) (room : 2 ≤ v.colCount)
    (below :
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot)
    (lone :
      Vt.Ref.regional c = true →
        ∀ x,
          v.colCount ≤ x + 3 →
            x + 1 < v.colCount →
            Vt.Ref.regional ((v.getRow y).getD x default).base = true →
            ((v.getRow y).getD x default).marks ≠ []) :
    Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.stick
      ({ base := c, width := 2, pen := v.getPen } : Vt.Cell) y v
      (v.feed (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c))) :=
  Vt.Conform.wraps_early v c y hv between wide wrap absolute room below lone

theorem wraps_early_rejects_hard :
    ¬∀ (v : Vt.Vt) (c : Char) (y : Nat),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Ref.width c = 2 →
          v.getModes.wrap = true →
          v.getModes.origin = false →
          2 ≤ v.colCount →
          (y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨
            (Vt.stick v).top < y ∧ y = (Vt.stick v).bot) →
          (Vt.Ref.regional c = true →
            ∀ x,
              v.colCount ≤ x + 3 →
                x + 1 < v.colCount →
                Vt.Ref.regional ((v.getRow y).getD x default).base = true →
                ((v.getRow y).getD x default).marks ≠ []) →
          Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.hard)
            Vt.stick ({ base := c, width := 2, pen := v.getPen } : Vt.Cell) y v
            (v.feed
              (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c))) := by
  intro h
  -- a wide character at the last column of a screen two columns wide: the row it leaves ends
  -- padded, where the wrong reading has every row end hard
  have h1 :=
    (h (Vt.Vt.init 2 2) '\u4E2D' 0 (.init 2 2) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (fun hr => absurd hr (by decide +kernel))).1
  exact absurd h1 (by decide)

theorem vs16_wraps_early (v : Vt.Vt) (c : Char) (y : Nat)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (printable : Render.Printable c) (narrow : Vt.Ref.width c = 1)
    (drawn :
      Vt.Ref.decGraphic c = c ∨
        ((Vt.stick v).so && (Vt.stick v).g1 || !(Vt.stick v).so && (Vt.stick v).g0) = false)
    (wrap : v.getModes.wrap = true) (absolute : v.getModes.origin = false) (room : 2 ≤ v.colCount)
    (below :
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot) :
    Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.stick
      ({ base := c, marks := ['\uFE0F'], width := 2, pen := v.getPen } : Vt.Cell) y v
      (v.feed
        (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c) ++
          Vt.Ref.utf8 [0xFE0F])) :=
  Vt.Conform.vs16_wraps_early v c y hv between printable narrow drawn wrap absolute room below

theorem vs16_wraps_early_rejects_kept :
    ¬∀ (v : Vt.Vt) (c : Char) (y : Nat),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs
              (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#') ++ Vt.Ref.utf8 [0xFE0F])
              (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#')) Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Render.Printable c →
          Vt.Ref.width c = 1 →
          (Vt.Ref.decGraphic c = c ∨
            ((Vt.stick v).so && (Vt.stick v).g1 || !(Vt.stick v).so && (Vt.stick v).g0) = false) →
          v.getModes.wrap = true →
          v.getModes.origin = false →
          2 ≤ v.colCount →
          (y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨
            (Vt.stick v).top < y ∧ y = (Vt.stick v).bot) →
          Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.stick
            ({ base := c, marks := ['\uFE0F'], width := 2, pen := v.getPen } : Vt.Cell) y v
            ((Vt.Ref.readsAs
                (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#') ++
                  Vt.Ref.utf8 [0xFE0F])
                (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#')) Vt.Vt.feed)
              v
              (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c) ++
                Vt.Ref.utf8 [0xFE0F])) := by
  intro h
  have h1 :=
    (h (Vt.Vt.init 2 2) '#' 0 (.init 2 2) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)).1
  exact absurd h1 (by decide +kernel)

theorem pad_softens (v : Vt.Vt) (k : Vt.Ref.Unpad)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true)
    (padded :
      Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd Vt.Vt.historyEnds
        Vt.Vt.getModes Vt.stick k v) :
    Vt.Ref.Unpad.Unpadded Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.historyEnds Vt.stick k v
        (v.feed (k.bytes (Vt.stick v))) ∧
      ∀ c : Vt.Ref.Unpad,
        ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
          c.like j = true ∧
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w ∧
            w.atBoundary = true ∧
            Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd Vt.Vt.historyEnds
              Vt.Vt.getModes Vt.stick j w ∧
            Vt.Ref.Unpad.Softens Vt.Vt.rowEnd Vt.Vt.historyEnds Vt.stick j w
              (w.feed (j.bytes (Vt.stick w))) :=
  ⟨Vt.Softens.unpadded_feed v k hv between padded, Vt.Softens.softens_some⟩

theorem pad_softens_rejects_hardened :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Unpad),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
            Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount (Vt.Ref.softHard Vt.Vt.rowEnd)
                Vt.Vt.historyEnds Vt.Vt.getModes Vt.stick k v →
              Vt.Ref.Unpad.Unpadded Vt.Vt.getRow (Vt.Ref.softHard Vt.Vt.rowEnd) Vt.Vt.historyEnds
                  Vt.stick k v (v.feed (k.bytes (Vt.stick v))) ∧
                ∀ c : Vt.Ref.Unpad,
                  ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
                    c.like j = true ∧
                      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
                          w ∧
                        w.atBoundary = true ∧
                          Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount
                              (Vt.Ref.softHard Vt.Vt.rowEnd) Vt.Vt.historyEnds Vt.Vt.getModes
                              Vt.stick j w ∧
                            Vt.Ref.Unpad.Softens (Vt.Ref.softHard Vt.Vt.rowEnd) Vt.Vt.historyEnds
                              Vt.stick j w (w.feed (j.bytes (Vt.stick w))) :=
  Vt.Softens.rejects_hardened

theorem pad_softens_rejects_history_hardened :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Unpad),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
            Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd
                (Vt.Ref.historySoftHard Vt.Vt.historyEnds) Vt.Vt.getModes Vt.stick k v →
              Vt.Ref.Unpad.Unpadded Vt.Vt.getRow Vt.Vt.rowEnd
                  (Vt.Ref.historySoftHard Vt.Vt.historyEnds) Vt.stick k v
                  (v.feed (k.bytes (Vt.stick v))) ∧
                ∀ c : Vt.Ref.Unpad,
                  ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
                    c.like j = true ∧
                      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
                          w ∧
                        w.atBoundary = true ∧
                          Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd
                              (Vt.Ref.historySoftHard Vt.Vt.historyEnds) Vt.Vt.getModes
                              Vt.stick j w ∧
                            Vt.Ref.Unpad.Softens Vt.Vt.rowEnd
                              (Vt.Ref.historySoftHard Vt.Vt.historyEnds) Vt.stick j w
                              (w.feed (j.bytes (Vt.stick w))) :=
  Vt.Softens.rejects_history_hardened

theorem pad_softens_rejects_padded :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Unpad),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
            Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount
                (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded) Vt.Vt.historyEnds Vt.Vt.getModes
                Vt.stick k v →
              Vt.Ref.Unpad.Unpadded Vt.Vt.getRow (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded)
                  Vt.Vt.historyEnds Vt.stick k v (v.feed (k.bytes (Vt.stick v))) ∧
                ∀ c : Vt.Ref.Unpad,
                  ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
                    c.like j = true ∧
                      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
                          w ∧
                        w.atBoundary = true ∧
                          Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount
                              (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded) Vt.Vt.historyEnds
                              Vt.Vt.getModes Vt.stick j w ∧
                            Vt.Ref.Unpad.Softens (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded)
                              Vt.Vt.historyEnds Vt.stick j w (w.feed (j.bytes (Vt.stick w))) :=
  Vt.Softens.rejects_padded

theorem pads_kept (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
      Vt.Vt.historyEnds Vt.stick v :=
  (Vt.padsOk_of_liveReachable Vt.padsOk_of_decodable hv).padsKept
    (Vt.renderable_of_liveReachable hv)

theorem pads_kept_rejects_open :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (fun (_ : Vt.Vt) => True) v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick v := by
  intro h
  have :=
    (h { Vt.Vt.init 2 2 with ends := #[.padded] } (.ofDecoded trivial)).2.2.1 0 (by decide +kernel)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem pads_kept_rejects_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
            (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded) Vt.Vt.scrollback Vt.Vt.historyEnds
            Vt.stick v := by
  intro h
  have := (h (Vt.Vt.init 2 2) (.init 2 2)).2.2.1 0 (by decide +kernel) rfl
  exact absurd this (by decide +kernel)

theorem pads_kept_rejects_first_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
            (fun (v : Vt.Vt) (y : Nat) => if y = 0 then Vt.End.padded else Vt.Vt.rowEnd v y)
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick v := by
  intro h
  have := (h (Vt.Vt.init 2 2) (.init 2 2)).2.2.1 0 (by decide +kernel) (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem pads_kept_rejects_history_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
            (fun (v : Vt.Vt) => (Vt.Vt.historyEnds v).map fun _ => Vt.End.padded) Vt.stick
            v := by
  intro h
  have :=
    (h (Vt.Vt.feed (.init 2 1) [0x0A]) (.feed (.init 2 1) [0x0A])).2.2.2 0 (by decide +kernel)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem pads_kept_rejects_oldest_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
            (fun (_ : Vt.Vt) => [Vt.End.padded]) Vt.stick v := by
  intro h
  have :=
    (h (Vt.Vt.feed (.init 2 1) [0x0A]) (.feed (.init 2 1) [0x0A])).2.2.2 0 (by decide +kernel)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem cells_fit (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.CellsFit Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.scrollback v := by
  refine ⟨fun y hy => ?_, fun row hr => (Vt.historyLaid_of_liveReachable hv).laid row hr⟩
  obtain ⟨hs, hg⟩ := (Vt.renderable_of_liveReachable hv).main
  have hy' : y < v.grid.size := Nat.lt_of_lt_of_eq hy hs.symm
  have h := Vt.laid_of_rowOk (hg y)
  unfold Vt.RowFits Vt.Vt.getRow
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy', Option.getD_some] at h ⊢
  exact h

theorem cells_fit_rejects_open :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (fun (_ : Vt.Vt) => True) v →
          Vt.CellsFit Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.scrollback v := by
  intro h
  have row : Vt.Ref.laid _ = true :=
    (h { Vt.Vt.init 1 1 with grid := #[#[{ width := 0 }]] } (.ofDecoded trivial)).1 0
      (by decide +kernel)
  exact absurd row (by decide +kernel)

theorem cells_fit_rejects_screen_shadow :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.CellsFit Vt.Vt.rowCount (fun (_ : Vt.Vt) (_ : Nat) => #[({ width := 0 } : Vt.Cell)])
            Vt.Vt.scrollback v := by
  intro h
  have row : Vt.Ref.laid _ = true := (h (Vt.Vt.init 1 1) (.init 1 1)).1 0 (by decide +kernel)
  exact absurd row (by decide +kernel)

theorem cells_fit_rejects_history_shadow :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.CellsFit Vt.Vt.rowCount Vt.Vt.getRow
            (fun (_ : Vt.Vt) => [#[({ width := 0 } : Vt.Cell)]]) v := by
  intro h
  have row : Vt.Ref.laid _ = true :=
    (h (Vt.Vt.init 1 1) (.init 1 1)).2 _ (List.mem_singleton_self _)
  exact absurd row (by decide +kernel)

theorem erase_saved (v : Vt.Vt) (between : v.atBoundary = true) :
    Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (v.feed Vt.Ref.eraseSaved) ∧
      (v.feed Vt.Ref.eraseSaved).getPen = v.getPen ∧
      (v.feed Vt.Ref.eraseSaved).getModes = v.getModes ∧
      (v.feed Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
      (v.feed Vt.Ref.eraseSaved).atBoundary = true ∧
      (v.feed Vt.Ref.eraseSaved).scrollback = [] ∧
      ∀ later : List UInt8,
        Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
            (v.feed (0x7F :: later)) (v.feed (Vt.Ref.eraseSaved ++ later)) ∧
          (v.feed (Vt.Ref.eraseSaved ++ later)).getPen = (v.feed (0x7F :: later)).getPen ∧
          ({ (v.feed (Vt.Ref.eraseSaved ++ later)).getModes with mouse := 0 } : Vt.Modes) =
            { (v.feed (0x7F :: later)).getModes with mouse := 0 } ∧
          (v.feed (Vt.Ref.eraseSaved ++ later)).atBoundary =
            (v.feed (0x7F :: later)).atBoundary := by
  rw [Vt.Conform.feed_eraseSaved between]
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, between, rfl, fun later => ?_⟩
  have reads := Vt.Conform.eraseSaved_reads between later
  exact
    ⟨⟨(congrArg Vt.Vt.colCount reads :), (congrArg Vt.Vt.rowCount reads :), fun y _ =>
        (congrArg (Vt.Vt.getRow · y) reads :), (congrArg Vt.Vt.cursorPos reads :),
        (congrArg Vt.stick reads :)⟩,
      (congrArg Vt.Vt.getPen reads :), (congrArg Vt.Vt.getModes reads :),
      (congrArg Vt.Vt.atBoundary reads :)⟩

theorem erase_saved_rejects_ignored :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved) ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).getPen = v.getPen ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).getModes = v.getModes ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).atBoundary = true ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).scrollback = [] ∧
            ∀ later : List UInt8,
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later))
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)) ∧
                ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getPen =
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later)).getPen ∧
                ({ ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getModes with
                      mouse := 0 } :
                    Vt.Modes) =
                  { ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later)).getModes with mouse := 0 } ∧
                ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).atBoundary =
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later)).atBoundary := by
  intro h
  -- a line feed on a terminal of one row keeps its row as history, which an ignored ED 3 keeps
  exact
    absurd (h ((Vt.Vt.init 1 1).feed [0x0A]) (by decide +kernel)).2.2.2.2.2.1 (by decide +kernel)

theorem erase_saved_rejects_blanking :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved) ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).getPen = v.getPen ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).getModes = v.getModes ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).atBoundary = true ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).scrollback = [] ∧
            ∀ later : List UInt8,
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later))
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)) ∧
                ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getPen =
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later)).getPen ∧
                ({ ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getModes with
                      mouse := 0 } :
                    Vt.Modes) =
                  { ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later)).getModes with mouse := 0 } ∧
                ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).atBoundary =
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later)).atBoundary := by
  intro h
  -- an `A` printed on a fresh terminal two columns wide, which an ED 3 that blanks erases
  exact
    absurd ((h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel)).1.2.2.1 0 (by decide +kernel))
      (by decide +kernel)

theorem erase_saved_rejects_tabless :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved) ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).getPen = v.getPen ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).getModes = v.getModes ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).atBoundary = true ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).scrollback = [] ∧
            ∀ later : List UInt8,
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later))
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)) ∧
                ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getPen =
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later)).getPen ∧
                ({ ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getModes with
                      mouse := 0 } :
                    Vt.Modes) =
                  { ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later)).getModes with mouse := 0 } ∧
                ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).atBoundary =
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later)).atBoundary := by
  intro h
  -- a tab on a fresh terminal ten columns wide stops at column 8, and at the margin once an ED 3
  -- has cleared the tab stops
  exact
    absurd ((h (Vt.Vt.init 10 1) (by decide +kernel)).2.2.2.2.2.2 [0x09]).1.2.2.2.1
      (by decide +kernel)

theorem reset_erases (v : Vt.Vt) (between : v.atBoundary = true) :
    (v.feed [0x1B, 0x63]).scrollback = [] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  exact
    (congrArg Vt.Vt.scrollback (Vt.Conform.esc_feed_ground 0x63 ground.1 ground.2 rfl rfl)).trans
      rfl

theorem reset_erases_rejects_kept :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x1B, 0x63] (Vt.Ref.Seq.bytes (.ed 2)) Vt.Vt.feed v
                [0x1B, 0x63]).scrollback =
            [] := by
  intro h
  -- a line feed on a terminal of one row keeps its row as history, which a RIS read as ED 2 keeps
  exact absurd (h ((Vt.Vt.init 1 1).feed [0x0A]) (by decide +kernel)) (by decide +kernel)

end Terminal
