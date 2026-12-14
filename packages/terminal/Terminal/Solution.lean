module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Title
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Unfinished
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
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Repeat

/-! The VT toolkit's headline theorems, proved of the toolkit: `lake comparator` checks that
these are exactly the statements of `Challenge.lean`. -/

public section

namespace Terminal

theorem replay_restores (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        Vt.Restores (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
          Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
          Vt.Vt.getModes Vt.stick Vt.Vt.atBoundary v w (w.feed bytes) :=
  Render.restores budget positive v w

theorem replay_restores_rejects_resaved :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            ∃ bytes,
              Replay.Emits Replay.next budget
                  ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x37])) v) bytes ∧
                Vt.Restores
                  (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                  Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
                  Vt.Vt.getModes Vt.stick Vt.Vt.atBoundary v w (w.feed bytes) := by
  intro h
  -- DECSC at the start of a row, then `A`: a repaint that saves the cursor with DECSC itself, as
  -- the repaint of the terminal after another DECSC does, shows the same row and cursor, and DECRC
  -- then puts `B` over the `A` on the terminal but beside it on the receiver
  obtain ⟨bytes, emits, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 2 1).feed [0x1B, 0x37, 0x41]) (Vt.Vt.init 2 1)
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start (((Vt.Vt.init 2 1).feed [0x1B, 0x37, 0x41]).feed [0x1B, 0x37]))
      (Render.synced (((Vt.Vt.init 2 1).feed [0x1B, 0x37, 0x41]).feed [0x1B, 0x37])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have row :=
    ((live (.feed (.init 2 1) _) (.init 2 1) (by decide +kernel) (by decide +kernel)).2
          (by decide +kernel) [0x1B, 0x38, 0x42]).1.2.2.1
      0 (by decide +kernel)
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem replay_history (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w)
    (hcols : w.colCount = v.colCount) (hrows : w.rowCount = v.rowCount)
    (retained : (Render.sbRows v).isEmpty = false) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        (w.feed bytes).scrollback = (Render.sbRows v).toList := by
  obtain ⟨hc, hr, hlive⟩ := Render.syncBegin_keeps w
  refine ⟨Render.synced v, ?_, ?_⟩
  · rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  · rw [Render.feed_synced]
    exact
      Render.restore_sb_reachable v (w.feed Render.syncBegin) (hlive hw) hv (hc.trans hcols)
        (hr.trans hrows) retained

theorem replay_history_rejects_silence :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (fun _ _ => none) budget (Replay.start v) bytes ∧
                  (w.feed bytes).scrollback = (Render.sbRows v).toList := by
  intro h
  obtain ⟨bytes, emits, history⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1)
      (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  cases emits with
  | step next => cases next
  | done =>
    rw [Render.sbRows_observed] at history
    exact absurd (congrArg List.length history) (by decide +kernel)

theorem replay_synchronized (budget : Nat) (positive : 0 < budget) (v : Vt.Vt)
    (bytes : Render.Bytes) (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    ∃ body,
      bytes = Render.syncBegin ++ body ++ Render.syncEnd ∧
        ¬Render.syncBegin <:+: body ∧ ¬Render.syncEnd <:+: body := by
  have streamed : Replay.Emits Replay.next budget (Replay.start v) (Render.synced v) := by
    rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  rw [Replay.Emits.unique emits streamed]
  exact ⟨Render.restore v, rfl, (Render.restore_noBracket v).1, (Render.restore_noBracket v).2.1⟩

theorem replay_synchronized_rejects_bare :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits Replay.next budget (Replay.unbracketed Replay.start Replay.next v)
                  bytes →
                ∃ body,
                  bytes = Render.syncBegin ++ body ++ Render.syncEnd ∧
                    ¬Render.syncBegin <:+: body ∧ ¬Render.syncEnd <:+: body := by
  intro h
  -- past its first step, the opening bracket, a repaint starts with the ST that grounds its
  -- receiver, `ESC \`, where a synchronized update has `ESC [`
  obtain ⟨body, eq, -, -⟩ :=
    h 1 Nat.one_pos (Vt.Vt.init 1 1) _
      (Replay.emits_remaining 1 Nat.one_pos
        (Replay.unbracketed Replay.start Replay.next (Vt.Vt.init 1 1)))
  have lead := congrArg (List.take 2) eq
  have bare :
    (Replay.remaining (Replay.unbracketed Replay.start Replay.next (Vt.Vt.init 1 1))).take 2 =
      [0x1B, 0x5C] := by
    decide +kernel
  rw [bare] at lead
  simp [Render.syncBegin] at lead

theorem history_grows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    (∀ bytes : List UInt8,
        v.atBoundary = true →
          Vt.mayErase bytes = false →
          ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
      ∀ cols rows : Nat,
        ∃ added,
          (v.resize cols rows).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added) ∧
            ((Vt.stick v).alt = false →
              added = (List.range (v.rowCount - (v.resize cols rows).rowCount)).map v.getRow) := by
  have good := Vt.good_of_liveReachable hv
  exact
    ⟨fun bytes hb he => Vt.history_feed good hb bytes he, fun cols rows =>
      Vt.history_resize good (Vt.renderable_of_liveReachable hv) cols rows⟩

theorem history_grows_rejects_lost :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added,
                  ((fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) v bytes).scrollback =
                    Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            ∀ cols rows : Nat,
              ∃ added,
                (v.resize cols rows).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added) ∧
                  ((Vt.stick v).alt = false →
                    added =
                      (List.range (v.rowCount - (v.resize cols rows).rowCount)).map v.getRow) := by
  intro h
  -- A shrink from two rows to one leaves one row of history, which the lost output drops.
  obtain ⟨added, history⟩ :=
    (h ((Vt.Vt.init 1 2).resize 1 1) (.resize (.init 1 2) 1 1)).1 [] (by decide +kernel) rfl
  have lengths := congrArg List.length history
  have none : (Vt.Vt.init 1 1).scrollback.length = 0 := by decide +kernel
  have one : ((Vt.Vt.init 1 2).resize 1 1).scrollback.length = 1 := by decide +kernel
  have cap : Vt.sbCap = 10000 := rfl
  simp only [Vt.newest, List.length_drop, List.length_append, none, one, cap] at lengths
  omega

theorem history_grows_rejects_resize_erases :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            ∀ cols rows : Nat,
              ∃ added,
                (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize v cols rows).scrollback =
                    Vt.newest Vt.sbCap (v.scrollback ++ added) ∧
                  ((Vt.stick v).alt = false →
                    added =
                      (List.range
                            (v.rowCount -
                              (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize v cols rows).rowCount)).map
                        v.getRow) := by
  intro h
  -- a line feed on a terminal of one row keeps its row as history, which the erasing resize drops
  obtain ⟨added, history, -⟩ := (h ((Vt.Vt.init 1 1).feed [0x0A]) (.feed (.init 1 1) [0x0A])).2 1 1
  have lengths := congrArg List.length history
  have none :
    (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize ((Vt.Vt.init 1 1).feed [0x0A]) 1 1).scrollback.length =
      0 := by
    decide +kernel
  have one : ((Vt.Vt.init 1 1).feed [0x0A]).scrollback.length = 1 := by decide +kernel
  have cap : Vt.sbCap = 10000 := rfl
  simp only [Vt.newest, List.length_drop, List.length_append, none, one, cap] at lengths
  omega

theorem live_shape (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    1 ≤ v.colCount ∧
      v.colCount ≤ 1000 ∧
      1 ≤ v.rowCount ∧
      v.rowCount ≤ 1000 ∧
      (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
      v.cursorPos.1 < v.colCount ∧
      v.cursorPos.2 < v.rowCount ∧
      v.scrollback.length ≤ Vt.sbCap ∧
      (∀ cols rows : Nat,
        (v.resize cols rows).colCount = Vt.clampDim cols ∧
          (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
      ∀ cols rows : Nat,
        (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
          (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
          (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧ (Vt.Vt.init cols rows).scrollback = [] := by
  have good := Vt.good_of_liveReachable hv
  have shaped := Vt.renderable_of_liveReachable hv
  refine
    ⟨good.colsPos, good.colsLe, good.rowsPos, good.rowsLe, fun y hy => ?_, good.curX, good.curY, ?_,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · have row := (shaped.main.2 y).size
    have inside : y < v.grid.size := by
      rw [shaped.main.1]; exact hy
    simp only [Vt.Vt.getRow, Vt.Vt.colCount, Array.getD, inside, dite_true] at row ⊢
    exact row
  · simp only [Vt.Vt.scrollback, Vt.Ring.toList, List.length_append, List.length_drop,
      List.length_take, Array.length_toList]
    have := good.sbLe
    simp only [Vt.Ring.size] at this
    omega

theorem live_shape_rejects_empty :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount,
              ((fun (_ : Vt.Vt) (_ : Nat) => (#[] : Vt.Row)) v y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  have empty := (h (Vt.Vt.init 1 1) (.init 1 1)).2.2.2.2.1 0 (by decide +kernel)
  exact absurd empty (by decide +kernel)

theorem live_shape_rejects_extra_column :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ Vt.onePast Vt.Vt.colCount v ∧
            Vt.onePast Vt.Vt.colCount v ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = Vt.onePast Vt.Vt.colCount v) ∧
            v.cursorPos.1 < Vt.onePast Vt.Vt.colCount v ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              Vt.onePast Vt.Vt.colCount (v.resize cols rows) = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              Vt.onePast Vt.Vt.colCount (Vt.Vt.init cols rows) = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  -- a fresh terminal of 1000 columns, the most a terminal has, which one more passes
  exact absurd (h (Vt.Vt.init 1000 1) (.init 1000 1)).2.1 (by decide +kernel)

theorem live_shape_rejects_extra_row :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ Vt.onePast Vt.Vt.rowCount v ∧
            Vt.onePast Vt.Vt.rowCount v ≤ 1000 ∧
            (∀ y < Vt.onePast Vt.Vt.rowCount v, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < Vt.onePast Vt.Vt.rowCount v ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                Vt.onePast Vt.Vt.rowCount (v.resize cols rows) = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                Vt.onePast Vt.Vt.rowCount (Vt.Vt.init cols rows) = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  -- a fresh terminal of 1000 rows, the most a terminal has, which one more passes
  exact absurd (h (Vt.Vt.init 1 1000) (.init 1 1000)).2.2.2.1 (by decide +kernel)

theorem live_shape_rejects_column_from_one :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            (Vt.fromOne .column Vt.Vt.cursorPos v).1 < v.colCount ∧
            (Vt.fromOne .column Vt.Vt.cursorPos v).2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                Vt.fromOne .column Vt.Vt.cursorPos (Vt.Vt.init cols rows) = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  -- a fresh terminal of one cell, whose cursor's column counted from 1 is past its one column
  exact absurd (h (Vt.Vt.init 1 1) (.init 1 1)).2.2.2.2.2.1 (by decide +kernel)

theorem live_shape_rejects_row_from_one :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            (Vt.fromOne .row Vt.Vt.cursorPos v).1 < v.colCount ∧
            (Vt.fromOne .row Vt.Vt.cursorPos v).2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                Vt.fromOne .row Vt.Vt.cursorPos (Vt.Vt.init cols rows) = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  -- a fresh terminal of one cell, whose cursor's row counted from 1 is past its one row
  exact absurd (h (Vt.Vt.init 1 1) (.init 1 1)).2.2.2.2.2.2.1 (by decide +kernel)

theorem live_shape_rejects_historyless :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.historyless ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  -- a shrink from two rows to one leaves one row of history, which no history holds
  exact
    absurd (h ((Vt.Vt.init 1 2).resize 1 1) (.resize (.init 1 2) 1 1)).2.2.2.2.2.2.2.1
      (by decide +kernel)

theorem live_shape_rejects_unresized :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (fun (w : Vt.Vt) (_ : Nat) (_ : Nat) => w) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              ((fun (w : Vt.Vt) (_ : Nat) (_ : Nat) => w) v cols rows).colCount = Vt.clampDim cols ∧
                ((fun (w : Vt.Vt) (_ : Nat) (_ : Nat) => w) v cols rows).rowCount =
                  Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  intro h
  -- a fresh terminal of 80 columns, which a resize to 200 that keeps it leaves at 80
  exact absurd ((h (Vt.Vt.init 80 24) (.init 80 24)).2.2.2.2.2.2.2.2.1 200 50).1 (by decide +kernel)

theorem live_shape_rejects_one_cell :
    ¬∀ (v : Vt.Vt),
        Vt.Live (fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).colCount = Vt.clampDim cols ∧
                ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).rowCount =
                  Vt.clampDim rows ∧
                ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).cursorPos = (0, 0) ∧
                ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).scrollback = [] := by
  intro h
  -- a fresh terminal asked for 80 columns, which one of a single cell does not have
  exact absurd ((h (Vt.Vt.init 1 1) (.init 1 1)).2.2.2.2.2.2.2.2.2 80 24).1 (by decide +kernel)

theorem quiesce_forgets (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    (Vt.Vt.quiesce v).atBoundary = true ∧
      Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (Vt.Vt.quiesce v) ∧
      (Vt.Vt.quiesce v).getPen = v.getPen ∧
      (Vt.Vt.quiesce v).getModes = v.getModes ∧
      (Vt.Vt.quiesce v).scrollback = v.scrollback ∧
      (Vt.Vt.quiesce v).windowTitle = v.windowTitle ∧
      (Vt.Vt.quiesce v).repeats = v.repeats ∧ Vt.Vt.Decodable (Vt.Vt.quiesce v) := by
  obtain ⟨ground, cols, rows, row, cursor, modes, pen, history, sticky, title⟩ :=
    Vt.quiesce_observed v
  exact
    ⟨ground, ⟨cols, rows, fun y _ => row y, cursor, sticky⟩, pen, modes, history, title, rfl,
      Vt.quiesce_decodable hv⟩

theorem quiesce_forgets_rejects_keeps :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (fun (w : Vt.Vt) => w) Vt.Vt.Decodable v →
          ((fun (w : Vt.Vt) => w) v).atBoundary = true ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((fun (w : Vt.Vt) => w) v) ∧
            ((fun (w : Vt.Vt) => w) v).getPen = v.getPen ∧
            ((fun (w : Vt.Vt) => w) v).getModes = v.getModes ∧
            ((fun (w : Vt.Vt) => w) v).scrollback = v.scrollback ∧
            ((fun (w : Vt.Vt) => w) v).windowTitle = v.windowTitle ∧
            ((fun (w : Vt.Vt) => w) v).repeats = v.repeats ∧
            Vt.Vt.Decodable ((fun (w : Vt.Vt) => w) v) := by
  intro h
  -- an ESC fed to a fresh terminal, which a quiesce that keeps it leaves inside a sequence
  exact absurd (h ((Vt.Vt.init 1 1).feed [0x1B]) (.feed (.init 1 1) [0x1B])).1 (by decide +kernel)

theorem quiesce_forgets_rejects_undecodable :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (fun (_ : Vt.Vt) => False) v →
          (Vt.Vt.quiesce v).atBoundary = true ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Vt.quiesce v) ∧
            (Vt.Vt.quiesce v).getPen = v.getPen ∧
            (Vt.Vt.quiesce v).getModes = v.getModes ∧
            (Vt.Vt.quiesce v).scrollback = v.scrollback ∧
            (Vt.Vt.quiesce v).windowTitle = v.windowTitle ∧
            (Vt.Vt.quiesce v).repeats = v.repeats ∧
            (fun (_ : Vt.Vt) => False) (Vt.Vt.quiesce v) := by
  intro h
  -- a fresh terminal, whose checkpoint a door that admits nothing refuses
  exact (h (Vt.Vt.init 1 1) (.init 1 1)).2.2.2.2.2.2.2

theorem quiesce_forgets_rejects_repeatless :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce)
            Vt.Vt.Decodable v →
          (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).atBoundary = true ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v) ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).getPen = v.getPen ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).getModes = v.getModes ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).scrollback = v.scrollback ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).windowTitle = v.windowTitle ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).repeats = v.repeats ∧
            Vt.Vt.Decodable (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v) := by
  intro h
  -- a printed `A`, the character REP repeats, which a quiesce followed by DEL forgets
  exact
    absurd (h ((Vt.Vt.init 2 1).feed [0x41]) (.feed (.init 2 1) [0x41])).2.2.2.2.2.2.1
      (by decide +kernel)

theorem quiesce_keeps (v : Vt.Vt) (pre : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (unfinished : Vt.Unfinished pre) :
    Vt.Vt.quiesce (v.feed pre) = v := Vt.quiesce_unfinished hv between unfinished

theorem quiesce_keeps_rejects_keeps :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (fun (w : Vt.Vt) => w) Vt.Vt.Decodable v →
          v.atBoundary = true → Vt.Unfinished pre → (fun (w : Vt.Vt) => w) (v.feed pre) = v := by
  intro h
  -- an ESC fed to a fresh terminal, which a quiesce that keeps it leaves inside a sequence
  exact
    absurd
      (congrArg Vt.Vt.atBoundary
        (h (Vt.Vt.init 1 1) [0x1B] (.init 1 1) (by decide +kernel) (.inl ⟨[], rfl, by simp⟩)))
      (by decide +kernel)

theorem quiesce_keeps_rejects_tabless :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (Vt.Ref.tabless Vt.Vt.feed Vt.Vt.quiesce)
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Unfinished pre → Vt.Ref.tabless Vt.Vt.feed Vt.Vt.quiesce (v.feed pre) = v := by
  intro h
  -- a TAB on a fresh screen ten columns wide stops at column 8, and with the stops cleared it
  -- runs to the margin
  exact
    absurd
      (congrArg (fun (w : Vt.Vt) => (w.feed [0x09]).cursorPos)
        (h (Vt.Vt.init 10 1) [0x1B] (.init 10 1) (by decide +kernel) (.inl ⟨[], rfl, by simp⟩)))
      (by decide +kernel)

theorem quiesce_keeps_rejects_resaves :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.quiesce)
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Unfinished pre → Vt.Ref.resaves Vt.Vt.feed Vt.Vt.quiesce (v.feed pre) = v := by
  intro h
  -- after a printed `A` the cursor stands at column 1, which DECRC restores once DECSC saved it,
  -- and a fresh screen's saved cursor is at the origin
  exact
    absurd
      (congrArg (fun (w : Vt.Vt) => (w.feed [0x1B, 0x38]).cursorPos)
        (h ((Vt.Vt.init 2 1).feed [0x41]) [0x1B] (.feed (.init 2 1) [0x41]) (by decide +kernel)
          (.inl ⟨[], rfl, by simp⟩)))
      (by decide +kernel)

theorem fit_keeps (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    v.fit = v := Vt.fit_of_renderable (Vt.renderable_of_liveReachable hv)

theorem fit_keeps_rejects_resets :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.resets Vt.Vt.feed v = v := by
  intro h
  -- RIS homes the cursor a printed `A` moved to column 1
  exact
    absurd (congrArg Vt.Vt.cursorPos (h ((Vt.Vt.init 2 1).feed [0x41]) (.feed (.init 2 1) [0x41])))
      (by decide +kernel)

theorem feed_inert (v : Vt.Vt) (bytes : List UInt8) (between : v.atBoundary = true)
    (nonempty : bytes ≠ [])
    (inert : ∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) :
    v.feed bytes = v.feed [0x7F] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  -- between sequences, each inert byte clears REP's character and keeps the rest, as DEL does
  have step (w : Vt.Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) (b : UInt8)
    (hb : b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) :
    w.step b = { w with last := none } := by
    have hosc : ∀ acc e, w.pstate ≠ .osc acc e := by
      intro acc e
      rw [hg]
      simp
    have hstr : ∀ sos, w.pstate ≠ .str sos true := by
      intro sos
      rw [hg]
      simp
    have hc1 : ∀ p, w.pstate ≠ .c1 p := by
      intro p
      rw [hg]
      simp
    refine Eq.trans ?_ (Vt.settle_false hg hu)
    rcases hb with del | low | ⟨above, below, notEsc, notSub⟩
    · subst del
      exact Vt.step_del_inert hu hosc hstr hc1
    · have below : b < 0x20 := by
        simp only [UInt8.lt_iff_toNat_lt] at low ⊢
        simp only [UInt8.reduceToNat] at low ⊢
        omega
      have notEsc : b ≠ 0x1B := by
        rintro rfl
        exact absurd low (by decide)
      have notCan : b ≠ 0x18 := by
        rintro rfl
        exact absurd low (by decide)
      have notSub : b ≠ 0x1A := by
        rintro rfl
        exact absurd low (by decide)
      exact Vt.step_c0_inert below (.inl low) notEsc notCan notSub hu hosc hstr hc1
    · by_cases can : b = 0x18
      · -- CAN, with no sequence to cancel, does nothing
        subst can
        rw [Vt.step_of_ground 0x18 hg, Vt.abortUtf8_idle 0x18 hu,
          Vt.prints_ctl w (.inl (by decide))]
        rfl
      · exact Vt.step_c0_inert below (.inr above) notEsc can notSub hu hosc hstr hc1
  -- once it is cleared, further inert bytes change nothing
  have rest :
    ∀ l : List UInt8,
      (∀ b ∈ l, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
        l.foldl Vt.Vt.step { v with last := none } = { v with last := none } := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons b l ih =>
      intro hl
      rw [List.foldl_cons, step { v with last := none } ground.1 ground.2 b (hl b (by simp))]
      exact ih (fun b hb => hl b (by simp [hb]))
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  show l.foldl Vt.Vt.step (v.step b) = v.step 0x7F
  rw [step v ground.1 ground.2 b (inert b (by simp)), step v ground.1 ground.2 0x7F (.inl rfl)]
  exact rest l (fun b' hb' => inert b' (by simp [hb']))

theorem feed_inert_rejects_print :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        v.atBoundary = true →
          bytes ≠ [] →
          (∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
          (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x7F then 0x3F else b))
              v bytes =
            (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x7F then 0x3F else b))
              v [0x7F] := by
  intro h
  -- a NUL, which moves no cursor, where the `?` the wrong part prints for DEL moves it
  have same :=
    congrArg Vt.Vt.cursorPos (h (Vt.Vt.init 2 2) [0x00] (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_inert_rejects_sub :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        v.atBoundary = true →
          bytes ≠ [] →
          (∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
          (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x18 then 0x1A else b))
              v bytes =
            (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x18 then 0x1A else b))
              v [0x7F] := by
  intro h
  -- a CAN, which moves no cursor, where the SUB the wrong part reads draws `␦` and moves it
  have same :=
    congrArg Vt.Vt.cursorPos (h (Vt.Vt.init 2 2) [0x18] (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem del_forgets (v : Vt.Vt) (between : v.atBoundary = true) :
    (v.feed [0x7F]).repeats = none ∧
      Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (v.feed [0x7F]) ∧
      (v.feed [0x7F]).getPen = v.getPen ∧
      (v.feed [0x7F]).getModes = v.getModes ∧
      (v.feed [0x7F]).scrollback = v.scrollback ∧
      (v.feed [0x7F]).windowTitle = v.windowTitle ∧
      (v.feed [0x7F]).atBoundary = true ∧ (v.repeats = none → v.feed [0x7F] = v) := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  rw [Vt.Conform.del_feed ground.1 ground.2]
  refine ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, between, fun h => ?_⟩
  exact (Vt.settle_false ground.1 ground.2).symm.trans (Vt.settle_of_none false h)

theorem del_forgets_rejects_kept :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).repeats = none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]) ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).getPen = v.getPen ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).getModes = v.getModes ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).scrollback = v.scrollback ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).windowTitle = v.windowTitle ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).atBoundary = true ∧
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F] = v) := by
  intro h
  -- a printed `A`, which DEL takes from REP and a DEL read as nothing leaves it
  exact absurd (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel)).1 (by decide +kernel)

theorem del_forgets_rejects_backspace :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).repeats = none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]) ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).getPen = v.getPen ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).getModes = v.getModes ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).scrollback = v.scrollback ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).windowTitle = v.windowTitle ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).atBoundary = true ∧
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F] = v) := by
  intro h
  -- a printed `A` leaves the cursor after it, where DEL leaves it and a backspace moves it back
  exact
    absurd (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel)).2.1.2.2.2.1 (by decide +kernel)

theorem unimplemented_keeps (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8)
    (between : v.atBoundary = true) (unimplemented : Vt.Unimplemented marker params final) :
    v.feed (Stream.Token.csi marker params final).bytes = v.feed [0x7F] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  obtain ⟨h1, h2, ⟨k, rfl, hk1, hk2, hn⟩ | ⟨rfl, rfl, hlen⟩⟩ := unimplemented
  · exact Vt.Marked.marked_keeps ground.1 ground.2 hk1 hk2 params h1 h2 hn
  · exact Vt.Marked.himouse_keeps ground.1 ground.2 params hlen

theorem unimplemented_keeps_rejects_unmarked :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.markerless Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.markerless Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.scrollback.length)
      (h ((Vt.Vt.init 1 2).feed [0x78]) (some 0x3F) [1, 1, 0] 0x53 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3F, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_graphics_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
              (Vt.Ref.csi [1, 1, 0] 0x53) Vt.Vt.feed v
              (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
              (Vt.Ref.csi [1, 1, 0] 0x53) Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.scrollback.length)
      (h ((Vt.Vt.init 1 2).feed [0x78]) (some 0x3F) [1, 1, 0] 0x53 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3F, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_title_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x54).bytes (Vt.Ref.csi [] 0x54)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x54).bytes (Vt.Ref.csi [] 0x54)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 2).feed [0x78]) (some 0x3E) [] 0x54 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_cursor_save :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1] 0x73).bytes (Vt.Ref.csi [] 0x73)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1] 0x73).bytes (Vt.Ref.csi [] 0x73)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => (w.feed [0x1B, 0x38]).cursorPos)
      (h ((Vt.Vt.init 2 1).feed [0x41]) (some 0x3F) [1] 0x73 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3F, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_margins_down :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x65).bytes (Vt.Ref.csi [] 0x65)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x65).bytes (Vt.Ref.csi [] 0x65)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 1 2) (some 0x3E) [] 0x65 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_format_home :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x66).bytes (Vt.Ref.csi [] 0x66)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x66).bytes (Vt.Ref.csi [] 0x66)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.cursorPos
      (h ((Vt.Vt.init 2 1).feed [0x41]) (some 0x3E) [] 0x66 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_format_tabs :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [3] 0x67).bytes (Vt.Ref.csi [3] 0x67)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [3] 0x67).bytes (Vt.Ref.csi [3] 0x67)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => (w.feed [0x09]).cursorPos)
      (h (Vt.Vt.init 10 1) (some 0x3E) [3] 0x67 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_marked_erase :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [2] 0x4A).bytes (Vt.Ref.csi [2] 0x4A)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [2] 0x4A).bytes (Vt.Ref.csi [2] 0x4A)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 1).feed [0x78]) (some 0x3E) [2] 0x4A (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_marked_insert :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [4] 0x68).bytes (Vt.Ref.csi [4] 0x68)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [4] 0x68).bytes (Vt.Ref.csi [4] 0x68)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.getModes
      (h (Vt.Vt.init 1 1) (some 0x3E) [4] 0x68 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_mouse_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi none [1, 1, 1, 1, 2] 0x54).bytes (Vt.Ref.csi [1] 0x54)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi none [1, 1, 1, 1, 2] 0x54).bytes (Vt.Ref.csi [1] 0x54)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 2).feed [0x78]) none [1, 1, 1, 1, 2] 0x54 (by decide +kernel)
        ⟨by decide, by decide, Or.inr ⟨rfl, rfl, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem selective_erase (v : Vt.Vt) (params : List Nat) (final : UInt8)
    (between : v.atBoundary = true) (erases : final = 0x4A ∨ final = 0x4B) :
    v.feed (Stream.Token.csi (some 0x3F) params final).bytes =
      v.feed (Stream.Token.csi none params final).bytes := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  exact Vt.Marked.selective_feed ground.1 ground.2 params erases

theorem selective_erase_rejects_decsed_ignored :
    ¬∀ (v : Vt.Vt) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          (final = 0x4A ∨ final = 0x4B) →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4A).bytes [] Vt.Vt.feed v
              (Stream.Token.csi (some 0x3F) params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4A).bytes [] Vt.Vt.feed v
              (Stream.Token.csi none params final).bytes := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 1).feed [0x78]) [2] 0x4A (by decide +kernel) (.inl rfl))
  exact absurd same (by decide +kernel)

theorem selective_erase_rejects_decsel_ignored :
    ¬∀ (v : Vt.Vt) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          (final = 0x4A ∨ final = 0x4B) →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4B).bytes [] Vt.Vt.feed v
              (Stream.Token.csi (some 0x3F) params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4B).bytes [] Vt.Vt.feed v
              (Stream.Token.csi none params final).bytes := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 1).feed [0x78]) [2] 0x4B (by decide +kernel) (.inr rfl))
  exact absurd same (by decide +kernel)

theorem late_marker_keeps (v : Vt.Vt) (body : List UInt8) (final : UInt8)
    (between : v.atBoundary = true) (late : Vt.LateMarked body)
    (ends : 0x40 ≤ final ∧ final ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [final]) = v.feed [0x7F] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  exact Vt.Marked.late_marked_keeps ground.1 ground.2 late ends.1 ends.2

theorem late_marker_keeps_rejects_remarked :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (final : UInt8),
        v.atBoundary = true →
          Vt.LateMarked body →
          0x40 ≤ final ∧ final ≤ 0x7E →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x3E, 0x31, 0x3F, 0x68] [0x1B, 0x5B, 0x3F, 0x31, 0x68]
              Vt.Vt.feed v ([0x1B, 0x5B] ++ body ++ [final]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x3E, 0x31, 0x3F, 0x68] [0x1B, 0x5B, 0x3F, 0x31, 0x68]
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.getModes
      (h (Vt.Vt.init 1 1) [0x3E, 0x31, 0x3F] 0x68 (by decide +kernel)
        ⟨by decide, [0x3E, 0x31], 0x3F, [], rfl, by simp, by decide, by decide⟩
        ⟨by decide, by decide⟩)
  exact absurd same (by decide +kernel)

theorem repeatAtMost_eq_repeat (v : Vt.Vt) (cap count : Nat) (f : Vt.Vt → Vt.Vt) :
    v.repeatAtMost cap count f = Nat.repeat f (min count cap) v :=
  Vt.repeatAtMost_eq_repeat v cap count f

theorem repeatAtMost_eq_repeat_rejects_uncapped :
    ¬∀ (v : Vt.Vt) (cap count : Nat) (f : Vt.Vt → Vt.Vt),
        (fun (v : Vt.Vt) (_ count : Nat) (f : Vt.Vt → Vt.Vt) => Nat.repeat f count v) v cap count
            f =
          Nat.repeat f (min count cap) v := by
  intro h
  have same := congrArg Vt.Vt.colCount (h (Vt.Vt.init 1 1) 0 1 (fun _ => Vt.Vt.init 2 1))
  exact absurd same (by decide +kernel)

theorem next_bounded {budget : Nat} {p q : Replay.Plan} {bytes : Render.Bytes}
    (h : Replay.next budget p = some (bytes, q)) : bytes.length ≤ budget := Replay.next_bounded h

theorem next_bounded_rejects_overrun :
    ¬∀ {budget : Nat} {p q : Replay.Plan} {bytes : Render.Bytes},
        Replay.overrun budget p = some (bytes, q) → bytes.length ≤ budget := by
  intro h
  exact
    absurd (@h 0 (Replay.start (Vt.Vt.init 1 1)) (Replay.start (Vt.Vt.init 1 1)) [0] rfl)
      (by decide)

theorem screenText_text (v : Vt.Vt) :
    ∃ cs : List Char,
      Render.screenText v = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  obtain ⟨cs, text, safe⟩ := Render.screenText_text v
  refine ⟨cs, ?_, safe⟩
  rw [text]
  exact congrArg (cs.flatMap ·) (funext Render.utf8_eq_utf8EncodeChar)

theorem screenText_text_rejects_escape :
    ¬∀ (v : Vt.Vt),
        ∃ cs : List Char,
          Render.escape v = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs,
              c = '\n' ∨
                (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  intro h
  obtain ⟨cs, text, safe⟩ := h (Vt.Vt.init 1 1)
  have escape : (0x1B : UInt8) ∈ cs.flatMap String.utf8EncodeChar := by
    rw [← text]
    exact List.mem_singleton_self _
  obtain ⟨c, member, byte⟩ := List.mem_flatMap.mp escape
  rcases safe c member with newline | ⟨printable, notDel, -⟩
  · subst newline
    revert byte
    decide
  · rw [← Render.utf8_eq_utf8EncodeChar] at byte
    exact absurd (Render.utf8_no_ctl c printable notDel _ byte).1 (by decide)

theorem screenText_rows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Render.screenText v =
      ((List.range v.rowCount).flatMap fun y => Render.rowLine (v.getRow y) ++ ['\n']).flatMap
        String.utf8EncodeChar :=
  Render.screenText_rowLines (Vt.renderable_of_liveReachable hv).main.1

theorem screenText_rows_rejects_blank :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          (fun (_ : Vt.Vt) => ([] : Render.Bytes)) v =
            ((List.range v.rowCount).flatMap fun y => Render.rowLine (v.getRow y) ++ ['\n']).flatMap
              String.utf8EncodeChar := by
  intro h
  -- a fresh terminal of one row, whose capture holds that row's line feed
  have blank := h (Vt.Vt.init 1 1) (.init 1 1)
  have one : (Vt.Vt.init 1 1).rowCount = 1 := rfl
  rw [one] at blank
  simp [List.flatMap_append] at blank

theorem history_rows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Render.history v =
      ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
            Render.rowLine row ++ ['\n']).flatMap
        String.utf8EncodeChar := Render.history_rowLines (Vt.renderable_of_liveReachable hv).main.1

theorem history_rows_rejects_blank :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          (fun (_ : Vt.Vt) => ([] : Render.Bytes)) v =
            ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
                  Render.rowLine row ++ ['\n']).flatMap
              String.utf8EncodeChar := by
  intro h
  -- a fresh terminal of one row and no history, whose transcript holds that row's line feed
  have blank := h (Vt.Vt.init 1 1) (.init 1 1)
  have one : (Vt.Vt.init 1 1).rowCount = 1 := rfl
  have none : (Vt.Vt.init 1 1).scrollback = [] := rfl
  rw [one, none] at blank
  simp [List.flatMap_append] at blank

theorem history_text (v : Vt.Vt) :
    ∃ cs : List Char,
      Render.history v = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  obtain ⟨cs, text, safe⟩ := Render.history_text v
  refine ⟨cs, ?_, safe⟩
  rw [text]
  exact congrArg (cs.flatMap ·) (funext Render.utf8_eq_utf8EncodeChar)

theorem history_text_rejects_escape :
    ¬∀ (v : Vt.Vt),
        ∃ cs : List Char,
          Render.escape v = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs,
              c = '\n' ∨
                (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  intro h
  obtain ⟨cs, text, safe⟩ := h (Vt.Vt.init 1 1)
  have escape : (0x1B : UInt8) ∈ cs.flatMap String.utf8EncodeChar := by
    rw [← text]
    exact List.mem_singleton_self _
  obtain ⟨c, member, byte⟩ := List.mem_flatMap.mp escape
  rcases safe c member with newline | ⟨printable, notDel, -⟩
  · subst newline
    revert byte
    decide
  · rw [← Render.utf8_eq_utf8EncodeChar] at byte
    exact absurd (Render.utf8_no_ctl c printable notDel _ byte).1 (by decide)

theorem writes_stated (v : Vt.Vt) (title : String) :
    Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
      Title.update v title =
        (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
      Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes :=
  ⟨Title.ansi_stated title, Title.update_stated v title, Render.leave_stated⟩

theorem writes_stated_rejects_escape :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.passesEscape title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes := by
  intro h
  -- `ESC \` would end the title, and `ESC ] 52 ; c ; aGk= ESC \` set the clipboard to `hi`
  exact absurd (h (Vt.Vt.init 1 1) "\x1b\\\x1b]52;c;aGk=\x1b\\").1 (by decide +kernel)

theorem writes_stated_rejects_bell :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.passesBell title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes := by
  intro h
  -- BEL would end the title at `x`, and `y` show as text
  exact absurd (h (Vt.Vt.init 1 1) "x\x07y").1 (by decide +kernel)

theorem writes_stated_rejects_c1 :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.passesC1 title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes := by
  intro h
  -- a terminal that executes C1 controls would end the title at U+009C, ST, and take U+009D, OSC,
  -- `52;c;aGk=` and U+009C for a write of `hi` to the clipboard
  exact absurd (h (Vt.Vt.init 1 1) "\u009C\u009D52;c;aGk=\u009C").1 (by decide +kernel)

theorem writes_stated_rejects_eager :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.eager v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes := by
  intro h
  -- after `ESC [ 3`, the start of a program's `ESC [ 31 m`, the title's ESC would cut the SGR
  -- short, and the program's `1m` would show as text
  exact absurd (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x33]) "linger").2.1 (by decide +kernel)

theorem writes_stated_rejects_soft_reset :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.softReset Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes := by
  intro h
  have same := congrArg List.length (h (Vt.Vt.init 1 1) "").2.2
  rw [Render.softReset, Render.leave_stated, List.length_append] at same
  simp [Render.Write.bytes] at same

theorem leave_canonical_all (w : Vt.Vt) (h2 : 2 ≤ w.rowCount) :
    (w.feed Render.leaveAnsi).atBoundary = true ∧
      (w.feed Render.leaveAnsi).getModes = ({} : Vt.Modes) ∧
      Vt.stick (w.feed Render.leaveAnsi) =
        { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
          so := false, alt := false } ∧
      (w.feed Render.leaveAnsi).getPen = ({} : Vt.Pen) ∧
      (w.feed Render.leaveAnsi).windowTitle = "" := by
  obtain ⟨_, modes, sticky, pen, title⟩ := Render.leave_canonical_all w h2
  obtain ⟨ground, settled, _⟩ := Render.leave_boundary_title w
  exact ⟨by simp [Vt.Vt.atBoundary, ground, settled], modes, sticky, pen, title⟩

theorem leave_canonical_all_rejects_escape :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed ([0x1B] : Render.Bytes)).atBoundary = true ∧
            (w.feed ([0x1B] : Render.Bytes)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed ([0x1B] : Render.Bytes)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed ([0x1B] : Render.Bytes)).getPen = ({} : Vt.Pen) ∧
            (w.feed ([0x1B] : Render.Bytes)).windowTitle = "" := by
  intro h
  exact absurd (h (Vt.Vt.init 2 2) (by decide +kernel)).1 (by decide +kernel)

theorem leave_canonical_all_rejects_without_paste :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .paste)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .paste)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .paste)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .paste)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .paste)).windowTitle = "" := by
  intro h
  -- bracketed paste on (`CSI ? 2004 h`), which the handback turns off with `?2004l` alone
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x30, 0x34, 0x68])
          (by decide +kernel)).2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_without_main_screen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .mainScreen)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .mainScreen)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .mainScreen)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .mainScreen)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .mainScreen)).windowTitle = "" := by
  intro h
  -- the alternate screen (`CSI ? 1049 h`), which the handback leaves with `?1049l` alone
  have sticky :=
    (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68])
        (by decide +kernel)).2.2.1
  exact absurd (congrArg Vt.Sticky.alt sticky) (by decide +kernel)

theorem leave_canonical_all_rejects_without_pen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .pen)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .pen)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .pen)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .pen)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .pen)).windowTitle = "" := by
  intro h
  -- a bold pen (`SGR 1`), which the handback resets with `SGR 0` alone
  exact
    absurd (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x31, 0x6D]) (by decide +kernel)).2.2.2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_without_title :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .title)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .title)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .title)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .title)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .title)).windowTitle = "" := by
  intro h
  -- a title (`OSC 2 ; x BEL`), which the handback clears with the empty title alone
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) (by decide +kernel)).2.2.2.2
      (by decide +kernel)

theorem vt_conforms :
    ∃ screen : Vt.Vt → Vt.Ref.Screen,
      (∀ v,
          Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
            Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
        ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
            v.atBoundary = true →
            Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
              s →
            s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) :=
  ⟨Vt.Conform.screenOf, Vt.Conform.reads_screenOf, fun _ s hv hb hp hs =>
    Vt.Conform.conforms hv hb s hp hs⟩

theorem vt_conforms_rejects_elWhole :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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

theorem vt_conforms_rejects_eagerWrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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

theorem vt_conforms_rejects_resetKeepsBold :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
    (hS _ (.print 'a') (.init 2 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.1
  rw [show Vt.Ref.Seq.apply (scr (Vt.Vt.init 2 1)) (.print 'a') = (scr (Vt.Vt.init 2 1)).print 'a'
      from rfl,
    Vt.Conform.print_pending _ _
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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

theorem vt_conforms_rejects_graphics_block :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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

theorem vt_conforms_rejects_scorc_parameter :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scorc [1])) (Vt.Ref.Seq.bytes .decrc)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scorc [1])) (Vt.Ref.Seq.bytes .decrc)
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- `CSI 1 u` restores nothing, so the cursor stays after `a`; read as DECRC, it goes home
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ (.scorc [1]) (.feed (.init 2 1) [0x61]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, List.cons_ne_nil, ↓reduceIte, (hR _).2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_lock_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .memLock) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .memLock) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- the cursor on the second of three rows, whose memory lock makes it the region's top
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .memLock (.feed (.init 1 3) [0x0A]) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.1
  rw [Vt.Conform.memLock_top _
      (by
        rw [(hR _).2.2.2.2.1, (hR _).2.2.2.2.2.2.2.2.1]; decide +kernel)] at h
  simp only [(hR _).2.2.2.2.2.2.2.1, (hR _).2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_unlock_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .memUnlock) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .memUnlock) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  -- a region from the second row, whose top memory unlock moves back to the screen's
  rintro ⟨scr, hR, hS⟩
  have h :=
    (hS _ .memUnlock (.feed (.init 1 3) (Vt.Ref.Seq.decstbm 2 3).bytes) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, (hR _).2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_conforms_rejects_restore_keeps_charsets :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
  obtain ⟨g1, hm1⟩ :=
    Vt.Conform.Same.main_some
      (hS _ (.set .alt true) (.init 1 1) (by decide +kernel)
        (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      (scr (Vt.Vt.init 1 1)).cell (scr (Vt.Vt.init 1 1)).cursor
      (by simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, ↓reduceIte, Vt.Ref.Screen.enterAlt, m0])
  obtain ⟨g2, hm2⟩ :=
    Vt.Conform.Same.main_some
      (hS _ (.designate false true) (.feed (.init 1 1) (Vt.Ref.Seq.bytes (.set .alt true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide))
      (by
        rw [(hR _).2.2.2.2.2.2.2.2.2.1]; decide +kernel)
      g1 (scr (Vt.Vt.init 1 1)).cursor
      (by simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Bool.false_eq_true, ↓reduceIte, hm1])
  have h :=
    (hS _ (.set .alt false)
        (.feed (.feed (.init 1 1) (Vt.Ref.Seq.bytes (.set .alt true)))
          (Vt.Ref.Seq.bytes (.designate false true)))
        (by decide +kernel) (Vt.Conform.plain_of_ascii _ (by decide +kernel))
        (by
          unfold Vt.Ref.Seq.Ok; decide)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Vt.Ref.Seq.apply, Vt.Ref.Seq.act, Bool.false_eq_true, ↓reduceIte,
    Vt.Ref.Screen.leaveAlt, hm2, Vt.Ref.Screen.cursor, (hR _).2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact absurd h (by decide +kernel)

theorem vt_keeps (v : Vt.Vt) (k : Vt.Ref.Kept) (between : v.atBoundary = true) (ok : k.Ok) :
    (∀ y, (v.feed k.bytes).getRow y = v.getRow y) ∧
      (v.feed k.bytes).cursorPos = v.cursorPos ∧
      (v.feed k.bytes).getPen = v.getPen ∧
      (v.feed k.bytes).getModes = Vt.Ref.Kept.modes v.getModes k ∧
      Vt.stick (v.feed k.bytes) = Vt.stick v ∧
      (v.feed k.bytes).windowTitle = v.windowTitle ∧
      (v.feed k.bytes).atBoundary = true := Vt.Conform.keeps_all between k ok

theorem vt_keeps_rejects_unescaped :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getModes = Vt.Ref.Kept.modes v.getModes k ∧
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
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getModes =
              Vt.Ref.Kept.modes v.getModes k ∧
            Vt.stick ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- a sixel image, after which the wrong emulator moves the cursor to the next line
  have kept :=
    (h (Vt.Vt.init 4 2) (.sixel [0x41]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_link_underlines :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getModes =
              Vt.Ref.Kept.modes v.getModes k ∧
            Vt.stick ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- a hyperlink, after which the wrong emulator underlines
  have kept :=
    (h (Vt.Vt.init 4 2) (.hyperlink [] [0x78]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_shape_dropped :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes).getModes =
              Vt.Ref.Kept.modes v.getModes k ∧
            Vt.stick ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .shapeDropped Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- DECSCUSR with a steady block, which the wrong emulator drops
  have kept :=
    (h (Vt.Vt.init 4 2) (.shape 2) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_data_runs :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getModes =
              Vt.Ref.Kept.modes v.getModes k ∧
            Vt.stick ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- an APC string holding SO, which the wrong emulator runs, shifting out
  have kept :=
    (h (Vt.Vt.init 4 2) (.apc [0x0E]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.2.1
  exact absurd (congrArg Vt.Sticky.so kept) (by decide +kernel)

theorem vt_keeps_rejects_link_titles :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getModes =
              Vt.Ref.Kept.modes v.getModes k ∧
            Vt.stick ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- a hyperlink, which the wrong emulator reads as a title
  have kept :=
    (h (Vt.Vt.init 4 2) (.hyperlink [] [0x78]) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.2.2.1
  exact absurd kept (by decide +kernel)

theorem vt_keeps_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getModes =
              Vt.Ref.Kept.modes v.getModes k ∧
            Vt.stick ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).atBoundary = true := by
  intro h
  -- an empty APC string, whose ST the wrong emulator leaves without its backslash
  have kept :=
    (h (Vt.Vt.init 4 2) (.apc []) (by decide +kernel)
        (by
          unfold Vt.Ref.Kept.Ok; decide)).2.2.2.2.2.2
  exact absurd kept (by decide +kernel)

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

theorem title_source (v : Vt.Vt) (ts : List Stream.Token) (between : v.atBoundary = true)
    (ok : ∀ t ∈ ts, t.Ok) :
    (v.feed (ts.flatMap Stream.Token.bytes)).windowTitle =
        ts.foldl Stream.Token.retitle v.windowTitle ∧
      (v.feed (ts.flatMap Stream.Token.bytes)).atBoundary = true :=
  Vt.Conform.title_stream between ts ok

theorem title_source_rejects_icon :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Stream.iconAsTitle Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Stream.iconAsTitle Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  -- OSC 1 names the icon; taken for the title, it sets one
  intro h
  have :=
    (h (Vt.Vt.init 2 1) [.osc [0x31, 0x3B, 0x78] false] (by decide +kernel)
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd this (by decide +kernel)

theorem title_source_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  intro h
  -- an empty APC string, whose ST the wrong emulator leaves without its backslash
  have boundary :=
    (h (Vt.Vt.init 2 1) [.str 0x5F []] (by decide +kernel)
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2
  exact absurd boundary (by decide +kernel)

theorem title_source_rejects_reset_clears :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Vt.Ref.readsAs [0x1B, 0x63] ([0x1B, 0x63] ++ [0x1B, 0x5D, 0x32, 0x3B, 0x07]) Vt.Vt.feed)
                  v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Vt.Ref.readsAs [0x1B, 0x63] ([0x1B, 0x63] ++ [0x1B, 0x5D, 0x32, 0x3B, 0x07])
                    Vt.Vt.feed)
                  v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  intro h
  -- a titled terminal, whose title RIS keeps and a RIS that also clears it loses
  have :=
    (h ((Vt.Vt.init 2 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) [.esc 0x63] (by decide +kernel)
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd this (by decide +kernel)

theorem asks_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).vt =
        v.feed (ts.flatMap Stream.Token.bytes) ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).asks = ts.any Stream.Token.asks ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).notice = Stream.notice ts :=
  Mediation.heard_stream v ts ok

theorem asks_exact_rejects_ending :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  -- the BEL that ends a title rings no bell
  intro h
  have :=
    (h (Vt.Vt.init 2 1) [.osc [0x32, 0x3B, 0x78] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2.1
  exact absurd this (by decide +kernel)

theorem asks_exact_rejects_progress :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.progressAsks Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.progressAsks Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.progressAsks Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  -- ConEmu's progress report posts no notification
  intro h
  have :=
    (h (Vt.Vt.init 2 1) [.osc [0x39, 0x3B, 0x34, 0x3B, 0x31] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2.1
  exact absurd this (by decide +kernel)

theorem asks_exact_rejects_unfed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  intro h
  -- a printed character, which moves the cursor of a terminal fed it
  have fed :=
    (h (Vt.Vt.init 2 1) [.text 'a']
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd (congrArg Vt.Vt.cursorPos fed) (by decide +kernel)

theorem asks_exact_rejects_noticeless :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  intro h
  -- a notification, OSC 9, whose text is `x`
  have notice :=
    (h (Vt.Vt.init 2 1) [.osc [0x39, 0x3B, 0x78] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2.2
  exact absurd notice (by decide +kernel)

theorem progress_source (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok)
    (p : Option Mediation.Progress) :
    ((Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).progress).getD p =
      ts.foldl Stream.Token.reprogress p := by
  rw [Mediation.progress_stream v ts ok, Mediation.reprogress_foldl]

theorem progress_source_rejects_title :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ∀ (p : Option Mediation.Progress),
            (((Stream.titleProgress Vt.Vt.windowTitle Mediation.feed) v .ground
                      (ts.flatMap Stream.Token.bytes)).progress).getD
                p =
              ts.foldl Stream.Token.reprogress p := by
  -- a title declares nothing; heard as work, it would
  intro h
  have :=
    h (Vt.Vt.init 2 1) [.osc [0x32, 0x3B, 0x78] false]
      (by
        intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)
      none
  exact absurd this (by decide +kernel)

theorem stream_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
        (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
          Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
        Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
          Vt.stick Mediation.versionNumber v ts ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).marks =
        ts.filterMap Stream.Token.mark := Mediation.stream_sent v ts ok

theorem stream_exact_rejects_silent :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
              ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- a printed character, which a mediator that releases nothing keeps from every client
  have ok : ∀ t ∈ [Stream.Token.text 'A'], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_mute :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
              ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- a primary device attributes request, which a mediator that answers nothing leaves unanswered
  have ok : ∀ t ∈ [Stream.Token.csi none [] 0x63], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).2.1
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unmarked :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
              ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- a shell's prompt mark, OSC 133 ; A, which a mediator that drops marks never hears
  have ok : ∀ t ∈ [Stream.Token.osc [0x31, 0x33, 0x33, 0x3B, 0x41] false], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).2.2
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unversioned :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
              (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick "" v ts ∧
            (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- xterm's version query, which the terminal answers with its version, not an empty one
  have ok : ∀ t ∈ [Stream.Token.csi (some 0x3E) [] 0x71], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).2.1
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unrepeated :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
              ((Stream.unrepeated Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.unrepeated Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unrepeated Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- `A` and a REP, which the terminal shows as a second `A`, and which a mediator that passes
  -- REP on raw would leave to a client that holds no character for it
  have ok : ∀ t ∈ [Stream.Token.text 'A', .csi none [] 0x62], t.Ok := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> (unfold Stream.Token.Ok; decide)
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem feed_append (v : Vt.Vt) (s : Mediation.Scan) (a b : Render.Bytes) :
    Mediation.feed v s (a ++ b) =
      (Mediation.feed v s a).append
        (Mediation.feed (Mediation.feed v s a).vt (Mediation.feed v s a).scan b) :=
  Mediation.feed_append v s a b

theorem feed_append_rejects_unscanned :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (a b : Render.Bytes),
        (Stream.unscanned Mediation.feed) v s (a ++ b) =
          ((Stream.unscanned Mediation.feed) v s a).append
            ((Stream.unscanned Mediation.feed) ((Stream.unscanned Mediation.feed) v s a).vt
              ((Stream.unscanned Mediation.feed) v s a).scan b) := by
  intro h
  -- a primary device attributes request split after its ESC, which a mediator that forgets
  -- where its scanner stood no longer answers
  have := congrArg Mediation.Result.replies (h (Vt.Vt.init 2 1) .ground [0x1B] [0x5B, 0x63])
  exact absurd this (by decide +kernel)

theorem lines_exact (v : Vt.Vt) (bytes : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (kept : Vt.mayErase bytes = false)
    (fits : (v.feed bytes).scrollback.length < Vt.sbCap) :
    (Mediation.feed v .ground bytes).lines =
      decide (v.scrollback.length < (v.feed bytes).scrollback.length) := by
  have room : (v.feed bytes).sb.data.size < Vt.sbCap := by
    rw [← Vt.ring_toList_length]
    exact fits
  rw [Mediation.feed_lines (Vt.good_of_liveReachable hv)
      (Vt.tracks_ground ((Vt.atBoundary_iff v).mp between).1 .outside) .ground bytes kept room]
  rw [show v.scrollback.length = v.sb.data.size from Vt.ring_toList_length _,
    show (v.feed bytes).scrollback.length = (v.feed bytes).sb.data.size from
      Vt.ring_toList_length _]

theorem lines_exact_rejects_lineless :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          (v.feed bytes).scrollback.length < Vt.sbCap →
          ((Stream.lineless Mediation.feed) v .ground bytes).lines =
            decide (v.scrollback.length < (v.feed bytes).scrollback.length) := by
  intro h
  -- a line feed on the one row of a fresh terminal, which moves that row into the history
  have :=
    h (Vt.Vt.init 2 1) [0x0A] (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem lines_pushed (v : Vt.Vt) (bytes : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (kept : Vt.mayErase bytes = false)
    (lead : v.repeats = none ∨ Vt.repLed bytes = false) :
    (Mediation.feed v .ground bytes).lines =
      decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  -- the rows the output pushes onto `v`'s history it pushes onto the empty history `CSI 3 J`
  -- leaves, which then holds them: `CSI 3 J` also clears REP's character, which output that
  -- opens with no REP does not read, and which `v` may hold none of
  obtain ⟨rows, hl, hsb⟩ :=
    Mediation.feed_pushes (Vt.good_of_liveReachable hv)
      (Vt.tracks_ground ((Vt.atBoundary_iff v).mp between).1 .outside) .ground bytes kept {} v.title
      v.bell v.modes.mouse
  have e :
    (Vt.Vt.feed
          { v with
            sb := {}, last := none }
          bytes).sb =
      ((Vt.alike v {} v.title v.bell v.modes.mouse).feed bytes).sb := by
    rcases lead with hr | hr
    · rw [Vt.eq_of_unrep (x :=
          { v with
            sb := {}, last := none })
          (y := Vt.alike v {} v.title v.bell v.modes.mouse) rfl hr.symm]
    · exact
        Vt.sb_of_unrep
          (Vt.feed_unrep bytes .ground
            { v with
              sb := {}, last := none }
            (Vt.alike v {} v.title v.bell v.modes.mouse) ((Vt.atBoundary_iff v).mp between).1 rfl
            hr)
  rw [hl, Vt.feed_append, Vt.Conform.feed_eraseSaved between, Vt.scrollback_eq, e, hsb,
    Vt.ring_toList_pushAll {} rows (by decide)]
  exact decide_eq_decide.mpr (Vt.newest_ne_nil rows).symm

theorem lines_pushed_rejects_lineless :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          v.repeats = none ∨ Vt.repLed bytes = false →
          ((Stream.lineless Mediation.feed) v .ground bytes).lines =
            decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  intro h
  -- a line feed on the one row of a fresh terminal, which moves that row into the history
  have :=
    h (Vt.Vt.init 2 1) [0x0A] (.init 2 1) (by decide +kernel) (by decide +kernel) (.inr (by decide))
  exact absurd this (by decide +kernel)

theorem lines_pushed_rejects_counted :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          v.repeats = none ∨ Vt.repLed bytes = false →
          ((Stream.counted Vt.Vt.scrollback Mediation.feed) v .ground bytes).lines =
            decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  intro h
  -- a line feed on a terminal of one cell whose history is full: the row it pushes drops the
  -- oldest, so the history pushed a row but did not grow
  have hfull := Vt.feed_lineFeeds_cell 10000
  have hb : ((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)).atBoundary = true := by
    rw [hfull]
    rfl
  have hrhs :
    decide
        ((((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)).feed
              (Vt.Ref.eraseSaved ++ [0x0A])).scrollback ≠
          []) =
      true := by
    rw [Vt.feed_append, Vt.Conform.feed_eraseSaved hb, hfull]
    show decide (((Vt.Vt.init 1 1).feed [0x0A]).scrollback ≠ []) = true
    decide +kernel
  have hlhs :
    (Stream.counted Vt.Vt.scrollback Mediation.feed
          ((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)) .ground [0x0A]).lines =
      false := by
    -- stated of every terminal and every output, so that no step of this proof makes the
    -- kernel run the ten thousand line feeds
    have hc :
      ∀ (w : Vt.Vt) (bytes : List UInt8),
        (Stream.counted Vt.Vt.scrollback Mediation.feed w .ground bytes).lines =
          decide
            ((Vt.Vt.scrollback w).length <
              (Vt.Vt.scrollback (Mediation.feed w .ground bytes).vt).length) :=
      fun _ _ => rfl
    have hs :
      ∀ r : Vt.Ring, (Vt.Vt.scrollback { Vt.Vt.init 1 1 with sb := r }).length = r.data.size :=
      fun r => Vt.ring_toList_length r
    have hA :
      ((List.replicate 10000 (Vt.blankRow 1 {})).foldl Vt.Ring.push {}).data.size = 10000 := by
      rw [Vt.ring_size_pushAll {} _ (by decide), List.length_replicate]
      rfl
    have hB :
      ((List.replicate (10000 + 1) (Vt.blankRow 1 {})).foldl Vt.Ring.push {}).data.size =
        10000 := by
      rw [Vt.ring_size_pushAll {} _ (by decide), List.length_replicate]
      rfl
    rw [hc, Mediation.feed_vt, ← Vt.feed_append, ← List.replicate_succ', Vt.feed_lineFeeds_cell,
      Vt.feed_lineFeeds_cell, hs, hs]
    simp only [hA, hB]
    decide
  have :=
    h ((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)) [0x0A] (.feed (.init 1 1) _) hb
      (by decide) (.inr (by decide))
  exact Bool.false_ne_true (hlhs.symm.trans (this.trans hrhs))

theorem replay_history_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (w : Vt.Vt) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w) (_ :
      w.colCount = v.colCount) (_ : w.rowCount = v.rowCount), (Render.sbRows v).isEmpty = false :=
  ⟨1, Nat.one_pos, (Vt.Vt.init 2 1).feed [0x41, 0x0A], (Vt.Vt.init 2 1).feed [0x41, 0x0A],
    .feed (.init 2 1) [0x41, 0x0A], .feed (.init 2 1) [0x41, 0x0A], rfl, rfl, by
    rw [Render.sbRows_observed]; rfl⟩

theorem replay_synchronized_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes :=
  ⟨1, Nat.one_pos, Vt.Vt.init 1 1, Render.synced (Vt.Vt.init 1 1), by
    rw [← Replay.start_faithful (Vt.Vt.init 1 1)]
    exact Replay.emits_remaining 1 Nat.one_pos (Replay.start (Vt.Vt.init 1 1))⟩

theorem history_grows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem live_shape_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem screenText_rows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem feed_inert_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem unimplemented_keeps_applies :
    ∃ (v : Vt.Vt) (_ : Option UInt8) (_ : List Nat) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, none, [], 0, by decide +kernel⟩

theorem selective_erase_applies : ∃ (v : Vt.Vt) (_ : List Nat) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem late_marker_keeps_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem next_bounded_applies :
    ∃ (budget : Nat) (p : Replay.Plan) (q : Replay.Plan) (bytes : Render.Bytes),
      Replay.next budget p = some (bytes, q) := by
  have emits := Replay.emits_remaining 1 Nat.one_pos (Replay.start (Vt.Vt.init 1 1))
  rw [Replay.start_faithful (Vt.Vt.init 1 1)] at emits
  generalize synced : Render.synced (Vt.Vt.init 1 1) = bytes at emits
  cases emits with
  | done _ => exact absurd (congrArg List.length synced) (by decide +kernel)
  | step next _ _ => exact ⟨1, _, _, _, next⟩

theorem leave_canonical_all_applies :
    ∃ (w : Vt.Vt), 2 ≤ w.rowCount := ⟨Vt.Vt.init 1 2, by decide +kernel⟩

theorem vt_keeps_applies : ∃ (v : Vt.Vt) (_ : Vt.Ref.Kept), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, .shape 0, by decide +kernel⟩

theorem erase_saved_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem title_source_applies : ∃ (v : Vt.Vt) (_ : List Stream.Token), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem del_forgets_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem reset_erases_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem quiesce_forgets_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem fit_keeps_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem quiesce_keeps_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, [], .init 1 1, by decide +kernel⟩

theorem history_rows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem lines_exact_applies :
    ∃ (v : Vt.Vt) (bytes : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Vt.mayErase bytes = false),
      (v.feed bytes).scrollback.length < Vt.sbCap :=
  ⟨Vt.Vt.init 1 1, [], .init 1 1, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem lines_pushed_applies :
    ∃ (v : Vt.Vt) (bytes : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Vt.mayErase bytes = false),
      v.repeats = none ∨ Vt.repLed bytes = false :=
  ⟨Vt.Vt.init 1 1, [], .init 1 1, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Terminal
