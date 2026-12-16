module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Title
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
import all Terminal.Proofs.Controls
import all Terminal.Proofs.Decode
import all Terminal.Proofs.Held
import all Terminal.Proofs.Lockstep
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden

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
      (v.feed [0x7F]).atBoundary = true ∧
      (v.repeats = none → v.feed [0x7F] = v) ∧
      ∀ b : UInt8, b < 0x80 → b ≠ 0x1B → (v.feed [0x7F]).feed [b] = v.feed [b] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  rw [Vt.Conform.del_feed ground.1 ground.2]
  refine
    ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, between, fun h => ?_,
      fun b low notEsc => ?_⟩
  · exact (Vt.settle_false ground.1 ground.2).symm.trans (Vt.settle_of_none false h)
  · -- a byte below 0x80 but ESC leaves, from ground, the terminal it leaves whatever character
    -- REP held
    have hb : b.toNat < 128 := UInt8.lt_iff_toNat_lt.mp low
    have he : ¬b.toNat = 27 := fun e => notEsc (UInt8.toNat_inj.mp e)
    rw [Render.feed1, Render.feed1]
    exact (Vt.ground_low (v := v) ground.1 hb he).symm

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
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F] = v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F])
                    [b] =
                  Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [b] := by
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
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F] = v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed
                    (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]) [b] =
                  Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [b] := by
  intro h
  -- a printed `A` leaves the cursor after it, where DEL leaves it and a backspace moves it back
  exact
    absurd (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel)).2.1.2.2.2.1 (by decide +kernel)

theorem del_forgets_rejects_tabless :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).repeats =
              none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                [0x7F]) ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).getPen =
              v.getPen ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).getModes =
              v.getModes ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).scrollback =
              v.scrollback ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).windowTitle =
              v.windowTitle ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).atBoundary =
              true ∧
            (v.repeats = none →
              Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F] =
                v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats
                      v [0x7F])
                    [b] =
                  Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                    [b] := by
  intro h
  -- `a` on a screen ten columns wide, then DEL and a TAB: the TAB stops at column 8 as it would
  -- after the `a` alone, where one that cleared the tab stops at DEL as REP held `a` would send it
  -- to the margin
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 10 1).feed [0x61]) (by decide +kernel)).2.2.2.2.2.2.2.2 0x09 (by decide)
        (by decide))
  exact absurd same (by decide +kernel)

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

theorem feed_cancels (v : Vt.Vt) (pre : List UInt8) (k : UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre) (escaped : pre.head? = some 0x1B)
    (cancels : k = 0x18 ∨ k = 0x1A) : v.feed (pre ++ [k]) = v.feed [k] :=
  Vt.Controls.feed_cancels v pre k between unfinished escaped cancels

theorem feed_cancels_rejects_csi_kept :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x18] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x18] [0x1B, 0x5B] Vt.Vt.feed v [k] := by
  intro h
  -- `ESC [` and CAN: CAN ends the control sequence, which a terminal that kept it would still be
  -- in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5B] 0x18 (by decide +kernel) (Or.inr (Or.inl ⟨[], rfl, by simp⟩))
        rfl (Or.inl rfl))
  exact absurd same (by decide +kernel)

theorem feed_cancels_rejects_osc_kept :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x1A] [0x1B, 0x5D] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x1A] [0x1B, 0x5D] Vt.Vt.feed v [k] := by
  intro h
  -- `ESC ]` and SUB: SUB ends the OSC, which a terminal that kept it would still be in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D] 0x1A (by decide +kernel)
        (Or.inr (Or.inr (Or.inl ⟨[], [], rfl, by simp, Or.inl rfl⟩))) rfl (Or.inr rfl))
  exact absurd same (by decide +kernel)

theorem feed_cancels_rejects_printed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x18] [0x5B, 0x31] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x18] [0x5B, 0x31] Vt.Vt.feed v [k] := by
  intro h
  -- `ESC [ 1` and CAN: the sequence prints nothing, where a terminal that printed what followed
  -- its ESC would move the cursor past `[1`
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 3 1) [0x1B, 0x5B, 0x31] 0x18 (by decide +kernel)
        (Or.inr (Or.inl ⟨[0x31], rfl, by decide⟩)) rfl (Or.inl rfl))
  exact absurd same (by decide +kernel)

theorem c1_ignored (v : Vt.Vt) (c : Char)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (c1 : 0x80 ≤ c.toNat ∧ c.toNat < 0xA0) :
    v.feed (String.utf8EncodeChar c) = v.feed [0x7F] := Vt.Controls.c1_ignored v c hv between c1

theorem c1_ignored_rejects_replaced :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed v [0x7F] := by
  intro h
  -- U+009B, CSI's C1 form, which the terminal ignores, where one that replaced it would print
  -- U+FFFD
  have same := congrArg Vt.Vt.cursorPos (h _ '\u009B' (.init 3 1) (by decide +kernel) (by decide))
  exact absurd same (by decide +kernel)

theorem c1_ignored_rejects_executed :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed v [0x7F] := by
  intro h
  -- U+0085, NEL's C1 form, which the terminal ignores, where one that executed it would move the
  -- cursor to the next line
  have same := congrArg Vt.Vt.cursorPos (h _ '\u0085' (.init 2 2) (by decide +kernel) (by decide))
  exact absurd same (by decide +kernel)

theorem c1_ignored_rejects_skipped :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `a`, then U+0080, which the terminal ignores as it ignores DEL, leaving REP no character,
  -- where one that skipped it would still repeat the `a`
  have same :=
    congrArg Vt.Vt.repeats (h _ '\u0080' (.feed (.init 3 1) [0x61]) (by decide +kernel) (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) (high : 0xA0 ≤ b ∧ b < 0xFF) :
    v.feed (pre ++ [b]) = v.feed (pre ++ [b - 0x80]) :=
  Vt.Controls.high_folded v pre b between opening high

theorem high_folded_rejects_csi_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  intro h
  -- `ESC [` and C2, which the terminal reads as `B`, ending the sequence, which a terminal that
  -- dropped C2 would still be in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 2) [0x1B, 0x5B] 0xC2 (by decide +kernel) (Or.inr (Or.inl ⟨[], rfl, by simp⟩))
        (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded_rejects_csi_cancelled :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B, 0x18] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B, 0x18] Vt.Vt.feed v
              (pre ++ [b - 0x80]) := by
  intro h
  -- `ESC [` and C2, which the terminal reads as `B`, CUD, moving the cursor down, where one that
  -- read C2 as CAN would cancel the sequence
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 2 2) [0x1B, 0x5B] 0xC2 (by decide +kernel) (Or.inr (Or.inl ⟨[], rfl, by simp⟩))
        (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded_rejects_esc_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0xC2] [0x1B] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0xC2] [0x1B] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  intro h
  -- ESC and C2, which the terminal reads as `B`, ending the escape sequence, which a terminal
  -- that dropped C2 would still be in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B] 0xC2 (by decide +kernel) (Or.inl ⟨[], rfl, by simp⟩) (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded_rejects_inter_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x28, 0xB0] [0x1B, 0x28] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x28, 0xB0] [0x1B, 0x28] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  intro h
  -- `ESC (` and B0, which the terminal reads as `0`, designating DEC Special Graphics, where one
  -- that dropped B0 would still be in the escape sequence
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x28] 0xB0 (by decide +kernel) (Or.inl ⟨[0x28], rfl, by decide⟩)
        (by decide))
  exact absurd same (by decide +kernel)

theorem c1_inside (v : Vt.Vt) (pre : List UInt8) (c b : UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) (c1 : 0x80 ≤ c ∧ c < 0xA0) :
    (0x21 ≤ b ∧ b ≤ 0x7F → v.feed (pre ++ [c, b]) = v.feed (pre ++ [b])) ∧
      (¬(0x21 ≤ b ∧ b ≤ 0x7F) → v.feed (pre ++ [c, b]) = v.feed [b]) ∧
      v.feed (pre ++ [0xFF]) = v.feed [0x7F] := Vt.Controls.c1_inside v pre c b between opening c1

theorem c1_inside_rejects_aborted :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `ESC [`, 9B and `m`: the sequence goes on past the C1 byte to SGR 0, where a terminal that
  -- abandoned it at 9B would print the `m`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h (Vt.Vt.init 3 1) [0x1B, 0x5B] 0x9B 0x6D (by decide +kernel)
            (Or.inr (Or.inl ⟨[], rfl, by simp⟩)) (by decide)).1
        (by decide))
  exact absurd same (by decide +kernel)

theorem c1_inside_rejects_resumed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `ESC [`, 9B and a space: the space leaves the sequence and prints, where a terminal that went
  -- on with the sequence would read it as an intermediate byte
  have same :=
    congrArg Vt.Vt.atBoundary
      ((h (Vt.Vt.init 3 1) [0x1B, 0x5B] 0x9B 0x20 (by decide +kernel)
            (Or.inr (Or.inl ⟨[], rfl, by simp⟩)) (by decide)).2.1
        (by decide))
  exact absurd same (by decide +kernel)

theorem c1_inside_rejects_ff_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `ESC [` and FF, which leaves the sequence, where a terminal that dropped FF would still be in
  -- it
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 3 1) [0x1B, 0x5B] 0x80 0x41 (by decide +kernel)
          (Or.inr (Or.inl ⟨[], rfl, by simp⟩)) (by decide)).2.2
  exact absurd same (by decide +kernel)

theorem escape_ends (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (inside : Vt.OpenString pre) (escape : 0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C) :
    v.feed (pre ++ [0x1B, b]) = v.feed [0x1B, b] :=
  Vt.Controls.escape_ends v pre b between inside escape

theorem escape_ends_rejects_absorbed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x37] [0x1B, 0x5D] Vt.Vt.feed v (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x37] [0x1B, 0x5D] Vt.Vt.feed v [0x1B, b] := by
  intro h
  -- `ESC ]`, then `ESC 7`: the escape ends the OSC and saves the cursor, where a terminal that
  -- absorbed it would still be in the OSC
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D] 0x37 (by decide +kernel) (Or.inl ⟨[], rfl, by simp⟩)
        (by decide))
  exact absurd same (by decide +kernel)

theorem escape_ends_rejects_terminated :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x37]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07, 0x1B, 0x37] Vt.Vt.feed v (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x37]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07, 0x1B, 0x37] Vt.Vt.feed v [0x1B, b] := by
  intro h
  -- `OSC 2 ; x`, then `ESC 7`: the escape abandons the OSC, which sets no title, where a terminal
  -- that took the escape for its end would set it
  have same :=
    congrArg Vt.Vt.windowTitle
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] 0x37 (by decide +kernel)
        (Or.inl ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩) (by decide))
  exact absurd same (by decide +kernel)

theorem escape_ends_rejects_sos_rings :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x58, 0x07, 0x1B, 0x37] [0x07, 0x1B, 0x58, 0x1B, 0x37] Vt.Vt.feed v
              (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x58, 0x07, 0x1B, 0x37] [0x07, 0x1B, 0x58, 0x1B, 0x37] Vt.Vt.feed
              v [0x1B, b] := by
  intro h
  -- `ESC X` and BEL, then `ESC 7`: BEL is data in SOS, which rings no bell, where a terminal that
  -- rang it would
  have same :=
    congrArg (·.bell)
      (h (Vt.Vt.init 2 1) [0x1B, 0x58, 0x07] 0x37 (by decide +kernel)
        (Or.inr ⟨0x58, [0x07], rfl, Or.inr (Or.inl rfl), by decide⟩) (by decide))
  exact absurd same (by decide +kernel)

theorem controls_kept (v : Vt.Vt) (body : List UInt8) (c f : UInt8) (between : v.atBoundary = true)
    (control : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) :
    ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
        0x30 ≤ f ∧ f ≤ 0x7E →
        Vt.Ref.Ends body f → v.feed (0x1B :: body ++ [c, f]) = v.feed (c :: 0x1B :: body ++ [f])) ∧
      ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
        0x40 ≤ f ∧ f ≤ 0x7E →
        f ≠ 0x62 →
        v.feed (0x1B :: 0x5B :: body ++ [c, f]) = v.feed (c :: 0x1B :: 0x5B :: body ++ [f])) :=
  ⟨fun intermediate final ends =>
    Vt.Controls.controls_kept v body c f between intermediate control final ends,
    fun hbody final notRep =>
    Vt.Held.csi_controls_kept v body c f between hbody control final notRep⟩

theorem controls_kept_rejects_dropped :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v (0x1B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- `a`, then ESC, CR and `7`: the terminal executes the CR within the escape sequence, returning
  -- the cursor, where one that dropped it would leave the cursor after the `a`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 3 1).feed [0x61]) [] 0x0D 0x37 (by decide +kernel) (by decide)).1 (by simp)
        (by decide)
        (Or.inr
          (by
            unfold Stream.Token.Ok; decide)))
  exact absurd same (by decide +kernel)

theorem controls_kept_rejects_aborted :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v (0x1B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- ESC, CR and `7`: the terminal executes the CR and goes on to `ESC 7`, where one that
  -- abandoned the escape sequence at CR would print the `7`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h (Vt.Vt.init 3 1) [] 0x0D 0x37 (by decide +kernel) (by decide)).1 (by simp) (by decide)
        (Or.inr
          (by
            unfold Stream.Token.Ok; decide)))
  exact absurd same (by decide +kernel)

theorem controls_kept_rejects_lost_parameter :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- `a`, then BS within `CSI 2 C`: the terminal backs up a column and CUF moves two, as after a BS
  -- before the sequence, where one that lost the parameter as REP held `a` would move one
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 4 1).feed [0x61]) [0x32] 0x08 0x43 (by decide +kernel) (by decide)).2
        (by decide) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem controls_kept_rejects_dropped_inside :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- `a`, then BS within `CSI 2 C`: the terminal backs up a column and CUF moves two, as after a BS
  -- before the sequence, where one that dropped the BS as REP held `a` would end a column further
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 4 1).feed [0x61]) [0x32] 0x08 0x43 (by decide +kernel) (by decide)).2
        (by decide) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem string_controls (v : Vt.Vt) (pre data : List UInt8) (c : UInt8)
    (between : v.atBoundary = true) :
    (Vt.OpenString pre →
        (c < 0x20 ∨ c = 0x7F) →
        c ≠ 0x18 →
        c ≠ 0x1A →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        v.feed (pre ++ [0x1B, c, 0x5C]) = v.feed (c :: pre ++ [0x1B, 0x5C])) ∧
      (Vt.OpenCommand pre →
        (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        v.feed (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
          v.feed (0x07 :: pre ++ data ++ [0x1B, 0x5C])) :=
  Vt.Controls.string_controls v pre data c between

theorem string_controls_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  intro h
  -- `a`, then `ESC _` and ESC, CR and `\`: the terminal executes the CR between the ESC and the
  -- `\` of ST, returning the cursor, where one that dropped it would leave the cursor after the `a`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 3 1).feed [0x61]) [0x1B, 0x5F] [] 0x0D (by decide +kernel)).1
        (Or.inr ⟨0x5F, [], rfl, Or.inr (Or.inr (Or.inr rfl)), by simp⟩) (Or.inl (by decide))
        (by decide) (by decide) (fun _ => by decide))
  exact absurd same (by decide +kernel)

theorem string_controls_rejects_cancelled :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  intro h
  -- `OSC 2 ; x`, then ESC, CR and `\`: the OSC ends at ST and sets the title, where a terminal
  -- that read the ESC as CAN would cancel it
  have same :=
    congrArg Vt.Vt.windowTitle
      ((h (Vt.Vt.init 3 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] [] 0x0D (by decide +kernel)).1
        (Or.inl ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩) (Or.inl (by decide)) (by decide) (by decide)
        (fun _ => by decide))
  exact absurd same (by decide +kernel)

theorem string_controls_rejects_silent_bell :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  intro h
  -- `ESC P`, BEL and ST: the BEL rings the bell, where a terminal that dropped it would ring none
  have same :=
    congrArg (·.bell)
      ((h (Vt.Vt.init 2 1) [0x1B, 0x50] [] 0x0D (by decide +kernel)).2
        ⟨0x50, [], rfl, Or.inl rfl, by simp⟩ (by simp))
  exact absurd same (by decide +kernel)

theorem osc_escape_bell (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (inside : Vt.OpenOsc pre) : v.feed (pre ++ [0x1B, 0x07]) = v.feed (pre ++ [0x1B, 0x5C]) :=
  Vt.Controls.osc_escape_bell v pre between inside

theorem osc_escape_bell_rejects_open :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.OpenOsc pre →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x07]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x5C]) := by
  intro h
  -- `OSC 2 ; x`, then ESC and BEL: BEL ends the OSC as ST would, where a terminal that left the
  -- OSC open would still be in it
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] (by decide +kernel)
        ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩)
  exact absurd same (by decide +kernel)

theorem osc_escape_bell_rejects_rung :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.OpenOsc pre →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x5C, 0x07] Vt.Vt.feed v (pre ++ [0x1B, 0x07]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x5C, 0x07] Vt.Vt.feed v
              (pre ++ [0x1B, 0x5C]) := by
  intro h
  -- `OSC 2 ; x`, then ESC and BEL: BEL ends the OSC and rings no bell, where a terminal that read
  -- it after ST would ring it
  have same :=
    congrArg (·.bell)
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] (by decide +kernel)
        ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩)
  exact absurd same (by decide +kernel)

theorem escape_inside (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true) :
    (Vt.OpenSequence pre → v.feed (pre ++ [0x1B]) = v.feed [0x1B]) ∧
      (Vt.OpenString pre → v.feed (pre ++ [0x1B, 0x1B]) = v.feed (pre ++ [0x1B])) :=
  Vt.Held.escape_inside v pre between

theorem escape_inside_rejects_ignored :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v [0x1B]) ∧
            (Vt.OpenString pre →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B, 0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B])) := by
  intro h
  -- `ESC [ 1`, then ESC and `C`: the ESC abandons the sequence, and `ESC C` moves nothing, where
  -- a terminal that ignored the ESC would read `CSI 1 C` and move the cursor
  have same :=
    congrArg (fun w => (Vt.Vt.feed w [0x43]).cursorPos)
      ((h (Vt.Vt.init 2 1) [0x1B, 0x5B, 0x31] (by decide +kernel)).1
        (.inr ⟨[0x31], rfl, by decide⟩))
  exact absurd same (by decide +kernel)

theorem escape_inside_rejects_abandoned :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v [0x1B]) ∧
            (Vt.OpenString pre →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B])) := by
  intro h
  -- `ESC ]`, its ESC and another ESC, then BEL: the OSC still waits on its ST, which BEL ends,
  -- where a terminal that began an escape sequence at the second ESC would ring the bell
  have same :=
    congrArg (fun w => (Vt.Vt.feed w [0x07]).bell)
      ((h (Vt.Vt.init 2 1) [0x1B, 0x5D] (by decide +kernel)).2 (.inl ⟨[], rfl, by simp⟩))
  exact absurd same (by decide +kernel)

theorem del_inside (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) : v.feed (pre ++ [0x7F]) = v.feed pre :=
  Vt.Held.del_inside v pre between opening

theorem del_inside_rejects_ended :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x7F] [0x7F] Vt.Vt.feed v (pre ++ [0x7F]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x7F] [0x7F] Vt.Vt.feed v pre := by
  intro h
  -- `ESC [`, then DEL: the terminal ignores DEL and stays in the sequence, where one that ended
  -- the sequence there would be between sequences
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5B] (by decide +kernel) (.inr (.inl ⟨[], rfl, by simp⟩)))
  exact absurd same (by decide +kernel)

theorem controls_inside (v : Vt.Vt) (pre : List UInt8) (c : UInt8) (between : v.atBoundary = true) :
    (Vt.OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (v.feed (pre ++ [c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [c]) = v.feed (c :: pre))) ∧
      (Vt.OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        (v.feed (pre ++ [0x1B, c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x1B, c]) = v.feed (c :: pre ++ [0x1B]))) ∧
      (Vt.OpenCommand pre →
        (v.feed (pre ++ [0x07])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x07]) = v.feed (0x07 :: pre))) :=
  Vt.Held.controls_inside v pre c between

theorem controls_inside_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `ESC [`, then BEL: the terminal rings the bell within the sequence, as it would before it,
  -- where one that dropped BEL there would not
  have same :=
    congrArg (·.bell)
      (((h (Vt.Vt.init 2 1) [0x1B, 0x5B] 0x07 (by decide +kernel)).1 (.inr ⟨[], rfl, by simp⟩)
            (by decide) (by decide) (by decide) (by decide)).2
        (by decide +kernel))
  exact absurd same (by decide +kernel)

theorem controls_inside_rejects_escape_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `ESC P` and an ESC, then BEL: the terminal rings the bell after the string's ESC, as it would
  -- before the string, where one that dropped BEL there would not
  have same :=
    congrArg (·.bell)
      (((h (Vt.Vt.init 2 1) [0x1B, 0x50] 0x07 (by decide +kernel)).2.1
            (.inr ⟨0x50, [], rfl, .inl rfl, by simp⟩) (by decide) (by decide) (by decide)
            (by decide) (fun ⟨_, e, _⟩ => by simp at e)).2
        (by decide +kernel))
  exact absurd same (by decide +kernel)

theorem controls_inside_rejects_silent_bell :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `ESC P`, then BEL: the terminal rings the bell within the string, as it would before it,
  -- where one that kept the string silent would not
  have same :=
    congrArg (·.bell)
      (((h (Vt.Vt.init 2 1) [0x1B, 0x50] 0x07 (by decide +kernel)).2.2
            ⟨0x50, [], rfl, .inl rfl, by simp⟩).2
        (by decide +kernel))
  exact absurd same (by decide +kernel)

theorem controls_inside_rejects_repeatless :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `x`, then `ESC [` and a line feed within it: the line feed keeps the `x` that REP repeats,
  -- as one before the sequence would, where a terminal that dropped it there would repeat nothing
  have same :=
    ((h ((Vt.Vt.init 2 1).feed [0x78]) [0x1B, 0x5B] 0x0A (by decide +kernel)).1
        (.inr ⟨[], rfl, by simp⟩) (by decide) (by decide) (by decide) (by decide)).1
  exact absurd same (by decide +kernel)

theorem controls_between (v : Vt.Vt) (pre : List UInt8) (c : UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) :
    (Vt.OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.Vt.quiesce (v.feed (pre ++ [c]))).feed [0x7F] = v.feed [c] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [c]))).feed pre = v.feed (pre ++ [c])) ∧
      (Vt.OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        (Vt.Vt.quiesce (v.feed (pre ++ [0x1B, c]))).feed [0x7F] = v.feed [c] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [0x1B, c]))).feed (pre ++ [0x1B]) =
            v.feed (pre ++ [0x1B, c])) ∧
      (Vt.OpenCommand pre →
        (Vt.Vt.quiesce (v.feed (pre ++ [0x07]))).feed [0x7F] = v.feed [0x07] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [0x07]))).feed pre = v.feed (pre ++ [0x07])) :=
  Vt.Held.controls_between v pre c hv between

theorem controls_between_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [c])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [c])) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x1B, c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x1B, c])))
                    (pre ++ [0x1B]) =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [0x1B, c])) ∧
            (Vt.OpenCommand pre →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x07])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    [0x07] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x07])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [0x07])) := by
  intro h
  -- `a`, then `ESC [` and BS: the terminal backs up a column within the sequence, as BS does
  -- between sequences, where one that dropped the BS as REP held `a` would leave the cursor after
  -- the `a`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h _ [0x1B, 0x5B] 0x08 (.feed (.init 3 1) [0x61]) (by decide +kernel)).1
          (.inr ⟨[], rfl, by simp⟩) (by decide) (by decide) (by decide) (by decide)).1
  exact absurd same (by decide +kernel)

theorem controls_between_rejects_lost_parameter :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [c])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [c])) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x1B, c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x1B, c])))
                    (pre ++ [0x1B]) =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [0x1B, c])) ∧
            (Vt.OpenCommand pre →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x07])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [0x07] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x07])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [0x07])) := by
  intro h
  -- `a`, then `ESC [ 2` and BS: quiesced and fed `ESC [ 2` again, the terminal holds the parameter
  -- that it held after the BS, by which CUF moves the cursor, where one that lost the parameter at
  -- the BS as REP held `a` would move it one column
  have same :=
    congrArg (fun (w : Vt.Vt) => (w.feed [0x43]).cursorPos)
      ((h _ [0x1B, 0x5B, 0x32] 0x08 (.feed (.init 3 1) [0x61]) (by decide +kernel)).1
          (.inr ⟨[0x32], rfl, by decide⟩) (by decide) (by decide) (by decide) (by decide)).2
  exact absurd same (by decide +kernel)

theorem feed_decodes (v : Vt.Vt) (bytes : List UInt8) (b : UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (high : ∀ x ∈ bytes, 0x80 ≤ x) (ascii : b < 0x80) :
    v.feed (bytes ++ [b]) = v.feed ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) :=
  Vt.Decode.feed_decodes v bytes b hv between high ascii

theorem feed_decodes_rejects_overlong :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- C1 81, an overlong `A`, then `A`: C1 begins no character, so each byte reads as U+FFFD, where
  -- a terminal that decoded the overlong form would print a second `A`
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0xC1, 0x81] 0x41 (.init 4 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_decodes_rejects_truncated_dropped :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- E2 82, the start of `€`, cut short by `A`: the two bytes read as one U+FFFD, where a terminal
  -- that dropped them would print `A` alone
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0xE2, 0x82] 0x41 (.init 4 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_decodes_rejects_continuations_merged :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- two continuation bytes alone, then `A`: each reads as a U+FFFD of its own, where a terminal
  -- that merged them would print one
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0x80, 0x80] 0x41 (.init 4 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_decodes_rejects_surrogate_merged :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              (bytes ++ [b]) =
            Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- ED A0 80, a surrogate's UTF-8 form, then `A`: A0 cannot follow ED, so the three bytes read as
  -- three U+FFFD, where a terminal that merged them would print one
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0xED, 0xA0, 0x80] 0x41 (.init 5 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem char_cut (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre)
    (cut : Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b]) :
    v.feed (pre ++ [b]) = v.feed [0xEF, 0xBF, 0xBD, b] :=
  Vt.Held.char_cut v pre b between unfinished cut

theorem char_cut_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b] →
          Vt.Ref.readsAs [0xC2, 0x41] [0x41] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0xC2, 0x41] [0x41] Vt.Vt.feed v [0xEF, 0xBF, 0xBD, b] := by
  intro h
  -- C2, which begins a character of two bytes, then `A`: the terminal draws U+FFFD and then the
  -- `A`, where one that dropped the C2 would draw the `A` alone
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 3 1) [0xC2] 0x41 (by decide +kernel)
        (.inr (.inr (.inr (.inr ⟨'\u0080', 1, by decide, by decide, by decide⟩)))) (by decide))
  exact absurd same (by decide +kernel)

theorem char_cut_rejects_lead_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b] →
          Vt.Ref.readsAs [0xC2, 0xC2] [0xC2] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0xC2, 0xC2] [0xC2] Vt.Vt.feed v [0xEF, 0xBF, 0xBD, b] := by
  intro h
  -- C2, then C2 again: the second cuts the first short, for which the terminal draws U+FFFD, where
  -- one that dropped the first would draw nothing yet
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 3 1) [0xC2] 0xC2 (by decide +kernel)
        (.inr (.inr (.inr (.inr ⟨'\u0080', 1, by decide, by decide, by decide⟩)))) (by decide))
  exact absurd same (by decide +kernel)

theorem vt_holds (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre) : v.feed pre = v.feed (Vt.Ref.held pre) :=
  Vt.Held.vt_holds v pre between unfinished

theorem vt_holds_rejects_newest :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.oscNewest Vt.Vt.feed v pre = Vt.Ref.oscNewest Vt.Vt.feed v (Vt.Ref.held pre) := by
  intro h
  -- an OSC whose payload is `1` and then 2048 `0`s: the terminal keeps the first 2048 bytes, the
  -- `1` among them, where one that kept the newest would hold only `0`s
  have hok :
    ∀ x ∈ (0x31 :: List.replicate 2048 0x30 : List UInt8),
      x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rw [List.eq_of_mem_replicate hx]
      decide
  have same :=
    congrArg (·.pstate)
      (h (Vt.Vt.init 1 1) (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30) (by decide +kernel)
        (.inr (.inr (.inl ⟨_, [], (List.append_nil _).symm, hok, .inl rfl⟩))))
  have hl :
    Vt.Ref.oscNewest Vt.Vt.feed (Vt.Vt.init 1 1)
        (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30) =
      (Vt.Vt.init 1 1).feed (0x1B :: 0x5D :: 0x30 :: List.replicate 2047 0x30) := by
    unfold Vt.Ref.oscNewest
    rw [ite_eq_left (by decide +kernel)]
    exact congrArg _ (by decide +kernel)
  have hr :
    Vt.Ref.oscNewest Vt.Vt.feed (Vt.Vt.init 1 1)
        (Vt.Ref.held (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30)) =
      (Vt.Vt.init 1 1).feed (0x1B :: 0x5D :: 0x31 :: List.replicate 2047 0x30) := by
    have hheld :
      Vt.Ref.held (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30) =
        0x1B :: 0x5D :: 0x31 :: List.replicate 2047 0x30 := by
      decide +kernel
    rw [hheld]
    unfold Vt.Ref.oscNewest
    rw [ite_eq_right (by decide +kernel)]
  rw [hl, hr] at same
  have hg : (Vt.Vt.init 1 1).pstate = .ground := rfl
  have hu : (Vt.Vt.init 1 1).u8need = 0 := rfl
  have hok0 :
    ∀ x ∈ (0x30 :: List.replicate 2047 0x30 : List UInt8),
      x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A := by
    intro x hx
    obtain rfl : x = 0x30 := by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact List.eq_of_mem_replicate hx
    decide
  have hok1 :
    ∀ x ∈ (0x31 :: List.replicate 2047 0x30 : List UInt8),
      x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A :=
    fun x hx =>
    hok x
      (by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact
            List.mem_cons_of_mem _
              (List.mem_replicate.mpr ⟨by omega, (List.eq_of_mem_replicate hx)⟩))
  obtain ⟨a0, t0, h0, e0⟩ := Vt.Held.osc_first _ hg hu 0x30 _ hok0
  obtain ⟨a1, t1, h1, e1⟩ := Vt.Held.osc_first _ hg hu 0x31 _ hok1
  rw [h0, h1] at same
  have hacc : a0 = a1 := by injection same
  rw [hacc, e1] at e0
  exact absurd (List.cons.inj e0).1 (by decide)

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

theorem vt_conforms_rejects_utf8_replaced :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
              Vt.Vt.getModes Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats v (screen v)) ∧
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
  Mediation.title_sent between ts ok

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
  Mediation.heard_sent v ts ok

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
      ts.foldl Stream.Token.reprogress p := Mediation.progress_sent v ts ok p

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
    ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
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
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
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
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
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
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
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
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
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
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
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

theorem stream_exact_rejects_sub_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.subPassed Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.subPassed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.subPassed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- SUB, which the mediator releases as CAN and the `␦` the terminal draws for it, where one that
  -- passed SUB on would leave each client to draw it as it may
  have ok : ∀ t ∈ [Stream.Token.control 0x1A], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unfolded :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- SGR with its final byte written as 0xED, which the mediator releases folded, as the terminal
  -- reads it, where one that released it as it came would leave a client that does not fold it
  -- to read another sequence
  have ok : ∀ t ∈ [Stream.Token.raised (.csi none [] 0x6D) 2], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok Stream.Token.Raisable
    unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_capped :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- SGR 1 padded with zeros past what the scanner holds, which the mediator shows as `CSI 1 m`,
  -- what the terminal reads, where one that dropped such a sequence would show clients nothing
  have ok : ∀ t ∈ [Stream.Token.seq (List.replicate 130 0x30 ++ [0x31]) [] 0x6D], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_respelled :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.respelled Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount v v.repeats ts) ∧
            ((Stream.respelled Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.respelled Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- xterm's setting of its key modifiers, `CSI > 4 ; 2 m`, padded with zeros past what the
  -- scanner holds, which the mediator withholds, where one that showed such a sequence written
  -- short, as the terminal reads it, would let it reach every client
  have ok :
    ∀ t ∈ [Stream.Token.seq ([0x3E] ++ List.replicate 130 0x30 ++ [0x34, 0x3B, 0x32]) [] 0x6D],
      t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem passes_listed (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (shown : (Mediation.feed v .ground t.bytes).visible = t.bytes) : t.passes = true :=
  Mediation.passes_of_visible v between t ok shown

theorem passes_listed_rejects_transparent :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.transparent Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true := by
  intro h
  -- ENQ, which a client answers with its answerback and the mediator withholds, where one that
  -- passes every byte on shows it as written
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.control 0x05)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem listed_passes (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (listed : t.passes = true) : (Mediation.feed v .ground t.bytes).visible = t.bytes :=
  Mediation.visible_of_passes v between t ok listed

theorem listed_passes_rejects_silent :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.passes = true →
              ((Stream.silent Mediation.feed) v .ground t.bytes).visible = t.bytes := by
  intro h
  -- a printed character, which passes and which a mediator that releases nothing keeps
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.text 'A')
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem listed_passes_rejects_clipboard :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.passes = true →
              ((Stream.withholds [0x1B, 0x5D, 0x35, 0x32] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes := by
  intro h
  -- a clipboard set, OSC 52 ; c ; YQ==, which passes and which a mediator that withholds OSC 52
  -- keeps from its clients
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel)
      (.osc [0x35, 0x32, 0x3B, 0x63, 0x3B, 0x59, 0x51, 0x3D, 0x3D] false)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem vt_reads (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (ss : List Vt.Ref.Seq) (ok : t.Ok)
    (reads : t.reads = some ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed t.bytes = v.feed (ss.flatMap Vt.Ref.Seq.bytes) :=
  Vt.Reads.reads_feed hv between t ss ok reads

theorem vt_reads_rejects_erase_all :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (ss : List Vt.Ref.Seq),
            t.Ok →
              t.reads = some ss →
              (∀ s ∈ ss, s.Ok) ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                    (ss.flatMap Vt.Ref.Seq.bytes) := by
  intro h
  -- ED with no parameter, which erases below the cursor, read as ED 2: from a terminal that holds
  -- `A` before its cursor
  have ok : (Stream.Token.csi none [] 0x4A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 2 1) [0x41]) (by decide +kernel) (.csi none [] 0x4A) [.ed 0] ok rfl).2
  exact absurd this (by decide +kernel)

theorem vt_reads_rejects_second_count :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
              Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (ss : List Vt.Ref.Seq),
            t.Ok →
              t.reads = some ss →
              (∀ s ∈ ss, s.Ok) ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
                      Vt.Vt.feed)
                    v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
                      Vt.Vt.feed)
                    v (ss.flatMap Vt.Ref.Seq.bytes) := by
  intro h
  -- CUU counted by its second parameter instead of its first: from the bottom row of three, up two
  -- rows instead of one, where a `B` then lands on the top row
  have ok : (Stream.Token.seq [0x31, 0x3B, 0x32] [] 0x41).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => (w.feed [0x42]).getRow 0)
      (h _ (.feed (.init 2 3) [0x0A, 0x0A]) (by decide +kernel) (.seq [0x31, 0x3B, 0x32] [] 0x41)
          [.cuu 1] ok rfl).2
  exact absurd this (by decide +kernel)

theorem vt_repeats (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    (Vt.Ref.Seq.rep t.repCount).Ok ∧ v.feed t.bytes = v.feed (Vt.Ref.Seq.rep t.repCount).bytes :=
  Vt.Reads.repeats_feed between t ok repeated

theorem vt_repeats_rejects_zero_none :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              (Vt.Ref.Seq.rep t.repCount).Ok ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x30, 0x62] [] Vt.Vt.feed) v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x30, 0x62] [] Vt.Vt.feed) v
                    (Vt.Ref.Seq.rep t.repCount).bytes := by
  intro h
  -- REP with a zero count, which repeats once, read as nothing: from a terminal that holds `A`
  have ok : (Stream.Token.csi none [0] 0x62).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel) (.csi none [0] 0x62) ok
          ((Mediation.csi_verdict_rep ok).2 ⟨rfl, rfl⟩)).2
  exact absurd this (by decide +kernel)

theorem vt_repeats_rejects_last_count :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              (Vt.Ref.Seq.rep t.repCount).Ok ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x62] [0x1B, 0x5B, 0x32, 0x62]
                      Vt.Vt.feed)
                    v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x62] [0x1B, 0x5B, 0x32, 0x62]
                      Vt.Vt.feed)
                    v (Vt.Ref.Seq.rep t.repCount).bytes := by
  intro h
  -- REP counted by its last parameter instead of its first: twice instead of once
  have ok : (Stream.Token.csi none [1, 2] 0x62).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 3 1).feed [0x41]) (by decide +kernel) (.csi none [1, 2] 0x62) ok
          ((Mediation.csi_verdict_rep ok).2 ⟨rfl, rfl⟩)).2
  exact absurd this (by decide +kernel)

theorem vt_rewrites (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (bytes : List UInt8) (ok : t.Ok)
    (rewrites : t.verdict = .rewrites bytes) :
    (v.feed bytes).feed [0x7F] = (v.feed t.bytes).feed [0x7F] :=
  Vt.Hidden.rewrites_feed hv between t bytes ok rewrites

theorem vt_rewrites_rejects_uk_graphics :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  intro h
  -- `ESC ( A`, the United Kingdom set, which linger rewrites as `ESC ( B`, ASCII, read as
  -- `ESC ( 0`, DEC's line drawing: a `q` then prints as a line instead of as itself
  have ok : (Stream.Token.escSeq [0x28] 0x41).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => (w.feed [0x71]).getRow 0)
      (h _ (.init 2 1) (by decide +kernel) (.escSeq [0x28] 0x41) [0x1B, 0x28, 0x42] ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_sub_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) ((Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) v t.bytes) [0x7F] := by
  intro h
  -- SUB, which linger rewrites as CAN then `␦`, read as nothing: the terminal then shows no `␦`
  have ok : (Stream.Token.control 0x1A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.init 2 1) (by decide +kernel) (.control 0x1A) ([0x18] ++ String.utf8EncodeChar '␦') ok
        rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_padding_dropped :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 126 0x30 ++ [0x31, 0x43]) [] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 126 0x30 ++ [0x31, 0x43]) []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 126 0x30 ++ [0x31, 0x43]) []
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 126 0x30 ++ [0x31, 0x43]) []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 126 0x30 ++ [0x31, 0x43]) []
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  -- CUF 1 written with 126 leading zeros, longer than linger passes as written, which it rewrites
  -- as `CSI 1 C`, read as nothing: an `A` then lands in the first column instead of the second.
  -- The rewriting spells its count with `Vt.Ref.dec`, which recurses on a measure, so the kernel
  -- computes the verdict.
  have ok : (Stream.Token.seq (List.replicate 126 0x30 ++ [0x31]) [] 0x43).Ok := by
    unfold Stream.Token.Ok; decide +kernel
  have hv :
    (Stream.Token.seq (List.replicate 126 0x30 ++ [0x31]) [] 0x43).verdict =
      .rewrites [0x1B, 0x5B, 0x31, 0x43] := by
    have key :
      (match (Stream.Token.seq (List.replicate 126 0x30 ++ [0x31]) [] 0x43).verdict with
        | .rewrites b => b == [0x1B, 0x5B, 0x31, 0x43]
        | _ => false) =
        true := by
      decide +kernel
    revert key
    generalize (Stream.Token.seq (List.replicate 126 0x30 ++ [0x31]) [] 0x43).verdict = x
    cases x <;> simp
  have :=
    congrArg (fun w : Vt.Vt => (w.feed [0x41]).getRow 0)
      (h _ (.init 2 1) (by decide +kernel) (.seq (List.replicate 126 0x30 ++ [0x31]) [] 0x43)
        [0x1B, 0x5B, 0x31, 0x43] ok hv)
  exact absurd this (by decide +kernel)

theorem vt_ignores (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (hidden : t.verdict = .withheld ∨ t.verdict = .owned) :
    (v.feed t.bytes).feed [0x7F] = v.feed [0x7F] := Vt.Hidden.ignores_feed hv between t ok hidden

theorem vt_ignores_rejects_erase_past :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨ t.verdict = .owned →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                  [0x7F] := by
  intro h
  -- ED 4, past ED's last kind, which the terminal ignores, read as ED 2: from a terminal that
  -- holds `A`, which ED 2 erases
  have ok : (Stream.Token.seq [0x34] [] 0x4A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 2 1) [0x41]) (by decide +kernel) (.seq [0x34] [] 0x4A) ok (.inl rfl))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_seventeen_parameters :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 16 0x3B ++ [0x21, 0x70])
              [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨ t.verdict = .owned →
              (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 16 0x3B ++ [0x21, 0x70])
                    [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 16 0x3B ++ [0x21, 0x70])
                      [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 16 0x3B ++ [0x21, 0x70])
                    [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                  v [0x7F] := by
  intro h
  -- DECSTR with seventeen parameters, one more than the terminal keeps, so that it ignores the
  -- sequence, read as DECSTR: from a terminal whose pen is bold, which DECSTR resets
  have ok : (Stream.Token.seq (List.replicate 16 0x3B) [0x21] 0x70).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getPen)
      (h _ (.feed (.init 2 1) [0x1B, 0x5B, 0x31, 0x6D]) (by decide +kernel)
        (.seq (List.replicate 16 0x3B) [0x21] 0x70) ok (.inl rfl))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_decid_reset :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨ t.verdict = .owned →
              (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) v t.bytes) [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) v [0x7F] := by
  intro h
  -- DECID, which linger answers, read as RIS: from a terminal that holds `A`, which RIS erases
  have ok : (Stream.Token.esc 0x5A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 2 1) [0x41]) (by decide +kernel) (.esc 0x5A) ok (.inr rfl))
  exact absurd this (by decide +kernel)

theorem vt_append (v : Vt.Vt) (a b : List UInt8) : v.feed (a ++ b) = (v.feed a).feed b :=
  Vt.feed_append v a b

theorem vt_append_rejects_dropped :
    ¬∀ (v : Vt.Vt) (a b : List UInt8),
        Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v (a ++ b) =
          Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v a) b := by
  intro h
  -- `a`, then `ESC [`, BS and `C` in one read: BS backs up a column and CUF moves one, where one
  -- that dropped a BS ending a read as REP held `a` would end a column further when `C` came in
  -- the next
  have same := congrArg Vt.Vt.cursorPos (h ((Vt.Vt.init 3 1).feed [0x61]) [0x1B, 0x5B, 0x08] [0x43])
  exact absurd same (by decide +kernel)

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

theorem cancel_released (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8)
    (cancels : k = 0x18 ∨ k = 0x1A) :
    (Mediation.feed v s [k]).vt = v.feed [k] ∧
      (Mediation.feed v s [k]).scan = .ground ∧
      (Mediation.feed v s [k]).visible =
        s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
      (Mediation.feed v s [k]).replies = [] ∧
      (Mediation.feed v s [k]).asks = false ∧
      (Mediation.feed v s [k]).notice = none ∧
      (Mediation.feed v s [k]).marks = [] ∧ (Mediation.feed v s [k]).progress = none :=
  Vt.Controls.cancel_released v s k cancels

theorem cancel_released_rejects_ignored :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).progress = none := by
  intro h
  -- CAN, which the mediator releases, where one that ignored it would keep it from every client
  have := (h (Vt.Vt.init 2 1) .ground 0x18 (Or.inl rfl)).2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_alone :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.cancelsAlone Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).asks = false ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).notice = none ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).progress = none := by
  intro h
  -- an ESC held, then CAN: the mediator releases the ESC before CAN, where one that released CAN
  -- alone would keep the ESC from every client
  have := (h (Vt.Vt.init 2 1) .esc 0x18 (Or.inl rfl)).2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_answered :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).progress = none := by
  intro h
  -- `ESC [ 5` held, then CAN: the request is cancelled and goes unanswered, where a mediator that
  -- read CAN as `n` would answer the status report
  have := (h (Vt.Vt.init 2 1) (.csi [0x35, 0x5B, 0x1B]) 0x18 (Or.inl rfl)).2.2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_notified :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).progress = none := by
  intro h
  -- `OSC 9 ; x` held, then CAN: the notification is cancelled, where a mediator that read CAN as
  -- BEL would post it
  have :=
    (h (Vt.Vt.init 2 1) (.osc [0x78, 0x3B, 0x39, 0x5D, 0x1B] false) 0x18 (Or.inl rfl)).2.2.2.2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_sub_passed :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.subPassed Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.subPassed Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.subPassed Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).asks = false ∧
            ((Stream.subPassed Mediation.feed) v s [k]).notice = none ∧
            ((Stream.subPassed Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).progress = none := by
  intro h
  -- SUB, which the mediator releases as CAN and the `␦` the terminal draws for it, where one that
  -- passed SUB on would leave each client to draw it as it may
  have := (h (Vt.Vt.init 2 1) .ground 0x1A (Or.inr rfl)).2.2.1
  exact absurd this (by decide +kernel)

theorem escape_released (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8)
    (escaped : Mediation.EscapedString s)
    (escape : 0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C) :
    Mediation.feed v s [b] =
      Mediation.Result.append
        { vt := v, scan := .esc, visible := s.held.dropLast ++ [0x18] ++ s.owed, replies := [] }
        (Mediation.feed v .esc [b]) := Vt.Controls.escape_released v s b escaped escape

theorem escape_released_rejects_uncancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.escapeUncancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc, visible := s.held.dropLast ++ [0x18] ++ s.owed,
                replies := [] }
              ((Stream.escapeUncancelled Mediation.feed) v .esc [b]) := by
  intro h
  -- a passed OSC with its ESC held, then `7`: the mediator releases CAN, which ends the string for
  -- a client in it, where one that released no CAN would leave the client in the string
  have :=
    congrArg Mediation.Result.visible
      (h (Vt.Vt.init 2 1) (.oscPass true) 0x37 rfl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem escape_released_rejects_terminated :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.readsAs [0x37] [0x5C] Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc, visible := s.held.dropLast ++ [0x18] ++ s.owed,
                replies := [] }
              ((Stream.readsAs [0x37] [0x5C] Mediation.feed) v .esc [b]) := by
  intro h
  -- a passed OSC with its ESC held, then `7`: the ESC abandons the string, which the mediator ends
  -- with CAN, where one that read the `7` as the `\` of ST would end it as ST does
  have :=
    congrArg Mediation.Result.visible
      (h (Vt.Vt.init 2 1) (.oscPass true) 0x37 rfl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem scan_capped (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes)
    (within : s.capped = s) :
    (Mediation.feed v s bytes).scan.capped = (Mediation.feed v s bytes).scan :=
  Mediation.scan_capped v s bytes within

theorem scan_capped_rejects_hoarding :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes),
        s.capped = s →
          (Stream.hoarding Mediation.feed v s bytes).scan.capped =
            (Stream.hoarding Mediation.feed v s bytes).scan := by
  intro h
  -- an OSC of 255 payload bytes, one more than the scanner holds of one with its `ESC ]`: a
  -- scanner that held it whole would hold more than its cap
  have same := h (Vt.Vt.init 1 1) .ground ([0x1B, 0x5D] ++ List.replicate 255 0x41) rfl
  exact absurd same (by decide +kernel)

theorem scan_capped_rejects_nested :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes),
        s.capped = s →
          (Stream.nested Mediation.feed v s bytes).scan.capped =
            (Stream.nested Mediation.feed v s bytes).scan := by
  intro h
  -- ESC, then CSI's C1 byte: the scanner holds the C1 byte within the escape sequence, and one
  -- that held it within another would hold two
  have same := h (Vt.Vt.init 1 1) .ground [0x1B, 0x9B] rfl
  exact absurd same (by decide +kernel)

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

theorem feed_cancels_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem c1_ignored_applies :
    ∃ (v : Vt.Vt) (_ : Char) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, 'a', .init 1 1, by decide +kernel⟩

theorem high_folded_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem c1_inside_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, 0, by decide +kernel⟩

theorem escape_ends_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem controls_kept_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, 0, by decide +kernel⟩

theorem string_controls_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], [], 0, by decide +kernel⟩

theorem osc_escape_bell_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem escape_inside_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem del_inside_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem controls_inside_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem controls_between_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, [], 0, .init 1 1, by decide +kernel⟩

theorem feed_decodes_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, [], 0, .init 1 1, by decide +kernel⟩

theorem char_cut_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], 0, by decide +kernel⟩

theorem vt_holds_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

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

theorem passes_listed_applies :
    ∃ (v : Vt.Vt) (_ : v.atBoundary = true) (t : Stream.Token) (_ : t.Ok),
      (Mediation.feed v .ground t.bytes).visible = t.bytes :=
  ⟨Vt.Vt.init 1 1, by decide +kernel, .text 'A', by
    unfold Stream.Token.Ok; decide, by decide +kernel⟩

theorem listed_passes_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem vt_reads_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, .init 1 1, by decide +kernel⟩

theorem vt_repeats_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem vt_rewrites_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, .init 1 1, by decide +kernel⟩

theorem vt_ignores_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, .init 1 1, by decide +kernel⟩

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
