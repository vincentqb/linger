module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Mediation
public import Terminal.CoreSpec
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
import all Terminal.Proofs.Leave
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
import all Terminal.Proofs.Softens

/-! # The witnesses of the headline theorems' hypotheses

A headline whose hypotheses are about a hole has a witness in `Challenge.lean`, marked
`@[witness headline]`: the existence of inputs that meet them, up to the last that mentions a
hole, so that the headline is not true only because nothing meets its hypotheses. Each is
proved here, in the order `Challenge.lean` states them, and `Terminal.Solution` gathers them
for `lake comparator`. -/

public section

namespace Terminal

theorem replay_restores_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (_ : Vt.Vt),
      Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
        Vt.Vt.atBoundary Vt.Vt.stashedCursor v :=
  ⟨1, Nat.one_pos, Vt.Vt.init 80 24, Vt.Vt.init 80 24, fun _ =>
    ⟨fun waits => absurd waits (by decide +kernel), fun _ held =>
      nomatch
        (Option.isNone_iff_eq_none.mp (by decide +kernel) :
              Vt.Vt.stashedCursor (Vt.Vt.init 80 24) = none).symm.trans
          held⟩⟩

theorem replay_history_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (w : Vt.Vt) (keeps : Stream.Csi → Bool) (_ :
      Vt.Vt → Vt.Vt) (_ : keeps (Stream.Csi.read [0x31]) = false) (_ :
      keeps (Stream.Csi.read [0x33]) = false) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w) (_ :
      w.colCount = v.colCount) (_ : w.rowCount = v.rowCount), (Render.sbRows v).isEmpty = false :=
  ⟨1, Nat.one_pos, (Vt.Vt.init 2 1).feed [0x41, 0x0A], (Vt.Vt.init 2 1).feed [0x41, 0x0A], fun _ =>
    false, id, rfl, rfl, .feed (.init 2 1) [0x41, 0x0A], .feed (.init 2 1) [0x41, 0x0A], rfl, rfl,
    by
    rw [Render.sbRows_observed]; rfl⟩

theorem replay_trims_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (_ : (Render.sbRows v).isEmpty = false) (bytes :
      Render.Bytes), Replay.Emits Replay.next budget (Replay.start v) bytes :=
  ⟨1, Nat.one_pos, (Vt.Vt.init 2 1).feed [0x41, 0x0A], by
    rw [Render.sbRows_observed]; rfl, _, Replay.emits_remaining 1 Nat.one_pos _⟩

theorem replay_keeps_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (w : Vt.Vt) (keeps : Stream.Csi → Bool) (_ :
      Vt.Vt → Vt.Vt) (_ : keeps (Stream.Csi.read [0x31]) = false) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w) (_ :
      w.atBoundary = true) (_ : w.colCount = v.colCount) (_ : w.rowCount = v.rowCount),
      (Render.sbRows v).isEmpty = true :=
  ⟨1, Nat.one_pos, Vt.Vt.init 1 1, Vt.Vt.init 1 1, fun _ => false, id, rfl, .init 1 1, .init 1 1, by
    decide +kernel, rfl, rfl, by decide +kernel⟩

theorem replay_synchronized_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes :=
  ⟨1, Nat.one_pos, Vt.Vt.init 1 1, Render.synced (Vt.Vt.init 1 1), by
    rw [← Replay.start_faithful (Vt.Vt.init 1 1)]
    exact Replay.emits_remaining 1 Nat.one_pos (Replay.start (Vt.Vt.init 1 1))⟩

theorem replay_leads_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := replay_synchronized_applies

theorem replay_keys_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := replay_synchronized_applies

theorem replay_marks_joined_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := replay_synchronized_applies

theorem history_kept_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem history_counted_applies :
    ∃ (v : Vt.Vt) (w : Vt.Vt) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w :=
  ⟨Vt.Vt.init 1 1, Vt.Vt.init 1 1, .init 1 1, .refl⟩

theorem resize_ends_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem live_shape_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem live_mouse_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem live_title_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem quiesce_keeps_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, [], .init 1 1, by decide +kernel⟩

theorem quiesce_forgets_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem fit_keeps_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem cursorWaits_print_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
      (_ : v.atBoundary = true), 2 ≤ v.colCount :=
  ⟨Vt.Vt.init 2 2, .init 2 2, by decide +kernel, by decide +kernel⟩

theorem cursorWaits_last_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.cursorWaits = true :=
  ⟨(Vt.Vt.init 2 2).feed [0x61, 0x62], .feed (.init 2 2) _, by decide +kernel⟩

theorem cursorHolds_saved_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem cursorHolds_last_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.cursorHolds = true := ⟨(Vt.Vt.init 1 1).feed [0x41], .feed (.init 1 1) _, by decide +kernel⟩

theorem feed_inert_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem del_forgets_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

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

theorem resize_amid_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : Nat) (_ : Nat), v.atBoundary = true :=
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

theorem screenText_rows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem scan_in_step_applies :
    ∃ (v : Vt.Vt) (bytes : Render.Bytes) (_ : v.atBoundary = true),
      (v.feed bytes).atBoundary = true := ⟨Vt.Vt.init 1 1, [], by decide +kernel, by decide +kernel⟩

theorem history_rows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem leave_canonical_all_applies :
    ∃ (w : Vt.Vt), 2 ≤ w.rowCount := ⟨Vt.Vt.init 1 2, by decide +kernel⟩

theorem leave_titles_last_applies :
    ∃ (w : Vt.Vt) (width : Nat) (k : Nat), k < (Render.leaveFrom w.atBoundary width).length :=
  ⟨Vt.Vt.init 1 1, 0, 0, Render.leaveFrom_pos _ _⟩

theorem vt_keeps_applies : ∃ (v : Vt.Vt) (_ : Vt.Ref.Kept), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, .apc [], by decide +kernel⟩

theorem wraps_early_applies :
    ∃ (v : Vt.Vt) (c : Char) (y : Nat) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Vt.Ref.width c = 2) (_ : v.getModes.wrap = true) (_ :
      v.getModes.origin = false) (_ : 2 ≤ v.colCount) (_ :
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot),
      Vt.Ref.regional c = true →
        ∀ x,
          v.colCount ≤ x + 3 →
            x + 1 < v.colCount →
            Vt.Ref.regional ((v.getRow y).getD x default).base = true →
            ((v.getRow y).getD x default).marks ≠ [] :=
  ⟨Vt.Vt.init 2 2, Char.ofNat 0x1F1F7, 0, .init 2 2, by decide +kernel, by decide +kernel, by
    decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ x _ room regional => by
    obtain rfl : x = 0 := by
      have cols : (Vt.Vt.init 2 2).colCount = 2 := by decide +kernel
      omega
    exact absurd regional (by decide +kernel)⟩

theorem vs16_wraps_early_applies :
    ∃ (v : Vt.Vt) (c : Char) (y : Nat) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Render.Printable c) (_ : Vt.Ref.width c = 1) (_ :
      Vt.Ref.decGraphic c = c ∨
        ((Vt.stick v).so && (Vt.stick v).g1 || !(Vt.stick v).so && (Vt.stick v).g0) = false)
      (_ : v.getModes.wrap = true) (_ : v.getModes.origin = false) (_ : 2 ≤ v.colCount),
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot :=
  ⟨Vt.Vt.init 2 2, '#', 0, .init 2 2, by decide +kernel, by decide +kernel, by decide +kernel,
    Or.inl (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, by
    decide +kernel⟩

theorem pad_softens_applies :
    ∃ (v : Vt.Vt) (k : Vt.Ref.Unpad) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true),
      Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd Vt.Vt.historyEnds
        Vt.Vt.getModes Vt.stick k v := Vt.Softens.applies

theorem pads_kept_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem cells_fit_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v :=
  ⟨Vt.Vt.init 1 1, .init 1 1⟩

theorem erase_saved_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem reset_erases_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem title_source_applies : ∃ (v : Vt.Vt) (_ : List Stream.Token), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, [], by decide +kernel⟩

theorem title_cut_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem resize_ends_update_applies :
    ∃ (v : Vt.Vt) (cols : Nat) (rows : Nat),
      Vt.clampDim cols ≠ v.colCount ∨ Vt.clampDim rows ≠ v.rowCount :=
  ⟨Vt.Vt.init 1 1, 2, 1, .inl (by decide +kernel)⟩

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

theorem rep_carries_applies :
    ∃ (v : Vt.Vt) (y : Vt.Vt) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : y.atBoundary = true), y.feed [0x7F] = v.feed [0x7F] :=
  ⟨Vt.Vt.init 1 1, Vt.Vt.init 1 1, .init 1 1, by decide +kernel, by decide +kernel, rfl⟩

theorem rep_bounded_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem vt_rewrites_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := ⟨Vt.Vt.init 1 1, .init 1 1, by decide +kernel⟩

theorem vt_restates_applies : ∃ (v : Vt.Vt), v.atBoundary = true :=
  ⟨Vt.Vt.init 1 1, by decide +kernel⟩

theorem vt_ignores_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
      (_ : v.atBoundary = true) (t : Stream.Token) (_ : t.Ok),
      t.verdict = .withheld ∨
        t.verdict = .owned ∨
        t.verdict = .widens ∧
          Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
            true :=
  ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x41], .feed (.init 1 1) [0x41], by decide +kernel, .char '\uFE0F',
    by
    unfold Stream.Token.Ok; decide, .inr (.inr ⟨rfl, by decide +kernel⟩)⟩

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
