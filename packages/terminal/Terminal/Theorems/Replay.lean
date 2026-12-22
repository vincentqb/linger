module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
public import Terminal.CoreSpec.Controls
public import Terminal.CoreSpec.Keys
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.HistoryLaid
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Resize
import all Terminal.Proofs.Counts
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
import all Terminal.Proofs.Later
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
import all Terminal.Proofs.Joined
import all Terminal.Proofs.Keys
import all Terminal.Proofs.Keys.Repaint
import all Terminal.Proofs.Pends
import all Terminal.Proofs.Refit
import all Terminal.Proofs.Relayed
import all Terminal.Proofs.Unfitted
import all Terminal.Proofs.Erasing

/-! # Part 1 of `Challenge.lean`: replay and the live terminal

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem replay_restores (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (rearms :
      Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
        Vt.Vt.atBoundary Vt.Vt.stashedCursor v) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        Vt.Restores (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
          Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
          Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats v w
          (w.feed bytes) := Render.restores budget positive v w rearms

private theorem rearms_narrow {feed : Vt.Vt → List UInt8 → Vt.Vt} {v : Vt.Vt}
    (narrow : v.colCount < 4) :
    Vt.Rearms feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.atBoundary
      Vt.Vt.stashedCursor v :=
  fun _ => ⟨fun _ ends => absurd ends.1 (by omega), fun _ _ _ ends => absurd ends.1 (by omega)⟩

theorem replay_restores_rejects_resaved :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x37])) v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, -, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 2 1).feed [0x1B, 0x37, 0x41]) (Vt.Vt.init 2 1)
      (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start (((Vt.Vt.init 2 1).feed [0x1B, 0x37, 0x41]).feed [0x1B, 0x37]))
      (Render.synced (((Vt.Vt.init 2 1).feed [0x1B, 0x37, 0x41]).feed [0x1B, 0x37])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have ok : ∀ t ∈ [Stream.Token.esc 0x38, .text 'B'], t.Ok := by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;> unfold Stream.Token.Ok <;> decide
  have row :=
    ((live (.feed (.init 2 1) _) (.init 2 1) (by decide +kernel) (by decide +kernel)).2
          (by decide +kernel) [.esc 0x38, .text 'B'] ok).1.2.2.1
      0 (by decide +kernel)
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem replay_restores_rejects_unreversed :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x5B, 0x3F, 0x35, 0x6C])) v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, modes, -⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x35, 0x68]) (Vt.Vt.init 1 1)
      (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        (((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x35, 0x68]).feed
          [0x1B, 0x5B, 0x3F, 0x35, 0x6C]))
      (Render.synced
        (((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x35, 0x68]).feed
          [0x1B, 0x5B, 0x3F, 0x35, 0x6C])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  exact absurd (congrArg Vt.Modes.reverseVideo modes) (by decide +kernel)

theorem replay_restores_rejects_steady :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C]))
                      v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, modes, -⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x68]) (Vt.Vt.init 1 1)
      (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        (((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x68]).feed
          [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C]))
      (Render.synced
        (((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x68]).feed
          [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  exact absurd (congrArg Vt.Modes.cursorBlink modes) (by decide +kernel)

theorem replay_restores_rejects_x10_dropped :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x5B, 0x3F, 0x39, 0x6C])) v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, -, mouse, -⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x39, 0x68]) (Vt.Vt.init 1 1)
      (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        (((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x39, 0x68]).feed
          [0x1B, 0x5B, 0x3F, 0x39, 0x6C]))
      (Render.synced
        (((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x39, 0x68]).feed
          [0x1B, 0x5B, 0x3F, 0x39, 0x6C])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  exact absurd (mouse (by decide +kernel)) (by decide +kernel)

theorem replay_restores_rejects_saving :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits (Replay.trailed [0x1B, 0x5B, 0x3F, 0x37, 0x73] Replay.next) budget
                    (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  have trailedOf :
    ∀ {P : Type} {next : Nat → P → Option (Render.Bytes × P)} {B : Nat} {extra : Render.Bytes}
      {p : P} {raw : Render.Bytes},
      Replay.Emits next B p raw →
        (next B p).isSome = true →
        raw.length + extra.length ≤ B →
        Replay.Emits (Replay.trailed extra next) B p (raw ++ extra) := by
    intro P next B extra p raw he
    induction he with
    | done h =>
      intro hs; rw [h] at hs; cases hs
    | @step p q chunk rest h bounded more ih =>
      intro _ hlen
      have hlen' : chunk.length + extra.length ≤ B := by
        simp only [List.length_append] at hlen; omega
      cases hq : next B q
      · have hr : rest = [] := by
          cases more with
          | done _ => rfl
          | step h' _ _ =>
            rw [h'] at hq; cases hq
        subst hr
        have ht : Replay.trailed extra next B p = some (chunk ++ extra, q) := by
          simp [Replay.trailed, h, hq, hlen']
        have hd : Replay.trailed extra next B q = none := by simp [Replay.trailed, hq]
        have e := Replay.Emits.step ht (by simpa using hlen') (Replay.Emits.done hd)
        simpa using e
      · have going : (next B q).isSome = true := by
          rw [hq]; rfl
        have fits : rest.length + extra.length ≤ B := by
          simp only [List.length_append] at hlen; omega
        have ht : Replay.trailed extra next B p = some (chunk, q) := by simp [Replay.trailed, h, hq]
        simpa [List.append_assoc] using Replay.Emits.step ht bounded (ih going fits)
  obtain ⟨bytes, emits, -, -, -, -, slots, -⟩ :=
    h 65536 (by decide) (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) (rearms_narrow (by decide +kernel))
  have raw :
    Replay.Emits Replay.next 65536 (Replay.start (Vt.Vt.init 1 1))
      (Render.synced (Vt.Vt.init 1 1)) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 65536 (by decide) _
  have streamed :=
    trailedOf (extra := [0x1B, 0x5B, 0x3F, 0x37, 0x73]) raw (by decide +kernel) (by decide +kernel)
  have same := Replay.Emits.unique emits streamed
  subst same
  exact absurd slots (by decide +kernel)

theorem replay_restores_rejects_mid_character :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
                      (fun (v : Vt.Vt) => Vt.Vt.Decodable (v.feed [0x7F])))
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  have ext :
    ∀ a b : Vt.Vt,
      a.cols = b.cols →
        a.rows = b.rows →
        a.grid = b.grid →
        a.cursor = b.cursor →
        a.pen = b.pen →
        a.modes = b.modes →
        a.top = b.top →
        a.bot = b.bot →
        a.tabs = b.tabs →
        a.sb.data = b.sb.data →
        a.sb.start = b.sb.start →
        a.sb.ends = b.sb.ends →
        a.altGrid = b.altGrid →
        a.saved = b.saved →
        a.title = b.title →
        a.g0Line = b.g0Line →
        a.g1Line = b.g1Line →
        a.shiftOut = b.shiftOut →
        a.pstate = b.pstate →
        a.u8need = b.u8need →
        a.u8acc = b.u8acc →
        a.bell = b.bell →
        a.last = b.last →
        a.slots = b.slots →
        a.altKept = b.altKept →
        a.altSaved = b.altSaved →
        a.ends = b.ends →
        a.stashEnds = b.stashEnds →
        a.keptEnds = b.keptEnds →
        a.pushed = b.pushed → a.taken = b.taken → a.erased = b.erased → a = b := by
    rintro
      ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _⟩
      ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _⟩
    intros
    dsimp only at *
    subst_vars
    rfl
  have settles :
    Vt.Vt.feed
        ({ (Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63] with
            u8need := 1, cursor := { x := 3 } } :
          Vt.Vt)
        [0x7F] =
      ((Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63]).feed [0x7F] :=
    ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have reached : Vt.LiveReachableVt (((Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63]).feed [0x7F]) :=
    .feed (.feed (.init 3 1) _) _
  have decoded := Vt.quiesce_decodable reached
  rw [Render.quiesce_of_atBoundary (Vt.u8Ok_of_liveReachable reached)
      (by decide +kernel)] at decoded
  have door :
    Vt.Vt.Decodable
      (Vt.Vt.feed
        ({ (Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63] with
            u8need := 1, cursor := { x := 3 } } :
          Vt.Vt)
        [0x7F]) := by
    rw [settles]
    exact decoded
  obtain ⟨bytes, emits, -, -, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos
      ({ (Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63] with
          u8need := 1, cursor := { x := 3 } } :
        Vt.Vt)
      (Vt.Vt.init 3 1) (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        ({ (Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63] with
            u8need := 1, cursor := { x := 3 } } :
          Vt.Vt))
      (Render.synced
        ({ (Vt.Vt.init 3 1).feed [0x61, 0x62, 0x63] with
            u8need := 1, cursor := { x := 3 } } :
          Vt.Vt)) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have pos := (live (.ofDecoded door) (.init 3 1) (by decide +kernel) (by decide +kernel)).1.2.2.2.1
  exact absurd pos (by decide +kernel)

theorem replay_restores_rejects_kept_erased :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) =>
                        Replay.start
                          (v.feed
                            [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x5B, 0x32, 0x4A, 0x1B, 0x5B,
                              0x3F, 0x34, 0x37, 0x6C]))
                      v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, -, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos
      ((Vt.Vt.init 1 1).feed
        [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x41, 0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x6C])
      (Vt.Vt.init 1 1) (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        (((Vt.Vt.init 1 1).feed
              [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x41, 0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x6C]).feed
          [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x5B, 0x32, 0x4A, 0x1B, 0x5B, 0x3F, 0x34, 0x37,
            0x6C]))
      (Render.synced
        (((Vt.Vt.init 1 1).feed
              [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x41, 0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x6C]).feed
          [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x5B, 0x32, 0x4A, 0x1B, 0x5B, 0x3F, 0x34, 0x37,
            0x6C])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have ok : ∀ t ∈ [Stream.Token.csi (some 0x3F) [47] 0x68], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have row :=
    ((live (.feed (.init 1 1) _) (.init 1 1) (by decide +kernel) (by decide +kernel)).2
          (by decide +kernel) [.csi (some 0x3F) [47] 0x68] ok).1.2.2.1
      0 (by decide +kernel)
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem replay_restores_rejects_kept_resaved :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) =>
                        Replay.start
                          (v.feed
                            [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x1B, 0x5B, 0x3F, 0x34,
                              0x37, 0x6C]))
                      v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, -, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos
      ((Vt.Vt.init 2 1).feed
        [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x41, 0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x6C])
      (Vt.Vt.init 2 1) (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        (((Vt.Vt.init 2 1).feed
              [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x41, 0x1B, 0x5B, 0x3F, 0x34, 0x37,
                0x6C]).feed
          [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x6C]))
      (Render.synced
        (((Vt.Vt.init 2 1).feed
              [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x41, 0x1B, 0x5B, 0x3F, 0x34, 0x37,
                0x6C]).feed
          [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x1B, 0x5B, 0x3F, 0x34, 0x37,
            0x6C])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have ok : ∀ t ∈ [Stream.Token.csi (some 0x3F) [47] 0x68, .esc 0x38, .text 'B'], t.Ok := by
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> unfold Stream.Token.Ok <;> decide
  have row :=
    ((live (.feed (.init 2 1) _) (.init 2 1) (by decide +kernel) (by decide +kernel)).2
          (by decide +kernel) [.csi (some 0x3F) [47] 0x68, .esc 0x38, .text 'B'] ok).1.2.2.1
      0 (by decide +kernel)
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem replay_restores_rejects_neverWaits :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Ref.neverWaits
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  have stash :
    Vt.Vt.stashedCursor
        ((Vt.Vt.init 6 1).feed
          [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
            0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38]) =
      none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  obtain ⟨bytes, emits, -, -, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos
      ((Vt.Vt.init 6 1).feed
        [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
          0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38])
      (Vt.Vt.init 6 1) fun _ =>
      ⟨fun waits => absurd waits (by decide), fun _ held => nomatch stash.symm.trans held⟩
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        ((Vt.Vt.init 6 1).feed
          [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
            0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38]))
      (Render.synced
        ((Vt.Vt.init 6 1).feed
          [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
            0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have ok : ∀ t ∈ [Stream.Token.text 'x'], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have row :=
    ((live (.feed (.init 6 1) _) (.init 6 1) (by decide +kernel) (by decide +kernel)).2
          (by decide +kernel) [.text 'x'] ok).1.2.2.1
      0 (by decide +kernel)
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem replay_restores_rejects_neverStashed :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Ref.neverStashed v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  intro h
  obtain ⟨bytes, emits, -, -, -, -, -, -, -, live⟩ :=
    h 1 Nat.one_pos
      ((Vt.Vt.init 6 1).feed
        [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
          0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38, 0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34,
          0x39, 0x68])
      (Vt.Vt.init 6 1) fun _ =>
      ⟨fun waits => absurd waits (by decide +kernel), fun _ held => nomatch held⟩
  have streamed :
    Replay.Emits Replay.next 1
      (Replay.start
        ((Vt.Vt.init 6 1).feed
          [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
            0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38, 0x1B, 0x5B, 0x3F, 0x31, 0x30,
            0x34, 0x39, 0x68]))
      (Render.synced
        ((Vt.Vt.init 6 1).feed
          [0x1B, 0x5B, 0x31, 0x3B, 0x35, 0x48, 0xF0, 0x9F, 0x87, 0xAB, 0x1B, 0x37, 0x1B, 0x5B, 0x31,
            0x3B, 0x33, 0x48, 0xF0, 0x9F, 0x87, 0xB7, 0x1B, 0x38, 0x1B, 0x5B, 0x3F, 0x31, 0x30,
            0x34, 0x39, 0x68])) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have ok : ∀ t ∈ [Stream.Token.csi (some 0x3F) [1049] 0x6C, .text 'x'], t.Ok := by
    intro t ht; simp at ht; rcases ht with rfl | rfl <;> unfold Stream.Token.Ok <;> decide
  have row :=
    ((live (.feed (.init 6 1) _) (.init 6 1) (by decide +kernel) (by decide +kernel)).2
          (by decide +kernel) [.csi (some 0x3F) [1049] 0x6C, .text 'x'] ok).1.2.2.1
      0 (by decide +kernel)
  exact absurd (congrArg (fun r : Vt.Row => (r.getD 0 {}).base) row) (by decide +kernel)

theorem replay_restores_rejects_ris_keeps_slots :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.colCount Vt.Vt.getRow
                Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.resize
                      Vt.Vt.quiesce Vt.Vt.Decodable)
                    (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.colCount Vt.Vt.rowCount
                    Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick
                    Vt.Vt.atBoundary Vt.Vt.repeats v w
                    ((Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) w bytes) := by
  intro h
  obtain ⟨bytes, emits, -, -, -, -, -, later, -⟩ :=
    h 1 Nat.one_pos (Vt.Vt.init 1 1) ((Vt.Vt.init 1 1).feed (Vt.Ref.Seq.bytes (.save [7])))
      (rearms_narrow (by decide +kernel))
  have streamed :
    Replay.Emits Replay.next 1 (Replay.start (Vt.Vt.init 1 1))
      (Render.synced (Vt.Vt.init 1 1)) := by
    rw [← Replay.start_faithful]
    exact Replay.emits_remaining 1 Nat.one_pos _
  have same := Replay.Emits.unique emits streamed
  subst same
  have ok : ∀ t ∈ [Stream.Token.esc 0x63], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  exact absurd (later [.esc 0x63] ok) (by decide +kernel)

theorem replay_history (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt)
    (above : keeps (Stream.Csi.read [0x31]) = false)
    (saved : keeps (Stream.Csi.read [0x33]) = false)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w)
    (hcols : w.colCount = v.colCount) (hrows : w.rowCount = v.rowCount)
    (retained : (Render.sbRows v).isEmpty = false) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
        Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
        (w.atBoundary = true →
          (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
            (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
              w.pushes + (Render.sbRows v).size) := by
  obtain ⟨hc, hr, hlive⟩ := Render.syncBegin_keeps w
  refine ⟨Render.synced v, ?_, ?_, Render.Erases.altErases_synced v w hw hcols hrows retained, ?_⟩
  · rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  · rw [Render.keeping_synced v w keeps keep above (.inr saved)]
    have h :=
      Render.restore_sb_reachable v (w.feed Render.syncBegin) (hlive hw) hv (hc.trans hcols)
        (hr.trans hrows) retained
    rw [Render.feed_synced]
    generalize (w.feed Render.syncBegin).feed (Render.restore v) = U at h ⊢
    exact h
  · intro hb
    rw [Render.keeping_synced v w keeps keep above (.inr saved)]
    exact Render.synced_counts v w hw hv hb hcols hrows retained

theorem replay_history_rejects_silence :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (fun _ _ => none) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, history, -⟩ :=
    h 1 Nat.one_pos ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  cases emits with
  | step next => cases next
  | done =>
    rw [Render.sbRows_observed] at history
    exact absurd (congrArg List.length history) (by decide +kernel)

theorem replay_history_rejects_cleared :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.clearingHistory Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, kept, -⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) Vt.vteKeeps
      (fun u => u.feed [0x0A]) (by decide +kernel) (by decide +kernel)
      (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.clearingHistory_refit] at emits
  rw [Replay.refit_stream _ _ Replay.historyCleared_fixed _ 13 Replay.retained_plan
      (by decide +kernel) (by decide +kernel) emits] at kept
  rw [Render.sbRows_observed] at kept
  exact absurd (congrArg List.length kept) (by decide +kernel)

theorem replay_history_rejects_alt :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.erasingOnAlt Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, -, main, -⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.erasingOnAlt_refit] at emits
  rw [Replay.refit_stream _ _ Replay.altErased_fixed _ 13 Replay.retained_plan (by decide +kernel)
      (by decide +kernel) emits] at main
  exact absurd main (by decide +kernel)

theorem replay_history_rejects_erased_twice :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.erasingTwice Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, -, -, counted⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.erasingTwice_refit] at emits
  rw [Replay.refit_stream _ _ Replay.erasedTwice_fixed _ 13 Replay.retained_plan (by decide +kernel)
      (by decide +kernel) emits,
    Render.sbRows_observed] at counted
  exact absurd (counted (by decide +kernel)).1 (by decide +kernel)

theorem replay_history_rejects_unerased :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.unerasing Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, -, -, counted⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.unerasing_refit] at emits
  rw [Replay.refit_stream _ _ Replay.unerased_fixed _ 13 Replay.retained_plan (by decide +kernel)
      (by decide +kernel) emits,
    Render.sbRows_observed] at counted
  exact absurd (counted (by decide +kernel)).1 (by decide +kernel)

theorem replay_history_rejects_doubled :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.doublingHistory Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, -, -, counted⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.doublingHistory_refit] at emits
  rw [Replay.refit_stream _ _ Replay.historyDoubled_fixed _ 13 Replay.retained_plan
      (by decide +kernel) (by decide +kernel) emits,
    Render.sbRows_observed] at counted
  exact absurd (counted (by decide +kernel)).2 (by decide +kernel)

theorem replay_history_rejects_rewritten :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.rewritingHistory Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, -, -, counted⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.rewritingHistory_refit] at emits
  rw [Replay.refit_stream _ _ Replay.historyRewritten_fixed _ 13 Replay.retained_plan
      (by decide +kernel) (by decide +kernel) emits,
    Render.sbRows_observed] at counted
  exact absurd (counted (by decide +kernel)).1 (by decide +kernel)

theorem replay_history_rejects_scrolled :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.scrollingFirst Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  intro h
  obtain ⟨bytes, emits, -, -, counted⟩ :=
    h 4096 (by decide) ((Vt.Vt.init 2 1).feed [0x41, 0x0A]) (Vt.Vt.init 2 1) (fun _ => false) id rfl
      rfl (.feed (.init 2 1) [0x41, 0x0A]) (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by
        rw [Render.sbRows_observed]; rfl)
  rw [Replay.scrollingFirst_refit] at emits
  rw [Replay.refit_stream _ _ Replay.scrolledFirst_fixed _ 13 Replay.retained_plan
      (by decide +kernel) (by decide +kernel) emits,
    Render.sbRows_observed] at counted
  exact absurd (counted (by decide +kernel)).2 (by decide +kernel)

theorem replay_trims (budget : Nat) (positive : 0 < budget) (v : Vt.Vt)
    (retained : (Render.sbRows v).isEmpty = false) (bytes : Render.Bytes)
    (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
        (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
        Render.historyLines Render.rowPaint
          ((Render.sbRows v).toList.zip (Vt.newest (Render.sbRows v).size v.historyEnds)) {} <+:
      bytes := by
  have streamed : Replay.Emits Replay.next budget (Replay.start v) (Render.synced v) := by
    rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  rw [Replay.Emits.unique emits streamed, ← Render.sbLines_eq]
  exact Render.synced_history v retained

theorem replay_trims_rejects_whole :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            (Render.sbRows v).isEmpty = false →
              ∀ (bytes : Render.Bytes),
                Replay.Emits Replay.next budget (Replay.start v) bytes →
                  Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
                      (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
                      Render.historyLines Render.rowPaint
                        ((Render.sbRows v).toList.zip
                          (Vt.newest (Render.sbRows v).size
                            (Vt.Ref.endsAs .hard .soft Vt.Vt.historyEnds v)))
                        {} <+:
                    bytes := by
  intro h
  have kept : (Render.sbRows ((Vt.Vt.init 2 1).feed [0x41, 0x0A])).isEmpty = false := by
    rw [Render.sbRows_observed]; rfl
  have wrong := h 1 Nat.one_pos _ kept _ (Replay.emits_remaining 1 Nat.one_pos _)
  rw [Replay.start_faithful, Render.sbRows_observed] at wrong
  have right := Render.synced_history _ kept
  rw [Render.sbLines_eq, Render.sbRows_observed] at right
  rcases List.prefix_or_prefix_of_prefix wrong right with p | p <;>
    exact absurd p (by decide +kernel)

theorem replay_trims_rejects_trimmed_wraps :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            (Render.sbRows v).isEmpty = false →
              ∀ (bytes : Render.Bytes),
                Replay.Emits Replay.next budget (Replay.start v) bytes →
                  Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
                      (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
                      Render.historyLines Render.rowPaint
                        ((Render.sbRows v).toList.zip
                          (Vt.newest (Render.sbRows v).size
                            (Vt.Ref.endsAs .soft .hard Vt.Vt.historyEnds v)))
                        {} <+:
                    bytes := by
  intro h
  have kept : (Render.sbRows ((Vt.Vt.init 2 1).feed [0x41, 0x20, 0x42])).isEmpty = false := by
    rw [Render.sbRows_wrapped]; rfl
  have wrong := h 1 Nat.one_pos _ kept _ (Replay.emits_remaining 1 Nat.one_pos _)
  rw [Replay.start_faithful, Render.sbRows_wrapped] at wrong
  have right := Render.synced_history _ kept
  rw [Render.sbLines_eq, Render.sbRows_wrapped] at right
  rcases List.prefix_or_prefix_of_prefix wrong right with p | p <;>
    exact absurd p (by decide +kernel)

theorem replay_trims_rejects_trimmed_pads :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            (Render.sbRows v).isEmpty = false →
              ∀ (bytes : Render.Bytes),
                Replay.Emits Replay.next budget (Replay.start v) bytes →
                  Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
                      (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
                      Render.historyLines Render.rowPaint
                        ((Render.sbRows v).toList.zip
                          (Vt.newest (Render.sbRows v).size
                            (Vt.Ref.endsAs .padded .hard Vt.Vt.historyEnds v)))
                        {} <+:
                    bytes := by
  intro h
  have kept : (Render.sbRows ((Vt.Vt.init 2 1).feed [0x41, 0xE4, 0xB8, 0xAD])).isEmpty = false := by
    rw [Render.sbRows_padded]; rfl
  have wrong := h 1 Nat.one_pos _ kept _ (Replay.emits_remaining 1 Nat.one_pos _)
  rw [Replay.start_faithful, Render.sbRows_padded] at wrong
  have right := Render.synced_history _ kept
  rw [Render.sbLines_eq, Render.sbRows_padded] at right
  rcases List.prefix_or_prefix_of_prefix wrong right with p | p <;>
    exact absurd p (by decide +kernel)

theorem replay_keeps (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt)
    (above : keeps (Stream.Csi.read [0x31]) = false)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w)
    (between : w.atBoundary = true) (hcols : w.colCount = v.colCount)
    (hrows : w.rowCount = v.rowCount) (empty : (Render.sbRows v).isEmpty = true) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = w.scrollback ∧
        (w.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback = [] := by
  have erased := Vt.Conform.feed_eraseSaved between
  refine ⟨Render.synced v, ?_, ?_, ?_⟩
  · rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  · rw [Render.keeping_synced v w keeps keep above (.inl empty), Vt.scrollback_eq, Vt.scrollback_eq]
    exact (Render.synced_sb_keeps v w hw hv between hcols hrows empty).toList
  · have kept :=
      Render.synced_sb_keeps v (w.feed Vt.Ref.eraseSaved) (.feed hw _) hv
        (by
          rw [erased]; exact between)
        (by
          rw [erased]; exact hcols)
        (by
          rw [erased]; exact hrows)
        empty
    rw [Vt.feed_append, Vt.scrollback_eq, kept.toList, erased]
    rfl

theorem replay_keeps_rejects_whole :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.atBoundary = true →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = true →
              ∃ bytes,
                Replay.Emits (Replay.erasingWhole Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = w.scrollback ∧
                  (w.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback = [] := by
  intro h
  obtain ⟨bytes, emits, kept, -⟩ :=
    h 4096 (by decide) (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) Vt.vteKeeps (fun u => u.feed [0x0A])
      (by decide +kernel) (.init 1 1) (.init 1 1) (by decide +kernel) rfl rfl (by decide +kernel)
  rw [Replay.erasingWhole_refit] at emits
  rw [Replay.refit_stream _ _ Replay.wholeErased_fixed _ 13 Replay.init_plan (by decide +kernel)
      (by decide +kernel) emits] at kept
  exact absurd (congrArg List.length kept) (by decide +kernel)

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

theorem replay_leads (budget : Nat) (positive : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes)
    (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  have streamed : Replay.Emits Replay.next budget (Replay.start v) (Render.synced v) := by
    rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  rw [Replay.Emits.unique emits streamed, Render.synced, Render.restore_lead v]
  exact
    ((List.prefix_append_right_inj Render.syncBegin).mpr (List.prefix_append _ _)).trans
      (List.prefix_append _ _)

theorem replay_leads_rejects_without_st :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .stringEnd) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadWithout .stringEnd) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  rcases
      List.prefix_or_prefix_of_prefix (h 4096 (by decide) _ bytes emits)
        (Replay.Emits.firstChunks_prefix 3 emits) with
      lead | lead <;>
    exact absurd lead (by decide +kernel)

theorem replay_leads_rejects_without_margins :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .margins) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadWithout .margins) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  rcases
      List.prefix_or_prefix_of_prefix (h 4096 (by decide) _ bytes emits)
        (Replay.Emits.firstChunks_prefix 3 emits) with
      lead | lead <;>
    exact absurd lead (by decide +kernel)

theorem replay_leads_rejects_without_main_screen :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .mainScreen) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadWithout .mainScreen) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  rcases
      List.prefix_or_prefix_of_prefix (h 4096 (by decide) _ bytes emits)
        (Replay.Emits.firstChunks_prefix 3 emits) with
      lead | lead <;>
    exact absurd lead (by decide +kernel)

theorem replay_leads_rejects_without_unlink :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .link) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadWithout .link) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  rcases
      List.prefix_or_prefix_of_prefix (h 4096 (by decide) _ bytes emits)
        (Replay.Emits.firstChunks_prefix 3 emits) with
      lead | lead <;>
    exact absurd lead (by decide +kernel)

theorem replay_leads_rejects_link_first :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadMoved .link .mainScreen) Replay.next)
                  budget (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadMoved .link .mainScreen) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  rcases
      List.prefix_or_prefix_of_prefix (h 4096 (by decide) _ bytes emits)
        (Replay.Emits.firstChunks_prefix 3 emits) with
      lead | lead <;>
    exact absurd lead (by decide +kernel)

theorem replay_keys (budget : Nat) (positive : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes)
    (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Keys.QuietsOn (Vt.stick v).alt bytes := by
  have streamed : Replay.Emits Replay.next budget (Replay.start v) (Render.synced v) := by
    rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  rw [Replay.Emits.unique emits streamed]
  exact Keys.synced_quiets v

theorem replay_keys_rejects_without_reset :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .keysReset) Replay.next) budget
                  (Replay.start v) bytes →
                Keys.QuietsOn (Vt.stick v).alt bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadWithout .keysReset) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  have quiet := (h 4096 (by decide) _ bytes emits Keys.modified).2
  rw [Replay.releading_refit] at emits
  rw [Replay.refit_stream _ _ (Replay.relead_fixed _) _ 13 Replay.init_plan (by decide +kernel)
      (by decide +kernel) emits] at quiet
  exact absurd quiet (by decide +kernel)

theorem replay_keys_rejects_without_pop :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .keysPop) Replay.next) budget
                  (Replay.start v) bytes →
                Keys.QuietsOn (Vt.stick v).alt bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_releading (Render.leadWithout .keysPop) 4096 (by decide)
      (Replay.start (Vt.Vt.init 1 1))
  have quiet := (h 4096 (by decide) _ bytes emits Keys.pushedMain).2
  rw [Replay.releading_refit] at emits
  rw [Replay.refit_stream _ _ (Replay.relead_fixed _) _ 13 Replay.init_plan (by decide +kernel)
      (by decide +kernel) emits] at quiet
  exact absurd quiet (by decide +kernel)

theorem replay_keys_rejects_unpopped :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.unpopping Replay.next) budget (Replay.start v) bytes →
                Keys.QuietsOn (Vt.stick v).alt bytes := by
  intro h
  obtain ⟨bytes, emits⟩ :=
    Replay.emits_refit Render.unpopped 4096 (by decide) (Replay.start Replay.altCell)
  rw [← Replay.unpopping_refit] at emits
  have quiet := (h 4096 (by decide) _ bytes emits Keys.pushedAlt).2
  rw [Replay.unpopping_refit] at emits
  rw [Replay.refit_stream _ _ Replay.unpopped_fixed _ 13 Replay.altCell_plan (by decide +kernel)
      (by decide +kernel) emits] at quiet
  exact absurd quiet (by decide +kernel)

theorem replay_marks_joined (budget : Nat) (positive : 0 < budget) (v : Vt.Vt)
    (bytes : Render.Bytes) (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Render.MarksJoined bytes := by
  have streamed : Replay.Emits Replay.next budget (Replay.start v) (Render.synced v) := by
    rw [← Replay.start_faithful v]
    exact Replay.emits_remaining budget positive (Replay.start v)
  rw [Replay.Emits.unique emits streamed]
  exact Render.marksJoined_synced v

theorem replay_marks_joined_rejects_cha :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.chaPaired Replay.next) budget (Replay.start v) bytes →
                Render.MarksJoined bytes := by
  intro h
  obtain ⟨bytes, emits⟩ := Replay.emits_chaPaired 4096 (by decide) (Replay.start Replay.wideMarked)
  exact
    Render.not_marksJoined_of_prefix (Replay.Emits.firstChunks_prefix 10 emits)
      Replay.wideMarked_encoded Replay.wideMarked_refused (h 4096 (by decide) _ bytes emits)

theorem rows_marks_joined (row : Vt.Row) (pen : Vt.Pen) :
    Render.MarksJoined (Render.rowAnsi row pen).1 := Render.marksJoined_rowAnsi row pen

theorem rows_marks_joined_rejects_cha :
    ¬∀ (row : Vt.Row) (pen : Vt.Pen),
        Render.MarksJoined (Render.chaPair Render.rowAnsi row pen).1 := by
  intro h
  exact
    absurd
      (h #[{ base := '\u6F22', width := 2, marks := ['\u0301'] }, { base := ' ', width := 0 }, {}]
        {})
      (by decide +kernel)

theorem history_kept (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    (∀ bytes : List UInt8,
        v.atBoundary = true →
          Vt.mayErase bytes = false →
          ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
      (∀ cols rows : Nat,
        Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
          Vt.Vt.scrollback Vt.stick v (v.resize cols rows)) ∧
      ∀ (c : Char) (cols rows : Nat),
        Render.Printable c →
          Vt.Ref.width c = 1 →
          v.atBoundary = true →
          ((v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c))).resize
                cols rows).cursorPos.1 =
            if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  have good := Vt.good_of_liveReachable hv
  have shaped := Vt.renderable_of_liveReachable hv
  have laid := (Vt.historyLaid_of_liveReachable hv).laid
  exact
    ⟨fun bytes hb he => Vt.history_feed good hb bytes he, fun cols rows =>
      Vt.resized_resize good shaped laid cols rows, fun c cols rows hc hw hb =>
      Vt.resize_margin good hb c cols rows hc hw⟩

theorem history_kept_rejects_lost :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added,
                  ((fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) v bytes).scrollback =
                    Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v (v.resize cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (((fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) v
                          (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++
                            Vt.Ref.Seq.bytes (.print c))).resize
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  intro h
  exact
    absurd
      ((h (Vt.Vt.init 1 1) (.init 1 1)).2.2 'A' 2 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
      (by decide +kernel)

theorem history_kept_rejects_resize_erases :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize v cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  intro h
  have kept := (h ((Vt.Vt.init 1 1).feed [0x0A]) (.feed (.init 1 1) [0x0A])).2.1 1 1
  dsimp only [Vt.Resized] at kept
  exact absurd (kept.2.2.2.1 (by decide +kernel)) (by decide +kernel)

theorem history_kept_rejects_bottom_kept :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed
            (Vt.bottomKept Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v
                (Vt.bottomKept Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos v cols
                  rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.bottomKept Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  intro h
  have kept := (h ((Vt.Vt.init 1 2).feed [0x41]) (.feed (.init 1 2) [0x41])).2.1 1 1
  dsimp only [Vt.Resized] at kept
  exact absurd (kept.2.2.2.1 (by decide +kernel)) (by decide +kernel)

theorem history_kept_rejects_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed
            (Vt.padded Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback)
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v
                (Vt.padded Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback v
                  cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.padded Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  intro h
  have kept := (h ((Vt.Vt.init 1 1).feed [0x41, 0x0A]) (.feed (.init 1 1) [0x41, 0x0A])).2.1 1 2
  dsimp only [Vt.Resized] at kept
  exact absurd kept.1 (by decide +kernel)

theorem history_kept_rejects_wrap_dropped :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (Vt.wrapDropped Vt.Vt.feed Vt.Vt.resize Vt.Vt.cursorPos)
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v
                (Vt.wrapDropped Vt.Vt.feed Vt.Vt.resize Vt.Vt.cursorPos v cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.wrapDropped Vt.Vt.feed Vt.Vt.resize Vt.Vt.cursorPos
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  intro h
  exact
    absurd
      ((h (Vt.Vt.init 2 1) (.init 2 1)).2.2 'A' 3 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
      (by decide +kernel)

theorem history_counted (v w : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w) :
    Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases v w ∧
      Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback Vt.stick
        Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.pushes
        Vt.Vt.takes Vt.Vt.erases v :=
  ⟨Vt.counted_of_moved (Vt.moved_steps hv hw).2, Vt.recounted hv⟩

theorem history_counted_rejects_pushless :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback (fun (_ : Vt.Vt) => 0) Vt.Vt.takes Vt.Vt.erases v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              (fun (_ : Vt.Vt) => 0) Vt.Vt.takes Vt.Vt.erases v := by
  intro h
  obtain ⟨added, hl, hs⟩ :=
    (h (Vt.Vt.init 1 1) ((Vt.Vt.init 1 1).feed [0x0A]) (.init 1 1) (.feed .refl [0x0A])).1.2.2.2.1
  have hle := hs.length_le
  rw [List.length_append, hl] at hle
  exact absurd hle (by decide +kernel)

theorem history_counted_rejects_takeless :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes (fun (_ : Vt.Vt) => 0) Vt.Vt.erases v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              Vt.Vt.pushes (fun (_ : Vt.Vt) => 0) Vt.Vt.erases v := by
  intro h
  have hg :=
    ((h ((Vt.Vt.init 1 1).feed [0x0A]) ((Vt.Vt.init 1 1).feed [0x0A]) (.feed (.init 1 1) [0x0A])
              .refl).2.2.2.1
          1 2).2.2.1
      (by decide +kernel)
  exact absurd hg.1 (by decide +kernel)

theorem history_counted_rejects_eraseless :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes Vt.Vt.takes (fun (_ : Vt.Vt) => 0) v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              Vt.Vt.pushes Vt.Vt.takes (fun (_ : Vt.Vt) => 0) v := by
  intro h
  exact
    absurd ((h (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) (.init 1 1) .refl).2.2.1 (by decide +kernel)).2.2.1
      (by decide +kernel)

theorem history_counted_rejects_reset :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback
              (fun (v : Vt.Vt) => if v.scrollback.isEmpty then 0 else v.pushes) Vt.Vt.takes
              Vt.Vt.erases v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              (fun (v : Vt.Vt) => if v.scrollback.isEmpty then 0 else v.pushes) Vt.Vt.takes
              Vt.Vt.erases v := by
  intro h
  exact
    absurd
      ((h ((Vt.Vt.init 1 1).feed [0x0A]) ((Vt.Vt.init 1 1).feed [0x0A]) (.feed (.init 1 1) [0x0A])
              .refl).2.2.1
          (by decide +kernel)).2.2.2.1
      (by decide +kernel)

theorem history_counted_rejects_erase_per_push :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes Vt.Vt.takes
              (fun (v : Vt.Vt) => v.erases + v.pushes) v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              Vt.Vt.pushes Vt.Vt.takes (fun (v : Vt.Vt) => v.erases + v.pushes) v := by
  intro h
  exact
    absurd
      (((h (Vt.Vt.init 1 1) (Vt.Vt.init 1 1) (.init 1 1) .refl).2.2.1 (by decide +kernel)).1 [0x0A]
          (by decide +kernel)).1
      (by decide +kernel)

theorem resize_ends (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (cols rows : Nat) :
    Vt.ResizedEnds Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.rowEnd
      Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick v (v.resize cols rows) :=
  Vt.resizedEnds_resize (Vt.good_of_liveReachable hv) (Vt.renderable_of_liveReachable hv) cols rows

theorem resize_ends_rejects_newest_kept :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          ∀ (cols rows : Nat),
            Vt.ResizedEnds Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
              Vt.Vt.rowEnd Vt.Vt.scrollback
              (Vt.Ref.newestKept Vt.Vt.colCount Vt.Vt.scrollback Vt.Vt.historyEnds) Vt.stick v
              (v.resize cols rows) := by
  intro h
  have ends := h ((Vt.Vt.init 2 1).feed [0x0A]) (.feed (.init 2 1) [0x0A]) 3 1
  dsimp only [Vt.ResizedEnds] at ends
  exact absurd (ends.2.1 (by decide +kernel)) (by decide +kernel)

theorem resize_ends_rejects_all_hardened :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          ∀ (cols rows : Nat),
            Vt.ResizedEnds Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
              Vt.Vt.rowEnd Vt.Vt.scrollback
              (Vt.Ref.hardenedAtWidth Vt.Vt.colCount Vt.Vt.scrollback Vt.Vt.historyEnds) Vt.stick v
              (v.resize cols rows) := by
  intro h
  have ends :=
    h ((Vt.Vt.init 2 2).feed [0x61, 0x62, 0x63, 0x0A, 0x0A])
      (.feed (.init 2 2) [0x61, 0x62, 0x63, 0x0A, 0x0A]) 3 2
  dsimp only [Vt.ResizedEnds] at ends
  exact absurd (ends.2.1 (by decide +kernel)) (by decide +kernel)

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
      fun cols rows => Vt.resize_dims v cols rows, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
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
  exact
    absurd (h ((Vt.Vt.init 1 1).feed [0x0A]) (.feed (.init 1 1) [0x0A])).2.2.2.2.2.2.2.1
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
  exact absurd ((h (Vt.Vt.init 1 1) (.init 1 1)).2.2.2.2.2.2.2.2.2 80 24).1 (by decide +kernel)

theorem live_mouse (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.Ref.Tracking v.getModes.mouse ∧
      Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse :=
  have good := Vt.good_of_liveReachable hv
  ⟨good.mouseOk, good.x10Ok, good.slotOk⟩

private theorem fields_eq (a b : Vt.Vt) (hcols : a.cols = b.cols) (hrows : a.rows = b.rows)
    (hgrid : a.grid = b.grid) (hcursor : a.cursor = b.cursor) (hpen : a.pen = b.pen)
    (hmodes : a.modes = b.modes) (htop : a.top = b.top) (hbot : a.bot = b.bot)
    (htabs : a.tabs = b.tabs) (hdata : a.sb.data = b.sb.data) (hstart : a.sb.start = b.sb.start)
    (hsbEnds : a.sb.ends = b.sb.ends) (haltGrid : a.altGrid = b.altGrid)
    (hsaved : a.saved = b.saved) (htitle : a.title = b.title) (hg0 : a.g0Line = b.g0Line)
    (hg1 : a.g1Line = b.g1Line) (hshift : a.shiftOut = b.shiftOut) (hp : a.pstate = b.pstate)
    (hneed : a.u8need = b.u8need) (hacc : a.u8acc = b.u8acc) (hbell : a.bell = b.bell)
    (hlast : a.last = b.last) (hslots : a.slots = b.slots) (hkept : a.altKept = b.altKept)
    (haltSaved : a.altSaved = b.altSaved) (hends : a.ends = b.ends)
    (hstash : a.stashEnds = b.stashEnds) (hkeptEnds : a.keptEnds = b.keptEnds)
    (hpushed : a.pushed = b.pushed) (htaken : a.taken = b.taken) (herased : a.erased = b.erased) :
    a = b := by
  obtain
    ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _⟩ :=
    a
  obtain
    ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _⟩ :=
    b
  dsimp only at *
  subst_vars
  rfl

private theorem init_decodable : Vt.Vt.Decodable (Vt.Vt.init 1 1) := by
  have reached : Vt.LiveReachableVt (Vt.Vt.init 1 1) := .init 1 1
  have decoded := Vt.quiesce_decodable reached
  rwa [Render.quiesce_of_atBoundary (Vt.u8Ok_of_liveReachable reached) (by decide +kernel)] at
    decoded

theorem live_mouse_rejects_any_protocol :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) => Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.set (.mouse 1000) false).bytes))
            v →
          Vt.Ref.Tracking v.getModes.mouse ∧
            Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  intro h
  have reset :
    Vt.Vt.feed ({ Vt.Vt.init 1 1 with modes := { mouse := 5 } } : Vt.Vt)
        (Vt.Ref.Seq.set (.mouse 1000) false).bytes =
      Vt.Vt.init 1 1 :=
    fields_eq _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have door :
    Vt.Vt.Decodable
      (Vt.Vt.feed ({ Vt.Vt.init 1 1 with modes := { mouse := 5 } } : Vt.Vt)
        (Vt.Ref.Seq.set (.mouse 1000) false).bytes) := by
    rw [reset]
    exact init_decodable
  exact
    absurd (h _ (.ofDecoded door)).1
      (by
        unfold Vt.Ref.Tracking; decide +kernel)

theorem live_mouse_rejects_any_x10_slot :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) => Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.save [9]).bytes)) v →
          Vt.Ref.Tracking v.getModes.mouse ∧
            Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  intro h
  have saved :
    Vt.Vt.feed ({ Vt.Vt.init 1 1 with slots := { x10 := 5 } } : Vt.Vt) (Vt.Ref.Seq.save [9]).bytes =
      Vt.Vt.init 1 1 :=
    fields_eq _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have door :
    Vt.Vt.Decodable
      (Vt.Vt.feed ({ Vt.Vt.init 1 1 with slots := { x10 := 5 } } : Vt.Vt)
        (Vt.Ref.Seq.save [9]).bytes) := by
    rw [saved]
    exact init_decodable
  exact
    absurd (h _ (.ofDecoded door)).2.1
      (by
        unfold Vt.Ref.Tracking; decide +kernel)

theorem live_mouse_rejects_any_mouse_slot :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) => Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.save [1000]).bytes)) v →
          Vt.Ref.Tracking v.getModes.mouse ∧
            Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  intro h
  have saved :
    Vt.Vt.feed ({ Vt.Vt.init 1 1 with slots := { mouse := 5 } } : Vt.Vt)
        (Vt.Ref.Seq.save [1000]).bytes =
      Vt.Vt.init 1 1 :=
    fields_eq _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have door :
    Vt.Vt.Decodable
      (Vt.Vt.feed ({ Vt.Vt.init 1 1 with slots := { mouse := 5 } } : Vt.Vt)
        (Vt.Ref.Seq.save [1000]).bytes) := by
    rw [saved]
    exact init_decodable
  exact
    absurd (h _ (.ofDecoded door)).2.2
      (by
        unfold Vt.Ref.Tracking; decide +kernel)

theorem live_title (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.Ref.Titled v.windowTitle := (Vt.good_of_liveReachable hv).titleOk

theorem live_title_rejects_any_length :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) =>
              (∀ c ∈ w.windowTitle.toList, Vt.Ref.titleStop c = false) ∧
                Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.title false "").bytes))
            v →
          Vt.Ref.Titled v.windowTitle := by
  intro h
  have retitled :
    Vt.Vt.feed ({ Vt.Vt.init 1 1 with title := String.ofList (List.replicate 2047 'a') } : Vt.Vt)
        (Vt.Ref.Seq.title false "").bytes =
      Vt.Vt.init 1 1 :=
    fields_eq _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have clean :
    ∀ c ∈ (String.ofList (List.replicate 2047 'a')).toList, Vt.Ref.titleStop c = false := by
    intro c hc
    rw [String.toList_ofList] at hc
    rw [(List.mem_replicate.mp hc).2]
    rfl
  have long : ¬(String.ofList (List.replicate 2047 'a')).utf8ByteSize ≤ Vt.Ref.titleCap := by
    rw [Cut.utf8ByteSize_ofList, List.map_replicate, List.sum_replicate_nat]
    decide
  have door :
    Vt.Vt.Decodable
      (Vt.Vt.feed ({ Vt.Vt.init 1 1 with title := String.ofList (List.replicate 2047 'a') } : Vt.Vt)
        (Vt.Ref.Seq.title false "").bytes) := by
    rw [retitled]
    exact init_decodable
  exact
    long
      (h ({ Vt.Vt.init 1 1 with title := String.ofList (List.replicate 2047 'a') } : Vt.Vt)
          (.ofDecoded ⟨clean, door⟩)).1

theorem live_title_rejects_any_control :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) =>
              w.windowTitle.utf8ByteSize ≤ Vt.Ref.titleCap ∧
                Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.title false "").bytes))
            v →
          Vt.Ref.Titled v.windowTitle := by
  intro h
  have retitled :
    Vt.Vt.feed ({ Vt.Vt.init 1 1 with title := String.singleton '\x18' } : Vt.Vt)
        (Vt.Ref.Seq.title false "").bytes =
      Vt.Vt.init 1 1 :=
    fields_eq _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have short : (String.singleton '\x18').utf8ByteSize ≤ Vt.Ref.titleCap := by decide +kernel
  have door :
    Vt.Vt.Decodable
      (Vt.Vt.feed ({ Vt.Vt.init 1 1 with title := String.singleton '\x18' } : Vt.Vt)
        (Vt.Ref.Seq.title false "").bytes) := by
    rw [retitled]
    exact init_decodable
  have cancels :=
    (h ({ Vt.Vt.init 1 1 with title := String.singleton '\x18' } : Vt.Vt)
          (.ofDecoded ⟨short, door⟩)).2
      '\x18'
      (by
        show '\x18' ∈ (String.singleton '\x18').toList
        rw [String.toList_singleton]
        exact List.mem_singleton_self _)
  exact absurd cancels (by decide)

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
  exact
    absurd
      (congrArg (fun (w : Vt.Vt) => (w.feed [0x1B, 0x38]).cursorPos)
        (h ((Vt.Vt.init 2 1).feed [0x41]) [0x1B] (.feed (.init 2 1) [0x41]) (by decide +kernel)
          (.inl ⟨[], rfl, by simp⟩)))
      (by decide +kernel)

theorem fit_keeps (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    v.fit = v := Vt.fit_of_liveReachable hv

theorem fit_keeps_rejects_resets :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.resets Vt.Vt.feed v = v := by
  intro h
  exact
    absurd (congrArg Vt.Vt.cursorPos (h ((Vt.Vt.init 2 1).feed [0x41]) (.feed (.init 2 1) [0x41])))
      (by decide +kernel)

theorem fit_relays (v : Vt.Vt) :
    Vt.Relayed Vt.sbCap Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd
        Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds
        Vt.stick Vt.Vt.getModes Vt.Vt.atBoundary v ∧
      v.fit.getPen = v.getPen ∧
      v.fit.getModes = v.getModes ∧
      v.fit.getSlots = v.getSlots ∧
      v.fit.windowTitle = v.windowTitle ∧
      v.fit.repeats = v.repeats ∧ v.fit.atBoundary = v.atBoundary := Vt.Relays.fit_relayed v

theorem fit_relays_rejects_unfitted :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed Vt.Ref.unfitted Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
            Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.unfitted v).getPen = v.getPen ∧
          (Vt.Ref.unfitted v).getModes = v.getModes ∧
          (Vt.Ref.unfitted v).getSlots = v.getSlots ∧
          (Vt.Ref.unfitted v).windowTitle = v.windowTitle ∧
          (Vt.Ref.unfitted v).repeats = v.repeats ∧
          (Vt.Ref.unfitted v).atBoundary = v.atBoundary := by
  intro h
  exact Vt.Relays.not_fitShows_unfitted (h _).1.1

theorem fit_relays_rejects_resets :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.colCount Vt.Vt.rowCount
            Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.cursorWaits
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.resets Vt.Vt.feed v).getPen = v.getPen ∧
          (Vt.Ref.resets Vt.Vt.feed v).getModes = v.getModes ∧
          (Vt.Ref.resets Vt.Vt.feed v).getSlots = v.getSlots ∧
          (Vt.Ref.resets Vt.Vt.feed v).windowTitle = v.windowTitle ∧
          (Vt.Ref.resets Vt.Vt.feed v).repeats = v.repeats ∧
          (Vt.Ref.resets Vt.Vt.feed v).atBoundary = v.atBoundary := by
  intro h
  obtain ⟨⟨⟨-, -, -, hrow, -⟩, -⟩, -⟩ := h ((Vt.Vt.init 2 1).feed [0x41])
  exact absurd (hrow 0 (by decide +kernel)) (by decide +kernel)

theorem fit_relays_rejects_altKept :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed (Vt.Ref.altKept Vt.Vt.fit Vt.stick) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).getPen = v.getPen ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).getModes = v.getModes ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).getSlots = v.getSlots ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).windowTitle = v.windowTitle ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).repeats = v.repeats ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).atBoundary = v.atBoundary := by
  intro h
  obtain ⟨⟨⟨-, -, -, hrow, -⟩, -⟩, -⟩ :=
    h
      { Vt.Vt.init 2 1 with
        grid := #[#[{ width := 0 }, {}]], altGrid := some (#[Vt.blankRow 2 {}], {}) }
  exact absurd (hrow 0 (by decide +kernel)) (by decide +kernel)

theorem fit_relays_rejects_cramped :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).getPen =
            v.getPen ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).getModes =
            v.getModes ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).getSlots =
            v.getSlots ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).repeats =
            v.repeats ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).atBoundary =
            v.atBoundary := by
  intro h
  have hk :
    Vt.Vt.fit
        (Vt.Vt.resize ((Vt.Vt.init 2 2).feed [0x61, 0x62, 0x63])
          (2 * Vt.Vt.colCount ((Vt.Vt.init 2 2).feed [0x61, 0x62, 0x63]))
          (Vt.Vt.rowCount ((Vt.Vt.init 2 2).feed [0x61, 0x62, 0x63]))) =
      _ :=
    fit_keeps _ (.resize (.feed (.init 2 2) _) _ _)
  obtain ⟨⟨⟨-, -, -, hrow, -⟩, -⟩, -⟩ := h ((Vt.Vt.init 2 2).feed [0x61, 0x62, 0x63])
  unfold Vt.Ref.cramped at hrow
  rw [hk] at hrow
  exact absurd (congrArg Prod.snd (hrow 0 (by decide +kernel))) (by decide +kernel)

theorem fit_relays_rejects_unpends :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
              Vt.Vt.atBoundary)
            Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick
            Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).getPen =
            v.getPen ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).getModes =
            v.getModes ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).getSlots =
            v.getSlots ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).repeats =
            v.repeats ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).atBoundary =
            v.atBoundary := by
  intro h
  rw [Vt.Relays.fit_list] at h
  obtain ⟨⟨-, -, -, h4⟩, -⟩ := h ((Vt.Vt.init 2 1).feed [0x61, 0x62, 0x1B, 0x37])
  obtain ⟨h4a, -, -, -⟩ := h4 (by decide +kernel)
  exact absurd (h4a (by decide +kernel)).2 (by decide +kernel)

theorem fit_relays_rejects_keepsPending :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats
              Vt.Vt.atBoundary)
            Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick
            Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).getPen =
            v.getPen ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).getModes =
            v.getModes ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).getSlots =
            v.getSlots ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).repeats =
            v.repeats ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).atBoundary =
            v.atBoundary := by
  intro h
  rw [Vt.Relays.fit_list] at h
  obtain ⟨⟨-, -, -, h4⟩, -⟩ :=
    h
      { Vt.Vt.init 2 1 with
        grid := #[#[{ width := 0 }, { base := 'a' }]],
        cursor := { x := 1, pending := true, armed := true } }
  obtain ⟨h4a, -, -, -⟩ := h4 (by decide +kernel)
  exact absurd (h4a (by decide +kernel)).1 (by decide +kernel)

theorem fit_relays_rejects_resaves :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).getPen = v.getPen ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).getModes = v.getModes ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).getSlots = v.getSlots ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).windowTitle = v.windowTitle ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).repeats = v.repeats ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).atBoundary = v.atBoundary := by
  intro h
  rw [Vt.Relays.fit_list] at h
  obtain ⟨⟨-, -, -, h4⟩, -⟩ := h ((Vt.Vt.init 2 1).feed [0x41])
  obtain ⟨-, -, h4c, -⟩ := h4 (by decide +kernel)
  exact absurd (h4c false (by decide +kernel)).1 (by decide +kernel)

theorem fit_relays_rejects_untabs :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).getPen = v.getPen ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).getModes =
            v.getModes ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).getSlots =
            v.getSlots ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).repeats =
            v.repeats ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).atBoundary =
            v.atBoundary := by
  intro h
  rw [Vt.Relays.fit_list] at h
  obtain ⟨⟨-, -, -, h4⟩, -⟩ := h (Vt.Vt.init 10 1)
  obtain ⟨-, -, -, h4d⟩ := h4 (by decide +kernel)
  exact absurd (h4d 0) (by decide +kernel)

theorem cursorWaits_print (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (wide : 2 ≤ v.colCount) :
    v.cursorWaits = Vt.Ref.pends Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getRow v :=
  Vt.Pends.cursorWaits_pends v hv between wide

theorem cursorWaits_print_rejects_neverWaits :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          2 ≤ v.colCount →
          Vt.Ref.neverWaits v =
            Vt.Ref.pends Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getRow v := by
  intro h
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x61, 0x62]) (.feed (.init 2 2) _) (by decide +kernel)
        (by decide +kernel))
      (by decide +kernel)

theorem cursorWaits_last (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (waits : v.cursorWaits = true) : v.cursorPos.1 + 1 = v.colCount :=
  (Vt.good_of_liveReachable hv).pendX ((Vt.good_of_liveReachable hv).armHeld waits)

theorem cursorWaits_last_rejects_alwaysWaits :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.alwaysWaits v = true → v.cursorPos.1 + 1 = v.colCount := by
  intro h
  exact absurd (h (Vt.Vt.init 2 2) (.init 2 2) rfl) (by decide +kernel)

theorem cursorHolds_saved (v : Vt.Vt) (between : v.atBoundary = true) :
    v.cursorHolds = (v.feed (Vt.Ref.Seq.bytes .decsc)).savedCursor.pending := by
  rw [show Vt.Ref.Seq.bytes .decsc = [0x1B, 0x37] from rfl, Vt.Reads.decsc_feed between]
  rfl

theorem cursorHolds_saved_rejects_neverWaits :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Ref.neverWaits v = (v.feed (Vt.Ref.Seq.bytes .decsc)).savedCursor.pending := by
  intro h
  exact absurd (h ((Vt.Vt.init 1 1).feed [0x41]) (by decide +kernel)) (by decide +kernel)

theorem cursorHolds_saved_rejects_alwaysWaits :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Ref.alwaysWaits v = (v.feed (Vt.Ref.Seq.bytes .decsc)).savedCursor.pending := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) (by decide +kernel)) (by decide +kernel)

theorem cursorHolds_last (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (holds : v.cursorHolds = true) : v.cursorPos.1 + 1 = v.colCount :=
  (Vt.good_of_liveReachable hv).pendX holds

theorem cursorHolds_last_rejects_alwaysWaits :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.alwaysWaits v = true → v.cursorPos.1 + 1 = v.colCount := by
  intro h
  exact absurd (h (Vt.Vt.init 2 2) (.init 2 2) rfl) (by decide +kernel)

end Terminal
