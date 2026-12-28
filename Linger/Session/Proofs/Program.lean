module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Build
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Ending
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Frames
import all Linger.Session.Proofs.Outside
import Linger.Session.Proofs.Machine
import all Input.CoreCode.Encode
import all Input.CoreSpec
import all Terminal.CoreCode.Mediation
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Whole
import Terminal.Proofs.Vt.State
import all Terminal.Proofs.Render.History
import Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Lockstep
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
import Linger.Session.Proofs.Status

/-! # The screen is the program's output, the program hears exactly what it is owed, and clients
see the screen

Every event leaves the screen and the terminal's scanner as `Mediated.after` gives them: a chunk
of the program's output feeds both, an ending returns the scanner to ground, and any other event
resizes the screen at each size it asks the pty, in order (`screen_is_output_holds`). At every
state a daemon runs, each event writes the program's terminal exactly what `Hears.owed` gives: the
focus reports the program asked for and the answers to its queries
(`program_hears_exactly_holds`). A connection's `info` answer carries the session's record whole,
in frames, or refuses alone (`info_whole_holds`).
At every state a daemon runs, each event asks the pty's resizes and the repaints `Repaint.owed`
gives, in order; an attach of a connection not yet attached asks nothing before its repaint but
the pty's resize, the restarts it owes, the focus-in report and the size the repaint shows; a chunk
of output asks only writes to the program's terminal and output frames; every event but a message
and bytes a framer cannot read sends the attached connections the bytes it releases, in frames
that fit; a message's output frames go to its own connection; and a resize from an attached
connection asks only the pty's resize and the restarts it owes (`clients_see_screen_holds`).

**Friend module**, as `Linger.Session.Proofs.Session` is: these statements read the session's
private handlers and its records. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-! ## The screen -/

/-- A terminal resized to clamped dimensions is the terminal resized as asked: a resize clamps
what it is asked. -/
theorem resize_clampDim (v : Vt.Vt) (cols rows : Nat) :
    v.resize (Vt.clampDim cols) (Vt.clampDim rows) = v.resize cols rows := by
  have idem : ∀ n, Vt.clampDim (Vt.clampDim n) = Vt.clampDim n := fun n => by
    simp only [Vt.clampDim]
    omega
  simp only [Vt.Vt.resize, idem]

/-- The terminal resized at each size, in order. -/
abbrev resizedAt (v : Vt.Vt) (sizes : List (Nat × Nat)) : Vt.Vt :=
  sizes.foldl (fun v size => v.resize size.1 size.2) v

/-- **A resize leaves the terminal resized at the size it asks the pty**, if it asks one, and
the scanner as it was. -/
theorem resize_mediated (r : State) (cols rows : UInt32) :
    (resize r cols rows).1.vt = resizedAt r.vt ((resize r cols rows).2.filterMap Effect.ptySize) ∧
      (resize r cols rows).1.scan = r.scan := by
  by_cases same :
    ((r.vt.colCount == cols.toNat && r.vt.rowCount == rows.toNat) ||
        (r.vt.colCount == Vt.clampDim cols.toNat && r.vt.rowCount == Vt.clampDim rows.toNat)) =
      true
  · have kept : resize r cols rows = (r, []) := ite_eq_left same
    rw [kept]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hdc, hdr⟩ := Vt.resize_dims r.vt cols.toNat rows.toNat
    have moved :
      resize r cols rows =
        ({ r with
            vt := r.vt.resize cols.toNat rows.toNat, dirty := true },
          .resizePty (UInt32.ofNat (r.vt.resize cols.toNat rows.toNat).colCount)
              (UInt32.ofNat (r.vt.resize cols.toNat rows.toNat).rowCount) ::
            (r.clients.filter Peer.follows).map fun c => .restart c.id (r.vt.pushes, r.vt.takes)) :=
      ite_eq_right same
    have quiet :
      ((r.clients.filter Peer.follows).map fun c =>
              (Effect.restart c.id (r.vt.pushes, r.vt.takes) : Effect Plan)).filterMap
          Effect.ptySize =
        [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
    rw [hdc, hdr] at moved
    have lc := (Vt.clampDim_range cols.toNat).2.1
    have lr := (Vt.clampDim_range rows.toNat).2.1
    have uc : (UInt32.ofNat (Vt.clampDim cols.toNat)).toNat = Vt.clampDim cols.toNat :=
      UInt32.toNat_ofNat_of_lt'
        (by
          simp only [UInt32.size]; omega)
    have ur : (UInt32.ofNat (Vt.clampDim rows.toNat)).toNat = Vt.clampDim rows.toNat :=
      UInt32.toNat_ofNat_of_lt'
        (by
          simp only [UInt32.size]; omega)
    rw [moved]
    refine ⟨?_, rfl⟩
    simp only [List.filterMap_cons, quiet, Effect.ptySize, uc, ur, resizedAt, List.foldl_cons,
      List.foldl_nil, resize_clampDim]

/-- A resize on behalf of a record leaves the terminal resized at the size it asks the pty. -/
theorem resizeOwned_mediated (r : State) (c : Peer) :
    (resizeOwned r c).1.vt = resizedAt r.vt ((resizeOwned r c).2.filterMap Effect.ptySize) ∧
      (resizeOwned r c).1.scan = r.scan := by
  unfold resizeOwned
  cases (c.sizes && (sizeOwner r).any (·.id == c.id))
  · exact ⟨rfl, rfl⟩
  · exact resize_mediated r c.cols c.rows

/-- A control resize leaves the terminal resized at the size it asks the pty. -/
theorem controlResize_mediated (s : State) (c : Peer) (cols rows : UInt32) :
    (controlResize s c cols rows).1.vt =
        resizedAt s.vt ((controlResize s c cols rows).2.filterMap Effect.ptySize) ∧
      (controlResize s c cols rows).1.scan = s.scan := by
  unfold controlResize
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · obtain ⟨v, sc⟩ := resize_mediated s cols rows
      refine ⟨?_, sc⟩
      show
        (resize s cols rows).1.vt =
          resizedAt s.vt
            (((resize s cols rows).2 ++ [Effect.send c.id .done]).filterMap Effect.ptySize)
      have done : ([Effect.send c.id .done] : List (Effect Plan)).filterMap Effect.ptySize = [] :=
        rfl
      rw [List.filterMap_append, done, List.append_nil]
      exact v

/-- Making a connection the one active last leaves the terminal resized at the size it asks the
pty, and the scanner as it was. -/
theorem freshen_mediated (s : State) (c : Peer) :
    (freshen s c).1.vt = resizedAt s.vt ((freshen s c).2.2.filterMap Effect.ptySize) ∧
      (freshen s c).1.scan = s.scan := by
  unfold freshen
  dsimp only
  split
  · exact resize_mediated _ _ _
  · exact ⟨rfl, rfl⟩

/-- A message other than an attach, a resize or `typed` leaves the terminal as it was. -/
theorem onMsg_vt_quiet (s : State) (c : Peer) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows)
    (resize : ∀ cols rows, m ≠ .resize cols rows) (typed : m ≠ .typed) :
    (onMsg s c m).1.vt = s.vt := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  case resize cols rows => exact absurd rfl (resize cols rows)
  case typed => exact absurd rfl typed
  all_goals
    unfold onMsg
    dsimp only
    repeat' split
    all_goals rfl

/-- An attach of a connection not yet attached leaves the session holding the record it attaches,
whether or not the session ended. -/
theorem onMsg_attach_clients (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) :
    (onMsg s c (.attach mode cols rows)).1.clients =
      (s.setClient
          { c with
            attached := true, mode, seq := s.nextSeq, cols, rows,
            joined := Output.passes s.scan }).clients := by
  unfold onMsg
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · exact (resizeOwned_frame _ _).1

/-- **Each message leaves the terminal resized at each size it asks the pty**, in order. -/
theorem onMsg_mediated (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.vt = resizedAt s.vt ((onMsg s c m).2.filterMap Effect.ptySize) := by
  cases he : s.ended with
  | some e =>
    have ended : s.ended.isSome = true := by simp [he]
    rw [ptySizes_nil (onMsg_ended_unsized s c m ended)]
    exact onMsg_ended_vt s c m ended
  | none =>
    cases m with
    | attach mode cols rows =>
      cases ha : c.attached
      · obtain ⟨state, sizes⟩ := onMsg_attach_fresh s c mode cols rows ha he
        rw [state, sizes]
        exact (resizeOwned_mediated _ _).1
      · rw [onMsg_attach_already s c mode cols rows ha]
        rfl
    | resize cols rows =>
      unfold onMsg
      dsimp only
      simp only [he]
      split
      · exact (freshen_mediated _ _).1
      · exact (controlResize_mediated _ _ _ _).1
    | typed =>
      unfold onMsg
      dsimp only
      split
      · exact (freshen_mediated s c).1
      · rfl
    | _ =>
      rw [ptySizes_nil fun cols rows mem => ?_]
      · exact onMsg_vt_quiet s c _ (by simp) (by simp) (by simp)
      · obtain ⟨mode, w, h, which, -⟩ := onMsg_resizePty_source s c _ cols rows mem
        rcases which with h | h | ⟨h, -⟩ <;> cases h

/-- A read's messages leave the terminal resized at each size they ask the pty, after those its
effects so far asked, and the scanner as it was. -/
theorem feedMsgs_mediated (id : Nat) (msgs : List Msg) (r : State) (acc : List (Effect Plan))
    (v : Vt.Vt) (scan : Mediation.Scan) (hv : r.vt = resizedAt v (acc.filterMap Effect.ptySize))
    (hs : r.scan = scan) :
    (feedMsgs id msgs (r, acc)).1.vt =
        resizedAt v ((feedMsgs id msgs (r, acc)).2.filterMap Effect.ptySize) ∧
      (feedMsgs id msgs (r, acc)).1.scan = scan := by
  apply
    feedMsgs_induct id msgs (r, acc) (P := fun acc =>
      acc.1.vt = resizedAt v (acc.2.filterMap Effect.ptySize) ∧ acc.1.scan = scan)
  · rintro ⟨st, effs⟩ c m - - - - ⟨hv, hs⟩
    refine ⟨?_, ?_⟩
    · dsimp only at hv ⊢
      rw [onMsg_mediated, hv, List.filterMap_append, resizedAt, resizedAt, resizedAt,
        List.foldl_append]
    · rw [onMsg_scan]
      exact hs
  · exact ⟨hv, hs⟩

/-- A close leaves the terminal resized at the size it asks the pty, and the scanner as it was. -/
theorem closeClient_mediated (s : State) (id : Nat) :
    (closeClient s id).1.vt = resizedAt s.vt ((closeClient s id).2.filterMap Effect.ptySize) ∧
      (closeClient s id).1.scan = s.scan := by
  have unsized : (dropConnection s id).2.filterMap Effect.ptySize = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e mem
    rcases dropConnection_effects s id e mem with rfl | rfl <;> rfl
  have drop : (dropConnection s id).1.vt = s.vt ∧ (dropConnection s id).1.scan = s.scan := by
    unfold dropConnection
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  rw [(closeClient_frame s id).2.1, List.filterMap_append, unsized, List.nil_append]
  show
    (inherit s (dropConnection s id).1 id).1.vt = _ ∧
      (inherit s (dropConnection s id).1 id).1.scan = _
  rcases inherit_eq s (dropConnection s id).1 id with e | ⟨-, -, o, -, e⟩ <;> rw [e]
  · exact drop
  · obtain ⟨v, sc⟩ := resize_mediated (dropConnection s id).1 o.cols o.rows
    rw [drop.1] at v
    rw [drop.2] at sc
    exact ⟨v, sc⟩

/-- **Each event leaves the screen and the scanner as `Mediated.after` gives them.** -/
theorem step_mediated (s : State) (ev : Event) :
    ((step s ev).1.terminal, (step s ev).1.scanner) =
      Mediated.after Vt.Vt.feed Vt.Vt.resize Mediation.feed (s.terminal, s.scanner) (step s ev).2
        ev := by
  have quiet :
    ∀ ev : Event,
      (∀ id m, ev ≠ .msg id m) →
        (∀ id, ev ≠ .malformed id) →
        (∀ id, ev ≠ .closed id) → (step s ev).2.filterMap Effect.ptySize = [] :=
    fun ev other malformed closed =>
    ptySizes_nil fun cols rows mem => by
      rcases step_resizePty_source s ev cols rows mem with ⟨id, c, -, m, src, -⟩ |
        ⟨-, id, src | src, -⟩
      · exact other id m src
      · exact malformed id src
      · exact closed id src
  cases ev with
  | ptyOut chunk =>
    show ((step s (.ptyOut chunk)).1.vt, (step s (.ptyOut chunk)).1.scan) = _
    rw [step_ptyOut_vt, step_ptyOut_scan]
    rfl
  | childExited outcome =>
    show (s.vt, (step s (.childExited outcome)).1.scan) = _
    rw [step_childExited_scan]
    rfl
  | stopped
    outcome =>
    show
      (s.vt,
          (conclude s (s.ended.getD (.program outcome, false)).1
              (s.ended.getD (.program outcome, false)).2).1.scan) =
        _
    simp only [conclude, Terminal.Mediation.finish]
    rfl
  | signal
    signal =>
    show
      (s.vt,
          (conclude s (s.ended.getD (.saved signal, true)).1
              (s.ended.getD (.saved signal, true)).2).1.scan) =
        _
    simp only [conclude, Terminal.Mediation.finish]
    rfl
  | msg id
    m =>
    show _ = (resizedAt s.vt ((step s (.msg id m)).2.filterMap Effect.ptySize), s.scan)
    rw [step_msg]
    obtain ⟨v, sc⟩ := feedMsgs_mediated id [m] s [] s.vt s.scan rfl rfl
    exact Prod.ext v sc
  | malformed
    id =>
    show _ = (resizedAt s.vt ((step s (.malformed id)).2.filterMap Effect.ptySize), s.scan)
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc, State.terminal, State.scanner]
    | some
      c =>
      rw [step_malformed s id c hc,
        List.filterMap_cons_none (f := Effect.ptySize) (a := (Effect.close id : Effect Plan)) rfl]
      cases ended : s.ended.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (closeClient_mediated s id).1 (closeClient_mediated s id).2
      · simp only [↓reduceIte, List.filterMap_nil]
        exact Prod.ext (closeClient_ended_vt s id ended) (closeClient_mediated s id).2
  | closed
    id =>
    show
      ((step s (.closed id)).1.vt, (step s (.closed id)).1.scan) =
        (resizedAt s.vt ((step s (.closed id)).2.filterMap Effect.ptySize), s.scan)
    have e :
      step s (.closed id) =
        ((closeClient s id).1, if s.ended.isSome then [] else (closeClient s id).2) :=
      rfl
    rw [e]
    cases ended : s.ended.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (closeClient_mediated s id).1 (closeClient_mediated s id).2
    · simp only [↓reduceIte, List.filterMap_nil]
      exact Prod.ext (closeClient_ended_vt s id ended) (closeClient_mediated s id).2
  | connected
    id =>
    show _ = (resizedAt s.vt ((step s (.connected id)).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp) (by simp) (by simp)]
    show ((step s (.connected id)).1.vt, (step s (.connected id)).1.scan) = (s.vt, s.scan)
    simp only [step]
    split <;> rfl
  | tick
    now =>
    show _ = (resizedAt s.vt ((step s (.tick now)).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp) (by simp) (by simp)]
    show ((step s (.tick now)).1.vt, (step s (.tick now)).1.scan) = (s.vt, s.scan)
    simp only [step]
    split <;> rfl
  | observed observation => rfl
  | checkpointFailed =>
    show _ = (resizedAt s.vt ((step s .checkpointFailed).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp) (by simp) (by simp)]
    rfl
  | notified datagram => rfl
  | checkpointSaved
    wallS =>
    show _ = (resizedAt s.vt ((step s (.checkpointSaved wallS)).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp) (by simp) (by simp)]
    rfl
  | checkpointLate =>
    show _ = (resizedAt s.vt ((step s .checkpointLate).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp) (by simp) (by simp)]
    rfl

/-- **The screen is the session's output** (`ScreenIsOutput`), booted or loaded however a
handoff loads: at every state it reaches, each event leaves the screen and the scanner as
`Mediated.after` gives them, and a boot starts from its terminal, with the scanner at ground. -/
theorem screen_is_output_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ScreenIsOutput State.boot load step State.terminal State.scanner Vt.Vt.feed Vt.Vt.resize
      Mediation.feed := by
  refine ⟨fun o pre ev => ?_, fun vt fields metadata => ⟨rfl, rfl⟩⟩
  rw [reach_snoc, Option.map_map]
  cases reach State.boot load step o pre with
  | none => rfl
  | some s => exact congrArg some (step_mediated s ev)

/-- A transition that keeps the state at a chunk of output (`mutesScreen`) leaves the screen as
it was, though a printable byte moves the cursor of a fresh screen. -/
theorem screen_is_output_rejects_muted_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ScreenIsOutput State.boot load (mutesScreen step) State.terminal State.scanner Vt.Vt.feed
        Vt.Vt.resize Mediation.feed := by
  intro h
  have k :=
    congrArg (Option.map fun p : Vt.Vt × Mediation.Scan => p.1.cursorPos)
      (h.1 (.boot (Vt.Vt.init 2 1) [] []) [] (.ptyOut [0x41]))
  change some (Vt.Vt.init 2 1).cursorPos = some ((Vt.Vt.init 2 1).feed [0x41]).cursorPos at k
  revert k
  decide +kernel

/-- A boot that starts from the terminal a boot with nothing restored starts from (`bootVt none`),
whatever terminal it is given, starts a 1 by 1 terminal 80 columns wide. -/
theorem screen_is_output_rejects_fresh_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ScreenIsOutput (fun _ fields metadata => State.boot (bootVt none) fields metadata) load step
        State.terminal State.scanner Vt.Vt.feed Vt.Vt.resize Mediation.feed := by
  intro h
  have k := congrArg Vt.Vt.colCount (h.2 (Vt.Vt.init 1 1) [] []).1
  revert k
  decide +kernel

/-- A boot that starts from the state a boot steps to once its program writes an escape
(`Machine.bootsAfter [0x1B]`) starts with the scanner inside an escape sequence, not at ground. -/
theorem screen_is_output_rejects_escaped_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ScreenIsOutput
        (fun vt fields metadata => (step (State.boot vt fields metadata) (.ptyOut [0x1B])).1) load
        step State.terminal State.scanner Vt.Vt.feed Vt.Vt.resize Mediation.feed := by
  intro h
  have k := (h.2 (Vt.Vt.init 1 1) [] []).2
  have m := congrArg Prod.snd (step_mediated (State.boot (Vt.Vt.init 1 1) [] []) (.ptyOut [0x1B]))
  change
    (step (State.boot (Vt.Vt.init 1 1) [] []) (.ptyOut [0x1B])).1.scanner =
      (Mediation.feed (Vt.Vt.init 1 1) .ground [0x1B]).scan at m
  change (step (State.boot (Vt.Vt.init 1 1) [] []) (.ptyOut [0x1B])).1.scanner = .ground at k
  rw [m] at k
  revert k
  decide +kernel

/-! ## What the program hears -/

/-- Effects without a write to the program's terminal write it nothing. -/
theorem pty_nil {effs : List (Effect Plan)} (h : ∀ bytes, Effect.writePty bytes ∉ effs) :
    effs.filterMap Effect.pty? = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e mem
  cases e with
  | writePty bytes => exact absurd mem (h bytes)
  | _ => rfl

/-- Effects that write the program nothing, before others, leave what the others write. -/
theorem pty_quiet_left {pre l : List (Effect Plan)} (h : ∀ bytes, Effect.writePty bytes ∉ pre) :
    (pre ++ l).filterMap Effect.pty? = l.filterMap Effect.pty? := by
  rw [List.filterMap_append, pty_nil h, List.nil_append]

/-- …and after others. -/
theorem pty_quiet_right {l rest : List (Effect Plan)} (h : ∀ bytes, Effect.writePty bytes ∉ rest) :
    (l ++ rest).filterMap Effect.pty? = l.filterMap Effect.pty? := by
  rw [List.filterMap_append, pty_nil h, List.append_nil]

/-- A message other than an attach or a `detachAll` writes the program nothing. -/
theorem onMsg_no_write (s : State) (c : Peer) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows) (detach : m ≠ .detachAll)
    (bytes : List UInt8) : Effect.writePty bytes ∉ (onMsg s c m).2 := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  case detachAll => exact absurd rfl detach
  all_goals
    unfold onMsg freshen controlResize resize infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp

/-- An event other than a message, bytes the framer cannot read, a close or a chunk of output
writes the program nothing. -/
theorem step_no_write (s : State) (ev : Event) (close : ∀ id, ev ≠ .closed id)
    (output : ∀ chunk, ev ≠ .ptyOut chunk) (message : ∀ id m, ev ≠ .msg id m)
    (malformed : ∀ id, ev ≠ .malformed id) (bytes : List UInt8) :
    Effect.writePty bytes ∉ (step s ev).2 := by
  cases ev
  case closed id => exact absurd rfl (close id)
  case ptyOut chunk => exact absurd rfl (output chunk)
  case msg id m => exact absurd rfl (message id m)
  case malformed id => exact absurd rfl (malformed id)
  all_goals
    simp only [step, conclude, flushOnly, broadcast, showSaves]
    repeat' split
  all_goals simp

/-- With an attached writer's record in the connection's place, someone can type. -/
theorem focused_placed_writer (roster : List Peer) {r : State} {c : Peer} {id : Nat}
    (clients : r.clients = Size.placed roster c) (hid : c.id = id) (held : ∃ b ∈ roster, b.id = id)
    (ha : c.attached = true) (hm : c.mode = .writable) : r.focused = true := by
  obtain ⟨b, mem, hb⟩ := held
  simp only [State.focused, clients, Size.placed, List.any_map, List.any_eq_true]
  exact ⟨b, mem, by simp [hb, hid, ha, hm]⟩

/-- An attach of a connection not yet attached writes the program only the focus report it
owes. -/
theorem onMsg_attach_pty (r : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) (unended : r.ended = none) :
    (onMsg r c (.attach mode cols rows)).2.filterMap Effect.pty? =
      (focusEffects (mode == .writable) r.focused (onMsg r c (.attach mode cols rows)).1).filterMap
        Effect.pty? := by
  have resized : ∀ (s : State) (c : Peer) bytes, Effect.writePty bytes ∉ (resizeOwned s c).2 :=
    fun s c bytes mem => by
    simpa [Effect.resizes, Effect.restarts] using resizeOwned_effects s c _ mem
  rw [(onMsg_attach_fresh r c mode cols rows h unended).1]
  unfold onMsg
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte, setClient_ended, unended]
  rw [pty_quiet_right (by simp), pty_quiet_left (resized _ _)]

/-- At a state that holds one record under each identifier, someone can type exactly when the
connection `id`'s record `c` can, or another connection can. -/
theorem focused_split {s : State} {id : Nat} {c : Peer} (nodup : (s.clients.map (·.id)).Nodup)
    (hc : s.client? id = some c) :
    s.focused = ((c.attached && c.mode == .writable) || Hears.others s.clients id) := by
  have mem := client?_mem hc
  have hid := client?_id hc
  apply Bool.eq_iff_iff.mpr
  simp only [State.focused, Hears.others, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨x, hx, typed⟩
    by_cases same : x.id = id
    · left
      rw [eq_of_id_eq nodup mem hx (hid.trans same.symm)]
      exact typed
    · right
      exact ⟨x, hx, ⟨bne_iff_ne.mpr same, typed.1⟩, typed.2⟩
  · rintro (typed | ⟨x, hx, ⟨-, typed⟩, writable⟩)
    · exact ⟨c, mem, typed⟩
    · exact ⟨x, hx, typed, writable⟩

/-- Whether effects are the pty's resizes, then restarts, as a resize asks them
(`resize_resized`). -/
def Resized (effs : List (Effect Plan)) : Prop :=
  ∃ front rs, effs = front ++ rs ∧ (∀ e ∈ front, e.resizes = true) ∧ ∀ e ∈ rs, e.restarts = true

/-- Nothing is the pty's resizes, then restarts: none of either. -/
theorem resized_nil : Resized [] := ⟨[], [], rfl, nofun, nofun⟩

/-- A resize asks the pty's resize, then the restarts it owes the connections that follow the
session's size, or nothing. -/
theorem resize_resized (s : State) (cols rows : UInt32) : Resized (resize s cols rows).2 := by
  unfold resize
  split
  · exact resized_nil
  · refine ⟨[_], _, rfl, ?_, ?_⟩
    · intro e mem
      rw [List.mem_singleton] at mem
      subst mem
      rfl
    · intro e mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl

/-- A resize on behalf of a record asks the pty's resize, then the restarts it owes, or
nothing. -/
theorem resizeOwned_resized (s : State) (c : Peer) : Resized (resizeOwned s c).2 := by
  unfold resizeOwned
  split
  · exact resize_resized _ _ _
  · exact resized_nil

/-- Effects that are the pty's resizes, then restarts, each resize the pty or restart a
connection. -/
theorem Resized.quiet {effs : List (Effect Plan)} (h : Resized effs) :
    ∀ e ∈ effs, (e.resizes || e.restarts) = true := by
  obtain ⟨front, rs, rfl, hf, hrs⟩ := h
  intro e mem
  rcases List.mem_append.mp mem with mem | mem
  · simp [hf e mem]
  · simp [hrs e mem]

/-- Making a connection the one active last asks nothing but the pty's resize, then the restarts
it owes the connections that follow the session's size. -/
theorem freshen_resizes (s : State) (c : Peer) : Resized (freshen s c).2.2 := by
  unfold freshen
  dsimp only
  split
  · exact resize_resized _ _ _
  · exact resized_nil

/-- Effects none of which `p` holds of keep their head once those that lead and `p` holds of are
dropped. -/
theorem dropWhile_kept {p : Effect Plan → Bool} {l : List (Effect Plan)}
    (h : ∀ e ∈ l, p e = false) : l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons e rest => exact List.dropWhile_cons_of_neg (by simp [h e List.mem_cons_self])

/-- **Each message writes the program the focus report it owes** (`Hears.said`), from the rights of
the connection that sent it, before the session ended: the report an attach and a `detachAll`
owe. -/
theorem onMsg_hears (s : State) (nodup : (s.clients.map (·.id)).Nodup) (unended : s.ended = none)
    {c : Peer} (hc : s.client? c.id = some c) (m : Msg) :
    (onMsg s c m).2.filterMap Effect.pty? =
      Hears.said s.vt.getModes.focusEvents (Hears.others s.clients c.id) (Rights.of c) m := by
  cases m with
  | attach mode cols rows =>
    cases ha : c.attached
    · have before : s.focused = Hears.others s.clients c.id := by simp [focused_split nodup hc, ha]
      have modes :
        (onMsg s c (.attach mode cols rows)).1.vt.getModes.focusEvents =
          s.vt.getModes.focusEvents :=
        onMsg_vt_preserves (P := fun vt => vt.getModes.focusEvents = s.vt.getModes.focusEvents)
          (fun v cols rows h =>
            (congrArg Vt.Modes.focusEvents (Vt.resize_observed v cols rows).2.2.1).trans h)
          _ rfl
      have clients' :
        (onMsg s c (.attach mode cols rows)).1.clients =
          Size.placed s.clients
            { c with
              attached := true, mode, seq := s.nextSeq, cols, rows,
              joined := Output.passes s.scan } := by
        rw [(onMsg_attach_fresh s c mode cols rows ha unended).1, (resizeOwned_frame _ _).1]
        rfl
      rw [onMsg_attach_pty s c mode cols rows ha unended]
      unfold focusEffects
      rw [before, modes]
      cases mode with
      | writable =>
        rw [focused_placed_writer s.clients clients' rfl ⟨c, client?_mem hc, rfl⟩ rfl rfl]
        cases hf : s.vt.modes.focusEvents <;> cases Hears.others s.clients c.id <;>
          simp [Hears.said, Rights.of, ha, hf, Effect.pty?, focusReport, focusIn]
      | readOnly => simp [Hears.said, Rights.of, ha]
    · rw [onMsg_attach_already s c mode cols rows ha]
      simp [Hears.said, Rights.of, ha, Effect.pty?]
  | detachAll =>
    cases hm : c.mode with
    | readOnly =>
      have keep : onMsg s c .detachAll = (s, [.send c.id (.err "read-only".toUTF8.toList)]) := by
        unfold onMsg
        simp [hm]
      rw [keep]
      simp [Hears.said, Rights.of, hm, Effect.pty?]
    | writable =>
      have gone : (detachEvery s).focused = false := by simp [State.focused, detachEvery]
      have dv : (detachEvery s).vt = s.vt := rfl
      rw [onMsg_detachAll s c hm]
      dsimp only
      rw [List.append_assoc, List.append_assoc, pty_quiet_right (by simp)]
      simp only [unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold focusEffects
      rw [gone, dv, focused_split nodup hc]
      cases ha : c.attached <;> cases Hears.others s.clients c.id <;>
        cases hf : s.vt.modes.focusEvents <;>
        simp [Hears.said, Rights.of, hm, ha, hf, Effect.pty?, focusReport, focusOut]
  | _ => exact pty_nil (onMsg_no_write s c _ (by simp) (by simp))

/-- **A close writes the program the report its connection owes as it leaves** (`Hears.left`), at
a state that holds one record under each identifier: the size its leaving owes the pty writes it
nothing. -/
theorem closeClient_hears (s : State) (id : Nat) (nodup : (s.clients.map (·.id)).Nodup) :
    (closeClient s id).2.filterMap Effect.pty? =
      (s.client? id).elim []
        (Hears.left s.vt.getModes.focusEvents (Hears.others s.clients id)) := by
  obtain ⟨-, effs, resized⟩ := closeClient_frame s id
  have quiet : (inherit s (dropConnection s id).1 id).2.filterMap Effect.pty? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e mem
    rcases resized e mem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have focus :
    (dropConnection s id).2.filterMap Effect.pty? =
      (focusEffects ((s.client? id).any (·.mode == .writable)) s.focused
            (s.dropClient id)).filterMap
        Effect.pty? := by
    unfold dropConnection
    dsimp only
    split
    · rw [List.filterMap_append]
      show _ ++ [] = _
      rw [List.append_nil]
    · rfl
  rw [effs, List.filterMap_append, quiet, List.append_nil, focus]
  have after : (s.dropClient id).focused = Hears.others s.clients id := by
    simp only [State.focused, State.dropClient, Hears.others, List.any_filter, Bool.and_assoc]
  cases hc : s.client? id with
  | none => simp [focusEffects]
  | some c =>
    have before := focused_split nodup hc
    simp only [Option.any_some, Option.elim]
    unfold focusEffects Hears.left
    rw [before, after]
    have modes : (s.dropClient id).vt.getModes = s.vt.getModes := rfl
    rw [modes]
    generalize Hears.others s.clients id = others
    generalize s.vt.getModes.focusEvents = events
    generalize c.attached = attached
    generalize c.mode = mode
    cases others <;> cases events <;> cases attached <;> cases mode <;> rfl

/-- **Each event writes the program exactly what `Hears.owed` gives**, under the modes the
terminal holds as it comes, at a state that holds its connections as a boot's trace does, before
the session ended. -/
theorem step_hears (s : State) (held : Held s) (unended : s.ended = none) (ev : Event) :
    (step s ev).2.filterMap Effect.pty? =
      Hears.owed Mediation.feed s.vt.getModes.focusEvents s.client? s.clients (s.vt, s.scan)
        ev := by
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc, Hears.owed]
    | some c =>
      have hid := client?_id hc
      subst hid
      rw [step_msg_some hc, onMsg_hears s held.1 unended hc m]
      simp only [Hears.owed, hc, Option.elim]
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc, Hears.owed, hc]
    | some c =>
      rw [step_malformed_unended s id c hc unended]
      show (closeClient s id).2.filterMap Effect.pty? = _
      rw [closeClient_hears s id held.1]
      rfl
  | closed id =>
    rw [step_closed_unended s id unended]
    exact closeClient_hears s id held.1
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    dsimp only
    have quiet :
      ∀ after bytes,
        Effect.writePty bytes ∉ broadcast s (Mediation.feed s.vt s.scan chunk).visible after :=
      fun _ bytes mem => by
      obtain ⟨_, _, he⟩ := broadcast_sends s _ _ _ mem
      cases he
    rw [pty_quiet_right (quiet _)]
    simp only [Hears.owed, unended, Option.isSome_none, Bool.or_false]
    split <;> rfl
  | _ => exact pty_nil (step_no_write s _ (by simp) (by simp) (by simp) (by simp))

/-- **Once the session ended, no event writes the program anything**: it no longer reads. -/
theorem step_ended_unheard (s : State) (ended : s.ended.isSome = true) (ev : Event) :
    (step s ev).2.filterMap Effect.pty? = [] := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ended
  have flush :
    ∀ after, ∀ x ∈ broadcast s (Terminal.Mediation.finish s.scanner).1 after, x.pty? = none :=
    fun _ x mem => by
    obtain ⟨_, _, rfl⟩ := broadcast_sends s _ _ x mem
    rfl
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc]
    | some c =>
      rw [step_msg_some hc]
      cases m with
      | attach mode cols rows =>
        cases ha : c.attached
        · rw [onMsg_attach_ended s c mode cols rows ha e he, List.filterMap_eq_nil_iff]
          intro x mem
          rcases List.mem_cons.mp mem with rfl | mem
          · rfl
          · rcases List.mem_cons.mp mem with rfl | mem
            · rfl
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
              rfl
        · rw [onMsg_attach_already s c mode cols rows ha]
          rfl
      | detachAll =>
        refine pty_nil fun bytes mem => ?_
        unfold onMsg at mem
        dsimp only at mem
        split at mem
        all_goals simp at mem
      | _ => exact pty_nil (onMsg_no_write s c _ (by simp) (by simp))
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc]
    | some c => simp [step_malformed s id c hc, ended, Effect.pty?]
  | closed id => simp [step, ended]
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    dsimp only
    simp only [ended, Bool.or_true, ↓reduceIte, List.nil_append]
    rw [List.filterMap_eq_nil_iff]
    intro x mem
    obtain ⟨_, _, rfl⟩ := broadcast_sends s _ _ x mem
    rfl
  | childExited o =>
    rw [step_ended_flush s _ ended rfl, List.filterMap_eq_nil_iff]
    exact flush _
  | stopped o =>
    rw [step_ended_flush s _ ended rfl, List.filterMap_eq_nil_iff]
    exact flush _
  | signal n =>
    rw [step_ended_flush s _ ended rfl, List.filterMap_eq_nil_iff]
    exact flush _
  | _ => exact pty_nil (step_no_write s _ (by simp) (by simp) (by simp) (by simp))

/-- Writes to the program's terminal followed by other effects lead them. -/
theorem ptyLeads_append {pre rest : List (Effect Plan)} (hpre : ∀ e ∈ pre, e.pty?.isSome = true)
    (hrest : ∀ e ∈ rest, e.pty? = none) : Effect.ptyLeads (pre ++ rest) = true := by
  unfold Effect.ptyLeads
  induction pre with
  | nil =>
    rw [List.nil_append, List.all_eq_true]
    intro e mem
    simp [hrest e ((List.dropWhile_suffix _).subset mem)]
  | cons x xs
    ih =>
    rw [List.cons_append,
      List.dropWhile_cons_of_pos (p := fun e : Effect Plan => e.pty?.isSome)
        (hpre x List.mem_cons_self)]
    exact ih fun e mem => hpre e (List.mem_cons_of_mem _ mem)

/-- **A chunk of output asks its answers before any other effect.** -/
theorem ptyOut_leads (s : State) (chunk : List UInt8) :
    Effect.ptyLeads (step s (.ptyOut chunk)).2 = true := by
  rw [step_ptyOut_effects]
  dsimp only
  apply ptyLeads_append
  · intro e mem
    split at mem
    · cases mem
    · rw [List.mem_singleton] at mem
      subst mem
      rfl
  · intro e mem
    obtain ⟨_, _, rfl⟩ := broadcast_sends s _ _ e mem
    rfl

/-- **The session writes the program its focus reports and its answers, and nothing else**
(`HearsExactly`), booted or loaded from a handoff that holds its connections as a boot's trace
holds them (`Held`) and has not ended, as `Handoff.load` asks; once an event ended the session,
nothing. -/
theorem program_hears_exactly_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Held s)
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    HearsExactly State.boot load step State.client? State.peers State.terminal State.scanner
      Vt.Vt.getModes Mediation.feed := by
  intro o pre s reached
  refine ⟨fun ev => ?_, ptyOut_leads s⟩
  cases fresh : Trace.unended pre
  · exact step_ended_unheard s (reach_ended fresh reached) ev
  · exact step_hears s (reach_held loaded reached) (reach_unended unended fresh reached) ev

/-- A transition that writes the program the bytes of a message this version does not know,
whoever sent it (`forwardsRaw`), writes a fresh session's program the empty bytes of one from a
connection it does not know, which it is owed nothing. -/
theorem program_hears_exactly_rejects_raw_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬HearsExactly State.boot load (forwardsRaw step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.getModes Mediation.feed := by
  intro h
  have k := (h (.boot (Vt.Vt.init 2 1) [] []) [] _ rfl).1 (.msg 0 (.unknown 0 []))
  change [[]] = [] at k
  exact List.cons_ne_nil _ _ k

/-- A transition that also leaves an end record at every event (`recordsAlways`) asks it, at a
fresh session's query of the terminal's attributes, ahead of the answer it writes the program. -/
theorem program_hears_exactly_rejects_recorded_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬HearsExactly State.boot load (recordsAlways step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.getModes Mediation.feed := by
  intro h
  have k := (h (.boot (Vt.Vt.init 2 1) [] []) [] _ rfl).2 [0x1B, 0x5B, 0x63]
  revert k
  decide +kernel

/-- A transition that drops what it writes the program at output (`unanswering`) leaves a fresh
session's query of the terminal's attributes unanswered. -/
theorem program_hears_exactly_rejects_unanswered_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬HearsExactly State.boot load (unanswering step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.getModes Mediation.feed := by
  intro h
  have k := (h (.boot (Vt.Vt.init 2 1) [] []) [] _ rfl).1 (.ptyOut [0x1B, 0x5B, 0x63])
  revert k
  decide +kernel

/-- A transition that keeps its focus reports from the program (`without Effect.focuses`) tells a
program that asked for them nothing as the first connection that can type attaches. -/
theorem program_hears_exactly_rejects_unfocused_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬HearsExactly State.boot load (without Effect.focuses step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.getModes Mediation.feed := by
  intro h
  have k :=
    (h (.boot ((Vt.Vt.init 2 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x34, 0x68]) [] [])
          [.connected 0] _ rfl).1
      (.msg 0 (.attach .writable 2 1))
  revert k
  decide +kernel

/-! ## What a connection's `info` carries -/

/-- Every state's record text has a line: its record always lists its clients, among other fields,
so an `info` answer that carries it whole carries a frame of it at least. -/
theorem infoText_ne_nil (s : State) : infoText s ≠ [] := by
  have fields : (infoFields s).length ≠ 0 := by simp [infoFields]
  intro empty
  have lines := (infoText_records s).1
  rw [empty, List.count_nil] at lines
  exact fields lines.symm

/-- **A connection's `info` carries the session's record, whole or not at all** (`InfoWhole`),
booted or loaded however a handoff loads: when the text fits the cap, the whole text in frames to
the connection, none empty, then `done` (`infoMsgs_accepted`), the text being the record's
(`infoText_eq_text`), and else the refusal alone (`infoMsgs_refused`). -/
theorem info_whole_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    InfoWhole State.boot load step State.client? infoFields infoText := by
  refine ⟨fun o pre id s _ found => ?_, infoText_eq_text⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp found
  have answer : (step s (.msg id .info)).2 = infoMsgs id (infoText s) := by
    simp only [step, hc, onMsg_info, client?_id hc]
  rw [answer]
  split
  · rename_i fits
    exact
      ⟨chunksOf outputChunk (infoText s), infoMsgs_accepted id _ fits, chunksOf_flatten _ _,
        chunksOf_ne_nil _ _ (infoText_ne_nil s)⟩
  · rename_i over
    exact infoMsgs_refused id _ (Nat.lt_of_not_le over)

/-- A session's record text is at most four bytes for each character of its fields' keys and
values, and two for each field, its tab and its newline. -/
theorem infoText_length_le (s : State) :
    (infoText s).length ≤
      ((infoFields s).map fun kv => 4 * kv.1.length + 4 * kv.2.length + 2).sum := by
  show
    (List.flatMap
          (fun kv : String × String =>
            Terminal.Render.utf8s (kv.1.toList.map Terminal.Render.textChar) ++ [0x09] ++
              Terminal.Render.utf8s (kv.2.toList.map Terminal.Render.textChar) ++
              [0x0A])
          (infoFields s)).length ≤
      _
  generalize infoFields s = fields
  induction fields with
  | nil => simp
  | cons kv rest
    ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons, List.length_nil]
    have hk := Terminal.Render.utf8s_length_le (kv.1.toList.map Terminal.Render.textChar)
    have hv := Terminal.Render.utf8s_length_le (kv.2.toList.map Terminal.Render.textChar)
    simp only [List.length_map, String.length_toList] at hk hv
    omega

/-- A sum of a list's values, each at most `m`, is at most `m` for each element. -/
theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (m : Nat) (h : ∀ x ∈ l, f x ≤ m) :
    (l.map f).sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have hr := ih fun y hy => h y (by simp [hy])
    rw [Nat.succ_mul]
    omega

/-- The state a fresh boot of a one-cell terminal reaches once it admits the connection 1. -/
abbrev admitted : State := (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1

/-- Every key and value of that state's record is at most 16 characters. -/
theorem admitted_fields_short :
    ∀ kv ∈ infoFields admitted, kv.1.length ≤ 16 ∧ kv.2.length ≤ 16 := by
  have numeral : ∀ n : Nat, n < 10 ^ 16 → (toString n).length ≤ 16 := fun _ h =>
    (Nat.length_repr_le_iff (by decide)).mpr h
  have start : admitted.metaKv = [] := rfl
  have ended : StateRec.ended admitted = none := rfl
  have title : titleFields admitted.owned.title = [] := rfl
  have notice : noticeFields admitted.owned.notice = [] := rfl
  have finished : finishedFields admitted.owned.commands.finished = [] := rfl
  have present : presentFields admitted.owned.observed (StateRec.lastOutMs admitted) = [] := rfl
  have notified :
    notifiedFields admitted.owned.ready admitted.owned.status =
      [("ready", toString admitted.owned.ready)] :=
    rfl
  have own : admitted.fields = [] := rfl
  have saves : (StateRec.told admitted).fields = [("savefailed", "false"), ("savelate", "false")] :=
    rfl
  intro kv mem
  simp only [infoFields, start, ended, title, notice, finished, present, notified, own, saves,
    List.filter_nil, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.nil_append,
    List.append_nil, or_assoc] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    subst h
    refine ⟨by decide +kernel, ?_⟩
    first
    | decide +kernel
    | exact numeral _ (by decide +kernel)

/-- That state's record text fits an `info` answer. -/
theorem admitted_fits : (infoText admitted).length ≤ Wire.infoCap := by
  have count : (infoFields admitted).length ≤ 64 := by decide +kernel
  have each :=
    sum_map_le (infoFields admitted) (fun kv => 4 * kv.1.length + 4 * kv.2.length + 2) 130
      fun kv mem => by
      have := admitted_fields_short kv mem; omega
  have whole := infoText_length_le admitted
  have : (infoFields admitted).length * 130 ≤ 64 * 130 := Nat.mul_le_mul_right _ count
  show _ ≤ 1048576
  omega

/-- The answer to the `info` of a fresh session's first connection: its record's frames, the
first of them `c`, then `done`, since its record's text fits an answer and is not empty. -/
theorem admitted_answer :
    ∃ (c : List UInt8) (cs : List (List UInt8)),
      (step admitted (.msg 1 .info)).2 =
        Effect.send 1 (.infoReply c) ::
          ((cs.map fun c => Effect.send 1 (.infoReply c)) ++ [Effect.send 1 .done]) := by
  have found : State.client? admitted 1 = some { id := 1 } := rfl
  cases chunks : chunksOf outputChunk (infoText admitted) with
  | nil =>
    have whole := chunksOf_flatten outputChunk (infoText admitted)
    rw [chunks, List.flatten_nil] at whole
    exact absurd whole.symm (infoText_ne_nil admitted)
  | cons c cs =>
    refine ⟨c, cs, ?_⟩
    simp only [step, found, onMsg_info]
    rw [infoMsgs_accepted 1 _ admitted_fits, chunks]
    rfl

/-- A transition whose `info` answer to a fresh session's first connection is `told` carries that
session's record there, since its text fits an answer: in the frames of `told`, whole. -/
theorem admitted_carried {W : Type} {load : List UInt8 → Option (State × W)}
    {step' : State → Event → State × List (Effect Plan)}
    (h : InfoWhole State.boot load step' State.client? infoFields infoText)
    (reached :
      reach State.boot load step' (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] = some admitted) :
    ∃ frames : List (List UInt8),
      (step' admitted (.msg 1 .info)).2 =
          frames.map (fun p => Effect.send 1 (.infoReply p)) ++ [Effect.send 1 .done] ∧
        frames ≠ [] := by
  have carried := h.1 _ _ 1 admitted reached rfl
  rw [ite_eq_left admitted_fits] at carried
  obtain ⟨frames, framed, whole, -⟩ := carried
  refine ⟨frames, framed, ?_⟩
  rintro rfl
  exact infoText_ne_nil admitted whole.symm

/-- A transition that keeps no frame of the record from its answer to an `info` (`infoBare`)
answers the `info` of a fresh session's first connection with none of its record's text, which
fits an answer and is not empty. -/
theorem info_whole_rejects_bare_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬InfoWhole State.boot load (infoBare step) State.client? infoFields infoText := by
  intro h
  obtain ⟨frames, framed, some⟩ := admitted_carried h rfl
  have answer :
    (infoBare step admitted (.msg 1 .info)).2 =
      (step admitted (.msg 1 .info)).2.filter (!·.rendered) :=
    rfl
  cases frames with
  | nil => exact some rfl
  | cons p
    ps =>
    have mem :
      Effect.send (Plan := Plan) 1 (.infoReply p) ∈ (infoBare step admitted (.msg 1 .info)).2 := by
      rw [framed]
      simp
    rw [answer] at mem
    have kept := (List.mem_filter.mp mem).2
    simp [Effect.rendered] at kept

/-- A transition that keeps no frame of the record from its answer to an `info` (`infoBare`),
whose `info` text is empty, tells a fresh session's first connection none of its record, though
the record of that session, which lists the wire's protocol, has a line. -/
theorem info_whole_rejects_none_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬InfoWhole State.boot load (infoBare step) State.client? infoFields
        (fun _ => ([] : List UInt8)) := by
  intro h
  have empty := h.2 admitted
  rw [← infoText_eq_text] at empty
  exact infoText_ne_nil admitted empty.symm

/-- The state a fresh boot of a one-cell terminal whose metadata is one field, `cmd` with the
value `v`, reaches once it admits the connection 1. -/
abbrev admittedWith (v : String) : State :=
  (trace step (State.boot (Vt.Vt.init 1 1) [] [("cmd", v)]) [.connected 1]).1

/-- Characters' UTF-8 is at least a byte for each of them. -/
theorem length_le_utf8 (cs : List Char) :
    cs.length ≤ (cs.flatMap String.utf8EncodeChar).length := by
  induction cs with
  | nil => simp
  | cons c cs
    ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      String.length_utf8EncodeChar]
    have := Char.utf8Size_pos c
    omega

/-- That state's record text is longer than an `info` answer carries when `v` has `Wire.infoCap`
characters or more: the line of its first field holds them. -/
theorem admittedWith_over (v : String) (long : Wire.infoCap ≤ v.toList.length) :
    Wire.infoCap < (infoText (admittedWith v)).length := by
  have fields : infoFields (admittedWith v) = ("cmd", v) :: (infoFields (admittedWith v)).tail :=
    rfl
  rw [infoText_eq_text, Info.text, fields, List.flatMap_cons]
  refine Nat.lt_of_lt_of_le ?_ (length_le_utf8 _)
  simp only [Info.line, List.length_append, List.length_cons, List.length_map]
  omega

/-- A transition that answers an `info` past the cap with the text's first `Wire.infoCap` bytes
and `done` (`infoCut`) answers the first connection of a session whose command is `Wire.infoCap`
characters long with a record cut short, not the refusal. -/
theorem info_whole_rejects_cut_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬InfoWhole State.boot load (infoCut infoText step) State.client? infoFields infoText := by
  intro h
  obtain ⟨v, long⟩ : ∃ v : String, Wire.infoCap ≤ v.toList.length :=
    ⟨String.ofList (List.replicate Wire.infoCap 'a'), by
      rw [String.toList_ofList, List.length_replicate]
      exact Nat.le_refl _⟩
  have found : State.client? (admittedWith v) 1 = some { id := 1 } := rfl
  have reached :
    reach State.boot load (infoCut infoText step) (.boot (Vt.Vt.init 1 1) [] [("cmd", v)])
        [.connected 1] =
      some (admittedWith v) :=
    rfl
  have refused := h.1 _ _ 1 _ reached (congrArg Option.isSome found)
  have over := admittedWith_over v long
  have answer :
    (infoCut infoText step (admittedWith v) (.msg 1 .info)).2 =
      (infoMsgs 1 (infoText (admittedWith v))).dropLast ++
        [.send 1 (.infoReply ((infoText (admittedWith v)).take Wire.infoCap)), .send 1 .done] := by
    simp only [infoCut, over, ↓reduceIte, step, found, onMsg_info]
  rw [ite_eq_right (Nat.not_le.mpr over), answer, infoMsgs_refused 1 _ over] at refused
  generalize (infoText (admittedWith v)).take Wire.infoCap = bs at refused
  simp at refused

/-- A transition that answers an `info` with `done` ahead of its record's frames (`infoDoneFirst`)
answers the `info` of a fresh session's first connection with `done` first, though its record's
text fits an answer and is not empty, so that the answer's first message is a frame of it. -/
theorem info_whole_rejects_done_first_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬InfoWhole State.boot load (infoDoneFirst step) State.client? infoFields infoText := by
  intro h
  obtain ⟨frames, framed, some⟩ := admitted_carried h rfl
  obtain ⟨c, cs, base⟩ := admitted_answer
  have answer :
    (infoDoneFirst step admitted (.msg 1 .info)).2 =
      Effect.send (Plan := Plan) 1 .done :: (step admitted (.msg 1 .info)).2 := by
    simp [infoDoneFirst, base, Effect.infoPayload]
  rw [answer] at framed
  cases frames with
  | nil => exact some rfl
  | cons p ps => simp at framed

/-- A transition that sends the frames of its answer to an `info` to the next connection
(`infoElsewhere`) answers the `info` of a fresh session's first connection with a first frame to
the connection 2, though its record's text fits an answer and is not empty, so that the answer's
first message is a frame of it to the connection 1. -/
theorem info_whole_rejects_elsewhere_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬InfoWhole State.boot load (infoElsewhere step) State.client? infoFields infoText := by
  intro h
  obtain ⟨frames, framed, some⟩ := admitted_carried h rfl
  obtain ⟨c, cs, base⟩ := admitted_answer
  have answer :
    (infoElsewhere step admitted (.msg 1 .info)).2 =
      (step admitted (.msg 1 .info)).2.map (recordTo 2) :=
    rfl
  rw [answer, base] at framed
  cases frames with
  | nil => exact some rfl
  | cons p ps => simp [recordTo] at framed

/-! ## What clients see of the screen -/

/-- Whether a message attaches the connection whose record is `c`: an attach, from a connection
not yet attached. -/
def attachesFresh (c : Peer) : Msg → Bool
  | .attach .. => !c.attached
  | _ => false

/-- Records with the same attachment read the same messages as attaching them. -/
theorem attachesFresh_eq {c d : Peer} (h : c.attached = d.attached) (m : Msg) :
    attachesFresh c m = attachesFresh d m := by cases m <;> simp [attachesFresh, h]

/-- The size rule attaches a record exactly at a message that attaches it. -/
theorem Size.ask_attachesFresh {roster : List Peer} {c : Peer} {fresh : Bool} {size : Nat × Nat}
    {m : Msg} {next : Option (Nat × Nat)} {c' : Peer} {fresh' : Bool}
    (h : Size.ask roster c fresh size m = some (next, c', fresh')) :
    (!c.attached && c'.attached) = attachesFresh c m := by
  cases m with
  | attach mode cols rows =>
    cases ha : c.attached
    · obtain ⟨-, attached⟩ := Size.ask_attach ha h
      simp [attachesFresh, ha, attached]
    · simp [attachesFresh, ha]
  | resize cols rows =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp [attachesFresh]
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp [attachesFresh]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp [attachesFresh]
  | kill =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp [attachesFresh]
    · cases h
  | detachAll =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp [attachesFresh]
    · cases h
  | typed =>
    simp only [Size.ask] at h
    split at h
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp [attachesFresh]
  | _ =>
    simp only [Size.ask, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp [attachesFresh]

/-- The size rule reads on from no message that attaches its record. -/
theorem Size.ask_none_attaches {roster : List Peer} {c : Peer} {fresh : Bool} {size : Nat × Nat}
    {m : Msg} (h : Size.ask roster c fresh size m = none) : attachesFresh c m = false := by
  cases m with
  | attach mode cols rows =>
    simp only [Size.ask] at h
    split at h <;> cases h
  | _ => rfl

/-- The pty resizes among effects are those at the sizes they ask. -/
theorem resizes_of_sizes (effs : List (Effect Plan)) :
    effs.filter (·.resizes) =
      (effs.filterMap Effect.ptySize).map fun size =>
        Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2) := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    cases e
    case resizePty cols
      rows =>
      show
        Effect.resizePty cols rows :: rest.filter (·.resizes) =
          Effect.resizePty (UInt32.ofNat cols.toNat) (UInt32.ofNat rows.toNat) :: _
      rw [UInt32.ofNat_toNat, UInt32.ofNat_toNat, ih]
    all_goals exact ih

/-- Effects that repaint nothing resize and repaint as they resize. -/
theorem repaints_quiet {effs : List (Effect Plan)} (h : ∀ e ∈ effs, e.replays = false) :
    effs.filter (fun e => e.resizes || e.replays) = effs.filter (·.resizes) :=
  List.filter_congr fun e mem => by simp [h e mem]

/-- Effects that hold no repaint repaint nothing. -/
theorem replays_false {effs : List (Effect Plan)} (h : ∀ id plan, Effect.replay id plan ∉ effs) :
    ∀ e ∈ effs, e.replays = false := fun e mem => by
  cases e
  case replay id plan => exact absurd mem (h id plan)
  all_goals rfl

/-- A message other than an attach asks no repaint. -/
theorem onMsg_no_replay (s : State) (c : Peer) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows) (id : Nat) (plan : Plan) :
    Effect.replay id plan ∉ (onMsg s c m).2 := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize infoMsgs outputMsgs focusEffects
    dsimp only
    repeat' split
  all_goals simp

/-- Effects that ask no repaint, then effects that neither resize nor repaint, a repaint, then more
such effects, resize and repaint as they resize, then that repaint. -/
theorem repaint_shape {front quiet rest : List (Effect Plan)} {r : Effect Plan}
    (hf : ∀ e ∈ front, e.replays = false) (hq : ∀ e ∈ quiet, e.resizes = false ∧ e.replays = false)
    (hrest : ∀ e ∈ rest, e.resizes = false ∧ e.replays = false) (hr : r.replays = true)
    (hr' : r.resizes = false) :
    (front ++ quiet ++ [r] ++ rest).filter (fun e => e.resizes || e.replays) =
      (front ++ quiet ++ [r] ++ rest).filter (·.resizes) ++ [r] := by
  have f1 : front.filter (fun e => e.resizes || e.replays) = front.filter (·.resizes) :=
    List.filter_congr fun e mem => by simp [hf e mem]
  have q1 : quiet.filter (fun e => e.resizes || e.replays) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).1, (hq e mem).2]
  have q2 : quiet.filter (·.resizes) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).1]
  have r1 : rest.filter (fun e => e.resizes || e.replays) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hrest e mem).1, (hrest e mem).2]
  have r2 : rest.filter (·.resizes) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hrest e mem).1]
  simp [List.filter_append, f1, q1, q2, r1, r2, hr, hr']

/-- Effects that ask no repaint, then effects that neither resize nor repaint, then the size a
repaint shows and that repaint, then more effects that neither resize nor repaint, resize and
repaint as they resize, then that repaint. -/
theorem repaint_shape_end {front quiet rest : List (Effect Plan)} {sz r : Effect Plan}
    (hf : ∀ e ∈ front, e.replays = false) (hq : ∀ e ∈ quiet, e.resizes = false ∧ e.replays = false)
    (hsz : sz.resizes = false ∧ sz.replays = false) (hr : r.replays = true)
    (hr' : r.resizes = false) (hrest : ∀ e ∈ rest, e.resizes = false ∧ e.replays = false) :
    (front ++ quiet ++ sz :: r :: rest).filter (fun e => e.resizes || e.replays) =
      (front ++ quiet ++ sz :: r :: rest).filter (·.resizes) ++ [r] := by
  have f1 : front.filter (fun e => e.resizes || e.replays) = front.filter (·.resizes) :=
    List.filter_congr fun e mem => by simp [hf e mem]
  have q1 : quiet.filter (fun e => e.resizes || e.replays) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).1, (hq e mem).2]
  have q2 : quiet.filter (·.resizes) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).1]
  have r1 : rest.filter (fun e => e.resizes || e.replays) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hrest e mem).1, (hrest e mem).2]
  have r2 : rest.filter (·.resizes) = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hrest e mem).1]
  simp [List.filter_append, f1, q1, q2, r1, r2, hsz.1, hsz.2, hr, hr']

/-- The size a repaint shows, that repaint, then effects that neither resize nor repaint, resize
and repaint as they resize, then that repaint. -/
theorem repaint_shape_head {rest : List (Effect Plan)} {sz r : Effect Plan}
    (hsz : sz.resizes = false ∧ sz.replays = false)
    (hrest : ∀ e ∈ rest, e.resizes = false ∧ e.replays = false) (hr : r.replays = true)
    (hr' : r.resizes = false) :
    (sz :: r :: rest).filter (fun e => e.resizes || e.replays) =
      (sz :: r :: rest).filter (·.resizes) ++ [r] :=
  repaint_shape (front := []) (quiet := [sz]) nofun (by simpa using hsz) hrest hr hr'

/-- A resize on behalf of a record asks no repaint. -/
theorem resizeOwned_quiet (s : State) (c : Peer) :
    ∀ e ∈ (resizeOwned s c).2, e.replays = false := by
  intro e mem
  have h := (resizeOwned_resized s c).quiet e mem
  cases e <;>
    first
    | rfl
    | simp [Effect.resizes, Effect.restarts] at h

/-- **A message's resizes and repaints are its resizes, then, at an attach of a connection not
yet attached, the repaint of the screen it leaves, to that connection.** -/
theorem onMsg_repaints (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).2.filter (fun e => e.resizes || e.replays) =
      (onMsg s c m).2.filter (·.resizes) ++
        if attachesFresh c m then [.replay c.id (Replay.start (onMsg s c m).1.vt)] else [] := by
  cases m with
  | attach mode cols rows =>
    cases ha : c.attached
    · simp only [attachesFresh, ha, Bool.not_false, ↓reduceIte]
      unfold onMsg
      dsimp only
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split
      · apply repaint_shape_head
        · exact ⟨rfl, rfl⟩
        · intro e mem
          obtain ⟨m, -, rfl⟩ := List.mem_map.mp mem
          exact ⟨rfl, rfl⟩
        · rfl
        · rfl
      · apply repaint_shape_end (resizeOwned_quiet _ _)
        · intro e mem
          unfold focusEffects at mem
          split at mem
          · rw [List.mem_singleton] at mem
            subst mem
            exact ⟨rfl, rfl⟩
          · cases mem
        · exact ⟨rfl, rfl⟩
        · rfl
        · rfl
        · intro e mem
          rw [List.mem_singleton] at mem
          subst mem
          exact ⟨rfl, rfl⟩
    · rw [onMsg_attach_already s c mode cols rows ha]
      simp [attachesFresh, ha, Effect.resizes, Effect.replays]
  | _ =>
    simp only [attachesFresh, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact repaints_quiet (replays_false (onMsg_no_replay s c _ (by simp)))

/-- **A message's resizes and repaints are those `Repaint.msgs` gives it**, from the record of the
connection that sent it, before the session ended, at a state that holds one record under each
identifier. -/
theorem onMsg_repaints_owed (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) (m : Msg) :
    (onMsg s c m).2.filter (fun e => e.resizes || e.replays) =
      Repaint.msgs Vt.Vt.resize Replay.start s.clients c.id c false (s.vt.colCount, s.vt.rowCount)
        s.vt [m] := by
  have sizes := (onMsg_sized s nodup unended hc m).sizes
  have screen := onMsg_mediated s c m
  rw [onMsg_repaints, resizes_of_sizes, sizes]
  cases hask : Size.ask s.clients c false (s.vt.colCount, s.vt.rowCount) m with
  | none =>
    simp only [Repaint.msgs, hask, Option.bind_none, Option.toList_none, List.map_nil,
      List.nil_append, Size.ask_none_attaches hask, Bool.false_eq_true, ↓reduceIte]
  | some a =>
    obtain ⟨next, c', fresh'⟩ := a
    have after : (onMsg s c m).1.vt = next.elim s.vt fun size => s.vt.resize size.1 size.2 := by
      rw [screen, sizes, hask]
      cases next <;> rfl
    rw [after]
    simp only [Repaint.msgs, hask, Option.bind_some, Size.ask_attachesFresh hask, List.append_nil]

/-- A close asks no repaint. -/
theorem closeClient_no_replay (s : State) (id : Nat) (to : Nat) (plan : Plan) :
    Effect.replay to plan ∉ (closeClient s id).2 := fun mem => by
  rcases closeClient_effects s id _ mem with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- Only a message asks a repaint. -/
theorem step_no_replay (s : State) (ev : Event) (message : ∀ id m, ev ≠ .msg id m) (to : Nat)
    (plan : Plan) : Effect.replay to plan ∉ (step s ev).2 := by
  cases ev
  case msg id m => exact absurd rfl (message id m)
  case closed id =>
    simp only [step]
    split
    · simp
    · exact closeClient_no_replay s id to plan
  case malformed id =>
    simp only [step]
    split
    · simp
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · split at h
        · cases h
        · exact closeClient_no_replay s id to plan h
  all_goals
    simp only [step, conclude, flushOnly, broadcast, showSaves]
    repeat' split
  all_goals simp

/-- **Each event asks the pty's resizes and the repaints `Repaint.owed` gives**, at a state that
holds its connections as a boot's trace does, before the session ended. -/
theorem step_repaints (s : State) (held : Held s) (unended : s.ended = none) (ev : Event) :
    (step s ev).2.filter (fun e => e.resizes || e.replays) =
      Repaint.owed Vt.Vt.resize Replay.start s.client? s.clients (s.vt.colCount, s.vt.rowCount) s.vt
        ev := by
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc, Repaint.owed]
    | some c =>
      have own := client?_id hc
      subst own
      rw [step_msg_some hc, onMsg_repaints_owed s held.1 unended hc m]
      simp only [Repaint.owed, hc]
  | _ =>
    rw [repaints_quiet (replays_false (step_no_replay s _ (by simp))), resizes_of_sizes,
      step_owed s held.1 unended]
    rfl

/-- A message's repaints, where the screen keeps its size: at a message that attaches the
connection not yet attached, the repaint of the screen as it stands. -/
theorem Repaint.msgs_still (roster : List Peer) (id : Nat) (c : Peer) (fresh : Bool)
    (size : Nat × Nat) (v : Vt.Vt) (m : Msg) :
    (Repaint.msgs (fun v _ _ => v) Replay.start roster id c fresh size v [m]).filter (·.replays) =
      if attachesFresh c m then [.replay id (Replay.start v)] else [] := by
  simp only [Repaint.msgs]
  cases hask : Size.ask roster c fresh size m with
  | none => simp [Size.ask_none_attaches hask]
  | some a =>
    obtain ⟨next, c', fresh'⟩ := a
    simp only [← Size.ask_attachesFresh hask, List.append_nil]
    generalize (!c.attached && c'.attached) = b
    cases next <;> cases b <;> simp [Effect.replays]

/-- **Once the session ended, each event asks the repaints `Repaint.owed` gives a screen that
keeps its size, and no resize.** -/
theorem step_ended_repaints (s : State) (ended : s.ended.isSome = true) (ev : Event) :
    (step s ev).2.filter (fun e => e.resizes || e.replays) =
      (Repaint.owed (fun v _ _ => v) Replay.start s.client? s.clients (s.vt.colCount, s.vt.rowCount)
            s.vt ev).filter
        (·.replays) := by
  have unsized : (step s ev).2.filter (·.resizes) = [] := by
    simp [resizes_of_sizes, step_ended_unsized s ended ev]
  have unresized :
    ∀ l : List (Nat × Nat),
      (l.map fun size =>
              (Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2) : Effect Plan)).filter
          (·.replays) =
        [] :=
    fun _ =>
    List.filter_eq_nil_iff.mpr fun e mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      simp [Effect.replays]
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc, Repaint.owed]
    | some c =>
      have own := client?_id hc
      rw [step_msg_some hc] at unsized ⊢
      rw [onMsg_repaints, unsized, List.nil_append, onMsg_ended_vt s c m ended]
      simp only [Repaint.owed, hc]
      rw [Repaint.msgs_still, own]
  | malformed
    id =>
    rw [(repaints_quiet (replays_false (step_no_replay s (.malformed id) (by simp)))).trans unsized]
    exact (unresized _).symm
  | closed
    id =>
    rw [(repaints_quiet (replays_false (step_no_replay s (.closed id) (by simp)))).trans unsized]
    exact (unresized _).symm
  | _ => exact (repaints_quiet (replays_false (step_no_replay s _ (by simp)))).trans unsized

/-- Effects that stop being taken somewhere among the first are taken as the first are, whatever
follows them. -/
theorem takeWhile_append_stops {α : Type} {p : α → Bool} :
    ∀ {front : List α} (back : List α),
      (∃ a ∈ front, p a = false) → (front ++ back).takeWhile p = front.takeWhile p
  | [], _, ⟨_, mem, _⟩ => absurd mem List.not_mem_nil
  | x :: xs, back, ⟨a, mem, ha⟩ => by
    simp only [List.cons_append, List.takeWhile_cons]
    split
    · rename_i hx
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [hx] at ha
      · rw [takeWhile_append_stops back ⟨a, mem, ha⟩]
    · rfl

/-- Whatever follows a repaint leaves what leads it as it was. -/
theorem Repaint.leads_append {front back : List (Effect Plan)} (h : ∃ e ∈ front, e.replays = true) :
    Repaint.leads (front ++ back) = Repaint.leads front := by
  obtain ⟨e, mem, he⟩ := h
  have stops : ∃ a ∈ front, (fun x : Effect Plan => !x.replays) a = false := ⟨e, mem, by simp [he]⟩
  simp only [Repaint.leads]
  rw [takeWhile_append_stops back stops]

/-- An effect that tells the size a repaint shows is no repaint, resize, restart or write to the
program's terminal. -/
theorem sizes_quiet {e : Effect Plan} (h : e.sizes = true) :
    e.replays = false ∧ e.resizes = false ∧ e.restarts = false ∧ e.pty? = none := by
  cases e with
  | send id m =>
    cases m <;>
      simp_all [Effect.sizes, Effect.replays, Effect.resizes, Effect.restarts, Effect.pty?]
  | _ => simp [Effect.sizes] at h

/-- Pty resizes, then restarts, then focus-in reports, then the size a repaint shows and that
repaint lead. -/
theorem leads_shape {pre quiet : List (Effect Plan)} {sz r : Effect Plan} (hp : Resized pre)
    (hq : ∀ e ∈ quiet, e.pty? = some focusIn) (hsz : sz.sizes = true) (hr : r.replays = true) :
    Repaint.leads (pre ++ quiet ++ [sz, r]) = true ∧
      ∃ e ∈ pre ++ quiet ++ [sz, r], e.replays = true := by
  refine ⟨?_, r, by simp, hr⟩
  obtain ⟨front, rs, rfl, hf, hrs⟩ := hp
  obtain ⟨szr, szs, szt, szp⟩ := sizes_quiet hsz
  have written : ∀ e ∈ quiet, e.replays = false ∧ e.resizes = false ∧ e.restarts = false := by
    intro e mem
    have h := hq e mem
    cases e <;>
      first
      | exact ⟨rfl, rfl, rfl⟩
      | simp [Effect.pty?] at h
  have restarted : ∀ e ∈ rs, e.replays = false ∧ e.resizes = false := by
    intro e mem
    have h := hrs e mem
    cases e <;>
      first
      | exact ⟨rfl, rfl⟩
      | simp [Effect.restarts] at h
  have resized : ∀ e ∈ front, e.replays = false := by
    intro e mem
    have h := hf e mem
    cases e <;>
      first
      | rfl
      | simp [Effect.resizes] at h
  have unresized : ∀ e ∈ rs ++ (quiet ++ [sz]), e.resizes = false := by
    intro e mem
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | mem | rfl
    · exact (restarted e mem).2
    · exact (written e mem).2.1
    · exact szs
  have unrestarted : ∀ e ∈ quiet ++ [sz], e.restarts = false := by
    intro e mem
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact (written e mem).2.2
    · exact szt
  simp only [Repaint.leads, List.append_assoc]
  rw [List.takeWhile_append_of_pos fun e mem => by simp [resized e mem],
    List.takeWhile_append_of_pos fun e mem => by simp [(restarted e mem).1],
    List.takeWhile_append_of_pos fun e mem => by simp [(written e mem).1],
    show [sz, r].takeWhile (!·.replays) = [sz] by simp [szr, hr], List.dropWhile_append_of_pos hf,
    dropWhile_kept unresized, List.dropWhile_append_of_pos hrs, dropWhile_kept unrestarted,
    List.dropWhile_append_of_pos fun e mem => by simp [hq e mem]]
  simp [szp, hsz]

/-- Pty resizes, then restarts, then focus-in reports, then the size a repaint shows and that
repaint lead, whatever follows them. -/
theorem leads_shape_then {pre quiet rest : List (Effect Plan)} {sz r : Effect Plan}
    (hp : Resized pre) (hq : ∀ e ∈ quiet, e.pty? = some focusIn) (hsz : sz.sizes = true)
    (hr : r.replays = true) :
    Repaint.leads (pre ++ quiet ++ sz :: r :: rest) = true ∧
      ∃ e ∈ pre ++ quiet ++ sz :: r :: rest, e.replays = true := by
  have split : pre ++ quiet ++ sz :: r :: rest = pre ++ quiet ++ [sz, r] ++ rest := by simp
  obtain ⟨leads, e, mem, he⟩ := leads_shape hp hq hsz hr
  rw [split, Repaint.leads_append ⟨e, mem, he⟩]
  exact ⟨leads, e, List.mem_append_left _ mem, he⟩

/-- **An attach of a connection not yet attached asks nothing before its repaint but the pty's
resize, the restarts it owes, the focus-in report and the size the repaint shows**, before the
session ended, from a connection the session holds a record of, and asks that repaint. -/
theorem onMsg_attach_leads (s : State) (unended : s.ended = none) {c : Peer}
    (hc : s.client? c.id = some c) (mode : Mode) (cols rows : UInt32) (ha : c.attached = false) :
    Repaint.leads (onMsg s c (.attach mode cols rows)).2 = true ∧
      ∃ e ∈ (onMsg s c (.attach mode cols rows)).2, e.replays = true := by
  have clients' :
    (onMsg s c (.attach mode cols rows)).1.clients =
      Size.placed s.clients
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows,
          joined := Output.passes s.scan } := by
    rw [(onMsg_attach_fresh s c mode cols rows ha unended).1, (resizeOwned_frame _ _).1]
    rfl
  have typed : mode = .writable → (onMsg s c (.attach mode cols rows)).1.focused = true := fun hm =>
    focused_placed_writer s.clients clients' rfl ⟨c, client?_mem hc, rfl⟩ rfl hm
  rw [(onMsg_attach_fresh s c mode cols rows ha unended).1] at typed
  dsimp only at typed
  simp only [setClient_ended, unended] at typed
  unfold onMsg
  dsimp only
  simp only [ha, Bool.false_eq_true, ↓reduceIte, setClient_ended, unended]
  apply leads_shape_then (resizeOwned_resized _ _)
  · intro e mem
    unfold focusEffects at mem
    split at mem
    · rename_i h
      have hm : mode = .writable := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.1
      rw [List.mem_singleton] at mem
      subst mem
      rw [typed hm]
      rfl
    · cases mem
  · rfl
  · rfl

/-- **An attach of a connection not yet attached asks nothing before its repaint but the pty's
resize, the restarts it owes, the focus-in report and the size the repaint shows**; once the
session ended, it asks the size its repaint shows, then that repaint, first. -/
theorem step_first_leads (s : State) (id : Nat) (m : Msg)
    (first : Repaint.first (s.client? id) m = true) :
    Repaint.leads (step s (.msg id m)).2 = true := by
  cases m with
  | attach mode cols rows =>
    cases hc : s.client? id with
    | none => simp [Repaint.first, hc] at first
    | some c =>
      have fresh : c.attached = false := by simpa [Repaint.first, hc] using first
      have own := client?_id hc
      subst own
      rw [step_msg_some hc]
      cases he : s.ended with
      | none => exact (onMsg_attach_leads s he hc mode cols rows fresh).1
      | some e =>
        rw [onMsg_attach_ended s c mode cols rows fresh e he]
        simp [Repaint.leads, Effect.replays, Effect.resizes, Effect.restarts, Effect.pty?,
          Effect.sizes, Outbox.sized]
  | _ => simp [Repaint.first] at first

/-- **A chunk of output asks nothing but writes to the program's terminal and output frames.** -/
theorem ptyOut_writes_frames (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).2.all (fun e => e.pty?.isSome || e.isOutput) = true := by
  rw [step_ptyOut_effects, List.all_eq_true]
  dsimp only
  intro e mem
  rcases List.mem_append.mp mem with mem | mem
  · split at mem
    · cases mem
    · rw [List.mem_singleton] at mem
      subst mem
      rfl
  · obtain ⟨_, _, rfl⟩ := broadcast_output s _ _ e mem
    rfl

/-- **A presentation broadcast sends its bytes to the attached connections** (`Output.Sent`): the
same frames to each, in roster order, each nonempty and at most 64 KiB, and none cut within a
UTF-8 character or an OSC that fits one, but to each that attached while the scanner passed a
string (`Peer.joined`) the same frames of `after`. -/
theorem broadcast_sent (s : State) (bytes after : List UInt8) :
    Output.Sent s.clients bytes after (broadcast s bytes after) :=
  ⟨outFrames bytes, outFrames after, rfl, outFrames_frames bytes, outFrames_frames after⟩

/-- No output frames send no bytes. -/
theorem Output.sent_none {roster : List Peer} {effs : List (Effect Plan)} (h : effs = []) :
    Output.Sent roster [] [] effs :=
  ⟨[], [], by simp [h], ⟨rfl, by simp, by simp⟩, ⟨rfl, by simp, by simp⟩⟩

/-- **An ending sends the attached connections the bytes the scanner held**, which `finish`
releases, and no other output frame, but to each that attached while the scanner passed a string
what `finish` releases outside it. -/
theorem conclude_sent (s : State) (ending : Ending) (keep : Bool) :
    Output.Sent s.clients (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1
      ((conclude s ending keep).2.filter Effect.isOutput) := by
  have rest := ending_rest_no_output s.clients ending keep
  have flush :
    (broadcast s (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1).filter
        Effect.isOutput =
      broadcast s (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1 :=
    List.filter_eq_self.mpr fun e mem => by
      obtain ⟨_, _, rfl⟩ := broadcast_output _ _ _ e mem
      rfl
  rw [conclude_effects]
  dsimp only
  simp only [List.append_assoc] at rest ⊢
  rw [List.filter_append, rest, List.append_nil, flush]
  exact broadcast_sent _ _ _

/-- Once the session ended, an event that would end it sends the attached connections the bytes
the scanner held, as an ending does, and no other output frame. -/
theorem flushOnly_sent (s : State) :
    Output.Sent s.clients (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1
      ((flushOnly s).filter Effect.isOutput) := by
  have flush :
    (broadcast s (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1).filter
        Effect.isOutput =
      broadcast s (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1 :=
    List.filter_eq_self.mpr fun e mem => by
      obtain ⟨_, _, rfl⟩ := broadcast_output _ _ _ e mem
      rfl
  show
    Output.Sent s.clients _ _
      ((broadcast s (Mediation.finish s.scan).1 (Mediation.finish (Output.outside s.scan)).1).filter
        Effect.isOutput)
  rw [flush]
  exact broadcast_sent _ _ _

/-- A connection, a close, bytes the framer cannot read, a tick, an observation, a failed save and a
notification ask no output frame. -/
theorem step_quiet_output (s : State) (ev : Event) (message : ∀ id m, ev ≠ .msg id m)
    (output : ∀ chunk, ev ≠ .ptyOut chunk) (exited : ∀ o, ev ≠ .childExited o)
    (stopped : ∀ o, ev ≠ .stopped o) (signal : ∀ n, ev ≠ .signal n) :
    (step s ev).2.filter Effect.isOutput = [] := by
  have closing : ∀ i, ∀ e ∈ (closeClient s i).2, ¬e.isOutput = true := fun i e mem => by
    rcases closeClient_effects s i e mem with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Effect.isOutput]
  apply List.filter_eq_nil_iff.mpr
  cases ev
  case msg id m => exact absurd rfl (message id m)
  case ptyOut chunk => exact absurd rfl (output chunk)
  case childExited o => exact absurd rfl (exited o)
  case stopped o => exact absurd rfl (stopped o)
  case signal n => exact absurd rfl (signal n)
  case malformed i =>
    intro e mem
    cases hc : s.client? i with
    | none => simp [step_malformed_none s i hc] at mem
    | some c =>
      rw [step_malformed s i c hc] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [Effect.isOutput]
      · split at mem
        · cases mem
        · exact closing i e mem
  case closed i =>
    intro e mem
    change e ∈ (if s.ended.isSome then [] else (closeClient s i).2) at mem
    split at mem
    · cases mem
    · exact closing i e mem
  all_goals
    simp only [step, showSaves]
    repeat' split
  all_goals simp [Effect.isOutput]
  all_goals
    rintro _ _ _ _ rfl
    rfl

/-- **At every event that releases bytes, the output frames are those bytes** (`Output.released`),
the same frames to each attached connection, in frames that fit, but to each that attached while
the scanner passed a string the same frames of what the event releases outside it. -/
theorem step_sent (s : State) (ev : Event) (bytes after : List UInt8)
    (released : Output.released Mediation.feed Mediation.finish (s.vt, s.scan) ev = some bytes)
    (outside :
      Output.released Mediation.feed Mediation.finish (s.vt, Output.outside s.scan) ev =
        some after) :
    Output.Sent s.clients bytes after ((step s ev).2.filter Effect.isOutput) := by
  cases ev with
  | ptyOut chunk =>
    cases released
    cases outside
    rw [step_ptyOut_effects]
    dsimp only
    have quiet :
      (if (Mediation.feed s.vt s.scan chunk).replies.isEmpty || s.ended.isSome then []
            else [Effect.writePty (Mediation.feed s.vt s.scan chunk).replies]).filter
          Effect.isOutput =
        ([] : List (Effect Plan)) := by
      split <;> rfl
    have frames :
      ∀ after : List UInt8,
        (broadcast s (Mediation.feed s.vt s.scan chunk).visible after).filter Effect.isOutput =
          broadcast s (Mediation.feed s.vt s.scan chunk).visible after :=
      fun _ =>
      List.filter_eq_self.mpr fun e mem => by
        obtain ⟨_, _, rfl⟩ := broadcast_output s _ _ e mem
        rfl
    rw [List.filter_append, quiet, frames, List.nil_append]
    split
    · exact broadcast_sent s _ _
    · rename_i unjoined
      rw [broadcast_unjoined s _ _ (Mediation.feed s.vt (Output.outside s.scan) chunk).visible
          unjoined]
      exact broadcast_sent s _ _
  | childExited o =>
    cases released
    cases outside
    cases he : s.ended with
    | none =>
      rw [step_childExited_effects s o he]
      exact conclude_sent s _ _
    | some _ =>
      rw [step_ended_flush s _ (by simp [he]) rfl]
      exact flushOnly_sent s
  | stopped o =>
    cases released
    cases outside
    cases he : s.ended with
    | none =>
      rw [step_stopped_effects s o he]
      exact conclude_sent s _ _
    | some _ =>
      rw [step_ended_flush s _ (by simp [he]) rfl]
      exact flushOnly_sent s
  | signal n =>
    cases released
    cases outside
    cases he : s.ended with
    | none =>
      rw [step_signal_effects s n he]
      exact conclude_sent s _ _
    | some _ =>
      rw [step_ended_flush s _ (by simp [he]) rfl]
      exact flushOnly_sent s
  | msg id m => cases released
  | malformed id => cases released
  | _ =>
    cases released
    cases outside
    exact Output.sent_none (step_quiet_output s _ (by simp) (by simp) (by simp) (by simp) (by simp))

/-- A message's output frames go to its own connection alone. -/
theorem onMsg_frames_own (s : State) (c : Peer) (m : Msg) (to : Nat) (bytes : List UInt8) :
    Effect.send to (.output bytes) ∈ (onMsg s c m).2 → to = c.id := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize infoMsgs outputMsgs focusEffects
    dsimp only
    repeat' split
  all_goals simp +contextual [Outbox.sized]

/-- Effects whose output frames all go to the connection `id` ask only effects addressed to it
among their output frames. -/
theorem frames_only {id : Nat} {effs : List (Effect Plan)}
    (h : ∀ to bytes, Effect.send to (.output bytes) ∈ effs → to = id) :
    (effs.filter Effect.isOutput).all (Effect.only id) = true := by
  rw [List.all_eq_true]
  intro e mem
  rw [List.mem_filter] at mem
  obtain ⟨mem, out⟩ := mem
  cases e with
  | send to msg =>
    cases msg with
    | output bytes => simp [Effect.only, h to bytes mem]
    | _ => simp [Effect.isOutput] at out
  | _ => simp [Effect.isOutput] at out

/-- A close asks no output frame. -/
theorem closeClient_no_output (s : State) (id : Nat) :
    ∀ e ∈ (closeClient s id).2, e.isOutput = false := fun e mem => by
  rcases closeClient_effects s id e mem with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- **A message's output frames, and those of bytes its connection's framer cannot read, go to its
own connection alone.** -/
theorem step_msg_outputs_own (s : State) (id : Nat) (m : Msg) :
    ((step s (.msg id m)).2.filter Effect.isOutput).all (Effect.only id) = true ∧
      ((step s (.malformed id)).2.filter Effect.isOutput).all (Effect.only id) = true := by
  constructor
  · cases hc : s.client? id with
    | none => simp [step, hc]
    | some c =>
      simp only [step, hc]
      exact
        frames_only fun to bytes mem => (onMsg_frames_own s c m to bytes mem).trans (client?_id hc)
  · cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc, List.all_eq_true]
      intro e mem
      rw [List.mem_filter] at mem
      obtain ⟨mem, out⟩ := mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [Effect.isOutput] at out
      · split at mem
        · cases mem
        · simp [closeClient_no_output s id e mem] at out

/-- **A capture of the screen carries the screen's text**: from a connection the session holds a
record of that did not attach, its output frames' payloads, joined in order, are the screen's
text. -/
theorem step_screen_text (s : State) (id : Nat)
    (free : (State.client? s id).any (!·.attached) = true) :
    ((step s (.msg id .screen)).2.filterMap Effect.outputPayload).flatten =
      Render.screenText (State.terminal s) := by
  cases hc : State.client? s id with
  | none => simp [hc] at free
  | some c =>
    rw [hc, Option.any_some, Bool.not_eq_true'] at free
    rw [step_msg_some hc .screen, onMsg_screen s c free]
    unfold outputMsgs
    rw [List.filterMap_append, List.filterMap_map]
    have done :
      List.filterMap Effect.outputPayload [Effect.send (Plan := Plan) c.id Msg.done] = [] := rfl
    rw [done]
    simp [Function.comp_def, Effect.outputPayload, Frames.frames_flatten, State.terminal]

/-- **A capture of the history carries the history's text**: from a connection the session holds
a record of that did not attach, its output frames' payloads, joined in order, are the history's
text, the scrollback and then the screen. -/
theorem step_history_text (s : State) (id : Nat)
    (free : (State.client? s id).any (!·.attached) = true) :
    ((step s (.msg id .history)).2.filterMap Effect.outputPayload).flatten =
      Render.history (State.terminal s) := by
  cases hc : State.client? s id with
  | none => simp [hc] at free
  | some c =>
    rw [hc, Option.any_some, Bool.not_eq_true'] at free
    have answer :
      onMsg s c .history = (s, outputMsgs c.id (Render.history s.vt) ++ [.send c.id .done]) := by
      simp only [onMsg, free, Bool.false_eq_true, ↓reduceIte]
    rw [step_msg_some hc .history, answer]
    unfold outputMsgs
    rw [List.filterMap_append, List.filterMap_map]
    have done :
      List.filterMap Effect.outputPayload [Effect.send (Plan := Plan) c.id Msg.done] = [] := rfl
    rw [done]
    simp [Function.comp_def, Effect.outputPayload, Frames.frames_flatten, State.terminal]

/-- **An attached connection's capture is refused**: a capture of the screen or of the history from
a connection attached is answered with an error alone, so that every output frame an attached
connection is sent is the session's output or its repaint. -/
theorem step_capture_attached (s : State) (id : Nat)
    (attached : (State.client? s id).any (·.attached) = true) :
    (∃ why, (step s (.msg id .screen)).2 = [.send id (.err why)]) ∧
      ∃ why, (step s (.msg id .history)).2 = [.send id (.err why)] := by
  cases hc : State.client? s id with
  | none => simp [hc] at attached
  | some c =>
    rw [hc, Option.any_some] at attached
    have hid : c.id = id := client?_id hc
    rw [step_msg_some hc, step_msg_some hc]
    refine ⟨⟨"attached".toUTF8.toList, ?_⟩, ⟨"attached".toUTF8.toList, ?_⟩⟩ <;>
      simp only [onMsg, attached, ↓reduceIte, hid]

/-- **A resize from an attached connection asks nothing but the pty's resize and the restarts it
owes**: neither an output frame nor a repaint, whether or not its connection sizes the session. -/
theorem step_resize_attached (s : State) (id : Nat)
    (attached : (State.client? s id).any (·.attached) = true) (cols rows : UInt32) :
    (step s (.msg id (.resize cols rows))).2.all (fun e => e.resizes || e.restarts) = true := by
  cases hc : State.client? s id with
  | none => simp [hc] at attached
  | some c =>
    rw [hc, Option.any_some] at attached
    rw [step_msg_some hc, List.all_eq_true]
    simp only [onMsg, attached, ↓reduceIte]
    split
    · simp
    · exact (freshen_resizes _ _).quiet

/-! ## Whether a connection attached during a string -/

/-- Every record of the connection `id` that `s` holds says `j` of whether it attached while the
scanner passed a string (`Peer.joined`). -/
def JoinedAs (id : Nat) (j : Bool) (s : State) : Prop := ∀ c ∈ s.clients, c.id = id → c.joined = j

/-- Replacing the records of `c`'s identifier with `c`, which says what they say, keeps what they
say. -/
theorem setClient_joined {s : State} {c : Peer} {id : Nat} {j : Bool} (h : JoinedAs id j s)
    (hc : c.id = id → c.joined = j) : JoinedAs id j (s.setClient c) := by
  intro c' mem hid
  simp only [State.setClient, List.mem_map] at mem
  obtain ⟨c'', mem, rfl⟩ := mem
  by_cases e : (c''.id == c.id) = true
  · rw [ite_eq_left e] at hid ⊢
    exact hc hid
  · rw [ite_eq_right e] at hid ⊢
    exact h c'' mem hid

/-- Replacing the records of `c`'s identifier with `c` leaves every record of it saying what `c`
says. -/
theorem setClient_joined_self {s : State} {c : Peer} {id : Nat} {j : Bool} (hid : c.id = id)
    (hj : c.joined = j) : JoinedAs id j (s.setClient c) := by
  intro c' mem e
  simp only [State.setClient, List.mem_map] at mem
  obtain ⟨c'', mem, rfl⟩ := mem
  by_cases same : (c''.id == c.id) = true
  · rw [ite_eq_left same]
    exact hj
  · rw [ite_eq_right same] at e
    exact absurd (beq_iff_eq.mpr (e.trans hid.symm)) same

/-- A state whose records are another's says what the other says. -/
theorem joined_of_clients {s t : State} {id : Nat} {j : Bool} (e : t.clients = s.clients)
    (h : JoinedAs id j s) : JoinedAs id j t := by
  intro c mem
  rw [e] at mem
  exact h c mem

/-- A disconnect keeps what the records it leaves say. -/
theorem closeClient_joined {s : State} {id : Nat} {j : Bool} (h : JoinedAs id j s) (id' : Nat) :
    JoinedAs id j (closeClient s id').1 := by
  intro c mem hid
  rw [closeClient_clients, List.mem_filter] at mem
  exact h c mem.1 hid

/-- Making the connection whose record is `c`, which says what the records of its identifier say,
the one active last keeps what they say. -/
theorem freshen_joined {s : State} {c : Peer} {id : Nat} {j : Bool} (h : JoinedAs id j s)
    (hc : c.id = id → c.joined = j) : JoinedAs id j (freshen s c).1 := by
  intro c' mem hid
  rw [freshen_clients] at mem
  exact setClient_joined (c := { c with seq := s.nextSeq }) h hc c' mem hid

/-- Detaching every record keeps what every record says. -/
theorem detach_joined {s t : State} {id : Nat} {j : Bool} (h : JoinedAs id j s)
    (e : t.clients = s.clients.map fun c => { c with attached := false }) : JoinedAs id j t := by
  intro c mem hid
  rw [e] at mem
  obtain ⟨c', mem', rfl⟩ := List.mem_map.mp mem
  exact h c' mem' hid

/-- A message from another connection keeps what the records of `id` say. -/
theorem onMsg_joined_other {s : State} {c : Peer} {id : Nat} {j : Bool} (h : JoinedAs id j s)
    (other : c.id ≠ id) (m : Msg) : JoinedAs id j (onMsg s c m).1 := by
  unfold onMsg detachEvery controlResize resizeOwned resize
  dsimp only
  repeat' split
  all_goals
    first
    | exact h
    | exact setClient_joined h fun e => absurd e other
    | exact freshen_joined h fun e => absurd e other
    | exact detach_joined h rfl

/-- A message from the connection whose record is `c` leaves every record of it saying whether the
scanner passed a string when the message is its first attach (`Repaint.first`), and what `c` says
otherwise. -/
theorem onMsg_joined_self {s : State} {c : Peer} (h : JoinedAs c.id c.joined s) (m : Msg) :
    JoinedAs c.id (if Repaint.first (some c) m then Output.passes s.scan else c.joined)
      (onMsg s c m).1 := by
  cases m
  case attach mode cols rows =>
    cases ha : c.attached
    · have first : Repaint.first (some c) (.attach mode cols rows) = true := by
        simp [Repaint.first, ha]
      rw [ite_eq_left first]
      exact
        joined_of_clients (onMsg_attach_clients s c mode cols rows ha)
          (setClient_joined_self rfl rfl)
    · have first : Repaint.first (some c) (.attach mode cols rows) = false := by
        simp [Repaint.first, ha]
      rw [ite_eq_right (by simp [first])]
      unfold onMsg
      simp only [ha, ↓reduceIte]
      exact h
  all_goals
    rw [ite_eq_right (by simp [Repaint.first])]
    unfold onMsg detachEvery controlResize resizeOwned resize
    dsimp only
    repeat' split
    all_goals
      first
      | exact h
      | exact setClient_joined_self rfl rfl
      | exact freshen_joined h fun _ => rfl
      | exact detach_joined h rfl

/-- **Whether a connection attached during a string, after each event** (`Output.joinedAfter`), at
every state that holds its connections as a boot's trace does: at its first attach whether the
scanner passes a string, at a chunk of output what it said while the string goes on through the
chunk and false once the string ends, at an ending false, and otherwise what it said. -/
theorem step_joinedAs (s : State) (held : Held s) (ev : Event) {id : Nat} {c : Peer}
    (hc : s.client? id = some c) :
    JoinedAs id (Output.joinedAfter Mediation.feed (s.vt, s.scan) c ev) (step s ev).1 := by
  obtain rfl := client?_id hc
  have own : JoinedAs c.id c.joined s := fun r mem e => by
    rw [eq_of_id_eq held.1 mem (client?_mem hc) e]
  have kept :
    ∀ ev : Event,
      Output.continues Mediation.feed (s.vt, s.scan) ev = true →
        (∀ id' msg, ev ≠ .msg id' msg) →
        Output.joinedAfter Mediation.feed (s.vt, s.scan) c ev = c.joined := by
    intro ev cont notMsg
    cases ev
    case msg id' msg => exact absurd rfl (notMsg id' msg)
    all_goals simp only [Output.joinedAfter, cont, Bool.and_true]
  cases ev with
  | msg id' m =>
    simp only [Output.joinedAfter]
    by_cases same : id' = c.id
    · subst same
      simp only [beq_self_eq_true, Bool.true_and]
      rw [step_msg_some hc]
      exact onMsg_joined_self own m
    · have other : (id' == c.id && Repaint.first (some c) m) = false := by simp [same]
      rw [ite_eq_right (by simp [other])]
      unfold step
      dsimp only
      split
      · exact own
      · rename_i c0 hc0
        exact onMsg_joined_other own (fun e => same ((client?_id hc0).symm.trans e)) m
  | ptyOut chunk =>
    simp only [Output.joinedAfter]
    rw [Outside.continues_ptyOut]
    intro r mem e
    unfold step at mem
    dsimp only at mem
    split at mem
    · obtain ⟨r0, mem0, rfl⟩ := List.mem_map.mp mem
      show (r0.joined && _) = (c.joined && _)
      rw [own r0 mem0 e]
    · rename_i unjoined
      have cj : c.joined = false := by
        cases hj : c.joined
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨c, client?_mem hc, hj⟩) unjoined
      rw [cj, Bool.false_and, ← cj]
      exact own r mem e
  | childExited o =>
    simp only [Output.joinedAfter, Output.continues, Bool.and_false]
    intro r mem _
    rw [step_childExited_state, conclude_clients] at mem
    obtain ⟨r0, -, rfl⟩ := List.mem_map.mp mem
    rfl
  | stopped o =>
    simp only [Output.joinedAfter, Output.continues, Bool.and_false]
    intro r mem _
    have state :
      (step s (.stopped o)).1 =
        (conclude s (s.ended.getD (.program o, false)).1 (s.ended.getD (.program o, false)).2).1 :=
      rfl
    rw [state, conclude_clients] at mem
    obtain ⟨r0, -, rfl⟩ := List.mem_map.mp mem
    rfl
  | signal n =>
    simp only [Output.joinedAfter, Output.continues, Bool.and_false]
    intro r mem _
    rw [step_signal_state, conclude_clients] at mem
    obtain ⟨r0, -, rfl⟩ := List.mem_map.mp mem
    rfl
  | malformed id' =>
    rw [kept (.malformed id') rfl nofun]
    unfold step
    dsimp only
    split
    · exact own
    · exact closeClient_joined own id'
  | closed id' =>
    rw [kept (.closed id') rfl nofun]
    exact closeClient_joined own id'
  | connected id' =>
    rw [kept (.connected id') rfl nofun]
    unfold step
    dsimp only
    split
    · exact own
    · rename_i fresh
      intro r mem e
      rcases List.mem_append.mp mem with mem | mem
      · exact own r mem e
      · rw [List.mem_singleton] at mem
        subst mem
        exact absurd (List.any_eq_true.mpr ⟨c, client?_mem hc, by simp [← e]⟩) fresh
  | tick now =>
    rw [kept (.tick now) rfl nofun]
    unfold step
    dsimp only
    split <;> exact own
  | observed o =>
    rw [kept (.observed o) rfl nofun]
    exact own
  | notified d =>
    rw [kept (.notified d) rfl nofun]
    exact own
  | checkpointFailed =>
    rw [kept .checkpointFailed rfl nofun]
    exact own
  | checkpointSaved w =>
    rw [kept (.checkpointSaved w) rfl nofun]
    exact own
  | checkpointLate =>
    rw [kept .checkpointLate rfl nofun]
    exact own

/-- **A connection's record says whether it attached during a string as `Output.joinedAfter`
does**, at every state that holds its connections as a boot's trace does. -/
theorem step_joined (s : State) (held : Held s) (ev : Event) (id : Nat) :
    ∀ c c',
      s.client? id = some c →
        (step s ev).1.client? id = some c' →
        c'.joined = Output.joinedAfter Mediation.feed (s.vt, s.scan) c ev := by
  intro c c' hc hc'
  exact step_joinedAs s held ev hc c' (client?_mem hc') (client?_id hc')

/-- **Clients see the screen** (`ClientsSeeScreen`), booted or loaded from a handoff that holds its
connections as a boot's trace holds them (`Held`) and has not ended, as `Handoff.load` asks. -/
theorem clients_see_screen_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Held s)
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    ClientsSeeScreen State.boot load step State.client? State.peers State.terminal State.scanner
      Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
      Render.screenText Render.history := by
  intro o pre s reached ev id m chunk
  have held := reach_held loaded reached
  refine
    ⟨?_, step_first_leads s id m, ptyOut_writes_frames s chunk, step_sent s ev,
      step_joined s held ev id, (step_msg_outputs_own s id m).1, (step_msg_outputs_own s id m).2,
      step_screen_text s id, step_history_text s id, step_capture_attached s id,
      step_resize_attached s id⟩
  cases fresh : Trace.unended pre
  · simp only [Bool.cond_false]
    exact step_ended_repaints s (reach_ended fresh reached) ev
  · simp only [Bool.cond_true]
    exact step_repaints s held (reach_unended unended fresh reached) ev

/-- A transition that drops its repaints (`without Effect.replays`) answers a fresh session's
first attach with none. -/
theorem clients_see_screen_rejects_blank_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (without Effect.replays step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
        Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  obtain ⟨joined, -⟩ := connected_client_witness
  have reached :
    reach State.boot load (without Effect.replays step) (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1] =
      some (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1 := by
    rw [reach_boot, trace_states step (without Effect.replays step) fun _ _ => rfl]
  have owed := (h _ _ _ reached (.msg 1 (.attach .writable 80 24)) 0 .info []).1
  have unended : Trace.unended [Event.connected 1] = true := rfl
  simp only [Repaint.owed, joined, unended, Bool.cond_true] at owed
  cases hask :
    Size.ask (State.peers (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1)
      { id := 1 } false
      (Vt.Vt.colCount
          (State.terminal (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1),
        Vt.Vt.rowCount
          (State.terminal (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1))
      (.attach .writable 80 24) with
  | none => simp [Size.ask] at hask
  | some a =>
    obtain ⟨next, c', fresh'⟩ := a
    obtain ⟨-, attached⟩ := Size.ask_attach rfl hask
    simp only [↓reduceIte, Repaint.msgs, hask, attached, Bool.not_false, Bool.and_self,
      List.append_nil] at owed
    have repainted := List.mem_iff_append.mpr ⟨_, [], owed⟩
    simp [without, Effect.replays] at repainted

/-- A transition that also tells connection 0 that the program exited (`tellsAlways`) asks, at a
fresh session's chunk of output, an effect that is neither a write to the program nor an `output`
frame. -/
theorem clients_see_screen_rejects_told_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (tellsAlways step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history := by
  intro h
  have only :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl (.tick 0) 0 .info
        [0x41]).2.2.1
  simp [tellsAlways, Effect.pty?, Effect.isOutput] at only

/-- A transition that drops its rendered frames (`without Effect.rendered`) sends an attached
connection nothing of a chunk of output that releases a byte. -/
theorem clients_see_screen_rejects_drop_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (without Effect.rendered step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
        Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  obtain ⟨⟨c, joined, attached, inside⟩, plain⟩ := attached_output_witness
  have reached :
    reach State.boot load (without Effect.rendered step) (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24)]).1 := by
    rw [reach_boot, trace_states step (without Effect.rendered step) fun _ _ => rfl]
  obtain ⟨frames, outside, effects, ⟨whole, -⟩, -⟩ :=
    (h _ _ _ reached (.ptyOut [0x41]) 0 .info []).2.2.2.1 _ _ rfl rfl
  rw [plain] at whole
  obtain ⟨frame, framed⟩ : ∃ frame, frame ∈ frames := by
    cases frames with
    | nil => simp at whole
    | cons first _ => exact ⟨first, List.mem_cons_self⟩
  have sent :=
    (List.mem_flatMap (f := fun c : Peer =>
          (if c.joined then outside else frames).map fun frame =>
            (Effect.send c.id (.output frame) : Effect Plan))).mpr
      ⟨c, List.mem_filter.mpr ⟨joined, attached⟩, by
        rw [inside, ite_eq_right Bool.false_ne_true]
        exact List.mem_map_of_mem framed⟩
  rw [← effects] at sent
  simp [without, Effect.rendered] at sent

/-- A transition that asks its writes to the program before every other effect (`writesFirst`)
answers a first attach at 2 by 1, after the program asked for focus reports (`CSI ? 1004 h`), with
the focus-in report before the pty's resize. -/
theorem clients_see_screen_rejects_writes_first_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (writesFirst step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (writesFirst step) (.boot (Vt.Vt.init 1 1) [] [])
        [.ptyOut [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x34, 0x68], .connected 1] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.ptyOut [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x34, 0x68], .connected 1]).1 := by
    rw [reach_boot, trace_states step (writesFirst step) fun _ _ => rfl]
  have leads := (h _ _ _ reached (.tick 0) 1 (.attach .writable 2 1) []).2.1 (by decide +kernel)
  revert leads
  decide +kernel

/-- A transition that sends a message's `output` frames to every attached connection
(`broadcastsReplies`) sends the screen connection 2 captures to connection 1, attached beside it,
and none of it to connection 2. -/
theorem clients_see_screen_rejects_broadcast_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (broadcastsReplies State.peers step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
        Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (broadcastsReplies State.peers step) (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 1 1), .connected 2] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 1 1), .connected 2]).1 := by
    rw [reach_boot,
      trace_states step (broadcastsReplies State.peers step) fun _ ev => by cases ev <;> rfl]
  have own := (h _ _ _ reached (.tick 0) 2 .screen []).2.2.2.2.2.1
  revert own
  decide +kernel

/-- A transition that tells the attached connections that it dropped a connection
(`noticesDrops`) sends an `output` frame to connection 1, attached, when connection 2's bytes do
not decode. -/
theorem clients_see_screen_rejects_notice_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (noticesDrops State.peers step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
        Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (noticesDrops State.peers step) (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 1 1), .connected 2] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 1 1), .connected 2]).1 := by
    rw [reach_boot,
      trace_states step (noticesDrops State.peers step) fun _ ev => by cases ev <;> rfl]
  have own := (h _ _ _ reached (.tick 0) 2 .info []).2.2.2.2.2.2.1
  revert own
  decide +kernel

/-- A transition that answers a capture of the screen with nothing (`screenBare`) sends a fresh
session's first connection none of the screen's text, which has a line for the screen's one
row. -/
theorem clients_see_screen_rejects_bare_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (screenBare step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (screenBare step) (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] =
      some (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1 := by
    rw [reach_boot,
      trace_states step (screenBare step) fun _ ev => by
        cases ev with
        | msg _ m => cases m <;> rfl
        | _ => rfl]
  have shown := (h _ _ _ reached (.tick 0) 1 .info []).2.2.2.2.2.2.2.1 rfl
  have bare :
    ((screenBare step (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1
              (.msg 1 .screen)).2.filterMap
          Effect.outputPayload).flatten =
      [] :=
    rfl
  have screen :
    State.terminal (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1 =
      Vt.Vt.init 1 1 :=
    rfl
  rw [bare, screen] at shown
  have lines := Render.screenText_lines (Vt.Vt.init 1 1)
  rw [← shown, List.count_nil] at lines
  revert lines
  decide +kernel

/-- A transition that answers a capture of the history with nothing (`historyBare`) sends a fresh
session's first connection none of the history's text, which has a line for the screen's one
row. -/
theorem clients_see_screen_rejects_bare_history_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (historyBare step) State.client? State.peers State.terminal
        State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (historyBare step) (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] =
      some (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1 := by
    rw [reach_boot,
      trace_states step (historyBare step) fun _ ev => by
        cases ev with
        | msg _ m => cases m <;> rfl
        | _ => rfl]
  have shown := (h _ _ _ reached (.tick 0) 1 .info []).2.2.2.2.2.2.2.2.1 rfl
  have bare :
    ((historyBare step (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1
              (.msg 1 .history)).2.filterMap
          Effect.outputPayload).flatten =
      [] :=
    rfl
  have screen :
    State.terminal (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1 =
      Vt.Vt.init 1 1 :=
    rfl
  rw [bare, screen] at shown
  have lines := Render.history_lines (Vt.Vt.init 1 1)
  rw [← shown, List.count_nil] at lines
  revert lines
  decide +kernel

/-! ### A cut by size alone

What the kill of `cutsEvenly` sends: 60 KiB of text, which clients are shown as it is, and an
OSC 52 of 10 KiB, which they are shown whole (`feed_clip`), so that the first 64 KiB end within
the OSC (`clip_splits`). -/

/-- A letter from ground is shown as it is and leaves the scanner at ground. -/
theorem ground_letter (u w : Vt.Vt) :
    Mediation.Scan.ground.advance u w 0x41 = { scan := .ground, visible := [0x41] } := rfl

/-- Letters from ground are shown as they are and leave the scanner at ground. -/
theorem feed_letters (v : Vt.Vt) (n : Nat) :
    (Mediation.feed v .ground (List.replicate n 0x41)).visible = List.replicate n 0x41 ∧
      (Mediation.feed v .ground (List.replicate n 0x41)).scan = .ground := by
  induction n generalizing v with
  | zero => exact ⟨rfl, rfl⟩
  | succ n
    ih =>
    rw [List.replicate_succ, Mediation.Whole.feed_cons_visible, Mediation.Whole.feed_cons_scan,
      ground_letter]
    exact ⟨congrArg (0x41 :: ·) (ih _).1, (ih _).2⟩

/-- The payload of an OSC 52 that sets the clipboard to `n` letters holds no byte that ends or
cancels it. -/
theorem clip_plain (n : Nat) :
    ∀ b ∈ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41 : List UInt8),
      b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
  intro b hb
  rw [List.mem_append, List.mem_replicate] at hb
  rcases hb with hb | ⟨-, rfl⟩
  · revert b
    decide
  · decide

/-- An OSC 52 that sets the clipboard to `n` letters, from ground and within `holdCap`, is shown
whole. -/
theorem feed_clip (v : Vt.Vt) (n : Nat) (hn : n + 8 ≤ Mediation.holdCap) :
    (Mediation.feed v .ground
          ([0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) ++
            [0x07])).visible =
      [0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) ++ [0x07] := by
  have hnum :
    Stream.oscNumber ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) = some 52 := rfl
  have whole :=
    (Mediation.Whole.osc_whole_of v _ [Mediation.BEL] (clip_plain n) (Or.inl rfl)
        (by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
          omega)).2
  rw [Mediation.Whole.shownWhole_other _ fun h => by
      have := (Mediation.Whole.kind_title _).mp h
      rw [hnum] at this
      simp at this] at whole
  have sets :
    Mediation.clipSets ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) = true := by
    have tail :
      (List.replicate n (0x41 : UInt8)).all
          (fun b => 0x20 ≤ b && b < 0x7F && b != 0x3F || Mediation.formatEffector b) =
        true :=
      List.all_eq_true.mpr fun b hb => by
        rw [List.eq_of_mem_replicate hb]
        decide
    exact tail
  have shown :
    (Stream.oscVerdict ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41)).written =
      true := by
    simp only [Stream.oscVerdict, hnum, sets, ↓reduceIte]
    rfl
  have other :
    ¬(Stream.oscNumber ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) = some 0 ∨
        Stream.oscNumber ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) = some 2) := by
    rw [hnum]
    decide
  have plain :
    Mediation.shownPayload ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) =
      [0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41 := by
    simp only [Mediation.shownPayload, sets, ↓reduceIte]
    refine List.filter_eq_self.mpr fun b hb => ?_
    rw [List.mem_append, List.mem_replicate] at hb
    rcases hb with hb | ⟨-, rfl⟩
    · revert b
      decide
    · decide
  rw [Mediation.Whole.oscEnd_visible, ite_eq_right other, ite_eq_left shown, plain] at whole
  exact whole

/-- A transition that cuts the bytes a chunk of output sends every 64 KiB (`cutsEvenly`), at a
state with one connection, attached, and a chunk whose bytes are all released, more than one frame
and at most two, with a unit across the first cut, sends them with that cut. -/
theorem evenly_splits {s : State} {c : Peer} (alone : s.peers = [c]) (attached : c.attached = true)
    (inside : c.joined = false) {chunk after : List UInt8}
    (released : (Mediation.feed (State.terminal s) (State.scanner s) chunk).visible = chunk)
    (long : 65536 < chunk.length) (short : chunk.length ≤ 131072)
    (splits : Output.Splits chunk 65536) :
    ¬Output.Sent (State.peers s) (Mediation.feed (State.terminal s) (State.scanner s) chunk).visible
        after ((cutsEvenly State.peers step s (.ptyOut chunk)).2.filter Effect.isOutput) := by
  rintro ⟨frames', joined', effects, ⟨-, -, cuts⟩, -⟩
  have shown : (Mediation.feed s.vt s.scan chunk).visible = chunk := released
  have sentTo :
    (((step s (.ptyOut chunk)).2.filter (Effect.only c.id)).filterMap
          Effect.outputPayload).flatten =
      chunk := by
    rw [step_ptyOut_effects]
    dsimp only
    rw [shown, List.filter_append]
    have quiet :
      (if (Mediation.feed s.vt s.scan chunk).replies.isEmpty || s.ended.isSome then []
            else [Effect.writePty (Plan := Plan) (Mediation.feed s.vt s.scan chunk).replies]).filter
          (Effect.only c.id) =
        [] := by
      split <;> rfl
    have full : chunk.isEmpty = false := by
      cases chunk with
      | nil => simp at long
      | cons _ _ => rfl
    have clients : s.clients = [c] := alone
    rw [quiet, List.nil_append]
    unfold broadcast outFrames
    have keep : ∀ l : List (List UInt8), l.filter (fun _ => true) = l := fun _ =>
      List.filter_eq_self.mpr fun _ _ => rfl
    simp [full, clients, attached, inside, Effect.only, Effect.outputPayload, List.filter_map,
      List.filterMap_map, Function.comp_def, keep, Frames.frames_flatten]
  have wrong :
    (cutsEvenly State.peers step s (.ptyOut chunk)).2.filter Effect.isOutput =
      (evenly chunk).map fun frame => Effect.send c.id (.output frame) := by
    simp only [cutsEvenly, alone, List.filter_cons_of_pos attached, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [sentTo, List.filter_append, List.filter_filter]
    have keep : ∀ l : List (List UInt8), l.filter (fun _ => true) = l := fun _ =>
      List.filter_eq_self.mpr fun _ _ => rfl
    have drop : ∀ l : List (Effect Plan), l.filter (fun _ => false) = [] := fun _ =>
      List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true
    simp [Effect.isOutput, List.filter_map, Function.comp_def, keep, drop]
  rw [wrong, alone, List.filter_cons_of_pos attached, List.filter_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, inside, ite_eq_right Bool.false_ne_true] at effects
  have same : evenly chunk = frames' :=
    (List.map_inj_right fun x y h => by simpa using h).mp effects
  rw [released, ← same] at cuts
  have two : (evenly chunk).length = 2 := by
    simp only [evenly, List.length_map, List.length_range]
    omega
  have first : ((evenly chunk).take 1).flatten.length = 65536 := by
    simp only [evenly, ← List.map_take, List.take_range]
    rw [Nat.min_eq_left (by omega)]
    simp only [List.range_one, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Nat.zero_mul, List.drop_zero, List.length_take]
    omega
  exact
    cuts 1 (by decide)
      (by
        rw [two]; decide)
      (first ▸ splits)

/-- Text of `a` letters and then an OSC 52 that sets the clipboard to `n` letters are
`a + n + 8` bytes. -/
theorem clip_length (a n : Nat) :
    (List.replicate a (0x41 : UInt8) ++
          ([0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) ++
            [0x07])).length =
      a + n + 8 := by
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Text of `a` letters and then an OSC 52 that sets the clipboard to `n` letters, within
64 KiB, are cut within the OSC by a cut past the text and before the OSC's end. -/
theorem clip_splits {a n k : Nat} (past : a < k) (before : k < a + n + 8) (fits : n + 8 ≤ 65536) :
    Output.Splits
      (List.replicate a 0x41 ++
        ([0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) ++ [0x07]))
      k := by
  have osc :
    ([0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n (0x41 : UInt8)) ++
          [0x07]).length =
      n + 8 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  refine
    ⟨a, [0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate n 0x41) ++ [0x07], past,
      by
      rw [osc]; omega, ?_,
      Or.inr
        ⟨_, [0x07], rfl, by
          rw [osc]; omega, clip_plain n, Or.inl rfl⟩⟩
  rw [List.drop_left' List.length_replicate]
  exact List.prefix_refl _

/-- A transition that cuts the bytes a chunk of output sends every 64 KiB (`cutsEvenly`) sends a
booted session's one connection, attached, 60 KiB of text and a 10 KiB OSC 52 in two frames, the
cut between them 4 KiB into the OSC. -/
theorem clients_see_screen_rejects_even_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (cutsEvenly State.peers step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
        Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (cutsEvenly State.peers step) (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24)]).1 := by
    rw [reach_boot, trace_states step (cutsEvenly State.peers step) fun _ ev => by cases ev <;> rfl]
  obtain ⟨c, alone, attached, inside⟩ := attached_alone
  refine
    evenly_splits alone attached inside ?_
      (by
        rw [clip_length]; decide)
      (by
        rw [clip_length]; decide)
      (clip_splits (by decide) (by decide) (by decide))
      ((h _ _ _ reached
            (.ptyOut
              (List.replicate 61440 0x41 ++
                ([0x1B, 0x5D] ++ ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate 10232 0x41) ++
                  [0x07])))
            0 .info []).2.2.2.1
        _ _ rfl rfl)
  rw [attached_witness_ground, Mediation.Whole.feed_append_visible, (feed_letters _ _).1,
    (feed_letters _ _).2, feed_clip _ _ (by decide)]

/-- A machine whose records never show a connection that attached while the scanner passed a string
(`Machine.ungated`) shows connection 1, attaching just after a sixel image began, as inside it. -/
theorem clients_see_screen_rejects_ungated_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load step
        (fun s id => ((State.peers s).map fun c => { c with joined := false }).find? (·.id == id))
        (fun s => (State.peers s).map fun c => { c with joined := false }) State.terminal
        State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load step (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .ptyOut [0x1B, 0x50, 0x71]] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .ptyOut [0x1B, 0x50, 0x71]]).1 :=
    reach_boot ..
  have joined :=
    (h _ _ _ reached (.msg 1 (.attach .writable 80 24)) 1 .info []).2.2.2.2.1 { id := 1 }
      { id := 1, attached := true, seq := 1 } rfl rfl
  revert joined
  decide +kernel

/-- A machine that sends a connection that attached while the scanner passed a string the output
frames of a connection inside it (`Machine.joinersRaw`) sends connection 2, attached read-only
just after a sixel image began, a byte of the image, which a connection outside it is not
shown. -/
theorem clients_see_screen_rejects_raw_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load (joinersRaw State.peers step) State.client? State.peers
        State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
        Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (joinersRaw State.peers step) (.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24), .ptyOut [0x1B, 0x50, 0x71], .connected 2,
          .msg 2 (.attach .readOnly 80 24)] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24), .ptyOut [0x1B, 0x50, 0x71],
              .connected 2, .msg 2 (.attach .readOnly 80 24)]).1 := by
    rw [reach_boot, trace_states step (joinersRaw State.peers step) fun _ ev => by cases ev <;> rfl]
  obtain ⟨frames, outside, effects, -, whole, fit, -⟩ :=
    (h _ _ _ reached (.ptyOut [0x7E]) 0 .info []).2.2.2.1 _ _ rfl rfl
  have dropped :
    (Mediation.feed
          (State.terminal
            (trace step (State.boot (Vt.Vt.init 1 1) [] [])
                [.connected 1, .msg 1 (.attach .writable 80 24), .ptyOut [0x1B, 0x50, 0x71],
                  .connected 2, .msg 2 (.attach .readOnly 80 24)]).1)
          (Output.outside
            (State.scanner
              (trace step (State.boot (Vt.Vt.init 1 1) [] [])
                  [.connected 1, .msg 1 (.attach .writable 80 24), .ptyOut [0x1B, 0x50, 0x71],
                    .connected 2, .msg 2 (.attach .readOnly 80 24)]).1))
          [0x7E]).visible =
      [] := by
    decide +kernel
  rw [dropped] at whole
  have none : outside = [] := by
    cases outside with
    | nil => rfl
    | cons frame rest =>
      have ne := (fit frame List.mem_cons_self).1
      simp only [List.flatten_cons, List.append_eq_nil_iff] at whole
      exact absurd whole.1 ne
  have roster :
    (State.peers
            (trace step (State.boot (Vt.Vt.init 1 1) [] [])
                [.connected 1, .msg 1 (.attach .writable 80 24), .ptyOut [0x1B, 0x50, 0x71],
                  .connected 2, .msg 2 (.attach .readOnly 80 24)]).1).filter
        (·.attached) =
      [{ id := 1, attached := true, seq := 1 },
        { id := 2, attached := true, mode := .readOnly, seq := 2, joined := true }] :=
    rfl
  have sent :
    ((joinersRaw State.peers step
                (trace step (State.boot (Vt.Vt.init 1 1) [] [])
                    [.connected 1, .msg 1 (.attach .writable 80 24), .ptyOut [0x1B, 0x50, 0x71],
                      .connected 2, .msg 2 (.attach .readOnly 80 24)]).1
                (.ptyOut [0x7E])).2.filter
            Effect.isOutput).any
        (Effect.only 2) =
      true := by
    decide +kernel
  rw [effects, roster, none] at sent
  simp [Effect.only] at sent

/-- A transition that also sends a connection attached a redraw of the screen in an output frame
at its resize (`redrawsResizes`) asks more than the pty's resize when connection 1, attached to a
fresh session, resizes. -/
theorem clients_see_screen_rejects_redraw_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load
        (redrawsResizes State.client? State.terminal Render.screenText step) State.client?
        State.peers State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize
        Mediation.feed Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (redrawsResizes State.client? State.terminal Render.screenText step)
        (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 80 24)] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24)]).1 := by
    rw [reach_boot,
      trace_states step (redrawsResizes State.client? State.terminal Render.screenText step)
        fun _ _ => rfl]
  have attached :
    (State.client?
            (trace step (State.boot (Vt.Vt.init 1 1) [] [])
                [.connected 1, .msg 1 (.attach .writable 80 24)]).1
            1).any
        (·.attached) =
      true := by
    decide +kernel
  have only := (h _ _ _ reached (.tick 0) 1 .info []).2.2.2.2.2.2.2.2.2.2 attached 100 30
  simp [redrawsResizes, attached, Effect.resizes, Effect.restarts] at only

/-- A transition that answers an attached connection's capture of the screen with the screen's text
in an output frame (`capturesAttached`) answers connection 1, attached to a fresh session, with
more than an error. -/
theorem clients_see_screen_rejects_attached_capture_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬ClientsSeeScreen State.boot load
        (capturesAttached State.client? State.terminal Render.screenText step) State.client?
        State.peers State.terminal State.scanner Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize
        Mediation.feed Mediation.finish Replay.start Render.screenText Render.history := by
  intro h
  have reached :
    reach State.boot load (capturesAttached State.client? State.terminal Render.screenText step)
        (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 80 24)] =
      some
        (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24)]).1 := by
    rw [reach_boot,
      trace_states step (capturesAttached State.client? State.terminal Render.screenText step)
        fun _ _ => rfl]
  have attached :
    (State.client?
            (trace step (State.boot (Vt.Vt.init 1 1) [] [])
                [.connected 1, .msg 1 (.attach .writable 80 24)]).1
            1).any
        (·.attached) =
      true := by
    decide +kernel
  obtain ⟨⟨why, refused⟩, -⟩ := (h _ _ _ reached (.tick 0) 1 .info []).2.2.2.2.2.2.2.2.2.1 attached
  simp [capturesAttached, attached] at refused

end Linger.Session
