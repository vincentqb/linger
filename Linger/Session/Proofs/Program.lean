module

import all Linger.Session.CoreCode
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Ending
import all Linger.Session.Proofs.Session
import Linger.Session.Proofs.Machine
import all Terminal.CoreCode.Vt
import Terminal.Proofs.Vt.State
public import Linger.Session.CoreSpec

/-! # The screen is the program's output, and the program hears exactly what it is owed

Every event leaves the screen and the terminal's scanner as `Mediated.after` gives them: a chunk
of the program's output feeds both, an ending returns the scanner to ground, and any other event
resizes the screen at each size it asks the pty, in order (`screen_is_output_holds`). At every
state a daemon runs, each event writes the program's terminal exactly what `Hears.owed` gives:
a writer's input, the focus reports the program asked for and the answers to its queries
(`program_hears_exactly_holds`).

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
  · have moved :
      resize r cols rows =
        ({ r with
            vt := r.vt.resize cols.toNat rows.toNat, dirty := true },
          [.resizePty (UInt32.ofNat (Vt.clampDim cols.toNat))
              (UInt32.ofNat (Vt.clampDim rows.toNat))]) :=
      ite_eq_right same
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
    simp only [List.filterMap_cons, List.filterMap_nil, Effect.ptySize, uc, ur, resizedAt,
      List.foldl_cons, List.foldl_nil, resize_clampDim]

/-- A resize on behalf of a record leaves the terminal resized at the size it asks the pty. -/
theorem resizeOwned_mediated (r : State) (c : Client) :
    (resizeOwned r c).1.vt = resizedAt r.vt ((resizeOwned r c).2.filterMap Effect.ptySize) ∧
      (resizeOwned r c).1.scan = r.scan := by
  unfold resizeOwned
  cases (c.sizes && (sizeOwner r).any (·.id == c.id))
  · exact ⟨rfl, rfl⟩
  · exact resize_mediated r c.cols c.rows

/-- A control resize leaves the terminal resized at the size it asks the pty. -/
theorem controlResize_mediated (s : State) (c : Client) (cols rows : UInt32) :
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

/-- A message other than an attach or a resize leaves the terminal as it was. -/
theorem onMsg_vt_quiet (s : State) (c : Client) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows)
    (resize : ∀ cols rows, m ≠ .resize cols rows) : (onMsg s c m).1.vt = s.vt := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  case resize cols rows => exact absurd rfl (resize cols rows)
  all_goals
    unfold onMsg
    dsimp only
    repeat' split
    all_goals rfl

/-- **Each message leaves the terminal resized at each size it asks the pty**, in order. -/
theorem onMsg_mediated (s : State) (c : Client) (m : Msg) :
    (onMsg s c m).1.vt = resizedAt s.vt ((onMsg s c m).2.filterMap Effect.ptySize) := by
  cases m with
  | attach mode cols rows =>
    cases ha : c.attached
    · obtain ⟨state, sizes⟩ := onMsg_attach_fresh s c mode cols rows ha
      rw [state, sizes]
      exact (resizeOwned_mediated _ _).1
    · rw [onMsg_attach_already s c mode cols rows ha]
      rfl
  | resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · exact (resizeOwned_mediated _ _).1
    · split
      · rfl
      · exact (controlResize_mediated _ _ _ _).1
  | _ =>
    rw [ptySizes_nil fun cols rows mem => ?_]
    · exact onMsg_vt_quiet s c _ (by simp) (by simp)
    · obtain ⟨mode, w, h, which, -⟩ := onMsg_resizePty_source s c _ cols rows mem
      rcases which with h | h <;> cases h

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

/-- A close leaves the scanner as it was. -/
theorem closeClient_scan (s : State) (id : Nat) : (closeClient s id).1.scan = s.scan := by
  unfold closeClient
  dsimp only
  split <;> rfl

/-- **Each event leaves the screen and the scanner as `Mediated.after` gives them.** -/
theorem step_mediated (s : State) (ev : Event) :
    ((step s ev).1.terminal, (step s ev).1.scanner) =
      Mediated.after Vt.Vt.feed Vt.Vt.resize Mediation.feed (s.terminal, s.scanner) (step s ev).2
        ev := by
  have quiet :
    ∀ ev : Event,
      (∀ id chunk, ev ≠ .bytes id chunk) → (step s ev).2.filterMap Effect.ptySize = [] :=
    fun ev other =>
    ptySizes_nil fun cols rows mem => by
      obtain ⟨id, chunk, -, h, -⟩ := step_resizePty_source s ev cols rows mem
      exact other id chunk h
  cases ev with
  | ptyOut chunk =>
    show ((step s (.ptyOut chunk)).1.vt, (step s (.ptyOut chunk)).1.scan) = _
    rw [step_ptyOut_vt, step_ptyOut_scan]
    rfl
  | childExited outcome =>
    show (s.vt, (step s (.childExited outcome)).1.scan) = _
    rw [step_childExited_scan]
    rfl
  | stopped outcome =>
    show (s.vt, (conclude s (.program outcome) false).1.scan) = _
    simp only [conclude, Terminal.Mediation.finish]
    rfl
  | signal signal =>
    show (s.vt, (conclude s (.saved signal) true).1.scan) = _
    simp only [conclude, Terminal.Mediation.finish]
    rfl
  | bytes id
    chunk =>
    show _ = (resizedAt s.vt ((step s (.bytes id chunk)).2.filterMap Effect.ptySize), s.scan)
    cases hc : s.client? id with
    | none => simp [step, hc, State.terminal, State.scanner]
    | some c =>
      cases hfail : (c.decoder.feed chunk).1.errored
      · rw [step_bytes_read hc hfail]
        obtain ⟨v, sc⟩ :=
          feedMsgs_mediated id (c.decoder.feed chunk).2
            (s.setClient
              { c with
                decoder := (c.decoder.feed chunk).1, answered := false })
            [] s.vt s.scan rfl rfl
        exact Prod.ext v sc
      · rw [step_bytes_failed hc hfail]
        rw [ptySizes_nil fun cols rows mem => by
            rcases List.mem_cons.mp mem with h | h
            · cases h
            · exact closeClient_unsized s id cols rows h]
        exact Prod.ext (closeClient_vt s id) (closeClient_scan s id)
  | closed
    id =>
    show
      ((closeClient s id).1.vt, (closeClient s id).1.scan) =
        (resizedAt s.vt ((step s (.closed id)).2.filterMap Effect.ptySize), s.scan)
    rw [closeClient_vt, closeClient_scan, quiet _ (by simp)]
    rfl
  | connected
    id =>
    show _ = (resizedAt s.vt ((step s (.connected id)).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp)]
    show ((step s (.connected id)).1.vt, (step s (.connected id)).1.scan) = (s.vt, s.scan)
    simp only [step]
    split
    · rfl
    · split <;> rfl
  | tick
    now =>
    show _ = (resizedAt s.vt ((step s (.tick now)).2.filterMap Effect.ptySize), s.scan)
    rw [quiet _ (by simp)]
    show ((step s (.tick now)).1.vt, (step s (.tick now)).1.scan) = (s.vt, s.scan)
    simp only [step]
    split <;> rfl
  | observed observation => rfl
  | checkpointFailed => rfl
  | notified datagram => rfl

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

/-- A message other than an input or an attach writes the program nothing. -/
theorem onMsg_no_write (s : State) (c : Client) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows) (input : ∀ bytes, m ≠ .input bytes)
    (bytes : List UInt8) : Effect.writePty bytes ∉ (onMsg s c m).2 := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  case input b => exact absurd rfl (input b)
  all_goals
    unfold onMsg controlResize resizeOwned resize infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp

/-- An event other than a read, a close or a chunk of output writes the program nothing. -/
theorem step_no_write (s : State) (ev : Event) (read : ∀ id chunk, ev ≠ .bytes id chunk)
    (close : ∀ id, ev ≠ .closed id) (output : ∀ chunk, ev ≠ .ptyOut chunk) (bytes : List UInt8) :
    Effect.writePty bytes ∉ (step s ev).2 := by
  cases ev
  case bytes id chunk => exact absurd rfl (read id chunk)
  case closed id => exact absurd rfl (close id)
  case ptyOut chunk => exact absurd rfl (output chunk)
  all_goals
    simp only [step, conclude, broadcast, outputMsgs]
    repeat' split
  all_goals simp

/-- What one message of a read writes the program, as `Hears.msgs` reads it, from the rights `r`
of the connection that sent it, to a program that asked for focus reports when `events` says,
when `others` says whether another connection can type. -/
def Hears.one (events others : Bool) (r : Rights) : Msg → List (List UInt8)
  | .input bytes => if r.mode == .readOnly then [] else [bytes]
  | .attach asked _ _ =>
    if r.attached then [] else if events && !others && asked == .writable then [focusIn] else []
  | _ => []

/-- What `Hears.msgs` reads of a read's messages is the first message's own writes, then the
rest's, from the rights the size rule's reading of the first leaves, and nothing after a message
that ends what its read does. -/
theorem Hears.msgs_ask (roster : List Client) (events others : Bool) (v : Client)
    (fresh answered : Bool) (size : Nat × Nat) (m : Msg) (rest : List Msg) :
    Hears.msgs events others (Rights.of v) (m :: rest) =
      Hears.one events others (Rights.of v) m ++
        (Size.ask roster v fresh answered size m).elim []
          (fun a => Hears.msgs events others (Rights.of a.2.1) rest) := by
  cases m with
  | attach mode cols rows =>
    cases ha : v.attached <;> simp [Hears.msgs, Hears.one, Size.ask, Rights.of, ha]
  | resize cols rows =>
    cases ha : v.attached <;> cases answered <;>
      simp [Hears.msgs, Hears.one, Size.ask, Rights.of, ha]
  | kill => cases hm : v.mode <;> simp [Hears.msgs, Hears.one, Size.ask, Rights.of, hm]
  | detachAll =>
    cases hm : v.mode <;> cases ha : v.attached <;>
      simp [Hears.msgs, Hears.one, Size.ask, Rights.of, hm, ha]
  | _ => simp [Hears.msgs, Hears.one, Size.ask]

/-- With the connection's record unattached in its place, someone can type exactly when another
connection can. -/
theorem focused_placed (roster : List Client) {r : State} {real : Client} {id : Nat}
    (clients : r.clients = Size.placed roster real) (hid : real.id = id)
    (ha : real.attached = false) : r.focused = Hears.others roster id := by
  subst hid
  simp only [State.focused, Hears.others, clients, Size.placed, List.any_map]
  congr 1
  funext b
  by_cases hb : b.id = real.id <;> simp [hb, ha, Bool.and_assoc]

/-- With an attached writer's record in the connection's place, someone can type. -/
theorem focused_placed_writer (roster : List Client) {r : State} {c : Client} {id : Nat}
    (clients : r.clients = Size.placed roster c) (hid : c.id = id) (held : ∃ b ∈ roster, b.id = id)
    (ha : c.attached = true) (hm : c.mode = .writable) : r.focused = true := by
  obtain ⟨b, mem, hb⟩ := held
  simp only [State.focused, clients, Size.placed, List.any_map, List.any_eq_true]
  exact ⟨b, mem, by simp [hb, hid, ha, hm]⟩

/-- An attach of a connection not yet attached writes the program only the focus report it
owes. -/
theorem onMsg_attach_pty (r : State) (c : Client) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) :
    (onMsg r c (.attach mode cols rows)).2.filterMap Effect.pty? =
      (focusEffects (mode == .writable) r.focused (onMsg r c (.attach mode cols rows)).1).filterMap
        Effect.pty? := by
  let c' : Client :=
    { c with
      attached := true, mode, seq := r.attachSeq, cols, rows }
  let s1 : State :=
    { r.setClient c' with
      attachSeq := r.attachSeq + 1, lookSeq := r.outSeq, asking := false, notice := none,
      finished := none, unseenLines := false }
  have resized : ∀ bytes, Effect.writePty bytes ∉ (resizeOwned s1 c').2 := fun bytes mem => by
    simpa [Effect.resizes] using resizeOwned_effects s1 c' _ mem
  rw [(onMsg_attach_fresh r c mode cols rows h).1]
  unfold onMsg
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  show
    ((resizeOwned s1 c').2 ++ focusEffects (mode == .writable) r.focused (resizeOwned s1 c').1 ++
            _ ++
            _).filterMap
        Effect.pty? =
      (focusEffects (mode == .writable) r.focused (resizeOwned s1 c').1).filterMap Effect.pty?
  rw [pty_quiet_right, pty_quiet_right, pty_quiet_left resized]
  · simp
  · intro bytes
    split <;> simp

section Messages

variable {roster : List Client} {id : Nat} {v : Client} {fresh answered : Bool} {r : State}
  {real : Client}

/-- **Each message writes the program what `Hears.one` reads of it**: a writer's input, and the
focus report an attach of a writer owes when nobody else could type. -/
theorem onMsg_hears (t : ReadTracks roster id v fresh answered r real) (m : Msg) :
    (onMsg r real m).2.filterMap Effect.pty? =
      Hears.one r.vt.getModes.focusEvents (Hears.others roster id) (Rights.of v) m := by
  cases m with
  | input bytes =>
    simp only [onMsg, Hears.one, Rights.of, t.mode]
    by_cases hm : (v.mode == Mode.readOnly) = true <;> simp [hm, Effect.pty?]
  | attach mode cols rows =>
    cases ha : v.attached
    · have hra : real.attached = false := t.attached.trans ha
      have before : r.focused = Hears.others roster id :=
        focused_placed roster t.clients t.realId hra
      have modes : (onMsg r real (.attach mode cols rows)).1.vt.getModes = r.vt.getModes :=
        onMsg_vt_preserves (P := fun vt => vt.getModes = r.vt.getModes) (fun _ _ _ h => h) _ rfl
      have clients' :
        (onMsg r real (.attach mode cols rows)).1.clients =
          Size.placed roster
            { real with
              attached := true, mode, seq := r.attachSeq, cols, rows } := by
        rw [(onMsg_attach_fresh r real mode cols rows hra).1, (resizeOwned_frame _ _).1]
        exact t.setClient t.realId
      rw [onMsg_attach_pty r real mode cols rows hra]
      unfold focusEffects
      rw [before, modes]
      cases mode
      · rw [focused_placed_writer roster clients' t.realId t.held rfl rfl]
        cases r.vt.getModes.focusEvents <;> cases Hears.others roster id <;>
          simp [Hears.one, Rights.of, ha, Effect.pty?, focusReport, focusIn]
      · simp [Hears.one, Rights.of, ha]
    · rw [onMsg_attach_already r real mode cols rows (t.attached.trans ha)]
      simp [Hears.one, Rights.of, ha, Effect.pty?]
  | _ =>
    rw [pty_nil (onMsg_no_write r real _ (by simp) (by simp))]
    rfl

end Messages

/-- **A read's messages write the program what `Hears.msgs` reads of them**, after what its
effects so far wrote, from records that follow the size rule's reading while nothing asked the
connection's close or the daemon's exit, at a terminal whose modes are `modes`. -/
theorem feedMsgs_hears (roster : List Client) (id : Nat) (modes : Vt.Modes) :
    ∀ (msgs : List Msg) (v : Client) (fresh answered : Bool) (r : State) (acc : List (Effect Plan))
      (real : Client),
      ReadTracks roster id v fresh answered r real →
        r.vt.getModes = modes →
        Effect.close id ∉ acc →
        Effect.exit ∉ acc →
        (feedMsgs id msgs (r, acc)).2.filterMap Effect.pty? =
          acc.filterMap Effect.pty? ++
            Hears.msgs modes.focusEvents (Hears.others roster id) (Rights.of v) msgs
  | [], _, _, _, _, _, _, _, _, _, _ => by simp [feedMsgs, Hears.msgs]
  | m :: rest, v, fresh, answered, r, acc, real, t, hm, hclose, hexit => by
    have split : feedMsgs id (m :: rest) (r, acc) = feedMsgs id rest (feedMsgs id [m] (r, acc)) :=
      feedMsgs_append id [m] rest (r, acc)
    have one := onMsg_hears t m
    rw [hm] at one
    rw [split, feedMsgs_one id m (r, acc) hclose hexit t.found,
      Hears.msgs_ask roster _ _ v fresh answered (r.vt.colCount, r.vt.rowCount) m rest, ← one]
    dsimp only
    have answers := onMsg_tracks t m
    cases hask : Size.ask roster v fresh answered (r.vt.colCount, r.vt.rowCount) m with
    | none =>
      rw [hask] at answers
      obtain ⟨-, -, closed⟩ := answers
      rw [feedMsgs_after_close id rest _ (List.mem_append_right _ closed)]
      simp [List.filterMap_append]
    | some a =>
      obtain ⟨next, v', fresh', answered'⟩ := a
      rw [hask] at answers
      obtain ⟨-, -, nclose, nexit, real', t'⟩ := answers
      have modes' : (onMsg r real m).1.vt.getModes = modes :=
        onMsg_vt_preserves (P := fun vt => vt.getModes = modes) (fun _ _ _ h => h) m hm
      rw [feedMsgs_hears roster id modes rest v' fresh' answered' (onMsg r real m).1
          (acc ++ (onMsg r real m).2) real' t' modes' (by simp [hclose, nclose])
          (by simp [hexit, nexit])]
      simp [List.filterMap_append, List.append_assoc]

/-- At a state that holds one record under each identifier, someone can type exactly when the
connection `id`'s record `c` can, or another connection can. -/
theorem focused_split {s : State} {id : Nat} {c : Client} (nodup : (s.clients.map (·.id)).Nodup)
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

/-- **A close writes the program the report its connection owes as it leaves** (`Hears.left`), at
a state that holds one record under each identifier. -/
theorem closeClient_hears (s : State) (id : Nat) (nodup : (s.clients.map (·.id)).Nodup) :
    (closeClient s id).2.filterMap Effect.pty? =
      (s.client? id).elim []
        (Hears.left s.vt.getModes.focusEvents (Hears.others s.clients id)) := by
  have focus :
    (closeClient s id).2.filterMap Effect.pty? =
      (focusEffects ((s.client? id).any (·.mode == .writable)) s.focused
            (s.dropClient id)).filterMap
        Effect.pty? := by
    unfold closeClient
    dsimp only
    split
    · rw [List.filterMap_append]
      show _ ++ [] = _
      rw [List.append_nil]
    · rfl
  rw [focus]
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

/-- **Each event writes the program exactly what `Hears.owed` gives**, at a state that holds its
connections as a boot's trace does. -/
theorem step_hears (s : State) (held : Held s) (ev : Event) :
    (step s ev).2.filterMap Effect.pty? =
      Hears.owed Wire.Decoder.feed Mediation.feed s.vt.getModes.focusEvents s.client? s.clients
        (s.vt, s.scan) ev := by
  cases ev with
  | bytes id chunk =>
    cases hc : s.client? id with
    | none => simp [step, hc, Hears.owed]
    | some c =>
      cases hfail : (c.decoder.feed chunk).1.errored
      · rw [step_bytes_read hc hfail,
          feedMsgs_hears s.clients id s.vt.getModes _ c false false _ [] _
            (step_start held hc (c.decoder.feed chunk).1) rfl List.not_mem_nil List.not_mem_nil]
        simp [Hears.owed, hc, hfail]
      · rw [step_bytes_failed hc hfail]
        show (closeClient s id).2.filterMap Effect.pty? = _
        rw [closeClient_hears s id held.1]
        simp [Hears.owed, hc, hfail]
  | closed id =>
    show (closeClient s id).2.filterMap Effect.pty? = _
    rw [closeClient_hears s id held.1]
    rfl
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    dsimp only
    have quiet :
      ∀ bytes, Effect.writePty bytes ∉ broadcast s (Mediation.feed s.vt s.scan chunk).visible :=
      fun bytes mem => by
      obtain ⟨_, _, he⟩ := broadcast_sends s _ _ mem
      cases he
    rw [pty_quiet_right quiet]
    simp only [Hears.owed]
    split <;> rfl
  | _ =>
    rw [pty_nil (step_no_write s _ (by simp) (by simp) (by simp))]
    rfl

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
    obtain ⟨_, _, rfl⟩ := broadcast_sends s _ e mem
    rfl

/-- **A read of only input asks nothing but writes to the program's terminal.** -/
theorem step_typed (s : State) {id : Nat} {chunk : List UInt8} {c : Client}
    (hc : s.client? id = some c) (typed : Hears.typed Wire.Decoder.feed c chunk = true) :
    (step s (.bytes id chunk)).2.all (·.pty?.isSome) = true := by
  simp only [Hears.typed, Bool.and_eq_true, Bool.not_eq_true'] at typed
  obtain ⟨healthy, inputs⟩ := typed
  rw [step_bytes_read hc healthy]
  apply feedMsgs_induct (P := fun acc => acc.2.all (·.pty?.isSome) = true)
  · rintro ⟨st, effs⟩ c' m mem - - - prev
    have hm := List.all_eq_true.mp inputs m mem
    cases m with
    | input bytes =>
      simp only [List.all_append, prev, Bool.true_and]
      unfold onMsg
      dsimp only
      split <;> rfl
    | _ => simp at hm
  · rfl

/-- **The program hears exactly its input, its focus reports and its answers**
(`HearsExactly`), booted or loaded from a handoff that holds its connections as a boot's trace
holds them (`Held`), as `Handoff.load` asks. -/
theorem program_hears_exactly_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Held s) :
    HearsExactly State.boot load step State.client? State.roster State.terminal State.scanner
      Vt.Vt.getModes Mediation.feed Wire.Decoder.feed := by
  intro o pre ev id chunk
  cases reached : reach State.boot load step o pre with
  | none => exact ⟨rfl, rfl⟩
  | some s =>
    have held := reach_held loaded reached
    refine ⟨congrArg some (step_hears s held ev), ?_⟩
    simp only [Option.all_some, Bool.and_eq_true]
    refine ⟨ptyOut_leads s chunk, ?_⟩
    cases hc : s.client? id with
    | none => rfl
    | some c =>
      show (!Hears.typed Wire.Decoder.feed c chunk || _) = true
      cases ht : Hears.typed Wire.Decoder.feed c chunk
      · rfl
      · exact step_typed s hc ht

/-- A transition that writes the program every read's bytes (`forwardsRaw`) writes a fresh
session's program an empty read from a connection it does not know, which it is owed nothing. -/
theorem program_hears_exactly_rejects_raw_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬HearsExactly State.boot load (forwardsRaw step) State.client? State.roster State.terminal
        State.scanner Vt.Vt.getModes Mediation.feed Wire.Decoder.feed := by
  intro h
  have k := (h (.boot (Vt.Vt.init 2 1) [] []) [] (.bytes 0 []) 0 []).1
  change some [[]] = some [] at k
  exact List.cons_ne_nil _ _ (Option.some.inj k)

/-- A transition that drops what it writes the program at output (`unanswering`) leaves a fresh
session's query of the terminal's attributes unanswered. -/
theorem program_hears_exactly_rejects_unanswered_holds {W : Type}
    (load : List UInt8 → Option (State × W)) :
    ¬HearsExactly State.boot load (unanswering step) State.client? State.roster State.terminal
        State.scanner Vt.Vt.getModes Mediation.feed Wire.Decoder.feed := by
  intro h
  have k := (h (.boot (Vt.Vt.init 2 1) [] []) [] (.ptyOut [0x1B, 0x5B, 0x63]) 0 []).1
  change
    some
        (((step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [0x1B, 0x5B, 0x63])).2.filter
              (·.pty?.isNone)).filterMap
          Effect.pty?) =
      some
        (if (Mediation.feed (Vt.Vt.init 2 1) .ground [0x1B, 0x5B, 0x63]).replies.isEmpty then []
        else [(Mediation.feed (Vt.Vt.init 2 1) .ground [0x1B, 0x5B, 0x63]).replies]) at k
  have quiet :
    ((step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [0x1B, 0x5B, 0x63])).2.filter
            (·.pty?.isNone)).filterMap
        Effect.pty? =
      [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e mem
    simpa using (List.mem_filter.mp mem).2
  have replied :
    (Mediation.feed (Vt.Vt.init 2 1) .ground [0x1B, 0x5B, 0x63]).replies.isEmpty = false := by
    decide +kernel
  rw [quiet, replied] at k
  simp at k

end Linger.Session
