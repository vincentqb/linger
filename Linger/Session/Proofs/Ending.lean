module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Record
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec

/-! # An ending is told and recorded once, as it happened

Only an ending leaves the name an end record, and the record is that ending's; a client hears how
a session ended exactly when that record is written, and only if it was attached or waiting; and
each record a daemon writes reads back as its ending, or as an ending linger did not see.

**Friend module**, as `Linger.Session.Proofs.Session` is: these statements read the session's
private `ended`, which no plain importer reaches, and its private handlers. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-- The ending an event brings does not depend on whether anyone sees it as it happens: only
whether its last screen stays saved does. -/
theorem Event.ends_fst (ev : Event) (seen seen' : Bool) :
    (ev.ends seen).map (·.1) = (ev.ends seen').map (·.1) := by cases ev <;> rfl

/-- Messages to clients and closes leave no end record. -/
theorem front_no_record {front : List (Effect Plan)}
    (only : ∀ eff ∈ front, (∃ id m, eff = .send id m) ∨ ∃ id, eff = .close id) (r : Record) :
    Effect.record r ∉ front := fun h => by rcases only _ h with ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he

/-- An ending leaves one end record, its own. -/
theorem conclude_record_iff (s : State) (ending : Ending) (keep : Bool) (r : Record) :
    Effect.record r ∈ (conclude s ending keep).2 ↔ r = ending.record := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s ending keep
  rw [effects]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact absurd h (front_no_record only r)
    · cases keep <;> simpa using h
  · rintro rfl
    simp

/-- No message leaves an end record: a message never ends a session. -/
theorem onMsg_no_record (s : State) (c : Client) (m : Msg) (r : Record) :
    Effect.record r ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp

/-- A read never leaves an end record. -/
theorem step_bytes_no_record (s : State) (id : Nat) (chunk : List UInt8) (r : Record) :
    Effect.record r ∉ (step s (.bytes id chunk)).2 := by
  simp only [step]
  split
  · simp
  · split
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases closed_effects s id _ (by simpa only [step] using h) with h | h <;> cases h
    · exact
        feedMsgs_induct _ _ _ (P := fun acc => Effect.record r ∉ acc.2)
          (fun acc c m _ _ _ _ hacc h => by
            rcases List.mem_append.mp h with h | h
            · exact hacc h
            · exact onMsg_no_record acc.1 c m r h)
          (by simp)

/-- **An end record says how the session ended, and only an ending leaves one**: an event leaves
the name an end record exactly when it ends the session (`Event.ends`), and the record is the
one that ending leaves (`Ending.record`). So a daemon never records an ending that did not
happen, nor one other than the one that did. -/
theorem step_record_iff (s : State) (ev : Event) (r : Record) :
    Effect.record r ∈ (step s ev).2 ↔
      ∃ e keep, ev.ends (seenBy s.roster) = some (e, keep) ∧ r = e.record := by
  cases ev with
  | childExited
    o =>
    rw [step_childExited_effects, List.mem_cons, List.mem_cons, conclude_record_iff]
    simp [Event.ends]
  | stopped o =>
    rw [step_stopped_effects, conclude_record_iff]
    simp [Event.ends]
  | signal n =>
    rw [step_signal_effects, List.mem_cons, conclude_record_iff]
    simp [Event.ends]
  | bytes id chunk => simp [step_bytes_no_record, Event.ends]
  | closed id =>
    simp only [Event.ends, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    rcases closed_effects s id _ h with h | h <;> cases h
  | connected id =>
    simp only [step]
    split <;> simp [Event.ends]
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    simp only [Event.ends, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ h
      cases he
  | tick now =>
    simp only [step]
    split <;> simp [Event.ends]
  | checkpointFailed => simp [checkpointFailed_effects, Event.ends]
  | observed o => simp [step, Event.ends]
  | notified d => simp [step, Event.ends]

/-- Messages to clients and closes save no final screen. -/
theorem front_no_final {front : List (Effect Plan)}
    (only : ∀ eff ∈ front, (∃ id m, eff = .send id m) ∨ ∃ id, eff = .close id) :
    Effect.finalScreen ∉ front := fun h => by rcases only _ h with ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he

/-- An ending saves no final screen of its own: only a program's own end adds one. -/
theorem conclude_no_final (s : State) (ending : Ending) (keep : Bool) :
    Effect.finalScreen ∉ (conclude s ending keep).2 := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s ending keep
  rw [effects]
  intro h
  rcases List.mem_append.mp h with h | h
  · exact front_no_final only h
  · cases keep <;> simp at h

/-- No message saves a final screen. -/
theorem onMsg_no_final (s : State) (c : Client) (m : Msg) :
    Effect.finalScreen ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp

/-- A read never saves a final screen. -/
theorem step_bytes_no_final (s : State) (id : Nat) (chunk : List UInt8) :
    Effect.finalScreen ∉ (step s (.bytes id chunk)).2 := by
  simp only [step]
  split
  · simp
  · split
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases closed_effects s id _ (by simpa only [step] using h) with h | h <;> cases h
    · exact
        feedMsgs_induct _ _ _ (P := fun acc => Effect.finalScreen ∉ acc.2)
          (fun acc c m _ _ _ _ hacc h => by
            rcases List.mem_append.mp h with h | h
            · exact hacc h
            · exact onMsg_no_final acc.1 c m h)
          (by simp)

/-- **A program's own end leaves its final screen, and nothing else does**: an event saves the
session's terminal as the name's final screen exactly when it is the program's own end, seen or
not, and then right after the stop of what outlives the program, so before anyone hears how it
ended. A kill and a signal to the daemon save none. -/
theorem step_final_screen (s : State) (ev : Event) :
    (Effect.finalScreen ∈ (step s ev).2 ↔ ∃ o, ev = .childExited o) ∧
      ∀ o, ∃ rest, (step s (.childExited o)).2 = .stopProgram :: .finalScreen :: rest := by
  refine ⟨?_, fun o => ⟨_, step_childExited_effects s o⟩⟩
  cases ev with
  | childExited o => simp [step_childExited_effects]
  | stopped o =>
    simp only [reduceCtorEq, exists_false, iff_false]
    rw [step_stopped_effects]
    exact conclude_no_final s _ _
  | signal n =>
    simp only [reduceCtorEq, exists_false, iff_false]
    rw [step_signal_effects]
    intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact conclude_no_final s _ _ h
  | bytes id chunk =>
    simp only [reduceCtorEq, exists_false, iff_false]
    exact step_bytes_no_final s id chunk
  | closed id =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro h
    rcases closed_effects s id _ h with h | h <;> cases h
  | connected id =>
    simp only [reduceCtorEq, exists_false, iff_false, step]
    split <;> simp
  | ptyOut chunk =>
    simp only [reduceCtorEq, exists_false, iff_false]
    rw [step_ptyOut_effects]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ h
      cases he
  | tick now =>
    simp only [reduceCtorEq, exists_false, iff_false, step]
    split <;> simp
  | checkpointFailed => simp [checkpointFailed_effects]
  | observed o => simp [step]
  | notified d => simp [step]

/-- Along a trace, the end records are those its endings leave, one for each event that ends the
session, whatever the state before it. -/
theorem trace_record_iff (s : State) (evs : List Event) (r : Record) :
    Effect.record r ∈ (trace step s evs).2 ↔
      ∃ ev ∈ evs, ∃ e, (ev.ends true).map (·.1) = some e ∧ r = e.record := by
  induction evs generalizing s with
  | nil => simp [trace]
  | cons ev evs rest =>
    simp only [trace, List.mem_append, rest, step_record_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    refine or_congr ?_ Iff.rfl
    rw [Event.ends_fst ev true (seenBy s.roster)]
    constructor
    · rintro ⟨e, keep, ends, rfl⟩
      exact ⟨e, by simp [ends], rfl⟩
    · rintro ⟨e, ends, rfl⟩
      obtain ⟨⟨e', keep⟩, found, rfl⟩ := Option.map_eq_some_iff.mp ends
      exact ⟨e', keep, found, rfl⟩

/-- **Every record a daemon writes reads as its ending, or as unknown**: along a trace whose
events before the last end nothing, as a daemon's do, since it stops at its first ending, each
record the daemon writes, a `running` one, as it writes before the program starts and while it
runs, or an end record the trace's effects ask for, reads back, through a save that keeps what it
wrote (`Record.Kept`), as the ending of the trace's last event, or as a program whose ending
linger did not see. -/
theorem records_kept_or_unknown (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) (s : State) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (r : Record)
    (written : (∃ seen, r = .running seen) ∨ Effect.record r ∈ (trace step s (evs ++ [ev])).2) :
    Record.answer (afterSave (Record.encode r)) = some (.program .unknown) ∨
      ∃ e,
        (ev.ends true).map (·.1) = some e ∧
          Record.answer (afterSave (Record.encode r)) = some e := by
  rw [kept]
  rcases written with ⟨seen, rfl⟩ | written
  · exact .inl (Record.answer_running seen)
  · obtain ⟨ev', member, e, ends, rfl⟩ := (trace_record_iff s _ r).mp written
    rcases List.mem_append.mp member with early | last
    · have none := quiet ev' early
      rw [Option.isNone_iff_eq_none] at none
      simp [none] at ends
    · rw [List.mem_singleton.mp last] at ends
      exact .inr ⟨e, ends, Record.answer_record e⟩

/-- **Nobody hears a session ended before its processes have**: an event that ends the session asks
first of all that the session's processes end (`Effect.stopProgram`), before it tells anyone how
the session ended or leaves its end record, unless it is the stopped program's end, the runtime's
answer to such a stop, which ended them before it answered. -/
theorem step_ending_order (s : State) (ev : Event) (e : Ending) (keep : Bool)
    (ends : ev.ends (seenBy s.roster) = some (e, keep)) :
    (∃ o, ev = .stopped o) ∨ ∃ rest, (step s ev).2 = .stopProgram :: rest := by
  cases ev with
  | childExited o => exact .inr ⟨_, step_childExited_effects s o⟩
  | stopped o => exact .inl ⟨o, rfl⟩
  | signal n => exact .inr ⟨_, step_signal_effects s n⟩
  | _ => simp [Event.ends] at ends

/-- Each event that ends the session, the stopped program's end aside, so asks: the stop comes
before every message that tells how the session ended and before its end record. -/
theorem step_stops_before (s : State) (ev : Event) (e : Ending) (keep : Bool)
    (ends : ev.ends (seenBy s.roster) = some (e, keep)) (asked : ∀ o, ev ≠ .stopped o) :
    ∃ rest,
      (step s ev).2 = .stopProgram :: rest ∧
        Effect.record e.record ∈ rest ∧
        ∀ c ∈ s.roster,
          c.attached = true ∨ c.waiting = true → ∀ m ∈ e.told, Effect.send c.id m ∈ rest := by
  rcases step_ending_order s ev e keep ends with ⟨o, rfl⟩ | ⟨rest, effects⟩
  · exact absurd rfl (asked o)
  · obtain ⟨-, reports⟩ := step_ended_reports s ev
    obtain ⟨front, shape, -, -, heard, -⟩ := reports e keep ends
    have whole : Effect.stopProgram :: rest = front ++ _ := effects.symm.trans shape
    refine ⟨rest, effects, ?_, fun c hc listening m told => ?_⟩
    · have : Effect.record e.record ∈ Effect.stopProgram :: rest := by
        rw [whole]
        simp
      rcases List.mem_cons.mp this with h | h
      · cases h
      · exact h
    · have : Effect.send c.id m ∈ Effect.stopProgram :: rest := by
        rw [whole]
        exact List.mem_append_left _ ((heard c hc listening).subset (List.mem_map_of_mem told))
      rcases List.mem_cons.mp this with h | h
      · cases h
      · exact h

/-! ## Who hears an ending, and when -/

/-- A presentation broadcast is only output frames. -/
theorem broadcast_output (s : State) (bytes : List UInt8) :
    ∀ eff ∈ broadcast s bytes, ∃ id chunk, eff = .send id (.output chunk) := by
  unfold broadcast outputMsgs
  split
  · simp
  · intro eff h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨_, _, rfl⟩

/-- Replacing a client's record leaves the session's ending as it was. -/
theorem setClient_ended (s : State) (c : Client) : (s.setClient c).ended = s.ended := rfl

/-- No message changes whether the session has ended: only an ending does. -/
theorem onMsg_ended (s : State) (c : Client) (m : Msg) : (onMsg s c m).1.ended = s.ended := by
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals rfl

/-- Before the session ends, no message is answered with how it ended: an attach shows the screen
and a wait waits. -/
theorem onMsg_untold (s : State) (c : Client) (m : Msg) (unended : s.ended = none) (id : Nat)
    (m' : Msg) (tells : m'.Tells) : Effect.send id m' ∉ (onMsg s c m).2 := by
  cases m' <;> simp only [Msg.Tells] at tells
  all_goals
    cases m
    all_goals
      unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
      dsimp only
      repeat' split
    all_goals simp_all [setClient_ended]

/-- A disconnect leaves the session's ending as it was. -/
theorem closeClient_ended (s : State) (id : Nat) : (closeClient s id).1.ended = s.ended := by
  unfold closeClient
  dsimp only
  split <;> rfl

/-- Before the session ends, an event that does not end it leaves it unended. -/
theorem step_unended (s : State) (ev : Event) (unended : s.ended = none)
    (quiet : (ev.ends true).isNone) : (step s ev).1.ended = none := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | bytes cid chunk =>
    simp only [step]
    split
    · exact unended
    · split
      · exact (closeClient_ended _ _).trans unended
      · exact
          feedMsgs_preserves _ _ _ (P := (·.ended = none))
            (fun s c m _ h => (onMsg_ended s c m).trans h) ((setClient_ended _ _).trans unended)
  | closed cid => exact (closeClient_ended _ _).trans unended
  | connected cid =>
    simp only [step]
    split <;> exact unended
  | ptyOut chunk => exact unended
  | tick now =>
    simp only [step]
    split <;> exact unended
  | checkpointFailed => exact unended
  | observed o => exact unended
  | notified d => exact unended

/-- Before the session ends, an event that does not end it tells nobody how it ended. -/
theorem step_untold (s : State) (ev : Event) (unended : s.ended = none)
    (quiet : (ev.ends true).isNone) (id : Nat) (m : Msg) (tells : m.Tells) :
    Effect.send id m ∉ (step s ev).2 := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | bytes cid chunk =>
    simp only [step]
    split
    · simp
    · split
      · intro h
        rcases List.mem_cons.mp h with h | h
        · cases h
        · rcases closed_effects s cid _ (by simpa only [step] using h) with h | h <;> cases h
      · exact
          (feedMsgs_induct _ _ _ (P := fun acc => acc.1.ended = none ∧ Effect.send id m ∉ acc.2)
              (fun acc c m' _ _ _ _ hacc =>
                ⟨(onMsg_ended _ _ _).trans hacc.1, fun h => by
                  rcases List.mem_append.mp h with h | h
                  · exact hacc.2 h
                  · exact onMsg_untold acc.1 c m' hacc.1 id m tells h⟩)
              ⟨(setClient_ended s _).trans unended, by simp⟩).2
  | closed cid =>
    intro h
    rcases closed_effects s cid _ h with h | h <;> cases h
  | connected cid =>
    simp only [step]
    split
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> cases h
      exact tells
    · simp
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_output _ _ _ h
      cases he
      exact tells
  | tick now =>
    simp only [step]
    split <;> simp
  | checkpointFailed => simp [checkpointFailed_effects]
  | observed o => simp [step]
  | notified d => simp [step]

/-- An ending tells each client attached or waiting how the session ended, and nobody else
anything of it. -/
theorem conclude_told_iff (s : State) (ending : Ending) (keep : Bool) (id : Nat) (m : Msg)
    (tells : m.Tells) :
    Effect.send id m ∈ (conclude s ending keep).2 ↔
      m ∈ ending.told ∧ (s.roster.any fun c => c.id == id && (c.attached || c.waiting)) = true := by
  rw [conclude_effects]
  dsimp only
  constructor
  · intro h
    simp only [List.mem_append] at h
    rcases h with ((flush | notify) | close) | tail
    · obtain ⟨_, _, he⟩ := broadcast_output _ _ _ flush
      cases he
      exact tells.elim
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp notify
      obtain ⟨m', told, he⟩ := List.mem_map.mp h
      cases he
      obtain ⟨hc, listening⟩ := List.mem_filter.mp hc
      exact ⟨told, List.any_eq_true.mpr ⟨c, hc, by simpa using listening⟩⟩
    · obtain ⟨_, -, he⟩ := List.mem_map.mp close
      cases he
    · cases keep <;> simp at tail
  · rintro ⟨told, any⟩
    obtain ⟨c, hc, h⟩ := List.any_eq_true.mp any
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, listening⟩ := h
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact
      List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, listening⟩, List.mem_map.mpr ⟨m, told, rfl⟩⟩

/-- Before the session ends, an event tells a connection how the session ended exactly when the
event ends it, the message is one the ending tells, the event leaves the ending's end record,
and the connection was attached or waiting. -/
theorem step_told_iff (s : State) (unended : s.ended = none) (ev : Event) (id : Nat) (m : Msg)
    (tells : m.Tells) :
    Effect.send id m ∈ (step s ev).2 ↔
      ∃ e,
        (ev.ends true).map (·.1) = some e ∧
          m ∈ e.told ∧
          Effect.record e.record ∈ (step s ev).2 ∧
          (s.roster.any fun c => c.id == id && (c.attached || c.waiting)) = true := by
  cases ev with
  | childExited o =>
    rw [step_childExited_effects, List.mem_cons, List.mem_cons]
    rw [conclude_told_iff _ _ _ _ _ tells]
    simp [Event.ends, conclude_record_iff]
  | stopped o =>
    rw [step_stopped_effects, conclude_told_iff _ _ _ _ _ tells]
    simp [Event.ends, conclude_record_iff]
  | signal n =>
    rw [step_signal_effects, List.mem_cons, conclude_told_iff _ _ _ _ _ tells]
    simp [Event.ends, conclude_record_iff]
  | bytes cid chunk =>
    simpa [Event.ends] using step_untold s (.bytes cid chunk) unended rfl id m tells
  | closed cid => simpa [Event.ends] using step_untold s (.closed cid) unended rfl id m tells
  | connected cid => simpa [Event.ends] using step_untold s (.connected cid) unended rfl id m tells
  | ptyOut chunk => simpa [Event.ends] using step_untold s (.ptyOut chunk) unended rfl id m tells
  | tick now => simpa [Event.ends] using step_untold s (.tick now) unended rfl id m tells
  | checkpointFailed =>
    simpa [Event.ends] using step_untold s .checkpointFailed unended rfl id m tells
  | observed o => simpa [Event.ends] using step_untold s (.observed o) unended rfl id m tells
  | notified d => simpa [Event.ends] using step_untold s (.notified d) unended rfl id m tells

/-- A booted session has not ended, and events that end nothing leave it so. -/
theorem trace_unended (vt : Vt.Vt) (fields metadata : List (String × String)) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) :
    (trace step (State.boot vt fields metadata) evs).1.ended = none := by
  rw [trace_step]
  exact
    run_preserves _ evs (P := (·.ended = none))
      (fun s ev member h => step_unended s ev h (quiet ev member)) rfl

/-- **A client hears how a session ended exactly when its end record is written**: along a trace
from boot whose events end nothing, the next event tells a connection how the session ended, by
any message that tells it (`Msg.Tells`), exactly when that event ends the session, the message
is one its ending tells (`Ending.told`), the event leaves that ending's end record, and the
connection was attached or waiting for the end. -/
theorem step_told_iff_recorded (vt : Vt.Vt) (fields metadata : List (String × String))
    (evs : List Event) (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (id : Nat)
    (m : Msg) (tells : m.Tells) :
    Effect.send id m ∈ (step (trace step (State.boot vt fields metadata) evs).1 ev).2 ↔
      ∃ e, (ev.ends true).map (·.1) = some e ∧ m ∈ e.told ∧
        Effect.record e.record ∈ (step (trace step (State.boot vt fields metadata) evs).1 ev).2 ∧
        ((trace step (State.boot vt fields metadata) evs).1.roster.any
            fun c => c.id == id && (c.attached || c.waiting)) = true :=
  step_told_iff _ (trace_unended vt fields metadata evs quiet) ev id m tells

end Linger.Session
