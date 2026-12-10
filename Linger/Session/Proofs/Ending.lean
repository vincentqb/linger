module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Record
import all Linger.Session.CoreCode.Wire
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Wire
import Linger.Session.Proofs.Machine
public import Linger.Session.CoreCode
public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec

/-! # An ending is told and recorded once, as it happened

Only an ending leaves the name an end record, and the record is that ending's; a client hears how
a session ended exactly when that record is written, and only if it was attached or waiting; and
each record a daemon writes reads back as its ending, or as an ending linger did not see. Only an
ending or a writer's kill stops the program, whose stop ends every process of its group, and only
a tick, a connection's leaving and an ending save.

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

/-- A message never leaves an end record. -/
theorem step_msg_no_record (s : State) (id : Nat) (m : Msg) (r : Record) :
    Effect.record r ∉ (step s (.msg id m)).2 := by
  rw [step_msg]
  exact
    feedMsgs_induct _ _ _ (P := fun acc => Effect.record r ∉ acc.2)
      (fun acc c m _ _ _ _ hacc h => by
        rcases List.mem_append.mp h with h | h
        · exact hacc h
        · exact onMsg_no_record acc.1 c m r h)
      (by simp)

/-- Bytes the framer cannot read never leave an end record. -/
theorem step_malformed_no_record (s : State) (id : Nat) (r : Record) :
    Effect.record r ∉ (step s (.malformed id)).2 := by
  simp only [step]
  split
  · simp
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · rcases closed_effects s id _ (by simpa only [step] using h) with h | h <;> cases h

/-- **An end record says how the session ended, and only an ending leaves one**: an event leaves
the name an end record exactly when it ends the session (`Event.ends`), and the record is the
one that ending leaves (`Ending.record`). So a daemon never records an ending that did not
happen, nor one other than the one that did. -/
public theorem step_record_iff (s : State) (ev : Event) (r : Record) :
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
  | msg id m => simp [step_msg_no_record, Event.ends]
  | malformed id => simp [step_malformed_no_record, Event.ends]
  | closed id =>
    simp only [Event.ends, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    rcases closed_effects s id _ h with h | h <;> cases h
  | connected id =>
    simp only [step]
    split <;> (try split) <;> simp [Event.ends]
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

/-- A message never saves a final screen. -/
theorem step_msg_no_final (s : State) (id : Nat) (m : Msg) :
    Effect.finalScreen ∉ (step s (.msg id m)).2 := by
  rw [step_msg]
  exact
    feedMsgs_induct _ _ _ (P := fun acc => Effect.finalScreen ∉ acc.2)
      (fun acc c m _ _ _ _ hacc h => by
        rcases List.mem_append.mp h with h | h
        · exact hacc h
        · exact onMsg_no_final acc.1 c m h)
      (by simp)

/-- Bytes the framer cannot read never save a final screen. -/
theorem step_malformed_no_final (s : State) (id : Nat) :
    Effect.finalScreen ∉ (step s (.malformed id)).2 := by
  simp only [step]
  split
  · simp
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · rcases closed_effects s id _ (by simpa only [step] using h) with h | h <;> cases h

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
  | msg id m =>
    simp only [reduceCtorEq, exists_false, iff_false]
    exact step_msg_no_final s id m
  | malformed id =>
    simp only [reduceCtorEq, exists_false, iff_false]
    exact step_malformed_no_final s id
  | closed id =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro h
    rcases closed_effects s id _ h with h | h <;> cases h
  | connected id =>
    simp only [reduceCtorEq, exists_false, iff_false, step]
    split <;> (try split) <;> simp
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
public theorem records_kept_or_unknown (afterSave : List UInt8 → Option (List UInt8))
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
public theorem step_ending_order (s : State) (ev : Event) (e : Ending) (keep : Bool)
    (ends : ev.ends (seenBy s.roster) = some (e, keep)) :
    (∃ o, ev = .stopped o) ∨ ∃ rest, (step s ev).2 = .stopProgram :: rest := by
  cases ev with
  | childExited o => exact .inr ⟨_, step_childExited_effects s o⟩
  | stopped o => exact .inl ⟨o, rfl⟩
  | signal n => exact .inr ⟨_, step_signal_effects s n⟩
  | _ => simp [Event.ends] at ends

/-- Each event that ends the session, the stopped program's end aside, so asks: the stop comes
before every message that tells how the session ended and before its end record. -/
public theorem step_stops_before (s : State) (ev : Event) (e : Ending) (keep : Bool)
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
  | msg cid m =>
    rw [step_msg]
    exact
      feedMsgs_preserves _ _ _ (P := (·.ended = none))
        (fun s c m _ h => (onMsg_ended s c m).trans h) unended
  | malformed cid =>
    simp only [step]
    split
    · exact unended
    · exact (closeClient_ended _ _).trans unended
  | closed cid => exact (closeClient_ended _ _).trans unended
  | connected cid =>
    simp only [step]
    split <;> (try split) <;> exact unended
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
  | msg cid m' =>
    rw [step_msg]
    exact
      (feedMsgs_induct _ _ _ (P := fun acc => acc.1.ended = none ∧ Effect.send id m ∉ acc.2)
          (fun acc c m'' _ _ _ _ hacc =>
            ⟨(onMsg_ended _ _ _).trans hacc.1, fun h => by
              rcases List.mem_append.mp h with h | h
              · exact hacc.2 h
              · exact onMsg_untold acc.1 c m'' hacc.1 id m tells h⟩)
          ⟨unended, by simp⟩).2
  | malformed cid =>
    simp only [step]
    split
    · simp
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases closed_effects s cid _ (by simpa only [step] using h) with h | h <;> cases h
  | closed cid =>
    intro h
    rcases closed_effects s cid _ h with h | h <;> cases h
  | connected cid =>
    simp only [step]
    split
    · simp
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
  | msg cid m' => simpa [Event.ends] using step_untold s (.msg cid m') unended rfl id m tells
  | malformed cid => simpa [Event.ends] using step_untold s (.malformed cid) unended rfl id m tells
  | closed cid => simpa [Event.ends] using step_untold s (.closed cid) unended rfl id m tells
  | connected cid => simpa [Event.ends] using step_untold s (.connected cid) unended rfl id m tells
  | ptyOut chunk => simpa [Event.ends] using step_untold s (.ptyOut chunk) unended rfl id m tells
  | tick now => simpa [Event.ends] using step_untold s (.tick now) unended rfl id m tells
  | checkpointFailed =>
    simpa [Event.ends] using step_untold s .checkpointFailed unended rfl id m tells
  | observed o => simpa [Event.ends] using step_untold s (.observed o) unended rfl id m tells
  | notified d => simpa [Event.ends] using step_untold s (.notified d) unended rfl id m tells

/-- Events that end nothing leave a session that has not ended unended. -/
theorem trace_unended_from (s : State) (unended : s.ended = none) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) : (trace step s evs).1.ended = none := by
  rw [trace_step]
  exact
    run_preserves _ evs (P := (·.ended = none))
      (fun s ev member h => step_unended s ev h (quiet ev member)) unended

/-- A booted session has not ended, and events that end nothing leave it so. -/
theorem trace_unended (vt : Vt.Vt) (fields metadata : List (String × String)) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) :
    (trace step (State.boot vt fields metadata) evs).1.ended = none :=
  trace_unended_from _ rfl evs quiet

/-- An event that does not end the session leaves its ending as it was, ended or not. -/
theorem step_ended_eq (s : State) (ev : Event) (quiet : (ev.ends true).isNone) :
    (step s ev).1.ended = s.ended := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | bytes cid chunk =>
    simp only [step]
    split
    · rfl
    · split
      · exact closeClient_ended _ _
      · exact
          feedMsgs_preserves _ _ _ (P := (·.ended = s.ended))
            (fun s c m _ h => (onMsg_ended s c m).trans h) (setClient_ended _ _)
  | msg cid m =>
    rw [step_msg]
    exact
      feedMsgs_preserves _ _ _ (P := (·.ended = s.ended))
        (fun s c m _ h => (onMsg_ended s c m).trans h) rfl
  | malformed cid =>
    simp only [step]
    split
    · rfl
    · exact closeClient_ended _ _
  | closed cid => exact closeClient_ended _ _
  | connected cid =>
    simp only [step]
    split <;> (try split) <;> rfl
  | ptyOut chunk => rfl
  | tick now =>
    simp only [step]
    split <;> rfl
  | checkpointFailed => rfl
  | observed o => rfl
  | notified d => rfl

/-- An event that ends the session leaves it ended. -/
theorem step_ends_ended (s : State) (ev : Event) (ends : (ev.ends true).isSome) :
    (step s ev).1.ended.isSome := by
  cases ev with
  | childExited o => rfl
  | stopped o => rfl
  | signal n => rfl
  | _ => simp [Event.ends] at ends

/-- **A session has not ended after a trace exactly when it had not before and no event of the
trace ended it**: an ending is never undone. -/
theorem trace_ended_isNone (s : State) (evs : List Event) :
    (trace step s evs).1.ended.isNone =
      (s.ended.isNone && evs.all fun ev => (ev.ends true).isNone) := by
  induction evs generalizing s with
  | nil => simp [trace]
  | cons ev evs ih =>
    simp only [trace, List.all_cons]
    rw [ih]
    cases h : (ev.ends true).isNone
    · have ended := step_ends_ended s ev (by simpa using h)
      simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at ended ⊢
      simp [ended]
    · rw [step_ended_eq s ev h]
      simp

/-- **A client hears how a session ended exactly when its end record is written**: along a trace
from boot whose events end nothing, the next event tells a connection how the session ended, by
any message that tells it (`Msg.Tells`), exactly when that event ends the session, the message
is one its ending tells (`Ending.told`), the event leaves that ending's end record, and the
connection was attached or waiting for the end. -/
public theorem step_told_iff_recorded (vt : Vt.Vt) (fields metadata : List (String × String))
    (evs : List Event) (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (id : Nat)
    (m : Msg) (tells : m.Tells) :
    Effect.send id m ∈ (step (trace step (State.boot vt fields metadata) evs).1 ev).2 ↔
      ∃ e, (ev.ends true).map (·.1) = some e ∧ m ∈ e.told ∧
        Effect.record e.record ∈ (step (trace step (State.boot vt fields metadata) evs).1 ev).2 ∧
        ((trace step (State.boot vt fields metadata) evs).1.roster.any
            fun c => c.id == id && (c.attached || c.waiting)) = true :=
  step_told_iff _ (trace_unended vt fields metadata evs quiet) ev id m tells

/-! ## A connection that asked to wait is waiting -/

/-- A message from a connection attached or waiting leaves it attached or waiting: no message
detaches its sender or ends its wait, and none drops its record. -/
theorem onMsg_heard (s : State) (c : Client) (m : Msg) (hc : s.client? c.id = some c)
    (heard : (c.attached || c.waiting) = true) :
    ((onMsg s c m).1.client? c.id).any (fun c => c.attached || c.waiting) = true := by
  suffices h : ∃ c', (onMsg s c m).1.client? c.id = some c' ∧ (c'.attached || c'.waiting) = true by
    obtain ⟨c', h1, h2⟩ := h
    rw [h1]
    exact h2
  cases m with
  | attach mode cols rows =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, heard⟩
    · let c' : Client :=
        { c with
          attached := true, mode, seq := s.attachSeq, cols, rows }
      have h1 : (s.setClient c').client? c.id = some c' := client?_setClient (c := c') hc
      refine ⟨c', ?_, rfl⟩
      unfold resizeOwned
      split
      · simp only [State.client?, resize_clients]; exact h1
      · exact h1
  | resize cols rows =>
    unfold onMsg
    dsimp only
    let c1 : Client :=
      { c with
        cols, rows }
    let c2 : Client := { c1 with answered := true }
    have h1 : (s.setClient c1).client? c.id = some c1 := client?_setClient (c := c1) hc
    have h2 : ((s.setClient c1).setClient c2).client? c.id = some c2 :=
      client?_setClient (c := c2) h1
    split
    · refine ⟨c1, ?_, heard⟩
      unfold resizeOwned
      split
      · simp only [State.client?, resize_clients]; exact h1
      · exact h1
    · split
      · exact ⟨c1, h1, heard⟩
      · refine ⟨c2, ?_, heard⟩
        unfold controlResize
        split
        · exact h2
        · split
          · exact h2
          · simp only [State.client?, resize_clients]; exact h2
  | info
  | history
  | screen =>
    have h1 := client?_setClient (c := { c with answered := true }) hc
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, heard⟩
    · refine ⟨{ c with answered := true }, ?_, heard⟩
      simp only [State.client?] at h1 ⊢
      exact h1
  | wait =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, heard⟩
    · exact
        ⟨{ c with waiting := true }, client?_setClient (c := { c with waiting := true }) hc, by
          simp⟩
  | _ =>
    refine ⟨c, ?_, heard⟩
    unfold onMsg
    dsimp only
    repeat' split
    all_goals exact hc

/-- Before the session ends, a `wait` leaves its sender waiting and its record otherwise as it
was. -/
theorem onMsg_wait (s : State) (c : Client) (hc : s.client? c.id = some c)
    (unended : s.ended = none) :
    (onMsg s c .wait).1.client? c.id = some { c with waiting := true } := by
  unfold onMsg
  simp only [unended]
  exact client?_setClient (c := { c with waiting := true }) hc

/-- A message read while its sender is connected and nothing before it stopped the read is
handled. -/
theorem feedMsgs_one (id : Nat) (m : Msg) (acc : State × List (Effect Plan)) {c : Client}
    (open' : Effect.close id ∉ acc.2) (live : Effect.exit ∉ acc.2)
    (hc : acc.1.client? id = some c) :
    feedMsgs id [m] acc = ((onMsg acc.1 c m).1, acc.2 ++ (onMsg acc.1 c m).2) := by
  have h1 : acc.2.contains (.close id) = false := by simpa using open'
  have h2 : acc.2.contains .exit = false := by simpa using live
  simp only [feedMsgs, List.foldl_cons, List.foldl_nil, h1, h2, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, hc]

/-- A read only adds effects after those before it. -/
theorem feedMsgs_grows (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)) :
    ∃ more, (feedMsgs id msgs acc).2 = acc.2 ++ more :=
  feedMsgs_induct id msgs acc (P := fun r => ∃ more, r.2 = acc.2 ++ more)
    (fun current c m _ _ _ _ ⟨more, h⟩ => ⟨more ++ (onMsg current.1 c m).2, by simp [h]⟩)
    ⟨[], by simp⟩

/-- A read leaves a connection attached or waiting if it was. -/
theorem feedMsgs_heard (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (heard : (acc.1.client? id).any (fun c => c.attached || c.waiting) = true) :
    ((feedMsgs id msgs acc).1.client? id).any (fun c => c.attached || c.waiting) = true :=
  feedMsgs_preserves id msgs acc
    (P := fun s => (s.client? id).any (fun c => c.attached || c.waiting) = true)
    (fun s c m hc h => by
      have hid := client?_id hc
      subst hid
      rw [hc] at h
      exact onMsg_heard s c m hc h)
    heard

/-- A read that decodes a `wait` before the session ended, and asks no close of its connection,
leaves the connection attached or waiting. -/
theorem feedMsgs_wait (id : Nat) (msgs : List Msg) (s : State) {c : Client}
    (hc : s.client? id = some c) (unended : s.ended = none) (read : Msg.wait ∈ msgs)
    (kept : Effect.close id ∉ (feedMsgs id msgs (s, [])).2) :
    ((feedMsgs id msgs (s, [])).1.client? id).any (fun c => c.attached || c.waiting) = true := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem read
  rw [feedMsgs_append, show Msg.wait :: after = [Msg.wait] ++ after from rfl, feedMsgs_append]
    at kept ⊢
  have present : ∃ c', (feedMsgs id before (s, [])).1.client? id = some c' :=
    feedMsgs_preserves id before (s, []) (P := fun s => ∃ c', s.client? id = some c')
      (fun s c m hc _ => by
        have hid := client?_id hc
        subst hid
        obtain ⟨c', h', -⟩ := onMsg_sender s c m hc
        exact ⟨c', h'⟩)
      ⟨c, hc⟩
  have still : (feedMsgs id before (s, [])).1.ended = none :=
    feedMsgs_preserves id before (s, []) (P := fun s => s.ended = none)
      (fun s c m _ h => (onMsg_ended s c m).trans h) unended
  have live : Effect.exit ∉ (feedMsgs id before (s, [])).2 :=
    feedMsgs_induct id before (s, []) (P := fun acc => Effect.exit ∉ acc.2)
      (fun acc c m _ _ _ _ h => by
        simp only [List.mem_append, not_or]
        exact ⟨h, onMsg_no_exit acc.1 c m⟩)
      (by simp)
  have open' : Effect.close id ∉ (feedMsgs id before (s, [])).2 := by
    intro h
    apply kept
    obtain ⟨more, hm⟩ :=
      feedMsgs_grows id after (feedMsgs id [Msg.wait] (feedMsgs id before (s, [])))
    obtain ⟨more', hm'⟩ := feedMsgs_grows id [Msg.wait] (feedMsgs id before (s, []))
    rw [hm, hm']
    simp [h]
  obtain ⟨c', hc'⟩ := present
  apply feedMsgs_heard
  rw [feedMsgs_one id Msg.wait _ open' live hc']
  dsimp only
  have hid := client?_id hc'
  subst hid
  rw [onMsg_wait _ c' hc' still]
  simp

/-- An event leaves a connection attached or waiting, unless the connection hangs up or the event
asks to close it. -/
theorem step_heard (s : State) (ev : Event) (id : Nat)
    (heard : (s.client? id).any (fun c => c.attached || c.waiting) = true)
    (kept : Effect.close id ∉ (step s ev).2) (held : ev ≠ .closed id) :
    ((step s ev).1.client? id).any (fun c => c.attached || c.waiting) = true := by
  have dropped (cid : Nat) (ne : id ≠ cid) : (closeClient s cid).1.client? id = s.client? id := by
    simp only [State.client?, closeClient_clients]
    exact find?_filter_drop cid id ne s.clients
  revert kept
  cases ev with
  | connected cid =>
    simp only [step]
    split
    · exact fun _ => heard
    split
    · exact fun _ => heard
    · intro _
      simp only [State.client?, List.find?_append] at heard ⊢
      cases h : s.clients.find? (·.id == id) with
      | none => rw [h] at heard; simp at heard
      | some c => rw [h] at heard; simpa using heard
  | bytes cid chunk =>
    simp only [step]
    split
    · exact fun _ => heard
    · rename_i c hc
      split
      · intro kept
        by_cases same : cid = id
        · subst same; simp at kept
        · rw [dropped cid (Ne.symm same)]
          exact heard
      · intro _
        by_cases same : cid = id
        · subst same
          apply feedMsgs_heard
          dsimp only
          have hid := client?_id hc
          have hc' : s.client? c.id = some c := by rw [hid]; exact hc
          rw [← hid, client?_setClient (c := { c with decoder := _, answered := false }) hc']
          rw [hc] at heard
          exact heard
        · have other : id ≠ c.id := by rw [client?_id hc]; exact Ne.symm same
          rw [feedMsgs_other cid _ _ (Ne.symm same)]
          dsimp only
          rw [setClient_other
              (c := { c with decoder := (c.decoder.feed chunk).1, answered := false }) other]
          exact heard
  | msg cid m =>
    intro _
    rw [step_msg]
    by_cases same : cid = id
    · subst same
      exact feedMsgs_heard cid [m] (s, []) heard
    · rw [feedMsgs_other cid _ _ (Ne.symm same)]
      exact heard
  | malformed cid =>
    simp only [step]
    split
    · exact fun _ => heard
    · intro kept
      by_cases same : cid = id
      · subst same; simp at kept
      · rw [dropped cid (Ne.symm same)]
        exact heard
  | closed cid =>
    intro _
    exact (dropped cid (fun h => held (by rw [h]))).symm ▸ heard
  | tick now =>
    simp only [step]
    split <;> exact fun _ => heard
  | ptyOut chunk => exact fun _ => heard
  | childExited o => exact fun _ => heard
  | stopped o => exact fun _ => heard
  | signal n => exact fun _ => heard
  | checkpointFailed => exact fun _ => heard
  | observed o => exact fun _ => heard
  | notified d => exact fun _ => heard

/-- …and so do events none of which hangs it up or asks to close it. -/
theorem trace_heard (s : State) (post : List Event) (id : Nat)
    (heard : (s.client? id).any (fun c => c.attached || c.waiting) = true)
    (kept : Effect.close id ∉ (trace step s post).2) (held : Event.closed id ∉ post) :
    ((trace step s post).1.client? id).any (fun c => c.attached || c.waiting) = true := by
  induction post generalizing s with
  | nil => exact heard
  | cons ev post ih =>
    simp only [trace, List.mem_append, List.mem_cons, not_or] at kept held ⊢
    exact ih _ (step_heard s ev id heard kept.1 fun h => held.1 h.symm) kept.2 held.2

/-- A connection whose record is attached or waiting is so in the roster. -/
theorem roster_heard (s : State) (id : Nat)
    (h : (s.client? id).any (fun c => c.attached || c.waiting) = true) :
    (s.roster.any fun c => c.id == id && (c.attached || c.waiting)) = true := by
  cases hc : s.client? id with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc, Option.any_some] at h
    exact List.any_eq_true.mpr
      ⟨c, client?_mem hc, by rw [client?_id hc, beq_self_eq_true, Bool.true_and]; exact h⟩

/-- **A connection that asked to wait is waiting**: along a trace from boot, once a read of a
connection decodes `wait` (`Msg.wait`) before any event ended the session, the connection is in
the roster attached or waiting after every later event, as long as it does not hang up
(`Event.closed`) and the daemon asks no close of it (`Effect.close`) from that read on, as an
ending, a malformed read and a `kill` from it do. -/
public theorem trace_bytes_wait_waiting (vt : Vt.Vt) (fields metadata : List (String × String))
    (pre : List Event) (quiet : ∀ e ∈ pre, (e.ends true).isNone) (id : Nat) (chunk : List UInt8)
    (post : List Event) {c : Client}
    (connected : (trace step (State.boot vt fields metadata) pre).1.client? id = some c)
    (read : Msg.wait ∈ (c.decoder.feed chunk).2)
    (kept :
      Effect.close id ∉
        (trace step (trace step (State.boot vt fields metadata) pre).1 (.bytes id chunk :: post)).2)
    (held : Event.closed id ∉ post) :
    ((trace step (State.boot vt fields metadata) (pre ++ .bytes id chunk :: post)).1.roster.any
        fun c => c.id == id && (c.attached || c.waiting)) = true := by
  have unended := trace_unended vt fields metadata pre quiet
  rw [trace_append]
  apply roster_heard
  simp only [trace, List.mem_append, not_or] at kept ⊢
  apply trace_heard _ post id _ kept.2 held
  have now := kept.1
  revert now
  simp only [step, connected]
  split
  · intro now
    simp at now
  · intro now
    have hid := client?_id connected
    have hc : (trace step (State.boot vt fields metadata) pre).1.client? c.id = some c := by
      rw [hid]; exact connected
    refine
      feedMsgs_wait id _ _ (c := { c with decoder := (c.decoder.feed chunk).1, answered := false })
        ?_ ((setClient_ended _ _).trans unended) read now
    rw [← hid]
    exact
      client?_setClient (c := { c with decoder := (c.decoder.feed chunk).1, answered := false }) hc

/-- A connection that connects to a booted session and sends `wait` is waiting: the case of
`trace_bytes_wait_waiting` with nothing before the connection and nothing after its `wait`. -/
public theorem trace_wait_waiting (vt : Vt.Vt) (fields metadata : List (String × String))
    (id : Nat) :
    ((trace step (State.boot vt fields metadata)
            [.connected id, .bytes id (Wire.encode .wait)]).1.roster.any
        fun c => c.id == id && (c.attached || c.waiting)) =
      true := by
  have dec :
      ({} : Wire.Decoder).feed (Wire.encode .wait) =
        ({ buf := [], errored := false }, [.wait]) := by
    have :=
      Wire.decode_encode_stream [.wait] (by
        intro m hm
        simp at hm
        subst hm
        exact ⟨by decide, trivial⟩)
    simpa [Wire.decode] using this
  have connected :
      (trace step (State.boot vt fields metadata) [.connected id]).1.client? id = some { id } := by
    simp [trace, step, State.boot, State.client?, maxClients]
  exact
    trace_bytes_wait_waiting vt fields metadata [.connected id] (by simp [Event.ends]) id _ []
      connected (by simp [dec])
      (by
        simp [trace, step, State.boot, State.client?, dec, feedMsgs, onMsg, State.setClient,
          maxClients])
      (by simp)

/-! ## What a session does as an event ends it -/

/-- An effect tells how the session ended exactly when it sends a message that tells it. -/
theorem Effect.tells_send (id : Nat) (m : Msg) :
    (Effect.send id m : Effect Plan).tells = true ↔ m.Tells := by
  cases m <;> simp [Effect.tells, Msg.Tells]

/-- No message an ending tells is an output frame. -/
theorem told_not_output (ending : Ending) (id : Nat) (m : Msg) (told : m ∈ ending.told) :
    (Effect.send id m : Effect Plan).isOutput = false := by
  cases ending with
  | program o =>
    simp only [Ending.told, List.mem_cons, List.not_mem_nil, or_false] at told
    rcases told with rfl | rfl <;> rfl
  | saved n =>
    simp only [Ending.told, List.mem_cons, List.not_mem_nil, or_false] at told
    subst told
    rfl
  | dismissed => simp [Ending.told] at told

/-- What an ending does after its output holds no output frame: its told messages, its closes and
its last three effects. -/
theorem ending_rest_no_output (roster : List Client) (ending : Ending) (keep : Bool) :
    ((roster.filter fun c => c.attached || c.waiting).flatMap
            (fun c => ending.told.map (Effect.send c.id)) ++
          roster.map (fun c => Effect.close c.id) ++
        [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit] :
          List (Effect Plan)).filter Effect.isOutput = [] := by
  rw [List.filter_eq_nil_iff]
  intro eff h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (⟨c, -, m, told, rfl⟩ | ⟨c, -, rfl⟩) | (rfl | rfl | rfl)
  · simp [told_not_output ending c.id m told]
  · simp [Effect.isOutput]
  · simp [Effect.isOutput]
  · cases keep <;> simp [Effect.isOutput]
  · simp [Effect.isOutput]

/-- An ending's effects: the output it flushes to its attached connections, then how it ended
told to each connection attached or waiting, every connection closed, and its last three. -/
theorem conclude_ending (s : State) (ending : Ending) (keep : Bool) :
    ∃ flush : List (Effect Plan),
      flush.all Effect.isOutput = true ∧
        (conclude s ending keep).2 =
          flush ++
            ((s.roster.filter fun c => c.attached || c.waiting).flatMap
                  (fun c => ending.told.map (Effect.send c.id)) ++
                s.roster.map (fun c => Effect.close c.id) ++
              [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit]) := by
  refine
    ⟨broadcast { s with ended := some ending, scan := (Terminal.Mediation.finish s.scan).2 }
        (Terminal.Mediation.finish s.scan).1, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro eff h
    obtain ⟨_, _, rfl⟩ := broadcast_output _ _ _ h
    rfl
  · rw [conclude_effects]
    simp only [List.append_assoc]
    rfl

/-- An ending is seen as it happens among the connections the protocol shows of a state exactly
when it is among the state's clients. -/
theorem peers_seen (s : State) : s.peers.any (·.attached) = seenBy s.roster := by
  simp [State.peers, State.roster, Client.peer, seenBy, Function.comp_def]

/-- What an ending tells the connections the protocol shows of a state, attached or waiting, and
the closes it asks of them, are what it tells and closes of the state's clients, in their order. -/
theorem peers_told (s : State) (ending : Ending) :
    (s.peers.filter fun p => p.attached || p.waiting).flatMap
          (fun p => ending.told.map (Effect.send p.id : Wire.Msg → Effect Plan)) =
        (s.roster.filter fun c => c.attached || c.waiting).flatMap
          (fun c => ending.told.map (Effect.send c.id)) ∧
      s.peers.map (fun p => (Effect.close p.id : Effect Plan)) =
        s.roster.map (fun c => Effect.close c.id) := by
  simp [State.peers, State.roster, Client.peer, List.filter_map, List.flatMap_map,
    Function.comp_def]

/-- **What a session does as an event ends it**: the effects of an event that ends the session are
exactly those `Ending.effects` lists of the connections the protocol shows, given the output they
flush: the stop of the session's processes, unless the stop ended it, and at the program's own end
the final screen; that output; how the session ended, told to each connection attached or
waiting; every connection closed; the end record; the save that keeps the session or the delete
that discards it, as the ending says; and the exit. -/
theorem step_ending_effects (s : State) (ev : Event) (ends : (ev.ends true).isSome = true) :
    (step s ev).2 = Ending.effects ev s.peers ((step s ev).2.filter Effect.isOutput) := by
  have split (stops : List (Effect Plan)) (quiet : stops.all (!·.isOutput) = true)
      (ending : Ending) (keep : Bool)
      (shape : Ending.effects ev s.peers =
        fun flush => stops ++ flush ++
            (s.peers.filter fun c => c.attached || c.waiting).flatMap
              (fun c => ending.told.map (Effect.send c.id)) ++
          s.peers.map (fun c => Effect.close c.id) ++
          [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit])
      (effects : (step s ev).2 = stops ++ (conclude s ending keep).2) :
      (step s ev).2 = Ending.effects ev s.peers ((step s ev).2.filter Effect.isOutput) := by
    obtain ⟨flush, outputs, concluded⟩ := conclude_ending s ending keep
    have none : stops.filter Effect.isOutput = [] := by
      rw [List.filter_eq_nil_iff]
      intro eff h
      simpa using (List.all_eq_true.mp quiet) eff h
    have all : flush.filter Effect.isOutput = flush :=
      List.filter_eq_self.mpr fun eff h => (List.all_eq_true.mp outputs) eff h
    rw [effects, concluded, List.filter_append, List.filter_append, none, all,
      ending_rest_no_output, List.nil_append, List.append_nil, shape]
    simp only [List.append_assoc, (peers_told s ending).1, (peers_told s ending).2]
  cases ev with
  | childExited o =>
    exact
      split [.stopProgram, .finalScreen] rfl (.program o) (!seenBy s.roster)
        (by rw [← peers_seen s]; rfl) (step_childExited_effects s o)
  | stopped o => exact split [] rfl (.program o) false rfl (step_stopped_effects s o)
  | signal n => exact split [.stopProgram] rfl (.saved n) true rfl (step_signal_effects s n)
  | _ => simp [Event.ends] at ends

/-- An event that ends the session leaves its terminal as it was. -/
theorem step_ending_terminal (s : State) (ev : Event) (ends : (ev.ends true).isSome = true) :
    (step s ev).1.terminal = s.terminal := by
  cases ev with
  | childExited o => rw [step_childExited_state]; rfl
  | stopped o => rfl
  | signal n => rw [step_signal_state]; rfl
  | _ => simp [Event.ends] at ends

/-- **Only an ending records, exits or keeps a final screen**: an event that does not end the
session asks for no end record, no final screen and no exit. -/
theorem step_unending_final (s : State) (ev : Event) (quiet : (ev.ends true).isNone = true) :
    (step s ev).2.all (!·.final) = true := by
  have none : ∀ seen, ev.ends seen = none := by
    intro seen
    cases ev <;> simp_all [Event.ends]
  rw [List.all_eq_true]
  intro eff h
  cases eff with
  | record r =>
    obtain ⟨e, keep, ends, -⟩ := (step_record_iff s ev r).mp h
    rw [none] at ends
    cases ends
  | finalScreen =>
    obtain ⟨o, rfl⟩ := (step_final_screen s ev).1.mp h
    simp [Event.ends] at quiet
  | exit =>
    have ends := (step_exit_iff s ev true).mp h
    rw [none] at ends
    cases ends
  | _ => rfl

/-- **Before a session ends, nothing else tells how it ended**: at a state that has not ended, an
event that does not end the session tells no connection how it ended. -/
theorem step_unending_untold (s : State) (unended : s.ended = none) (ev : Event)
    (quiet : (ev.ends true).isNone = true) : (step s ev).2.all (!·.tells) = true := by
  rw [List.all_eq_true]
  intro eff h
  cases eff with
  | send id m =>
    cases told : (Effect.send id m : Effect Plan).tells
    · rfl
    · exact absurd h (step_untold s ev unended quiet id m ((Effect.tells_send id m).mp told))
  | _ => rfl

/-- In the session a connection attached to, the protocol shows that connection attached: the
witness the kills of a daemon that tells nobody how its session ended, and of one that hangs up
first, start from. -/
theorem attached_peer_witness :
    ({ id := 1, attached := true, waiting := false } : Peer) ∈
      (trace step (State.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .bytes 1 (Wire.encode (.attach .writable 80 24))]).1.peers := by
  simp only [State.peers]
  exact List.mem_map.mpr ⟨_, client?_mem attached_client_witness, rfl⟩

/-- **The session's machine keeps the ending protocol** (`EndingProtocol`), whatever a handoff
loads, so long as it loads no ended session, as `Handoff.load` does not (`load_unended`): at every
state it reaches, an event that ends the session asks for exactly what `Ending.effects` lists and
leaves the terminal as it was; any other event asks for no end record, final screen or exit, and
before any ending tells nobody how the session ended. -/
theorem ending_protocol_holds {W : Type} (load : List UInt8 → Option (State × W))
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    EndingProtocol State.boot load step State.peers State.terminal := by
  intro o pre ev
  refine ⟨fun ends => ⟨?_, ?_⟩, fun quiet => ⟨?_, fun before => ?_⟩⟩
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s => exact congrArg some (step_ending_effects s ev ends)
  · rw [reach_snoc, Option.map_map]
    cases reach State.boot load step o pre with
    | none => rfl
    | some s => exact congrArg some (step_ending_terminal s ev ends)
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s => exact step_unending_final s ev quiet
  · cases o with
    | boot vt fields metadata =>
      rw [reach_boot]
      exact step_unending_untold _ (trace_unended vt fields metadata pre before) ev quiet
    | handed bytes =>
      unfold reach
      cases loaded : load bytes with
      | none => simp [Origin.start, loaded]
      | some r =>
        simp only [Origin.start, loaded, Option.map_some, Option.all_some]
        exact
          step_unending_untold _ (trace_unended_from r.1 (unended bytes r.1 r.2 loaded) pre before)
            ev quiet

/-! ## Only an ending or a writer's kill stops the program

What `stops_exactly` (`Challenge.lean`) states at every state a daemon runs, one message and one
event at a time: only an ending or a read whose messages reach a kill its sender may send asks
the stop, which such a read heeds; only a tick, a connection's leaving and an ending save, and
only an ending deletes the checkpoint; and a connection's close asks at most a save and the
report that the program lost focus. -/

/-- Only a kill from a connection that may send one asks the stop of the session's processes. -/
theorem onMsg_stops (s : State) (c : Client) (m : Msg) :
    (onMsg s c m).2.any Effect.stops = true → m = .kill ∧ (c.mode == .readOnly) = false := by
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [Effect.stops]

/-- No message saves the checkpoint or drops it. -/
theorem onMsg_unsaved (s : State) (c : Client) (m : Msg) :
    (onMsg s c m).2.all (fun e => !e.saves && !e.drops) = true := by
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [Effect.saves, Effect.drops]

/-- Only a kill closes its own connection, and only a writer's `detachAll` closes another, an
attached one. -/
theorem onMsg_closes (s : State) (c : Client) (m : Msg) (id : Nat)
    (closes : Effect.close id ∈ (onMsg s c m).2) :
    (m = .kill ∧ (c.mode == .readOnly) = false ∧ id = c.id) ∨
      (m = .detachAll ∧
        (c.mode == .readOnly) = false ∧ ∃ c' ∈ s.clients, c'.attached = true ∧ c'.id = id) := by
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs at closes
    dsimp only at closes
    repeat' split at closes
  all_goals simp_all
  obtain ⟨a, ⟨mem, attached⟩, rfl⟩ := closes
  exact ⟨a, mem, attached, rfl⟩

/-- A message other than an attach keeps its sender's record, attachment and mode. -/
theorem onMsg_rights (s : State) (c : Client) (m : Msg) (hc : s.client? c.id = some c)
    (other : ∀ mode cols rows, m ≠ .attach mode cols rows) :
    ∃ c', (onMsg s c m).1.client? c.id = some c' ∧ c'.attached = c.attached ∧ c'.mode = c.mode := by
  cases m with
  | attach mode cols rows => exact absurd rfl (other mode cols rows)
  | resize cols rows =>
    unfold onMsg
    dsimp only
    let c1 : Client :=
      { c with
        cols, rows }
    let c2 : Client := { c1 with answered := true }
    have h1 : (s.setClient c1).client? c.id = some c1 := client?_setClient (c := c1) hc
    have h2 : ((s.setClient c1).setClient c2).client? c.id = some c2 :=
      client?_setClient (c := c2) h1
    split
    · refine ⟨c1, ?_, rfl, rfl⟩
      unfold resizeOwned
      split
      · simp only [State.client?, resize_clients]; exact h1
      · exact h1
    · split
      · exact ⟨c1, h1, rfl, rfl⟩
      · refine ⟨c2, ?_, rfl, rfl⟩
        unfold controlResize
        split
        · exact h2
        · split
          · exact h2
          · simp only [State.client?, resize_clients]; exact h2
  | info
  | history
  | screen =>
    have h1 := client?_setClient (c := { c with answered := true }) hc
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · refine ⟨{ c with answered := true }, ?_, rfl, rfl⟩
      simp only [State.client?] at h1 ⊢
      exact h1
  | wait =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · exact
        ⟨{ c with waiting := true }, client?_setClient (c := { c with waiting := true }) hc, rfl,
          rfl⟩
  | _ =>
    refine ⟨c, ?_, rfl, rfl⟩
    unfold onMsg
    dsimp only
    repeat' split
    all_goals exact hc

/-- An attach of a connection not yet attached attaches it with the mode it asks for. -/
theorem onMsg_attach_rights (s : State) (c : Client) (mode : Mode) (cols rows : UInt32)
    (hc : s.client? c.id = some c) (fresh : c.attached = false) :
    ∃ c',
      (onMsg s c (.attach mode cols rows)).1.client? c.id = some c' ∧
        c'.attached = true ∧ c'.mode = mode := by
  unfold onMsg
  dsimp only
  split
  · rename_i attached
    rw [fresh] at attached
    cases attached
  · let c' : Client :=
      { c with
        attached := true, mode, seq := s.attachSeq, cols, rows }
    have h1 : (s.setClient c').client? c.id = some c' := client?_setClient (c := c') hc
    refine ⟨c', ?_, rfl, rfl⟩
    unfold resizeOwned
    split
    · simp only [State.client?, resize_clients]; exact h1
    · exact h1

/-- A batch's first round: a stopped batch keeps its accumulator, and otherwise the record the
identifier finds, if any, answers the message. -/
theorem feedMsgs_cons (id : Nat) (m : Msg) (rest : List Msg) (acc : State × List (Effect Plan)) :
    feedMsgs id (m :: rest) acc =
      feedMsgs id rest
        (if acc.2.contains (.close id) || acc.2.contains .exit then acc
        else
          match acc.1.client? id with
          | none => acc
          | some c' => ((onMsg acc.1 c' m).1, acc.2 ++ (onMsg acc.1 c' m).2)) := rfl

/-- **Only a kill its sender may send asks the stop**: when a batch from the connection whose
record is `c` asks the stop, its messages reach a kill while the connection may write
(`Kill.reached`). -/
theorem feedMsgs_stops_reached (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (c : Client) (found : acc.1.client? id = some c) (quiet : acc.2.any Effect.stops = false)
    (stops : (feedMsgs id msgs acc).2.any Effect.stops = true) :
    Kill.reached c.attached c.mode msgs = true := by
  induction msgs generalizing acc c with
  | nil =>
    change acc.2.any Effect.stops = true at stops
    rw [quiet] at stops
    cases stops
  | cons m rest ih =>
    have he := client?_id found
    have hc : acc.1.client? c.id = some c := by
      rw [he]; exact found
    rw [feedMsgs_cons] at stops
    by_cases halted : (acc.2.contains (.close id) || acc.2.contains .exit) = true
    · simp only [halted, ↓reduceIte] at stops
      simp only [Bool.or_eq_true, List.contains_iff_mem] at halted
      rcases halted with closed | exited
      · rw [feedMsgs_after_close id rest acc closed, quiet] at stops
        cases stops
      · rw [feedMsgs_after_exit id rest acc exited, quiet] at stops
        cases stops
    · simp only [halted, Bool.false_eq_true, ↓reduceIte, found] at stops
      have unstopped : m ≠ .kill → (onMsg acc.1 c m).2.any Effect.stops = false := fun nk => by
        cases h : (onMsg acc.1 c m).2.any Effect.stops
        · rfl
        · exact absurd (onMsg_stops _ _ _ h).1 nk
      have next :
        ∀ c',
          (onMsg acc.1 c m).1.client? c.id = some c' →
            (onMsg acc.1 c m).2.any Effect.stops = false →
            Kill.reached c'.attached c'.mode rest = true :=
        fun c' found' quiet' =>
        ih _ c'
          (by
            rw [← he]; exact found')
          (by simp [List.any_append, quiet, quiet']) stops
      have plain :
        (∀ mode cols rows, m ≠ .attach mode cols rows) →
          m ≠ .kill → Kill.reached c.attached c.mode rest = true :=
        fun na nk => by
        obtain ⟨c', found', att', mode'⟩ := onMsg_rights acc.1 c m hc na
        have reached := next c' found' (unstopped nk)
        rwa [att', mode'] at reached
      cases m with
      | kill =>
        cases hm : c.mode
        · simp [Kill.reached]
        · have refused :
            onMsg acc.1 c .kill = (acc.1, [.send c.id (.err "read-only".toUTF8.toList)]) := by
            rw [onMsg_kill, hm]
            rfl
          have reached :=
            next c
              (by
                rw [refused]; exact hc)
              (by
                rw [refused]; rfl)
          rw [hm] at reached
          simp [Kill.reached, reached]
      | attach mode cols rows =>
        cases attached : c.attached
        · obtain ⟨c', found', att', mode'⟩ := onMsg_attach_rights acc.1 c mode cols rows hc attached
          have reached := next c' found' (unstopped (by simp))
          rw [att', mode'] at reached
          simp [Kill.reached, reached]
        · have refused := onMsg_attach_already acc.1 c mode cols rows attached
          have reached :=
            next c
              (by
                rw [refused]; exact hc)
              (unstopped (by simp))
          rw [attached] at reached
          simp [Kill.reached, reached]
      | detachAll =>
        cases hm : c.mode
        · cases attached : c.attached
          · have same : (onMsg acc.1 c .detachAll).1 = acc.1 := by rw [onMsg_detachAll _ _ hm]
            have reached :=
              next c
                (by
                  rw [same]; exact hc)
                (unstopped (by simp))
            rw [attached, hm] at reached
            simp [Kill.reached, reached]
          · exfalso
            have closed : Effect.close id ∈ acc.2 ++ (onMsg acc.1 c .detachAll).2 := by
              rw [onMsg_detachAll _ _ hm]
              exact
                List.mem_append_right _
                  (List.mem_append_left _
                    (List.mem_map.mpr
                      ⟨c, List.mem_filter.mpr ⟨client?_mem found, attached⟩, by rw [he]⟩))
            rw [feedMsgs_after_close id rest _ closed] at stops
            simp [List.any_append, quiet, unstopped (by simp)] at stops
        · have refused :
            onMsg acc.1 c .detachAll = (acc.1, [.send c.id (.err "read-only".toUTF8.toList)]) := by
            simp [onMsg, hm]
          have reached :=
            next c
              (by
                rw [refused]; exact hc)
              (unstopped (by simp))
          rw [hm] at reached
          simp [Kill.reached, reached]
      | _ => simpa [Kill.reached] using plain (by simp) (by simp)

/-- **A kill its sender may send is heeded**: when a batch from the connection whose record is
`c`, in a state that holds one record under each identifier, reaches a kill while the connection
may write (`Kill.reached`), the batch ends with the stop and the close of the connection, after
effects that ask no stop. -/
theorem feedMsgs_kill_ends (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (c : Client) (held : Held acc.1) (found : acc.1.client? id = some c)
    (unclosed : Effect.close id ∉ acc.2) (running : Effect.exit ∉ acc.2)
    (reached : Kill.reached c.attached c.mode msgs = true) :
    ∃ front,
      (feedMsgs id msgs acc).2 = acc.2 ++ front ++ [.stopProgram, .close id] ∧
        front.all (!·.stops) = true := by
  induction msgs generalizing acc c with
  | nil => simp [Kill.reached] at reached
  | cons m rest ih =>
    have he := client?_id found
    have hc : acc.1.client? c.id = some c := by
      rw [he]; exact found
    have halted : (acc.2.contains (.close id) || acc.2.contains .exit) = false := by
      simp [unclosed, running]
    rw [feedMsgs_cons]
    simp only [halted, Bool.false_eq_true, ↓reduceIte, found]
    have heldNext : Held (onMsg acc.1 c m).1 :=
      onMsg_held acc.1 c m held (held.2 c (client?_mem found))
    have next :
      ∀ c',
        (onMsg acc.1 c m).1.client? c.id = some c' →
          Effect.close id ∉ (onMsg acc.1 c m).2 →
          (onMsg acc.1 c m).2.all (!·.stops) = true →
          Kill.reached c'.attached c'.mode rest = true →
          ∃ front,
            (feedMsgs id rest ((onMsg acc.1 c m).1, acc.2 ++ (onMsg acc.1 c m).2)).2 =
                acc.2 ++ front ++ [.stopProgram, .close id] ∧
              front.all (!·.stops) = true := by
      intro c' found' unclosed' quiet' reached'
      obtain ⟨front, eq, quiet⟩ :=
        ih ((onMsg acc.1 c m).1, acc.2 ++ (onMsg acc.1 c m).2) c' heldNext
          (by
            rw [← he]; exact found')
          (by simp [unclosed, unclosed']) (by simp [running, onMsg_no_exit]) reached'
      exact
        ⟨(onMsg acc.1 c m).2 ++ front, by
          rw [eq]; simp, by simp_all⟩
    have unstopped : m ≠ .kill → (onMsg acc.1 c m).2.all (!·.stops) = true := fun nk => by
      cases h : (onMsg acc.1 c m).2.any Effect.stops
      · simpa [List.any_eq_false] using h
      · exact absurd (onMsg_stops _ _ _ h).1 nk
    have open' : m ≠ .kill → m ≠ .detachAll → Effect.close id ∉ (onMsg acc.1 c m).2 :=
      fun nk nd h => by
      rcases onMsg_closes _ _ _ _ h with ⟨k, _⟩ | ⟨d, _⟩
      · exact nk k
      · exact nd d
    have plain :
      (∀ mode cols rows, m ≠ .attach mode cols rows) →
        m ≠ .kill →
        m ≠ .detachAll →
        Kill.reached c.attached c.mode rest = true →
        ∃ front,
          (feedMsgs id rest ((onMsg acc.1 c m).1, acc.2 ++ (onMsg acc.1 c m).2)).2 =
              acc.2 ++ front ++ [.stopProgram, .close id] ∧
            front.all (!·.stops) = true :=
      fun na nk nd r => by
      obtain ⟨c', found', att', mode'⟩ := onMsg_rights acc.1 c m hc na
      exact
        next c' found' (open' nk nd) (unstopped nk)
          (by
            rw [att', mode']; exact r)
    cases m with
    | kill =>
      cases hm : c.mode
      · have killed : onMsg acc.1 c .kill = (acc.1, [.stopProgram, .close id]) := by
          rw [onMsg_kill, hm, he]
          rfl
        rw [killed, feedMsgs_after_close id rest _ (by simp)]
        exact ⟨[], by simp, rfl⟩
      · have refused :
          onMsg acc.1 c .kill = (acc.1, [.send c.id (.err "read-only".toUTF8.toList)]) := by
          rw [onMsg_kill, hm]
          rfl
        rw [hm] at reached
        simp only [Kill.reached] at reached
        exact
          next c
            (by
              rw [refused]; exact hc)
            (by
              rw [refused]; simp)
            (by
              rw [refused]; rfl)
            (by
              rw [hm]; simpa using reached)
    | attach mode cols rows =>
      cases attached : c.attached
      · obtain ⟨c', found', att', mode'⟩ := onMsg_attach_rights acc.1 c mode cols rows hc attached
        rw [attached] at reached
        simp only [Kill.reached] at reached
        exact
          next c' found' (open' (by simp) (by simp)) (unstopped (by simp))
            (by
              rw [att', mode']; simpa using reached)
      · have refused := onMsg_attach_already acc.1 c mode cols rows attached
        rw [attached] at reached
        simp only [Kill.reached] at reached
        exact
          next c
            (by
              rw [refused]; exact hc)
            (open' (by simp) (by simp)) (unstopped (by simp))
            (by
              rw [attached]; simpa using reached)
    | detachAll =>
      cases hm : c.mode
      · cases attached : c.attached
        · have same : (onMsg acc.1 c .detachAll).1 = acc.1 := by rw [onMsg_detachAll _ _ hm]
          have noSelf : Effect.close id ∉ (onMsg acc.1 c .detachAll).2 := by
            rw [onMsg_detachAll _ _ hm]
            simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton,
              Effect.close.injEq, reduceCtorEq, or_false]
            rintro ⟨c'', ⟨mem, attached''⟩, rfl⟩
            have one := eq_of_id_eq held.1 mem (client?_mem found) he.symm
            rw [one, attached] at attached''
            cases attached''
          rw [attached, hm] at reached
          simp only [Kill.reached] at reached
          exact
            next c
              (by
                rw [same]; exact hc)
              noSelf (unstopped (by simp))
              (by
                rw [attached, hm]; simpa using reached)
        · rw [attached, hm] at reached
          simp [Kill.reached] at reached
      · have refused :
          onMsg acc.1 c .detachAll = (acc.1, [.send c.id (.err "read-only".toUTF8.toList)]) := by
          simp [onMsg, hm]
        rw [hm] at reached
        simp only [Kill.reached] at reached
        exact
          next c
            (by
              rw [refused]; exact hc)
            (by
              rw [refused]; simp)
            (unstopped (by simp))
            (by
              rw [hm]; simpa using reached)
    | _ => exact plain (by simp) (by simp) (by simp) (by simpa [Kill.reached] using reached)

/-- A read from a connection whose frames decode is its batch of messages, answered from its record
with the decoder it reached and no request yet answered. -/
theorem step_bytes_batch (s : State) (id : Nat) (chunk : List UInt8) (c : Client)
    (hc : s.client? id = some c) (healthy : (c.decoder.feed chunk).1.errored = false) :
    step s (.bytes id chunk) =
      feedMsgs id (c.decoder.feed chunk).2
        (s.setClient
            { c with
              decoder := (c.decoder.feed chunk).1, answered := false },
          []) := by
  simp [step, hc, healthy]

/-- **Only an ending or a writer's kill asks the stop**: an event whose effects ask the stop of the
session's processes ends the session, or is a read from a connection whose messages reach a kill
while it may write. -/
theorem step_stops_only (s : State) (ev : Event) (stops : (step s ev).2.any Effect.stops = true) :
    (ev.ends true).isSome = true ∨ ev.kills Wire.Decoder.feed s.client? = true := by
  cases ev with
  | childExited _
  | stopped _
  | signal _ => exact .inl rfl
  | bytes id chunk =>
    right
    cases hc : s.client? id with
    | none => simp [step, hc] at stops
    | some
      c =>
      simp only [Event.kills, hc, Option.any_some, Kill.chunk, Bool.and_eq_true, Bool.not_eq_true']
      cases healthy : (c.decoder.feed chunk).1.errored
      · rw [step_bytes_batch s id chunk c hc healthy] at stops
        have he := client?_id hc
        refine ⟨rfl, ?_⟩
        exact
          feedMsgs_stops_reached id _ _
            { c with
              decoder := (c.decoder.feed chunk).1, answered := false }
            (by
              rw [← he];
              exact
                client?_setClient
                  (by
                    rw [he]; exact hc))
            rfl stops
      · rw [step_bytes_malformed_close s id chunk c hc healthy] at stops
        obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
        rcases List.mem_cons.mp mem with rfl | mem
        · cases se
        · rcases closed_effects s id e (by simpa only [step] using mem) with rfl | rfl <;> cases se
  | msg id m =>
    right
    cases hc : s.client? id with
    | none => simp [step, hc] at stops
    | some c =>
      simp only [Event.kills, hc, Option.any_some]
      rw [step_msg] at stops
      exact feedMsgs_stops_reached id [m] (s, []) c hc rfl stops
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc] at stops
    | some c =>
      rw [step_malformed s id c hc] at stops
      obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
      rcases List.mem_cons.mp mem with rfl | mem
      · cases se
      · rcases closed_effects s id e (by simpa only [step] using mem) with rfl | rfl <;> cases se
  | closed id =>
    obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
    rcases closed_effects s id e mem with rfl | rfl <;> cases se
  | connected id =>
    simp only [step] at stops
    split at stops
    · simp at stops
    · split at stops <;> simp [Effect.stops] at stops
  | ptyOut chunk =>
    rw [step_ptyOut_effects] at stops
    obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
    rcases List.mem_append.mp mem with mem | mem
    · split at mem
      · cases mem
      · rw [List.mem_singleton.mp mem] at se
        cases se
    · obtain ⟨_, _, rfl⟩ := broadcast_sends _ _ e mem
      cases se
  | tick now =>
    simp only [step] at stops
    split at stops <;> simp [Effect.stops] at stops
  | observed _
  | checkpointFailed
  | notified _ => simp [step] at stops

/-- **Only a tick, a connection's leaving and an ending save, and only an ending drops the
checkpoint**: a read's messages ask neither, and the rest of the events neither. -/
theorem step_saves_only (s : State) (ev : Event) :
    ((step s ev).2.any Effect.saves = true →
        ev.isTick = true ∨
          ev.leaves Wire.Decoder.feed s.client? = true ∨ (ev.ends true).isSome = true) ∧
      ((step s ev).2.any Effect.drops = true → (ev.ends true).isSome = true) := by
  have batch :
    ∀ (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)),
      acc.2.all (fun e => !e.saves && !e.drops) = true →
        (feedMsgs id msgs acc).2.all (fun e => !e.saves && !e.drops) = true :=
    fun id msgs acc quiet =>
    feedMsgs_induct id msgs acc (P := fun acc => acc.2.all (fun e => !e.saves && !e.drops) = true)
      (fun acc c m _ _ _ _ quiet => by
        simp only [List.all_append, quiet, Bool.true_and]
        exact onMsg_unsaved acc.1 c m)
      quiet
  have none_of :
    ∀ effs : List (Effect Plan),
      effs.all (fun e => !e.saves && !e.drops) = true →
        effs.any Effect.saves = false ∧ effs.any Effect.drops = false :=
    fun effs quiet => by
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at quiet
    exact
      ⟨List.any_eq_false.mpr fun e mem => by simp [(quiet e mem).1],
        List.any_eq_false.mpr fun e mem => by simp [(quiet e mem).2]⟩
  cases ev with
  | childExited _
  | stopped _
  | signal _ => exact ⟨fun _ => .inr (.inr rfl), fun _ => rfl⟩
  | tick now =>
    refine ⟨fun _ => .inl rfl, fun drops => ?_⟩
    simp only [step] at drops
    split at drops <;> simp [Effect.drops] at drops
  | closed id =>
    refine ⟨fun _ => .inr (.inl rfl), fun drops => ?_⟩
    obtain ⟨e, mem, de⟩ := List.any_eq_true.mp drops
    rcases closed_effects s id e mem with rfl | rfl <;> cases de
  | bytes id chunk =>
    cases hc : s.client? id with
    | none => simp [step, hc]
    | some c =>
      cases healthy : (c.decoder.feed chunk).1.errored
      · rw [step_bytes_batch s id chunk c hc healthy]
        have quiet :=
          none_of _
            (batch id (c.decoder.feed chunk).2
              (s.setClient
                  { c with
                    decoder := (c.decoder.feed chunk).1, answered := false },
                [])
              rfl)
        rw [quiet.1, quiet.2]
        exact ⟨nofun, nofun⟩
      · refine ⟨fun _ => .inr (.inl (by simp [Event.leaves, hc, healthy])), fun drops => ?_⟩
        rw [step_bytes_malformed_close s id chunk c hc healthy] at drops
        obtain ⟨e, mem, de⟩ := List.any_eq_true.mp drops
        rcases List.mem_cons.mp mem with rfl | mem
        · cases de
        · rcases closed_effects s id e (by simpa only [step] using mem) with rfl | rfl <;> cases de
  | msg id m =>
    rw [step_msg]
    have quiet := none_of _ (batch id [m] (s, []) rfl)
    rw [quiet.1, quiet.2]
    exact ⟨nofun, nofun⟩
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc]
    | some c =>
      refine ⟨fun _ => .inr (.inl (by simp [Event.leaves, hc])), fun drops => ?_⟩
      rw [step_malformed s id c hc] at drops
      obtain ⟨e, mem, de⟩ := List.any_eq_true.mp drops
      rcases List.mem_cons.mp mem with rfl | mem
      · cases de
      · rcases closed_effects s id e (by simpa only [step] using mem) with rfl | rfl <;> cases de
  | connected id =>
    simp only [step]
    split
    · simp
    · split <;> simp [Effect.saves, Effect.drops]
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    have quiet :
      ((if (Terminal.Mediation.feed s.vt s.scan chunk).replies.isEmpty then []
              else [Effect.writePty (Terminal.Mediation.feed s.vt s.scan chunk).replies]) ++
              broadcast s (Terminal.Mediation.feed s.vt s.scan chunk).visible).all
          (fun e => !e.saves && !e.drops) =
        true := by
      refine List.all_eq_true.mpr fun e mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · split at mem
        · cases mem
        · rw [List.mem_singleton.mp mem]
          rfl
      · obtain ⟨_, _, rfl⟩ := broadcast_sends _ _ e mem
        rfl
    have none := none_of _ quiet
    dsimp only
    rw [none.1, none.2]
    exact ⟨nofun, nofun⟩
  | observed _
  | checkpointFailed
  | notified _ => simp [step]

/-- A connection's close asks at most a save and the report that the program lost focus. -/
theorem step_closed_closeOnly (s : State) (id : Nat) :
    (step s (.closed id)).2.all Effect.closeOnly = true :=
  List.all_eq_true.mpr fun e mem => by rcases closed_effects s id e mem with rfl | rfl <;> rfl

/-- A connection's close leaves the terminal as it was. -/
theorem step_closed_terminal (s : State) (id : Nat) :
    (step s (.closed id)).1.terminal = s.terminal := closeClient_vt s id

/-- Effects that ask no stop before the stop and the close of a connection end as a kill's. -/
theorem Kill.ends_append {Plan : Type} (id : Nat) (front : List (Effect Plan))
    (quiet : front.all (!·.stops) = true) :
    Kill.ends id (front ++ [.stopProgram, .close id]) = true := by
  induction front with
  | nil => simp [Kill.ends]
  | cons e front ih =>
    simp only [List.all_cons, Bool.and_eq_true] at quiet
    rcases front with _ | ⟨f, front⟩
    · simp_all [Kill.ends]
    · simp_all [Kill.ends]

/-- A read that opens with a kill its sender may send (`Kill.first`) asks exactly the stop and the
close of its connection, and leaves the terminal as it was (`step_kill_stops`). -/
theorem step_kill_first (s : State) (id : Nat) (chunk : List UInt8) (c : Client)
    (hc : s.client? id = some c) (first : Kill.first Wire.Decoder.feed c chunk = true) :
    (step s (.bytes id chunk)).2 = [.stopProgram, .close id] ∧
      (step s (.bytes id chunk)).1.terminal = s.terminal := by
  simp only [Kill.first, Bool.and_eq_true, Bool.not_eq_true'] at first
  obtain ⟨⟨healthy, writer⟩, opens⟩ := first
  have writable : c.mode = .writable := by cases hm : c.mode <;> simp_all
  cases fed : c.decoder.feed chunk with
  | mk dec msgs =>
    rw [fed] at opens healthy
    cases msgs with
    | nil => cases opens
    | cons m rest =>
      cases m <;> simp at opens
      have stops := step_kill_stops s id chunk hc writable fed healthy
      exact ⟨stops.1, stops.2.1⟩

/-- **A kill is heeded**: at a state that holds one record under each identifier, a read from a
connection whose messages reach a kill while it may write (`Kill.chunk`) ends with the stop and
the close of the connection, asking the stop once, after what the read's earlier messages asked,
and asks exactly those two when the kill opens the read (`Kill.first`). -/
theorem step_kill_heeded (s : State) (held : Held s) (id : Nat) (chunk : List UInt8) :
    Kill.heeded Wire.Decoder.feed (s.client? id) id chunk (step s (.bytes id chunk)).2 = true := by
  cases hc : s.client? id with
  | none => rfl
  | some c =>
    simp only [Kill.heeded, Option.all_some]
    cases kills : Kill.chunk Wire.Decoder.feed c chunk
    · rfl
    · simp only [Kill.chunk, Bool.and_eq_true, Bool.not_eq_true'] at kills
      obtain ⟨healthy, reached⟩ := kills
      have he := client?_id hc
      have ends : Kill.ends id (step s (.bytes id chunk)).2 = true := by
        rw [step_bytes_batch s id chunk c hc healthy]
        have ranked := held.2 c (client?_mem hc)
        obtain ⟨front, effects, quiet⟩ :=
          feedMsgs_kill_ends id (c.decoder.feed chunk).2
            (s.setClient
                { c with
                  decoder := (c.decoder.feed chunk).1, answered := false },
              [])
            { c with
              decoder := (c.decoder.feed chunk).1, answered := false }
            (setClient_held held ⟨ranked.1, ranked.2⟩)
            (by
              rw [← he];
              exact
                client?_setClient
                  (by
                    rw [he]; exact hc))
            (by simp) (by simp) reached
        rw [effects, List.nil_append]
        exact Kill.ends_append id front quiet
      have only :
        Kill.first Wire.Decoder.feed c chunk = true →
          Kill.only id (step s (.bytes id chunk)).2 = true :=
        fun first => by
        rw [(step_kill_first s id chunk c hc first).1]
        simp [Kill.only]
      simp only [ends, Bool.true_and, Bool.not_true, Bool.false_or]
      cases first : Kill.first Wire.Decoder.feed c chunk
      · rfl
      · simpa using only first

/-- **Every state a daemon runs holds its connections as a boot's trace does**, booted or loaded
from a handoff that holds them so (`Held`): one record under each identifier, each ranked as
`Ranked` says. -/
theorem reach_held {W : Type} {load : List UInt8 → Option (State × W)}
    (loaded : ∀ l s w, load l = some (s, w) → Held s) {o : Origin Vt.Vt} {pre : List Event}
    {s : State} (reached : reach State.boot load step o pre = some s) : Held s := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  rw [trace_step]
  refine run_held s0 pre ?_
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start, Option.some.injEq] at started
    subst started
    exact boot_held vt fields metadata
  | handed bytes =>
    simp only [Origin.start, Option.map_eq_some_iff] at started
    obtain ⟨⟨s', w⟩, l, rfl⟩ := started
    exact loaded bytes s' w l

/-! ## The stop -/

/-- **A session's end leaves none of its processes**: the stop's first signal is SIGHUP, and the
sequence ends every process of the program's group, when SIGKILL ends a process within the grace
(`Signal.Ends`) and a signal to the group reaches each of its members (`Os.Signal.Group`). -/
theorem ending_clean (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) (program : Nat)
    (alive : List Nat) (members : ∀ pid ∈ alive, member program pid = true) :
    (ending.head?.map (·.signal)) = some 1 ∧
      ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = [] := by
  rw [ending_eq]
  refine ⟨rfl, List.filter_eq_nil_iff.mpr fun pid mem => ?_⟩
  -- SIGKILL to the group reaches each process of it that SIGHUP left, which then ends
  have inGroup := members pid (List.mem_filter.mp mem).1
  simp [Stop.reach, group program pid inGroup, ends pid Stop.grace (Nat.le_refl _)]

/-- **The session's machine keeps the stop's discipline** (`StopsExactly`), whatever a handoff
loads, so long as it loads a session that holds its connections as a boot's trace does
(`Held`), as `Handoff.load` does (`load_valid`): at every state it reaches, only an ending or a
read whose messages reach a kill its sender may send asks the stop, which such a read heeds,
leaving the terminal as it was when the kill opens it; only a tick, a connection's leaving and an
ending save, and only an ending deletes the checkpoint; a connection's close asks at most a save
and the report that the program lost focus, and leaves the terminal as it was; and its stop
sequence sends SIGHUP first and ends every process of the program's group. -/
theorem stops_exactly_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Held s) :
    StopsExactly State.boot load step State.client? State.terminal Wire.Decoder.feed ending := by
  intro o pre ev id chunk gone ends member reaches group program alive members
  have clean :=
    ending_clean gone ends member reaches group program alive (List.all_eq_true.mp members)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, clean.1, clean.2⟩
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      cases stops : (step s ev).2.any Effect.stops
      · rfl
      · rcases step_stops_only s ev stops with ended | killed
        · simp [ended]
        · simp [killed]
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      obtain ⟨saved, dropped⟩ := step_saves_only s ev
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · cases saves : (step s ev).2.any Effect.saves
        · rfl
        · rcases saved saves with tick | leaves | ended
          · simp [tick]
          · simp [leaves]
          · simp [ended]
      · cases drops : (step s ev).2.any Effect.drops
        · rfl
        · simp [dropped drops]
  · cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s => exact step_kill_heeded s (reach_held loaded reached) id chunk
  · rw [reach_snoc, Option.map_map]
    cases reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Function.comp_apply]
      congr 1
      cases first : (s.client? id).any (Kill.first Wire.Decoder.feed · chunk)
      · rfl
      · cases hc : s.client? id with
        | none => simp [hc] at first
        | some c =>
          rw [hc, Option.any_some] at first
          exact (step_kill_first s id chunk c hc first).2
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s => exact step_closed_closeOnly s id
  · rw [reach_snoc, Option.map_map]
    cases reach State.boot load step o pre with
    | none => rfl
    | some s => exact congrArg some (step_closed_terminal s id)

end Linger.Session
