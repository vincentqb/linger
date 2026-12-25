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
theorem onMsg_no_record (s : State) (c : Peer) (m : Msg) (r : Record) :
    Effect.record r ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp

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
    · rcases closed_effects s id _ (by simpa only [step] using h) with h | h | ⟨_, _, h⟩ |
          ⟨_, _, h⟩ <;>
        cases h

/-- An event that does not end the session leaves no end record, whether the session ended before
or not. -/
theorem step_quiet_no_record (s : State) (ev : Event) (quiet : (ev.ends true).isNone = true)
    (r : Record) : Effect.record r ∉ (step s ev).2 := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | msg id m => exact step_msg_no_record s id m r
  | malformed id => exact step_malformed_no_record s id r
  | closed id =>
    intro h
    rcases closed_effects s id _ h with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | connected id =>
    simp only [step]
    split <;> (try split) <;> simp
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ h
      cases he
  | tick now =>
    simp only [step]
    split <;> simp
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    intro h
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ h
    cases h
  | observed o => simp [step]
  | notified d => simp [step]
  | dropped i n => simp [step]

/-- Once the session ended, an event that would end it asks only that the scanner's pending bytes
reach the attached clients (`flushOnly`): the first ending stands. -/
theorem step_ended_flush (s : State) (ev : Event) (ended : s.ended.isSome = true)
    (ends : (ev.ends true).isSome = true) : (step s ev).2 = flushOnly s := by
  cases ev with
  | childExited o =>
    simp only [step]
    split
    · rfl
    · contradiction
  | stopped o =>
    simp only [step]
    split
    · rfl
    · contradiction
  | signal n =>
    simp only [step]
    split
    · rfl
    · contradiction
  | _ => simp [Event.ends] at ends

/-- Before the session ended, an event leaves the name an end record exactly when it ends the
session, and the record is the one that ending leaves (`step_record_iff`). -/
theorem step_record_iff_unended (s : State) (ev : Event) (r : Record) (unended : s.ended = none) :
    Effect.record r ∈ (step s ev).2 ↔
      ∃ e keep, ev.ends (seenBy s.peers) = some (e, keep) ∧ r = e.record := by
  cases ev with
  | childExited
    o =>
    rw [step_childExited_effects s o unended, List.mem_cons, conclude_record_iff]
    simp [Event.ends]
  | stopped o =>
    rw [step_stopped_effects s o unended, conclude_record_iff]
    simp [Event.ends]
  | signal n =>
    rw [step_signal_effects s n unended, List.mem_cons, conclude_record_iff]
    simp [Event.ends]
  | msg id m => simp [step_msg_no_record, Event.ends]
  | malformed id => simp [step_malformed_no_record, Event.ends]
  | closed id =>
    simp only [Event.ends, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    rcases closed_effects s id _ h with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | connected id =>
    simp only [step]
    split <;> (try split) <;> simp [Event.ends]
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    simp only [Event.ends, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ h
      cases he
  | tick now =>
    simp only [step]
    split <;> simp [Event.ends]
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    simp only [Event.ends, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ h
    cases h
  | observed o => simp [step, Event.ends]
  | notified d => simp [step, Event.ends]
  | dropped i n => simp [step, Event.ends]

/-- **An end record says how the session ended, and only an ending leaves one**: along a trace
from boot whose events end nothing, the next event leaves the name an end record exactly when it
ends the session (`Event.ends`), and the record is the one that ending leaves (`Ending.record`).
So a daemon never records an ending that did not happen, nor one other than the one that did. -/
public theorem step_record_iff (vt : Vt.Vt) (fields metadata : List (String × String))
    (evs : List Event) (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (r : Record) :
    Effect.record r ∈ (step (trace step (State.boot vt fields metadata) evs).1 ev).2 ↔
      ∃ e keep,
        ev.ends (seenBy (trace step (State.boot vt fields metadata) evs).1.peers) = some (e, keep) ∧
          r = e.record :=
  step_record_iff_unended _ ev r (trace_unended vt fields metadata evs quiet)

/-- Only an ending leaves an end record, and the record is that ending's, whether the session ended
before or not: once it ended, an event that would end it again leaves none. -/
theorem step_record_of (s : State) (ev : Event) (r : Record)
    (recorded : Effect.record r ∈ (step s ev).2) :
    ∃ e keep, ev.ends (seenBy s.peers) = some (e, keep) ∧ r = e.record := by
  cases hs : s.ended with
  | none => exact (step_record_iff_unended s ev r hs).mp recorded
  | some first =>
    cases h : ev.ends true with
    | none => exact absurd recorded (step_quiet_no_record s ev (by simp [h]) r)
    | some x =>
      rw [step_ended_flush s ev (by simp [hs]) (by simp [h])] at recorded
      obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ recorded
      cases he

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
theorem onMsg_no_final (s : State) (c : Peer) (m : Msg) : Effect.finalScreen ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp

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
    · rcases closed_effects s id _ (by simpa only [step] using h) with h | h | ⟨_, _, h⟩ |
          ⟨_, _, h⟩ <;>
        cases h

/-- **A program's own end leaves its final screen, and nothing else does**: before the session
ended, an event asks for the session's terminal as the name's final screen exactly when it is the
program's own end, seen or not, and then first of all, so that the screen is what the program left.
A kill and a signal to the daemon ask for none. -/
theorem step_final_screen (s : State) (ev : Event) (unended : s.ended = none) :
    (Effect.finalScreen ∈ (step s ev).2 ↔ ∃ o, ev = .childExited o) ∧
      ∀ o, ∃ rest, (step s (.childExited o)).2 = .finalScreen :: rest := by
  refine ⟨?_, fun o => ⟨_, step_childExited_effects s o unended⟩⟩
  cases ev with
  | childExited o => simp [step_childExited_effects s o unended]
  | stopped o =>
    simp only [reduceCtorEq, exists_false, iff_false]
    rw [step_stopped_effects s o unended]
    exact conclude_no_final s _ _
  | signal n =>
    simp only [reduceCtorEq, exists_false, iff_false]
    rw [step_signal_effects s n unended]
    intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact conclude_no_final s _ _ h
  | msg id m =>
    simp only [reduceCtorEq, exists_false, iff_false]
    exact step_msg_no_final s id m
  | malformed id =>
    simp only [reduceCtorEq, exists_false, iff_false]
    exact step_malformed_no_final s id
  | closed id =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro h
    rcases closed_effects s id _ h with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | connected id =>
    simp only [reduceCtorEq, exists_false, iff_false, step]
    split <;> (try split) <;> simp
  | ptyOut chunk =>
    simp only [reduceCtorEq, exists_false, iff_false]
    rw [step_ptyOut_effects]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ h
      cases he
  | tick now =>
    simp only [reduceCtorEq, exists_false, iff_false, step]
    split <;> simp
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro h
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ h
    cases h
  | observed o => simp [step]
  | notified d => simp [step]
  | dropped i n => simp [step]

/-- An event that does not end the session saves no final screen, whether the session ended
before or not. -/
theorem step_quiet_no_final (s : State) (ev : Event) (quiet : (ev.ends true).isNone = true) :
    Effect.finalScreen ∉ (step s ev).2 := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | msg id m => exact step_msg_no_final s id m
  | malformed id => exact step_malformed_no_final s id
  | closed id =>
    intro h
    rcases closed_effects s id _ h with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | connected id =>
    simp only [step]
    split <;> (try split) <;> simp
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    intro h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ h
      cases he
  | tick now =>
    simp only [step]
    split <;> simp
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    intro h
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ h
    cases h
  | observed o => simp [step]
  | notified d => simp [step]
  | dropped i n => simp [step]

/-- Only a program's own end saves a final screen, whether the session ended before or not. -/
theorem step_final_of (s : State) (ev : Event) (saved : Effect.finalScreen ∈ (step s ev).2) :
    ∃ o, ev = .childExited o := by
  cases hs : s.ended with
  | none => exact (step_final_screen s ev hs).1.mp saved
  | some first =>
    cases h : ev.ends true with
    | none => exact absurd saved (step_quiet_no_final s ev (by simp [h]))
    | some x =>
      rw [step_ended_flush s ev (by simp [hs]) (by simp [h])] at saved
      obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ saved
      cases he

/-- Along a trace, every end record is one an ending of the trace leaves, whatever the state
before it: an event that ends the session leaves its ending's, and once the session ended no event
leaves another. -/
theorem trace_record_of (s : State) (evs : List Event) (r : Record)
    (recorded : Effect.record r ∈ (trace step s evs).2) :
    ∃ ev ∈ evs, ∃ e, (ev.ends true).map (·.1) = some e ∧ r = e.record := by
  induction evs generalizing s with
  | nil => simp [trace] at recorded
  | cons ev evs rest =>
    simp only [trace, List.mem_append] at recorded
    rcases recorded with now | later
    · obtain ⟨e, keep, ends, rfl⟩ := step_record_of s ev r now
      refine ⟨ev, by simp, e, ?_, rfl⟩
      rw [Event.ends_fst ev true (seenBy s.peers)]
      simp [ends]
    · obtain ⟨ev', member, e, ends, rfl⟩ := rest _ later
      exact ⟨ev', List.mem_cons_of_mem _ member, e, ends, rfl⟩

/-- **Every record a daemon writes reads back as a running session's, or as its ending**: along a
trace whose events before the last end nothing, as a daemon's do, since it stops at its first
ending, each record the daemon writes, a `running` one, as it writes before the program starts and
while it runs, or an end record the trace's effects ask for, decodes back, through a save that
keeps what it wrote (`Record.Kept`), as a running session's, whose ending a reader that holds the
name did not see, or as the record of the ending of the trace's last event. -/
public theorem records_kept_or_unknown (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) (s : State) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (r : Record)
    (written : (∃ seen, r = .running seen) ∨ Effect.record r ∈ (trace step s (evs ++ [ev])).2) :
    (∃ seen, (afterSave (Record.encode r)).bind Record.decode = some (.running seen)) ∨
      ∃ e,
        (ev.ends true).map (·.1) = some e ∧
          (afterSave (Record.encode r)).bind Record.decode = some e.record := by
  rw [kept]
  rcases written with ⟨seen, rfl⟩ | written
  · exact .inl ⟨seen, by simp [Record.decode_encode]⟩
  · obtain ⟨ev', member, e, ends, rfl⟩ := trace_record_of s _ r written
    rcases List.mem_append.mp member with early | last
    · have none := quiet ev' early
      rw [Option.isNone_iff_eq_none] at none
      simp [none] at ends
    · rw [List.mem_singleton.mp last] at ends
      exact .inr ⟨e, ends, by simp [Record.decode_encode]⟩

/-- Before the session ended, an event that ends it asks first of all what `Event.endsWith` says
(`step_ending_order`). -/
theorem step_ending_order_unended (s : State) (ev : Event) (e : Ending) (keep : Bool)
    (unended : s.ended = none) (ends : ev.ends (seenBy s.peers) = some (e, keep)) :
    ∃ rest, (step s ev).2 = ev.endsWith ++ rest := by
  cases ev with
  | childExited o => exact ⟨_, step_childExited_effects s o unended⟩
  | stopped o => exact ⟨_, rfl⟩
  | signal n => exact ⟨_, step_signal_effects s n unended⟩
  | _ => simp [Event.ends] at ends

/-- **An ending first keeps or hangs up what it must**: along a trace from boot whose events end
nothing, an event that ends the session asks first of all what `Event.endsWith` says, before it
tells anyone how the session ended or leaves its end record: at the program's own end, that the name
keep the program's final screen; at a signal to the daemon, that the program hang up; and nothing at
the end a kill asked for. -/
public theorem step_ending_order (vt : Vt.Vt) (fields metadata : List (String × String))
    (evs : List Event) (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (e : Ending)
    (keep : Bool)
    (ends :
      ev.ends (seenBy (trace step (State.boot vt fields metadata) evs).1.peers) = some (e, keep)) :
    ∃ rest, (step (trace step (State.boot vt fields metadata) evs).1 ev).2 = ev.endsWith ++ rest :=
  step_ending_order_unended _ ev e keep (trace_unended vt fields metadata evs quiet) ends

/-- Before the session ended, a signal to the daemon hangs the program up before every message that
tells how the session ended and before its end record (`step_hangs_up_before`). -/
theorem step_hangs_up_before_unended (s : State) (n : UInt8) (unended : s.ended = none) :
    ∃ rest,
      (step s (.signal n)).2 = .hangUp :: rest ∧
        Effect.record (.saved n) ∈ rest ∧
        ∀ c ∈ s.peers,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved n) ∈ rest := by
  obtain ⟨front, effects, -, heard⟩ := conclude_shape s (.saved n) true
  refine ⟨_, step_signal_effects s n unended, ?_, fun c hc listening => ?_⟩
  · rw [effects]
    simp [Ending.record]
  · rw [effects]
    exact List.mem_append_left _ ((heard c hc listening).subset (by simp [Ending.told]))

/-- **A program hears that its daemon stops before anyone hears that its session ended**: along a
trace from boot whose events end nothing, a signal to the daemon hangs the program up before every
message that tells how the session ended and before its end record. -/
public theorem step_hangs_up_before (vt : Vt.Vt) (fields metadata : List (String × String))
    (evs : List Event) (quiet : ∀ e ∈ evs, (e.ends true).isNone) (n : UInt8) :
    ∃ rest,
      (step (trace step (State.boot vt fields metadata) evs).1 (.signal n)).2 = .hangUp :: rest ∧
        Effect.record (.saved n) ∈ rest ∧
        ∀ c ∈ (trace step (State.boot vt fields metadata) evs).1.peers,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved n) ∈ rest :=
  step_hangs_up_before_unended _ n (trace_unended vt fields metadata evs quiet)

/-! ## Who hears an ending, and when -/

/-- A presentation broadcast is only output frames. -/
theorem broadcast_output (s : State) (bytes after : List UInt8) :
    ∀ eff ∈ broadcast s bytes after, ∃ id chunk, eff = .send id (.output chunk) := by
  intro eff h
  obtain ⟨_, -, -, _, rfl⟩ := broadcast_mem s bytes after eff h
  exact ⟨_, _, rfl⟩

/-- Before the session ends, no message is answered with how it ended: an attach shows the screen
and a wait waits. -/
theorem onMsg_untold (s : State) (c : Peer) (m : Msg) (unended : s.ended = none) (id : Nat)
    (m' : Msg) (tells : m'.Tells) : Effect.send id m' ∉ (onMsg s c m).2 := by
  cases m' <;> simp only [Msg.Tells] at tells
  all_goals
    cases m
    all_goals
      unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
        outputMsgs
      dsimp only
      repeat' split
    all_goals simp_all [setClient_ended, Outbox.sized]

/-- Before the session ends, an event that does not end it tells nobody how it ended. -/
theorem step_untold (s : State) (ev : Event) (unended : s.ended = none)
    (quiet : (ev.ends true).isNone) (id : Nat) (m : Msg) (tells : m.Tells) :
    Effect.send id m ∉ (step s ev).2 := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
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
      · rcases closed_effects s cid _ (by simpa only [step] using h) with h | h | ⟨_, _, h⟩ |
            ⟨_, _, h⟩ <;>
          cases h
  | closed cid =>
    intro h
    rcases closed_effects s cid _ h with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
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
    · obtain ⟨_, _, he⟩ := broadcast_output _ _ _ _ h
      cases he
      exact tells
  | tick now =>
    simp only [step]
    split <;> simp
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    intro h
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ h
    cases h
    exact tells
  | observed o => simp [step]
  | notified d => simp [step]
  | dropped i n => simp [step]

/-- An ending tells each client attached or waiting how the session ended, and nobody else
anything of it. -/
theorem conclude_told_iff (s : State) (ending : Ending) (keep : Bool) (id : Nat) (m : Msg)
    (tells : m.Tells) :
    Effect.send id m ∈ (conclude s ending keep).2 ↔
      m ∈ ending.told ∧ (s.peers.any fun c => c.id == id && (c.attached || c.waiting)) = true := by
  rw [conclude_effects]
  dsimp only
  constructor
  · intro h
    simp only [List.mem_append] at h
    rcases h with ((flush | notify) | close) | tail
    · obtain ⟨_, _, he⟩ := broadcast_output _ _ _ _ flush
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
          (s.peers.any fun c => c.id == id && (c.attached || c.waiting)) = true := by
  cases ev with
  | childExited
    o =>
    rw [step_childExited_effects s o unended, List.mem_cons, conclude_told_iff _ _ _ _ _ tells]
    simp [Event.ends, conclude_record_iff]
  | stopped o =>
    rw [step_stopped_effects s o unended, conclude_told_iff _ _ _ _ _ tells]
    simp [Event.ends, conclude_record_iff]
  | signal
    n =>
    rw [step_signal_effects s n unended, List.mem_cons, conclude_told_iff _ _ _ _ _ tells]
    simp [Event.ends, conclude_record_iff]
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
  | checkpointSaved w =>
    simpa [Event.ends] using step_untold s (.checkpointSaved w) unended rfl id m tells
  | checkpointLate => simpa [Event.ends] using step_untold s .checkpointLate unended rfl id m tells
  | dropped i n => simpa [Event.ends] using step_untold s (.dropped i n) unended rfl id m tells

/-- An event that does not end the session leaves its ending as it was, ended or not. -/
theorem step_ended_eq (s : State) (ev : Event) (quiet : (ev.ends true).isNone) :
    (step s ev).1.ended = s.ended := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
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
  | checkpointSaved w => rfl
  | checkpointLate => rfl
  | dropped i n => rfl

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
        ((trace step (State.boot vt fields metadata) evs).1.peers.any
            fun c => c.id == id && (c.attached || c.waiting)) = true :=
  step_told_iff _ (trace_unended vt fields metadata evs quiet) ev id m tells

/-! ## A connection that asked to wait is waiting -/

/-- A message from a connection attached or waiting that asks no close of it leaves it attached or
waiting: no such message detaches its sender or ends its wait, and none drops its record. -/
theorem onMsg_heard (s : State) (c : Peer) (m : Msg) (hc : s.client? c.id = some c)
    (heard : (c.attached || c.waiting) = true) (kept : Effect.close c.id ∉ (onMsg s c m).2) :
    ((onMsg s c m).1.client? c.id).any (fun c => c.attached || c.waiting) = true := by
  suffices h : ∃ c', (onMsg s c m).1.client? c.id = some c' ∧ (c'.attached || c'.waiting) = true by
    obtain ⟨c', h1, h2⟩ := h
    rw [h1]
    exact h2
  cases m with
  | detachAll =>
    cases hmode : c.mode
    · rw [onMsg_detachAll s c hmode] at kept ⊢
      refine ⟨{ c with attached := false }, ?_, ?_⟩
      · show (detachEvery s).client? c.id = _
        rw [detachEvery_client?, hc]
        rfl
      · cases ha : c.attached
        · simpa [ha] using heard
        · refine absurd (List.mem_append_left _ (List.mem_append_right _ ?_)) kept
          exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨client?_mem hc, ha⟩, rfl⟩
    · refine ⟨c, ?_, heard⟩
      unfold onMsg
      simp [hmode, hc]
  | attach mode cols rows =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, heard⟩
    · let c' : Peer :=
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
      have h1 : (s.setClient c').client? c.id = some c' := client?_setClient (c := c') hc
      refine ⟨c', ?_, rfl⟩
      split
      · exact h1
      · unfold resizeOwned
        split
        · simp only [State.client?, resize_clients]; exact h1
        · exact h1
  | input bytes =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, heard⟩
    · split
      · exact ⟨c, hc, heard⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl), heard⟩
        · exact ⟨_, client?_setClient_of rfl hc, heard⟩
  | keys ks =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, heard⟩
    · split
      · exact ⟨c, hc, heard⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl), heard⟩
        · exact ⟨_, client?_setClient_of rfl hc, heard⟩
  | resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · split
      · exact ⟨_, client?_setClient (c := { c with cols, rows }) hc, heard⟩
      · exact ⟨c, hc, heard⟩
    · split
      · exact ⟨_, freshen_found hc rfl, heard⟩
      · refine ⟨c, ?_, heard⟩
        unfold controlResize
        split
        · exact hc
        · split
          · exact hc
          · simp only [State.client?, resize_clients]; exact hc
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
theorem onMsg_wait (s : State) (c : Peer) (hc : s.client? c.id = some c)
    (unended : s.ended = none) :
    (onMsg s c .wait).1.client? c.id = some { c with waiting := true } := by
  unfold onMsg
  simp only [unended]
  exact client?_setClient (c := { c with waiting := true }) hc

/-- A message from a connection the session holds, after effects that ask neither the
connection's close nor the daemon's exit, is answered as `onMsg` answers it. -/
theorem feedMsgs_one (id : Nat) (m : Msg) (acc : State × List (Effect Plan)) {c : Peer}
    (open' : Effect.close id ∉ acc.2) (live : Effect.exit ∉ acc.2)
    (hc : acc.1.client? id = some c) :
    feedMsgs id [m] acc = ((onMsg acc.1 c m).1, acc.2 ++ (onMsg acc.1 c m).2) := by
  have h1 : acc.2.contains (.close id) = false := by simpa using open'
  have h2 : acc.2.contains .exit = false := by simpa using live
  simp only [feedMsgs, List.foldl_cons, List.foldl_nil, h1, h2, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, hc]

/-- A batch of messages only adds effects after those before it. -/
theorem feedMsgs_grows (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)) :
    ∃ more, (feedMsgs id msgs acc).2 = acc.2 ++ more :=
  feedMsgs_induct id msgs acc (P := fun r => ∃ more, r.2 = acc.2 ++ more)
    (fun current c m _ _ _ _ ⟨more, h⟩ => ⟨more ++ (onMsg current.1 c m).2, by simp [h]⟩)
    ⟨[], by simp⟩

/-- A batch of messages that asks no close of a connection leaves it attached or waiting if it
was. -/
theorem feedMsgs_heard (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (heard : (acc.1.client? id).any (fun c => c.attached || c.waiting) = true)
    (kept : Effect.close id ∉ (feedMsgs id msgs acc).2) :
    ((feedMsgs id msgs acc).1.client? id).any (fun c => c.attached || c.waiting) = true :=
  feedMsgs_induct id msgs acc
    (P := fun r =>
      Effect.close id ∉ r.2 → (r.1.client? id).any (fun c => c.attached || c.waiting) = true)
    (fun current c m _ _ _ hc h shut => by
      have hid := client?_id hc
      subst hid
      simp only [List.mem_append, not_or] at shut
      have was := h shut.1
      rw [hc] at was
      exact onMsg_heard current.1 c m hc was shut.2)
    (fun _ => heard) kept

/-- A batch of messages that holds a `wait`, before the session ended, and asks no close of its
connection, leaves the connection attached or waiting. -/
theorem feedMsgs_wait (id : Nat) (msgs : List Msg) (s : State) {c : Peer}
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
        exact onMsg_sender s c m hc)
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
  refine feedMsgs_heard _ _ _ ?_ kept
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
  | msg cid m =>
    intro kept
    by_cases same : cid = id
    · subst same
      rw [step_msg] at kept ⊢
      exact feedMsgs_heard cid [m] (s, []) heard kept
    by_cases hm : m = .detachAll
    · subst hm
      cases hc : s.client? cid with
      | none => simpa [step, hc] using heard
      | some c =>
        rw [step_msg_some hc] at kept ⊢
        cases hmode : c.mode
        · rw [onMsg_detachAll s c hmode] at kept ⊢
          cases hd : s.client? id with
          | none => simp [hd] at heard
          | some d =>
            rw [hd] at heard
            show ((detachEvery s).client? id).any _ = true
            rw [detachEvery_client?, hd]
            cases ha : d.attached
            · simpa [ha] using heard
            · refine absurd (List.mem_append_left _ (List.mem_append_right _ ?_)) kept
              exact
                List.mem_map.mpr
                  ⟨d, List.mem_filter.mpr ⟨client?_mem hd, ha⟩, by rw [client?_id hd]⟩
        · have e : onMsg s c .detachAll = (s, [.send c.id (.err "read-only".toUTF8.toList)]) := by
            unfold onMsg
            simp [hmode]
          rw [e]
          exact heard
    · rw [step_msg, feedMsgs_other cid _ _ (Ne.symm same) (by simpa using Ne.symm hm)]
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
  | ptyOut chunk =>
    exact fun _ => Eq.trans (marks_any (ptyOut_marks s chunk) _ (fun _ _ => rfl) id) heard
  | childExited o =>
    exact fun _ =>
      Eq.trans (marks_any ⟨fun _ => false, .inr (childExited_marks s o)⟩ _ (fun _ _ => rfl) id)
        heard
  | stopped o =>
    exact fun _ =>
      Eq.trans (marks_any ⟨fun _ => false, .inr (stopped_marks s o)⟩ _ (fun _ _ => rfl) id) heard
  | signal n =>
    exact fun _ =>
      Eq.trans (marks_any ⟨fun _ => false, .inr (signal_marks s n)⟩ _ (fun _ _ => rfl) id) heard
  | checkpointFailed => exact fun _ => heard
  | observed o => exact fun _ => heard
  | notified d => exact fun _ => heard
  | checkpointSaved w => exact fun _ => heard
  | checkpointLate => exact fun _ => heard
  | dropped i n =>
    intro _
    show ((s.countDrop i n).client? id).any (fun c => c.attached || c.waiting) = true
    rw [client?_countDrop]
    cases hc : s.client? id with
    | none => simp [hc] at heard
    | some c =>
      simp only [hc, Option.any_some] at heard
      simp only [Option.map_some, Option.any_some]
      split <;> exact heard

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
    (s.peers.any fun c => c.id == id && (c.attached || c.waiting)) = true := by
  cases hc : s.client? id with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc, Option.any_some] at h
    exact List.any_eq_true.mpr
      ⟨c, client?_mem hc, by rw [client?_id hc, beq_self_eq_true, Bool.true_and]; exact h⟩

/-- **A connection that asked to wait is waiting**: along a trace from boot, once a connection's
`wait` (`Msg.wait`) is stepped before any event ended the session, the connection is in the roster
attached or waiting after every later event, as long as it does not hang up (`Event.closed`) and
the daemon asks no close of it (`Effect.close`) from that message on, as an ending, bytes its
framer cannot read and a `kill` from it do. -/
public theorem trace_msg_wait_waiting (vt : Vt.Vt) (fields metadata : List (String × String))
    (pre : List Event) (quiet : ∀ e ∈ pre, (e.ends true).isNone) (id : Nat) (post : List Event)
    {c : Peer} (connected : (trace step (State.boot vt fields metadata) pre).1.client? id = some c)
    (kept :
      Effect.close id ∉
        (trace step (trace step (State.boot vt fields metadata) pre).1 (.msg id .wait :: post)).2)
    (held : Event.closed id ∉ post) :
    ((trace step (State.boot vt fields metadata) (pre ++ .msg id .wait :: post)).1.peers.any
        fun c => c.id == id && (c.attached || c.waiting)) = true := by
  have unended := trace_unended vt fields metadata pre quiet
  rw [trace_append]
  apply roster_heard
  simp only [trace, List.mem_append, not_or] at kept ⊢
  apply trace_heard _ post id _ kept.2 held
  have now := kept.1
  rw [step_msg] at now ⊢
  exact feedMsgs_wait id _ _ connected unended (List.mem_singleton_self _) now

/-- A connection that connects to a booted session and sends `wait` is waiting: the case of
`trace_msg_wait_waiting` with nothing before the connection and nothing after its `wait`. -/
public theorem trace_wait_waiting (vt : Vt.Vt) (fields metadata : List (String × String))
    (id : Nat) :
    ((trace step (State.boot vt fields metadata) [.connected id, .msg id .wait]).1.peers.any
        fun c => c.id == id && (c.attached || c.waiting)) =
      true := by
  have connected :
      (trace step (State.boot vt fields metadata) [.connected id]).1.client? id = some { id } := by
    simp [trace, step, State.boot, State.client?, maxClients]
  exact
    trace_msg_wait_waiting vt fields metadata [.connected id] (by simp [Event.ends]) id []
      connected (by simp [trace, step, State.boot, State.client?, onMsg, State.setClient, maxClients])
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
theorem ending_rest_no_output (roster : List Peer) (ending : Ending) (keep : Bool) :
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
            ((s.peers.filter fun c => c.attached || c.waiting).flatMap
                  (fun c => ending.told.map (Effect.send c.id)) ++
                s.peers.map (fun c => Effect.close c.id) ++
              [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit]) := by
  refine
    ⟨broadcast s (Terminal.Mediation.finish s.scan).1
        (Terminal.Mediation.finish (Output.outside s.scan)).1, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro eff h
    obtain ⟨_, _, rfl⟩ := broadcast_output _ _ _ _ h
    rfl
  · rw [conclude_effects]
    simp only [List.append_assoc]
    rfl

/-- **What a session does as an event ends it**: the effects of an event that ends a session that
had not ended are exactly those `Ending.effects` lists of the connections the protocol shows, given
the output they flush: the stop of the session's processes, unless the stop ended it, and at the
program's own end the final screen; that output; how the session ended, told to each connection
attached or waiting; every connection closed; the end record; the save that keeps the session or
the delete that discards it, as the ending says; and the exit. -/
theorem step_ending_effects (s : State) (ev : Event) (unended : s.ended = none)
    (ends : (ev.ends true).isSome = true) :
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
    simp only [List.append_assoc]
  cases ev with
  | childExited o =>
    exact
      split [.finalScreen] rfl (.program o) (!seenBy s.peers || o.interrupts)
        rfl (step_childExited_effects s o unended)
  | stopped o => exact split [] rfl (.program o) false rfl (step_stopped_effects s o unended)
  | signal n =>
    exact split [.hangUp] rfl (.saved n) true rfl (step_signal_effects s n unended)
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
session asks for no end record, no final screen and no exit, whether the session ended before or
not. -/
theorem step_unending_final (s : State) (ev : Event) (quiet : (ev.ends true).isNone = true) :
    (step s ev).2.all (!·.final) = true := by
  rw [List.all_eq_true]
  intro eff h
  cases eff with
  | record r => exact absurd h (step_quiet_no_record s ev quiet r)
  | finalScreen => exact absurd h (step_quiet_no_final s ev quiet)
  | exit =>
    have ends := step_exit_ends s ev true h
    rw [Option.isNone_iff_eq_none] at quiet
    rw [quiet] at ends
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
    ({ id := 1, attached := true, seq := 1, waiting := false } : Peer) ∈
      (trace step (State.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 80 24)]).1.peers :=
  client?_mem attached_client_witness

/-- **A wait marks its connection waiting**: before the session ends, a `wait` from a connection
the protocol shows leaves that connection's record waiting, so that the ending tells it. -/
theorem step_wait_waiting (s : State) (unended : s.ended = none) (id : Nat) :
    (!s.peers.any (·.id == id) ||
        (step s (.msg id .wait)).1.peers.any fun p => p.id == id && p.waiting) =
      true := by
  cases hc : s.client? id with
  | none =>
    have absent : s.peers.any (·.id == id) = false := by
      have shown := client?_isSome s id
      rw [hc] at shown
      exact shown.symm
    simp [absent]
  | some c =>
    have own := client?_id hc
    have answer : step s (.msg id .wait) = (s.setClient { c with waiting := true }, []) := by
      rw [step_msg_some hc .wait]
      simp [onMsg, unended]
    have found :
        (s.setClient { c with waiting := true }).client? id = some { c with waiting := true } := by
      have set := client?_setClient (s := s) (c := { c with waiting := true }) (c0 := c)
        (by simpa [own] using hc)
      simpa [own] using set
    rw [answer]
    simp only [State.peers, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨_, client?_mem found, by simp [own]⟩)

/-- Every state the machine reaches by a trace that ends nothing has not ended, booted or loaded
from a handoff that loads no ended session. -/
theorem reach_unended {W : Type} {load : List UInt8 → Option (State × W)}
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) {o : Origin Vt.Vt}
    {pre : List Event} (quiet : Trace.unended pre = true) {s : State}
    (reached : reach State.boot load step o pre = some s) : s.ended = none := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  have before : ∀ e ∈ pre, (e.ends true).isNone := by simpa [Trace.unended] using quiet
  refine trace_unended_from s0 ?_ pre before
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start, Option.some.injEq] at started
    subst started
    rfl
  | handed bytes =>
    simp only [Origin.start, Option.map_eq_some_iff] at started
    obtain ⟨⟨s', w⟩, l, rfl⟩ := started
    exact unended bytes s' w l

/-- Every state the machine reaches by a trace with an event that ends the session has ended,
whatever it booted or loaded. -/
theorem reach_ended {W : Type} {load : List UInt8 → Option (State × W)} {o : Origin Vt.Vt}
    {pre : List Event} (ends : Trace.unended pre = false) {s : State}
    (reached : reach State.boot load step o pre = some s) : s.ended.isSome = true := by
  unfold reach at reached
  obtain ⟨s0, -, rfl⟩ := Option.map_eq_some_iff.mp reached
  have h := trace_ended_isNone s0 pre
  simp only [Trace.unended] at ends
  rw [ends, Bool.and_false] at h
  cases hs : (trace step s0 pre).1.ended with
  | none => simp [hs] at h
  | some e => rfl

/-- **The session's machine keeps the ending protocol** (`EndingProtocol`), whatever a handoff
loads, so long as it loads no ended session, as `Handoff.load` does not (`load_unended`): at every
state it reaches, an event that ends the session asks for exactly what `Ending.effects` lists, if
no event before it ended the session, and leaves the terminal as it was; any other event asks for
no end record, final screen or exit, and before any ending tells nobody how the session ended; and
before any ending a `wait` leaves its connection waiting. -/
theorem ending_protocol_holds {W : Type} (load : List UInt8 → Option (State × W))
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    EndingProtocol State.boot load step State.peers State.terminal := by
  refine ⟨fun o pre ev => ?_, fun o pre id before => ?_⟩
  · refine ⟨fun ends => ⟨fun fresh => ?_, ?_⟩, fun quiet => ⟨?_, fun before => ?_⟩⟩
    · cases reached : reach State.boot load step o pre with
      | none => rfl
      | some s =>
        exact congrArg some (step_ending_effects s ev (reach_unended unended fresh reached) ends)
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
            step_unending_untold _
              (trace_unended_from r.1 (unended bytes r.1 r.2 loaded) pre before) ev quiet
  · cases o with
    | boot vt fields metadata =>
      rw [reach_boot]
      exact step_wait_waiting _ (trace_unended vt fields metadata pre before) id
    | handed bytes =>
      unfold reach
      cases loaded : load bytes with
      | none => simp [Origin.start, loaded]
      | some r =>
        simp only [Origin.start, loaded, Option.map_some, Option.all_some]
        exact
          step_wait_waiting _ (trace_unended_from r.1 (unended bytes r.1 r.2 loaded) pre before) id

/-! ## Only an ending or a writer's kill stops the program

What `stops_exactly` (`Challenge.lean`) states at every state a daemon runs, one message and one
event at a time: only an ending or a read whose messages reach a kill its sender may send asks
the stop, which such a read heeds; only a tick, a connection's leaving and an ending save, and
only an ending deletes the checkpoint; and a connection's close asks at most a save and the
report that the program lost focus. -/

/-- Only a kill from a connection that may send one asks the stop of the session's processes. -/
theorem onMsg_stops (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).2.any Effect.stops = true → m = .kill ∧ (c.mode == .readOnly) = false := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [Effect.stops]

/-- Of the messages, only a writer's `detachAll` saves the checkpoint, whether the session ended or
not. -/
theorem onMsg_saves (s : State) (c : Peer) (m : Msg)
    (saves : (onMsg s c m).2.any Effect.saves = true) :
    m = .detachAll ∧ (c.mode == .readOnly) = false := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs at saves
    dsimp only at saves
    repeat' split at saves
  all_goals simp_all [Effect.saves]

/-- Before the session ended, no message drops the checkpoint: only an attach that shows how a
program ended, and a kill, of a session that ended, discard what it left. -/
theorem onMsg_undrops (s : State) (c : Peer) (m : Msg) (unended : s.ended = none) :
    (onMsg s c m).2.all (!·.drops) = true := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [Effect.drops, setClient_ended]

/-- Only a kill closes its own connection, and only a writer's `detachAll` closes another, an
attached one. -/
theorem onMsg_closes (s : State) (c : Peer) (m : Msg) (id : Nat)
    (closes : Effect.close id ∈ (onMsg s c m).2) :
    (m = .kill ∧ (c.mode == .readOnly) = false ∧ id = c.id) ∨
      (m = .detachAll ∧
        (c.mode == .readOnly) = false ∧ ∃ c' ∈ s.clients, c'.attached = true ∧ c'.id = id) := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs at closes
    dsimp only at closes
    repeat' split at closes
  all_goals simp_all
  all_goals
    obtain ⟨a, ⟨mem, attached⟩, rfl⟩ := closes
    exact ⟨a, mem, attached, rfl⟩

/-- A message other than an attach or a `detachAll` keeps its sender's record, attachment and
mode. -/
theorem onMsg_rights (s : State) (c : Peer) (m : Msg) (hc : s.client? c.id = some c)
    (other : ∀ mode cols rows, m ≠ .attach mode cols rows) (kept : m ≠ .detachAll) :
    ∃ c', (onMsg s c m).1.client? c.id = some c' ∧ c'.attached = c.attached ∧ c'.mode = c.mode := by
  cases m with
  | attach mode cols rows => exact absurd rfl (other mode cols rows)
  | detachAll => exact absurd rfl kept
  | input bytes =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · split
      · exact ⟨c, hc, rfl, rfl⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl), rfl, rfl⟩
        · exact ⟨_, client?_setClient_of rfl hc, rfl, rfl⟩
  | keys ks =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · split
      · exact ⟨c, hc, rfl, rfl⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl), rfl, rfl⟩
        · exact ⟨_, client?_setClient_of rfl hc, rfl, rfl⟩
  | resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · split
      · exact ⟨_, client?_setClient (c := { c with cols, rows }) hc, rfl, rfl⟩
      · exact ⟨c, hc, rfl, rfl⟩
    · split
      · exact ⟨_, freshen_found hc rfl, rfl, rfl⟩
      · refine ⟨c, ?_, rfl, rfl⟩
        unfold controlResize
        split
        · exact hc
        · split
          · exact hc
          · simp only [State.client?, resize_clients]; exact hc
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
theorem onMsg_attach_rights (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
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
  · let c' : Peer :=
      { c with
        attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
    have h1 : (s.setClient c').client? c.id = some c' := client?_setClient (c := c') hc
    refine ⟨c', ?_, rfl, rfl⟩
    split
    · exact h1
    · unfold resizeOwned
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
    (c : Peer) (found : acc.1.client? id = some c) (quiet : acc.2.any Effect.stops = false)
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
          m ≠ .kill → m ≠ .detachAll → Kill.reached c.attached c.mode rest = true :=
        fun na nk nd => by
        obtain ⟨c', found', att', mode'⟩ := onMsg_rights acc.1 c m hc na nd
        have reached := next c' found' (unstopped nk)
        rwa [att', mode'] at reached
      cases m with
      | kill =>
        cases hm : c.mode
        · simp [Kill.reached]
        · have refused :
            onMsg acc.1 c .kill = (acc.1, [.send c.id (.err "read-only".toUTF8.toList)]) := by
            simp [onMsg, hm]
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
          · have kept : (onMsg acc.1 c .detachAll).1.client? c.id = some c := by
              rw [onMsg_detachAll _ _ hm]
              show (detachEvery acc.1).client? c.id = some c
              rw [detachEvery_client?, hc]
              exact congrArg some (Peer.detached_self c attached)
            have reached := next c kept (unstopped (by simp))
            rw [attached, hm] at reached
            simp [Kill.reached, reached]
          · exfalso
            have closed : Effect.close id ∈ acc.2 ++ (onMsg acc.1 c .detachAll).2 := by
              rw [onMsg_detachAll _ _ hm]
              exact
                List.mem_append_right _
                  (List.mem_append_left _
                    (List.mem_append_right _
                      (List.mem_map.mpr
                        ⟨c, List.mem_filter.mpr ⟨client?_mem found, attached⟩, by rw [he]⟩)))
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
      | _ => simpa [Kill.reached] using plain (by simp) (by simp) (by simp)

/-- What an ending asks, after what `Event.endsWith` says, is messages, closes, its end record, its
save or its delete, and the exit, whether the session ended before or not. -/
theorem step_ending_asks (s : State) (ev : Event) (ends : (ev.ends true).isSome = true) :
    ∀ eff ∈ (step s ev).2,
      eff ∈ (ev.endsWith : List (Effect Plan)) ∨
        (∃ id m, eff = .send id m) ∨
          (∃ id, eff = .close id) ∨
            (∃ r, eff = .record r) ∨ eff = .checkpoint ∨ eff = .dropCheckpoint ∨ eff = .exit := by
  intro eff mem
  cases ended : s.ended with
  | some first =>
    rw [step_ended_flush s ev (by simp [ended]) ends] at mem
    exact .inr (.inl (broadcast_sends _ _ _ _ mem))
  | none =>
    have asked :
      ∀ (ending : Ending) (keep : Bool),
        eff ∈ (conclude s ending keep).2 →
          (∃ id m, eff = .send id m) ∨
            (∃ id, eff = .close id) ∨
              (∃ r, eff = .record r) ∨
                eff = .checkpoint ∨ eff = .dropCheckpoint ∨ eff = .exit := by
      intro ending keep mem
      obtain ⟨front, effects, only, -⟩ := conclude_shape s ending keep
      rw [effects] at mem
      rcases List.mem_append.mp mem with mem | mem
      · rcases only eff mem with sent | closed
        · exact .inl sent
        · exact .inr (.inl closed)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact .inr (.inr (.inl ⟨_, rfl⟩))
        · cases keep <;> simp
        · simp
    cases ev with
    | childExited o =>
      rw [step_childExited_effects s o ended] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (by simp [Event.endsWith])
      · exact .inr (asked _ _ mem)
    | stopped o =>
      rw [step_stopped_effects s o ended] at mem
      exact .inr (asked _ _ mem)
    | signal n =>
      rw [step_signal_effects s n ended] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (by simp [Event.endsWith])
      · exact .inr (asked _ _ mem)
    | _ => simp [Event.ends] at ends

/-- No ending asks the program to end as a kill does. -/
theorem step_ending_unstopped (s : State) (ev : Event) (ends : (ev.ends true).isSome = true) :
    (step s ev).2.any Effect.stops = false := by
  refine List.any_eq_false.mpr fun eff mem => ?_
  rcases step_ending_asks s ev ends eff mem with first | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl |
      rfl | rfl
  · cases ev <;> simp_all [Event.endsWith, Effect.stops]
  all_goals simp [Effect.stops]

/-- **Only a writer's kill asks the stop**: an event whose effects ask the program to end as a kill
does is a message, from a connection the session holds, that reaches a kill while the connection may
write; no ending asks it. -/
theorem step_stops_only (s : State) (ev : Event) (stops : (step s ev).2.any Effect.stops = true) :
    ev.kills s.client? = true := by
  cases ev with
  | childExited _
  | stopped _
  | signal _ =>
    rw [step_ending_unstopped s _ rfl] at stops
    cases stops
  | msg id m =>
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
      · rcases closed_effects s id e (by simpa only [step] using mem) with
           rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases se
  | closed id =>
    obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
    rcases closed_effects s id e mem with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases se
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
    · obtain ⟨_, _, rfl⟩ := broadcast_sends _ _ _ e mem
      cases se
  | tick now =>
    simp only [step] at stops
    split at stops <;> (try split at stops) <;> simp [Effect.stops] at stops
  | checkpointFailed =>
    obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
    obtain ⟨-, _, -, -, rfl⟩ := step_saves_sends s _ (.inl rfl) e mem
    cases se
  | checkpointSaved wallS =>
    obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
    obtain ⟨-, _, -, -, rfl⟩ := step_saves_sends s _ (.inr (.inl ⟨wallS, rfl⟩)) e mem
    cases se
  | checkpointLate =>
    obtain ⟨e, mem, se⟩ := List.any_eq_true.mp stops
    obtain ⟨-, _, -, -, rfl⟩ := step_saves_sends s _ (.inr (.inr rfl)) e mem
    cases se
  | observed _
  | notified _
  | dropped _ _ => simp [step] at stops

/-- No message asks that the program hang up. -/
theorem onMsg_no_hangUp (s : State) (c : Peer) (m : Msg) : Effect.hangUp ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp

/-- **Only a signal to the daemon hangs the program up**: neither the program's own end, nor the end
a kill asked for, nor anything a connection sends or does, nor the clock asks it. -/
theorem step_hangsUp_only (s : State) (ev : Event)
    (hangs : (step s ev).2.any Effect.hangsUp = true) : ev.stopsDaemon = true := by
  obtain ⟨eff, mem, hangsUp⟩ := List.any_eq_true.mp hangs
  obtain rfl : eff = .hangUp := by cases eff <;> simp_all [Effect.hangsUp]
  cases ev with
  | signal _ => rfl
  | childExited _
  | stopped _ =>
    rcases step_ending_asks s _ rfl _ mem with first | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h | h
    · simp [Event.endsWith] at first
    all_goals cases h
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc] at mem
    | some c =>
      rw [step_msg_some hc] at mem
      exact absurd mem (onMsg_no_hangUp s c m)
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc] at mem
    | some c =>
      rw [step_malformed s id c hc] at mem
      rcases List.mem_cons.mp mem with h | mem
      · cases h
      · rcases closed_effects s id _ (by simpa only [step] using mem) with h | h | ⟨_, _, h⟩ |
            ⟨_, _, h⟩ <;>
          cases h
  | closed id =>
    rcases closed_effects s id _ mem with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | connected id =>
    simp only [step] at mem
    split at mem
    · simp at mem
    · split at mem <;> simp at mem
  | ptyOut chunk =>
    rw [step_ptyOut_effects] at mem
    rcases List.mem_append.mp mem with mem | mem
    · split at mem <;> simp at mem
    · obtain ⟨_, _, h⟩ := broadcast_sends _ _ _ _ mem
      cases h
  | tick now =>
    simp only [step] at mem
    split at mem <;> (try split at mem) <;> simp at mem
  | checkpointFailed =>
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (.inl rfl) _ mem
    cases h
  | checkpointSaved wallS =>
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (.inr (.inl ⟨wallS, rfl⟩)) _ mem
    cases h
  | checkpointLate =>
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (.inr (.inr rfl)) _ mem
    cases h
  | observed _
  | notified _
  | dropped _ _ => simp [step] at mem

/-- **Only a tick, a connection's leaving, a writer's `detachAll` and an ending save, and, before
the session ended, only an ending drops the checkpoint**: a connection's other messages ask
neither, and the rest of the events neither. -/
theorem step_saves_only (s : State) (ev : Event) :
    ((step s ev).2.any Effect.saves = true →
        ev.isTick = true ∨
          ev.leaves s.client? = true ∨ ev.detachesAll s.client? = true ∨
            (ev.ends true).isSome = true) ∧
      (s.ended = none → (step s ev).2.any Effect.drops = true → (ev.ends true).isSome = true) := by
  have batchDrops :
    ∀ (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)),
      acc.1.ended = none → acc.2.all (fun e => !e.drops) = true →
        (feedMsgs id msgs acc).2.all (fun e => !e.drops) = true :=
    fun id msgs acc unended quiet =>
    (feedMsgs_induct id msgs acc
        (P := fun acc => acc.1.ended = none ∧ acc.2.all (fun e => !e.drops) = true)
        (fun acc c m _ _ _ _ quiet =>
          ⟨(onMsg_ended _ _ _).trans quiet.1, by
            simp only [List.all_append, quiet.2, Bool.true_and]
            exact onMsg_undrops acc.1 c m quiet.1⟩)
        ⟨unended, quiet⟩).2
  have no_any :
    ∀ (p : Effect Plan → Bool) (effs : List (Effect Plan)),
      effs.all (fun e => !p e) = true → effs.any p = false :=
    fun p effs quiet => by
    simp only [List.all_eq_true, Bool.not_eq_true'] at quiet
    exact List.any_eq_false.mpr fun e mem => by simp [quiet e mem]
  have none_of :
    ∀ effs : List (Effect Plan),
      effs.all (fun e => !e.saves && !e.drops) = true →
        effs.any Effect.saves = false ∧ effs.any Effect.drops = false :=
    fun effs quiet => by
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at quiet
    exact
      ⟨List.any_eq_false.mpr fun e mem => by simp [(quiet e mem).1],
        List.any_eq_false.mpr fun e mem => by simp [(quiet e mem).2]⟩
  have told :
    ∀ ev : Event,
      (ev = .checkpointFailed ∨ (∃ wallS, ev = .checkpointSaved wallS) ∨ ev = .checkpointLate) →
        (step s ev).2.any Effect.saves = false ∧ (step s ev).2.any Effect.drops = false :=
    fun ev save =>
    none_of _ <| List.all_eq_true.mpr fun e mem => by
      obtain ⟨-, _, -, -, rfl⟩ := step_saves_sends s ev save e mem
      rfl
  cases ev with
  | childExited _
  | stopped _
  | signal _ => exact ⟨fun _ => .inr (.inr (.inr rfl)), fun _ _ => rfl⟩
  | tick now =>
    refine ⟨fun _ => .inl rfl, fun _ drops => ?_⟩
    simp only [step] at drops
    split at drops <;> (try split at drops) <;> simp [Effect.drops] at drops
  | closed id =>
    refine ⟨fun _ => .inr (.inl rfl), fun _ drops => ?_⟩
    obtain ⟨e, mem, de⟩ := List.any_eq_true.mp drops
    rcases closed_effects s id e mem with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases de
  | msg id m =>
    refine ⟨fun saves => ?_, fun unended drops => ?_⟩
    · cases hc : s.client? id with
      | none => simp [step, hc] at saves
      | some c =>
        rw [step_msg_some hc] at saves
        obtain ⟨rfl, writer⟩ := onMsg_saves s c m saves
        refine .inr (.inr (.inl ?_))
        simp only [Event.detachesAll, hc, Option.any_some]
        cases hm : c.mode <;> simp_all
    · rw [step_msg] at drops
      rw [no_any _ _ (batchDrops id [m] (s, []) unended rfl)] at drops
      cases drops
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc]
    | some c =>
      refine ⟨fun _ => .inr (.inl (by simp [Event.leaves, hc])), fun _ drops => ?_⟩
      rw [step_malformed s id c hc] at drops
      obtain ⟨e, mem, de⟩ := List.any_eq_true.mp drops
      rcases List.mem_cons.mp mem with rfl | mem
      · cases de
      · rcases closed_effects s id e (by simpa only [step] using mem) with
           rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases de
  | connected id =>
    simp only [step]
    split
    · simp
    · split <;> simp [Effect.saves, Effect.drops]
  | ptyOut chunk =>
    rw [step_ptyOut_effects]
    have quiet :
      ∀ after : List UInt8,
        ((if (Terminal.Mediation.feed s.vt s.scan chunk).replies.isEmpty || s.ended.isSome then []
                else [Effect.writePty (Terminal.Mediation.feed s.vt s.scan chunk).replies]) ++
                broadcast s (Terminal.Mediation.feed s.vt s.scan chunk).visible after).all
            (fun e => !e.saves && !e.drops) =
          true := by
      intro after
      refine List.all_eq_true.mpr fun e mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · split at mem
        · cases mem
        · rw [List.mem_singleton.mp mem]
          rfl
      · obtain ⟨_, _, rfl⟩ := broadcast_sends _ _ _ e mem
        rfl
    dsimp only
    rw [(none_of _ (quiet _)).1, (none_of _ (quiet _)).2]
    exact ⟨nofun, fun _ => nofun⟩
  | checkpointFailed =>
    rw [(told _ (.inl rfl)).1, (told _ (.inl rfl)).2]
    exact ⟨nofun, fun _ => nofun⟩
  | checkpointSaved wallS =>
    rw [(told _ (.inr (.inl ⟨wallS, rfl⟩))).1, (told _ (.inr (.inl ⟨wallS, rfl⟩))).2]
    exact ⟨nofun, fun _ => nofun⟩
  | checkpointLate =>
    rw [(told _ (.inr (.inr rfl))).1, (told _ (.inr (.inr rfl))).2]
    exact ⟨nofun, fun _ => nofun⟩
  | observed _
  | notified _
  | dropped _ _ => simp [step]

/-- A connection's close asks at most a save, the report that the program lost focus and the pty's
resize its leaving owes. -/
theorem step_closed_closeOnly (s : State) (id : Nat) :
    (step s (.closed id)).2.all Effect.closeOnly = true :=
  List.all_eq_true.mpr fun e mem => by
    rcases closed_effects s id e mem with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A connection's close leaves the terminal as it was, but for the resize its leaving owes the
pty, which it asks. -/
theorem step_closed_terminal (s : State) (id : Nat) :
    (step s (.closed id)).1.terminal =
      bif (step s (.closed id)).2.any (·.resizes) then (step s (.closed id)).1.terminal
      else s.terminal := by
  cases resizes : (step s (.closed id)).2.any (·.resizes)
  · rcases closeClient_vt s id with vt | ⟨ended, -, -, -, -, asks⟩
    · exact vt
    · have closes : (step s (.closed id)).2 = (closeClient s id).2 := by
        simp only [step, ended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [closes, asks] at resizes
      cases resizes
  · rfl

/-- **A writer's kill is heeded at once**: before the session ended, a message that kills the
session (`Event.kills` at `.msg`), a kill from a connection that may write, asks exactly the stop
of the session's processes and the close of its connection, and leaves the session as it was. -/
theorem step_kill_msg (s : State) (id : Nat) (m : Msg) (unended : s.ended = none)
    (kills : (Event.msg id m).kills s.client? = true) :
    step s (.msg id m) = (s, [.stopProgram, .close id]) := by
  cases hc : s.client? id with
  | none => simp [Event.kills, hc] at kills
  | some c =>
    have hid : c.id = id := client?_id hc
    simp only [Event.kills, hc, Option.any_some] at kills
    cases m with
    | kill =>
      have writable : c.mode = .writable := by
        cases hm : c.mode <;> simp_all [Kill.reached]
      simp only [step, hc]
      rw [onMsg_kill _ _ unended]
      simp [writable, hid]
    | _ => simp [Kill.reached] at kills

/-- A writer's kill leaves the session as it was, whether the session ended or not. -/
theorem step_kill_state (s : State) (id : Nat) (m : Msg)
    (kills : (Event.msg id m).kills s.client? = true) : (step s (.msg id m)).1 = s := by
  cases hc : s.client? id with
  | none => simp [Event.kills, hc] at kills
  | some c =>
    simp only [Event.kills, hc, Option.any_some] at kills
    cases m with
    | kill =>
      simp only [step, hc, onMsg]
      split
      · rfl
      · split <;> rfl
    | _ => simp [Kill.reached] at kills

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

/-- **A forced kill leaves none of the program's group running**: SIGKILL ends every process of the
program's group within the hang bound (`Signal.Ends`), and a signal to the group reaches each of its
members (`Os.Signal.Group`). -/
theorem force_clean (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) (program : Nat)
    (alive : List Nat) (members : ∀ pid ∈ alive, member program pid = true) :
    Stop.survivors (reaches program) gone Os.hangMs alive .force = [] := by
  refine List.filter_eq_nil_iff.mpr fun pid mem => ?_
  simp [Stop.Ask.signal, group program pid (members pid mem), ends pid Os.hangMs (Nat.le_refl _)]

/-- **The session's machine keeps the stop's discipline** (`StopsExactly.Everywhere`), whatever a
handoff loads, so long as it loads no ended session: at every state it reaches, only a writer's kill
asks the stop, only a signal to the daemon hangs the program up, and, before any ending, a writer's
kill message asks exactly the stop and the close of its connection; such a kill leaves the terminal
as it was; only a tick, a connection's leaving and an ending save, and, before any ending, only an
ending deletes the checkpoint; a connection's close asks at most a save and the report that the
program lost focus, and leaves the terminal as it was; the first kill hangs the program's group up
and only a later one ends it by force (`Stop.askOf`), which ends every process of the group; and the
program's end is told as `Event.programEnd` says. -/
theorem stops_exactly_holds {W : Type} (load : List UInt8 → Option (State × W))
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    StopsExactly.Everywhere State.boot load step State.client? State.terminal Stop.askOf
      Event.programEnd := by
  intro o pre ev id m gone ends member reaches group program alive members
  have clean :=
    force_clean gone ends member reaches group program alive (List.all_eq_true.mp members)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ _ => rfl, clean⟩
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · cases stops : (step s ev).2.any Effect.stops
        · rfl
        · simp [step_stops_only s ev stops]
      · cases hangs : (step s ev).2.any Effect.hangsUp
        · rfl
        · simp [step_hangsUp_only s ev hangs]
  · cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      obtain ⟨saved, dropped⟩ := step_saves_only s ev
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · cases saves : (step s ev).2.any Effect.saves
        · rfl
        · rcases saved saves with tick | leaves | detaches | ended
          · simp [tick]
          · simp [leaves]
          · simp [detaches]
          · simp [ended]
      · cases fresh : Trace.unended pre
        · rfl
        · cases drops : (step s ev).2.any Effect.drops
          · simp
          · simp [dropped (reach_unended unended fresh reached) drops]
  · cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      cases fresh : Trace.unended pre
      · rfl
      · cases kills : (Event.msg id m).kills s.client?
        · simp
        · simp [step_kill_msg s id m (reach_unended unended fresh reached) kills, Kill.only]
  · rw [reach_snoc, Option.map_map]
    cases reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Function.comp_apply]
      congr 1
      cases kills : (Event.msg id m).kills s.client?
      · rfl
      · exact congrArg State.terminal (step_kill_state s id m kills)
  · cases reach State.boot load step o pre with
    | none => rfl
    | some s => exact step_closed_closeOnly s id
  · rw [reach_snoc, Option.map_map]
    cases reach State.boot load step o pre with
    | none => rfl
    | some s =>
      refine congrArg some ?_
      exact step_closed_terminal s id

/-! ## An ended session answers every request and touches nothing

What `ended_answers` (`Challenge.lean`) states at every state a daemon runs once an event ended its
session: each event asks only what answers a connection and what a kill asks,
and each request from a connection the session holds a record of is answered as its ending is
told (`Ending.told`). -/

/-- Once the session ended, an attach of a connection not yet attached asks the size of the screen
as it stands and its repaint, then the messages that tell the ending, and discards nothing the
ending kept. -/
theorem onMsg_attach_ended (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) (e : Ending) (he : s.ended = some e) :
    (onMsg s c (.attach mode cols rows)).2 =
      .send c.id (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount s.vt) ::
        .replay c.id (Replay.start s.vt) :: e.told.map (Effect.send c.id) := by
  unfold onMsg
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte, setClient_ended, he]
  rfl

/-- An `info` answer tells its connection something: its record and `done`, or its refusal. -/
theorem infoMsgs_sends (id : Nat) (bytes : List UInt8) (dropped : Nat) :
    (infoMsgs id bytes dropped).any (Effect.sendsTo id) = true := by
  unfold infoMsgs
  split <;> simp [Effect.sendsTo]

/-- The output an event releases to the attached connections asks only messages to them. -/
theorem broadcast_afterEnd (s : State) (bytes after : List UInt8) :
    (broadcast s bytes after).all Effect.afterEnd = true :=
  List.all_eq_true.mpr fun eff mem => by
    obtain ⟨_, _, rfl⟩ := broadcast_sends s bytes after eff mem
    rfl

/-- Once the session ended, a message asks only what an ended session may ask
(`Effect.afterEnd`): messages, a repaint and closes to connections, and what a kill asks. -/
theorem onMsg_afterEnd (s : State) (c : Peer) (m : Msg) (ended : s.ended.isSome = true) :
    (onMsg s c m).2.all Effect.afterEnd = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ended
  cases m
  case detachAll =>
    unfold onMsg State.detachSaves
    dsimp only
    split <;> simp [he, Effect.afterEnd]
  all_goals
    unfold onMsg infoMsgs Effect.dropsTold outputMsgs
    dsimp only
    try simp only [setClient_ended, he]
    repeat' split
  all_goals simp [Effect.afterEnd]

/-- **Once the session ended, every event asks only what an ended session may ask**
(`Effect.afterEnd`): nothing writes to, types into or resizes the program's terminal, and nothing
saves, hangs up, ends, exits or replaces the daemon's image. -/
theorem step_afterEnd (s : State) (ended : s.ended.isSome = true) (ev : Event) :
    (step s ev).2.all Effect.afterEnd = true := by
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc]
    | some c =>
      rw [step_msg_some hc]
      exact onMsg_afterEnd s c m ended
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc]
    | some c => simp [step_malformed s id c hc, ended, Effect.afterEnd]
  | closed id => simp [step, ended]
  | connected id =>
    simp only [step]
    split <;> (try split) <;> simp [Effect.afterEnd]
  | ptyOut chunk =>
    rw [step_ptyOut_effects, List.all_eq_true]
    intro eff mem
    rcases List.mem_append.mp mem with h | h
    · split at h
      · simp at h
      · rename_i live
        simp [ended] at live
    · obtain ⟨_, _, rfl⟩ := broadcast_sends _ _ _ _ h
      rfl
  | childExited o =>
    rw [step_ended_flush s _ ended rfl]
    exact broadcast_afterEnd _ _ _
  | stopped o =>
    rw [step_ended_flush s _ ended rfl]
    exact broadcast_afterEnd _ _ _
  | signal n =>
    rw [step_ended_flush s _ ended rfl]
    exact broadcast_afterEnd _ _ _
  | tick now =>
    simp only [step]
    split
    · simp
    · rfl
  | checkpointFailed | checkpointSaved _ | checkpointLate =>
    rw [List.all_eq_true]
    intro eff h
    obtain ⟨unended, -⟩ := step_saves_sends s _ (by simp) eff h
    simp [unended] at ended
  | observed o => rfl
  | notified d => rfl
  | dropped i n => rfl

/-- An event that ends a session ends it with its program's end or with a signal's, either of which
tells something (`Ending.told`). -/
theorem Event.ends_told {ev : Event} {e : Ending} (ends : (ev.ends true).map Prod.fst = some e) :
    (∃ o, e = .program o) ∨ ∃ n, e = .saved n := by
  cases ev with
  | childExited o => exact .inl ⟨o, by simpa [Event.ends] using ends.symm⟩
  | stopped o => exact .inl ⟨o, by simpa [Event.ends] using ends.symm⟩
  | signal n => exact .inr ⟨n, by simpa [Event.ends] using ends.symm⟩
  | _ => simp [Event.ends] at ends

/-- An event that ends a session that had not ended leaves it ended as the event says. -/
theorem step_ends_with {s : State} {ev : Event} {e : Ending} (unended : s.ended = none)
    (ends : (ev.ends true).map Prod.fst = some e) : (step s ev).1.ended = some e := by
  cases ev with
  | childExited o =>
    simp [Event.ends] at ends
    subst ends
    simp [step, conclude, unended]
  | stopped o =>
    simp [Event.ends] at ends
    subst ends
    simp [step, conclude, unended]
  | signal n =>
    simp [Event.ends] at ends
    subst ends
    simp [step, conclude, unended]
  | _ => simp [Event.ends] at ends

/-- Once the session ended, every event leaves its ending as it was: the first ending stands. -/
theorem step_ended_stays {s : State} {e : Ending} (he : s.ended = some e) (ev : Event) :
    (step s ev).1.ended = some e := by
  cases quiet : (ev.ends true).isNone
  · cases ev with
    | childExited o => simp [step, conclude, he]
    | stopped o => simp [step, conclude, he]
    | signal n => simp [step, conclude, he]
    | _ => simp [Event.ends] at quiet
  · rw [step_ended_eq s ev quiet, he]

/-- Once the session ended, every trace leaves its ending as it was. -/
theorem trace_ended_stays (s : State) (evs : List Event) {e : Ending} (he : s.ended = some e) :
    (trace step s evs).1.ended = some e := by
  induction evs generalizing s with
  | nil => exact he
  | cons ev evs ih => exact ih _ (step_ended_stays he ev)

/-- Every state the machine reaches by a trace whose first ending is an event's holds that event's
ending, whatever it booted or loaded, so long as a handoff loads no ended session. -/
theorem reach_ends_with {W : Type} {load : List UInt8 → Option (State × W)}
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) {o : Origin Vt.Vt}
    {pre post : List Event} {ev : Event} {e : Ending} (fresh : Trace.unended pre = true)
    (ends : (ev.ends true).map Prod.fst = some e) {s : State}
    (reached : reach State.boot load step o (pre ++ ev :: post) = some s) : s.ended = some e := by
  rw [reach_append] at reached
  cases before : reach State.boot load step o pre with
  | none => simp [before] at reached
  | some s0 =>
    rw [before, Option.map_some, Option.some.injEq] at reached
    subst reached
    exact
      trace_ended_stays (step s0 ev).1 post (step_ends_with (reach_unended unended fresh before) ends)

/-- **A session that ended answers every request and touches nothing** (`EndedAnswers`), whatever
a handoff loads, so long as it loads no ended session, as `Handoff.load` does not
(`load_unended`): at every state the machine reaches once an event ended its session, each event
asks only what answers a connection and what a kill asks; and each message
from a connection the state holds a record of is answered as its ending is told. -/
theorem ended_answers_holds {W : Type} (load : List UInt8 → Option (State × W))
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    EndedAnswers State.boot load step State.client? := by
  refine ⟨fun o pre ev ends => ?_, fun o pre post ev e id m fresh ends => ?_⟩
  · cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      exact step_afterEnd s (reach_ended ends reached) ev
  · cases reached : reach State.boot load step o (pre ++ ev :: post) with
    | none => rfl
    | some s =>
      simp only [Option.all_some]
      have he := reach_ends_with unended fresh ends reached
      cases hc : s.client? id with
      | none => rfl
      | some c =>
        obtain rfl := client?_id hc
        simp only [Option.all_some, step_msg_some hc]
        obtain ⟨o', rfl⟩ | ⟨n, rfl⟩ := Event.ends_told ends
        all_goals
          cases m with
          | attach mode cols rows =>
            cases ha : c.attached
            · rw [onMsg_attach_ended s c mode cols rows ha _ he]
              simp [Wire.Msg.asks, Wire.Msg.drives, Wire.Msg.isUpgrade, Wire.Msg.isAttach,
                Ending.told, Effect.sendsTo, Effect.replaysTo, Effect.sizes, Outbox.sized]
            · rw [onMsg_attach_already s c mode cols rows ha]
              simp [Wire.Msg.asks, Wire.Msg.drives, Wire.Msg.isAttach, Effect.sendsTo]
          | _ =>
            cases ha : c.attached <;> cases hm : c.mode <;>
              simp [onMsg, he, ha, hm, hc, Wire.Msg.asks, Wire.Msg.drives, Wire.Msg.isUpgrade,
                Wire.Msg.isAttach, Event.kills, Kill.reached, Effect.sendsTo, Ending.told,
                infoMsgs_sends]

end Linger.Session
