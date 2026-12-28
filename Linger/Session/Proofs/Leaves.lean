module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Ending
import Linger.Session.Proofs.Machine
import Std.Data.String.ToNat
public import Linger.Session.CoreSpec.Events

/-! # What a session leaves, as its daemon tells it

Once a session ended, and until its daemon's last writes land, the daemon's `info` answer tells what
those writes leave of it, its end record and whether its checkpoint is kept, and before then that it
runs (`told_leaves`), which `saved_listed` (`Challenge.lean`) states of a listing. -/

namespace Linger.Session

open Terminal
open Terminal.Replay (Plan)

/-- What a session's last writes leave after one more effect, from what they left before it: one
step of `Effect.leaves`. -/
def Effect.leave (left : Option (Record × Bool)) : Effect Plan → Option (Record × Bool)
  | .record ending => some (ending, false)
  | .checkpoint => left.map fun l => (l.1, true)
  | .dropCheckpoint => left.map fun l => (l.1, false)
  | _ => left

/-- What a session's last writes leave is what its effects leave in turn, from nothing. -/
theorem Effect.leaves_eq (effs : List (Effect Plan)) :
    Effect.leaves effs = effs.foldl Effect.leave none := by
  unfold Effect.leaves
  congr 1
  funext left eff
  cases eff <;> rfl

/-- What a session's last writes leave, of what the session holds of its ending: its end record and
whether its save is kept. -/
def StateRec.left (s : State) : Option (Record × Bool) := s.ended.map fun e => (e.1.record, e.2)

/-- Effects that record no ending leave nothing of a session that had not ended. -/
theorem foldl_leave_unended {effs : List (Effect Plan)} (quiet : ∀ r, Effect.record r ∉ effs) :
    effs.foldl Effect.leave none = none := by
  induction effs with
  | nil => rfl
  | cons eff effs
    ih =>
    have rest := ih fun r mem => quiet r (List.mem_cons_of_mem _ mem)
    cases eff with
    | record r => exact absurd List.mem_cons_self (quiet r)
    | _ => exact rest

/-- Of what an ended session may ask, only a dropped save changes what the session leaves. -/
theorem foldl_leave_ended {effs : List (Effect Plan)} (after : effs.all Effect.afterEnd = true)
    (l : Record × Bool) :
    effs.foldl Effect.leave (some l) = some (l.1, l.2 && !effs.any Effect.drops) := by
  induction effs generalizing l with
  | nil => simp
  | cons eff effs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at after
    obtain ⟨here, after⟩ := after
    cases eff <;> simp [Effect.afterEnd] at here <;> simp [Effect.leave, Effect.drops, ih after]

/-- What an ending asks leaves the ending's end record, and the save exactly where the ending keeps
it, whatever it asks first. -/
theorem foldl_leave_conclude (s : State) (ending : Ending) (keep : Bool)
    {first : List (Effect Plan)} (quiet : ∀ r, Effect.record r ∉ first) :
    (first ++ (conclude s ending keep).2).foldl Effect.leave none = some (ending.record, keep) := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s ending keep
  rw [effects, List.foldl_append, List.foldl_append, foldl_leave_unended quiet,
    foldl_leave_unended (front_no_record only)]
  cases keep <;> rfl

/-- **What a session leaves after an event is what the event's effects leave of what it left
before.** -/
theorem step_left (s : State) (ev : Event) :
    (step s ev).2.foldl Effect.leave s.left = (step s ev).1.left := by
  cases he : s.ended with
  | some e =>
    have after := step_afterEnd s (by simp [he]) ev
    simp [StateRec.left, he, foldl_leave_ended after, step_ended_stays he ev]
  | none =>
    have before : s.left = none := by simp [StateRec.left, he]
    rw [before]
    cases ends : ev.ends (seenBy s.peers) with
    | none =>
      have quiet : (ev.ends true).isNone = true := by
        have same := Event.ends_fst ev true (seenBy s.peers)
        rw [ends] at same
        simpa using same
      rw [foldl_leave_unended (step_quiet_no_record s ev quiet)]
      simp [StateRec.left, step_unended s ev he quiet]
    | some
      e =>
      have now : (step s ev).1.left = some (e.1.record, e.2) := by
        simp [StateRec.left, step_ends_with he ends]
      rw [now]
      cases ev with
      | childExited o =>
        cases ends
        rw [step_childExited_effects s o he]
        exact foldl_leave_conclude s _ _ (first := [.finalScreen]) (by simp)
      | stopped o =>
        cases ends
        rw [step_stopped_effects s o he]
        exact foldl_leave_conclude s _ _ (first := []) (by simp)
      | signal n =>
        cases ends
        rw [step_signal_effects s n he]
        exact foldl_leave_conclude s _ _ (first := [.hangUp]) (by simp)
      | _ => simp [Event.ends] at ends

/-- **What a session leaves after a trace is what the trace's effects leave of what it left
before.** -/
theorem trace_left (s : State) (evs : List Event) :
    (trace step s evs).2.foldl Effect.leave s.left = (trace step s evs).1.left := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih =>
    simp only [trace, List.foldl_append]
    rw [step_left, ih]

/-- A session that had not ended ends, along a trace, with its program's end or with a signal's. -/
theorem trace_ended_told (s : State) (unended : s.ended = none) (evs : List Event)
    {e : Ending × Bool} (he : (trace step s evs).1.ended = some e) :
    (∃ o, e.1 = .program o) ∨ ∃ n, e.1 = .saved n := by
  have kept :
    ∀ e, (trace step s evs).1.ended = some e → (∃ o, e.1 = .program o) ∨ ∃ n, e.1 = .saved n := by
    rw [trace_step]
    refine
      run_preserves s evs (P := fun s =>
        ∀ e, s.ended = some e → (∃ o, e.1 = .program o) ∨ ∃ n, e.1 = .saved n)
        (fun s ev _ before e he => ?_) (by simp [unended])
    cases was : s.ended with
    | some first =>
      rw [step_ended_stays was ev, Option.some.injEq] at he
      subst he
      exact before first was
    | none =>
      cases ends : ev.ends (seenBy s.peers) with
      | none =>
        have same := Event.ends_fst ev true (seenBy s.peers)
        rw [ends] at same
        rw [step_unended s ev was (by simpa using same)] at he
        cases he
      | some first =>
        rw [step_ends_with was ends, Option.some.injEq] at he
        subst he
        refine Event.ends_told (ev := ev) ?_
        rw [Event.ends_fst ev true (seenBy s.peers), ends]
        rfl
  exact kept e he

/-- Of a list filtered by its keys, a key the filter keeps reads as in the list. -/
theorem lookup_filter (keep : String → Bool) (l : List (String × String)) {key : String}
    (kept : keep key = true) : (l.filter (keep ·.1)).lookup key = l.lookup key := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨k, v⟩ := kv
    by_cases same : k = key
    · subst same
      simp [List.lookup, kept]
    · have other : (key == k) = false := beq_eq_false_iff_ne.mpr fun e => same e.symm
      by_cases held : keep k = true
      · simp only [List.filter, held, List.lookup_cons, other, ih]
      · simp only [Bool.not_eq_true] at held
        simp only [List.filter, held, List.lookup_cons, other, ih]

/-- No key of how a session ended is one of the record's own fields. -/
theorem recordField_ending {key : String} (h : Ending.keys.contains key = true) :
    recordField key = false := by
  simp only [Ending.keys, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [recordField]

/-- **An answer tells how its session ended**: of a session whose metadata names no field of an
ending's, the entries `info` reports under the keys of an ending are what the ending tells and
whether what it left is kept, and none before the session ended. -/
theorem infoFields_ending (s : State) (plain : ∀ kv ∈ s.metaKv, kv.1 ∉ Ending.keys) :
    (infoFields s).filter (fun kv => Ending.keys.contains kv.1) =
      match s.ended with
      | some e => endingFields e.1 ++ [("kept", toString e.2)]
      | none => [] := by
  have hmeta : s.metaKv.filter (fun kv => Ending.keys.contains kv.1) = [] :=
    List.filter_eq_nil_iff.mpr fun kv hkv => by simpa using plain kv hkv
  have hfields :
    (s.fields.filter (recordField ·.1)).filter (fun kv => Ending.keys.contains kv.1) = [] :=
    List.filter_eq_nil_iff.mpr fun kv hkv => by
      simp only [List.mem_filter] at hkv
      cases hk : Ending.keys.contains kv.1
      · simp
      · simp [recordField_ending hk] at hkv
  have htold : s.told.fields.filter (fun kv => Ending.keys.contains kv.1) = [] := by
    cases hl : s.told.landed <;> simp [Saves.fields, Ending.keys, hl]
  have htitle (t : String) : (titleFields t).filter (fun kv => Ending.keys.contains kv.1) = [] := by
    unfold titleFields
    split <;> simp [Ending.keys]
  have hnotice (n : Option (List UInt8)) :
    (noticeFields n).filter (fun kv => Ending.keys.contains kv.1) = [] := by
    unfold noticeFields
    split
    · split <;> simp [Ending.keys]
    · rfl
  have hfinished (f : Option Finished) :
    (finishedFields f).filter (fun kv => Ending.keys.contains kv.1) = [] := by
    cases f with
    | none => rfl
    | some f =>
      cases h1 : cmdlineText f.cmdline <;> cases h2 : f.status <;>
        simp [finishedFields, h1, h2, Ending.keys]
  have hpresent (observed : Option Observation) (lastOutMs : Option Nat) :
    (presentFields observed lastOutMs).filter (fun kv => Ending.keys.contains kv.1) = [] := by
    cases observed with
    | none => cases lastOutMs <;> simp [presentFields, Ending.keys]
    | some o =>
      cases lastOutMs <;> cases hl : o.login <;> cases hf : o.foreground <;> cases he : o.echo <;>
        simp [presentFields, hl, hf, he, Ending.keys]
  have hnotified (ready : Bool) (status : Option (List UInt8)) :
    (notifiedFields ready status).filter (fun kv => Ending.keys.contains kv.1) = [] := by
    unfold notifiedFields
    split
    · split <;> simp [Ending.keys]
    · simp [Ending.keys]
  have hending (e : Ending) :
    (endingFields e).filter (fun kv => Ending.keys.contains kv.1) = endingFields e := by
    cases e with
    | program o => cases o <;> simp [endingFields, outcomeFields, Ending.keys]
    | saved n => simp [endingFields, Ending.keys]
    | dismissed => rfl
  cases he : StateRec.ended s with
  | none =>
    simp only [infoFields, he, List.filter_append, hmeta, htold, hfields, htitle, hnotice,
      hfinished, hpresent, hnotified]
    simp [Ending.keys]
  | some
    e =>
    simp only [infoFields, he, List.filter_append, hmeta, htold, hfields, htitle, hnotice,
      hfinished, hpresent, hnotified, hending]
    simp [Ending.keys]

/-- **A record tells what its session leaves** (`Record.told`): of a session whose metadata names no
field of an ending's, one that ended with its program's end or a signal's tells the end record that
leaves and whether its save is kept, and any other tells that it runs. -/
theorem told_infoFields (s : State) (plain : ∀ kv ∈ s.metaKv, kv.1 ∉ Ending.keys)
    (told : ∀ e, s.ended = some e → (∃ o, e.1 = .program o) ∨ ∃ n, e.1 = .saved n) :
    Record.told (infoFields s) = s.left := by
  have read (key : String) (own : Ending.keys.contains key = true) :
    (infoFields s).lookup key =
      List.lookup key
        (match s.ended with
        | some e => endingFields e.1 ++ [("kept", toString e.2)]
        | none => []) := by
    rw [← lookup_filter (Ending.keys.contains ·) _ own, infoFields_ending s plain]
  unfold Record.told Ending.ofFields StateRec.left
  dsimp only
  rw [read "saved" rfl, read "outcome" rfl, read "signal" rfl, read "exit" rfl, read "kept" rfl]
  cases he : s.ended with
  | none => rfl
  | some e =>
    obtain ⟨ending, keep⟩ := e
    have kept : (some (toString keep) != some "false") = keep := by cases keep <;> rfl
    have small (n : UInt8) : n.toNat < 256 := n.toNat_lt
    rcases told _ he with ⟨o, rfl⟩ | ⟨n, rfl⟩
    · cases o <;> simp [endingFields, outcomeFields, List.lookup, small, kept, Ending.record]
    · simp [endingFields, List.lookup, small, kept, Ending.record]

/-- An answer that leaves out whether what an ending left is kept tells every ended session kept. -/
theorem told_omits_kept (fields : List (String × String)) :
    Record.told (fields.filter (·.1 != "kept")) =
      (Record.told fields).map fun left => (left.1, true) := by
  have read (key : String) (other : (key != "kept") = true) :
    (fields.filter (·.1 != "kept")).lookup key = fields.lookup key :=
    lookup_filter (· != "kept") fields other
  have gone : (fields.filter (·.1 != "kept")).lookup "kept" = none :=
    List.lookup_eq_none_iff.mpr fun kv mem => by
      have other := (List.mem_filter.mp mem).2
      exact bne_iff_ne.mpr fun same => bne_iff_ne.mp other same.symm
  unfold Record.told Ending.ofFields
  dsimp only
  rw [read "saved" rfl, read "outcome" rfl, read "signal" rfl, read "exit" rfl, gone,
    Option.map_map]
  rfl

/-- What an answer tells of a session that dropped its save is not what it tells with every save
taken for kept. -/
theorem kept_ne_dropped {told : Option (Record × Bool)} {ending : Record}
    (dropped : told = some (ending, false)) :
    told.map (fun left => (left.1, true)) ≠ some (ending, false) := by
  subst dropped
  nofun

/-- What the effects of a trace leave, from an origin whose handoff loads no ended session, is what
the state the trace reaches holds of its ending. -/
theorem leaves_reached {W : Type} {load : List UInt8 → Option (State × W)}
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) {o : Origin Vt.Vt} {pre : List Event}
    {s : State} (reached : reach State.boot load step o pre = some s) :
    (traceAfter State.boot load step o [] pre).bind Effect.leaves = s.left ∧
      ∀ e, s.ended = some e → (∃ o, e.1 = .program o) ∨ ∃ n, e.1 = .saved n := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  have start : reach State.boot load step o [] = some s0 := by simp [reach, started, trace]
  have fresh : s0.ended = none := reach_unended unended rfl start
  have before : s0.left = none := by simp [StateRec.left, fresh]
  refine ⟨?_, fun e he => trace_ended_told s0 fresh pre he⟩
  have left := trace_left s0 pre
  rw [before] at left
  simp only [traceAfter, start, Option.map_some, Option.bind_some, Effect.leaves_eq, left]

/-- **A daemon's answer tells what its last writes leave of its session**, at every state it runs,
whatever a handoff loads, so long as it loads no ended session: once the session ended, its end
record and whether its checkpoint is kept, and before then that it runs. -/
theorem told_leaves {W : Type} (load : List UInt8 → Option (State × W))
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) (o : Origin Vt.Vt) (pre : List Event)
    (s : State) (reached : reach State.boot load step o pre = some s)
    (plain : ∀ kv ∈ s.metadata, kv.1 ∉ Ending.keys) :
    Record.told (infoFields s) = (traceAfter State.boot load step o [] pre).bind Effect.leaves := by
  obtain ⟨left, told⟩ := leaves_reached unended reached
  rw [left]
  exact told_infoFields s plain told

end Linger.Session
