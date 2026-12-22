module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Formats
public import Linger.Session.WorldSpec
public import Os.WorldSpec

/-! # What `Challenge.lean`'s headlines over origins say of any machine

A headline over origins (`Linger.Session.reach`) states what every state a daemon runs does, and
the session's spec states each as a proposition over any machine, how it boots, how it loads a
handoff and its transition, observed as the headline observes it (`EndingProtocol` and the
others). This module states the stop's discipline from every origin, at every event and on every
host its claims of the world admit (`StopsExactly.Everywhere`). The headlines each took the place
of are derived from it here at every state that machine reaches: a machine that meets the headline
meets each of them at every state a daemon runs, so moving them out of `Challenge.lean` drops no
claim the runtime rests on. These statements read no implementation. -/

public section

namespace Linger.Session

/-- An event ends a session whether or not anyone sees it: only whether its last screen stays
saved depends on that. -/
theorem Event.ends_isSome (ev : Event) (seen seen' : Bool) :
    (ev.ends seen).isSome = (ev.ends seen').isSome := by cases ev <;> rfl

/-- A trace one event longer ends in the state that event leaves. -/
theorem trace_snoc {S E F : Type} (step : S → E → S × List F) (s : S) (pre : List E) (ev : E) :
    (trace step s (pre ++ [ev])).1 = (step (trace step s pre).1 ev).1 := by
  induction pre generalizing s with
  | nil => rfl
  | cons e pre ih => exact ih _

/-- A trace of two runs of events is the second run from the state the first leaves, the first
run's effects before the second's. -/
theorem trace_append {S E F : Type} (step : S → E → S × List F) (s : S) (pre post : List E) :
    trace step s (pre ++ post) =
      ((trace step (trace step s pre).1 post).1,
        (trace step s pre).2 ++ (trace step (trace step s pre).1 post).2) := by
  induction pre generalizing s with
  | nil => simp [trace]
  | cons e pre ih => simp [trace, ih, List.append_assoc]

/-- One more event takes a machine from the state it reached to the state that event leaves. -/
theorem reach_snoc {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre : List Event) (ev : Event) :
    reach boot load step o (pre ++ [ev]) =
      (reach boot load step o pre).map fun s => (step s ev).1 := by
  unfold reach
  cases o.start boot load <;> simp [trace_snoc]

/-- A trace of two runs of events reaches the state the second run leaves the state the first
reached in. -/
theorem reach_append {V S W F : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre rest : List Event) :
    reach boot load step o (pre ++ rest) =
      (reach boot load step o pre).map fun s => (trace step s rest).1 := by
  unfold reach
  cases o.start boot load <;> simp [trace_append]

/-- A boot's trace reaches the state its events leave the booted state in. -/
theorem reach_boot {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (vt : V)
    (fields metadata : List (String × String)) (pre : List Event) :
    reach boot load step (.boot vt fields metadata) pre =
      some (trace step (boot vt fields metadata) pre).1 := rfl

/-- A transition that leaves every state as another leaves it reaches the states the other
reaches, whatever effects each asks for: `without` and `closesFirst` change only effects. -/
theorem trace_states {S E F : Type} (step step' : S → E → S × List F)
    (same : ∀ s ev, (step' s ev).1 = (step s ev).1) (s : S) (evs : List E) :
    (trace step' s evs).1 = (trace step s evs).1 := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs
    ih =>
    show (trace step' (step' s ev).1 evs).1 = (trace step (step s ev).1 evs).1
    rw [same]
    exact ih _

/-- What a member's image is is an infix of a list's images. -/
private theorem infix_of_mem_flatMap {α β : Type} {f : α → List β} {l : List α} {a : α}
    (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem h
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  exact List.infix_append _ _ _

/-! ## The ending protocol -/

/-- An ending's effects, as `Ending.effects` lists them: everything before its last three, then
its end record, the save or the delete that keeps or discards the session, and its exit. -/
theorem Ending.effects_of {Plan : Type} (ev : Event) (peers : List Peer)
    (flush : List (Effect Plan)) {e : Ending} {keep : Bool}
    (ends : ev.ends (peers.any (·.attached)) = some (e, keep)) :
    Ending.effects ev peers flush =
      (ev.stopsAt ++ flush ++
          (peers.filter fun c => c.attached || c.waiting).flatMap
            (fun c => e.told.map (Effect.send c.id)) ++
          peers.map (fun c => Effect.close c.id)) ++
        [.record e.record, if keep then .checkpoint else .dropCheckpoint, .exit] := by
  simp only [Ending.effects, ends]

/-- Before an ending's last three effects come only its stop, its final screen, output frames,
messages and closes: no end record, save, delete or exit; and its final screen only at the
program's own end. -/
theorem Ending.front_quiet {Plan : Type} (ev : Event) (peers : List Peer)
    (flush : List (Effect Plan)) (outputs : flush.all Effect.isOutput = true) (e : Ending) :
    ∀
      eff ∈
        ev.stopsAt ++ flush ++
          (peers.filter fun c => c.attached || c.waiting).flatMap
            (fun c => e.told.map (Effect.send c.id)) ++
          peers.map (fun c => Effect.close c.id),
      (∀ r, eff ≠ .record r) ∧
        eff ≠ .checkpoint ∧
        eff ≠ .dropCheckpoint ∧ eff ≠ .exit ∧ (eff = .finalScreen → ∃ o, ev = .childExited o) := by
  intro eff h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ((stop | output) | ⟨c, -, m, -, rfl⟩) | ⟨c, -, rfl⟩
  · cases ev with
    | childExited
      o =>
      simp only [Event.stopsAt, List.mem_cons, List.not_mem_nil, or_false] at stop
      rcases stop with rfl | rfl <;> simp
    | signal n =>
      simp only [Event.stopsAt, List.mem_cons, List.not_mem_nil, or_false] at stop
      subst stop
      simp
    | _ => simp [Event.stopsAt] at stop
  · have : eff.isOutput = true := (List.all_eq_true.mp outputs) eff output
    cases eff with
    | send id m => simp
    | _ => simp [Effect.isOutput] at this
  · simp
  · simp

namespace EndingProtocol

variable {V S W T Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {peers : S → List Peer} {terminal : S → T}

/-- At a state the machine reaches before its session ended, an event that ends the session asks
for what `Ending.effects` lists and leaves the terminal as it was. -/
theorem ending (h : EndingProtocol boot load step peers terminal) {o : Origin V} {pre : List Event}
    {s : S} (reached : reach boot load step o pre = some s) (unended : Trace.unended pre = true)
    (ev : Event) (ends : (ev.ends true).isSome = true) :
    (step s ev).2 = Ending.effects ev (peers s) ((step s ev).2.filter Effect.isOutput) ∧
      terminal (step s ev).1 = terminal s := by
  obtain ⟨effects, kept⟩ := (h.1 o pre ev).1 ends
  have effects := effects unended
  rw [reached] at effects
  rw [reach_snoc, reached] at kept
  exact ⟨Option.some.inj effects, Option.some.inj kept⟩

/-- At a state the machine reaches, an event that does not end the session asks for no end
record, final screen or exit. -/
theorem unending (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (quiet : (ev.ends true).isNone = true) : (step s ev).2.all (!·.final) = true := by
  have untouched := ((h.1 o pre ev).2 quiet).1
  rwa [reached] at untouched

/-- At the state a boot's trace reaches before any ending, an event that does not end the session
tells no connection how it ended. -/
theorem untold (h : EndingProtocol boot load step peers terminal) (vt : V)
    (fields metadata : List (String × String)) {pre : List Event}
    (before : ∀ e ∈ pre, (e.ends true).isNone) (ev : Event) (quiet : (ev.ends true).isNone = true) :
    (step (trace step (boot vt fields metadata) pre).1 ev).2.all (!·.tells) = true :=
  ((h.1 (.boot vt fields metadata) pre ev).2 quiet).2 before

/-- At a state the machine reaches, an event that does not end the session asks for none of an
ending's effects, through any audience: no end record, no final screen and no exit. -/
theorem unending_not_mem (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (quiet : (ev.ends true).isNone = true) :
    (∀ r, Effect.record r ∉ (step s ev).2) ∧
      Effect.finalScreen ∉ (step s ev).2 ∧ Effect.exit ∉ (step s ev).2 := by
  have all := List.all_eq_true.mp (h.unending reached ev quiet)
  exact
    ⟨fun r mem => by simpa [Effect.final] using all _ mem, fun mem => by
      simpa [Effect.final] using all _ mem, fun mem => by simpa [Effect.final] using all _ mem⟩

/-- **`step_ended_reports`, at every state the machine reaches before its session ended**: an event
asks the daemon to exit exactly when it ends the session, and then its effects end with the end
record, the save or the delete as the ending says and the exit, after neither a save nor a delete
and after how the session ended, told to each connection attached or waiting; the terminal stays
as it was. -/
theorem ended_reports (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) :
    (Effect.exit ∈ (step s ev).2 ↔ (ev.ends ((peers s).any (·.attached))).isSome) ∧
      ∀ e keep,
        ev.ends ((peers s).any (·.attached)) = some (e, keep) →
          ∃ front,
            (step s ev).2 =
                front ++
                  [.record e.record, if keep then Effect.checkpoint else Effect.dropCheckpoint,
                    .exit] ∧
              Effect.checkpoint ∉ front ∧
              Effect.dropCheckpoint ∉ front ∧
              (∀ c ∈ peers s,
                c.attached = true ∨ c.waiting = true → e.told.map (Effect.send c.id) <:+: front) ∧
              terminal (step s ev).1 = terminal s := by
  cases ending? : (ev.ends true).isSome
  · have quiet : (ev.ends true).isNone = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using ending?
    have gone : (ev.ends ((peers s).any (·.attached))).isSome = false := by
      rw [Event.ends_isSome ev _ true]
      exact ending?
    refine ⟨by simpa [gone] using (h.unending_not_mem reached ev quiet).2.2, fun e keep ends => ?_⟩
    rw [ends] at gone
    cases gone
  · obtain ⟨effects, kept⟩ := h.ending reached unended ev ending?
    have heard (e : Ending) (keep : Bool)
      (ends : ev.ends ((peers s).any (·.attached)) = some (e, keep)) :
      ∃ front,
        (step s ev).2 =
            front ++
              [.record e.record, if keep then Effect.checkpoint else Effect.dropCheckpoint, .exit] ∧
          Effect.checkpoint ∉ front ∧
          Effect.dropCheckpoint ∉ front ∧
          (∀ c ∈ peers s,
            c.attached = true ∨ c.waiting = true → e.told.map (Effect.send c.id) <:+: front) ∧
          terminal (step s ev).1 = terminal s := by
      have outputs : ((step s ev).2.filter Effect.isOutput).all Effect.isOutput = true := by
        rw [List.all_eq_true]
        intro eff mem
        exact (List.mem_filter.mp mem).2
      refine ⟨_, effects.trans (Ending.effects_of ev (peers s) _ ends), ?_, ?_, ?_, kept⟩
      · exact fun mem => (Ending.front_quiet ev (peers s) _ outputs e _ mem).2.1 rfl
      · exact fun mem => (Ending.front_quiet ev (peers s) _ outputs e _ mem).2.2.1 rfl
      · intro c member listening
        have told : c ∈ (peers s).filter fun c => c.attached || c.waiting :=
          List.mem_filter.mpr ⟨member, by rcases listening with l | l <;> simp [l]⟩
        exact
          (infix_of_mem_flatMap (f := fun c => e.told.map (Effect.send c.id)) told).trans
            (List.infix_append _ _ _)
    obtain ⟨⟨e, keep⟩, ends⟩ :=
      Option.isSome_iff_exists.mp
        ((Event.ends_isSome ev ((peers s).any (·.attached)) true).trans ending?)
    refine ⟨⟨fun _ => by simp [ends], fun _ => ?_⟩, heard⟩
    obtain ⟨front, shape, -⟩ := heard e keep ends
    rw [shape]
    simp

/-- **`step_record_iff`, at every state the machine reaches before its session ended**: an event
leaves an end record exactly when it ends the session, and that record is its ending's. -/
theorem record_iff (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) (r : Record) :
    Effect.record r ∈ (step s ev).2 ↔
      ∃ e keep, ev.ends ((peers s).any (·.attached)) = some (e, keep) ∧ r = e.record := by
  cases ending? : (ev.ends true).isSome
  · have quiet : (ev.ends true).isNone = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using ending?
    have gone : ev.ends ((peers s).any (·.attached)) = none := by
      rw [← Option.not_isSome_iff_eq_none, Event.ends_isSome ev _ true, ending?]
      simp
    simp only [gone, reduceCtorEq, false_and, exists_false, iff_false]
    exact (h.unending_not_mem reached ev quiet).1 r
  · obtain ⟨effects, -⟩ := h.ending reached unended ev ending?
    obtain ⟨⟨e, keep⟩, ends⟩ :=
      Option.isSome_iff_exists.mp
        ((Event.ends_isSome ev ((peers s).any (·.attached)) true).trans ending?)
    have outputs : ((step s ev).2.filter Effect.isOutput).all Effect.isOutput = true := by
      rw [List.all_eq_true]
      intro eff mem
      exact (List.mem_filter.mp mem).2
    rw [effects, Ending.effects_of ev (peers s) _ ends]
    constructor
    · intro mem
      rcases List.mem_append.mp mem with front | last
      · exact absurd rfl ((Ending.front_quiet ev (peers s) _ outputs e _ front).1 r)
      · refine ⟨e, keep, ends, ?_⟩
        cases keep <;> simpa using last
    · rintro ⟨e', keep', ends', rfl⟩
      rw [ends] at ends'
      cases ends'
      simp

/-- **`step_final_screen`, at every state the machine reaches before its session ended**: an event
keeps the name's final screen exactly when it is the program's own end, and that end's effects
begin with the stop and then the final screen. -/
theorem final_screen (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) :
    (Effect.finalScreen ∈ (step s ev).2 ↔ ∃ o, ev = .childExited o) ∧
      ∀ o, ∃ rest, (step s (.childExited o)).2 = .stopProgram :: .finalScreen :: rest := by
  have own (o : Outcome) :
    ∃ rest, (step s (.childExited o)).2 = .stopProgram :: .finalScreen :: rest := by
    obtain ⟨effects, -⟩ := h.ending reached unended (.childExited o) rfl
    exact
      ⟨_,
        effects.trans
          (by
            simp only [Ending.effects, Event.ends, Event.stopsAt]; rfl)⟩
  refine ⟨⟨fun mem => ?_, fun ⟨o, own'⟩ => ?_⟩, own⟩
  · cases ending? : (ev.ends true).isSome
    · have quiet : (ev.ends true).isNone = true := by
        simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using ending?
      exact absurd mem (h.unending_not_mem reached ev quiet).2.1
    · obtain ⟨effects, -⟩ := h.ending reached unended ev ending?
      obtain ⟨⟨e, keep⟩, ends⟩ :=
        Option.isSome_iff_exists.mp
          ((Event.ends_isSome ev ((peers s).any (·.attached)) true).trans ending?)
      have outputs : ((step s ev).2.filter Effect.isOutput).all Effect.isOutput = true := by
        rw [List.all_eq_true]
        intro eff mem
        exact (List.mem_filter.mp mem).2
      rw [effects, Ending.effects_of ev (peers s) _ ends] at mem
      rcases List.mem_append.mp mem with front | last
      · exact (Ending.front_quiet ev (peers s) _ outputs e _ front).2.2.2.2 rfl
      · cases keep <;> simp at last
  · subst own'
    obtain ⟨rest, effects⟩ := own o
    rw [effects]
    simp

/-- **`step_told_iff_recorded`, of any machine**: along a trace from boot whose events end
nothing, the next event tells a connection how the session ended exactly when that event ends
the session, the message is one its ending tells, the event leaves that ending's end record, and
the connection was attached or waiting for the end. -/
theorem told_iff_recorded (h : EndingProtocol boot load step peers terminal) (vt : V)
    (fields metadata : List (String × String)) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (id : Nat) (m : Wire.Msg)
    (tells : m.Tells) :
    Effect.send id m ∈ (step (trace step (boot vt fields metadata) evs).1 ev).2 ↔
      ∃ e,
        (ev.ends true).map (·.1) = some e ∧
          m ∈ e.told ∧
          Effect.record e.record ∈ (step (trace step (boot vt fields metadata) evs).1 ev).2 ∧
          ((peers (trace step (boot vt fields metadata) evs).1).any fun c =>
              c.id == id && (c.attached || c.waiting)) =
            true := by
  have reached := reach_boot boot load step vt fields metadata evs
  have unended : Trace.unended evs = true := List.all_eq_true.mpr quiet
  have tellsM : ∀ id, (Effect.send id m : Effect Plan).tells = true := by
    intro id
    cases m <;> simp_all [Effect.tells, Wire.Msg.Tells]
  generalize (trace step (boot vt fields metadata) evs).1 = s at reached ⊢
  cases ending? : (ev.ends true).isSome
  · have none' : (ev.ends true).isNone = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using ending?
    have silent :=
      List.all_eq_true.mp
        (by
          have := ((h.1 (.boot vt fields metadata) evs ev).2 none').2 quiet
          rwa [reached] at this)
    have gone : ev.ends true = none := by
      rw [← Option.not_isSome_iff_eq_none, ending?]
      simp
    simp only [gone, Option.map_none, reduceCtorEq, false_and, exists_false, iff_false]
    intro mem
    simpa [tellsM] using silent _ mem
  · obtain ⟨effects, -⟩ := h.ending reached unended ev ending?
    obtain ⟨⟨e, keep⟩, ends⟩ :=
      Option.isSome_iff_exists.mp
        ((Event.ends_isSome ev ((peers s).any (·.attached)) true).trans ending?)
    have first : (ev.ends true).map (·.1) = some e := by
      have := congrArg (Option.map (·.1)) ends
      cases ev <;> simp_all [Event.ends]
    rw [effects, Ending.effects_of ev (peers s) _ ends]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro
        ((((stop | output) | ⟨c, ⟨member, listening⟩, m', told, same⟩) | ⟨c, -, closed⟩) | last)
      · cases ev with
        | childExited
          o =>
          simp only [Event.stopsAt, List.mem_cons, List.not_mem_nil, or_false] at stop
          rcases stop with stop | stop <;> cases stop
        | signal
          n =>
          simp only [Event.stopsAt, List.mem_cons, List.not_mem_nil, or_false] at stop
          cases stop
        | _ => simp [Event.stopsAt] at stop
      · cases m <;> simp [Wire.Msg.Tells] at tells <;> simp [Effect.isOutput] at output
      · cases same
        refine ⟨e, first, told, by simp, List.any_eq_true.mpr ⟨c, member, by simpa using listening⟩⟩
      · cases closed
      · rcases last with last | last | last <;> (try cases keep) <;> cases last
    · rintro ⟨e', first', told, -, any⟩
      rw [first] at first'
      cases first'
      obtain ⟨c, member, same⟩ := List.any_eq_true.mp any
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨rfl, listening⟩ := same
      exact .inl (.inl (.inr ⟨c, ⟨member, listening⟩, m, told, rfl⟩))

/-- **`step_ending_order`, at every state the machine reaches before its session ended**: an event
that ends the session asks first of all that the session's processes end, unless it is the stopped
program's end. -/
theorem ending_order (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) (e : Ending) (keep : Bool)
    (ends : ev.ends ((peers s).any (·.attached)) = some (e, keep)) :
    (∃ o, ev = .stopped o) ∨ ∃ rest, (step s ev).2 = .stopProgram :: rest := by
  have ending? : (ev.ends true).isSome = true := by
    rw [← Event.ends_isSome ev ((peers s).any (·.attached)) true, ends]
    rfl
  obtain ⟨effects, -⟩ := h.ending reached unended ev ending?
  rw [effects, Ending.effects_of ev (peers s) _ ends]
  cases ev with
  | childExited o => exact .inr ⟨_, rfl⟩
  | stopped o => exact .inl ⟨o, rfl⟩
  | signal n => exact .inr ⟨_, rfl⟩
  | _ => simp [Event.ends] at ends

/-- **`step_signal_saves`, at every state the machine reaches before its session ended**: a stop
signal stops the program, tells each connection attached or waiting that the signal saved the
session, and ends with the record that says so, the save and the exit, never a delete; the
terminal stays as it was. -/
theorem signal_saves (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (n : UInt8) :
    ∃ front,
      (step s (.signal n)).2 = .stopProgram :: front ++ [.record (.saved n), .checkpoint, .exit] ∧
        Effect.dropCheckpoint ∉ front ∧
        (∀ c ∈ peers s,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved n) ∈ front) ∧
        terminal (step s (.signal n)).1 = terminal s := by
  obtain ⟨-, heard⟩ := h.ended_reports reached unended (.signal n)
  obtain ⟨front₀, shape, -, dropped, told, kept⟩ := heard (.saved n) true rfl
  rcases h.ending_order reached unended (.signal n) (.saved n) true rfl with ⟨o, stopped⟩ |
    ⟨rest, first⟩
  · cases stopped
  · cases front₀ with
    | nil =>
      rw [shape] at first
      cases first
    | cons x front =>
      rw [shape] at first
      obtain ⟨rfl, -⟩ := List.cons.inj first
      refine
        ⟨front, shape, fun mem => dropped (List.mem_cons_of_mem _ mem), fun c member listening =>
          ?_, kept⟩
      have saved : Effect.send c.id (.saved n) ∈ Effect.stopProgram :: front :=
        (told c member listening).subset (by simp [Ending.told])
      rcases List.mem_cons.mp saved with same | mem
      · cases same
      · exact mem

end EndingProtocol

/-! ## The stop -/

/-- Effects that are exactly a kill's are the stop of the session's processes and then the close
of the connection. -/
theorem Kill.only_eq {Plan : Type} {id : Nat} {effs : List (Effect Plan)}
    (h : Kill.only id effs = true) : effs = [.stopProgram, .close id] := by
  unfold Kill.only at h
  split at h
  · rw [beq_iff_eq.mp h]
  · cases h

/-- The discipline of the stop that `Challenge.lean`'s `stops_exactly` states, of any machine: how
it boots, how it loads a handoff and its transition, observed through the record an identifier
finds (`client?`) and its terminal, with its stop sequence `ending`. The spec's `StopsExactly`
holds from every origin after every trace, at every event and every message of every connection,
on every host where SIGKILL ends a process within the grace (`Signal.Ends`) and a signal to a group
reaches each of its members (`Os.Signal.Group`). -/
@[expose]
def StopsExactly.Everywhere {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (terminal : S → T) (ending : List Stop.Send) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
    (gone : UInt32 → Nat → Nat → Bool),
    Signal.Ends gone →
      ∀ (member reaches : Nat → Nat → Bool),
        Os.Signal.Group member reaches →
          StopsExactly boot load step client? terminal ending o pre ev id m gone member reaches

namespace StopsExactly.Everywhere

variable {V S W T Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Peer} {terminal : S → T} {ending : List Stop.Send}

/-- What a machine that keeps the stop's discipline does at a state it reaches: the parts that
read no process, instantiated with a host whose every process ends at once and whose groups hold
every process, which meets both world claims. -/
theorem at_state (h : StopsExactly.Everywhere boot load step client? terminal ending) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (id : Nat) (m : Wire.Msg) :
    (!((step s ev).2.any Effect.stops) || ((ev.ends true).isSome || ev.kills (client? s))) = true ∧
      ((!((step s ev).2.any Effect.saves) ||
            (ev.isTick || ev.leaves (client? s) || ev.detachesAll (client? s) ||
              (ev.ends true).isSome)) &&
          (!Trace.unended pre || !((step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
        true ∧
      (Trace.unended pre = true →
        (Event.msg id m).kills (client? s) = true → Kill.only id (step s (.msg id m)).2 = true) ∧
      ((Event.msg id m).kills (client? s) = true → terminal (step s (.msg id m)).1 = terminal s) ∧
      (step s (.closed id)).2.all Effect.closeOnly = true ∧
      terminal (step s (.closed id)).1 =
        (bif (step s (.closed id)).2.any (·.resizes) then terminal (step s (.closed id)).1
        else terminal s) := by
  obtain ⟨stops, saves, heeded, opened, closes, closed, -⟩ :=
    h o pre ev id m (fun _ _ _ => true) (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true)
      (fun _ _ _ => rfl) 0 [] rfl
  simp only [reached, Option.all_some] at stops saves heeded closes
  simp only [reach_snoc, reached, Option.map_some] at opened closed
  refine ⟨stops, saves, fun unended kills => ?_, fun kills => ?_, closes, Option.some.inj closed⟩
  · rw [unended, kills, Bool.not_true, Bool.false_or, Bool.false_or] at heeded
    exact heeded
  · have kept := Option.some.inj opened
    rw [kills] at kept
    exact kept

/-- **A kill stops the session, at every state the machine reaches before its session ended**: a
kill from a connection that may send one asks exactly the stop of the session's processes and the
close of the connection, and leaves the terminal as it was, and the session's fields, observed
through `fieldList`, of a machine whose events keep them at every state it reaches, as
`fields_from_owners` says. -/
theorem kill_stops (h : StopsExactly.Everywhere boot load step client? terminal ending) {F : Type}
    (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (id : Nat) {c : Peer} (hc : client? s id = some c)
    (writable : c.mode = .writable) :
    (step s (.msg id .kill)).2 = [.stopProgram, .close id] ∧
      terminal (step s (.msg id .kill)).1 = terminal s ∧
      fieldList (step s (.msg id .kill)).1 = fieldList s := by
  obtain ⟨-, -, heeded, opened, -, -⟩ := h.at_state reached (.msg id .kill) id .kill
  have kills : (Event.msg id .kill).kills (client? s) = true := by
    simp [Event.kills, hc, Kill.reached, writable]
  exact ⟨Kill.only_eq (heeded unended kills), opened kills, fields o pre s reached _⟩

/-- **`ending_clean`, of any machine that keeps the stop's discipline**: the stop sequence is
linger's ending (`Stop.ending`), and it ends every process of the program's group, when SIGKILL
ends a process within the grace and a signal to the group reaches each of its members. -/
theorem ending_clean (h : StopsExactly.Everywhere boot load step client? terminal ending)
    (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone) (member reaches : Nat → Nat → Bool)
    (group : Os.Signal.Group member reaches) (program : Nat) (alive : List Nat)
    (members : ∀ pid ∈ alive, member program pid = true) :
    ending = Stop.ending ∧
      ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = [] := by
  obtain ⟨-, -, -, -, -, -, sequence, clean⟩ :=
    h (.handed []) [] (.tick 0) 0 .info gone ends member reaches group program alive
      (List.all_eq_true.mpr members)
  exact ⟨sequence, clean⟩

end StopsExactly.Everywhere

/-! ## The driver

`Driver.spec` settles each event as `Driver.settle` does. In the identity monad, `Driver.Settles`
is the same as a queue: each event, then the feedback the model keeps of it, before the events
after it. -/

namespace Driver

variable {S Plan World : Type}

/-- Settling an event at a daemon that is not exiting: the session steps it, the driver performs
its effects, and unless one asks the daemon to exit it settles in turn each event their replies
fed back that is shallower than the event. -/
theorem settle_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (ev : Event) (running : r.exiting = false) :
    settle step execute r ev =
      performs execute (step r.st ev).1 r.world (step r.st ev).2 >>= fun answered =>
        if (step r.st ev).2.any Effect.exits then
          pure { st := (step r.st ev).1, world := answered.1, exiting := true }
        else
          (answered.2.filter (eventDepth · < eventDepth ev)).foldlM (settle step execute)
            { st := (step r.st ev).1, world := answered.1 } := by
  rw [settle.eq_def, ite_eq_right (by simp [running])]
  refine bind_congr fun answered => ?_
  split
  · rfl
  · exact List.foldlM_subtype (fun _ _ _ => rfl) |>.trans (by rw [List.unattach_attach])

/-- A daemon that is exiting settles nothing more. -/
theorem settle_exited {m : Type → Type} [Monad m] [LawfulMonad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (exited : r.exiting = true) (events : List Event) :
    events.foldlM (settle step execute) r = pure r := by
  induction events with
  | nil => rfl
  | cons ev rest ih => rw [List.foldlM_cons, settle.eq_def, ite_eq_left exited, pure_bind, ih]

/-- Effects ask the daemon to exit exactly when the exit is among them. -/
theorem any_exits {effs : List (Effect Plan)} :
    effs.any Effect.exits = true ↔ Effect.exit ∈ effs := by
  induction effs with
  | nil => simp
  | cons eff rest ih => cases eff <;> simp_all [Effect.exits]

/-- Effects without the exit do not ask the daemon to exit. -/
theorem any_exits_false {effs : List (Effect Plan)} (stays : Effect.exit ∉ effs) :
    effs.any Effect.exits = false := by
  cases asks : effs.any Effect.exits
  · rfl
  · exact absurd (any_exits.mp asks) stays

/-- In the identity monad, performing effects folds over them in order: each runs with the world
the previous one left, and what each reply feeds back follows what came before. -/
theorem performs_id (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (st : S)
    (world : World) (effs : List (Effect Plan)) :
    (performs execute st world effs).run =
      effs.foldl
        (fun acc eff =>
          ((execute st acc.1 eff).run.1, acc.2 ++ feedback eff (execute st acc.1 eff).run.2))
        (world, []) := by
  unfold performs
  rw [List.idRun_foldlM]
  rfl

/-- Performing effects only adds feedback after what came before. -/
theorem performs_prefix (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff))
    (st : S) (effs : List (Effect Plan)) (acc : World × List Event) :
    acc.2 <+:
      (effs.foldl
          (fun acc eff =>
            ((execute st acc.1 eff).run.1, acc.2 ++ feedback eff (execute st acc.1 eff).run.2))
          acc).2 := by
  induction effs generalizing acc with
  | nil => exact List.prefix_refl _
  | cons eff rest ih =>
    rw [List.foldl_cons]
    exact
      (List.prefix_append acc.2 (feedback eff (execute st acc.1 eff).run.2)).trans
        (ih ((execute st acc.1 eff).run.1, acc.2 ++ feedback eff (execute st acc.1 eff).run.2))

/-- Performing a stop of the program feeds back how the program ended. -/
theorem performs_stopped (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff))
    (st : S) (world : World) (effs : List (Effect Plan)) (stops : Effect.stopProgram ∈ effs) :
    ∃ o, Event.stopped o ∈ (performs execute st world effs).run.2 := by
  rw [performs_id]
  generalize ((world, []) : World × List Event) = acc
  induction effs generalizing acc with
  | nil => simp at stops
  | cons eff rest ih =>
    rcases List.mem_cons.mp stops with rfl | later
    · refine ⟨(execute st acc.1 .stopProgram).run.2, ?_⟩
      exact (performs_prefix execute st rest _).subset (by simp [feedback])
    · exact ih later _

/-- Performing effects that each succeed threads the world through them in order and feeds back
what `fedBack` says of each. -/
theorem performs_success (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff))
    (ending : Outcome) (succeeds : ∀ st w eff, (execute st w eff).run.2 = success ending eff)
    (st : S) (world : World) (effs : List (Effect Plan)) :
    (performs execute st world effs).run =
      (effs.foldl (fun world eff => (execute st world eff).run.1) world,
        effs.flatMap (fedBack ending)) := by
  rw [performs_id]
  suffices
    ∀ acc : World × List Event,
      effs.foldl
          (fun acc eff =>
            ((execute st acc.1 eff).run.1, acc.2 ++ feedback eff (execute st acc.1 eff).run.2))
          acc =
        (effs.foldl (fun world eff => (execute st world eff).run.1) acc.1,
          acc.2 ++ effs.flatMap (fedBack ending))
    by simpa using this (world, [])
  intro acc
  induction effs generalizing acc with
  | nil => simp
  | cons eff rest ih =>
    rw [List.foldl_cons, ih, succeeds]
    have fed : feedback eff (success ending eff) = fedBack ending eff := by cases eff <;> rfl
    simp [fed, List.append_assoc]

/-- One event settled at a daemon that is not exiting, in the identity monad, before any of its
feedback: the state its step leaves, the world its effects leave, the daemon exiting if one asks
it to, and the feedback the driver settles next, the events the effects' replies fed back that
are shallower than the event. -/
def settleOnce (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (r : Result S World)
    (ev : Event) : Result S World × List Event :=
  ({  st := (step r.st ev).1
      world := (performs execute (step r.st ev).1 r.world (step r.st ev).2).run.1
      exiting := (step r.st ev).2.any Effect.exits },
    (performs execute (step r.st ev).1 r.world (step r.st ev).2).run.2.filter
      (eventDepth · < eventDepth ev))

/-- The feedback queue the model settles, in the identity monad: `Settles step execute r events
out` says that from `r` the driver, handed `events`, settles each in turn, the feedback of each
before the events after it, and ends at `out`, stopping once an event asks the daemon to exit. -/
inductive Settles (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) :
    Result S World → List Event → Result S World → Prop
  /-- No event is left. -/
  | idle (r : Result S World) : Settles step execute r [] r
  /-- The daemon is exiting, so it settles nothing more. -/
  |
  stopped (r : Result S World) (events : List Event) (exited : r.exiting = true) :
    Settles step execute r events r
  /-- The next event is settled, then its feedback, then the events after it. -/
  |
  next {r : Result S World} {ev : Event} {rest : List Event} {out : Result S World}
    (running : r.exiting = false)
    (later :
      Settles step execute (settleOnce step execute r ev).1
        ((settleOnce step execute r ev).2 ++ rest) out) :
    Settles step execute r (ev :: rest) out

namespace Settles

variable {step : S → Event → S × List (Effect Plan)}
  {execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)}

/-- From an exiting daemon, the queue ends where it starts. -/
theorem exited_eq {r out : Result S World} {events : List Event}
    (h : Settles step execute r events out) (exited : r.exiting = true) : out = r := by
  cases h with
  | idle => rfl
  | stopped => rfl
  | next running _ => simp_all

/-- Settling one run of events and then another settles the two. -/
theorem append {r mid out : Result S World} {first rest : List Event}
    (h : Settles step execute r first mid) (h' : Settles step execute mid rest out) :
    Settles step execute r (first ++ rest) out := by
  induction h with
  | idle => exact h'
  | stopped r events exited =>
    rw [h'.exited_eq exited]
    exact .stopped r _ exited
  | next running _ ih => exact .next running (by simpa [List.append_assoc] using ih h')

/-- Folding `settle` over events, each of which it settles as the queue does, settles them all. -/
theorem foldlM (events : List Event)
    (each : ∀ ev ∈ events, ∀ r, Settles step execute r [ev] (settle step execute r ev).run)
    (r : Result S World) :
    Settles step execute r events (events.foldlM (settle step execute) r).run := by
  induction events generalizing r with
  | nil => exact .idle r
  | cons ev rest ih =>
    rw [List.foldlM_cons]
    exact (each ev (by simp) r).append (ih (fun e mem => each e (by simp [mem])) _)

end Settles

/-- `settle` settles an event as the queue does. -/
theorem settle_settles (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (r : Result S World)
    (ev : Event) : Settles step execute r [ev] (settle step execute r ev).run := by
  induction ev using (measure eventDepth).wf.induction generalizing r with
  | h ev ih =>
    cases running : r.exiting
    · rw [settle_eq step execute r ev running]
      refine .next running ?_
      rw [List.append_nil]
      cases exits : (step r.st ev).2.any Effect.exits
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have once :
          (settleOnce step execute r ev).1 =
            { st := (step r.st ev).1,
              world := (performs execute (step r.st ev).1 r.world (step r.st ev).2).run.1 } := by
          simp [settleOnce, exits]
        rw [once]
        exact
          Settles.foldlM _
            (fun follow mem r' =>
              ih follow
                (show eventDepth follow < eventDepth ev from
                  of_decide_eq_true (List.mem_filter.mp mem).2)
                r')
            _
      · simp only [↓reduceIte]
        have once :
          (settleOnce step execute r ev).1 =
            { st := (step r.st ev).1,
              world := (performs execute (step r.st ev).1 r.world (step r.st ev).2).run.1,
              exiting := true } := by
          simp [settleOnce, exits]
        rw [once]
        exact .stopped _ _ rfl
    · rw [settle.eq_def, ite_eq_left running]
      exact .stopped r _ running

/-- `spec` settles a batch as the queue does. -/
theorem spec_settles (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (r : Result S World)
    (events : List Event) : Settles step execute r events (spec step execute r events).run :=
  Settles.foldlM events (fun ev _ r => settle_settles step execute r ev) r

namespace Settles

variable {step : S → Event → S × List (Effect Plan)}
  {execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)}

/-- **With every effect succeeding, the queue runs the trace `Handles` describes**, when no
feedback is dropped: at each state of a predicate that every event asking no exit keeps, such an
event feeds back only shallower events. From an active driver it ends in the state of that trace,
in the world its effects give, executed in order, each with the state its event left, and exits
exactly when one of the events asked it to. -/
theorem refines {P : S → Prop}
    (closed : ∀ s ev, P s → Effect.exit ∉ (step s ev).2 → P (step s ev).1) {ending : Outcome}
    (succeeds : ∀ st w eff, (execute st w eff).run.2 = success ending eff)
    (shallow :
      ∀ s ev,
        P s →
          Effect.exit ∉ (step s ev).2 →
          ∀ e ∈ (step s ev).2.flatMap (fedBack ending), eventDepth e < eventDepth ev)
    {r out : Result S World} {events : List Event} (h : Settles step execute r events out)
    (start : P r.st) (running : r.exiting = false) :
    ∃ handled exits,
      Handles step ending r.st events handled exits ∧
        out.st = (trace step r.st handled).1 ∧
        out.world =
          (trace (withState step) r.st handled).2.foldl
            (fun world (asked : S × Effect Plan) => (execute asked.1 world asked.2).run.1) r.world ∧
        out.exiting = exits := by
  induction h with
  | idle r => exact ⟨[], false, .done _, rfl, rfl, running⟩
  | stopped r events exited => simp_all
  | @next r ev rest out active later
    ih =>
    have performed :=
      performs_success execute ending succeeds (step r.st ev).1 r.world (step r.st ev).2
    by_cases asks : Effect.exit ∈ (step r.st ev).2
    · have exited : (settleOnce step execute r ev).1.exiting = true := any_exits.mpr asks
      rw [later.exited_eq exited]
      refine ⟨[ev], true, .exit _ _ _ asks, rfl, ?_, exited⟩
      simp [settleOnce, performed, trace, withState, List.foldl_map]
    · have whole :
        (settleOnce step execute r ev).2 = (step r.st ev).2.flatMap (fedBack ending) := by
        simp only [settleOnce, performed]
        exact List.filter_eq_self.mpr fun e mem => decide_eq_true (shallow r.st ev start asks e mem)
      obtain ⟨handled, exits, handles, hst, hworld, hexits⟩ :=
        ih (closed r.st ev start asks) (any_exits_false asks)
      rw [whole] at handles
      refine ⟨ev :: handled, exits, .next _ _ _ _ _ asks handles, hst, ?_, hexits⟩
      rw [hworld]
      simp only [settleOnce, performed, trace, withState, List.foldl_append, List.foldl_map]

/-- **Disconnects and failed saves keep the queue running**, when at each state of a predicate that
every event asking no exit keeps, no event shallower than the program's end asks the daemon to
exit: their feedback is shallower still. -/
theorem alive {P : S → Prop} (closed : ∀ s ev, P s → Effect.exit ∉ (step s ev).2 → P (step s ev).1)
    (stays : ∀ s ev, P s → eventDepth ev < 2 → Effect.exit ∉ (step s ev).2) {r out : Result S World}
    {events : List Event} (h : Settles step execute r events out) (start : P r.st)
    (running : r.exiting = false) (shallow : ∀ ev ∈ events, eventDepth ev < 2) :
    out.exiting = false := by
  induction h with
  | idle => exact running
  | stopped r events exited => simp_all
  | @next r ev rest out active later
    ih =>
    have depth := shallow ev (by simp)
    refine
      ih (closed r.st ev start (stays r.st ev start depth))
        (any_exits_false (stays r.st ev start depth)) ?_
    intro e mem
    rcases List.mem_append.mp mem with fed | after
    · exact Nat.lt_trans (of_decide_eq_true (List.mem_filter.mp fed).2) depth
    · exact shallow e (List.mem_cons_of_mem ev after)

/-- **The program's end in the queue ends it exited**, when at each state of a predicate that every
event asking no exit keeps, the program's end asks the daemon to exit. -/
theorem exits_of_stopped {P : S → Prop}
    (closed : ∀ s ev, P s → Effect.exit ∉ (step s ev).2 → P (step s ev).1)
    (ends : ∀ s o, P s → Effect.exit ∈ (step s (.stopped o)).2) {r out : Result S World}
    {events : List Event} (h : Settles step execute r events out) (start : P r.st) {o : Outcome}
    (told : Event.stopped o ∈ events) : out.exiting = true := by
  induction h with
  | idle => simp at told
  | stopped r events exited => exact exited
  | @next r ev rest out active later
    ih =>
    rcases List.mem_cons.mp told with rfl | after
    · have exited : (settleOnce step execute r (.stopped o)).1.exiting = true :=
        any_exits.mpr (ends r.st o start)
      rw [later.exited_eq exited]
      exact exited
    · by_cases asks : Effect.exit ∈ (step r.st ev).2
      · have exited : (settleOnce step execute r ev).1.exiting = true := any_exits.mpr asks
        rw [later.exited_eq exited]
        exact exited
      · exact ih (closed r.st ev start asks) (List.mem_append_right _ after)

end Settles

/-- **A stop ends the session, of the model**: in the identity monad, once an event's effects
stop the program the daemon exits, when at each state of a predicate that every event asking no
exit keeps, the program's end asks the daemon to exit, and an event that asks the stop and no exit
feeds the program's end back, which is shallower. -/
theorem spec_stop_exits {P : S → Prop} {step : S → Event → S × List (Effect Plan)}
    (closed : ∀ s ev, P s → Effect.exit ∉ (step s ev).2 → P (step s ev).1)
    (ends : ∀ s o, P s → Effect.exit ∈ (step s (.stopped o)).2)
    (deep :
      ∀ s ev,
        P s → Effect.stopProgram ∈ (step s ev).2 → Effect.exit ∉ (step s ev).2 → 2 < eventDepth ev)
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (r : Result S World)
    (ev : Event) (start : P r.st) (stops : Effect.stopProgram ∈ (step r.st ev).2) :
    (spec step execute r [ev]).run.exiting = true := by
  have settled := spec_settles step execute r [ev]
  generalize (spec step execute r [ev]).run = out at settled ⊢
  cases settled with
  | stopped _ _ exited => exact exited
  | next active later =>
    by_cases asks : Effect.exit ∈ (step r.st ev).2
    · have exited : (settleOnce step execute r ev).1.exiting = true := any_exits.mpr asks
      rw [later.exited_eq exited]
      exact exited
    · obtain ⟨o, fed⟩ := performs_stopped execute (step r.st ev).1 r.world _ stops
      have kept : Event.stopped o ∈ (settleOnce step execute r ev).2 :=
        List.mem_filter.mpr ⟨fed, decide_eq_true (deep r.st ev start stops asks)⟩
      exact
        later.exits_of_stopped closed ends (closed r.st ev start asks) (List.mem_append_left _ kept)

end Driver

/-! ### What the protocols say of the driver

A driver that performs the model over a transition that keeps the ending protocol and the stop's
discipline does, at every state the machine reaches before its session ended, what three headlines
that `daemon_performs_model` (`Challenge.lean`) took the place of say: with every effect
succeeding it hands the session the events `Handles` describes (`run_refines`), disconnects and
failed saves keep it running (`run_feedback_alive`), and a stop ends the session
(`run_stop_exits`). The model drops feedback no shallower than the event that asked for it, and
neither protocol lets a machine ask for feedback the model would drop: an event that asks the stop
and no exit is a message from a connection, deeper than every feedback, since only an ending or a
writer's kill asks the stop and an ending asks the exit. Once an event ended the session the
driver exits, and what its ended session answers is in `EndedAnswers`. -/

/-- A driver that performs the model over the transition `step`: in every lawful monad it runs
every batch as `Driver.spec` runs it, as `daemon_performs_model` (`Challenge.lean`) states of the
daemon's. -/
@[expose]
def Driver.Performs {S Plan : Type} (step : S → Event → S × List (Effect Plan))
    (D :
      ∀ {m : Type → Type} [Monad m] {World : Type},
        (S → World → (eff : Effect Plan) → m (World × Driver.Reply eff)) →
          Driver.Result S World → List Event → m (Driver.Result S World)) :
    Prop :=
  ∀ {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
    (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
    (r : Driver.Result S World) (events : List Event),
    D execute r events = Driver.spec step execute r events

namespace Driver.Performs

variable {V S W T Plan World : Type}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {peers : S → List Peer} {client? : S → Nat → Option Peer} {terminal : S → T}
  {ending : List Stop.Send}
  {D :
    ∀ {m : Type → Type} [Monad m] {World : Type},
      (S → World → (eff : Effect Plan) → m (World × Driver.Reply eff)) →
        Driver.Result S World → List Event → m (Driver.Result S World)}

/-- At a state the machine reaches before its session ended, an event that ends the session asks
the daemon to exit, and one that does not asks no exit. -/
theorem exit_iff (protocol : EndingProtocol boot load step peers terminal) {o : Origin V} {s : S}
    (reached : ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s) (ev : Event) :
    Effect.exit ∈ (step s ev).2 ↔ (ev.ends true).isSome := by
  obtain ⟨pre, unended, reached⟩ := reached
  rw [(protocol.ended_reports reached unended ev).1, Event.ends_isSome ev _ true]

/-- The states a machine reaches before its session ended, from an origin, are closed under every
event that asks no exit, of a machine that keeps the ending protocol: such an event ends
nothing. -/
theorem reached_step (protocol : EndingProtocol boot load step peers terminal) {o : Origin V}
    {s : S} (reached : ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s)
    (ev : Event) (stays : Effect.exit ∉ (step s ev).2) :
    ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some (step s ev).1 := by
  obtain ⟨pre, unended, h⟩ := reached
  have quiet : (ev.ends true).isNone = true := by
    cases ends : ev.ends true with
    | none => rfl
    | some _ =>
      exact
        absurd
          ((exit_iff protocol ⟨pre, unended, h⟩ ev).mpr
            (by
              rw [ends]; rfl))
          stays
  have before : pre.all (fun ev => (ev.ends true).isNone) = true := unended
  refine
    ⟨pre ++ [ev], ?_, by
      rw [reach_snoc, h]; rfl⟩
  show (pre ++ [ev]).all (fun ev => (ev.ends true).isNone) = true
  simp only [List.all_append, before, List.all_cons, quiet, List.all_nil, Bool.and_self]

/-- At a state the machine reaches before its session ended, an event that asks the stop of the
session's processes and no exit is a message from a connection: deeper than any feedback. -/
theorem deep (protocol : EndingProtocol boot load step peers terminal)
    (stops : StopsExactly.Everywhere boot load step client? terminal ending) {o : Origin V} {s : S}
    (reached : ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s) (ev : Event)
    (stop : Effect.stopProgram ∈ (step s ev).2) (stays : Effect.exit ∉ (step s ev).2) :
    2 < Driver.eventDepth ev := by
  obtain ⟨pre, unended, reached'⟩ := reached
  have only := (stops.at_state reached' ev 0 .info).1
  have asked : (step s ev).2.any Effect.stops = true := List.any_eq_true.mpr ⟨_, stop, rfl⟩
  rw [asked, Bool.not_true, Bool.false_or] at only
  cases ending? : (ev.ends true).isSome
  · rw [ending?, Bool.false_or] at only
    cases ev <;> simp_all [Event.kills, Driver.eventDepth]
  · exact absurd ((exit_iff protocol ⟨pre, unended, reached'⟩ ev).mpr ending?) stays

/-- **`run_refines`, at every state the machine reaches before its session ended**: with every
effect succeeding, from an active driver, a driver that performs the model hands the session the
events `Handles` describes, ends in the state of their trace and in the world their effects give,
executed in order, each with the state its event left, and exits exactly when one of them asked it
to. -/
theorem refines (protocol : EndingProtocol boot load step peers terminal)
    (stops : StopsExactly.Everywhere boot load step client? terminal ending)
    (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) (outcome : Outcome)
    (succeeds : ∀ st w eff, (execute st w eff).2 = Driver.success outcome eff) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (unended : Trace.unended pre = true)
    (events : List Event) (running : r.exiting = false) :
    ∃ handled exits,
      Driver.Handles step outcome r.st events handled exits ∧
        (D execute r events).st = (trace step r.st handled).1 ∧
        (D execute r events).world =
          (trace (Driver.withState step) r.st handled).2.foldl
            (fun world (asked : S × Effect Plan) => (execute asked.1 world asked.2).1) r.world ∧
        (D execute r events).exiting = exits := by
  have model : D execute r events = Driver.spec step execute r events := h execute r events
  rw [model]
  refine
    (Driver.spec_settles step execute r events).refines (P := fun s =>
      ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s)
      (fun _ ev reached stays => reached_step protocol reached ev stays) succeeds
      (fun s ev reached stays e fed => ?_) ⟨pre, unended, reached⟩ running
  obtain ⟨eff, asked, fed⟩ := List.mem_flatMap.mp fed
  cases eff with
  | stopProgram =>
    simp only [Driver.fedBack, List.mem_singleton] at fed
    subst fed
    exact deep protocol stops reached ev asked stays
  | _ => simp [Driver.fedBack] at fed

/-- **`run_feedback_alive`, at every state the machine reaches before its session ended**: a
batch of disconnects and failed saves keeps an active driver that performs the model running. -/
theorem feedback_alive (protocol : EndingProtocol boot load step peers terminal)
    (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (unended : Trace.unended pre = true)
    (events : List Event) (running : r.exiting = false)
    (failures : ∀ ev ∈ events, ev = .checkpointFailed ∨ ∃ id, ev = .closed id) :
    (D execute r events).exiting = false := by
  have model : D execute r events = Driver.spec step execute r events := h execute r events
  rw [model]
  refine
    (Driver.spec_settles step execute r events).alive (P := fun s =>
      ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s)
      (fun _ ev reached stays => reached_step protocol reached ev stays)
      (fun s ev reached shallow asks => ?_) ⟨pre, unended, reached⟩ running fun ev mem => ?_
  · have ending? := (exit_iff protocol reached ev).mp asks
    cases ev <;> simp_all [Driver.eventDepth, Event.ends]
  · rcases failures ev mem with rfl | ⟨id, rfl⟩ <;> simp [Driver.eventDepth]

/-- **`run_stop_exits`, at every state the machine reaches before its session ended**: once an
event's effects stop the program, a driver that performs the model exits. -/
theorem stop_exits (protocol : EndingProtocol boot load step peers terminal)
    (stops : StopsExactly.Everywhere boot load step client? terminal ending)
    (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (unended : Trace.unended pre = true)
    (ev : Event) (stop : Effect.stopProgram ∈ (step r.st ev).2) :
    (D execute r [ev]).exiting = true := by
  have model : D execute r [ev] = Driver.spec step execute r [ev] := h execute r [ev]
  rw [model]
  exact
    Driver.spec_stop_exits (P := fun s =>
      ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s)
      (fun _ ev reached stays => reached_step protocol reached ev stays)
      (fun s outcome reached => (exit_iff protocol reached (.stopped outcome)).mpr rfl)
      (fun s ev reached => deep protocol stops reached ev) execute r ev ⟨pre, unended, reached⟩ stop

end Driver.Performs

/-! ## Authority

What a connection that cannot write may ask, what rights a connection's messages give it, and the
sizes a read owes the pty, of any machine, and the headlines `writers_only` and `input_unrecorded`
(`Challenge.lean`) took the place of, derived at every state it reaches. -/

/-- A watcher's messages leave it a watcher's rights. -/
theorem Rights.read_watcher :
    ∀ msgs : List Wire.Msg, Rights.read ⟨true, .readOnly⟩ msgs = ⟨true, .readOnly⟩
  | [] => rfl
  | m :: rest => by cases m <;> simp [Rights.read, Rights.read_watcher rest]

/-- A message from a connection that cannot write leaves it unable to write. -/
theorem Rights.after_inert (client? : Nat → Option Peer) (count id : Nat) (m : Wire.Msg)
    (inert : Rights.inert (client? id) = true) :
    (Rights.after client? count (.msg id m) id).all Rights.watcher = true := by
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte]
  cases hc : client? id with
  | none => rfl
  | some
    c =>
    simp only [Rights.inert, hc, Option.map_some, Option.all_some, Rights.watcher, Rights.of,
      Bool.and_eq_true, beq_iff_eq] at inert
    have watched : Rights.of c = ⟨true, .readOnly⟩ := by simp only [Rights.of, inert.1, inert.2]
    simp only [Option.map_some, Option.all_some, watched, Rights.read_watcher]
    rfl

/-- An effect a connection that cannot write may ask is a message to it, its close or a save. -/
theorem Effect.only_cases {Plan : Type} {id : Nat} {eff : Effect Plan}
    (h : Effect.only id eff = true) :
    (∃ m, eff = .send id m) ∨ eff = .close id ∨ eff = .checkpoint := by
  cases eff <;> simp_all [Effect.only]

/-- A size the rule gives is the request, clamped. -/
theorem Size.next_eq {size p : Nat × Nat} {cols rows : UInt32}
    (h : Size.next size cols rows = some p) :
    p = (Terminal.Vt.clampDim cols.toNat, Terminal.Vt.clampDim rows.toNat) := by
  unfold Size.next at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- A record that sizes the session has a size with no zero in it. -/
theorem Size.sizes_dims {c : Peer} (h : Size.sizes c = true) : c.cols ≠ 0 ∧ c.rows ≠ 0 := by
  simp only [Size.sizes, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- A message at which the size rule gives the pty a size is an attach or a resize with no zero in
its size, or input or keys from a connection whose record's size has no zero in it, and the size it
gives is that size, clamped. -/
theorem Size.ask_sized {modes : Terminal.Vt.Modes} {roster : List Peer} {c : Peer} {fresh : Bool}
    {size p : Nat × Nat} {m : Wire.Msg} {c' : Peer} {fresh' : Bool}
    (h : Size.ask modes roster c fresh size m = some (some p, c', fresh')) :
    ∃ width height,
      ((∃ mode, m = .attach mode width height) ∨
          m = .resize width height ∨
          ((∃ bytes, m = .input bytes) ∨ ∃ keys, m = .keys keys) ∧
            width = c.cols ∧ height = c.rows) ∧
        width ≠ 0 ∧
        height ≠ 0 ∧ p = (Terminal.Vt.clampDim width.toNat, Terminal.Vt.clampDim height.toNat) := by
  cases m with
  | attach mode cols rows =>
    simp only [Size.ask] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i sizes
        obtain ⟨w, hh⟩ := Size.sizes_dims sizes
        exact ⟨cols, rows, .inl ⟨mode, rfl⟩, w, hh, Size.next_eq next⟩
      · cases next
  | resize cols rows =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i sizes
        obtain ⟨w, hh⟩ := Size.sizes_dims sizes
        exact ⟨cols, rows, .inr (.inl rfl), w, hh, Size.next_eq next⟩
      · cases next
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i real
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at real
        exact ⟨cols, rows, .inr (.inl rfl), real.1.2, real.2, Size.next_eq next⟩
      · cases next
  | input bytes =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i sizes
        obtain ⟨w, hh⟩ := Size.sizes_dims sizes
        exact ⟨c.cols, c.rows, .inr (.inr ⟨.inl ⟨bytes, rfl⟩, rfl, rfl⟩), w, hh, Size.next_eq next⟩
      · cases next
    · simp at h
  | keys ks =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i sizes
        obtain ⟨w, hh⟩ := Size.sizes_dims sizes
        exact ⟨c.cols, c.rows, .inr (.inr ⟨.inr ⟨ks, rfl⟩, rfl, rfl⟩), w, hh, Size.next_eq next⟩
      · cases next
    · simp at h
  | kill =>
    simp only [Size.ask] at h
    split at h <;> simp at h
  | detachAll =>
    simp only [Size.ask] at h
    split at h <;> simp at h
  | _ => simp [Size.ask] at h

theorem Size.owner_fold {roster : List Peer} :
    ∀ (best : Option Peer) {c : Peer},
      roster.foldl (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
            best =
          some c →
        best = some c ∨ c ∈ roster ∧ Size.sizes c = true := by
  induction roster with
  | nil => exact fun best _ h => .inl h
  | cons x rest ih =>
    intro best c h
    simp only [List.foldl_cons] at h
    rcases ih _ h with e | found
    · split at e
      · rename_i cond
        cases e
        simp only [Bool.and_eq_true] at cond
        exact .inr ⟨List.mem_cons_self, cond.1⟩
      · exact .inl e
    · exact .inr ⟨List.mem_cons_of_mem _ found.1, found.2⟩

/-- The record that owns the session's size is one of the records, and sizes the session. -/
theorem Size.owner_mem {roster : List Peer} {c : Peer} (h : Size.owner roster = some c) :
    c ∈ roster ∧ Size.sizes c = true := (Size.owner_fold none h).resolve_left (by simp)

/-- The size a connection's leaving owes the pty is the size, clamped, of a record of another
connection, which sizes the session. -/
theorem Size.heir_sized {roster : List Peer} {id : Nat} {size p : Nat × Nat}
    (h : p ∈ Size.heir roster id size) :
    ∃ c ∈ roster,
      c.id ≠ id ∧
        Size.sizes c = true ∧
        p = (Terminal.Vt.clampDim c.cols.toNat, Terminal.Vt.clampDim c.rows.toNat) := by
  simp only [Size.heir] at h
  split at h
  · cases owner : Size.owner (roster.filter (·.id != id)) with
    | none => simp [owner] at h
    | some c =>
      have found := Size.owner_mem owner
      obtain ⟨mem, other⟩ := List.mem_filter.mp found.1
      cases next : Size.next size c.cols c.rows with
      | none => simp [owner, next] at h
      | some
        q =>
        simp only [owner, next, Option.bind_some, Option.toList_some, List.mem_singleton] at h
        subst h
        exact ⟨c, mem, by simpa using other, found.2, Size.next_eq next⟩
  · cases h

/-- **Every size an event owes the pty is a writer's, real and clamped**: it is the size, clamped,
with no zero in it, of an attach or a resize the event's message is, or of the record of the
connection whose input or keys it is, from a connection the session holds a record of; or, as a
connection leaves, closed or for bytes its framer cannot read, the size of the record of another
connection that sizes the session; and no other event owes the pty a size. -/
theorem Size.owed_sized (modes : Terminal.Vt.Modes) (client? : Nat → Option Peer)
    (roster : List Peer) (size p : Nat × Nat) (ev : Event)
    (h : p ∈ Size.owed modes client? roster size ev) :
    (∃ id c,
        client? id = some c ∧
          ∃ m,
            ev = .msg id m ∧
              ∃ width height,
                ((∃ mode, m = .attach mode width height) ∨
                    m = .resize width height ∨
                    ((∃ bytes, m = .input bytes) ∨ ∃ keys, m = .keys keys) ∧
                      width = c.cols ∧ height = c.rows) ∧
                  width ≠ 0 ∧
                  height ≠ 0 ∧
                  p = (Terminal.Vt.clampDim width.toNat, Terminal.Vt.clampDim height.toNat)) ∨
      ∃ id,
        (ev = .malformed id ∨ ev = .closed id) ∧
          ∃ c ∈ roster,
            c.id ≠ id ∧
              Size.sizes c = true ∧
              p = (Terminal.Vt.clampDim c.cols.toNat, Terminal.Vt.clampDim c.rows.toNat) := by
  cases ev with
  | msg id m =>
    left
    cases hc : client? id with
    | none => simp [Size.owed, hc] at h
    | some c =>
      simp only [Size.owed, hc, Size.asks] at h
      cases asked : Size.ask modes roster c false size m with
      | none => simp [asked] at h
      | some r =>
        obtain ⟨next, c', fresh'⟩ := r
        cases next with
        | none => simp [asked] at h
        | some
          q =>
          simp only [asked, List.append_nil, Option.toList_some, List.mem_singleton] at h
          subst h
          exact ⟨id, c, hc, m, rfl, Size.ask_sized asked⟩
  | malformed id => exact .inr ⟨id, .inl rfl, Size.heir_sized h⟩
  | closed id => exact .inr ⟨id, .inr rfl, Size.heir_sized h⟩
  | _ => simp [Size.owed] at h

namespace WritersOnly

variable {V S W T Plan : Type} [DecidableEq Plan]
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Peer} {roster : S → List Peer} {terminal : S → T}
  {size : S → Nat × Nat} {modes : S → Terminal.Vt.Modes} {wake : S → Option Nat} {live : V → Prop}

/-- What a machine that keeps that authority does at a state it reaches. -/
theorem at_state (h : WritersOnly boot load step client? roster terminal size modes wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) (id : Nat) (m : Wire.Msg) :
    (!Rights.inert (client? s id) ||
          (step s (.msg id m)).2.all (Effect.only id) &&
            (step s (.malformed id)).2.all (Effect.only id)) =
        true ∧
      (client? s id).all
          (fun _ => !Unknown.is m || (step s (.msg id m)).2 == [Unknown.refusal id]) =
        true ∧
      (client? (step s ev).1 id).map Rights.of = Rights.after (client? s) (roster s).length ev id ∧
      ((roster (step s ev).1).map (·.id)).isSublist ((roster s).map (·.id) ++ ev.joins) = true ∧
      (step s ev).2.filterMap Effect.ptySize =
        (bif Trace.unended pre then Size.owed (modes s) (client? s) (roster s) (size s) ev
        else []) ∧
      (!Trace.unended pre ||
          Size.records (modes s) (client? s) (roster s) (size s) (roster (step s ev).1) ev) =
        true ∧
      ((Rights.inert (client? s id) || Unknown.is m) = true →
        terminal (step s (.msg id m)).1 = terminal s) ∧
      terminal (step s (.malformed id)).1 =
        (bif (step s (.malformed id)).2.any (·.resizes) then terminal (step s (.malformed id)).1
        else terminal s) := by
  obtain ⟨all, -, kept, dropped, -⟩ := h o pre ev id m
  simp only [reached, Option.all_some, Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨⟨only, refused⟩, rights⟩, order⟩, owed⟩, ranked⟩ := all
  simp only [reach_snoc, reached, Option.map_some] at kept dropped
  refine
    ⟨only, refused, beq_iff_eq.mp rights, order, beq_iff_eq.mp owed, ranked, fun holds => ?_,
      Option.some.inj dropped⟩
  have same := Option.some.inj kept
  rw [holds] at same
  exact same

/-- The size a machine that keeps that authority leaves its terminal at a state it reaches, from
an origin whose terminal a live session can hold. -/
theorem sized_at (h : WritersOnly boot load step client? roster terminal size modes wake live)
    {o : Origin V} (holds : o.holds live) {pre : List Event} {s : S}
    (reached : reach boot load step o pre = some s) (ev : Event) :
    size (step s ev).1 =
      bif Trace.unended pre then Size.after (modes s) (client? s) (roster s) (size s) ev
      else size s := by
  have sized := (h o pre ev 0 .info).2.1 holds
  simp only [reached, Option.all_some] at sized
  exact beq_iff_eq.mp sized

/-- **`run_readonly`, at every state the machine reaches**: a watcher's messages, however many,
leave the terminal as it was, and the session's fields, observed through `fieldList`, of a machine
whose events keep them at every state it reaches, as `fields_from_owners` says; and they ask only
messages to the watcher, its close and saves. -/
theorem readonly (h : WritersOnly boot load step client? roster terminal size modes wake live)
    {F : Type} (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) (msgs : List Wire.Msg) {c : Peer} (hc : client? s id = some c)
    (attached : c.attached = true) (watcher : c.mode = .readOnly) :
    terminal (trace step s (msgs.map (Event.msg id))).1 = terminal s ∧
      fieldList (trace step s (msgs.map (Event.msg id))).1 = fieldList s ∧
      ∀ eff ∈ (trace step s (msgs.map (Event.msg id))).2,
        (∃ m, eff = .send id m) ∨ eff = .close id ∨ eff = .checkpoint := by
  have inert : Rights.inert (client? s id) = true := by
    simp [Rights.inert, hc, Rights.of, Rights.watcher, attached, watcher]
  clear hc attached watcher
  induction msgs generalizing pre s with
  | nil => exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | cons m rest
    ih =>
    obtain ⟨only, -, rights, -, -, -, kept, -⟩ := h.at_state reached (.msg id m) id m
    have next : reach boot load step o (pre ++ [.msg id m]) = some (step s (.msg id m)).1 := by
      rw [reach_snoc, reached]
      rfl
    have inert' : Rights.inert (client? (step s (.msg id m)).1 id) = true := by
      rw [Rights.inert, rights]
      exact Rights.after_inert (client? s) _ id m inert
    obtain ⟨same, kept', effects⟩ := ih next inert'
    simp only [inert, Bool.not_true, Bool.false_or, Bool.and_eq_true] at only
    refine
      ⟨same.trans (kept (by simp [inert])), kept'.trans (fields o pre s reached _), fun eff mem =>
        ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact Effect.only_cases ((List.all_eq_true.mp only.1) eff mem)
    · exact effects eff mem

/-- **An attach takes the mode it asks for, at every state the machine reaches**: an attach from a
connection not yet attached attaches it with the mode it asks for, whatever its size. -/
theorem attach_mode (h : WritersOnly boot load step client? roster terminal size modes wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) {c : Peer} {mode : Mode} {cols rows : UInt32} (hc : client? s id = some c)
    (fresh : c.attached = false) :
    ∃ c',
      client? (step s (.msg id (.attach mode cols rows))).1 id = some c' ∧
        c'.attached = true ∧ c'.mode = mode := by
  obtain ⟨-, -, rights, -, -, -, -, -⟩ :=
    h.at_state reached (.msg id (.attach mode cols rows)) id .info
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte, hc, Option.map_some, Rights.read,
    Rights.of, fresh, Bool.false_eq_true] at rights
  cases hc' : client? (step s (.msg id (.attach mode cols rows))).1 id with
  | none =>
    rw [hc'] at rights
    cases rights
  | some c' =>
    rw [hc', Option.map_some, Option.some.injEq, Rights.of] at rights
    simp only [Rights.mk.injEq] at rights
    exact ⟨c', rfl, rights.1, rights.2⟩

/-- **A resize keeps its sender's mode, at every state the machine reaches**, whatever the
size. -/
theorem resize_mode (h : WritersOnly boot load step client? roster terminal size modes wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) {c : Peer} {cols rows : UInt32} (hc : client? s id = some c) :
    (client? (step s (.msg id (.resize cols rows))).1 id).map (·.mode) = some c.mode := by
  obtain ⟨-, -, rights, -, -, -, -, -⟩ := h.at_state reached (.msg id (.resize cols rows)) id .info
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte, hc, Option.map_some, Rights.read] at rights
  have modes := congrArg (Option.map Rights.mode) rights
  simpa [Option.map_map, Function.comp_def, Rights.of] using modes

/-- **`step_resizes_sized`, at every state the machine reaches**: every pty resize has positive
dimensions, and is a size with no zero in it, clamped, that the event asked for owes the pty: an
attach's or a resize's that the event's message is, or the record's of the connection whose input
or keys it is, from a connection the state holds a record of, or, as a connection leaves, the
record's of another connection that sizes the session; once an event ended the session, none is
asked. -/
theorem resizes_sized (h : WritersOnly boot load step client? roster terminal size modes wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) (cols rows : UInt32) (resized : Effect.resizePty cols rows ∈ (step s ev).2) :
    0 < cols ∧
      0 < rows ∧
      Trace.unended pre = true ∧
      (cols.toNat, rows.toNat) ∈ Size.owed (modes s) (client? s) (roster s) (size s) ev := by
  obtain ⟨-, -, -, -, owed, -, -, -⟩ := h.at_state reached ev 0 .info
  have mem : (cols.toNat, rows.toNat) ∈ (step s ev).2.filterMap Effect.ptySize :=
    List.mem_filterMap.mpr ⟨_, resized, rfl⟩
  rw [owed] at mem
  cases unended : Trace.unended pre
  · rw [unended, Bool.cond_false] at mem
    cases mem
  rw [unended, Bool.cond_true] at mem
  have positive :
    ∀ {width : UInt32} {n : Nat}, width ≠ 0 → n = Terminal.Vt.clampDim width.toNat → 0 < n := by
    intro width n _ e
    rw [e]
    simp only [Terminal.Vt.clampDim]
    omega
  have dims : 0 < cols.toNat ∧ 0 < rows.toNat := by
    rcases Size.owed_sized (modes s) (client? s) (roster s) (size s) _ _ mem with
      ⟨_, _, _, _, _, width, height, _, w0, h0, eq⟩ | ⟨_, _, c, _, _, sizes, eq⟩
    · simp only [Prod.mk.injEq] at eq
      exact ⟨positive w0 eq.1, positive h0 eq.2⟩
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨w0, h0⟩ := Size.sizes_dims sizes
      exact ⟨positive w0 eq.1, positive h0 eq.2⟩
  refine ⟨?_, ?_, rfl, mem⟩
  · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]
    exact dims.1
  · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]
    exact dims.2

/-- **A message this version does not know is refused, at every state the machine reaches**: such
a message, from a connection the state holds a record of, asks exactly its refusal, and leaves the
terminal as it was, and the session's fields, observed through `fieldList`, of a machine whose
events keep them at every state it reaches, as `fields_from_owners` says. -/
theorem unknown_refused
    (h : WritersOnly boot load step client? roster terminal size modes wake live) {F : Type}
    (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) {c : Peer} {tag : UInt8} {payload : List UInt8} (hc : client? s id = some c) :
    (step s (.msg id (.unknown tag payload))).2 =
        [.send id (.err "unknown message".toUTF8.toList)] ∧
      terminal (step s (.msg id (.unknown tag payload))).1 = terminal s ∧
      fieldList (step s (.msg id (.unknown tag payload))).1 = fieldList s := by
  obtain ⟨-, refused, -, -, -, -, kept, -⟩ :=
    h.at_state reached (.msg id (.unknown tag payload)) id (.unknown tag payload)
  simp only [hc, Option.all_some, Unknown.is, Bool.not_true, Bool.false_or, beq_iff_eq] at refused
  exact ⟨refused, kept (by simp [Unknown.is]), fields o pre s reached _⟩

end WritersOnly

/-- **`input_unrecorded`'s statement from boot, of any machine that never records input**: two
traces from a boot that differ only in the input their messages carry end in the same state but for
the text of a paste held (`unheld`), with the same effects but for what they write the program. -/
theorem InputUnrecorded.boot {V S W Plan : Type}
    {boot : V → List (String × String) → List (String × String) → S}
    {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
    {peers : S → List Peer} {unheld : S → S} (h : InputUnrecorded boot load step peers unheld)
    (vt : V) (fields metadata : List (String × String)) (evs evs' : List Event)
    (typed : Typed evs evs') :
    unheld (trace step (boot vt fields metadata) evs).1 =
        unheld (trace step (boot vt fields metadata) evs').1 ∧
      (trace step (boot vt fields metadata) evs).2.map Effect.blind =
        (trace step (boot vt fields metadata) evs').2.map Effect.blind := by
  obtain ⟨states, effects⟩ := h.2.2 (.boot vt fields metadata) evs evs' typed
  rw [reach_boot, reach_boot] at states
  simp only [Origin.start, Option.map_some] at effects states
  exact ⟨Option.some.inj states, Option.some.inj effects⟩

/-- Induction from the end of a list: a property of the empty list that survives appending one
element holds of every list. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons a r ih =>
    rw [List.reverse_cons]
    exact snoc _ a ih

/-! ## The screen and the program

`screen_is_output` and `program_hears_exactly` took the place of headlines over every state; each
is derived here at every state a machine that meets them reaches. -/

namespace ScreenIsOutput

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)} {screen : S → V}
  {scanner : S → Terminal.Mediation.Scan} {feed : V → List UInt8 → V} {resize : V → Nat → Nat → V}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}

/-- At every state the machine reaches, an event leaves the screen and the scanner as
`Mediated.after` gives them. -/
theorem at_state (h : ScreenIsOutput boot load step screen scanner feed resize mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) :
    (screen (step s ev).1, scanner (step s ev).1) =
      Mediated.after feed resize mediate (screen s, scanner s) (step s ev).2 ev := by
  have k := h.1 o pre ev
  rw [reach_snoc, reached] at k
  exact Option.some.inj k

/-- **The terminal's one source, the headline `screen_is_output` replaced, which
`step_vt_sources` proves of the session's machine**: at every state the machine reaches, an event
leaves the screen fed a chunk of output, or resized to some sizes in turn. -/
theorem terminal_sources (h : ScreenIsOutput boot load step screen scanner feed resize mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) :
    (∃ chunk, ev = .ptyOut chunk ∧ screen (step s ev).1 = feed (screen s) chunk) ∨
      ∃ sizes : List (Nat × Nat),
        screen (step s ev).1 =
          sizes.foldl (fun v (size : Nat × Nat) => resize v size.1 size.2) (screen s) := by
  have e := congrArg Prod.fst (at_state h reached ev)
  cases ev with
  | ptyOut chunk => exact .inl ⟨chunk, rfl, e⟩
  | childExited _ => exact .inr ⟨[], e⟩
  | stopped _ => exact .inr ⟨[], e⟩
  | signal _ => exact .inr ⟨[], e⟩
  | connected id => exact .inr ⟨(step s (.connected id)).2.filterMap Effect.ptySize, e⟩
  | msg id m => exact .inr ⟨(step s (.msg id m)).2.filterMap Effect.ptySize, e⟩
  | malformed id => exact .inr ⟨(step s (.malformed id)).2.filterMap Effect.ptySize, e⟩
  | closed id => exact .inr ⟨(step s (.closed id)).2.filterMap Effect.ptySize, e⟩
  | tick ms => exact .inr ⟨(step s (.tick ms)).2.filterMap Effect.ptySize, e⟩
  | observed obs => exact .inr ⟨(step s (.observed obs)).2.filterMap Effect.ptySize, e⟩
  | checkpointFailed => exact .inr ⟨(step s .checkpointFailed).2.filterMap Effect.ptySize, e⟩
  | notified d => exact .inr ⟨(step s (.notified d)).2.filterMap Effect.ptySize, e⟩
  | dropped id bytes => exact .inr ⟨(step s (.dropped id bytes)).2.filterMap Effect.ptySize, e⟩

end ScreenIsOutput

/-- What the writes to the program's terminal among effects write it is what the effects write
it. -/
theorem Effect.filterMap_pty_filter {Plan : Type} (effs : List (Effect Plan)) :
    (effs.filter (·.pty?.isSome)).filterMap Effect.pty? = effs.filterMap Effect.pty? := by
  induction effs with
  | nil => rfl
  | cons e rest ih => cases h : e.pty? <;> simp [h, ih]

/-- No connection but `id` can type exactly when each other one is detached or watches. -/
theorem Hears.others_eq_false {roster : List Peer} {id : Nat} :
    Hears.others roster id = false ↔
      ∀ other ∈ roster, other.id ≠ id → (other.attached && other.mode == .writable) = false := by
  simp only [Hears.others, List.any_eq_false]
  refine forall_congr' fun other => imp_congr_right fun _ => ?_
  by_cases hid : other.id = id
  · simp [hid]
  · have other_id : (other.id != id) = true := bne_iff_ne.mpr hid
    simp [other_id, hid]

namespace HearsExactly

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Peer} {roster : S → List Peer} {screen : S → V}
  {scanner : S → Terminal.Mediation.Scan} {modes : V → Terminal.Vt.Modes} {size : S → Nat × Nat}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}

/-- At every state the machine reaches, an event writes the program what `Hears.owed` gives, and
nothing once an event ended the session. -/
theorem at_state (h : HearsExactly boot load step client? roster screen scanner modes size mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) :
    (step s ev).2.filterMap Effect.pty? =
      bif Trace.unended pre then
        Hears.owed mediate (modes (screen s))
          (Size.after (modes (screen s)) (client? s) (roster s) (size s) ev) (client? s) (roster s)
          (screen s, scanner s) ev
      else [] := by
  have k := (h o pre ev 0 [] []).1
  rw [reached] at k
  exact Option.some.inj k

/-- At every state the machine reaches before its session ended, an event writes the program what
`Hears.owed` gives. -/
theorem at_unended
    (h : HearsExactly boot load step client? roster screen scanner modes size mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) :
    (step s ev).2.filterMap Effect.pty? =
      Hears.owed mediate (modes (screen s))
        (Size.after (modes (screen s)) (client? s) (roster s) (size s) ev) (client? s) (roster s)
        (screen s, scanner s) ev := by
  rw [at_state h reached, unended, Bool.cond_true]

/-- At every state the machine reaches before its session ended, an input message asks nothing
but the pty's resizes, first, and writes to the program's terminal of its connection's input. -/
theorem typed_only
    (h : HearsExactly boot load step client? roster screen scanner modes size mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (id : Nat) (bytes : List UInt8) :
    ((step s (.msg id (.input bytes))).2.dropWhile (·.resizes)).all (·.types id) = true := by
  have k := (h o pre (.msg id (.input bytes)) id bytes []).2
  rw [reached] at k
  simp only [Option.all_some, Bool.and_eq_true, unended, Bool.not_true, Bool.false_or] at k
  exact k.1.1.2.1

/-- **Input is written exactly, as `program_hears_exactly` gives**: at every state the machine
reaches before its session ended, an input message from a connection that can type and holds no
text of a paste writes the program exactly that input, and asks nothing else but the pty's resizes,
first. -/
theorem input_exact
    (h : HearsExactly boot load step client? roster screen scanner modes size mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) {id : Nat} {bytes : List UInt8} {c : Peer}
    (hc : client? s id = some c) (typist : c.mode = .writable) (unheld : c.held = "") :
    (step s (.msg id (.input bytes))).2.filterMap Effect.pty? = [bytes] ∧
      ((step s (.msg id (.input bytes))).2.dropWhile (·.resizes)).all (·.types id) = true := by
  refine ⟨?_, typed_only h reached unended id bytes⟩
  rw [at_unended h reached unended]
  simp [Hears.owed, hc, Hears.msgs, Rights.of, typist, unheld]

/-- At every state the machine reaches before its session ended, a `keys` message asks nothing
but the pty's resizes, first, and writes to the program's terminal of its connection's input. -/
theorem keys_typed_only
    (h : HearsExactly boot load step client? roster screen scanner modes size mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (id : Nat) (keys : List Wire.Key) :
    ((step s (.msg id (.keys keys))).2.dropWhile (·.resizes)).all (·.types id) = true := by
  have k := (h o pre (.msg id (.keys keys)) id [] keys).2
  rw [reached] at k
  simp only [Option.all_some, Bool.and_eq_true, unended, Bool.not_true, Bool.false_or] at k
  exact k.1.1.2.2

/-- **An attach reports focus exactly, as `program_hears_exactly` gives**: at every state the
machine reaches before its session ended, an attach writes the program the focus-in report, and
nothing else, exactly when the program asked for focus reports, the connection was not attached
and asks to write, and no other connection can type. -/
theorem attach_focus
    (h : HearsExactly boot load step client? roster screen scanner modes size mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) {id : Nat} {c : Peer} {mode : Mode} {cols rows : UInt32}
    (hc : client? s id = some c) (bytes : List UInt8) :
    bytes ∈ (step s (.msg id (.attach mode cols rows))).2.filterMap Effect.pty? ↔
      bytes = [0x1B, 0x5B, 0x49] ∧
        (modes (screen s)).focusEvents = true ∧
        c.attached = false ∧
        mode = .writable ∧
        ∀ other ∈ roster s,
          other.id ≠ id → (other.attached && other.mode == .writable) = false := by
  rw [at_unended h reached unended, ← Hears.others_eq_false]
  simp only [Hears.owed, hc, Option.elim_some, Hears.msgs, Rights.of]
  rcases Bool.eq_false_or_eq_true c.attached with attached | attached <;> cases mode <;>
    cases (modes (screen s)).focusEvents <;>
    cases Hears.others (roster s) id <;>
    simp [focusIn, attached]

end HearsExactly

/-! ## What clients see of the screen

`clients_see_screen` took the place of the headlines that an attach repaints and that output is
delivered; each is derived here at every state a machine that meets it reaches, the first with
`screen_is_output` and the second with it and `program_hears_exactly`. -/

/-- A size the size rule gives is one a `UInt32` holds: it is clamped. -/
theorem Size.next_clamped {size : Nat × Nat} {cols rows : UInt32} {sz : Nat × Nat}
    (hs : Size.next size cols rows = some sz) :
    (UInt32.ofNat sz.1).toNat = sz.1 ∧ (UInt32.ofNat sz.2).toNat = sz.2 := by
  simp only [Size.next] at hs
  split at hs
  · cases hs
  · cases hs
    simp only [Terminal.Vt.clampDim]
    constructor <;>
      exact
        UInt32.toNat_ofNat_of_lt'
          (by
            simp only [UInt32.size]; omega)

/-- The resize of the pty at a size the size rule gives asks the pty that size. -/
theorem Size.resized {Plan : Type} {size : Nat × Nat} {next : Option (Nat × Nat)}
    (h : next = none ∨ ∃ cols rows : UInt32, Size.next size cols rows = next) :
    (next.toList.map fun size : Nat × Nat =>
            (Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2) : Effect Plan)).filterMap
        Effect.ptySize =
      next.toList := by
  cases next with
  | none => rfl
  | some sz =>
    rcases h with h | ⟨cols, rows, h⟩
    · cases h
    · obtain ⟨e1, e2⟩ := Size.next_clamped h
      simp [Effect.ptySize, e1, e2]

/-- An attach of a connection not yet attached attaches its record, at a size the size rule
gives or at none. -/
theorem Size.ask_attach {modes : Terminal.Vt.Modes} {roster : List Peer} {c : Peer} {fresh : Bool}
    {size : Nat × Nat} {mode : Mode} {w h' : UInt32} {next : Option (Nat × Nat)} {c' : Peer}
    {fresh' : Bool} (un : c.attached = false)
    (h : Size.ask modes roster c fresh size (.attach mode w h') = some (next, c', fresh')) :
    (next = none ∨ ∃ cols rows : UInt32, Size.next size cols rows = next) ∧ c'.attached = true := by
  simp only [Size.ask, un, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hn, rfl, -⟩ := h
  refine ⟨?_, rfl⟩
  subst hn
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

/-- Effects whose pty resizes and repaints are some resizes, then one repaint `r`, are effects
before that repaint that repaint nothing and resize as those resizes do, the repaint, then effects
that neither resize nor repaint. -/
theorem Effect.split_repaint {Plan : Type} {r : Effect Plan} (hr : r.replays = true) :
    ∀ {effs sizes : List (Effect Plan)},
      sizes.all (!·.replays) = true →
        effs.filter (fun e => e.resizes || e.replays) = sizes ++ [r] →
        ∃ pty after,
          effs = pty ++ r :: after ∧
            pty.all (!·.replays) = true ∧
            pty.filter (·.resizes) = sizes ∧ after.all (fun e => !e.resizes && !e.replays) = true
  | [], sizes, _, h => by
    have := congrArg List.length h
    simp at this
  | e :: rest, sizes, quiet, h => by
    by_cases he : e.replays = true
    · have kept : (e.resizes || e.replays) = true := by simp [he]
      rw [List.filter_cons_of_pos (p := fun e : Effect Plan => e.resizes || e.replays) kept] at h
      cases sizes with
      | nil =>
        obtain ⟨rfl, none⟩ := List.cons.inj h
        refine ⟨[], rest, rfl, rfl, rfl, ?_⟩
        rw [List.all_eq_true]
        intro x mem
        have out : x ∉ rest.filter (fun e => e.resizes || e.replays) := by simp [none]
        simpa [List.mem_filter, mem] using out
      | cons x more =>
        obtain ⟨rfl, -⟩ := List.cons.inj h
        simp [he] at quiet
    · by_cases hs : e.resizes = true
      · have kept : (e.resizes || e.replays) = true := by simp [hs]
        rw [List.filter_cons_of_pos (p := fun e : Effect Plan => e.resizes || e.replays) kept] at h
        cases sizes with
        | nil =>
          obtain ⟨rfl, -⟩ := List.cons.inj h
          exact absurd hr he
        | cons x more =>
          obtain ⟨rfl, tail⟩ := List.cons.inj h
          simp only [List.all_cons, Bool.and_eq_true] at quiet
          obtain ⟨pty, after, split, pq, ps, quiet'⟩ := Effect.split_repaint hr quiet.2 tail
          refine
            ⟨e :: pty, after, by
              rw [split]; rfl, ?_, ?_, quiet'⟩
          · simp [he, pq]
          · rw [List.filter_cons_of_pos hs, ps]
      · have dropped : ¬(e.resizes || e.replays) = true := by simp [he, hs]
        rw [List.filter_cons_of_neg (p := fun e : Effect Plan => e.resizes || e.replays)
            dropped] at h
        obtain ⟨pty, after, split, pq, ps, quiet'⟩ := Effect.split_repaint hr quiet h
        refine
          ⟨e :: pty, after, by
            rw [split]; rfl, ?_, ?_, quiet'⟩
        · simp [he, pq]
        · rw [List.filter_cons_of_neg hs, ps]

/-- The sizes effects ask the pty are those their pty resizes ask. -/
theorem Effect.ptySize_filter {Plan : Type} (effs : List (Effect Plan)) :
    effs.filterMap Effect.ptySize = (effs.filter (·.resizes)).filterMap Effect.ptySize := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    cases e
    case resizePty cols rows => exact congrArg (_ :: ·) ih
    all_goals exact ih

/-- Effects whose writes to the program's terminal lead them, and which are only those writes
and output frames, are those writes, then those frames. -/
theorem Effect.leads_split {Plan : Type} :
    ∀ {effs : List (Effect Plan)},
      Effect.ptyLeads effs = true →
        effs.all (fun e => e.pty?.isSome || e.isOutput) = true →
        effs = effs.filter (·.pty?.isSome) ++ effs.filter Effect.isOutput
  | [], _, _ => rfl
  | e :: rest, leads, only => by
    cases hw : e.pty? with
    | some
      bytes =>
      have out : e.isOutput = false := by cases e <;> simp_all [Effect.pty?, Effect.isOutput]
      have leads' : Effect.ptyLeads rest = true := by
        simpa [Effect.ptyLeads, List.dropWhile_cons, hw] using leads
      have only' : rest.all (fun e => e.pty?.isSome || e.isOutput) = true := by
        simp only [List.all_cons, Bool.and_eq_true] at only
        exact only.2
      conv =>
        lhs; rw [Effect.leads_split leads' only']
      simp [hw, out]
    | none =>
      have quiet : (e :: rest).all (·.pty?.isNone) = true := by
        have : Effect.ptyLeads (e :: rest) = ((e :: rest).all (·.pty?.isNone)) := by
          simp [Effect.ptyLeads, hw]
        rw [← this]
        exact leads
      have outputs : ∀ x ∈ e :: rest, x.isOutput = true := by
        intro x mem
        have a := List.all_eq_true.mp only x mem
        have b := List.all_eq_true.mp quiet x mem
        cases hx : x.pty? <;> simp_all
      have none' : (e :: rest).filter (·.pty?.isSome) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x mem
        have b := List.all_eq_true.mp quiet x mem
        simpa using b
      rw [none', List.filter_eq_self.mpr outputs]
      rfl

namespace ClientsSeeScreen

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Peer} {roster : S → List Peer} {screen : S → V}
  {scanner : S → Terminal.Mediation.Scan} {modes : V → Terminal.Vt.Modes} {cols rows : V → Nat}
  {resize : V → Nat → Nat → V}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}
  {finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan} {start : V → Plan}
  {screenText historyText : V → List UInt8}

/-- **An attach repaints, as `clients_see_screen` gives**: at every state the machine reaches before
its session ended, an attach from a connection not yet attached streams it the repaint of the
screen as the attach leaves it, and only the pty's resizes and writes to the program's terminal come
first. -/
theorem attach_repaint {vfeed : V → List UInt8 → V}
    (screened : ScreenIsOutput boot load step screen scanner vfeed resize mediate)
    (h :
      ClientsSeeScreen boot load step client? roster screen scanner modes cols rows resize mediate
        finish start screenText historyText)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) {id : Nat} {c : Peer} {mode : Mode} {w h' : UInt32}
    (hc : client? s id = some c) (fresh : c.attached = false) :
    ∃ pty after,
      (step s (.msg id (.attach mode w h'))).2 =
          pty ++
            Effect.replay id (start (screen (step s (.msg id (.attach mode w h'))).1)) :: after ∧
        ∀ eff ∈ pty, eff.pty?.isSome = true ∨ ∃ cols rows, eff = .resizePty cols rows := by
  obtain ⟨owed, leads, -, -, -, -⟩ :=
    h o pre s reached (.msg id (.attach mode w h')) id (.attach mode w h') []
  have first : Repaint.first (client? s id) (.attach mode w h') = true := by
    simp [Repaint.first, hc, fresh]
  have led := leads first
  cases hask :
    Size.ask (modes (screen s)) (roster s) c false (cols (screen s), rows (screen s))
      (.attach mode w h') with
  | none => simp [Size.ask, fresh] at hask
  | some a =>
    obtain ⟨next, c', fresh'⟩ := a
    obtain ⟨asked, attached⟩ := Size.ask_attach fresh hask
    have attaches : (!c.attached && c'.attached) = true := by simp [fresh, attached]
    have shown :
      (step s (.msg id (.attach mode w h'))).2.filter (fun e => e.resizes || e.replays) =
        next.toList.map
            (fun size : Nat × Nat =>
              Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)) ++
          [Effect.replay id
              (start (next.elim (screen s) fun size => resize (screen s) size.1 size.2))] := by
      rw [owed, unended, Bool.cond_true]
      simp only [Repaint.owed, hc, Repaint.msgs, hask, attaches, ↓reduceIte, List.append_nil]
    obtain ⟨pty, after, split, pq, ps, quiet⟩ :=
      Effect.split_repaint (r :=
        Effect.replay id (start (next.elim (screen s) fun size => resize (screen s) size.1 size.2)))
        rfl (by simp [Effect.replays]) shown
    have sizes :
      (step s (.msg id (.attach mode w h'))).2.filterMap Effect.ptySize = next.toList := by
      have none_after : after.filter (·.resizes) = [] :=
        List.filter_eq_nil_iff.mpr fun e mem => by
          have := List.all_eq_true.mp quiet e mem
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          simp [this.1]
      rw [Effect.ptySize_filter, split, List.filter_append,
        List.filter_cons_of_neg (by simp [Effect.resizes]), none_after, List.append_nil, ps]
      exact Size.resized asked
    have after_screen :
      screen (step s (.msg id (.attach mode w h'))).1 =
        next.elim (screen s) fun size => resize (screen s) size.1 size.2 := by
      have e :=
        congrArg Prod.fst (ScreenIsOutput.at_state screened reached (.msg id (.attach mode w h')))
      simp only [Mediated.after, sizes] at e
      rw [e]
      cases next <;> rfl
    refine
      ⟨pty, after, by
        rw [after_screen]; exact split, ?_⟩
    intro eff mem
    have taken : (step s (.msg id (.attach mode w h'))).2.takeWhile (!·.replays) = pty := by
      rw [split, List.takeWhile_append_of_pos fun x hx => List.all_eq_true.mp pq x hx]
      simp [Effect.replays]
    simp only [Repaint.leads, taken] at led
    cases hs : eff.resizes
    · left
      have kept : eff ∈ pty.dropWhile (·.resizes) := by
        rw [← List.takeWhile_append_dropWhile (p := (·.resizes)) (l := pty), List.mem_append] at mem
        refine mem.resolve_left fun m => ?_
        have := List.all_eq_true.mp List.all_takeWhile eff m
        simp [hs] at this
      have := List.all_eq_true.mp led eff kept
      cases eff <;> simp_all [Effect.pty?]
    · right
      cases eff <;> simp_all [Effect.resizes]

/-- **Output is delivered, the headline `clients_see_screen` replaced, which
`step_ptyOut_delivered` proves of the session's machine**: at every state the machine reaches
before its session ended, a chunk of output feeds the screen exactly that chunk, writes the program
the answers its queries ask, then sends every attached connection, in roster order, the same
frames, whose payloads are the bytes the mediation releases, each nonempty and at most 64 KiB, with
no cut between two within a UTF-8 character or an OSC that fits one (`Output.Frames`), but every
one that attached while the scanner passed a string (`Peer.joined`) the same frames of the bytes
the mediation releases from the scanner outside the string (`Output.outside`), and asks nothing
else. -/
theorem output_delivered {vfeed : V → List UInt8 → V} {size : S → Nat × Nat}
    (screened : ScreenIsOutput boot load step screen scanner vfeed resize mediate)
    (hears : HearsExactly boot load step client? roster screen scanner modes size mediate)
    (h :
      ClientsSeeScreen boot load step client? roster screen scanner modes cols rows resize mediate
        finish start screenText historyText)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (chunk : List UInt8) :
    screen (step s (.ptyOut chunk)).1 = vfeed (screen s) chunk ∧
      ∃ (answers : List (Effect Plan)) (frames joined : List (List UInt8)),
        (step s (.ptyOut chunk)).2 =
            answers ++
              ((roster s).filter (·.attached)).flatMap
                (fun c =>
                  (if c.joined then joined else frames).map fun frame =>
                    Effect.send c.id (.output frame)) ∧
          answers.all (·.pty?.isSome) = true ∧
          (answers.filterMap Effect.pty?).flatten = (mediate (screen s) (scanner s) chunk).replies ∧
          Output.Frames (mediate (screen s) (scanner s) chunk).visible frames ∧
          Output.Frames (mediate (screen s) (Output.outside (scanner s)) chunk).visible joined := by
  refine ⟨congrArg Prod.fst (ScreenIsOutput.at_state screened reached (.ptyOut chunk)), ?_⟩
  obtain ⟨-, -, only, sent, -, -⟩ := h o pre s reached (.ptyOut chunk) 0 .info chunk
  obtain ⟨frames, joined, delivered, whole, outside⟩ := sent _ _ rfl rfl
  have writes := HearsExactly.at_unended hears reached unended (.ptyOut chunk)
  have leads : Effect.ptyLeads (step s (.ptyOut chunk)).2 = true := by
    have k := (hears o pre (.ptyOut chunk) 0 chunk []).2
    rw [reached] at k
    simp only [Option.all_some, Bool.and_eq_true] at k
    exact k.1.1.1
  refine
    ⟨(step s (.ptyOut chunk)).2.filter (·.pty?.isSome), frames, joined, ?_, ?_, ?_, whole, outside⟩
  · conv =>
      lhs; rw [Effect.leads_split leads only]
    rw [delivered]
  · exact List.all_eq_true.mpr fun x hx => (List.mem_filter.mp hx).2
  · rw [Effect.filterMap_pty_filter, writes]
    simp only [Hears.owed]
    split
    · rename_i none
      simpa using (List.isEmpty_iff.mp none).symm
    · simp

end ClientsSeeScreen

/-! ## What the session bounds

A read answers its connection once at most and resizes the pty once at most when it leaves its
connection unattached, and a session ticked when it asks asks for no other tick, at every state a
machine that keeps the session's bounds reaches; and a poll that waits `Poll.timeoutOf` of its
deadlines wakes on its own only once the earliest is due. -/

namespace Bounds

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {roster : S → List Peer} {fields : S → List (String × String)} {nextTick : S → Option Nat}

/-- **A message answers its connection once at most**, as the session's bounds state it, which
`step_msg_one_reply` proves of the session's machine: at every state the machine reaches, a
message's effects hold no frame of a rendered reply, or one reply, its rendered frames in one run
that `done` to its connection ends, and no other; and they resize the pty once at most. -/
theorem one_reply (h : Bounds boot load step roster fields nextTick) {o : Origin V}
    {evs : List Event} {s : S} (reached : reach boot load step o evs = some s) (id : Nat)
    (m : Wire.Msg) :
    ((step s (.msg id m)).2.all (!·.rendered) ∨
        ∃ pre frames post,
          (step s (.msg id m)).2 = pre ++ frames ++ Effect.send id .done :: post ∧
            frames.all (·.rendered) ∧ (pre ++ post).all (!·.rendered)) ∧
      ((step s (.msg id m)).2.filter (·.resizes)).length ≤ 1 := (h o evs s reached).2.2.2.1 id m

/-- **Ticks settle**, as the session's bounds state it, which `ticks_settle` proves of the
session's machine: at every state the machine reaches, a session that a tick leaves asking for
one at `t₁` asks for none once ticked then. -/
theorem settles (h : Bounds boot load step roster fields nextTick) {o : Origin V} {evs : List Event}
    {s : S} (reached : reach boot load step o evs = some s) (now t₁ : Nat)
    (h₁ : nextTick (trace step s [.tick now]).1 = some t₁) :
    nextTick (trace step s [.tick now, .tick t₁]).1 = none := (h o evs s reached).2.2.2.2 now t₁ h₁

end Bounds

/-- **A daemon's poll wakes on its own only once its earliest deadline is due**: a poll that
waits `Poll.timeoutOf` of its deadlines, as `bounded` states the daemon's does, each at most
`Int32`'s largest from `now`, and that sleeps as poll's standard reads the timeout
(`Poll.Sleeps`), wakes on its own only after the earliest of them, and never when it holds
none. -/
theorem poll_wakes {pollTimeout : Nat → List Nat → Int32}
    (timeout : ∀ now deadlines, pollTimeout now deadlines = Poll.timeoutOf now deadlines)
    (quiet : Int32 → Nat → Prop) (sleeps : Poll.Sleeps quiet) (now : Nat) (deadlines : List Nat)
    (fit : ∀ d ∈ deadlines, d - now ≤ 2147483647) (ms : Nat)
    (woke : quiet (pollTimeout now deadlines) ms) :
    ∃ due, deadlines.min? = some due ∧ due - now ≤ ms := by
  have waited := sleeps _ _ woke
  rw [timeout, Poll.timeoutOf] at waited
  cases h : deadlines.min? with
  | none =>
    simp only [h, Option.map_none, Option.getD_none] at waited
    exact absurd waited.1 (by decide)
  | some due =>
    have near : due - now ≤ 2147483647 := fit due (List.min?_mem h)
    have small : due - now < 2 ^ 31 := by omega
    rw [h] at waited
    simp only [Option.map_some, Option.getD_some, Nat.min_eq_left near,
      Int32.toInt_ofNat_of_lt small] at waited
    exact ⟨due, rfl, by omega⟩

/-! ## What every format reads back

The terminals a session can hold depend on its decoder's door only through the `ofDecoded` rung,
and a machine whose formats read back admits at its door every terminal its checkpoint reader
returns, so the terminals a session can hold when the door admits what the reader returns
(`Checkpoint.Decoded`) are among those it can hold under the door itself. The headlines
`formats_round_trip` took the place of are derived from it below, at every state the machine
reaches. -/

/-- **The terminals a session can hold grow with its door**: a terminal a session can hold when
its decoder's door admits `p` is one it can hold under `q`, when every state `p` admits is one it
can hold under `q`, since only the `ofDecoded` rung reads the door. -/
theorem live_mono {V : Type} {init : Nat → Nat → V} {feed : V → List UInt8 → V}
    {resize : V → Nat → Nat → V} {quiesce : V → V} {p q : V → Prop}
    (admitted : ∀ v, p v → Terminal.Vt.Live init feed resize quiesce q v) {v : V}
    (h : Terminal.Vt.Live init feed resize quiesce p v) :
    Terminal.Vt.Live init feed resize quiesce q v := by
  induction h with
  | init cols rows => exact .init cols rows
  | feed _ bytes ih => exact .feed ih bytes
  | resize _ cols rows ih => exact .resize ih cols rows
  | quiesce _ ih => exact .quiesce ih
  | ofDecoded h => exact admitted _ h

namespace FormatsRoundTrip

variable {V S W Plan : Type} {codec : Wire.Codec}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {peers : S → List Peer} {infoFields : S → List (String × String)}
  {handoffSave : S → W → Option (List UInt8)} {screen : S → V} {store : Checkpoint.Store V}
  {init : Nat → Nat → V} {vtFeed : V → List UInt8 → V} {resize : V → Nat → Nat → V}
  {quiesce fit : V → V} {decodable : V → Prop} {shaped : V → Fin 7 → V} {plain : V → Bool → V}
  {stashed : V → Option Terminal.Vt.Ref.Saved} {pushes takes erases : V → Nat}
  {afterSave : List UInt8 → Option (List UInt8)}

/-- **Every checkpoint that loads holds a terminal the door admits**, as the formats' round trip
states it, which `loadBytes_decodable` proves of the checkpoint codec. -/
theorem decodable_of_loaded
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {b : ByteArray} {c : Checkpoint.Ckpt V} (loaded : store.load b = some c) : decodable c.vt :=
  (h.2.2.2.2.2.2.2.2.2.1 b c loaded).1

/-- **A terminal a session can hold when the door admits what the store loads is one it can
hold under the door itself**, of a machine whose formats read back. -/
theorem live_of_decoded
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {v : V} (live : Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded store.load) v) :
    Terminal.Vt.Live init vtFeed resize quiesce decodable v :=
  live_mono (fun _ ⟨_, _, loaded, same⟩ => .ofDecoded (same ▸ h.decodable_of_loaded loaded)) live

/-- **A daemon's `info` answer lists the wire's protocol**, at every state a machine whose formats
read back reaches, which `Session.infoFields_wire` proves of every state of the session's
machine. -/
theorem infoFields_wire
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) :
    ("wire", toString Wire.protocol) ∈ infoFields s := (h.2.2.2.2.2.1 o pre s reached).1

/-- **A handoff names its format**, at every state a machine whose formats read back reaches:
this version reads the format it writes, a handoff it saves begins with that format's header,
and one of a format it does not read loads as nothing. -/
theorem handoff_versioned
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (w : W) (v : Nat) (rest : List UInt8) :
    Handoff.version ∈ Handoff.formats ∧
      (handoffSave s w).all (Handoff.headed Handoff.version) = true ∧
      (v ∉ Handoff.formats → v < 256 → load (Handoff.header v ++ rest) = none) :=
  ⟨by decide, ((h.2.2.2.2.2.1 o pre s reached).2 w).1, h.2.2.2.2.2.2.1 v rest⟩

/-- **A handoff loads the terminal of the checkpoint record it begins with**, of a machine whose
formats read back: a handoff of a format this version reads, its header then the record's count
(`Handoff.count`) and the record, loads a state whose screen is the terminal the store reads of
the record. -/
theorem handoff_screen
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {v : Nat} (read : v ∈ Handoff.formats) {b rest : List UInt8} {r : S × W}
    (loaded : load (Handoff.header v ++ Handoff.count b.length ++ b ++ rest) = some r) :
    (store.load ⟨b.toArray⟩).map (·.vt) = some (screen r.1) :=
  h.2.2.2.2.2.2.2.1 v b rest r read loaded

/-- **A checkpoint of a terminal the store keeps whose fit is one a session can hold reads back
as that fit with its parser state forgotten**, where the door admits what the store
loads, of a machine whose formats read back. -/
theorem loadBytes_saveBytes_fit
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    (c : Checkpoint.Ckpt V) (within : store.within c.vt = true)
    (live :
      Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded store.load) (fit c.vt)) :
    store.load (store.save c) = some { c with vt := quiesce (fit c.vt) } :=
  (h.2.2.2.2.2.2.2.2.1 c).1 within (h.live_of_decoded live)

/-- **A checkpoint that loads saves and loads again exactly**, of a machine whose formats read
back. -/
theorem loadBytes_resave
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {b : ByteArray} {c : Checkpoint.Ckpt V} (loaded : store.load b = some c) :
    store.load (store.save c) = some c := (h.2.2.2.2.2.2.2.2.2.1 b c loaded).2

/-- **A record an older linger wrote reads as it meant then**, of a machine whose formats read
back: of a checkpoint whose terminal counts no changes, a record of format 3 to 11, its format's
header then the layout of today's record of the checkpoint past its counts, loads as today's
record of the checkpoint does, with its labels as they meant then (`Checkpoint.labelsOf`). -/
theorem older_record
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {v : Nat} (older : v ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11]) (c : Checkpoint.Ckpt V)
    (unpushed : pushes c.vt = 0) (untaken : takes c.vt = 0) (unerased : erases c.vt = 0)
    (old : ByteArray)
    (format : old.data.toList = Checkpoint.header v ++ (store.save c).data.toList.drop 8) :
    store.load old =
      (store.load (store.save c)).map fun d =>
        { d with fields := Checkpoint.labelsOf v d.fields } :=
  h.2.2.2.2.2.2.2.2.2.2.1 v c old older unpushed untaken unerased format

/-- **A record an older linger wrote of a checkpoint the store keeps, whose fit is one a session
can hold and whose terminal counts no changes, reads as that fit with its parser state forgotten
and its labels as they meant then**, where the door admits what the store loads, of a machine
whose formats read back. -/
theorem older_record_fit
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {v : Nat} (older : v ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11]) (c : Checkpoint.Ckpt V)
    (unpushed : pushes c.vt = 0) (untaken : takes c.vt = 0) (unerased : erases c.vt = 0)
    (within : store.within c.vt = true)
    (live : Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded store.load) (fit c.vt))
    (old : ByteArray)
    (format : old.data.toList = Checkpoint.header v ++ (store.save c).data.toList.drop 8) :
    store.load old =
      some
        { c with
          vt := quiesce (fit c.vt), fields := Checkpoint.labelsOf v c.fields } := by
  rw [h.older_record older c unpushed untaken unerased old format,
    h.loadBytes_saveBytes_fit c within live]
  rfl

/-- **A record an older linger wrote counts no changes**, of a machine whose formats read back:
every checkpoint of an older format that loads holds a terminal that counts no pushes, takes or
erases. -/
theorem older_uncounted
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave)
    {v : Nat} (known : v ∈ Checkpoint.formats) (older : v < Checkpoint.version) (rest : List UInt8)
    {c : Checkpoint.Ckpt V} (loaded : store.load ⟨(Checkpoint.header v ++ rest).toArray⟩ = some c) :
    pushes c.vt = 0 ∧ takes c.vt = 0 ∧ erases c.vt = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v known older rest c loaded

/-- **`record_reads_back`, which `formats_round_trip` states**: of a machine whose formats read
back, a name's end record decodes back as the record it wrote. -/
theorem record_reads_back
    (h :
      FormatsRoundTrip codec boot load step peers infoFields handoffSave screen store init vtFeed
        resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave) :
    Record.ReadsBack store.writeRecord afterSave := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end FormatsRoundTrip

end Linger.Session

namespace Linger.Session.Buf

/-- The pty-input queue's history: the input it `accepted`, the bytes it handed the kernel
(`written`), and the queue, as capped offers and flushes move it. A flush hands the kernel the
first `n` bytes of what the queue holds (`pending`), then drops them. -/
inductive InputLife {B : Type} (empty : B) (offer : Nat → B → ByteArray → B × Bool)
    (advance : B → Nat → B) (pending : B → ByteArray) (cap : Nat) :
    ByteArray → ByteArray → B → Prop where
  /-- The queue every session starts with: nothing accepted, nothing written. -/
  | empty : InputLife empty offer advance pending cap .empty .empty empty
  /-- An offer: its frame joins the accepted input unless the queue refused it. -/
  |
  offer (accepted written : ByteArray) (b : B) (more : ByteArray) :
    InputLife empty offer advance pending cap accepted written b →
      InputLife empty offer advance pending cap
        (if (offer cap b more).2 then accepted else accepted ++ more) written (offer cap b more).1
  /-- A flush of `n` bytes. -/
  |
  advance (accepted written : ByteArray) (b : B) (n : Nat) :
    InputLife empty offer advance pending cap accepted written b →
      InputLife empty offer advance pending cap accepted (written ++ (pending b).extract 0 n)
        (advance b n)

variable {B : Type} {empty : B} {offer enqueue : Nat → B → ByteArray → B × Bool}
  {advance : B → Nat → B} {pending : B → ByteArray} {cap : Nat}

/-- One more offer moves the queue's history as `run` moves it at an offer. -/
theorem run_offer (ops : List Op) (frame : ByteArray) :
    run empty offer advance pending cap (ops ++ [.offer frame]) =
      ((offer cap (run empty offer advance pending cap ops).1 frame).1,
        bif (offer cap (run empty offer advance pending cap ops).1 frame).2 then
          (run empty offer advance pending cap ops).2.1
        else (run empty offer advance pending cap ops).2.1 ++ frame,
        (run empty offer advance pending cap ops).2.2) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- …and at a flush. -/
theorem run_flush (ops : List Op) (n : Nat) :
    run empty offer advance pending cap (ops ++ [.flush n]) =
      (advance (run empty offer advance pending cap ops).1 n,
        (run empty offer advance pending cap ops).2.1,
        (run empty offer advance pending cap ops).2.2 ++
          (pending (run empty offer advance pending cap ops).1).extract 0 n) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One more offer moves a kept output queue as `kept` moves it at an offer. -/
theorem kept_offer (ops : List Op) (frame : ByteArray) :
    kept empty enqueue advance cap (ops ++ [.offer frame]) =
      (kept empty enqueue advance cap ops).bind fun b =>
        bif (enqueue cap b frame).2 then none else some (enqueue cap b frame).1 := by
  simp only [kept, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- …and at a flush. -/
theorem kept_flush (ops : List Op) (n : Nat) :
    kept empty enqueue advance cap (ops ++ [.flush n]) =
      (kept empty enqueue advance cap ops).bind fun b => some (advance b n) := by
  simp only [kept, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The run of any operations is a history of the queue. -/
theorem run_life (ops : List Op) :
    InputLife empty offer advance pending cap (run empty offer advance pending cap ops).2.1
      (run empty offer advance pending cap ops).2.2
      (run empty offer advance pending cap ops).1 := by
  induction ops using snoc_induction with
  | nil => exact .empty
  | snoc ops op ih =>
    cases op with
    | offer frame =>
      have life := InputLife.offer _ _ _ frame ih
      simp only [run_offer, Bool.cond_eq_ite]
      exact life
    | flush n =>
      simp only [run_flush]
      exact InputLife.advance _ _ _ n ih

/-- Every history of the queue is the run of some operations. -/
theorem InputLife.runs {accepted written : ByteArray} {b : B}
    (life : InputLife empty offer advance pending cap accepted written b) :
    ∃ ops, run empty offer advance pending cap ops = (b, accepted, written) := by
  induction life with
  | empty => exact ⟨[], rfl⟩
  | offer accepted written b more _ ih =>
    obtain ⟨ops, hops⟩ := ih
    exact ⟨ops ++ [.offer more], by simp only [run_offer, hops, Bool.cond_eq_ite]⟩
  | advance accepted written b n _ ih =>
    obtain ⟨ops, hops⟩ := ih
    exact ⟨ops ++ [.flush n], by simp only [run_flush, hops]⟩

/-- Every state the queue reaches is the queue some operations run to. -/
theorem InputReach.runs {b : B} (reached : InputReach empty offer advance cap b) :
    ∃ ops, (run empty offer advance pending cap ops).1 = b := by
  induction reached with
  | empty => exact ⟨[], rfl⟩
  | offer b more _ ih =>
    obtain ⟨ops, hops⟩ := ih
    exact ⟨ops ++ [.offer more], by simp only [run_offer, hops]⟩
  | advance b n _ ih =>
    obtain ⟨ops, hops⟩ := ih
    exact ⟨ops ++ [.flush n], by simp only [run_flush, hops]⟩

/-- The queue any operations run to is one the queue reaches. -/
theorem run_reach (ops : List Op) :
    InputReach empty offer advance cap (run empty offer advance pending cap ops).1 := by
  induction ops using snoc_induction with
  | nil => exact .empty
  | snoc ops op ih =>
    cases op with
    | offer frame =>
      simp only [run_offer]
      exact .offer _ frame ih
    | flush n =>
      simp only [run_flush]
      exact .advance _ n ih

/-- Every output queue the daemon keeps is one its appends that cut nobody and its flushes reach. -/
theorem kept_reach (ops : List Op) :
    ∀ b, kept empty enqueue advance cap ops = some b → OutputReach empty enqueue advance cap b := by
  induction ops using snoc_induction with
  | nil =>
    intro b kept
    cases kept
    exact .empty
  | snoc ops op ih =>
    intro b hb
    cases op with
    | offer frame =>
      rw [kept_offer] at hb
      cases hk : kept empty enqueue advance cap ops with
      | none =>
        rw [hk] at hb
        cases hb
      | some q =>
        rw [hk] at hb
        cases cut : (enqueue cap q frame).2
        · simp [cut] at hb
          subst hb
          exact .enqueue q frame (ih q hk) cut
        · simp [cut] at hb
    | flush n =>
      rw [kept_flush] at hb
      cases hk : kept empty enqueue advance cap ops with
      | none =>
        rw [hk] at hb
        cases hb
      | some q =>
        rw [hk] at hb
        cases hb
        exact .advance q n (ih q hk)

/-- **`input_exact`, which `queue_exact` replaced**: of any queue that meets `QueueExact` for a
program that reads as the kernel delivers, every history hands the kernel bytes that, followed by
those the queue holds, are the input it accepted, as the program reads them too, and the queue
refuses a frame exactly when holding it would pass the cap. -/
theorem QueueExact.input_exact {Q : Queue} {reads : Pty.Mode → ByteArray → ByteArray}
    (h : QueueExact Q reads) (delivers : Pty.Delivers reads) {accepted written : ByteArray}
    {b : Q.B} (life : InputLife Q.empty Q.offer Q.advance Q.pending cap accepted written b) :
    written ++ Q.pending b = accepted ∧
      reads .raw written ++ Q.pending b = accepted ∧
      ∀ more, (Q.offer cap b more).2 = true ↔ cap < Q.owed b + more.size := by
  obtain ⟨ops, hops⟩ := life.runs
  have k := h cap ops
  rw [hops] at k
  have exact : reads .raw written ++ Q.pending b = accepted := (k .empty).1
  refine ⟨?_, exact, fun more => (k more).2.1⟩
  rwa [delivers written] at exact

/-- **`reachableIn_bound`, which `queue_exact` replaced**: of any queue that meets `QueueExact`,
every state its capped offers and flushes reach owes at most the cap. -/
theorem QueueExact.reachable_bound {Q : Queue} {reads : Pty.Mode → ByteArray → ByteArray}
    (h : QueueExact Q reads) {b : Q.B} (reached : InputReach Q.empty Q.offer Q.advance cap b) :
    Q.owed b ≤ cap := by
  obtain ⟨ops, hops⟩ := reached.runs (pending := Q.pending)
  have bound := (h cap ops .empty).2.2.2.1
  rwa [hops] at bound

end Linger.Session.Buf
