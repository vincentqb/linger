module

public import Linger.Session.CoreSpec

/-! # What `Challenge.lean`'s headlines over origins say of any machine

A headline over origins (`Linger.Session.reach`) states what every state a daemon runs does. Each
is written here once more as a proposition over any machine, how it boots, how it loads a
handoff and its transition, observed as the headline observes it, and the headlines it took the
place of are derived from it at every state that machine reaches: a machine that meets the
headline meets each of them at every state a daemon runs, so moving them out of `Challenge.lean`
drops no claim the runtime rests on. These statements read no implementation. -/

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
theorem Ending.effects_of {Plan : Type} (ev : Event) (roster : List Client)
    (flush : List (Effect Plan)) {e : Ending} {keep : Bool}
    (ends : ev.ends (seenBy roster) = some (e, keep)) :
    Ending.effects ev roster flush =
      (ev.stopsAt ++ flush ++
          (roster.filter fun c => c.attached || c.waiting).flatMap
            (fun c => e.told.map (Effect.send c.id)) ++
          roster.map (fun c => Effect.close c.id)) ++
        [.record e.record, if keep then .checkpoint else .dropCheckpoint, .exit] := by
  simp only [Ending.effects, ends]

/-- Before an ending's last three effects come only its stop, its final screen, output frames,
messages and closes: no end record, save, delete or exit; and its final screen only at the
program's own end. -/
theorem Ending.front_quiet {Plan : Type} (ev : Event) (roster : List Client)
    (flush : List (Effect Plan)) (outputs : flush.all Effect.isOutput = true) (e : Ending) :
    ∀
      eff ∈
        ev.stopsAt ++ flush ++
          (roster.filter fun c => c.attached || c.waiting).flatMap
            (fun c => e.told.map (Effect.send c.id)) ++
          roster.map (fun c => Effect.close c.id),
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

/-- The ending protocol that `Challenge.lean`'s `ending_protocol` states, of any machine: how it
boots, how it loads a handoff and its transition, observed through its connections and its
terminal. At every state the machine reaches, an event that ends the session asks for exactly
what `Ending.effects` lists, given the output it flushes, and leaves the terminal as it was; any
other event asks for no end record, final screen or exit, and, from a boot before any ending,
tells no connection how the session ended. -/
@[expose]
def EndingProtocol {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (roster : S → List Client) (terminal : S → T) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event),
    ((ev.ends true).isSome = true →
        (reach boot load step o pre).map (fun s => (step s ev).2) =
            (reach boot load step o pre).map
              (fun s => Ending.effects ev (roster s) ((step s ev).2.filter Effect.isOutput)) ∧
          (reach boot load step o (pre ++ [ev])).map terminal =
            (reach boot load step o pre).map terminal) ∧
      ((ev.ends true).isNone = true →
        (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.final)) = true ∧
          (o.isBoot = true →
            (∀ e ∈ pre, (e.ends true).isNone) →
            (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.tells)) = true))

namespace EndingProtocol

variable {V S W T Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {roster : S → List Client} {terminal : S → T}

/-- At a state the machine reaches, an event that ends the session asks for what `Ending.effects`
lists and leaves the terminal as it was. -/
theorem ending (h : EndingProtocol boot load step roster terminal) {o : Origin V} {pre : List Event}
    {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (ends : (ev.ends true).isSome = true) :
    (step s ev).2 = Ending.effects ev (roster s) ((step s ev).2.filter Effect.isOutput) ∧
      terminal (step s ev).1 = terminal s := by
  obtain ⟨effects, kept⟩ := (h o pre ev).1 ends
  rw [reached] at effects
  rw [reach_snoc, reached] at kept
  exact ⟨Option.some.inj effects, Option.some.inj kept⟩

/-- At a state the machine reaches, an event that does not end the session asks for no end
record, final screen or exit. -/
theorem unending (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (quiet : (ev.ends true).isNone = true) : (step s ev).2.all (!·.final) = true := by
  have untouched := ((h o pre ev).2 quiet).1
  rwa [reached] at untouched

/-- At the state a boot's trace reaches before any ending, an event that does not end the session
tells no connection how it ended. -/
theorem untold (h : EndingProtocol boot load step roster terminal) (vt : V)
    (fields metadata : List (String × String)) {pre : List Event}
    (before : ∀ e ∈ pre, (e.ends true).isNone) (ev : Event) (quiet : (ev.ends true).isNone = true) :
    (step (trace step (boot vt fields metadata) pre).1 ev).2.all (!·.tells) = true :=
  ((h (.boot vt fields metadata) pre ev).2 quiet).2 rfl before

/-- At a state the machine reaches, an event that does not end the session asks for none of an
ending's effects, through any audience: no end record, no final screen and no exit. -/
theorem unending_not_mem (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (quiet : (ev.ends true).isNone = true) :
    (∀ r, Effect.record r ∉ (step s ev).2) ∧
      Effect.finalScreen ∉ (step s ev).2 ∧ Effect.exit ∉ (step s ev).2 := by
  have all := List.all_eq_true.mp (h.unending reached ev quiet)
  exact
    ⟨fun r mem => by simpa [Effect.final] using all _ mem, fun mem => by
      simpa [Effect.final] using all _ mem, fun mem => by simpa [Effect.final] using all _ mem⟩

/-- **`step_ended_reports`, at every state the machine reaches**: an event asks the daemon to exit
exactly when it ends the session, and then its effects end with the end record, the save or the
delete as the ending says and the exit, after neither a save nor a delete and after how the
session ended, told to each connection attached or waiting; the terminal stays as it was. -/
theorem ended_reports (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event) :
    (Effect.exit ∈ (step s ev).2 ↔ (ev.ends (seenBy (roster s))).isSome) ∧
      ∀ e keep,
        ev.ends (seenBy (roster s)) = some (e, keep) →
          ∃ front,
            (step s ev).2 =
                front ++
                  [.record e.record, if keep then Effect.checkpoint else Effect.dropCheckpoint,
                    .exit] ∧
              Effect.checkpoint ∉ front ∧
              Effect.dropCheckpoint ∉ front ∧
              (∀ c ∈ roster s,
                c.attached = true ∨ c.waiting = true → e.told.map (Effect.send c.id) <:+: front) ∧
              terminal (step s ev).1 = terminal s := by
  cases ending? : (ev.ends true).isSome
  · have quiet : (ev.ends true).isNone = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using ending?
    have gone : (ev.ends (seenBy (roster s))).isSome = false := by
      rw [Event.ends_isSome ev _ true]
      exact ending?
    refine ⟨by simpa [gone] using (h.unending_not_mem reached ev quiet).2.2, fun e keep ends => ?_⟩
    rw [ends] at gone
    cases gone
  · obtain ⟨effects, kept⟩ := h.ending reached ev ending?
    have heard (e : Ending) (keep : Bool) (ends : ev.ends (seenBy (roster s)) = some (e, keep)) :
      ∃ front,
        (step s ev).2 =
            front ++
              [.record e.record, if keep then Effect.checkpoint else Effect.dropCheckpoint, .exit] ∧
          Effect.checkpoint ∉ front ∧
          Effect.dropCheckpoint ∉ front ∧
          (∀ c ∈ roster s,
            c.attached = true ∨ c.waiting = true → e.told.map (Effect.send c.id) <:+: front) ∧
          terminal (step s ev).1 = terminal s := by
      have outputs : ((step s ev).2.filter Effect.isOutput).all Effect.isOutput = true := by
        rw [List.all_eq_true]
        intro eff mem
        exact (List.mem_filter.mp mem).2
      refine ⟨_, effects.trans (Ending.effects_of ev (roster s) _ ends), ?_, ?_, ?_, kept⟩
      · exact fun mem => (Ending.front_quiet ev (roster s) _ outputs e _ mem).2.1 rfl
      · exact fun mem => (Ending.front_quiet ev (roster s) _ outputs e _ mem).2.2.1 rfl
      · intro c member listening
        have told : c ∈ (roster s).filter fun c => c.attached || c.waiting :=
          List.mem_filter.mpr ⟨member, by rcases listening with l | l <;> simp [l]⟩
        exact
          (infix_of_mem_flatMap (f := fun c => e.told.map (Effect.send c.id)) told).trans
            (List.infix_append _ _ _)
    obtain ⟨⟨e, keep⟩, ends⟩ :=
      Option.isSome_iff_exists.mp ((Event.ends_isSome ev (seenBy (roster s)) true).trans ending?)
    refine ⟨⟨fun _ => by simp [ends], fun _ => ?_⟩, heard⟩
    obtain ⟨front, shape, -⟩ := heard e keep ends
    rw [shape]
    simp

/-- **`step_record_iff`, at every state the machine reaches**: an event leaves an end record
exactly when it ends the session, and that record is its ending's. -/
theorem record_iff (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (r : Record) :
    Effect.record r ∈ (step s ev).2 ↔
      ∃ e keep, ev.ends (seenBy (roster s)) = some (e, keep) ∧ r = e.record := by
  cases ending? : (ev.ends true).isSome
  · have quiet : (ev.ends true).isNone = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using ending?
    have gone : ev.ends (seenBy (roster s)) = none := by
      rw [← Option.not_isSome_iff_eq_none, Event.ends_isSome ev _ true, ending?]
      simp
    simp only [gone, reduceCtorEq, false_and, exists_false, iff_false]
    exact (h.unending_not_mem reached ev quiet).1 r
  · obtain ⟨effects, -⟩ := h.ending reached ev ending?
    obtain ⟨⟨e, keep⟩, ends⟩ :=
      Option.isSome_iff_exists.mp ((Event.ends_isSome ev (seenBy (roster s)) true).trans ending?)
    have outputs : ((step s ev).2.filter Effect.isOutput).all Effect.isOutput = true := by
      rw [List.all_eq_true]
      intro eff mem
      exact (List.mem_filter.mp mem).2
    rw [effects, Ending.effects_of ev (roster s) _ ends]
    constructor
    · intro mem
      rcases List.mem_append.mp mem with front | last
      · exact absurd rfl ((Ending.front_quiet ev (roster s) _ outputs e _ front).1 r)
      · refine ⟨e, keep, ends, ?_⟩
        cases keep <;> simpa using last
    · rintro ⟨e', keep', ends', rfl⟩
      rw [ends] at ends'
      cases ends'
      simp

/-- **`step_final_screen`, at every state the machine reaches**: an event keeps the name's final
screen exactly when it is the program's own end, and that end's effects begin with the stop and
then the final screen. -/
theorem final_screen (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event) :
    (Effect.finalScreen ∈ (step s ev).2 ↔ ∃ o, ev = .childExited o) ∧
      ∀ o, ∃ rest, (step s (.childExited o)).2 = .stopProgram :: .finalScreen :: rest := by
  have own (o : Outcome) :
    ∃ rest, (step s (.childExited o)).2 = .stopProgram :: .finalScreen :: rest := by
    obtain ⟨effects, -⟩ := h.ending reached (.childExited o) rfl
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
    · obtain ⟨effects, -⟩ := h.ending reached ev ending?
      obtain ⟨⟨e, keep⟩, ends⟩ :=
        Option.isSome_iff_exists.mp ((Event.ends_isSome ev (seenBy (roster s)) true).trans ending?)
      have outputs : ((step s ev).2.filter Effect.isOutput).all Effect.isOutput = true := by
        rw [List.all_eq_true]
        intro eff mem
        exact (List.mem_filter.mp mem).2
      rw [effects, Ending.effects_of ev (roster s) _ ends] at mem
      rcases List.mem_append.mp mem with front | last
      · exact (Ending.front_quiet ev (roster s) _ outputs e _ front).2.2.2.2 rfl
      · cases keep <;> simp at last
  · subst own'
    obtain ⟨rest, effects⟩ := own o
    rw [effects]
    simp

/-- **`step_told_iff_recorded`, of any machine**: along a trace from boot whose events end
nothing, the next event tells a connection how the session ended exactly when that event ends
the session, the message is one its ending tells, the event leaves that ending's end record, and
the connection was attached or waiting for the end. -/
theorem told_iff_recorded (h : EndingProtocol boot load step roster terminal) (vt : V)
    (fields metadata : List (String × String)) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) (ev : Event) (id : Nat) (m : Wire.Msg)
    (tells : m.Tells) :
    Effect.send id m ∈ (step (trace step (boot vt fields metadata) evs).1 ev).2 ↔
      ∃ e,
        (ev.ends true).map (·.1) = some e ∧
          m ∈ e.told ∧
          Effect.record e.record ∈ (step (trace step (boot vt fields metadata) evs).1 ev).2 ∧
          ((roster (trace step (boot vt fields metadata) evs).1).any fun c =>
              c.id == id && (c.attached || c.waiting)) =
            true := by
  have reached := reach_boot boot load step vt fields metadata evs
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
          have := ((h (.boot vt fields metadata) evs ev).2 none').2 rfl quiet
          rwa [reached] at this)
    have gone : ev.ends true = none := by
      rw [← Option.not_isSome_iff_eq_none, ending?]
      simp
    simp only [gone, Option.map_none, reduceCtorEq, false_and, exists_false, iff_false]
    intro mem
    simpa [tellsM] using silent _ mem
  · obtain ⟨effects, -⟩ := h.ending reached ev ending?
    obtain ⟨⟨e, keep⟩, ends⟩ :=
      Option.isSome_iff_exists.mp ((Event.ends_isSome ev (seenBy (roster s)) true).trans ending?)
    have first : (ev.ends true).map (·.1) = some e := by
      have := congrArg (Option.map (·.1)) ends
      cases ev <;> simp_all [Event.ends]
    rw [effects, Ending.effects_of ev (roster s) _ ends]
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

/-- **`step_ending_order`, at every state the machine reaches**: an event that ends the session
asks first of all that the session's processes end, unless it is the stopped program's end. -/
theorem ending_order (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (e : Ending) (keep : Bool) (ends : ev.ends (seenBy (roster s)) = some (e, keep)) :
    (∃ o, ev = .stopped o) ∨ ∃ rest, (step s ev).2 = .stopProgram :: rest := by
  have ending? : (ev.ends true).isSome = true := by
    rw [← Event.ends_isSome ev (seenBy (roster s)) true, ends]
    rfl
  obtain ⟨effects, -⟩ := h.ending reached ev ending?
  rw [effects, Ending.effects_of ev (roster s) _ ends]
  cases ev with
  | childExited o => exact .inr ⟨_, rfl⟩
  | stopped o => exact .inl ⟨o, rfl⟩
  | signal n => exact .inr ⟨_, rfl⟩
  | _ => simp [Event.ends] at ends

/-- **`step_signal_saves`, at every state the machine reaches**: a stop signal stops the
program, tells each connection attached or waiting that the signal saved the session, and ends
with the record that says so, the save and the exit, never a delete; the terminal stays as it
was. -/
theorem signal_saves (h : EndingProtocol boot load step roster terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (n : UInt8) :
    ∃ front,
      (step s (.signal n)).2 = .stopProgram :: front ++ [.record (.saved n), .checkpoint, .exit] ∧
        Effect.dropCheckpoint ∉ front ∧
        (∀ c ∈ roster s,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved n) ∈ front) ∧
        terminal (step s (.signal n)).1 = terminal s := by
  obtain ⟨-, heard⟩ := h.ended_reports reached (.signal n)
  obtain ⟨front₀, shape, -, dropped, told, kept⟩ := heard (.saved n) true rfl
  rcases h.ending_order reached (.signal n) (.saved n) true rfl with ⟨o, stopped⟩ | ⟨rest, first⟩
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

end Linger.Session
