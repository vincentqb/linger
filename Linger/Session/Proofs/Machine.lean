module

public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec
public import Os.WorldSpec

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
other event asks for no end record, final screen or exit, and, before any ending, tells no
connection how the session ended. -/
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
          ((∀ e ∈ pre, (e.ends true).isNone) →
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
  ((h (.boot vt fields metadata) pre ev).2 quiet).2 before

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
          have := ((h (.boot vt fields metadata) evs ev).2 none').2 quiet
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
finds (`client?`) and its terminal, with its frame decoder `feed` and its stop sequence `ending`.
At every state the machine reaches, only an ending or a writer's kill asks the stop, and only a
tick, a connection's leaving and an ending a save, of which only an ending deletes the
checkpoint; a read heeds a kill (`Kill.heeded`), and one that opens with a kill leaves the
terminal as it was; a connection's close asks at most a save and the report that the program lost
focus (`Effect.closeOnly`), and leaves the terminal as it was. The stop's first signal is SIGHUP,
and the sequence ends every process of the program's group, when SIGKILL ends a process within
the grace (`Signal.Ends`) and a signal to the group reaches each of its members
(`Os.Signal.Group`). -/
@[expose]
def StopsExactly {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Client) (terminal : S → T)
    (feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg) (ending : List Stop.Send) :
    Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
    (gone : UInt32 → Nat → Nat → Bool),
    Signal.Ends gone →
      ∀ (member reaches : Nat → Nat → Bool),
        Os.Signal.Group member reaches →
          ∀ (program : Nat) (alive : List Nat),
            alive.all (member program) = true →
              (reach boot load step o pre).all
                    (fun s =>
                      !((step s ev).2.any Effect.stops) ||
                        ((ev.ends true).isSome || ev.kills feed (client? s))) =
                  true ∧
                (reach boot load step o pre).all
                    (fun s =>
                      (!((step s ev).2.any Effect.saves) ||
                          (ev.isTick || ev.leaves feed (client? s) || (ev.ends true).isSome)) &&
                        (!((step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
                  true ∧
                (reach boot load step o pre).all
                    (fun s =>
                      Kill.heeded feed (client? s id) id chunk (step s (.bytes id chunk)).2) =
                  true ∧
                (reach boot load step o (pre ++ [.bytes id chunk])).map terminal =
                  (reach boot load step o pre).map
                    (fun s =>
                      bif (client? s id).any (Kill.first feed · chunk) then terminal s
                      else terminal (step s (.bytes id chunk)).1) ∧
                (reach boot load step o pre).all
                    (fun s => (step s (.closed id)).2.all Effect.closeOnly) =
                  true ∧
                (reach boot load step o (pre ++ [.closed id])).map terminal =
                  (reach boot load step o pre).map terminal ∧
                (ending.head?.map (·.signal)) = some 1 ∧
                ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = []

namespace StopsExactly

variable {V S W T Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Client} {terminal : S → T}
  {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg} {ending : List Stop.Send}

/-- What a machine that keeps the stop's discipline does at a state it reaches: the parts that
read no process, instantiated with a host whose every process ends at once and whose groups hold
every process, which meets both world claims. -/
theorem at_state (h : StopsExactly boot load step client? terminal feed ending) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (id : Nat) (chunk : List UInt8) :
    (!((step s ev).2.any Effect.stops) || ((ev.ends true).isSome || ev.kills feed (client? s))) =
        true ∧
      ((!((step s ev).2.any Effect.saves) ||
            (ev.isTick || ev.leaves feed (client? s) || (ev.ends true).isSome)) &&
          (!((step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
        true ∧
      Kill.heeded feed (client? s id) id chunk (step s (.bytes id chunk)).2 = true ∧
      ((client? s id).any (Kill.first feed · chunk) = true →
        terminal (step s (.bytes id chunk)).1 = terminal s) ∧
      (step s (.closed id)).2.all Effect.closeOnly = true ∧
      terminal (step s (.closed id)).1 = terminal s := by
  obtain ⟨stops, saves, heeded, opened, closes, closed, -⟩ :=
    h o pre ev id chunk (fun _ _ _ => true) (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true)
      (fun _ _ _ => rfl) 0 [] rfl
  simp only [reached, Option.all_some] at stops saves heeded closes
  simp only [reach_snoc, reached, Option.map_some] at opened closed
  refine ⟨stops, saves, heeded, fun first => ?_, closes, Option.some.inj closed⟩
  have kept := Option.some.inj opened
  rw [first] at kept
  exact kept

/-- **`step_kill_stops`, at every state the machine reaches**: a read whose first message is a kill,
from a connection that may send one, asks exactly the stop of the session's processes and the
close of the connection, and leaves the terminal as it was, and the session's fields, observed
through `fieldList`, of a machine whose events keep them at every state it reaches, as
`fields_from_owners` says. -/
theorem kill_stops (h : StopsExactly boot load step client? terminal feed ending) {F : Type}
    (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) (chunk : List UInt8) {c : Client} {dec : Wire.Decoder} {rest : List Wire.Msg}
    (hc : client? s id = some c) (writable : c.mode = .writable)
    (read : feed c.decoder chunk = (dec, .kill :: rest)) (healthy : dec.errored = false) :
    (step s (.bytes id chunk)).2 = [.stopProgram, .close id] ∧
      terminal (step s (.bytes id chunk)).1 = terminal s ∧
      fieldList (step s (.bytes id chunk)).1 = fieldList s := by
  obtain ⟨-, -, heeded, opened, -, -⟩ := h.at_state reached (.bytes id chunk) id chunk
  have first : Kill.first feed c chunk = true := by simp [Kill.first, read, healthy, writable]
  have kills : Kill.chunk feed c chunk = true := by
    simp [Kill.chunk, read, healthy, Kill.reached, writable]
  simp only [Kill.heeded, hc, Option.all_some, kills, first, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at heeded
  exact ⟨Kill.only_eq heeded.2, opened (by simp [hc, first]), fields o pre s reached _⟩

/-- **`ending_clean`, of any machine that keeps the stop's discipline**: the stop's first signal
is SIGHUP, and the sequence ends every process of the program's group, when SIGKILL ends a
process within the grace and a signal to the group reaches each of its members. -/
theorem ending_clean (h : StopsExactly boot load step client? terminal feed ending)
    (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone) (member reaches : Nat → Nat → Bool)
    (group : Os.Signal.Group member reaches) (program : Nat) (alive : List Nat)
    (members : ∀ pid ∈ alive, member program pid = true) :
    (ending.head?.map (·.signal)) = some 1 ∧
      ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = [] := by
  obtain ⟨-, -, -, -, -, -, first, clean⟩ :=
    h (.handed []) [] (.tick 0) 0 [] gone ends member reaches group program alive
      (List.all_eq_true.mpr members)
  exact ⟨first, clean⟩

end StopsExactly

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
feedback is dropped: at each state of a predicate the transition keeps, an event that asks no exit
feeds back only shallower events. From an active driver it ends in the state of that trace, in the
world its effects give, executed in order, each with the state its event left, and exits exactly
when one of the events asked it to. -/
theorem refines {P : S → Prop} (closed : ∀ s ev, P s → P (step s ev).1) {ending : Outcome}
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
        ih (closed r.st ev start) (any_exits_false asks)
      rw [whole] at handles
      refine ⟨ev :: handled, exits, .next _ _ _ _ _ asks handles, hst, ?_, hexits⟩
      rw [hworld]
      simp only [settleOnce, performed, trace, withState, List.foldl_append, List.foldl_map]

/-- **Disconnects and failed saves keep the queue running**, when at each state of a predicate the
transition keeps no event shallower than the program's end asks the daemon to exit: their
feedback is shallower still. -/
theorem alive {P : S → Prop} (closed : ∀ s ev, P s → P (step s ev).1)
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
    refine ih (closed r.st ev start) (any_exits_false (stays r.st ev start depth)) ?_
    intro e mem
    rcases List.mem_append.mp mem with fed | after
    · exact Nat.lt_trans (of_decide_eq_true (List.mem_filter.mp fed).2) depth
    · exact shallow e (List.mem_cons_of_mem ev after)

/-- **The program's end in the queue ends it exited**, when at each state of a predicate the
transition keeps the program's end asks the daemon to exit. -/
theorem exits_of_stopped {P : S → Prop} (closed : ∀ s ev, P s → P (step s ev).1)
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
    · exact ih (closed r.st ev start) (List.mem_append_right _ after)

end Settles

/-- **A stop ends the session, of the model**: in the identity monad, once an event's effects
stop the program the daemon exits, when at each state of a predicate the transition keeps the
program's end asks the daemon to exit, and an event that asks the stop and no exit feeds the
program's end back, which is shallower. -/
theorem spec_stop_exits {P : S → Prop} {step : S → Event → S × List (Effect Plan)}
    (closed : ∀ s ev, P s → P (step s ev).1)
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
      exact later.exits_of_stopped closed ends (closed r.st ev start) (List.mem_append_left _ kept)

end Driver

/-- The states a machine reaches from an origin are closed under its transition. -/
theorem reached_step {V S W F : Type}
    {boot : V → List (String × String) → List (String × String) → S}
    {load : List UInt8 → Option (S × W)} {step : S → Event → S × List F} {o : Origin V} {s : S}
    (reached : ∃ pre, reach boot load step o pre = some s) (ev : Event) :
    ∃ pre, reach boot load step o pre = some (step s ev).1 := by
  obtain ⟨pre, h⟩ := reached
  exact
    ⟨pre ++ [ev], by
      rw [reach_snoc, h]; rfl⟩

/-! ### What the protocols say of the driver

A driver that performs the model over a transition that keeps the ending protocol and the stop's
discipline does, at every state the machine reaches, what three headlines that
`daemon_performs_model` (`Challenge.lean`) took the place of say: with every effect succeeding it
hands the session the events `Handles` describes (`run_refines`), disconnects and failed saves keep
it running (`run_feedback_alive`), and a stop ends the session (`run_stop_exits`). The model drops
feedback no shallower than the event that asked for it, and neither protocol lets a machine ask for
feedback the model would drop: an event that asks the stop and no exit is a read from a connection,
deeper than every feedback, since only an ending or a writer's kill asks the stop and an ending asks
the exit. -/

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
  {roster : S → List Client} {client? : S → Nat → Option Client} {terminal : S → T}
  {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg} {ending : List Stop.Send}
  {D :
    ∀ {m : Type → Type} [Monad m] {World : Type},
      (S → World → (eff : Effect Plan) → m (World × Driver.Reply eff)) →
        Driver.Result S World → List Event → m (Driver.Result S World)}

/-- At a state the machine reaches, an event that ends the session asks the daemon to exit, and
one that does not asks no exit. -/
theorem exit_iff (protocol : EndingProtocol boot load step roster terminal) {o : Origin V} {s : S}
    (reached : ∃ pre, reach boot load step o pre = some s) (ev : Event) :
    Effect.exit ∈ (step s ev).2 ↔ (ev.ends true).isSome := by
  obtain ⟨pre, reached⟩ := reached
  rw [(protocol.ended_reports reached ev).1, Event.ends_isSome ev _ true]

/-- At a state the machine reaches, an event that asks the stop of the session's processes and no
exit is a read from a connection: deeper than any feedback. -/
theorem deep (protocol : EndingProtocol boot load step roster terminal)
    (stops : StopsExactly boot load step client? terminal feed ending) {o : Origin V} {s : S}
    (reached : ∃ pre, reach boot load step o pre = some s) (ev : Event)
    (stop : Effect.stopProgram ∈ (step s ev).2) (stays : Effect.exit ∉ (step s ev).2) :
    2 < Driver.eventDepth ev := by
  obtain ⟨pre, reached'⟩ := reached
  have only := (stops.at_state reached' ev 0 []).1
  have asked : (step s ev).2.any Effect.stops = true := List.any_eq_true.mpr ⟨_, stop, rfl⟩
  rw [asked, Bool.not_true, Bool.false_or] at only
  cases ending? : (ev.ends true).isSome
  · rw [ending?, Bool.false_or] at only
    cases ev <;> simp_all [Event.kills, Driver.eventDepth]
  · exact absurd ((exit_iff protocol ⟨pre, reached'⟩ ev).mpr ending?) stays

/-- **`run_refines`, at every state the machine reaches**: with every effect succeeding, from an
active driver, a driver that performs the model hands the session the events `Handles` describes,
ends in the state of their trace and in the world their effects give, executed in order, each with
the state its event left, and exits exactly when one of them asked it to. -/
theorem refines (protocol : EndingProtocol boot load step roster terminal)
    (stops : StopsExactly boot load step client? terminal feed ending) (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) (outcome : Outcome)
    (succeeds : ∀ st w eff, (execute st w eff).2 = Driver.success outcome eff) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (events : List Event)
    (running : r.exiting = false) :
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
      ∃ pre, reach boot load step o pre = some s) (fun _ ev reached => reached_step reached ev)
      succeeds (fun s ev reached stays e fed => ?_) ⟨pre, reached⟩ running
  obtain ⟨eff, asked, fed⟩ := List.mem_flatMap.mp fed
  cases eff with
  | stopProgram =>
    simp only [Driver.fedBack, List.mem_singleton] at fed
    subst fed
    exact deep protocol stops reached ev asked stays
  | _ => simp [Driver.fedBack] at fed

/-- **`run_feedback_alive`, at every state the machine reaches**: a batch of disconnects and
failed saves keeps an active driver that performs the model running. -/
theorem feedback_alive (protocol : EndingProtocol boot load step roster terminal)
    (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (events : List Event)
    (running : r.exiting = false)
    (failures : ∀ ev ∈ events, ev = .checkpointFailed ∨ ∃ id, ev = .closed id) :
    (D execute r events).exiting = false := by
  have model : D execute r events = Driver.spec step execute r events := h execute r events
  rw [model]
  refine
    (Driver.spec_settles step execute r events).alive (P := fun s =>
      ∃ pre, reach boot load step o pre = some s) (fun _ ev reached => reached_step reached ev)
      (fun s ev reached shallow asks => ?_) ⟨pre, reached⟩ running fun ev mem => ?_
  · have ending? := (exit_iff protocol reached ev).mp asks
    cases ev <;> simp_all [Driver.eventDepth, Event.ends]
  · rcases failures ev mem with rfl | ⟨id, rfl⟩ <;> simp [Driver.eventDepth]

/-- **`run_stop_exits`, at every state the machine reaches**: once an event's effects stop the
program, a driver that performs the model exits. -/
theorem stop_exits (protocol : EndingProtocol boot load step roster terminal)
    (stops : StopsExactly boot load step client? terminal feed ending) (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (ev : Event)
    (stop : Effect.stopProgram ∈ (step r.st ev).2) : (D execute r [ev]).exiting = true := by
  have model : D execute r [ev] = Driver.spec step execute r [ev] := h execute r [ev]
  rw [model]
  exact
    Driver.spec_stop_exits (P := fun s => ∃ pre, reach boot load step o pre = some s)
      (fun _ ev reached => reached_step reached ev)
      (fun s outcome reached => (exit_iff protocol reached (.stopped outcome)).mpr rfl)
      (fun s ev reached => deep protocol stops reached ev) execute r ev ⟨pre, reached⟩ stop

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

/-- Resizes leave a connection's rights as they were. -/
theorem Rights.read_resizes (r : Rights) :
    ∀ sizes : List (UInt32 × UInt32),
      Rights.read r (sizes.map fun size => .resize size.1 size.2) = r
  | [] => rfl
  | _ :: rest => by
    simp only [List.map_cons, Rights.read]
    exact Rights.read_resizes r rest

/-- A read from a connection that cannot write leaves it unable to write. -/
theorem Rights.after_inert (feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg)
    (client? : Nat → Option Client) (count id : Nat) (chunk : List UInt8)
    (inert : Rights.inert (client? id) = true) :
    (Rights.after feed client? count (.bytes id chunk) id).all Rights.watcher = true := by
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte]
  cases hc : client? id with
  | none => rfl
  | some
    c =>
    simp only [Rights.inert, hc, Option.map_some, Option.all_some, Rights.watcher, Rights.of,
      Bool.and_eq_true, beq_iff_eq] at inert
    have watched : Rights.of c = ⟨true, .readOnly⟩ := by simp only [Rights.of, inert.1, inert.2]
    simp only [Option.bind_some, watched, Rights.read_watcher]
    split <;> rfl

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

/-- A message at which the size rule gives the pty a size is an attach or a resize with no zero in
its size, and the size it gives is that size, clamped. -/
theorem Size.ask_sized {roster : List Client} {c : Client} {fresh answered : Bool}
    {size p : Nat × Nat} {m : Wire.Msg} {c' : Client} {fresh' answered' : Bool}
    (h : Size.ask roster c fresh answered size m = some (some p, c', fresh', answered')) :
    ∃ mode width height,
      (m = .attach mode width height ∨ m = .resize width height) ∧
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
      · rename_i owns
        simp only [Size.owns, Size.sizes, Bool.and_eq_true, bne_iff_ne, ne_eq] at owns
        exact ⟨mode, cols, rows, .inl rfl, owns.1.1.2, owns.1.2, Size.next_eq next⟩
      · cases next
  | resize cols rows =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i owns
        simp only [Size.owns, Size.sizes, Bool.and_eq_true, bne_iff_ne, ne_eq] at owns
        exact ⟨.writable, cols, rows, .inr rfl, owns.1.1.2, owns.1.2, Size.next_eq next⟩
      · cases next
    · split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨next, -⟩ := h
        split at next
        · rename_i real
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at real
          exact ⟨.writable, cols, rows, .inr rfl, real.1.2, real.2, Size.next_eq next⟩
        · cases next
  | kill =>
    simp only [Size.ask] at h
    split at h <;> simp at h
  | detachAll =>
    simp only [Size.ask] at h
    split at h <;> simp at h
  | _ => simp [Size.ask] at h

/-- Every size the size rule gives the pty over a read's messages is an attach's or a resize's
among them with no zero in its size, clamped. -/
theorem Size.asks_sized (roster : List Client) :
    ∀ (msgs : List Wire.Msg) (c : Client) (fresh answered : Bool) (size p : Nat × Nat),
      p ∈ Size.asks roster c fresh answered size msgs →
        ∃ m ∈ msgs,
          ∃ mode width height,
            (m = .attach mode width height ∨ m = .resize width height) ∧
              width ≠ 0 ∧
              height ≠ 0 ∧ p = (Terminal.Vt.clampDim width.toNat, Terminal.Vt.clampDim height.toNat)
  | [], _, _, _, _, _, h => by simp [Size.asks] at h
  | m :: rest, c, fresh, answered, size, p, h => by
    simp only [Size.asks] at h
    cases asked : Size.ask roster c fresh answered size m with
    | none => simp [asked] at h
    | some r =>
      obtain ⟨next, c', fresh', answered'⟩ := r
      simp only [asked, List.mem_append] at h
      rcases h with h | h
      · cases next with
        | none => simp at h
        | some q =>
          simp only [Option.toList_some, List.mem_singleton] at h
          subst h
          exact ⟨m, List.mem_cons_self, Size.ask_sized asked⟩
      · obtain ⟨m', mem, sized⟩ := Size.asks_sized roster rest c' fresh' answered' _ p h
        exact ⟨m', List.mem_cons_of_mem _ mem, sized⟩

/-- **Every size a read owes the pty is a writer's, real and clamped**: it is the size, clamped, of
an attach or a resize the read decodes, with no zero in it; and no other event owes the pty a
size. -/
theorem Size.owed_sized (feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg)
    (client? : Nat → Option Client) (roster : List Client) (size p : Nat × Nat) (ev : Event)
    (h : p ∈ Size.owed feed client? roster size ev) :
    ∃ id chunk c,
      ev = .bytes id chunk ∧
        client? id = some c ∧
        ∃ m ∈ (feed c.decoder chunk).2,
          ∃ mode width height,
            (m = .attach mode width height ∨ m = .resize width height) ∧
              width ≠ 0 ∧
              height ≠ 0 ∧
              p = (Terminal.Vt.clampDim width.toNat, Terminal.Vt.clampDim height.toNat) := by
  cases ev with
  | bytes id chunk =>
    cases hc : client? id with
    | none => simp [Size.owed, hc] at h
    | some c =>
      simp only [Size.owed, hc] at h
      split at h
      · simp at h
      · exact ⟨id, chunk, c, rfl, hc, Size.asks_sized roster _ c false false size p h⟩
  | _ => simp [Size.owed] at h

/-- The authority that `Challenge.lean`'s `writers_only` states, of any machine: how it boots, how
it loads a handoff and its transition, observed through the record an identifier finds
(`client?`), its connections (`roster`), its terminal and the terminal's size (`size`), with its
frame decoder `feed`. At every state the machine reaches, a read from a connection that cannot
write (`Rights.inert`) asks only effects addressed to it and saves (`Effect.only`); a read of only
messages this version does not know (`Unknown.only`) asks exactly their refusals; every event
leaves a connection the rights `Rights.after` gives it, and asks the pty exactly the sizes the size
rule owes it (`Size.owed`), read from the messages and never from the effects; a read leaves the
terminal the size the rule gives it (`Size.after`); and a read of either kind leaves the terminal
as it was. -/
@[expose]
def WritersOnly {V S W T Plan : Type} [DecidableEq Plan]
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Client) (roster : S → List Client) (terminal : S → T)
    (size : S → Nat × Nat) (feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg) :
    Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
    (reach boot load step o pre).all
          (fun s =>
            (!Rights.inert (client? s id) || (step s (.bytes id chunk)).2.all (Effect.only id)) &&
              (client? s id).all
                (fun c =>
                  !Unknown.only feed c chunk ||
                    (step s (.bytes id chunk)).2 == Unknown.refusals feed c id chunk) &&
              (client? (step s ev).1 id).map Rights.of ==
                Rights.after feed (client? s) (roster s).length ev id &&
              (step s ev).2.filterMap Effect.ptySize ==
                Size.owed feed (client? s) (roster s) (size s) ev &&
              size (step s (.bytes id chunk)).1 ==
                Size.after feed (client? s) (roster s) (size s) (.bytes id chunk)) =
        true ∧
      (reach boot load step o (pre ++ [.bytes id chunk])).map terminal =
        (reach boot load step o pre).map
          (fun s =>
            bif Rights.inert (client? s id) || (client? s id).any (Unknown.only feed · chunk) then
              terminal s
            else terminal (step s (.bytes id chunk)).1)

namespace WritersOnly

variable {V S W T Plan : Type} [DecidableEq Plan]
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Client} {roster : S → List Client} {terminal : S → T}
  {size : S → Nat × Nat} {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg}

/-- What a machine that keeps that authority does at a state it reaches. -/
theorem at_state (h : WritersOnly boot load step client? roster terminal size feed) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (id : Nat) (chunk : List UInt8) :
    (!Rights.inert (client? s id) || (step s (.bytes id chunk)).2.all (Effect.only id)) = true ∧
      (client? s id).all
          (fun c =>
            !Unknown.only feed c chunk ||
              (step s (.bytes id chunk)).2 == Unknown.refusals feed c id chunk) =
        true ∧
      (client? (step s ev).1 id).map Rights.of =
        Rights.after feed (client? s) (roster s).length ev id ∧
      (step s ev).2.filterMap Effect.ptySize = Size.owed feed (client? s) (roster s) (size s) ev ∧
      size (step s (.bytes id chunk)).1 =
        Size.after feed (client? s) (roster s) (size s) (.bytes id chunk) ∧
      ((Rights.inert (client? s id) || (client? s id).any (Unknown.only feed · chunk)) = true →
        terminal (step s (.bytes id chunk)).1 = terminal s) := by
  obtain ⟨all, kept⟩ := h o pre ev id chunk
  simp only [reached, Option.all_some, Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨only, refused⟩, rights⟩, owed⟩, sized⟩ := all
  simp only [reach_snoc, reached, Option.map_some] at kept
  refine
    ⟨only, refused, beq_iff_eq.mp rights, beq_iff_eq.mp owed, beq_iff_eq.mp sized, fun holds => ?_⟩
  have same := Option.some.inj kept
  rw [holds] at same
  exact same

/-- **`run_readonly`, at every state the machine reaches**: a watcher's reads, however chunked,
leave the terminal as it was, and the session's fields, observed through `fieldList`, of a machine
whose events keep them at every state it reaches, as `fields_from_owners` says; and they ask only
messages to the watcher, its close and saves. -/
theorem readonly (h : WritersOnly boot load step client? roster terminal size feed) {F : Type}
    (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) (chunks : List (List UInt8)) {c : Client} (hc : client? s id = some c)
    (attached : c.attached = true) (watcher : c.mode = .readOnly) :
    terminal (trace step s (chunks.map (Event.bytes id))).1 = terminal s ∧
      fieldList (trace step s (chunks.map (Event.bytes id))).1 = fieldList s ∧
      ∀ eff ∈ (trace step s (chunks.map (Event.bytes id))).2,
        (∃ m, eff = .send id m) ∨ eff = .close id ∨ eff = .checkpoint := by
  have inert : Rights.inert (client? s id) = true := by
    simp [Rights.inert, hc, Rights.of, Rights.watcher, attached, watcher]
  clear hc attached watcher
  induction chunks generalizing pre s with
  | nil => exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | cons chunk rest
    ih =>
    obtain ⟨only, -, rights, -, -, kept⟩ := h.at_state reached (.bytes id chunk) id chunk
    have next :
      reach boot load step o (pre ++ [.bytes id chunk]) = some (step s (.bytes id chunk)).1 := by
      rw [reach_snoc, reached]
      rfl
    have inert' : Rights.inert (client? (step s (.bytes id chunk)).1 id) = true := by
      rw [Rights.inert, rights]
      exact Rights.after_inert feed (client? s) _ id chunk inert
    obtain ⟨same, kept', effects⟩ := ih next inert'
    simp only [inert, Bool.not_true, Bool.false_or] at only
    refine
      ⟨same.trans (kept (by simp [inert])), kept'.trans (fields o pre s reached _), fun eff mem =>
        ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact Effect.only_cases ((List.all_eq_true.mp only) eff mem)
    · exact effects eff mem

/-- **`step_attach_mode`, at every state the machine reaches**: a read of one attach, from a
connection not yet attached, attaches it with the mode it asks for, whatever its size. -/
theorem attach_mode (h : WritersOnly boot load step client? roster terminal size feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) (chunk : List UInt8) {c : Client} {dec : Wire.Decoder} {mode : Mode}
    {cols rows : UInt32} (hc : client? s id = some c) (fresh : c.attached = false)
    (read : feed c.decoder chunk = (dec, [.attach mode cols rows]))
    (healthy : dec.errored = false) :
    ∃ c',
      client? (step s (.bytes id chunk)).1 id = some c' ∧ c'.attached = true ∧ c'.mode = mode := by
  obtain ⟨-, -, rights, -, -, -⟩ := h.at_state reached (.bytes id chunk) id chunk
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte, hc, Option.bind_some, read, healthy,
    Bool.false_eq_true, Rights.read, Rights.of, fresh] at rights
  cases hc' : client? (step s (.bytes id chunk)).1 id with
  | none =>
    rw [hc'] at rights
    cases rights
  | some c' =>
    rw [hc', Option.map_some, Option.some.injEq, Rights.of] at rights
    simp only [Rights.mk.injEq] at rights
    exact ⟨c', rfl, rights.1, rights.2⟩

/-- **`step_resize_mode`, at every state the machine reaches**: a read of resizes alone keeps its
sender's mode, whatever the sizes. -/
theorem resize_mode (h : WritersOnly boot load step client? roster terminal size feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) (chunk : List UInt8) {c : Client} {dec : Wire.Decoder}
    {sizes : List (UInt32 × UInt32)} (hc : client? s id = some c)
    (read : feed c.decoder chunk = (dec, sizes.map fun size => .resize size.1 size.2))
    (healthy : dec.errored = false) :
    (client? (step s (.bytes id chunk)).1 id).map (·.mode) = some c.mode := by
  obtain ⟨-, -, rights, -, -, -⟩ := h.at_state reached (.bytes id chunk) id chunk
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte, hc, Option.bind_some, read, healthy,
    Bool.false_eq_true, Rights.read_resizes] at rights
  have modes := congrArg (Option.map Rights.mode) rights
  simpa [Option.map_map, Function.comp_def, Rights.of] using modes

/-- **`step_resizes_sized`, at every state the machine reaches**: every pty resize has positive
dimensions, and is the size, clamped, of an attach or a resize with no zero in it that the read
which asked for it decodes. -/
theorem resizes_sized (h : WritersOnly boot load step client? roster terminal size feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) (cols rows : UInt32) (resized : Effect.resizePty cols rows ∈ (step s ev).2) :
    0 < cols ∧
      0 < rows ∧
      ∃ id chunk c,
        ev = .bytes id chunk ∧
          client? s id = some c ∧
          ∃ m ∈ (feed c.decoder chunk).2,
            ∃ mode width height,
              (m = .attach mode width height ∨ m = .resize width height) ∧
                width ≠ 0 ∧
                height ≠ 0 ∧
                cols.toNat = Terminal.Vt.clampDim width.toNat ∧
                rows.toNat = Terminal.Vt.clampDim height.toNat := by
  obtain ⟨-, -, -, owed, -, -⟩ := h.at_state reached ev 0 []
  have mem : (cols.toNat, rows.toNat) ∈ (step s ev).2.filterMap Effect.ptySize :=
    List.mem_filterMap.mpr ⟨_, resized, rfl⟩
  rw [owed] at mem
  obtain ⟨id, chunk, c, rfl, hc, m, hm, mode, width, height, which, w0, h0, eq⟩ :=
    Size.owed_sized feed (client? s) (roster s) (size s) _ _ mem
  simp only [Prod.mk.injEq] at eq
  have lw : 1 ≤ Terminal.Vt.clampDim width.toNat := by
    simp only [Terminal.Vt.clampDim]; omega
  have lh : 1 ≤ Terminal.Vt.clampDim height.toNat := by
    simp only [Terminal.Vt.clampDim]; omega
  refine ⟨?_, ?_, id, chunk, c, rfl, hc, m, hm, mode, width, height, which, w0, h0, eq.1, eq.2⟩
  · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]
    omega
  · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]
    omega

/-- **`step_unknown_refused`, at every state the machine reaches**: a read of one message this
version does not know asks exactly its refusal, and leaves the terminal as it was, and the session's
fields, observed through `fieldList`, of a machine whose events keep them at every state it
reaches, as `fields_from_owners` says. -/
theorem unknown_refused (h : WritersOnly boot load step client? roster terminal size feed)
    {F : Type} (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) (chunk : List UInt8) {c : Client} {dec : Wire.Decoder} {tag : UInt8}
    {payload : List UInt8} (hc : client? s id = some c)
    (read : feed c.decoder chunk = (dec, [.unknown tag payload])) (healthy : dec.errored = false) :
    (step s (.bytes id chunk)).2 = [.send id (.err "unknown message".toUTF8.toList)] ∧
      terminal (step s (.bytes id chunk)).1 = terminal s ∧
      fieldList (step s (.bytes id chunk)).1 = fieldList s := by
  obtain ⟨-, refused, -, -, -, kept⟩ := h.at_state reached (.bytes id chunk) id chunk
  have only : Unknown.only feed c chunk = true := by simp [Unknown.only, read, healthy]
  simp only [hc, Option.all_some, only, Bool.not_true, Bool.false_or] at refused
  refine ⟨?_, kept (by simp [hc, only]), fields o pre s reached _⟩
  rw [beq_iff_eq.mp refused]
  simp [Unknown.refusals, read, Unknown.refusal]

end WritersOnly

/-- That typed input is never recorded, as `Challenge.lean`'s `input_unrecorded` states it, of any
machine: how it boots, how it loads a handoff, its transition and the frame encoding `encode`. From
every origin, two traces that differ only in the input their reads carry, each read whole frames
(`Typed`, `Framed`), reach the same state, and ask the same effects but for what they write the
program (`Effect.blind`). -/
@[expose]
def InputUnrecorded {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (encode : Wire.Msg → List UInt8) : Prop :=
  ∀ (o : Origin V) (evs evs' : List Event),
    (∀ ev ∈ evs, Framed encode ev) →
      Typed encode evs evs' →
      reach boot load step o evs = reach boot load step o evs' ∧
        (o.start boot load).map (fun s => (trace step s evs).2.map Effect.blind) =
          (o.start boot load).map (fun s => (trace step s evs').2.map Effect.blind)

/-- **`input_unrecorded`'s statement from boot, of any machine that never records input**: two
traces from a boot that differ only in the input their reads carry, each read whole frames, end in
the same state, with the same effects but for what they write the program. -/
theorem InputUnrecorded.boot {V S W Plan : Type}
    {boot : V → List (String × String) → List (String × String) → S}
    {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
    {encode : Wire.Msg → List UInt8} (h : InputUnrecorded boot load step encode) (vt : V)
    (fields metadata : List (String × String)) (evs evs' : List Event)
    (framed : ∀ ev ∈ evs, Framed encode ev) (typed : Typed encode evs evs') :
    (trace step (boot vt fields metadata) evs).1 = (trace step (boot vt fields metadata) evs').1 ∧
      (trace step (boot vt fields metadata) evs).2.map Effect.blind =
        (trace step (boot vt fields metadata) evs').2.map Effect.blind := by
  obtain ⟨states, effects⟩ := h (.boot vt fields metadata) evs evs' framed typed
  rw [reach_boot, reach_boot] at states
  simp only [Origin.start, Option.map_some] at effects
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
  | bytes id chunk => exact .inr ⟨(step s (.bytes id chunk)).2.filterMap Effect.ptySize, e⟩
  | closed id => exact .inr ⟨(step s (.closed id)).2.filterMap Effect.ptySize, e⟩
  | tick ms => exact .inr ⟨(step s (.tick ms)).2.filterMap Effect.ptySize, e⟩
  | observed obs => exact .inr ⟨(step s (.observed obs)).2.filterMap Effect.ptySize, e⟩
  | checkpointFailed => exact .inr ⟨(step s .checkpointFailed).2.filterMap Effect.ptySize, e⟩
  | notified d => exact .inr ⟨(step s (.notified d)).2.filterMap Effect.ptySize, e⟩

end ScreenIsOutput

/-- A write to the program's terminal is among effects exactly when its bytes are among what they
write it. -/
theorem Effect.writePty_mem {Plan : Type} {bytes : List UInt8} {effs : List (Effect Plan)} :
    Effect.writePty bytes ∈ effs ↔ bytes ∈ effs.filterMap Effect.pty? := by
  rw [List.mem_filterMap]
  constructor
  · intro mem
    exact ⟨_, mem, rfl⟩
  · rintro ⟨e, mem, he⟩
    cases e with
    | writePty b =>
      cases he
      exact mem
    | _ => cases he

/-- Effects that all write the program's terminal are the writes of what they write it. -/
theorem Effect.of_pty {Plan : Type} :
    ∀ {effs : List (Effect Plan)},
      effs.all (·.pty?.isSome) = true → effs = (effs.filterMap Effect.pty?).map Effect.writePty
  | [], _ => rfl
  | e :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := Effect.of_pty h.2
    cases e with
    | writePty bytes => exact congrArg (Effect.writePty bytes :: ·) ih
    | _ => simp [Effect.pty?] at h

/-- No connection but `id` can type exactly when each other one is detached or watches. -/
theorem Hears.others_eq_false {roster : List Client} {id : Nat} :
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
  {client? : S → Nat → Option Client} {roster : S → List Client} {screen : S → V}
  {scanner : S → Terminal.Mediation.Scan} {modes : V → Terminal.Vt.Modes}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}
  {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg}

/-- At every state the machine reaches, an event writes the program what `Hears.owed` gives. -/
theorem at_state (h : HearsExactly boot load step client? roster screen scanner modes mediate feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) :
    (step s ev).2.filterMap Effect.pty? =
      Hears.owed feed mediate (modes (screen s)).focusEvents (client? s) (roster s)
        (screen s, scanner s) ev := by
  have k := (h o pre ev 0 []).1
  rw [reached] at k
  exact Option.some.inj k

/-- At every state the machine reaches, a read of only input asks nothing but writes to the
program's terminal. -/
theorem typed_only
    (h : HearsExactly boot load step client? roster screen scanner modes mediate feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    {id : Nat} {chunk : List UInt8} {c : Client} (hc : client? s id = some c)
    (typed : Hears.typed feed c chunk = true) :
    (step s (.bytes id chunk)).2.all (·.pty?.isSome) = true := by
  have k := (h o pre (.bytes id chunk) id chunk).2
  rw [reached] at k
  simp only [Option.all_some, Bool.and_eq_true, hc] at k
  simpa [typed] using k.2

/-- **`step_input_exact`, which `program_hears_exactly` replaced**: at every state the machine
reaches, a healthy read of only input from a connection that can type writes the program exactly
that input, and asks nothing else. -/
theorem input_exact
    (h : HearsExactly boot load step client? roster screen scanner modes mediate feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    {id : Nat} {chunk : List UInt8} {c : Client} {dec : Wire.Decoder} {inputs : List (List UInt8)}
    (hc : client? s id = some c) (typist : c.mode = .writable)
    (read : feed c.decoder chunk = (dec, inputs.map Wire.Msg.input))
    (healthy : dec.errored = false) :
    (step s (.bytes id chunk)).2 = inputs.map Effect.writePty := by
  have typed : Hears.typed feed c chunk = true := by simp [Hears.typed, read, healthy]
  rw [Effect.of_pty (typed_only h reached hc typed), at_state h reached]
  simp only [Hears.owed, hc, Option.elim_some, read, healthy, Bool.false_eq_true, ↓reduceIte]
  congr 1
  clear read
  induction inputs with
  | nil => rfl
  | cons bytes rest ih =>
    simp only [List.map_cons, Hears.msgs, ih]
    simp [Rights.of, typist]

/-- **`step_attach_focus`, which `program_hears_exactly` replaced**: at every state the machine
reaches, a healthy read of one attach writes the program the focus-in report, and nothing else,
exactly when the program asked for focus reports, the connection was not attached and asks to
write, and no other connection can type. -/
theorem attach_focus
    (h : HearsExactly boot load step client? roster screen scanner modes mediate feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    {id : Nat} {chunk : List UInt8} {c : Client} {dec : Wire.Decoder} {mode : Mode}
    {cols rows : UInt32} (hc : client? s id = some c)
    (read : feed c.decoder chunk = (dec, [.attach mode cols rows])) (healthy : dec.errored = false)
    (bytes : List UInt8) :
    Effect.writePty bytes ∈ (step s (.bytes id chunk)).2 ↔
      bytes = [0x1B, 0x5B, 0x49] ∧
        (modes (screen s)).focusEvents = true ∧
        c.attached = false ∧
        mode = .writable ∧
        ∀ other ∈ roster s,
          other.id ≠ id → (other.attached && other.mode == .writable) = false := by
  rw [Effect.writePty_mem, at_state h reached, ← Hears.others_eq_false]
  simp only [Hears.owed, hc, Option.elim_some, read, healthy, Bool.false_eq_true, ↓reduceIte,
    Hears.msgs, Rights.of]
  cases c.attached <;> cases mode <;> cases (modes (screen s)).focusEvents <;>
    cases Hears.others (roster s) id <;>
    simp [focusIn]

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
theorem Size.ask_attach {roster : List Client} {c : Client} {fresh answered : Bool}
    {size : Nat × Nat} {mode : Mode} {w h' : UInt32} {next : Option (Nat × Nat)} {c' : Client}
    {fresh' answered' : Bool} (un : c.attached = false)
    (h :
      Size.ask roster c fresh answered size (.attach mode w h') =
        some (next, c', fresh', answered')) :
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
        effs = (effs.filterMap Effect.pty?).map Effect.writePty ++ effs.filter Effect.isOutput
  | [], _, _ => rfl
  | e :: rest, leads, only => by
    cases hw : e.pty? with
    | some bytes =>
      have he : e = .writePty bytes := by cases e <;> simp_all [Effect.pty?]
      subst he
      have leads' : Effect.ptyLeads rest = true := leads
      have only' : rest.all (fun e => e.pty?.isSome || e.isOutput) = true := by
        simp only [List.all_cons, Bool.and_eq_true] at only
        exact only.2
      conv =>
        lhs; rw [Effect.leads_split leads' only']
      simp [Effect.pty?, Effect.isOutput]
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
      have none' : (e :: rest).filterMap Effect.pty? = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x mem
        have b := List.all_eq_true.mp quiet x mem
        simpa using b
      rw [none', List.filter_eq_self.mpr outputs]
      rfl

namespace ClientsSeeScreen

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Client} {roster : S → List Client} {screen : S → V}
  {scanner : S → Terminal.Mediation.Scan} {cols rows : V → Nat} {resize : V → Nat → Nat → V}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}
  {finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan} {start : V → Plan}
  {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg}

/-- **An attach repaints, the headline `clients_see_screen` replaced, which `step_attach_repaint`
proves of the session's machine**: at every state the machine reaches, a read that completes
exactly one attach, from a connection not yet attached, streams it the repaint of the screen as
the read leaves it, and only the pty's resizes and writes to the program's terminal come
first. -/
theorem attach_repaint {vfeed : V → List UInt8 → V}
    (screened : ScreenIsOutput boot load step screen scanner vfeed resize mediate)
    (h :
      ClientsSeeScreen boot load step client? roster screen scanner cols rows resize mediate finish
        start feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    {id : Nat} {chunk : List UInt8} {c : Client} {dec : Wire.Decoder} {mode : Mode} {w h' : UInt32}
    (hc : client? s id = some c) (fresh : c.attached = false)
    (read : feed c.decoder chunk = (dec, [.attach mode w h'])) (healthy : dec.errored = false) :
    ∃ pty after,
      (step s (.bytes id chunk)).2 =
          pty ++ Effect.replay id (start (screen (step s (.bytes id chunk)).1)) :: after ∧
        ∀ eff ∈ pty,
          (∃ bytes, eff = .writePty bytes) ∨ ∃ cols rows, eff = .resizePty cols rows := by
  obtain ⟨owed, leads, -, -, -⟩ := h o pre s reached (.bytes id chunk) id chunk
  have first : Repaint.first feed (client? s id) chunk = true := by
    simp [Repaint.first, hc, fresh, read, healthy]
  have led := leads first
  cases hask :
    Size.ask (roster s) c false false (cols (screen s), rows (screen s)) (.attach mode w h') with
  | none => simp [Size.ask, fresh] at hask
  | some a =>
    obtain ⟨next, c', fresh', answered'⟩ := a
    obtain ⟨asked, attached⟩ := Size.ask_attach fresh hask
    have attaches : (!c.attached && c'.attached) = true := by simp [fresh, attached]
    have shown :
      (step s (.bytes id chunk)).2.filter (fun e => e.resizes || e.replays) =
        next.toList.map
            (fun size : Nat × Nat =>
              Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)) ++
          [Effect.replay id
              (start (next.elim (screen s) fun size => resize (screen s) size.1 size.2))] := by
      rw [owed]
      simp only [Repaint.owed, hc, read, healthy, Bool.false_eq_true, ↓reduceIte, Repaint.msgs,
        hask, attaches, List.append_nil]
    obtain ⟨pty, after, split, pq, ps, quiet⟩ :=
      Effect.split_repaint (r :=
        Effect.replay id (start (next.elim (screen s) fun size => resize (screen s) size.1 size.2)))
        rfl (by simp [Effect.replays]) shown
    have sizes : (step s (.bytes id chunk)).2.filterMap Effect.ptySize = next.toList := by
      have none_after : after.filter (·.resizes) = [] :=
        List.filter_eq_nil_iff.mpr fun e mem => by
          have := List.all_eq_true.mp quiet e mem
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          simp [this.1]
      rw [Effect.ptySize_filter, split, List.filter_append,
        List.filter_cons_of_neg (by simp [Effect.resizes]), none_after, List.append_nil, ps]
      exact Size.resized asked
    have after_screen :
      screen (step s (.bytes id chunk)).1 =
        next.elim (screen s) fun size => resize (screen s) size.1 size.2 := by
      have e := congrArg Prod.fst (ScreenIsOutput.at_state screened reached (.bytes id chunk))
      simp only [Mediated.after, sizes] at e
      rw [e]
      cases next <;> rfl
    refine
      ⟨pty, after, by
        rw [after_screen]; exact split, ?_⟩
    intro eff mem
    have taken : (step s (.bytes id chunk)).2.takeWhile (!·.replays) = pty := by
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
`step_ptyOut_delivered` proves of the session's machine**: at every state the machine reaches, a
chunk of output feeds the screen exactly that chunk, writes the program the answers its queries
ask, then sends every attached connection, in roster order, the same frames, whose payloads are
the bytes the mediation releases, each nonempty and at most 64 KiB, and asks nothing else. -/
theorem output_delivered {vfeed : V → List UInt8 → V} {modes : V → Terminal.Vt.Modes}
    (screened : ScreenIsOutput boot load step screen scanner vfeed resize mediate)
    (hears : HearsExactly boot load step client? roster screen scanner modes mediate feed)
    (h :
      ClientsSeeScreen boot load step client? roster screen scanner cols rows resize mediate finish
        start feed)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (chunk : List UInt8) :
    screen (step s (.ptyOut chunk)).1 = vfeed (screen s) chunk ∧
      ∃ answers frames : List (List UInt8),
        (step s (.ptyOut chunk)).2 =
            answers.map Effect.writePty ++
              ((roster s).filter (·.attached)).flatMap
                (fun c => frames.map fun frame => Effect.send c.id (.output frame)) ∧
          answers.flatten = (mediate (screen s) (scanner s) chunk).replies ∧
          frames.flatten = (mediate (screen s) (scanner s) chunk).visible ∧
          ∀ frame ∈ frames, frame ≠ [] ∧ frame.length ≤ 65536 := by
  refine ⟨congrArg Prod.fst (ScreenIsOutput.at_state screened reached (.ptyOut chunk)), ?_⟩
  obtain ⟨-, -, only, sent, -⟩ := h o pre s reached (.ptyOut chunk) 0 chunk
  obtain ⟨frames, delivered, whole, fit⟩ := sent _ rfl
  have writes := HearsExactly.at_state hears reached (.ptyOut chunk)
  have leads : Effect.ptyLeads (step s (.ptyOut chunk)).2 = true := by
    have k := (hears o pre (.ptyOut chunk) 0 chunk).2
    rw [reached] at k
    simp only [Option.all_some, Bool.and_eq_true] at k
    exact k.1
  refine ⟨(step s (.ptyOut chunk)).2.filterMap Effect.pty?, frames, ?_, ?_, whole, fit⟩
  · conv =>
      lhs; rw [Effect.leads_split leads only]
    rw [delivered]
  · rw [writes]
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
  {client? : S → Nat → Option Client} {roster : S → List Client}
  {fields : S → List (String × String)} {nextTick : S → Option Nat}

/-- **A read answers its connection once at most**, as the session's bounds state it, which
`step_bytes_one_reply_observed` proves of the session's machine: at every state the machine
reaches, a read's effects hold no frame of a rendered reply, or one reply, its rendered frames in
one run that `done` to its connection ends, and no other; and, unless the read leaves its
connection attached, they resize the pty once at most. -/
theorem one_reply (h : Bounds boot load step client? roster fields nextTick) {o : Origin V}
    {evs : List Event} {s : S} (reached : reach boot load step o evs = some s) (id : Nat)
    (chunk : List UInt8) :
    ((step s (.bytes id chunk)).2.all (!·.rendered) ∨
        ∃ pre frames post,
          (step s (.bytes id chunk)).2 = pre ++ frames ++ Effect.send id .done :: post ∧
            frames.all (·.rendered) ∧ (pre ++ post).all (!·.rendered)) ∧
      ((client? (step s (.bytes id chunk)).1 id).all (!·.attached) →
        ((step s (.bytes id chunk)).2.filter (·.resizes)).length ≤ 1) :=
  (h o evs s reached).2.2.2.1 id chunk

/-- **Ticks settle**, as the session's bounds state it, which `ticks_settle` proves of the
session's machine: at every state the machine reaches, a session that a tick leaves asking for
one at `t₁` asks for none once ticked then. -/
theorem settles (h : Bounds boot load step client? roster fields nextTick) {o : Origin V}
    {evs : List Event} {s : S} (reached : reach boot load step o evs = some s) (now t₁ : Nat)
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

variable {V S W Plan : Type} {encode : Wire.Msg → List UInt8}
  {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg}
  {inputFrames : List UInt8 → List Wire.Msg} {admits : Option Nat → Bool}
  {named : List (String × String) → List (String × String)}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {infoFields : S → List (String × String)} {handoffEncode : S → W → List UInt8}
  {handoffDecode : List UInt8 → Option (S × W)} {saveBytes : Checkpoint.Ckpt V → ByteArray}
  {loadBytes : ByteArray → Option (Checkpoint.Ckpt V)} {init : Nat → Nat → V}
  {vtFeed : V → List UInt8 → V} {resize : V → Nat → Nat → V} {quiesce : V → V}
  {decodable : V → Prop} {recordEncode : Record → List UInt8}
  {recordAnswer : Option (List UInt8) → Option Ending}
  {afterSave : List UInt8 → Option (List UInt8)}

/-- **Every checkpoint that loads holds a terminal the door admits**, as the formats' round trip
states it, which `loadBytes_decodable` proves of the checkpoint codec. -/
theorem decodable_of_loaded
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    {b : ByteArray} {c : Checkpoint.Ckpt V} (loaded : loadBytes b = some c) : decodable c.vt :=
  (h.2.2.2.2.2.2.2.1 b c loaded).1

/-- **A terminal a session can hold when the door admits what `loadBytes` returns is one it can
hold under the door itself**, of a machine whose formats read back. -/
theorem live_of_decoded
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    {v : V} (live : Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded loadBytes) v) :
    Terminal.Vt.Live init vtFeed resize quiesce decodable v :=
  live_mono (fun _ ⟨_, _, loaded, same⟩ => .ofDecoded (same ▸ h.decodable_of_loaded loaded)) live

/-- **A daemon's `info` answer lists the wire's protocol**, at every state a machine whose formats
read back reaches, which `Session.infoFields_wire` proves of every state of the session's
machine. -/
theorem infoFields_wire
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) :
    ("wire", toString Wire.protocol) ∈ infoFields s := (h.2.2.2.2.1 o pre s reached).1

/-- **A handoff names its format**, at every state a machine whose formats read back reaches:
this version reads the format it writes, a handoff it writes begins with that format's header,
and one of a format it does not read decodes to nothing. -/
theorem handoff_versioned
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (w : W) (v : Nat) (rest : List UInt8) :
    Handoff.version ∈ Handoff.formats ∧
      (handoffEncode s w).take (Handoff.header Handoff.version).length =
        Handoff.header Handoff.version ∧
      (v ∉ Handoff.formats → v < 256 → handoffDecode (Handoff.header v ++ rest) = none) :=
  ⟨by decide, (h.2.2.2.2.1 o pre s reached).2 w, h.2.2.2.2.2.1 v rest⟩

/-- **A checkpoint of a terminal a session can hold reads back with its parser state
forgotten**, where the door admits what `loadBytes` returns, of a machine whose formats read
back. -/
theorem loadBytes_saveBytes_live
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    (c : Checkpoint.Ckpt V)
    (live : Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded loadBytes) c.vt) :
    loadBytes (saveBytes c) = some { c with vt := quiesce c.vt } :=
  h.2.2.2.2.2.2.1 c (h.live_of_decoded live)

/-- **A checkpoint that loads saves and loads again exactly**, of a machine whose formats read
back. -/
theorem loadBytes_resave
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    {b : ByteArray} {c : Checkpoint.Ckpt V} (loaded : loadBytes b = some c) :
    loadBytes (saveBytes c) = some c := (h.2.2.2.2.2.2.2.1 b c loaded).2

/-- **A record of format 3 with no description reads as it meant then**, where the door admits
what `loadBytes` returns, of a machine whose formats read back: its labels with no starter and
the description a tmux import gives. -/
theorem older_record_described
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    (c : Checkpoint.Ckpt V)
    (live : Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded loadBytes) c.vt)
    (undescribed : c.fields.lookup "description" = none) (old : ByteArray)
    (format3 : old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 3] ++ (saveBytes c).data.toList.drop 5) :
    loadBytes old =
      some
        { c with
          vt := quiesce c.vt,
          fields :=
            c.fields.filter (·.1 != "started_by") ++ Checkpoint.importDescription c.fields } :=
  h.2.2.2.2.2.2.2.2.1 c (h.live_of_decoded live) undescribed old format3

/-- **A record of format 4 reads as it meant then**, where the door admits what `loadBytes`
returns, of a machine whose formats read back: its labels with no starter. -/
theorem older_record_unstarted
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave)
    (c : Checkpoint.Ckpt V)
    (live : Terminal.Vt.Live init vtFeed resize quiesce (Checkpoint.Decoded loadBytes) c.vt)
    (old : ByteArray)
    (format4 : old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 4] ++ (saveBytes c).data.toList.drop 5) :
    loadBytes old =
      some
        { c with
          vt := quiesce c.vt, fields := c.fields.filter (·.1 != "started_by") } :=
  h.2.2.2.2.2.2.2.2.2.1 c (h.live_of_decoded live) old format4

/-- **`record_answer`, which `formats_round_trip` states**: of a machine whose formats read back, a
name's end record reads back as its answer. -/
theorem record_answer
    (h :
      FormatsRoundTrip encode feed inputFrames admits named boot load step infoFields handoffEncode
        handoffDecode saveBytes loadBytes init vtFeed resize quiesce decodable recordEncode
        recordAnswer afterSave) :
    Record.ReadsBack recordEncode recordAnswer afterSave := h.2.2.2.2.2.2.2.2.2.2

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
theorem QueueExact.input_exact {owed : B → Nat} {reads : Pty.Mode → ByteArray → ByteArray}
    (h : QueueExact empty offer enqueue advance owed pending reads) (delivers : Pty.Delivers reads)
    {accepted written : ByteArray} {b : B}
    (life : InputLife empty offer advance pending cap accepted written b) :
    written ++ pending b = accepted ∧
      reads .raw written ++ pending b = accepted ∧
      ∀ more, (offer cap b more).2 = true ↔ cap < owed b + more.size := by
  obtain ⟨ops, hops⟩ := life.runs
  have k := h cap ops
  rw [hops] at k
  have exact : reads .raw written ++ pending b = accepted := (k .empty).1
  refine ⟨?_, exact, fun more => (k more).2.1⟩
  rwa [delivers written] at exact

/-- **`reachableIn_bound`, which `queue_exact` replaced**: of any queue that meets `QueueExact`,
every state its capped offers and flushes reach owes at most the cap. -/
theorem QueueExact.reachable_bound {owed : B → Nat} {reads : Pty.Mode → ByteArray → ByteArray}
    (h : QueueExact empty offer enqueue advance owed pending reads) {b : B}
    (reached : InputReach empty offer advance cap b) : owed b ≤ cap := by
  obtain ⟨ops, hops⟩ := reached.runs (pending := pending)
  have bound := (h cap ops .empty).2.2.2.1
  rwa [hops] at bound

end Linger.Session.Buf
