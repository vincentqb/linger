module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Formats
public import Linger.Session.WorldSpec
public import Os.WorldSpec

public section

namespace Linger.Session

theorem Event.ends_isSome (ev : Event) (seen seen' : Bool) :
    (ev.ends seen).isSome = (ev.ends seen').isSome := by cases ev <;> rfl

theorem trace_snoc {S E F : Type} (step : S → E → S × List F) (s : S) (pre : List E) (ev : E) :
    (trace step s (pre ++ [ev])).1 = (step (trace step s pre).1 ev).1 := by
  induction pre generalizing s with
  | nil => rfl
  | cons e pre ih => exact ih _

theorem trace_append {S E F : Type} (step : S → E → S × List F) (s : S) (pre post : List E) :
    trace step s (pre ++ post) =
      ((trace step (trace step s pre).1 post).1,
        (trace step s pre).2 ++ (trace step (trace step s pre).1 post).2) := by
  induction pre generalizing s with
  | nil => simp [trace]
  | cons e pre ih => simp [trace, ih, List.append_assoc]

theorem reach_snoc {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre : List Event) (ev : Event) :
    reach boot load step o (pre ++ [ev]) =
      (reach boot load step o pre).map fun s => (step s ev).1 := by
  unfold reach
  cases o.start boot load <;> simp [trace_snoc]

theorem reach_append {V S W F : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre rest : List Event) :
    reach boot load step o (pre ++ rest) =
      (reach boot load step o pre).map fun s => (trace step s rest).1 := by
  unfold reach
  cases o.start boot load <;> simp [trace_append]

theorem reach_boot {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (vt : V)
    (fields metadata : List (String × String)) (pre : List Event) :
    reach boot load step (.boot vt fields metadata) pre =
      some (trace step (boot vt fields metadata) pre).1 := rfl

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

private theorem infix_of_mem_flatMap {α β : Type} {f : α → List β} {l : List α} {a : α}
    (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem h
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  exact List.infix_append _ _ _

theorem Ending.effects_of {Plan : Type} (ev : Event) (peers : List Peer)
    (flush : List (Effect Plan)) {e : Ending} {keep : Bool}
    (ends : ev.ends (peers.any (·.attached)) = some (e, keep)) :
    Ending.effects ev peers flush =
      (ev.endsWith ++ flush ++
          (peers.filter fun c => c.attached || c.waiting).flatMap
            (fun c => e.told.map (Effect.send c.id)) ++
          peers.map (fun c => Effect.close c.id)) ++
        [.record e.record, if keep then .checkpoint else .dropCheckpoint, .exit] := by
  simp only [Ending.effects, ends]

theorem Ending.front_quiet {Plan : Type} (ev : Event) (peers : List Peer)
    (flush : List (Effect Plan)) (outputs : flush.all Effect.isOutput = true) (e : Ending) :
    ∀
      eff ∈
        ev.endsWith ++ flush ++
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
    | childExited o =>
      simp only [Event.endsWith, List.mem_singleton] at stop
      subst stop
      simp
    | signal n =>
      simp only [Event.endsWith, List.mem_singleton] at stop
      subst stop
      simp
    | _ => simp [Event.endsWith] at stop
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

theorem unending (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (quiet : (ev.ends true).isNone = true) : (step s ev).2.all (!·.final) = true := by
  have untouched := ((h.1 o pre ev).2 quiet).1
  rwa [reached] at untouched

theorem untold (h : EndingProtocol boot load step peers terminal) (vt : V)
    (fields metadata : List (String × String)) {pre : List Event}
    (before : ∀ e ∈ pre, (e.ends true).isNone) (ev : Event) (quiet : (ev.ends true).isNone = true) :
    (step (trace step (boot vt fields metadata) pre).1 ev).2.all (!·.tells) = true :=
  ((h.1 (.boot vt fields metadata) pre ev).2 quiet).2 before

theorem unending_not_mem (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) (ev : Event)
    (quiet : (ev.ends true).isNone = true) :
    (∀ r, Effect.record r ∉ (step s ev).2) ∧
      Effect.finalScreen ∉ (step s ev).2 ∧ Effect.exit ∉ (step s ev).2 := by
  have all := List.all_eq_true.mp (h.unending reached ev quiet)
  exact
    ⟨fun r mem => by simpa [Effect.final] using all _ mem, fun mem => by
      simpa [Effect.final] using all _ mem, fun mem => by simpa [Effect.final] using all _ mem⟩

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

theorem final_screen (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) :
    (Effect.finalScreen ∈ (step s ev).2 ↔ ∃ o, ev = .childExited o) ∧
      ∀ o, ∃ rest, (step s (.childExited o)).2 = .finalScreen :: rest := by
  have own (o : Outcome) : ∃ rest, (step s (.childExited o)).2 = .finalScreen :: rest := by
    obtain ⟨effects, -⟩ := h.ending reached unended (.childExited o) rfl
    exact
      ⟨_,
        effects.trans
          (by
            simp only [Ending.effects, Event.ends, Event.endsWith]; rfl)⟩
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
        | childExited o =>
          simp only [Event.endsWith, List.mem_singleton] at stop
          cases stop
        | signal n =>
          simp only [Event.endsWith, List.mem_singleton] at stop
          cases stop
        | _ => simp [Event.endsWith] at stop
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

theorem ending_order (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) (e : Ending) (keep : Bool)
    (ends : ev.ends ((peers s).any (·.attached)) = some (e, keep)) :
    ∃ rest, (step s ev).2 = ev.endsWith ++ rest := by
  have ending? : (ev.ends true).isSome = true := by
    rw [← Event.ends_isSome ev ((peers s).any (·.attached)) true, ends]
    rfl
  obtain ⟨effects, -⟩ := h.ending reached unended ev ending?
  rw [effects, Ending.effects_of ev (peers s) _ ends]
  exact
    ⟨_, by
      simp only [List.append_assoc]; rfl⟩

theorem signal_saves (h : EndingProtocol boot load step peers terminal) {o : Origin V}
    {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (n : UInt8) :
    ∃ front,
      (step s (.signal n)).2 = .hangUp :: front ++ [.record (.saved n), .checkpoint, .exit] ∧
        Effect.dropCheckpoint ∉ front ∧
        (∀ c ∈ peers s,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved n) ∈ front) ∧
        terminal (step s (.signal n)).1 = terminal s := by
  obtain ⟨-, heard⟩ := h.ended_reports reached unended (.signal n)
  obtain ⟨front₀, shape, -, dropped, told, kept⟩ := heard (.saved n) true rfl
  obtain ⟨rest, first⟩ := h.ending_order reached unended (.signal n) (.saved n) true rfl
  cases front₀ with
  | nil =>
    rw [shape] at first
    cases first
  | cons x front =>
    rw [shape] at first
    obtain ⟨rfl, -⟩ := List.cons.inj first
    refine
      ⟨front, shape, fun mem => dropped (List.mem_cons_of_mem _ mem), fun c member listening => ?_,
        kept⟩
    have saved : Effect.send c.id (.saved n) ∈ Effect.hangUp :: front :=
      (told c member listening).subset (by simp [Ending.told])
    rcases List.mem_cons.mp saved with same | mem
    · cases same
    · exact mem

end EndingProtocol

theorem Kill.only_eq {Plan : Type} {id : Nat} {effs : List (Effect Plan)}
    (h : Kill.only id effs = true) : effs = [.stopProgram, .close id] := by
  unfold Kill.only at h
  split at h
  · rw [beq_iff_eq.mp h]
  · cases h

@[expose]
def StopsExactly.Everywhere {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (terminal : S → T) (stop : Bool → Stop.Ask)
    (ended : Bool → Outcome → Event) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
    (gone : UInt32 → Nat → Nat → Bool),
    Signal.Ends gone →
      ∀ (member reaches : Nat → Nat → Bool),
        Os.Signal.Group member reaches →
          StopsExactly boot load step client? terminal stop ended o pre ev id m gone member reaches

namespace StopsExactly.Everywhere

variable {V S W T Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {client? : S → Nat → Option Peer} {terminal : S → T} {stop : Bool → Stop.Ask}
  {ended : Bool → Outcome → Event}

theorem at_state (h : StopsExactly.Everywhere boot load step client? terminal stop ended)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) (id : Nat) (m : Wire.Msg) :
    (!((step s ev).2.any Effect.stops) || ev.kills (client? s)) = true ∧
      (!((step s ev).2.any Effect.hangsUp) || ev.stopsDaemon) = true ∧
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
  simp only [reached, Option.all_some, Bool.and_eq_true] at stops saves heeded closes
  simp only [reach_snoc, reached, Option.map_some] at opened closed
  refine
    ⟨stops.1, stops.2, by simpa only [Bool.and_eq_true] using saves, fun unended kills => ?_,
      fun kills => ?_, closes, Option.some.inj closed⟩
  · rw [unended, kills, Bool.not_true, Bool.false_or, Bool.false_or] at heeded
    exact heeded
  · have kept := Option.some.inj opened
    rw [kills] at kept
    exact kept

theorem kill_stops (h : StopsExactly.Everywhere boot load step client? terminal stop ended)
    {F : Type} (fieldList : S → F)
    (fields :
      ∀ o pre s, reach boot load step o pre = some s → ∀ ev, fieldList (step s ev).1 = fieldList s)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (id : Nat) {c : Peer} (hc : client? s id = some c)
    (writable : c.mode = .writable) :
    (step s (.msg id .kill)).2 = [.stopProgram, .close id] ∧
      terminal (step s (.msg id .kill)).1 = terminal s ∧
      fieldList (step s (.msg id .kill)).1 = fieldList s := by
  obtain ⟨-, -, -, heeded, opened, -, -⟩ := h.at_state reached (.msg id .kill) id .kill
  have kills : (Event.msg id .kill).kills (client? s) = true := by
    simp [Event.kills, hc, Kill.reached, writable]
  exact ⟨Kill.only_eq (heeded unended kills), opened kills, fields o pre s reached _⟩

theorem force_clean (h : StopsExactly.Everywhere boot load step client? terminal stop ended)
    (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone) (member reaches : Nat → Nat → Bool)
    (group : Os.Signal.Group member reaches) (program : Nat) (alive : List Nat)
    (members : ∀ pid ∈ alive, member program pid = true) :
    stop = Stop.askOf ∧
      ended = Event.programEnd ∧
      Stop.survivors (reaches program) gone Os.hangMs alive .force = [] := by
  obtain ⟨-, -, -, -, -, -, asks, tells, clean⟩ :=
    h (.handed []) [] (.tick 0) 0 .info gone ends member reaches group program alive
      (List.all_eq_true.mpr members)
  refine ⟨funext asks, funext fun killed => funext (tells killed), ?_⟩
  rw [asks true] at clean
  exact clean

end StopsExactly.Everywhere

namespace Driver

variable {S Plan World : Type}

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

theorem settle_exited {m : Type → Type} [Monad m] [LawfulMonad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (exited : r.exiting = true) (events : List Event) :
    events.foldlM (settle step execute) r = pure r := by
  induction events with
  | nil => rfl
  | cons ev rest ih => rw [List.foldlM_cons, settle.eq_def, ite_eq_left exited, pure_bind, ih]

theorem any_exits {effs : List (Effect Plan)} :
    effs.any Effect.exits = true ↔ Effect.exit ∈ effs := by
  induction effs with
  | nil => simp
  | cons eff rest ih => cases eff <;> simp_all [Effect.exits]

theorem any_exits_false {effs : List (Effect Plan)} (stays : Effect.exit ∉ effs) :
    effs.any Effect.exits = false := by
  cases asks : effs.any Effect.exits
  · rfl
  · exact absurd (any_exits.mp asks) stays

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

theorem performs_success (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff))
    (succeeds : ∀ st w eff, (execute st w eff).run.2 = success eff) (st : S) (world : World)
    (effs : List (Effect Plan)) :
    (performs execute st world effs).run =
      (effs.foldl (fun world eff => (execute st world eff).run.1) world, []) := by
  rw [performs_id]
  suffices
    ∀ acc : World × List Event,
      effs.foldl
          (fun acc eff =>
            ((execute st acc.1 eff).run.1, acc.2 ++ feedback eff (execute st acc.1 eff).run.2))
          acc =
        (effs.foldl (fun world eff => (execute st world eff).run.1) acc.1, acc.2)
    by simpa using this (world, [])
  intro acc
  induction effs generalizing acc with
  | nil => simp
  | cons eff rest ih =>
    rw [List.foldl_cons, ih, succeeds]
    have fed : feedback eff (success eff) = [] := by cases eff <;> rfl
    simp [fed]

def settleOnce (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (r : Result S World)
    (ev : Event) : Result S World × List Event :=
  ({  st := (step r.st ev).1
      world := (performs execute (step r.st ev).1 r.world (step r.st ev).2).run.1
      exiting := (step r.st ev).2.any Effect.exits },
    (performs execute (step r.st ev).1 r.world (step r.st ev).2).run.2.filter
      (eventDepth · < eventDepth ev))

inductive Settles (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) :
    Result S World → List Event → Result S World → Prop
  | idle (r : Result S World) : Settles step execute r [] r
  |
  stopped (r : Result S World) (events : List Event) (exited : r.exiting = true) :
    Settles step execute r events r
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

theorem exited_eq {r out : Result S World} {events : List Event}
    (h : Settles step execute r events out) (exited : r.exiting = true) : out = r := by
  cases h with
  | idle => rfl
  | stopped => rfl
  | next running _ => simp_all

theorem append {r mid out : Result S World} {first rest : List Event}
    (h : Settles step execute r first mid) (h' : Settles step execute mid rest out) :
    Settles step execute r (first ++ rest) out := by
  induction h with
  | idle => exact h'
  | stopped r events exited =>
    rw [h'.exited_eq exited]
    exact .stopped r _ exited
  | next running _ ih => exact .next running (by simpa [List.append_assoc] using ih h')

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

theorem spec_settles (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)) (r : Result S World)
    (events : List Event) : Settles step execute r events (spec step execute r events).run :=
  Settles.foldlM events (fun ev _ r => settle_settles step execute r ev) r

namespace Settles

variable {step : S → Event → S × List (Effect Plan)}
  {execute : S → World → (eff : Effect Plan) → Id (World × Reply eff)}

theorem refines (succeeds : ∀ st w eff, (execute st w eff).run.2 = success eff)
    {r out : Result S World} {events : List Event} (h : Settles step execute r events out)
    (running : r.exiting = false) :
    ∃ handled exits,
      Handles step r.st events handled exits ∧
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
    have performed := performs_success execute succeeds (step r.st ev).1 r.world (step r.st ev).2
    by_cases asks : Effect.exit ∈ (step r.st ev).2
    · have exited : (settleOnce step execute r ev).1.exiting = true := any_exits.mpr asks
      rw [later.exited_eq exited]
      refine ⟨[ev], true, .exit _ _ _ asks, rfl, ?_, exited⟩
      simp [settleOnce, performed, trace, withState, List.foldl_map]
    · have fed : (settleOnce step execute r ev).2 = [] := by simp [settleOnce, performed]
      obtain ⟨handled, exits, handles, hst, hworld, hexits⟩ := ih (any_exits_false asks)
      rw [fed, List.nil_append] at handles
      refine ⟨ev :: handled, exits, .next _ _ _ _ _ asks handles, hst, ?_, hexits⟩
      rw [hworld]
      simp only [settleOnce, performed, trace, withState, List.foldl_append, List.foldl_map]

theorem alive {P : S → Prop} (closed : ∀ s ev, P s → Effect.exit ∉ (step s ev).2 → P (step s ev).1)
    (stays : ∀ s ev, P s → eventDepth ev < 1 → Effect.exit ∉ (step s ev).2) {r out : Result S World}
    {events : List Event} (h : Settles step execute r events out) (start : P r.st)
    (running : r.exiting = false) (shallow : ∀ ev ∈ events, eventDepth ev < 1) :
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

end Settles

end Driver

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
  {peers : S → List Peer} {terminal : S → T}
  {D :
    ∀ {m : Type → Type} [Monad m] {World : Type},
      (S → World → (eff : Effect Plan) → m (World × Driver.Reply eff)) →
        Driver.Result S World → List Event → m (Driver.Result S World)}

theorem exit_iff (protocol : EndingProtocol boot load step peers terminal) {o : Origin V} {s : S}
    (reached : ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s) (ev : Event) :
    Effect.exit ∈ (step s ev).2 ↔ (ev.ends true).isSome := by
  obtain ⟨pre, unended, reached⟩ := reached
  rw [(protocol.ended_reports reached unended ev).1, Event.ends_isSome ev _ true]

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

theorem refines (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff))
    (succeeds : ∀ st w eff, (execute st w eff).2 = Driver.success eff) (r : Driver.Result S World)
    (events : List Event) (running : r.exiting = false) :
    ∃ handled exits,
      Driver.Handles step r.st events handled exits ∧
        (D execute r events).st = (trace step r.st handled).1 ∧
        (D execute r events).world =
          (trace (Driver.withState step) r.st handled).2.foldl
            (fun world (asked : S × Effect Plan) => (execute asked.1 world asked.2).1) r.world ∧
        (D execute r events).exiting = exits := by
  have model : D execute r events = Driver.spec step execute r events := h execute r events
  rw [model]
  exact (Driver.spec_settles step execute r events).refines succeeds running

theorem feedback_alive (protocol : EndingProtocol boot load step peers terminal)
    (h : Driver.Performs step D)
    (execute : S → World → (eff : Effect Plan) → Id (World × Driver.Reply eff)) {o : Origin V}
    {pre : List Event} (r : Driver.Result S World)
    (reached : reach boot load step o pre = some r.st) (unended : Trace.unended pre = true)
    (events : List Event) (running : r.exiting = false)
    (failures : ∀ ev ∈ events, ∃ id, ev = .closed id) : (D execute r events).exiting = false := by
  have model : D execute r events = Driver.spec step execute r events := h execute r events
  rw [model]
  refine
    (Driver.spec_settles step execute r events).alive (P := fun s =>
      ∃ pre, Trace.unended pre = true ∧ reach boot load step o pre = some s)
      (fun _ ev reached stays => reached_step protocol reached ev stays)
      (fun s ev reached shallow asks => ?_) ⟨pre, unended, reached⟩ running fun ev mem => ?_
  · have ending? := (exit_iff protocol reached ev).mp asks
    cases ev with
    | closed _ => simp [Event.ends] at ending?
    | _ => exact absurd shallow (Nat.lt_irrefl 1)
  · obtain ⟨_, rfl⟩ := failures ev mem
    exact Nat.zero_lt_one

end Driver.Performs

theorem Rights.read_watcher :
    ∀ msgs : List Wire.Msg, Rights.read ⟨true, .readOnly⟩ msgs = ⟨true, .readOnly⟩
  | [] => rfl
  | m :: rest => by cases m <;> simp [Rights.read, Rights.read_watcher rest]

theorem Rights.after_inert (client? : Nat → Option Peer) (id : Nat) (m : Wire.Msg)
    (inert : Rights.inert (client? id) = true) :
    (Rights.after client? (.msg id m) id).all Rights.watcher = true := by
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

theorem Effect.only_cases {Plan : Type} {id : Nat} {eff : Effect Plan}
    (h : Effect.only id eff = true) :
    (∃ m, eff = .send id m) ∨ eff = .close id ∨ eff = .checkpoint := by
  cases eff <;> simp_all [Effect.only]

theorem Size.next_eq {size p : Nat × Nat} {cols rows : UInt32}
    (h : Size.next size cols rows = some p) :
    p = (Terminal.Vt.clampDim cols.toNat, Terminal.Vt.clampDim rows.toNat) := by
  unfold Size.next at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

theorem Size.sizes_dims {c : Peer} (h : Size.sizes c = true) : c.cols ≠ 0 ∧ c.rows ≠ 0 := by
  simp only [Size.sizes, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem Size.ask_sized {roster : List Peer} {c : Peer} {fresh : Bool} {size p : Nat × Nat}
    {m : Wire.Msg} {c' : Peer} {fresh' : Bool}
    (h : Size.ask roster c fresh size m = some (some p, c', fresh')) :
    ∃ width height,
      ((∃ mode, m = .attach mode width height) ∨
          m = .resize width height ∨ m = .typed ∧ width = c.cols ∧ height = c.rows) ∧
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
  | typed =>
    simp only [Size.ask] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨next, -⟩ := h
      split at next
      · rename_i sizes
        obtain ⟨w, hh⟩ := Size.sizes_dims sizes
        exact ⟨c.cols, c.rows, .inr (.inr ⟨rfl, rfl, rfl⟩), w, hh, Size.next_eq next⟩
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

theorem Size.owner_mem {roster : List Peer} {c : Peer} (h : Size.owner roster = some c) :
    c ∈ roster ∧ Size.sizes c = true := (Size.owner_fold none h).resolve_left (by simp)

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

theorem Size.owed_sized (client? : Nat → Option Peer) (roster : List Peer) (size p : Nat × Nat)
    (ev : Event) (h : p ∈ Size.owed client? roster size ev) :
    (∃ id c,
        client? id = some c ∧
          ∃ m,
            ev = .msg id m ∧
              ∃ width height,
                ((∃ mode, m = .attach mode width height) ∨
                    m = .resize width height ∨ m = .typed ∧ width = c.cols ∧ height = c.rows) ∧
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
      cases asked : Size.ask roster c false size m with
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
  {size : S → Nat × Nat} {wake : S → Option Nat} {live : V → Prop}

theorem at_state (h : WritersOnly boot load step client? roster terminal size wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) (id : Nat) (m : Wire.Msg) :
    (!Rights.inert (client? s id) ||
          (step s (.msg id m)).2.all (Effect.only id) &&
            (step s (.malformed id)).2.all (Effect.only id)) =
        true ∧
      (client? s id).all
          (fun _ => !Unknown.is m || (step s (.msg id m)).2 == [Unknown.refusal id]) =
        true ∧
      (client? (step s ev).1 id).map Rights.of = Rights.after (client? s) ev id ∧
      ((roster (step s ev).1).map (·.id)).isSublist ((roster s).map (·.id) ++ ev.joins) = true ∧
      (step s ev).2.filterMap Effect.ptySize =
        (bif Trace.unended pre then Size.owed (client? s) (roster s) (size s) ev else []) ∧
      (!Trace.unended pre ||
          Size.records (client? s) (roster s) (size s) (roster (step s ev).1) ev) =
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

theorem sized_at (h : WritersOnly boot load step client? roster terminal size wake live)
    {o : Origin V} (holds : o.holds live) {pre : List Event} {s : S}
    (reached : reach boot load step o pre = some s) (ev : Event) :
    size (step s ev).1 =
      bif Trace.unended pre then Size.after (client? s) (roster s) (size s) ev else size s := by
  have sized := (h o pre ev 0 .info).2.1 holds
  simp only [reached, Option.all_some] at sized
  exact beq_iff_eq.mp sized

theorem readonly (h : WritersOnly boot load step client? roster terminal size wake live) {F : Type}
    (fieldList : S → F)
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
      exact Rights.after_inert (client? s) id m inert
    obtain ⟨same, kept', effects⟩ := ih next inert'
    simp only [inert, Bool.not_true, Bool.false_or, Bool.and_eq_true] at only
    refine
      ⟨same.trans (kept (by simp [inert])), kept'.trans (fields o pre s reached _), fun eff mem =>
        ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact Effect.only_cases ((List.all_eq_true.mp only.1) eff mem)
    · exact effects eff mem

theorem attach_mode (h : WritersOnly boot load step client? roster terminal size wake live)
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

theorem resize_mode (h : WritersOnly boot load step client? roster terminal size wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (id : Nat) {c : Peer} {cols rows : UInt32} (hc : client? s id = some c) :
    (client? (step s (.msg id (.resize cols rows))).1 id).map (·.mode) = some c.mode := by
  obtain ⟨-, -, rights, -, -, -, -, -⟩ := h.at_state reached (.msg id (.resize cols rows)) id .info
  simp only [Rights.after, beq_self_eq_true, ↓reduceIte, hc, Option.map_some, Rights.read] at rights
  have modes := congrArg (Option.map Rights.mode) rights
  simpa [Option.map_map, Function.comp_def, Rights.of] using modes

theorem resizes_sized (h : WritersOnly boot load step client? roster terminal size wake live)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) (cols rows : UInt32) (resized : Effect.resizePty cols rows ∈ (step s ev).2) :
    0 < cols ∧
      0 < rows ∧
      Trace.unended pre = true ∧
      (cols.toNat, rows.toNat) ∈ Size.owed (client? s) (roster s) (size s) ev := by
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
    rcases Size.owed_sized (client? s) (roster s) (size s) _ _ mem with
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

theorem unknown_refused (h : WritersOnly boot load step client? roster terminal size wake live)
    {F : Type} (fieldList : S → F)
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

theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons a r ih =>
    rw [List.reverse_cons]
    exact snoc _ a ih

namespace ScreenIsOutput

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)} {screen : S → V}
  {scanner : S → Terminal.Mediation.Scan} {feed : V → List UInt8 → V} {resize : V → Nat → Nat → V}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}

theorem at_state (h : ScreenIsOutput boot load step screen scanner feed resize mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) :
    (screen (step s ev).1, scanner (step s ev).1) =
      Mediated.after feed resize mediate (screen s, scanner s) (step s ev).2 ev := by
  have k := h.1 o pre ev
  rw [reach_snoc, reached] at k
  exact Option.some.inj k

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
  | checkpointSaved w => exact .inr ⟨(step s (.checkpointSaved w)).2.filterMap Effect.ptySize, e⟩
  | checkpointLate => exact .inr ⟨(step s .checkpointLate).2.filterMap Effect.ptySize, e⟩
  | notified d => exact .inr ⟨(step s (.notified d)).2.filterMap Effect.ptySize, e⟩

end ScreenIsOutput

theorem Effect.filterMap_pty_filter {Plan : Type} (effs : List (Effect Plan)) :
    (effs.filter (·.pty?.isSome)).filterMap Effect.pty? = effs.filterMap Effect.pty? := by
  induction effs with
  | nil => rfl
  | cons e rest ih => cases h : e.pty? <;> simp [h, ih]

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
  {scanner : S → Terminal.Mediation.Scan} {modes : V → Terminal.Vt.Modes}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}

theorem at_unended (h : HearsExactly boot load step client? roster screen scanner modes mediate)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) (ev : Event) :
    (step s ev).2.filterMap Effect.pty? =
      Hears.owed mediate (modes (screen s)).focusEvents (client? s) (roster s) (screen s, scanner s)
        ev := by
  rw [(h o pre s reached).1 ev, unended, ite_eq_left rfl]

theorem attach_focus (h : HearsExactly boot load step client? roster screen scanner modes mediate)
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
  simp only [Hears.owed, hc, Option.elim_some, Hears.said, Rights.of]
  rcases Bool.eq_false_or_eq_true c.attached with attached | attached <;> cases mode <;>
    cases (modes (screen s)).focusEvents <;>
    cases Hears.others (roster s) id <;>
    simp [focusIn, attached]

end HearsExactly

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

theorem Size.ask_attach {roster : List Peer} {c : Peer} {fresh : Bool} {size : Nat × Nat}
    {mode : Mode} {w h' : UInt32} {next : Option (Nat × Nat)} {c' : Peer} {fresh' : Bool}
    (un : c.attached = false)
    (h : Size.ask roster c fresh size (.attach mode w h') = some (next, c', fresh')) :
    (next = none ∨ ∃ cols rows : UInt32, Size.next size cols rows = next) ∧ c'.attached = true := by
  simp only [Size.ask, un, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hn, rfl, -⟩ := h
  refine ⟨?_, rfl⟩
  subst hn
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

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

theorem Effect.ptySize_filter {Plan : Type} (effs : List (Effect Plan)) :
    effs.filterMap Effect.ptySize = (effs.filter (·.resizes)).filterMap Effect.ptySize := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    cases e
    case resizePty cols rows => exact congrArg (_ :: ·) ih
    all_goals exact ih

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
  {scanner : S → Terminal.Mediation.Scan} {cols rows : V → Nat} {resize : V → Nat → Nat → V}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}
  {finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan} {start : V → Plan}
  {screenText historyText : V → List UInt8}

theorem attach_repaint {vfeed : V → List UInt8 → V}
    (screened : ScreenIsOutput boot load step screen scanner vfeed resize mediate)
    (h :
      ClientsSeeScreen boot load step client? roster screen scanner cols rows resize mediate finish
        start screenText historyText)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (unended : Trace.unended pre = true) {id : Nat} {c : Peer} {mode : Mode} {w h' : UInt32}
    (hc : client? s id = some c) (fresh : c.attached = false) :
    ∃ pty after,
      (step s (.msg id (.attach mode w h'))).2 =
          pty ++
            Effect.replay id (start (screen (step s (.msg id (.attach mode w h'))).1)) :: after ∧
        ∀ eff ∈ pty,
          eff.pty?.isSome = true ∨
            (∃ cols rows, eff = .resizePty cols rows) ∨ eff.restarts = true ∨ eff.sizes = true := by
  obtain ⟨owed, leads, -, -, -, -⟩ :=
    h o pre s reached (.msg id (.attach mode w h')) id (.attach mode w h') []
  have first : Repaint.first (client? s id) (.attach mode w h') = true := by
    simp [Repaint.first, hc, fresh]
  have led := leads first
  cases hask :
    Size.ask (roster s) c false (cols (screen s), rows (screen s)) (.attach mode w h') with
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
    have drop :
      ∀ {p : Effect Plan → Bool} {l : List (Effect Plan)} {x : Effect Plan},
        x ∈ l → p x = false → x ∈ l.dropWhile p := by
      intro p l x mem hp
      rw [← List.takeWhile_append_dropWhile (p := p) (l := l), List.mem_append] at mem
      refine mem.resolve_left fun m => ?_
      have := List.all_eq_true.mp List.all_takeWhile x m
      simp [hp] at this
    cases hs : eff.resizes
    · cases hr : eff.restarts
      · cases hf : eff.pty? == some focusIn
        · exact .inr (.inr (.inr (List.all_eq_true.mp led eff (drop (drop (drop mem hs) hr) hf))))
        · left
          simp only [beq_iff_eq] at hf
          simp [hf]
      · exact .inr (.inr (.inl rfl))
    · right
      left
      cases eff with
      | resizePty cols rows => exact ⟨cols, rows, rfl⟩
      | _ => simp [Effect.resizes] at hs

theorem output_delivered {vfeed : V → List UInt8 → V} {modes : V → Terminal.Vt.Modes}
    (screened : ScreenIsOutput boot load step screen scanner vfeed resize mediate)
    (hears : HearsExactly boot load step client? roster screen scanner modes mediate)
    (h :
      ClientsSeeScreen boot load step client? roster screen scanner cols rows resize mediate finish
        start screenText historyText)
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
  have leads := (hears o pre s reached).2 chunk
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

namespace Bounds

variable {V S W Plan : Type} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Event → S × List (Effect Plan)}
  {fields : S → List (String × String)} {nextTick : S → Option Nat}

theorem one_reply (h : Bounds boot load step fields nextTick) {o : Origin V} {evs : List Event}
    {s : S} (reached : reach boot load step o evs = some s) (id : Nat) (m : Wire.Msg) :
    ((step s (.msg id m)).2.all (!·.rendered) ∨
        ∃ pre frames post,
          (step s (.msg id m)).2 = pre ++ frames ++ Effect.send id .done :: post ∧
            frames.all (·.rendered) ∧ (pre ++ post).all (!·.rendered)) ∧
      ((step s (.msg id m)).2.filter (·.resizes)).length ≤ 1 := (h o evs s reached).2.2.1 id m

theorem settles (h : Bounds boot load step fields nextTick) {o : Origin V} {evs : List Event}
    {s : S} (reached : reach boot load step o evs = some s) (now t₁ : Nat)
    (h₁ : nextTick (trace step s [.tick now]).1 = some t₁) :
    nextTick (trace step s [.tick now, .tick t₁]).1 = none := (h o evs s reached).2.2.2 now t₁ h₁

end Bounds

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
  {infoFields : S → List (String × String)} {handoffSave : S → W → Option (List UInt8)}
  {handoffPack : S → W → Option ByteArray} {handoffUnpack : ByteArray → Option (S × W)}
  {screen : S → V} {store : Checkpoint.Store V} {init : Nat → Nat → V} {vtFeed : V → List UInt8 → V}
  {resize : V → Nat → Nat → V} {quiesce fit : V → V} {decodable : V → Prop}
  {afterSave : List UInt8 → Option (List UInt8)}

theorem decodable_of_loaded
    (h :
      FormatsRoundTrip codec boot load step infoFields handoffSave handoffPack handoffUnpack screen
        store init vtFeed resize quiesce fit decodable afterSave)
    {b : ByteArray} {c : Checkpoint.Ckpt V} (loaded : store.load b = some c) : decodable c.vt :=
  (h.2.2.2.2.2.2.2.2.1 b c loaded).1

theorem infoFields_wire
    (h :
      FormatsRoundTrip codec boot load step infoFields handoffSave handoffPack handoffUnpack screen
        store init vtFeed resize quiesce fit decodable afterSave)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s) :
    ("wire", toString Wire.protocol) ∈ infoFields s := (h.2.2.1 o pre s reached).1

theorem handoff_versioned
    (h :
      FormatsRoundTrip codec boot load step infoFields handoffSave handoffPack handoffUnpack screen
        store init vtFeed resize quiesce fit decodable afterSave)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (w : W) (v : Nat) (rest : List UInt8) :
    Handoff.version ∈ Handoff.formats ∧
      (handoffSave s w).all (Handoff.headed Handoff.version) = true ∧
      (v ∉ Handoff.formats → v < 256 → load (Handoff.header v ++ rest) = none) :=
  ⟨by decide, (h.2.2.1 o pre s reached).2 w, h.2.2.2.2.2.1 v rest⟩

theorem handoff_screen
    (h :
      FormatsRoundTrip codec boot load step infoFields handoffSave handoffPack handoffUnpack screen
        store init vtFeed resize quiesce fit decodable afterSave)
    {v : Nat} (read : v ∈ Handoff.formats) {b rest : List UInt8} {r : S × W}
    (loaded : load (Handoff.header v ++ Handoff.count b.length ++ b ++ rest) = some r) :
    (store.load ⟨b.toArray⟩).map (·.vt) = some (quiesce (screen r.1)) :=
  h.2.2.2.2.2.2.1 v b rest r read loaded

theorem loadBytes_resave
    (h :
      FormatsRoundTrip codec boot load step infoFields handoffSave handoffPack handoffUnpack screen
        store init vtFeed resize quiesce fit decodable afterSave)
    {b : ByteArray} {c : Checkpoint.Ckpt V} (loaded : store.load b = some c) :
    store.load (store.save c) = some c := (h.2.2.2.2.2.2.2.2.1 b c loaded).2

theorem record_reads_back
    (h :
      FormatsRoundTrip codec boot load step infoFields handoffSave handoffPack handoffUnpack screen
        store init vtFeed resize quiesce fit decodable afterSave) :
    Record.ReadsBack store.writeRecord afterSave := h.2.2.2.2.2.2.2.2.2.2.2.2.2

end FormatsRoundTrip

end Linger.Session

namespace Linger.Session.Buf

inductive InputLife {B : Type} (empty : B) (offer : Nat → B → ByteArray → B × Bool)
    (advance : B → Nat → B) (pending : B → ByteArray) (cap : Nat) :
    ByteArray → ByteArray → B → Prop where
  | empty : InputLife empty offer advance pending cap .empty .empty empty
  |
  offer (accepted written : ByteArray) (b : B) (more : ByteArray) :
    InputLife empty offer advance pending cap accepted written b →
      InputLife empty offer advance pending cap
        (if (offer cap b more).2 then accepted else accepted ++ more) written (offer cap b more).1
  |
  advance (accepted written : ByteArray) (b : B) (n : Nat) :
    InputLife empty offer advance pending cap accepted written b →
      InputLife empty offer advance pending cap accepted (written ++ (pending b).extract 0 n)
        (advance b n)

variable {B : Type} {empty : B} {offer : Nat → B → ByteArray → B × Bool} {advance : B → Nat → B}
  {pending : B → ByteArray} {cap : Nat}

theorem run_offer (ops : List Op) (frame : ByteArray) :
    run empty offer advance pending cap (ops ++ [.offer frame]) =
      ((offer cap (run empty offer advance pending cap ops).1 frame).1,
        bif (offer cap (run empty offer advance pending cap ops).1 frame).2 then
          (run empty offer advance pending cap ops).2.1
        else (run empty offer advance pending cap ops).2.1 ++ frame,
        (run empty offer advance pending cap ops).2.2) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem run_flush (ops : List Op) (n : Nat) :
    run empty offer advance pending cap (ops ++ [.flush n]) =
      (advance (run empty offer advance pending cap ops).1 n,
        (run empty offer advance pending cap ops).2.1,
        (run empty offer advance pending cap ops).2.2 ++
          (pending (run empty offer advance pending cap ops).1).extract 0 n) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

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

theorem QueueExact.reachable_bound {Q : Queue} {reads : Pty.Mode → ByteArray → ByteArray}
    (h : QueueExact Q reads) {b : Q.B} (reached : InputReach Q.empty Q.offer Q.advance cap b) :
    Q.owed b ≤ cap := by
  obtain ⟨ops, hops⟩ := reached.runs (pending := Q.pending)
  have bound := (h cap ops .empty).2.2.2.2
  rwa [hops] at bound

end Linger.Session.Buf
