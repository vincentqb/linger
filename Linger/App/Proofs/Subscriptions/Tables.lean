module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Screen
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Json
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Table
import all Linger.Session.CoreCode.Wire
import all Linger.Session.Proofs.Wire

/-! # Subscriptions are exact: what a connection gets wrong of its tables

The refutations behind the kills of `subscriptions_exact` whose wrong part is linger's connection
with one way it steps a table made wrong (`Machine`): its request, its first and later looks, the
reads of its connection, that connection's parting, its flushes and its end. Each holds of a state
linger's connection reaches from a clean handshake, `session/table` and what followed it, which the
wrong connection reaches too, and of the event its kill gives. -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

/-! ## Runs a wrong connection steps as linger's -/

/-- **Two transitions that leave one state on each event of a run reach one state over it.** -/
theorem reach_along {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect} (evs : List Event)
    (agree : ∀ s, ∀ ev ∈ evs, (f s ev).1 = (g s ev).1) : reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [agree init ev (by simp)]
    exact ih _ fun s e mem => agree s e (by simp [mem])

/-- `initialized`, a notification, is read as its method and params, with no id. -/
theorem request?_initialized :
    ExactJSON.RPC.request? (notification "initialized" (.tableOf [])) =
      some (none, "initialized", .tableOf []) := notification_request? "initialized" []

/-- **`tableAsAttach` reaches over a clean handshake the state the step it wraps reaches.** -/
theorem tableAsAttach_handshake :
    reach State.init (tableAsAttach step) cleanHandshake =
      reach State.init step cleanHandshake := by
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [tableAsAttach, request?_initialize]
    rfl
  · simp only [tableAsAttach, request?_initialized]

/-- `answersOn` steps every state as the step it wraps does. -/
theorem answersOn_state {σ D : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option (Watch D)) (result : Api.Found → Shows → Value)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (answersOn o k watching result step s ev).1 = (step s ev).1 := by
  unfold answersOn
  repeat' split
  all_goals rfl

/-- `lookFlushes` steps every event but a look as the step it wraps does. -/
theorem lookFlushes_off {σ D : Type} (k : Watch.Kind) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .look = false) :
    lookFlushes k watching step s ev = step s ev := by
  unfold lookFlushes
  unfold Event.isOn at off
  split
  · next id occasion =>
      rw [occasion] at off
      simp at off
  · rfl

/-- `breakUnsettled` steps every state as the step it wraps does. -/
theorem breakUnsettled_state {σ D : Type} (watching : σ → Id → Option (Watch D))
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (breakUnsettled watching feed failed step s ev).1 = (step s ev).1 := by
  unfold breakUnsettled
  repeat' split
  all_goals rfl

/-- `tableFramingIgnored` steps every event but a read as the step it wraps does. -/
theorem tableFramingIgnored_off {σ D : Type} (watching : σ → Id → Option (Watch D))
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .read = false) :
    tableFramingIgnored watching feed failed step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

/-- `partedToTold` steps every event but a parting as the step it wraps does. -/
theorem partedToTold_off {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .parting = false) :
    partedToTold watching step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

/-- `stillQuiet` steps every event but a free writer as the step it wraps does. -/
theorem stillQuiet_off {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .flush = false) :
    stillQuiet watching step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

/-! ## What linger's connection reaches -/

/-- A grid of one row of no runs and one column, its cursor shown at its first cell, and of no
title. -/
def blankGrid : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }

/-- `blankGrid` with its cursor a column on. -/
def movedGrid : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨1, 0, true⟩, title := "" }

/-- **A table's first look opens it on the grid it found**, whose subscriber holds none yet, with a
link to its daemon that awaits nothing, and queues its turn. -/
theorem reach_tabled (grid : Table.Grid) :
    reach State.init step (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := grid }]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .table false 0 none grid {} {} (.near {}))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := grid }] =
        (cleanHandshake ++ [tableLine]) ++ [.tabled (.integer 2) { grid := grid }]
      from rfl,
    reach_append, reach_tabling]
  simp [reach, step, tabled, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue,
    Link.fresh]

/-- **A size an open table of this host's session hands its daemon awaits its daemon's
confirmation**: an `info` follows it, which confirms it once answered. -/
theorem reach_fenced :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid },
            sizing (.integer 3) (.integer 2) 1 1]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
               .table false 0 none blankGrid {} {}
                 (.near { fenced := [{ asker := .integer 3, keys := false }] }))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid },
            sizing (.integer 3) (.integer 2) 1 1] =
        (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) ++
          [sizing (.integer 3) (.integer 2) 1 1]
      from rfl,
    reach_append, reach_tabled]
  show (step _ (sizing (.integer 3) (.integer 2) 1 1)).1 = _
  rw [step_sizing_streams _ protocolVersion rfl (.integer 3) (.integer 2) 1 1 _ _ rfl]
  rfl

/-- **A free writer sends an open table's first frame**, after which its subscriber holds the
grid, and the table's turn is taken. -/
theorem reach_told :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2)]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .table false 1 (some blankGrid) blankGrid {} {} (.near {}))] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2)] =
        (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) ++
          [.flush (.integer 2)]
      from rfl,
    reach_append, reach_tabled]
  simp [reach, step, flushed, State.phase, State.watching, State.setWatch, State.dropTurn,
    Table.Grid.held]

/-- **A table's later look replaces the latest grid**, keeping what its subscriber holds. -/
theorem reach_retabled :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2) { grid := movedGrid }]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .table false 1 (some blankGrid) movedGrid {} {} (.near {}))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2) { grid := movedGrid }] =
        (cleanHandshake ++
            [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2)]) ++
          [.tabled (.integer 2) { grid := movedGrid }]
      from rfl,
    reach_append, reach_told]
  simp [reach, step, tabled, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]

/-- **A table's later look at which the history was erased waits for the next frame**, its
subscriber holding the latest grid. -/
theorem reach_erased :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2)
              { grid := blankGrid, passed := { history := { erase := true } } }]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
               .table false 1 (some blankGrid) blankGrid { history := { erase := true } } {}
                 (.near {}))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2)
              { grid := blankGrid, passed := { history := { erase := true } } }] =
        (cleanHandshake ++
            [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2)]) ++
          [.tabled (.integer 2) { grid := blankGrid, passed := { history := { erase := true } } }]
      from rfl,
    reach_append, reach_told]
  simp [reach, step, tabled, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]
  decide

/-- **A writer that sends no frame of a table whose subscriber holds the latest grid reaches the
states linger's connection reaches** over a table's first look, its first frame and a later look. -/
theorem reach_stillQuiet (look : Table.Look) :
    reach State.init (stillQuiet (D := Session.wire.D) State.watching step)
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2) look]) =
      reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2) look]) := by
  rw [show
      cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2) look] =
        ((cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) ++
            [.flush (.integer 2)]) ++
          [.tabled (.integer 2) look]
      from rfl]
  refine
    reach_then _ _ _ (reach_then _ _ _ ?_ ?_)
      (congrArg Prod.fst (stillQuiet_off State.watching step _ _ rfl))
  · exact
      reach_avoiding _ (Event.isOn .flush) (stillQuiet_off State.watching step) _
        (avoids_lines (o := .flush) rfl rfl _ rfl)
  · rw [reach_tabled]
    rfl

/-! ## The kills -/

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

/-- **`session/table` taken for `session/attach`** attaches to the session, where it should ask
for its table. -/
theorem SubscriptionsExact.rejects_tableAsAttach :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.tableAsAttach impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.tableAsAttach, impl] at held
  rw [tableAsAttach_handshake, reach_cleanHandshake] at held
  have attached :
    (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) attachLine).1 =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching false none)] } :
        StateRec) := by
    have opened := reach_attach
    rw [reach_append, reach_cleanHandshake] at opened
    exact opened
  have asked :
    (tableAsAttach step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
          (.received (.ok (request (.integer 2) "session/table" (Tabling.json ⟨"a", none⟩))))).1 =
      (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
          attachLine).1 := by
    show (tableAsAttach step _ tableLine).1 = _
    simp only [tableLine, tableAsAttach, request?_request]
    rfl
  obtain ⟨_, _, same⟩ :=
    ((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {} { grid := blankGrid }
          .done {} none {} (.near {}) [] ⟨"a", none⟩).1
      (.attaching false none) rfl
      (by
        rw [asked, attached]; rfl)
  cases same

/-- **A table's first look that sends its first frame at once** sends more than the answer to its
request. -/
theorem SubscriptionsExact.rejects_lookSends_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .tabling impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends (D := Session.wire.D) .tabling State.watching step) (g := step) _
      (lookSends_state .tabling State.watching step) _,
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, Session.wire, step, tabled, flushed,
    State.phase, State.setWatch, State.queueTurn, enqueue, Table.Grid.held] at leaf

/-- **A table's first look that also takes the state a flush leaves** takes the subscriber for told
of the grid it was not sent. -/
theorem SubscriptionsExact.rejects_lookFlushes_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookFlushes .tabling impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.lookFlushes, impl] at held
  rw [reach_avoiding (f := lookFlushes (D := Session.wire.D) .tabling State.watching step) (g :=
      step) _ (Event.isOn .look) (lookFlushes_off .tabling State.watching step) _
      (avoids_lines (o := .look) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.1
  simp [lookFlushes, Event.occasion?, State.watching, Watch.kind, Session.wire, step, tabled,
    flushed, State.phase, State.setWatch, State.queueTurn, enqueue, State.dropTurn,
    Table.Grid.held] at leaf

/-- **A read before a table's first look that answers its request** sends the answer, where it
should send nothing. -/
theorem SubscriptionsExact.rejects_answersOn_read_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .read .tabling impl json.result) json C Sc R colCount utf8s trim
        P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f :=
      answersOn (D := Session.wire.D) .read .tabling State.watching json.result step) (g := step) _
      (answersOn_state .read .tabling State.watching json.result step) _,
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.2.1
  simp [answersOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A read before a table's first look that keeps the state it had** keeps the decoder from what
it read. -/
theorem SubscriptionsExact.rejects_keepsOn_read_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .read .tabling impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .read .tabling State.watching step) (g :=
      step) _ (Event.isOn .read) (keepsOn_off .read .tabling State.watching step) _
      (avoids_lines (o := .read) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) brokenFrame ⟨"a", none⟩).2.1
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire, feed_broken] at leaf

/-- **A parting that carries a grid taken as a look at it** leaves the table writable. -/
theorem SubscriptionsExact.rejects_partedLook :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.partedLook impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.partedLook, impl] at held
  rw [reach_heard (f := partedLook step) (g := step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.1
  simp [partedLook, State.watching, Session.wire, step, tabled, State.phase, State.setWatch,
    State.queueTurn, enqueue, Link.fresh] at leaf

/-- **A parting before a table's first look that answers its request** sends the answer, where it
should send nothing. -/
theorem SubscriptionsExact.rejects_answersOn_parting_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .parting .tabling impl json.result) json C Sc R colCount utf8s
        trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f :=
      answersOn (D := Session.wire.D) .parting .tabling State.watching json.result step) (g := step)
      _ (answersOn_state .parting .tabling State.watching json.result step) _,
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.2.1
  simp [answersOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A parting before a table's first look that keeps the state it had** leaves the table
writable. -/
theorem SubscriptionsExact.rejects_keepsOn_parting_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .parting .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .parting .tabling State.watching step)
      (g := step) _ (Event.isOn .parting) (keepsOn_off .parting .tabling State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **The end of a table not yet opened that sends nothing** answers no request, where it should
answer its own. -/
theorem SubscriptionsExact.rejects_mutesOn_ending_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .ending .tabling State.watching step) (g :=
      step) _ (mutesOn_state .ending .tabling State.watching step) _,
    reach_tabling] at held
  have sent :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at sent

/-- **The end of a table not yet opened that keeps the state it had** keeps the table. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .tabling State.watching step) (g :=
      step) _ (Event.isOn .ending) (keepsOn_off .ending .tabling State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An open table's later look that sends its frame at once** sends something, where it should
send nothing. -/
theorem SubscriptionsExact.rejects_lookSends_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends (D := Session.wire.D) .table State.watching step) (g := step) _
      (lookSends_state .table State.watching step) _,
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := movedGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, Session.wire, step, tabled, flushed,
    State.phase, State.setWatch, State.queueTurn, enqueue, Table.Grid.held] at leaf

/-- **An open table's later look that keeps the state it had** keeps the grid it found before. -/
theorem SubscriptionsExact.rejects_keepsOn_look_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .look .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  have same :
    reach State.init (keepsOn (D := Session.wire.D) .look .table State.watching step)
        (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) =
      reach State.init step
        (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) :=
    reach_then (f := keepsOn (D := Session.wire.D) .look .table State.watching step) (g := step) _
      (cleanHandshake ++ [tableLine]) _
      (reach_heard (f := keepsOn (D := Session.wire.D) .look .table State.watching step) (g := step)
        _ (fun s r => keepsOn_off .look .table State.watching step s _ (isOn_received rfl rfl r))
        (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_tabling];
        simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire])
  rw [same, reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := movedGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire, blankGrid,
    movedGrid] at leaf

/-- **A read that breaks an open table's framing and answers no control** leaves the control its
link awaited unanswered. -/
theorem SubscriptionsExact.rejects_breakUnsettled :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.breakUnsettled impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.breakUnsettled, impl] at held
  rw [reach_states (f :=
      breakUnsettled (D := Session.wire.D) State.watching Session.wire.feed Session.wire.failed
        step)
      (g := step) _ (breakUnsettled_state State.watching Session.wire.feed Session.wire.failed step)
      _,
    reach_fenced] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {}
            (.near { fenced := [{ asker := .integer 3, keys := false }] }) brokenFrame
            ⟨"a", none⟩).2.2.1
        rfl).2.2.1
  simp [Session.wire, feed_broken, breakUnsettled, State.watching, Link.settle] at leaf

/-- **A read that breaks an open table's framing taken as a read of nothing** keeps the decoder
that did not break. -/
theorem SubscriptionsExact.rejects_tableFramingIgnored :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.tableFramingIgnored impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.tableFramingIgnored, impl] at held
  rw [reach_avoiding (f :=
      tableFramingIgnored (D := Session.wire.D) State.watching Session.wire.feed Session.wire.failed
        step)
      (g := step) _ (Event.isOn .read)
      (tableFramingIgnored_off State.watching Session.wire.feed Session.wire.failed step) _
      (avoids_lines (o := .read) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) brokenFrame ⟨"a", none⟩).2.2.1
        rfl).2.2.1
  simp [Session.wire, feed_broken, feed_nothing, tableFramingIgnored, State.watching, step,
    readAttach, State.phase, State.setWatch, Link.heard, Link.drained, Link.settle] at leaf

/-- **An open table's read that sends nothing** answers no control its daemon confirmed. -/
theorem SubscriptionsExact.rejects_mutesOn_read_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .read .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .read .table State.watching step) (g := step)
      _ (mutesOn_state .read .table State.watching step) _,
    reach_fenced] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {}
            (.near { fenced := [{ asker := .integer 3, keys := false }] })
            (Session.Wire.encode .done) ⟨"a", none⟩).2.2.1
        rfl).2.2.1
  simp [Session.wire, feed_frame .done (by simp [Session.Wire.Msg.Fits]), mutesOn, Event.occasion?,
    State.watching, Watch.kind, Link.heard, Session.Wire.Msg.ends] at leaf

/-- **An open table's read that keeps the state it had** keeps awaiting the control its daemon
confirmed. -/
theorem SubscriptionsExact.rejects_keepsOn_read_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .read .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .read .table State.watching step) (g :=
      step) _ (Event.isOn .read) (keepsOn_off .read .table State.watching step) _
      (avoids_lines (o := .read) rfl rfl _ rfl),
    reach_fenced] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {}
            (.near { fenced := [{ asker := .integer 3, keys := false }] })
            (Session.Wire.encode .done) ⟨"a", none⟩).2.2.1
        rfl).2.2.1
  simp [Session.wire, feed_frame .done (by simp [Session.Wire.Msg.Fits]), keepsOn, Event.occasion?,
    State.watching, Watch.kind, Link.heard, Session.Wire.Msg.ends] at leaf

/-- **An open table's parting that sends nothing** answers no control its link awaits. -/
theorem SubscriptionsExact.rejects_mutesOn_parting_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .parting .table impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .parting .table State.watching step) (g :=
      step) _ (mutesOn_state .parting .table State.watching step) _,
    reach_fenced] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {}
            (.near { fenced := [{ asker := .integer 3, keys := false }] }) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire, Link.settle] at leaf

/-- **An open table's parting that keeps the state it had** leaves the table writable. -/
theorem SubscriptionsExact.rejects_keepsOn_parting_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .parting .table impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .parting .table State.watching step) (g :=
      step) _ (Event.isOn .parting) (keepsOn_off .parting .table State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := movedGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A parting that carries no grid taken as one of the grid the subscriber holds** ends the table
on that grid, where it should end it on the latest. -/
theorem SubscriptionsExact.rejects_partedToTold :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.partedToTold impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
          .tabled (.integer 2) { grid := movedGrid }])
  simp only [Machine.partedToTold, impl] at held
  rw [reach_avoiding (f := partedToTold (D := Session.wire.D) State.watching step) (g := step) _
      (Event.isOn .parting) (partedToTold_off State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_retabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 1 (some blankGrid) movedGrid {}
            { grid := movedGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.1
  simp [partedToTold, State.watching, Session.wire, step, parted, State.phase, State.setWatch,
    State.queueTurn, enqueue, Link.drained, blankGrid, movedGrid] at leaf

/-- **An open table's flush that sends nothing** sends no frame of the grid its subscriber does
not hold. -/
theorem SubscriptionsExact.rejects_mutesOn_flush_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .flush .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .flush .table State.watching step) (g :=
      step) _ (mutesOn_state .flush .table State.watching step) _,
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An open table's flush that keeps the state it had** keeps the subscriber holding no grid
after its frame. -/
theorem SubscriptionsExact.rejects_keepsOn_flush_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .flush .table State.watching step) (g :=
      step) _ (Event.isOn .flush) (keepsOn_off .flush .table State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An open table's end that sends nothing** sends no last update. -/
theorem SubscriptionsExact.rejects_mutesOn_ending_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .ending .table State.watching step) (g :=
      step) _ (mutesOn_state .ending .table State.watching step) _,
    reach_tabled] at held
  have sent :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire, Link.settle] at sent

/-- **An open table's end that keeps the state it had** keeps the table. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .table State.watching step) (g :=
      step) _ (Event.isOn .ending) (keepsOn_off .ending .table State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A table's look taken as one at which nothing passed** opens the table with nothing waiting
for its first frame, where the history's erasure at the look should wait. -/
theorem SubscriptionsExact.rejects_passless :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.passless impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.passless, impl] at held
  rw [reach_heard (f := passless step) (g := step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_tabling] at held
  have erased :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid, passed := { history := { erase := true } } } .done {} none {}
            (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.1
  have cleared :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} (.near {}) [] ⟨"a", none⟩).2.1
        rfl).2.1
  obtain ⟨-, -, -, -, pending, -, -⟩ :=
    Watch.table.inj (Option.some.inj (erased.symm.trans cleared))
  exact absurd pending (by decide)

/-- **A writer that sends no frame of a table whose subscriber holds the latest grid** sends no
frame of the history's erasure at a later look. -/
theorem SubscriptionsExact.rejects_stillQuiet :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.stillQuiet impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
          .tabled (.integer 2) { grid := blankGrid, passed := { history := { erase := true } } }])
  simp only [Machine.stillQuiet, impl] at held
  rw [reach_stillQuiet, reach_erased] at held
  have quiet :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 1 (some blankGrid) blankGrid
            { history := { erase := true } } { grid := blankGrid } .done {} none {} (.near {}) []
            ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.1
  simp [stillQuiet, State.watching, Table.Passed.isEmpty] at quiet

end

end Linger.App.Serve
