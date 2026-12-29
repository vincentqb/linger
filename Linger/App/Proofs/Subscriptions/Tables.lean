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

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

theorem reach_along {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect} (evs : List Event)
    (agree : ∀ s, ∀ ev ∈ evs, (f s ev).1 = (g s ev).1) : reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [agree init ev (by simp)]
    exact ih _ fun s e mem => agree s e (by simp [mem])

theorem request?_initialized :
    ExactJSON.RPC.request? (notification "initialized" (.tableOf [])) =
      some (none, "initialized", .tableOf []) := notification_request? "initialized" []

theorem tableAsAttach_handshake :
    reach State.init (tableAsAttach step) cleanHandshake =
      reach State.init step cleanHandshake := by
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [tableAsAttach, request?_initialize]
    rfl
  · simp only [tableAsAttach, request?_initialized]

theorem answersOn_state {σ : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option Watch) (result : Api.Found → Shows → Value)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (answersOn o k watching result step s ev).1 = (step s ev).1 := by
  unfold answersOn
  repeat' split
  all_goals rfl

theorem lookFlushes_off {σ : Type} (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .look = false) :
    lookFlushes k watching step s ev = step s ev := by
  unfold lookFlushes
  unfold Event.isOn at off
  split
  · next id occasion =>
      rw [occasion] at off
      simp at off
  · rfl

theorem partedToTold_off {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .parting = false) :
    partedToTold watching step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

theorem stillQuiet_off {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOn .flush = false) :
    stillQuiet watching step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

def blankGrid : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }

def movedGrid : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨1, 0, true⟩, title := "" }

theorem reach_tabled (grid : Table.Grid) :
    reach State.init step (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := grid }]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .table false 0 none grid {} {})],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := grid }] =
        (cleanHandshake ++ [tableLine]) ++ [.tabled (.integer 2) { grid := grid }]
      from rfl,
    reach_append, reach_tabling]
  simp [reach, step, tabled, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue,
    Link.fresh]

theorem reach_sizedTable :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid },
            sizing (.integer 3) (.integer 2) 1 1]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
               .table false 0 none blankGrid {}
                 { awaiting := [{ asker := .integer 3, owed := 1 }] })],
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
  rw [(sizing_asks _ protocolVersion rfl (.integer 3) (.integer 2) 1 1).2 _ _ rfl]
  rfl

theorem reach_told :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2)]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .table false 1 (some blankGrid) blankGrid {} {})] } :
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

theorem reach_retabled :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2) { grid := movedGrid }]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .table false 1 (some blankGrid) movedGrid {} {})],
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

theorem reach_erased :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid }, .flush (.integer 2),
            .tabled (.integer 2)
              { grid := blankGrid, passed := { history := { erase := true } } }]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
               .table false 1 (some blankGrid) blankGrid { history := { erase := true } } {})],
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

theorem reach_stillQuiet (look : Table.Look) :
    reach State.init (stillQuiet State.watching step)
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

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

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
          .done {} none {} ⟨"a", none⟩).1
      (.attaching false none) rfl
      (by
        rw [asked, attached]; rfl)
  cases same

theorem SubscriptionsExact.rejects_lookSends_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .tabling impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends .tabling State.watching step) (g := step) _
      (lookSends_state .tabling State.watching step) _,
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, step, tabled, flushed, State.phase,
    State.setWatch, State.queueTurn, enqueue, Table.Grid.held] at leaf

theorem SubscriptionsExact.rejects_lookFlushes_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookFlushes .tabling impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.lookFlushes, impl] at held
  rw [reach_avoiding (f := lookFlushes .tabling State.watching step) (g := step) _
      (Event.isOn .look) (lookFlushes_off .tabling State.watching step) _
      (avoids_lines (o := .look) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.1
  simp [lookFlushes, Event.occasion?, State.watching, Watch.kind, step, tabled, flushed,
    State.phase, State.setWatch, State.queueTurn, enqueue, State.dropTurn, Table.Grid.held] at leaf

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
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.2.2.1
  simp [partedLook, State.watching, step, tabled, State.phase, State.setWatch, State.queueTurn,
    enqueue, Link.fresh] at leaf

theorem SubscriptionsExact.rejects_answersOn_parting_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .parting .tabling impl json.result) json C Sc R colCount utf8s
        trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f := answersOn .parting .tabling State.watching json.result step) (g := step) _
      (answersOn_state .parting .tabling State.watching json.result step) _,
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.2.2.2.1
  simp [answersOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_keepsOn_parting_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .parting .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .parting .tabling State.watching step) (g := step) _
      (Event.isOn .parting) (keepsOn_off .parting .tabling State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_mutesOn_ending_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .ending .tabling State.watching step) (g := step) _
      (mutesOn_state .ending .tabling State.watching step) _,
    reach_tabling] at held
  have sent :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_keepsOn_ending_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .tabling State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .tabling State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_tabling] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.2.2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_lookSends_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends .table State.watching step) (g := step) _
      (lookSends_state .table State.watching step) _,
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := movedGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, step, tabled, flushed, State.phase,
    State.setWatch, State.queueTurn, enqueue, Table.Grid.held] at leaf

theorem SubscriptionsExact.rejects_keepsOn_look_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .look .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  have same :
    reach State.init (keepsOn .look .table State.watching step)
        (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) =
      reach State.init step
        (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]) :=
    reach_then (f := keepsOn .look .table State.watching step) (g := step) _
      (cleanHandshake ++ [tableLine]) _
      (reach_heard (f := keepsOn .look .table State.watching step) (g := step) _
        (fun s r => keepsOn_off .look .table State.watching step s _ (isOn_received rfl rfl r))
        (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_tabling]; simp [keepsOn, Event.occasion?, State.watching, Watch.kind])
  rw [same, reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := movedGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, blankGrid, movedGrid] at leaf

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
  rw [reach_states (f := mutesOn .parting .table State.watching step) (g := step) _
      (mutesOn_state .parting .table State.watching step) _,
    reach_sizedTable] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none { awaiting := [{ asker := .integer 3, owed := 1 }] }
            ⟨"a", none⟩).2.2.1
        rfl).2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Link.settle] at leaf

theorem SubscriptionsExact.rejects_keepsOn_parting_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .parting .table impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .parting .table State.watching step) (g := step) _
      (Event.isOn .parting) (keepsOn_off .parting .table State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := movedGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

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
  rw [reach_avoiding (f := partedToTold State.watching step) (g := step) _ (Event.isOn .parting)
      (partedToTold_off State.watching step) _ (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_retabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 1 (some blankGrid) movedGrid {}
            { grid := movedGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.1
  simp [partedToTold, State.watching, step, parted, State.phase, State.setWatch, State.queueTurn,
    enqueue, Link.drained, blankGrid, movedGrid] at leaf

theorem SubscriptionsExact.rejects_mutesOn_flush_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .flush .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .flush .table State.watching step) (g := step) _
      (mutesOn_state .flush .table State.watching step) _,
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_keepsOn_flush_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .flush .table State.watching step) (g := step) _
      (Event.isOn .flush) (keepsOn_off .flush .table State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_mutesOn_ending_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .ending .table State.watching step) (g := step) _
      (mutesOn_state .ending .table State.watching step) _,
    reach_tabled] at held
  have sent :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Link.settle] at sent

theorem SubscriptionsExact.rejects_keepsOn_ending_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .table State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .table State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_tabled] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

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
            ⟨"a", none⟩).2.1
        rfl).2.1
  have cleared :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none blankGrid {}
            { grid := blankGrid } .done {} none {} ⟨"a", none⟩).2.1
        rfl).2.1
  obtain ⟨-, -, -, -, pending, -, -⟩ :=
    Watch.table.inj (Option.some.inj (erased.symm.trans cleared))
  exact absurd pending (by decide)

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
            { history := { erase := true } } { grid := blankGrid } .done {} none {}
            ⟨"a", none⟩).2.2.1
        rfl).2.2.2.2.2.2.1
  simp [stillQuiet, State.watching, Table.Passed.isEmpty] at quiet

end

end Linger.App.Serve
