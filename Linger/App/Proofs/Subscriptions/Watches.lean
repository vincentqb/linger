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
import all Linger.App.Proofs.Stream
import Linger.App.Proofs.Readers

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

theorem reach_avoiding {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect} (p : Event → Bool)
    (same : ∀ s ev, p ev = false → f s ev = g s ev) (evs : List Event)
    (avoids : evs.all (fun ev => !p ev) = true) : reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs
    ih =>
    have off : p ev = false := by
      cases hp : p ev
      · rfl
      · simp [hp] at avoids
    have rest : evs.all (fun ev => !p ev) = true := by
      simp only [List.all_cons, Bool.and_eq_true] at avoids
      exact avoids.2
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [same init ev off]
    exact ih _ rest

theorem reach_then {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect} (evs : List Event)
    (ev : Event) (pre : reach init f evs = reach init g evs)
    (last : (f (reach init g evs) ev).1 = (g (reach init g evs) ev).1) :
    reach init f (evs ++ [ev]) = reach init g (evs ++ [ev]) := by
  rw [reach_append, reach_append, pre]
  exact last

def Event.isOn (o : Watch.Occasion) (ev : Event) : Bool :=
  match ev.occasion? with
  | some (o', _) => o' == o
  | none => false

theorem control?_occasion {v : Value} {o : Watch.Occasion} {id : Id}
    (h : Watch.Occasion.control? v = some (o, id)) : o = .input ∨ o = .resize := by
  unfold Watch.Occasion.control? at h
  repeat' split at h
  all_goals
    first
    | (cases h; exact .inl rfl)
    | (cases h; exact .inr rfl)
    | cases h

theorem isOn_received {o : Watch.Occasion} (input : (Watch.Occasion.input == o) = false)
    (resize : (Watch.Occasion.resize == o) = false) (r : Except ExactJSON.ReadError Value) :
    Event.isOn o (.received r) = false := by
  unfold Event.isOn
  split
  · next o' id occasion =>
      cases r with
      | error e => simp [Event.occasion?] at occasion
      | ok v =>
        rcases control?_occasion occasion with rfl | rfl
        · exact input
        · exact resize
  · rfl

def Event.isLine : Event → Bool
  | .received _ => true
  | _ => false

theorem not_isOn {o : Watch.Occasion} (input : (Watch.Occasion.input == o) = false)
    (resize : (Watch.Occasion.resize == o) = false) (ev : Event)
    (other : (ev.isLine || !ev.isOn o) = true) : (!ev.isOn o) = true := by
  cases ev <;>
    first
    | simp only [isOn_received input resize, Bool.not_false]
    | exact other

theorem avoids_lines {o : Watch.Occasion} (input : (Watch.Occasion.input == o) = false)
    (resize : (Watch.Occasion.resize == o) = false) (evs : List Event)
    (others : evs.all (fun ev => ev.isLine || !ev.isOn o) = true) :
    evs.all (fun ev => !Event.isOn o ev) = true := by
  rw [List.all_eq_true] at others ⊢
  exact fun ev mem => not_isOn input resize ev (others ev mem)

theorem lookFlushes_received {σ : Type} (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (r : Except ExactJSON.ReadError Value) :
    lookFlushes k watching step s (.received r) = step s (.received r) := by
  have off := isOn_received (o := .look) rfl rfl r
  unfold Event.isOn at off
  unfold lookFlushes
  split
  · next id occasion =>
      rw [occasion] at off
      simp at off
  · rfl

def Event.isWritable : Event → Bool
  | .writable => true
  | _ => false

def Event.isOpening : Event → Bool
  | .opened .. => true
  | _ => false

theorem keepsOn_off {σ : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn o = false) : keepsOn o k watching step s ev = step s ev := by
  unfold keepsOn
  unfold Event.isOn at off
  split
  · next o' id occasion =>
      rw [occasion] at off
      have other : o' ≠ o := by simpa using off
      simp [other]
  · rfl

theorem mutesOn_state {σ : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (mutesOn o k watching step s ev).1 = (step s ev).1 := by
  unfold mutesOn
  repeat' split
  all_goals rfl

theorem lookSends_state {σ : Type} (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (lookSends k watching step s ev).1 = (step s ev).1 := by
  unfold lookSends
  repeat' split
  all_goals rfl

theorem dropsUnsent_state {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (dropsUnsent watching step s ev).1 = (step s ev).1 := by
  unfold dropsUnsent
  repeat' split
  all_goals rfl

theorem notifiesFirst_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (notifiesFirst step s ev).1 = (step s ev).1 := by
  unfold notifiesFirst
  repeat' split
  all_goals rfl

theorem emptyOutput_state {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (emptyOutput watching step s ev).1 = (step s ev).1 := by
  unfold emptyOutput
  repeat' split
  all_goals rfl

theorem chattyScreen_state {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (chattyScreen watching step s ev).1 = (step s ev).1 := by
  unfold chattyScreen
  repeat' split
  all_goals rfl

theorem openingNotifies_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (openingNotifies step s ev).1 = (step s ev).1 := by
  unfold openingNotifies
  repeat' split
  all_goals rfl

theorem holdsUpdates_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn .flush = false) : holdsUpdates step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

theorem unrecorded_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn .ending = false) : unrecorded step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

theorem endsDone_state {σ : Type} (done : Value) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : (endsDone done step s ev).1 = (step s ev).1 := by
  unfold endsDone
  split <;> rfl

theorem endsRefused_state {σ : Type} (refusal : Value) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : (endsRefused refusal step s ev).1 = (step s ev).1 := by cases ev <;> rfl

theorem retells_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isWritable = false) : retells step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isWritable] at off

theorem forgetsLatest_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isWritable = false) : forgetsLatest step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isWritable] at off

theorem opensOnce_off {σ : Type} (told : σ → Option (List Record))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOpening = false) :
    opensOnce told step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOpening] at off

theorem unopened_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOpening = false) : unopened step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOpening] at off

theorem openedEmpty_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOpening = false) : openedEmpty step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOpening] at off

theorem tellsOnce_subscribed {σ : Type} (subscription : σ → Option Id)
    (step : σ → Event → σ × List Effect) (s : σ) (key : Id)
    (subscribed : subscription s = some key) :
    tellsOnce subscription step s .writable =
      ((step (step s .writable).1 (unsubscribeLine key)).1, (step s .writable).2) := by
  simp only [tellsOnce, subscribed]

theorem closesWhenEmpty_subscribed {σ : Type} (subscription : σ → Option Id)
    (step : σ → Event → σ × List Effect) (s : σ) (key : Id)
    (subscribed : subscription s = some key) :
    closesWhenEmpty subscription step s (.sampled []) =
      ((step (step s (.sampled [])).1 (unsubscribeLine key)).1, (step s (.sampled [])).2) := by
  simp only [closesWhenEmpty, subscribed]

theorem unsubscribeLine_closes (s : State) (key : Id) (version : String)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some key) :
    (step s (unsubscribeLine key)).1.subscription = none :=
  unsubscribe_closes s key key version ready subscribed

def blankScreen : Screen := { lines := [], cursor := ⟨0, 0, true⟩, title := "" }

def movedScreen : Screen := { lines := [], cursor := ⟨1, 0, true⟩, title := "" }

def blankLine : Line := { text := [], spans := [] }

def screenLine : Event :=
  .received (.ok (request (.integer 2) "session/screen" (.tableOf [("name", .string "a")])))

theorem reach_screen :
    reach State.init step (cleanHandshake ++ [screenLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .asked false)] } :
        StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ screenLine).1 = _
  unfold screenLine
  have read :
    Method.reader.fromValue? (.tableOf [("session/screen", .tableOf [("name", .string "a")])]) =
      .ok (.«session/screen» "a") :=
    Method.reader_json (.«session/screen» "a")
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

theorem reach_shown (screen : Screen) (left : Log Line) :
    reach State.init step (cleanHandshake ++ [screenLine, .watched (.integer 2) screen left]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .screen screen screen)], queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [screenLine, .watched (.integer 2) screen left] =
        (cleanHandshake ++ [screenLine]) ++ [.watched (.integer 2) screen left]
      from rfl,
    reach_append, reach_screen]
  simp [reach, step, watched, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]

theorem reach_relooked (screen latest : Screen) (left more : Log Line) :
    reach State.init step
        (cleanHandshake ++
          [screenLine, .watched (.integer 2) screen left, .watched (.integer 2) latest more]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .screen screen latest)], queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [screenLine, .watched (.integer 2) screen left, .watched (.integer 2) latest more] =
        (cleanHandshake ++ [screenLine, .watched (.integer 2) screen left]) ++
          [.watched (.integer 2) latest more]
      from rfl,
    reach_append, reach_shown]
  simp [reach, step, watched, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]

theorem reach_looked (screen : Screen) (left : Log Line) :
    reach State.init step (cleanHandshake ++ [historyLine, .watched (.integer 2) screen left]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .history (Log.append historyCap {} left))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [historyLine, .watched (.integer 2) screen left] =
        (cleanHandshake ++ [historyLine]) ++ [.watched (.integer 2) screen left]
      from rfl,
    reach_append, reach_history]
  simp [reach, step, watched, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]

theorem reach_output :
    reach State.init step
        (cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream false [65] {})], queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]] =
        (cleanHandshake ++ [attachLine, .read (.integer 2) []]) ++ [.read (.integer 2) [65]]
      from rfl,
    reach_append, reach_stream]
  simp [reach, step, readAttach, State.phase, State.watching, State.setWatch, State.queueTurn,
    enqueue]

theorem reach_subscribed :
    reach State.init step (cleanHandshake ++ [subscribeLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
         listing := [.integer 2] } :
        StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  have read :
    Method.reader.fromValue? (.tableOf [("sessions/subscribe", .tableOf [])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  show (step _ subscribeLine).1 = _
  unfold subscribeLine
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

theorem reach_sampled (records : List Record) :
    reach State.init step
        (cleanHandshake ++ [subscribeLine, .opened (.integer 2) [], .sampled records]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
         listing := [.integer 2], toldRecords := some [], latestRecords := some records,
         queue := [.table] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [subscribeLine, .opened (.integer 2) [], .sampled records] =
        (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) ++ [.sampled records]
      from rfl,
    reach_append, reach_opened]
  rfl

theorem result_shows_ne (found : Api.Found) (screen : Screen) :
    json.result found screen.shows ≠ json.result found {} := by
  show result found screen.shows ≠ result found {}
  rw [result_eq, result_eq]
  simp [Result.json, Shows.members, Screen.shows, optional, tableOf_eq_tableOf_iff, List.lookup]

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

theorem SubscriptionsExact.rejects_historyShown :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.historyShown impl json.result) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine])
  simp only [Machine.historyShown, impl] at held
  rw [reach_heard (f := historyShown State.watching json.result step) (g := step) _ (fun _ _ => rfl)
      (fun _ _ _ => rfl) _ rfl,
    reach_history] at held
  have leaf := (((held protocolVersion rfl).1 (.integer 2) {} blankScreen {} .done {}).1 rfl).1
  simp [historyShown, State.watching] at leaf
  exact result_shows_ne .done blankScreen leaf

theorem SubscriptionsExact.rejects_lookSends_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .history impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends .history State.watching step) (g := step) _
      (lookSends_state .history State.watching step) _,
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen
            { tail := [blankLine] } .done {}).2
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, step, watched, flushed, State.phase,
    State.setWatch, State.queueTurn, Log.append, Log.push, historyCap] at leaf

theorem SubscriptionsExact.rejects_keepsOn_look_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .look .history impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.keepsOn, impl] at held
  have same :
    reach State.init (keepsOn .look .history State.watching step)
        (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}]) =
      reach State.init step
        (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}]) :=
    reach_then (f := keepsOn .look .history State.watching step) (g := step) _
      (cleanHandshake ++ [historyLine]) _
      (reach_heard (f := keepsOn .look .history State.watching step) (g := step) _
        (fun s r => keepsOn_off .look .history State.watching step s _ (isOn_received rfl rfl r))
        (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_history]; simp [keepsOn, Event.occasion?, State.watching, Watch.kind])
  rw [same, reach_looked] at held
  obtain ⟨kept, holds, masks⟩ :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen
            { tail := [blankLine] } .done {}).2
        rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at holds
  subst holds
  simp [Log.append, Log.reads, Log.Masks] at masks

theorem SubscriptionsExact.rejects_dropsUnsent :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.dropsUnsent impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen { dropped := 1 }])
  simp only [Machine.dropsUnsent, impl] at held
  rw [reach_states (f := dropsUnsent State.watching step) (g := step) _
      (dropsUnsent_state State.watching step) _,
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} { dropped := 1 })
            blankScreen {} .done {}).2
        rfl).2.2.1
  simp [dropsUnsent, State.watching, Log.append, historyCap] at leaf

theorem SubscriptionsExact.rejects_keepsOn_flush_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .history impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen { tail := [blankLine] }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .flush .history State.watching step) (g := step) _
      (Event.isOn .flush) (keepsOn_off .flush .history State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} { tail := [blankLine] })
            blankScreen {} .done {}).2
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Log.append, Log.push,
    historyCap] at leaf

theorem SubscriptionsExact.rejects_unopenedUpdate :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unopenedUpdate impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.unopenedUpdate, impl] at held
  rw [reach_heard (f := unopenedUpdate State.watching step) (g := step) _ (fun _ _ => rfl)
      (fun _ _ _ => rfl) _ rfl,
    reach_attach] at held
  have sent :=
    (((held protocolVersion rfl).2.1 (.integer 2) [] [] .done {} false none {}).1 rfl).2.2.1
  simp [unopenedUpdate, State.watching] at sent

theorem SubscriptionsExact.rejects_keepsOn_ending_attaching :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .attaching impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .attaching State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .attaching State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_attach] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) [] [] .done {} false none {}).1 rfl).2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_mutesOn_ending_asked :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .asked impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .ending .asked State.watching step) (g := step) _
      (mutesOn_state .ending .asked State.watching step) _,
    reach_screen] at held
  have sent :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_keepsOn_ending_asked :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .asked impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .asked State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .asked State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_screen] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_mutesOn_ending_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .screen impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .ending .screen State.watching step) (g := step) _
      (mutesOn_state .ending .screen State.watching step) _,
    reach_shown] at held
  have sent :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_keepsOn_ending_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .screen impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .screen State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .screen State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_mutesOn_ending_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .history impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .ending .history State.watching step) (g := step) _
      (mutesOn_state .ending .history State.watching step) _,
    reach_looked] at held
  have sent :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen {} .done
            {}).2
        rfl).2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_keepsOn_ending_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .history impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .history State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .history State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen {} .done
            {}).2
        rfl).2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_keepsOn_read_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .read .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.keepsOn, impl] at held
  have same :
    reach State.init (keepsOn .read .stream State.watching step)
        (cleanHandshake ++ [attachLine, .read (.integer 2) []]) =
      reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) []]) :=
    reach_then (f := keepsOn .read .stream State.watching step) (g := step) _
      (cleanHandshake ++ [attachLine]) _
      (reach_heard (f := keepsOn .read .stream State.watching step) (g := step) _
        (fun s r => keepsOn_off .read .stream State.watching step s _ (isOn_received rfl rfl r))
        (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_attach]; simp [keepsOn, Event.occasion?, State.watching, Watch.kind])
  rw [same, reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) [] [65] .done {} false none {}).2 rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_notifiesFirst :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.notifiesFirst impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++ [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.notifiesFirst, impl] at held
  rw [reach_states (f := notifiesFirst step) (g := step) _ (notifiesFirst_state step) _,
    reach_sized] at held
  obtain ⟨-, -, -, -, -, ⟨params, sent, -⟩, -⟩ :=
    ((held protocolVersion rfl).2.1 (.integer 2) [] [] .done {} false none
          { awaiting := [{ asker := .integer 3, owed := 1 }] }).2
      rfl
  simp [notifiesFirst, step, unwatched, State.phase, State.watching, Link.settle] at sent

theorem SubscriptionsExact.rejects_lossy :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lossy impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]])
  simp only [Machine.lossy, impl] at held
  have opened :
    reach State.init (lossy State.watching step)
        (cleanHandshake ++ [attachLine, .read (.integer 2) []]) =
      reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) []]) :=
    reach_then (f := lossy State.watching step) (g := step) _ (cleanHandshake ++ [attachLine]) _
      (reach_heard _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_attach]; rfl)
  have same :
    reach State.init (lossy State.watching step)
        (cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]]) =
      reach State.init step
        (cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]]) :=
    reach_then (f := lossy State.watching step) (g := step) _
      (cleanHandshake ++ [attachLine, .read (.integer 2) []]) _ opened
      (by
        rw [reach_stream]; rfl)
  rw [same, reach_output] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) [65] [66] .done {} false none {}).2 rfl).2.1
  simp [lossy, State.watching] at leaf

theorem SubscriptionsExact.rejects_emptyOutput :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.emptyOutput impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.emptyOutput, impl] at held
  rw [reach_states (f := emptyOutput State.watching step) (g := step) _
      (emptyOutput_state State.watching step) _,
    reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) [] [] .done {} false none {}).2 rfl).2.2.1 rfl
  simp [emptyOutput, State.watching] at leaf

theorem SubscriptionsExact.rejects_holdsUpdates :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.holdsUpdates impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]])
  simp only [Machine.holdsUpdates, impl] at held
  rw [reach_avoiding (f := holdsUpdates step) (g := step) _ (Event.isOn .flush)
      (holdsUpdates_off step) _ (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_output] at held
  obtain ⟨params, sent, -⟩ :=
    (((held protocolVersion rfl).2.1 (.integer 2) [65] [] .done {} false none {}).2 rfl).2.2.2.1
      (by simp)
  simp [holdsUpdates] at sent

theorem SubscriptionsExact.rejects_keepsOn_flush_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [], .read (.integer 2) [65]])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .flush .stream State.watching step) (g := step) _
      (Event.isOn .flush) (keepsOn_off .flush .stream State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_output] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) [65] [] .done {} false none {}).2 rfl).2.2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_keepsOn_ending_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .ending .stream State.watching step) (g := step) _
      (Event.isOn .ending) (keepsOn_off .ending .stream State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) [] [] .done {} false none {}).2 rfl).2.2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_screenUnshown :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.screenUnshown impl json.result) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.screenUnshown, impl] at held
  rw [reach_heard (f := screenUnshown State.watching json.result step) (g := step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_screen] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).1
  simp [screenUnshown, State.watching] at leaf
  exact result_shows_ne .done blankScreen leaf.symm

theorem SubscriptionsExact.rejects_keepsOn_look_asked :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .look .asked impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .look .asked State.watching step) (g := step) _
      (Event.isOn .look) (keepsOn_off .look .asked State.watching step) _
      (avoids_lines (o := .look) rfl rfl _ rfl),
    reach_screen] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind] at leaf

theorem SubscriptionsExact.rejects_lookSends_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .screen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends .screen State.watching step) (g := step) _
      (lookSends_state .screen State.watching step) _,
    reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen movedScreen {} .done
            {}).2.1
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, step, watched, flushed, State.phase,
    State.setWatch, State.queueTurn, blankScreen, movedScreen] at leaf

theorem SubscriptionsExact.rejects_lookFlushes_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookFlushes .screen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.lookFlushes, impl] at held
  have same :
    reach State.init (lookFlushes .screen State.watching step)
        (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]) =
      reach State.init step
        (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]) :=
    reach_then (f := lookFlushes .screen State.watching step) (g := step) _
      (cleanHandshake ++ [screenLine]) _
      (reach_heard (f := lookFlushes .screen State.watching step) (g := step) _
        (fun s r => lookFlushes_received .screen State.watching step s r) (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_screen]; simp [lookFlushes, Event.occasion?, State.watching, Watch.kind])
  rw [same, reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen movedScreen {} .done
            {}).2.1
        rfl).2.1
  simp [lookFlushes, Event.occasion?, State.watching, Watch.kind, step, watched, flushed,
    State.phase, State.setWatch, State.queueTurn, State.dropTurn, blankScreen, movedScreen] at leaf

theorem SubscriptionsExact.rejects_chattyScreen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.chattyScreen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.chattyScreen, impl] at held
  rw [reach_states (f := chattyScreen State.watching step) (g := step) _
      (chattyScreen_state State.watching step) _,
    reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.1
  simp [chattyScreen, State.watching] at leaf

theorem SubscriptionsExact.rejects_keepsOn_flush_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .screen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [screenLine, .watched (.integer 2) blankScreen {}, .watched (.integer 2) movedScreen {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .flush .screen State.watching step) (g := step) _
      (Event.isOn .flush) (keepsOn_off .flush .screen State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_relooked] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen movedScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, blankScreen, movedScreen] at leaf

theorem SubscriptionsExact.rejects_tellsOnce :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.tellsOnce impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.tellsOnce, impl] at held
  rw [reach_heard (f := tellsOnce State.subscription step) (g := step) _ (fun _ _ => rfl)
      (fun _ _ _ => rfl) _ rfl,
    reach_opened] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.1
  rw [tellsOnce_subscribed State.subscription step _ (.integer 2) ?_,
    unsubscribeLine_closes _ (.integer 2) protocolVersion ?_ ?_] at leaf
  all_goals
    first
    | rfl
    | cases leaf

theorem SubscriptionsExact.rejects_retells :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.retells impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) [], .sampled [∅]])
  simp only [Machine.retells, impl] at held
  rw [reach_avoiding (f := retells step) (g := step) _ Event.isWritable (retells_off step) _ rfl,
    reach_sampled] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [∅] rfl rfl rfl).2.2.1
  simp [retells, State.told] at leaf

theorem SubscriptionsExact.rejects_forgetsLatest :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.forgetsLatest impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) [], .sampled [∅]])
  simp only [Machine.forgetsLatest, impl] at held
  rw [reach_avoiding (f := forgetsLatest step) (g := step) _ Event.isWritable
      (forgetsLatest_off step) _ rfl,
    reach_sampled] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [∅] rfl rfl rfl).2.2.2.1
  simp [forgetsLatest, step, State.phase, State.subscription, State.told, State.latest] at leaf

theorem SubscriptionsExact.rejects_openingNotifies :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.openingNotifies impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.openingNotifies, impl] at held
  rw [reach_states (f := openingNotifies step) (g := step) _ (openingNotifies_state step) _,
    reach_opened] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2 []).1
  simp [openingNotifies] at leaf

theorem SubscriptionsExact.rejects_opensOnce :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.opensOnce impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.opensOnce, impl] at held
  have same :
    reach State.init (opensOnce State.told step)
        (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) =
      reach State.init step (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) :=
    reach_then (f := opensOnce State.told step) (g := step) _ (cleanHandshake ++ [subscribeLine]) _
      (reach_avoiding _ Event.isOpening (opensOnce_off State.told step) _ rfl)
      (by
        rw [reach_subscribed]; rfl)
  rw [same, reach_opened] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2 [∅]).2.1
  simp [opensOnce, State.told] at leaf

theorem SubscriptionsExact.rejects_openedEmpty :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.openedEmpty impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.openedEmpty, impl] at held
  have pre :
    reach State.init (openedEmpty step) (cleanHandshake ++ [subscribeLine]) =
      reach State.init step (cleanHandshake ++ [subscribeLine]) :=
    reach_avoiding _ Event.isOpening (openedEmpty_off step) _ rfl
  have same :
    reach State.init (openedEmpty step)
        (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
         listing := [.integer 2], toldRecords := some [], latestRecords := some [],
         queue := [.table] } :
        StateRec) := by
    rw [show
        cleanHandshake ++ [subscribeLine, .opened (.integer 2) []] =
          (cleanHandshake ++ [subscribeLine]) ++ [.opened (.integer 2) []]
        from rfl,
      reach_append, pre, reach_subscribed]
    rfl
  rw [same] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2 [∅]).2.2.1
  simp [openedEmpty, step, State.phase, State.subscription, State.told, State.latest] at leaf

theorem SubscriptionsExact.rejects_closesWhenEmpty :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.closesWhenEmpty impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.closesWhenEmpty, impl] at held
  rw [reach_heard (f := closesWhenEmpty State.subscription step) (g := step) _ (fun _ _ => rfl)
      (fun _ _ _ => rfl) _ rfl,
    reach_opened] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2
        []).2.2.2.2.1
  rw [closesWhenEmpty_subscribed State.subscription step _ (.integer 2) ?_,
    unsubscribeLine_closes _ (.integer 2) protocolVersion ?_ ?_] at leaf
  all_goals
    first
    | rfl
    | cases leaf

theorem SubscriptionsExact.rejects_forgetsOnAnswer :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.forgetsOnAnswer impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.2.1 (cleanHandshake ++ [subscribeLine]) (.answered (.call 0) .done {})
  simp only [Machine.forgetsOnAnswer, impl] at held
  rw [reach_heard (f := forgetsOnAnswer State.subscription step) (g := step) _ (fun _ _ => rfl)
      (fun _ _ _ => rfl) _ rfl,
    reach_subscribed] at held
  have toldAfter :
    State.told
        (forgetsOnAnswer State.subscription step
            ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
               listing := [.integer 2] } :
              StateRec)
            (.answered (.call 0) .done {})).1 =
      some [] :=
    rfl
  have toldBefore :
    State.told
        ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
           listing := [.integer 2] } :
          StateRec) =
      none :=
    rfl
  unfold TableKept at held
  simp [toldAfter, toldBefore] at held

theorem SubscriptionsExact.rejects_sampledTold :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.sampledTold impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.sampledTold, impl] at held
  rw [reach_heard (f := sampledTold step) (g := step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_opened] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2
        [∅]).2.2.2.2.2.1
  simp [sampledTold, step, State.phase, State.subscription, State.told, State.latest] at leaf

theorem SubscriptionsExact.rejects_firstListingOnly :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.firstListingOnly impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
  simp only [Machine.firstListingOnly, impl] at held
  rw [reach_heard (f := firstListingOnly step) (g := step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _
      rfl,
    reach_opened] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2
        [∅]).2.2.2.2.2.2
  simp [firstListingOnly, State.latest] at leaf

theorem SubscriptionsExact.rejects_unopened :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unopened impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine])
  simp only [Machine.unopened, impl] at held
  rw [reach_avoiding (f := unopened step) (g := step) _ Event.isOpening (unopened_off step) _ rfl,
    reach_subscribed] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.1 (.integer 2) [] rfl).2.2.1
  simp [unopened, State.told] at leaf

theorem SubscriptionsExact.rejects_toldless :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.toldless impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine])
  simp only [Machine.toldless, impl] at held
  rw [reach_subscribed] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.1 (.integer 2) [] rfl).2.2.1
  simp at leaf

theorem SubscriptionsExact.rejects_latestless :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.latestless impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine])
  simp only [Machine.latestless, impl] at held
  rw [reach_subscribed] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.1 (.integer 2) [] rfl).2.2.2
  simp at leaf

theorem SubscriptionsExact.rejects_unsaid :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsaid impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.unsaid, impl] at held
  rw [reach_heard (f := unsaid step) (g := step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_screen] at held
  have sent :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            { tail := ["a"] }).1
        rfl).2.2.1
  simp only [unsaid] at sent
  rw [(unwatched_asked _ protocolVersion (.integer 2) false .done {} rfl rfl).1, json_result,
    json_records, result_eq, result_eq] at sent
  simp [Result.json, Shows.members, optional, callShows, Said.shows, endRecord, strings,
    tableOf_eq_tableOf_iff, List.lookup] at sent

theorem SubscriptionsExact.rejects_unrecorded :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unrecorded impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.unrecorded, impl] at held
  rw [reach_avoiding (f := unrecorded step) (g := step) _ (Event.isOn .ending) (unrecorded_off step)
      _ (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_shown] at held
  have sent :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {}
            (.ended (.program (.exited 0))) {}).2.1
        rfl).2.2.2.2.1
  simp only [unrecorded] at sent
  rw [(unwatched_screen _ protocolVersion (.integer 2) blankScreen blankScreen _ {} rfl
        rfl).1] at sent
  simp only [List.cons.injEq, Effect.notify.injEq, true_and, and_true] at sent
  have closing :
    ∀ (u : Screen.Update) (r : Result),
      member? "closed" (Screen.update (.integer 2) u (some r)) = some r.json :=
    fun u r => by simp [Screen.update, ScreenChanged.json, member?_tableOf, optional, List.lookup]
  have closed := congrArg (member? "closed") sent
  obtain ⟨record, one⟩ := records_one (fields (.program (.exited 0)))
  rw [closing, closing, json_records] at closed
  simp [endResult, Result.of, callShows, Said.shows, endRecord, one, Result.json, Shows.members,
    optional, strings, tableOf_eq_tableOf_iff, List.lookup] at closed

theorem SubscriptionsExact.rejects_endsDone :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.endsDone (Result.of C.answer C.code .done {}).json impl) json C Sc R
        colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.endsDone, impl] at held
  rw [reach_states (f := endsDone _ step) (g := step) _ (endsDone_state _ step) _,
    reach_tabling] at held
  let g : Table.Grid := { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title := "" }
  have sent :=
    (((held protocolVersion rfl).2.2.2.1 (.integer 2) false 0 none g {} { grid := g } .done {} none
            {} ⟨"", none⟩).2.1
        rfl).2.2.2.2.2.2.1
  simp only [endsDone, step, unwatched, State.phase, State.watching] at sent
  simp [neverOpened, result_eq, Result.of, Result.json, Shows.members, optional, callShows,
    Said.shows, endRecord, strings, tableOf_eq_tableOf_iff, List.lookup] at sent

theorem SubscriptionsExact.rejects_endsRefused :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.endsRefused (Result.of C.answer C.code .refused {}).json impl) json C Sc R
        colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.endsRefused, impl] at held
  rw [reach_states (f := endsRefused _ step) (g := step) _ (endsRefused_state _ step) _,
    reach_stream] at held
  obtain ⟨-, -, -, -, -, ⟨params, sent, -, closed⟩, -⟩ :=
    ((held protocolVersion rfl).2.1 (.integer 2) [] [] .done {} false none {}).2 rfl
  simp [endsRefused, step, unwatched, State.phase, State.watching, Link.settle] at sent
  subst sent
  rw [Output.update_withClosed] at closed
  simp [endResult, Result.of, callShows, Said.shows, endRecord, Result.json, Shows.members,
    optional, strings, tableOf_eq_tableOf_iff, List.lookup] at closed

end

end Linger.App.Serve
