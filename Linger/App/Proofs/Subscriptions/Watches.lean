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
import all Linger.Session.CoreCode.Wire
import all Linger.Session.Proofs.Wire
import Linger.App.Proofs.Readers

/-! # Subscriptions are exact: what a connection gets wrong of its watches

The refutations behind the kills of `subscriptions_exact` whose wrong part is linger's connection
with one way it steps a watch or the sessions table made wrong (`Machine`): a history's and a
screen's looks and flushes, an attach's reads, flushes and end, and the sessions table's opening,
listings and writes. Each holds of a state linger's connection reaches from a clean handshake, a
request of the watch's or `sessions/subscribe` and what followed it, which the wrong connection
reaches too, and of the event its kill gives. -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

/-! ## Runs a wrong connection steps as linger's -/

/-- **A transition that steps as another on every event but those `p` picks reaches the states the
other reaches** over a run of events `p` picks none of. -/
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

/-- **A transition that reaches the state another reaches over a run, and steps the state the
other reaches there as the other does on one more event, reaches the state the other reaches over
the run and that event.** -/
theorem reach_then {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect} (evs : List Event)
    (ev : Event) (pre : reach init f evs = reach init g evs)
    (last : (f (reach init g evs) ev).1 = (g (reach init g evs) ev).1) :
    reach init f (evs ++ [ev]) = reach init g (evs ++ [ev]) := by
  rw [reach_append, reach_append, pre]
  exact last

/-- Whether an event is the occasion `o` of a watch (`Event.occasion?`). -/
def Event.isOn (o : Watch.Occasion) (ev : Event) : Bool :=
  match ev.occasion? with
  | some (o', _) => o' == o
  | none => false

/-- **A line is the occasion of a watch only as a control**: an input or a resize. -/
theorem control?_occasion {v : Value} {o : Watch.Occasion} {id : Id}
    (h : Watch.Occasion.control? v = some (o, id)) : o = .input ∨ o = .resize := by
  unfold Watch.Occasion.control? at h
  repeat' split at h
  all_goals
    first
    | (cases h; exact .inl rfl)
    | (cases h; exact .inr rfl)
    | cases h

/-- **A line is the occasion of no watch but as a control**: of none that is no input and no
resize. -/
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

/-- Whether an event is a line. -/
def Event.isLine : Event → Bool
  | .received _ => true
  | _ => false

/-- **An event that is a line, or not the occasion `o` of a watch, is not**, when `o` is no
control's occasion. -/
theorem not_isOn {o : Watch.Occasion} (input : (Watch.Occasion.input == o) = false)
    (resize : (Watch.Occasion.resize == o) = false) (ev : Event)
    (other : (ev.isLine || !ev.isOn o) = true) : (!ev.isOn o) = true := by
  cases ev <;>
    first
    | simp only [isOn_received input resize, Bool.not_false]
    | exact other

/-- **A run whose events are lines, or not the occasion `o` of a watch, avoids `o`**, when `o` is
no control's occasion. -/
theorem avoids_lines {o : Watch.Occasion} (input : (Watch.Occasion.input == o) = false)
    (resize : (Watch.Occasion.resize == o) = false) (evs : List Event)
    (others : evs.all (fun ev => ev.isLine || !ev.isOn o) = true) :
    evs.all (fun ev => !Event.isOn o ev) = true := by
  rw [List.all_eq_true] at others ⊢
  exact fun ev mem => not_isOn input resize ev (others ev mem)

/-- `lookFlushes` steps a line as the step it wraps does: a line is no look. -/
theorem lookFlushes_received {σ D : Type} (k : Watch.Kind) (watching : σ → Id → Option (Watch D))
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

/-- Whether an event is the writer's being free (`Event.writable`). -/
def Event.isWritable : Event → Bool
  | .writable => true
  | _ => false

/-- Whether an event is the sessions table's opening (`Event.opened`). -/
def Event.isOpening : Event → Bool
  | .opened .. => true
  | _ => false

/-- `keepsOn` steps every event but its occasion as the step it wraps does. -/
theorem keepsOn_off {σ D : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn o = false) : keepsOn o k watching step s ev = step s ev := by
  unfold keepsOn
  unfold Event.isOn at off
  split
  · next o' id occasion =>
      rw [occasion] at off
      have other : o' ≠ o := by simpa using off
      simp [other]
  · rfl

/-- `mutesOn` steps every state as the step it wraps does. -/
theorem mutesOn_state {σ D : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : (mutesOn o k watching step s ev).1 = (step s ev).1 := by
  unfold mutesOn
  repeat' split
  all_goals rfl

/-- `lookSends` steps every state as the step it wraps does. -/
theorem lookSends_state {σ D : Type} (k : Watch.Kind) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (lookSends k watching step s ev).1 = (step s ev).1 := by
  unfold lookSends
  repeat' split
  all_goals rfl

/-- `dropsUnsent` steps every state as the step it wraps does. -/
theorem dropsUnsent_state {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (dropsUnsent watching step s ev).1 = (step s ev).1 := by
  unfold dropsUnsent
  repeat' split
  all_goals rfl

/-- `silentReads` steps every state as the step it wraps does. -/
theorem silentReads_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (silentReads step s ev).1 = (step s ev).1 := by
  unfold silentReads
  repeat' split
  all_goals rfl

/-- `notifiesFirst` steps every state as the step it wraps does. -/
theorem notifiesFirst_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (notifiesFirst step s ev).1 = (step s ev).1 := by
  unfold notifiesFirst
  repeat' split
  all_goals rfl

/-- `emptyOutput` steps every state as the step it wraps does. -/
theorem emptyOutput_state {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (emptyOutput watching step s ev).1 = (step s ev).1 := by
  unfold emptyOutput
  repeat' split
  all_goals rfl

/-- `chattyScreen` steps every state as the step it wraps does. -/
theorem chattyScreen_state {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (chattyScreen watching step s ev).1 = (step s ev).1 := by
  unfold chattyScreen
  repeat' split
  all_goals rfl

/-- `openingNotifies` steps every state as the step it wraps does. -/
theorem openingNotifies_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (openingNotifies step s ev).1 = (step s ev).1 := by
  unfold openingNotifies
  repeat' split
  all_goals rfl

/-- `holdsUpdates` steps every event but a flush as the step it wraps does. -/
theorem holdsUpdates_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn .flush = false) : holdsUpdates step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

/-- `unrecorded` steps every event but a watch's end as the step it wraps does. -/
theorem unrecorded_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn .ending = false) : unrecorded step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

/-- `endsRefused` steps every state as the step it wraps does. -/
theorem endsRefused_state {σ : Type} (refusal : Value) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : (endsRefused refusal step s ev).1 = (step s ev).1 := by cases ev <;> rfl

/-- `retells` steps every event but the writer's being free as the step it wraps does. -/
theorem retells_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isWritable = false) : retells step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isWritable] at off

/-- `forgetsLatest` steps every event but the writer's being free as the step it wraps does. -/
theorem forgetsLatest_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isWritable = false) : forgetsLatest step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isWritable] at off

/-- `opensOnce` steps every event but the sessions table's opening as the step it wraps does. -/
theorem opensOnce_off {σ : Type} (told : σ → Option (List Record))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) (off : ev.isOpening = false) :
    opensOnce told step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOpening] at off

/-- `unopened` steps every event but the sessions table's opening as the step it wraps does. -/
theorem unopened_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOpening = false) : unopened step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOpening] at off

/-- `openedEmpty` steps every event but the sessions table's opening as the step it wraps does. -/
theorem openedEmpty_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOpening = false) : openedEmpty step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOpening] at off

/-- `tellsOnce`, once the writer is free with a subscription open, closes it, as
`sessions/unsubscribe` of it does, after telling its subscriber. -/
theorem tellsOnce_subscribed {σ : Type} (subscription : σ → Option Id)
    (step : σ → Event → σ × List Effect) (s : σ) (key : Id)
    (subscribed : subscription s = some key) :
    tellsOnce subscription step s .writable =
      ((step (step s .writable).1 (unsubscribeLine key)).1, (step s .writable).2) := by
  simp only [tellsOnce, subscribed]

/-- `closesWhenEmpty`, on a listing of no records with a subscription open, closes it, as
`sessions/unsubscribe` of it does, after the listing. -/
theorem closesWhenEmpty_subscribed {σ : Type} (subscription : σ → Option Id)
    (step : σ → Event → σ × List Effect) (s : σ) (key : Id)
    (subscribed : subscription s = some key) :
    closesWhenEmpty subscription step s (.sampled []) =
      ((step (step s (.sampled [])).1 (unsubscribeLine key)).1, (step s (.sampled [])).2) := by
  simp only [closesWhenEmpty, subscribed]

/-- **`sessions/unsubscribe` of the subscription open closes it** in a ready connection. -/
theorem unsubscribeLine_closes (s : State) (key : Id) (version : String)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some key) :
    (step s (unsubscribeLine key)).1.subscription = none :=
  unsubscribe_closes s key key version ready subscribed

/-! ## What linger's connection reaches -/

/-- A screen of no lines, its cursor shown at the first column of the first row, and of no
title. -/
def blankScreen : Screen := { lines := [], cursor := ⟨0, 0, true⟩, title := "" }

/-- `blankScreen` with its cursor a column on. -/
def movedScreen : Screen := { lines := [], cursor := ⟨1, 0, true⟩, title := "" }

/-- A line of no text. -/
def blankLine : Line := { text := [], spans := [] }

/-- `session/screen` of the session `a`, as the request 2. -/
def screenLine : Event :=
  .received (.ok (request (.integer 2) "session/screen" (.tableOf [("name", .string "a")])))

/-- **A connection that heard a clean handshake and `session/screen` watches the screen**, its
first look not yet come. -/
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

/-- **A screen's first look opens its watch on what it found**, which its subscriber then holds. -/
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

/-- **A screen's later look replaces the latest screen**, keeping what its subscriber holds. -/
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

/-- **A history's first look opens its watch on the log of the lines that left**, as a log of
none takes them. -/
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

/-- **A decoder that read nothing reads well-formed frames whole**, keeping nothing. -/
theorem feed_frames (ms : List Session.Wire.Msg) (fits : ∀ m ∈ ms, m.Fits) :
    Session.Wire.Decoder.feed {} (ms.flatMap Session.Wire.encode) =
      ({ buf := [], errored := false }, ms) :=
  Session.Wire.decode_encode_stream ms fun m hm => Session.Wire.fits_wf m (fits m hm)

/-- A decoder that read nothing reads a well-formed frame whole. -/
theorem feed_frame (m : Session.Wire.Msg) (fits : m.Fits) :
    Session.Wire.Decoder.feed {} (Session.Wire.encode m) =
      ({ buf := [], errored := false }, [m]) := by
  simpa using feed_frames [m] (by simpa using fits)

/-- A decoder that read nothing reads nothing of no bytes. -/
theorem feed_nothing : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) :=
  feed_frames [] (by simp)

/-- A decoder that read nothing reads a `done` and an exit status, which ends an attach. -/
theorem feed_ended :
    Session.Wire.Decoder.feed {} (Session.Wire.encode .done ++ Session.Wire.encode (.exited 0)) =
      ({ buf := [], errored := false }, [.done, .exited 0]) := by
  simpa using feed_frames [.done, .exited 0] (by simp [Session.Wire.Msg.Fits])

/-- A frame's header whose length is past the most a frame holds (`Wire.maxPayload`). -/
def brokenFrame : List UInt8 := [0, 255, 255, 255, 255]

/-- **A header past the most a frame holds breaks a connection's framing.** -/
theorem feed_broken :
    Session.Wire.Decoder.feed {} brokenFrame = ({ buf := [], errored := true }, []) := by
  unfold Session.Wire.Decoder.feed brokenFrame
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [Session.Wire.takeFrames.eq_def]
  rfl

/-- **An attach's read of an output frame leaves its bytes waiting for its subscriber.** -/
theorem reach_output :
    reach State.init step
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            .read (.integer 2) (Session.Wire.encode (.output [65])) {}]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream false {} [65] (.near {}))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            .read (.integer 2) (Session.Wire.encode (.output [65])) {}] =
        (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) ++
          [.read (.integer 2) (Session.Wire.encode (.output [65])) {}]
      from rfl,
    reach_append, reach_stream]
  simp [reach, step, readAttach, State.phase, State.watching, streamed, State.setWatch,
    feed_frame (.output [65]) (by simp [Session.Wire.Msg.Fits, Session.Wire.maxPayload]),
    Session.Wire.shown, Session.Wire.Msg.ends, Link.heard, State.queueTurn, enqueue]

/-- **A connection that heard a clean handshake and `sessions/subscribe` opens its subscription**,
its listing not yet come. -/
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

/-- **A listing after the sessions table's opening holds its records as the latest**, the
subscriber told none, and queues the sessions table's turn. -/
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

/-- A result that shows a screen is not one that shows nothing: it shows the screen's cursor. -/
theorem result_shows_ne (found : Api.Found) (screen : Screen) :
    json.result found screen.shows ≠ json.result found {} := by
  show result found screen.shows ≠ result found {}
  rw [result_eq, result_eq]
  simp [Result.json, Shows.members, Screen.shows, optional, tableOf_eq_tableOf_iff, List.lookup]

/-! ## The kills -/

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

/-- **A history's first look answered with the screen's shows** answers otherwise than with a
result that shows nothing. -/
theorem SubscriptionsExact.rejects_historyShown :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.historyShown impl json.result) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine])
  simp only [Machine.historyShown, impl] at held
  rw [reach_heard (f := historyShown (D := Session.wire.D) State.watching json.result step) (g :=
      step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_history] at held
  have leaf := (((held protocolVersion rfl).1 (.integer 2) {} blankScreen {} .done {}).1 rfl).1
  simp [historyShown, State.watching] at leaf
  exact result_shows_ne .done blankScreen leaf

/-- **A history's later look that sends its log at once** sends something, where it should send
nothing. -/
theorem SubscriptionsExact.rejects_lookSends_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .history impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends (D := Session.wire.D) .history State.watching step) (g := step) _
      (lookSends_state .history State.watching step) _,
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen
            { tail := [blankLine] } .done {}).2
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, Session.wire, step, watched,
    flushed, State.phase, State.setWatch, State.queueTurn, Log.append, Log.push, historyCap] at leaf

/-- **A history's later look that keeps the state it had** keeps none of the lines that left, where
its log should mask them. -/
theorem SubscriptionsExact.rejects_keepsOn_look_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .look .history impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.keepsOn, impl] at held
  have same :
    reach State.init (keepsOn (D := Session.wire.D) .look .history State.watching step)
        (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}]) =
      reach State.init step
        (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}]) :=
    reach_then (f := keepsOn (D := Session.wire.D) .look .history State.watching step) (g := step) _
      (cleanHandshake ++ [historyLine]) _
      (reach_heard (f := keepsOn (D := Session.wire.D) .look .history State.watching step) (g :=
        step) _
        (fun s r => keepsOn_off .look .history State.watching step s _ (isOn_received rfl rfl r))
        (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_history];
        simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire])
  rw [same, reach_looked] at held
  obtain ⟨kept, holds, masks⟩ :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen
            { tail := [blankLine] } .done {}).2
        rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at holds
  subst holds
  simp [Log.append, Log.reads, Log.Masks] at masks

/-- **A history's flush that sends nothing while no line waits** sends nothing of the lines it
dropped. -/
theorem SubscriptionsExact.rejects_dropsUnsent :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.dropsUnsent impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen { dropped := 1 }])
  simp only [Machine.dropsUnsent, impl] at held
  rw [reach_states (f := dropsUnsent (D := Session.wire.D) State.watching step) (g := step) _
      (dropsUnsent_state State.watching step) _,
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} { dropped := 1 })
            blankScreen {} .done {}).2
        rfl).2.2.1
  simp [dropsUnsent, State.watching, Log.append, historyCap] at leaf

/-- **A history's flush that keeps the state it had** keeps the line it sent waiting. -/
theorem SubscriptionsExact.rejects_keepsOn_flush_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .history impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen { tail := [blankLine] }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .flush .history State.watching step) (g :=
      step) _ (Event.isOn .flush) (keepsOn_off .flush .history State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} { tail := [blankLine] })
            blankScreen {} .done {}).2
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire, Log.append, Log.push,
    historyCap] at leaf

/-- **An unopened attach's end sent as an update** answers no request, where it should answer its
own. -/
theorem SubscriptionsExact.rejects_unopenedUpdate :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unopenedUpdate impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.unopenedUpdate, impl] at held
  rw [reach_heard (f := unopenedUpdate (D := Session.wire.D) State.watching step) (g := step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_attach] at held
  have sent :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .done {} false none (.near {})).1
        rfl).2.2.2.1
  simp [unopenedUpdate, State.watching] at sent

/-- **An unopened attach's end that keeps the state it had** keeps the attach. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_attaching :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .attaching impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .attaching State.watching step)
      (g := step) _ (Event.isOn .ending) (keepsOn_off .ending .attaching State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_attach] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .done {} false none (.near {})).1
        rfl).2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An asked-for screen's end that sends nothing** answers its request with nothing, where it
should answer it with what the watch found. -/
theorem SubscriptionsExact.rejects_mutesOn_ending_asked :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .asked impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .ending .asked State.watching step) (g :=
      step) _ (mutesOn_state .ending .asked State.watching step) _,
    reach_screen] at held
  have sent :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at sent

/-- **An asked-for screen's end that keeps the state it had** keeps the watch. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_asked :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .asked impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .asked State.watching step) (g :=
      step) _ (Event.isOn .ending) (keepsOn_off .ending .asked State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_screen] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An open screen's end that sends nothing** sends no last update, where it should send one
that says what the watch found. -/
theorem SubscriptionsExact.rejects_mutesOn_ending_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .screen impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .ending .screen State.watching step) (g :=
      step) _ (mutesOn_state .ending .screen State.watching step) _,
    reach_shown] at held
  have sent :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at sent

/-- **An open screen's end that keeps the state it had** keeps the watch. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .screen impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .screen State.watching step) (g :=
      step) _ (Event.isOn .ending) (keepsOn_off .ending .screen State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An open history's end that sends nothing** sends no last update, where it should send one
that says what the watch found. -/
theorem SubscriptionsExact.rejects_mutesOn_ending_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .ending .history impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .ending .history State.watching step) (g :=
      step) _ (mutesOn_state .ending .history State.watching step) _,
    reach_looked] at held
  have sent :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen {} .done
            {}).2
        rfl).2.2.2.2.1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at sent

/-- **An open history's end that keeps the state it had** keeps the watch. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_history :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .history impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .history State.watching step) (g :=
      step) _ (Event.isOn .ending) (keepsOn_off .ending .history State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_looked] at held
  have leaf :=
    (((held protocolVersion rfl).1 (.integer 2) (Log.append historyCap {} {}) blankScreen {} .done
            {}).2
        rfl).2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A read that breaks the framing taken as a read of nothing** keeps the attach open. -/
theorem SubscriptionsExact.rejects_framingIgnored :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.framingIgnored impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.framingIgnored, impl] at held
  have same :
    reach State.init
        (framingIgnored (D := Session.wire.D) State.watching Session.wire.feed Session.wire.failed
          step)
        (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) =
      reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) :=
    reach_then (f :=
      framingIgnored (D := Session.wire.D) State.watching Session.wire.feed Session.wire.failed
        step)
      (g := step) _ (cleanHandshake ++ [attachLine]) _
      (reach_heard _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_attach]; rfl)
  rw [same, reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] brokenFrame [] .done {} false none
            (.near {})).2
        rfl).1
  simp [Streamed, framingIgnored, State.watching, feed_broken, step, readAttach, State.phase,
    streamed, feed_nothing, State.setWatch, State.queueTurn] at leaf

/-- **A read whose notifications go unsent** sends no last update when the framing breaks. -/
theorem SubscriptionsExact.rejects_silentReads :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.silentReads impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.silentReads, impl] at held
  rw [reach_states (f := silentReads step) (g := step) _ (silentReads_state step) _,
    reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] brokenFrame [] .done {} false none
            (.near {})).2
        rfl).1
  simp [Streamed, silentReads, State.watching, feed_broken, step, readAttach, State.phase, streamed,
    Link.settle, State.dropWatch] at leaf

/-- **A read that ends the attach and keeps the state it had** keeps the attach open. -/
theorem SubscriptionsExact.rejects_keepsOn_read_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .read .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.keepsOn, impl] at held
  have same :
    reach State.init (keepsOn (D := Session.wire.D) .read .stream State.watching step)
        (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) =
      reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) :=
    reach_then (f := keepsOn (D := Session.wire.D) .read .stream State.watching step) (g := step) _
      (cleanHandshake ++ [attachLine]) _
      (reach_heard (f := keepsOn (D := Session.wire.D) .read .stream State.watching step) (g :=
        step) _
        (fun s r => keepsOn_off .read .stream State.watching step s _ (isOn_received rfl rfl r))
        (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_attach];
        simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire])
  rw [same, reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] (Session.Wire.encode (.exited 0)) [] .done
            {} false none (.near {})).2
        rfl).1
  simp [Streamed, keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire,
    feed_frame (.exited 0) (by simp [Session.Wire.Msg.Fits]), Session.Wire.Msg.ends] at leaf

/-- **A read that ends the attach and sends its last update first** sends it before the answer to
the control the read confirms. -/
theorem SubscriptionsExact.rejects_notifiesFirst :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.notifiesFirst impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.notifiesFirst, impl] at held
  rw [reach_states (f := notifiesFirst step) (g := step) _ (notifiesFirst_state step) _,
    reach_nearSized] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} []
            (Session.Wire.encode .done ++ Session.Wire.encode (.exited 0)) [] .done {} false none
            (.near { fenced := [{ asker := .integer 3, keys := false }] })).2
        rfl).1
  simp [Streamed, notifiesFirst, State.watching, feed_ended, step, readAttach, State.phase,
    streamed, Link.heard, Link.settle, Session.Wire.Msg.ends, State.dropWatch] at leaf

/-- **A read dropped while bytes wait** loses the bytes it read. -/
theorem SubscriptionsExact.rejects_lossy :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lossy impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [] {},
          .read (.integer 2) (Session.Wire.encode (.output [65])) {}])
  simp only [Machine.lossy, impl] at held
  have opened :
    reach State.init (lossy (D := Session.wire.D) State.watching step)
        (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) =
      reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) :=
    reach_then (f := lossy (D := Session.wire.D) State.watching step) (g := step) _
      (cleanHandshake ++ [attachLine]) _ (reach_heard _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl)
      (by
        rw [reach_attach]; rfl)
  have same :
    reach State.init (lossy (D := Session.wire.D) State.watching step)
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            .read (.integer 2) (Session.Wire.encode (.output [65])) {}]) =
      reach State.init step
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            .read (.integer 2) (Session.Wire.encode (.output [65])) {}]) :=
    reach_then (f := lossy (D := Session.wire.D) State.watching step) (g := step) _
      (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) _ opened
      (by
        rw [reach_stream]; rfl)
  rw [same, reach_output] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [65] (Session.Wire.encode (.output [66])) []
            .done {} false none (.near {})).2
        rfl).1
  simp [Streamed, lossy, State.watching, Session.wire,
    feed_frame (.output [66]) (by simp [Session.Wire.Msg.Fits, Session.Wire.maxPayload]),
    Session.Wire.shown, Session.Wire.Msg.ends, Link.heard] at leaf

/-- **A flush that sends an update while nothing waits** sends one, where it should send
nothing. -/
theorem SubscriptionsExact.rejects_emptyOutput :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.emptyOutput impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.emptyOutput, impl] at held
  rw [reach_states (f := emptyOutput (D := Session.wire.D) State.watching step) (g := step) _
      (emptyOutput_state State.watching step) _,
    reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .done {} false none (.near {})).2
          rfl).2.1
      rfl
  simp [emptyOutput, State.watching] at leaf

/-- **A flush that sends nothing** sends no update of the bytes that wait. -/
theorem SubscriptionsExact.rejects_holdsUpdates :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.holdsUpdates impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [] {},
          .read (.integer 2) (Session.Wire.encode (.output [65])) {}])
  simp only [Machine.holdsUpdates, impl] at held
  rw [reach_avoiding (f := holdsUpdates step) (g := step) _ (Event.isOn .flush)
      (holdsUpdates_off step) _ (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_output] at held
  obtain ⟨params, sent, -⟩ :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [65] [] [] .done {} false none (.near {})).2
          rfl).2.2.1
      (by simp)
  simp [holdsUpdates] at sent

/-- **A stream's flush that keeps the state it had** keeps the bytes it sent waiting. -/
theorem SubscriptionsExact.rejects_keepsOn_flush_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [] {},
          .read (.integer 2) (Session.Wire.encode (.output [65])) {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .flush .stream State.watching step) (g :=
      step) _ (Event.isOn .flush) (keepsOn_off .flush .stream State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_output] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [65] [] [] .done {} false none (.near {})).2
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **An open attach's end that keeps the state it had** keeps the attach. -/
theorem SubscriptionsExact.rejects_keepsOn_ending_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .ending .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .ending .stream State.watching step) (g :=
      step) _ (Event.isOn .ending) (keepsOn_off .ending .stream State.watching step) _
      (avoids_lines (o := .ending) rfl rfl _ rfl),
    reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .done {} false none (.near {})).2
        rfl).2.2.2.2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A screen's first look answered with a result that shows nothing** answers without the
screen. -/
theorem SubscriptionsExact.rejects_screenUnshown :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.screenUnshown impl json.result) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.screenUnshown, impl] at held
  rw [reach_heard (f := screenUnshown (D := Session.wire.D) State.watching json.result step) (g :=
      step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_screen] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).1
  simp [screenUnshown, State.watching] at leaf
  exact result_shows_ne .done blankScreen leaf.symm

/-- **A screen's first look that keeps the state it had** keeps the watch asked, where it should
open it on the screen. -/
theorem SubscriptionsExact.rejects_keepsOn_look_asked :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .look .asked impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .look .asked State.watching step) (g :=
      step) _ (Event.isOn .look) (keepsOn_off .look .asked State.watching step) _
      (avoids_lines (o := .look) rfl rfl _ rfl),
    reach_screen] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).1
        rfl).2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at leaf

/-- **A screen's later look that sends its changes at once** sends something, where it should
send nothing. -/
theorem SubscriptionsExact.rejects_lookSends_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookSends .screen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.lookSends, impl] at held
  rw [reach_states (f := lookSends (D := Session.wire.D) .screen State.watching step) (g := step) _
      (lookSends_state .screen State.watching step) _,
    reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen movedScreen {} .done
            {}).2.1
        rfl).1
  simp [lookSends, Event.occasion?, State.watching, Watch.kind, Session.wire, step, watched,
    flushed, State.phase, State.setWatch, State.queueTurn, blankScreen, movedScreen] at leaf

/-- **A screen's later look that also takes the state a flush leaves** takes the subscriber for
told of a screen it was not sent. -/
theorem SubscriptionsExact.rejects_lookFlushes_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.lookFlushes .screen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.lookFlushes, impl] at held
  have same :
    reach State.init (lookFlushes (D := Session.wire.D) .screen State.watching step)
        (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]) =
      reach State.init step
        (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]) :=
    reach_then (f := lookFlushes (D := Session.wire.D) .screen State.watching step) (g := step) _
      (cleanHandshake ++ [screenLine]) _
      (reach_heard (f := lookFlushes (D := Session.wire.D) .screen State.watching step) (g := step)
        _ (fun s r => lookFlushes_received .screen State.watching step s r) (fun _ _ _ => rfl) _
        rfl)
      (by
        rw [reach_screen];
        simp [lookFlushes, Event.occasion?, State.watching, Watch.kind, Session.wire])
  rw [same, reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen movedScreen {} .done
            {}).2.1
        rfl).2.1
  simp [lookFlushes, Event.occasion?, State.watching, Watch.kind, Session.wire, step, watched,
    flushed, State.phase, State.setWatch, State.queueTurn, State.dropTurn, blankScreen,
    movedScreen] at leaf

/-- **A screen's flush that sends an update when nothing changed** sends one, where it should send
nothing. -/
theorem SubscriptionsExact.rejects_chattyScreen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.chattyScreen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
  simp only [Machine.chattyScreen, impl] at held
  rw [reach_states (f := chattyScreen (D := Session.wire.D) State.watching step) (g := step) _
      (chattyScreen_state State.watching step) _,
    reach_shown] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen blankScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.1
  simp [chattyScreen, State.watching] at leaf

/-- **A screen's flush that keeps the state it had** keeps the subscriber told of the screen
before the one it sent. -/
theorem SubscriptionsExact.rejects_keepsOn_flush_screen :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .flush .screen impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [screenLine, .watched (.integer 2) blankScreen {}, .watched (.integer 2) movedScreen {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .flush .screen State.watching step) (g :=
      step) _ (Event.isOn .flush) (keepsOn_off .flush .screen State.watching step) _
      (avoids_lines (o := .flush) rfl rfl _ rfl),
    reach_relooked] at held
  have leaf :=
    (((held protocolVersion rfl).2.2.1 (.integer 2) blankScreen movedScreen blankScreen {} .done
            {}).2.1
        rfl).2.2.2.1
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Session.wire, blankScreen,
    movedScreen] at leaf

/-- **A free writer that closes the subscription once it told it** closes the subscription that
should stay open. -/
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

/-- **A free writer that keeps the state it had** keeps the subscriber told of records before the
latest it sent. -/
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

/-- **A free writer that then holds the state a listing of nothing leaves** forgets the latest
records. -/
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

/-- **An opening that also sends its records as an update** sends something, where it should send
nothing. -/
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

/-- **A connection that takes no opening once it told records** keeps the records it told before
the opening's. -/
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

/-- **An opening that then holds the state a listing of nothing leaves** holds none of the
records it opened with as the latest. -/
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

/-- **A listing of nothing that closes the subscription** closes the subscription that should
stay open. -/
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

/-- **A connection that forgets its sessions table each time a request answers** holds records
told, none, once a request answers before its listing has come, where it should tell nothing. -/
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

/-- **A listing taken as told** takes the subscriber for told of records it was not sent. -/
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

/-- **A connection that takes no listing after the opening** holds the opening's records as the
latest, not the listing's. -/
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

/-- **A connection whose sessions table never opens** tells its subscriber none of the records
its opening found. -/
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

/-- **A connection that reads as having told its subscriber nothing** tells it none of the records
its opening found. -/
theorem SubscriptionsExact.rejects_toldless :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.toldless impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine])
  simp only [Machine.toldless, impl] at held
  rw [reach_subscribed] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.1 (.integer 2) [] rfl).2.2.1
  simp at leaf

/-- **A connection that reads as holding no latest records** holds none of the records its
opening found as the latest. -/
theorem SubscriptionsExact.rejects_latestless :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.latestless impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [subscribeLine])
  simp only [Machine.latestless, impl] at held
  rw [reach_subscribed] at held
  have leaf := ((held protocolVersion rfl).2.2.2.2.2.2.1 (.integer 2) [] rfl).2.2.2
  simp at leaf

/-- **A connection that ends a watch as though its request had said nothing** answers an
asked-for screen's request without the line its request said, where it should answer with what its
request said. -/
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

/-- **A connection that ends a watch whose session ended as though it heard that ending's answer**
sends an open screen's last update without how the session ended, where its `closed` should show
it. -/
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

/-- **A connection whose stream's last update at a read says that the attach was refused** closes
an attach whose session's program exited without what its request said, where its `closed` should
say how the attach ended. -/
theorem SubscriptionsExact.rejects_endsRefused :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.endsRefused (Result.of C.answer C.code .refused {}).json impl) json C Sc R
        colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.endsRefused, impl] at held
  rw [reach_states (f := endsRefused _ step) (g := step) _ (endsRefused_state _ step) _,
    reach_stream] at held
  have leaf :=
    (((held protocolVersion rfl).2.1 (.integer 2) {} [] (Session.Wire.encode (.exited 0)) [] .done
            {} false none (.near {})).2
        rfl).1
  simp [Streamed, endsRefused, State.watching, Session.wire,
    feed_frame (.exited 0) (by simp [Session.Wire.Msg.Fits]), Session.Wire.Msg.ends, step,
    readAttach, State.phase, streamed, Link.heard, Link.settle, State.dropWatch,
    Output.update_withClosed, endResult, Result.of, callShows, Said.shows, endRecord, Stop.found,
    Result.json, Shows.members, optional, strings, tableOf_eq_tableOf_iff, List.lookup] at leaf

end

end Linger.App.Serve
