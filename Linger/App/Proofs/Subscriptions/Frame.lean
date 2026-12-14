module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Table

/-! # Subscriptions are exact: a connection's first state and each event's frame

The refutations behind the kills of `subscriptions_exact` whose wrong part is linger's connection
with its first state or the frame of an event made wrong (`Machine`): a subscription, a watch, told
records or latest records in its first state; a new subscription's opening of the records the open
one told; a watch a request's answer ends; an effect, written at the writer's being free or at a
listing before the subscriber was told anything, that the event does not own; and an answer or a
notification of a watch at an event that takes none of its kind: an open screen's answer at its
end, an attach's asked for at a screen's look, a history's update at a read and a screen's answer
asked for at its `session/detach`. Each holds of the wrong connection's first state, or of a state
linger's connection reaches from a clean handshake and what followed it, which the wrong connection
reaches too, and of the event its kill gives. -/

namespace Linger.App.Serve

open ExactJSON (Value)
open Terminal

/-! ## Runs a wrong connection steps as linger's -/

/-- **A connection that takes the records the open subscription told as a new one's steps as
linger's** from a state that told none. -/
theorem keepsTold_untold (s : State) (untold : s.toldRecords = none) (ev : Event) :
    keepsTold State.subscription State.told step s ev = step s ev := by
  cases ev <;> try rfl
  dsimp only [keepsTold]
  rw [show State.told s = none from untold]
  cases State.subscription s <;> rfl

/-- **Over lines, from a state that told none, a connection that takes the records the open
subscription told as a new one's reaches linger's states**, none of which told anything. -/
theorem reach_keepsTold (evs : List Event) (lines : ∀ ev ∈ evs, ∃ r, ev = .received r) :
    ∀ s : State,
      s.toldRecords = none →
        reach s (keepsTold State.subscription State.told step) evs = reach s step evs ∧
          (reach s step evs).toldRecords = none := by
  induction evs with
  | nil =>
    intro s untold; exact ⟨rfl, untold⟩
  | cons ev evs ih =>
    intro s untold
    obtain ⟨r, rfl⟩ := lines ev List.mem_cons_self
    have next : (step s (.received r)).1.toldRecords = none := by
      rcases line_table s r with ⟨-, kept, -⟩ | ⟨cleared, -, -⟩
      · rw [kept]
        exact untold
      · exact cleared
    have rest := ih (fun e he => lines e (List.mem_cons_of_mem _ he)) _ next
    show
      reach (keepsTold State.subscription State.told step s (.received r)).1
            (keepsTold State.subscription State.told step) evs =
          reach (step s (.received r)).1 step evs ∧
        _
    rw [keepsTold_untold s untold]
    exact rest

/-- **A connection that writes more where its subscriber was told nothing holds the states the
connection it wraps holds.** -/
theorem addsUntold_fst {σ : Type} (phase : σ → Phase) (told : σ → Option (List Record))
    (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (addsUntold phase told extra step s ev).1 = (step s ev).1 := by
  have untold_fst : ∀ ev, (untold phase told extra step s ev).1 = (step s ev).1 := by
    intro ev
    unfold untold
    split <;> rfl
  cases ev <;>
    first
    | rfl
    | exact untold_fst _

/-- **A connection that writes more at each event holds the states the connection it wraps holds**,
from its first state. -/
theorem reach_addsAt (extra : State → Event → List Effect) (evs : List Event) :
    reach State.init (addsAt extra step) evs = reach State.init step evs :=
  reach_states State.init (fun _ _ => rfl) evs

/-! ## States the kills hold -/

/-- **A history's first look opens its watch**, holding the lines it left to send. -/
theorem reach_historyShown :
    reach State.init step (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .history (Log.append historyCap {} {}))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}] =
        (cleanHandshake ++ [historyLine]) ++ [.watched (.integer 2) blankScreen {}]
      from rfl,
    reach_append, reach_history]
  simp [reach, step, watched, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]

/-- `sessions/subscribe`, as the request 3. -/
def subscribeThree : Event :=
  .received (.ok (request (.integer 3) "sessions/subscribe" (.table #[])))

/-- The state `reach_opened` names: the subscription 2, which told no records. -/
def openedTwo : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
     toldRecords := some [], latestRecords := some [] } :
    StateRec)

/-- `openedTwo` after `subscribeThree`, as linger steps it: the subscription 3, which told
nothing. -/
def subscribedThree : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 3) } :
    StateRec)

/-- `openedTwo` after `subscribeThree`, as a connection that takes the records the open
subscription told as a new one's steps it: the subscription 3, which told no records. -/
def keptThree : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 3),
     toldRecords := some [], latestRecords := some [] } :
    StateRec)

/-- **A connection that takes the records the open subscription told as a new one's opens the
sessions table as linger's does** from a clean handshake, `sessions/subscribe` and its listing. -/
theorem reach_keptOpened :
    reach State.init (keepsTold State.subscription State.told step)
        (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) =
      openedTwo := by
  rw [show
      cleanHandshake ++ [subscribeLine, .opened (.integer 2) []] =
        (cleanHandshake ++ [subscribeLine]) ++ [.opened (.integer 2) []]
      from rfl,
    reach_append]
  have lines : ∀ ev ∈ cleanHandshake ++ [subscribeLine], ∃ r, ev = .received r := by
    intro ev he
    simp only [cleanHandshake, subscribeLine, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  rw [(reach_keepsTold _ lines State.init rfl).1]
  show _ = openedTwo
  rw [show
      openedTwo = reach State.init step (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []])
      from reach_opened.symm,
    reach_append]
  rfl

/-- **`sessions/subscribe` of 3 after the subscription 2 opens 3** in linger's connection, which has
told it nothing. -/
theorem step_subscribeThree : (step openedTwo subscribeThree).1 = subscribedThree := by
  have read :
    Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  unfold subscribeThree
  rw [stream_line openedTwo (request (.integer 3) "sessions/subscribe" (.table #[])) (.integer 3)
      "sessions/subscribe" (.table #[]) .«sessions/subscribe» (request?_request _ _ _) read rfl
      protocolVersion rfl (by rfl)]
  rfl

/-- **`sessions/subscribe` of 3 after the subscription 2 opens 3 having told the records 2 told**
in a connection that takes the records the open subscription told as a new one's. -/
theorem keepsTold_subscribeThree :
    (keepsTold State.subscription State.told step openedTwo subscribeThree).1 = keptThree := by
  have opened := step_subscribeThree
  have two : State.subscription openedTwo = some (.integer 2) := rfl
  have told : State.told openedTwo = some [] := rfl
  have three : State.subscription subscribedThree = some (.integer 3) := rfl
  have listed : (step subscribedThree (.opened (.integer 3) [])).1 = keptThree := rfl
  have other : (ExactJSON.RPC.RequestId.integer 3 = ExactJSON.RPC.RequestId.integer 2) = False := by
    simp
  unfold subscribeThree at opened
  simp only [keepsTold, subscribeThree, two, told, opened, three, other, ite_false, listed]

/-! ## The kills -/

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}

/-- **A connection that reads as subscribed under 0 until it is ready** holds a subscription in its
first state, where it should hold none. -/
theorem SubscriptionsExact.rejects_subscribedAtStart :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.subscribedAtStart impl) json C Sc R colCount utf8s trim P := by
  intro h
  exact Option.some_ne_none _ h.2.2.2.2.1.1

/-- **A connection that reads as watching a screen under 0 until it is ready** holds a watch in its
first state, where it should hold none. -/
theorem SubscriptionsExact.rejects_watchedAtStart :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.watchedAtStart impl) json C Sc R colCount utf8s trim P := by
  intro h
  exact Option.some_ne_none _ (h.2.2.2.2.1.2.2.2.1 (.integer 0))

/-- **A connection that reads as having told no records from its first state** has told records
in its first state, where it should have told nothing. -/
theorem SubscriptionsExact.rejects_toldAtStart :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.toldAtStart impl) json C Sc R colCount utf8s trim P := by
  intro h
  exact Option.some_ne_none _ h.2.2.2.2.1.2.1

/-- **A connection that reads as holding no records as the latest from its first state** holds
latest records in its first state, where it should hold none. -/
theorem SubscriptionsExact.rejects_latestAtStart :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.latestAtStart impl) json C Sc R colCount utf8s trim P := by
  intro h
  exact Option.some_ne_none _ h.2.2.2.2.1.2.2.1

/-- **A connection that takes the records the open subscription told as a new one's** has told
records once a line opens another subscription, where it should have told nothing. -/
theorem SubscriptionsExact.rejects_keepsTold :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsTold impl) json C Sc R colCount utf8s trim P := by
  intro h
  have held :
    TableKept json.reader State.phase State.subscription State.told State.latest
      (keepsTold State.subscription State.told step)
      (reach State.init (keepsTold State.subscription State.told step)
        (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]))
      subscribeThree :=
    h.2.2.2.1 (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) subscribeThree
  rw [reach_keptOpened] at held
  unfold TableKept at held
  rw [keepsTold_subscribeThree] at held
  simp [subscribeThree, openedTwo, keptThree, State.subscription, State.told, State.latest] at held

/-- **A connection that ends the watch 2 each time a request performed for a line's call answers**
ends a screen's watch at an answer, an event that names no watch. -/
theorem SubscriptionsExact.rejects_dropsWatchOnAnswer :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.dropsWatchOnAnswer impl) json C Sc R colCount utf8s trim P := by
  intro h
  have held :
    WatchesKept json.reader State.watching (dropsOnAnswer step)
      (reach State.init (dropsOnAnswer step) (cleanHandshake ++ [screenLine]))
      (.answered (.call 0) .done {}) :=
    (h.2.2.2.2.1.2.2.2.2 (cleanHandshake ++ [screenLine]) (.answered (.call 0) .done {})).1
  rw [reach_heard (f := dropsOnAnswer step) (g := step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    reach_screen] at held
  rcases held (.integer 2) with kept | named
  · exact Option.some_ne_none _ kept.symm
  · exact named

/-- **Each effect a connection that writes more where its subscriber was told nothing writes, at a
state linger's connection reaches, is one the event owns**, if that connection meets the frame. -/
theorem SubscriptionsExact.untold_owns {extra : State → Event → List Effect}
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (impl.withUntold extra) json C Sc R colCount utf8s trim P)
    (evs : List Event) (ev : Event) :
    ∀ e ∈ (addsUntold State.phase State.told extra step (reach State.init step evs) ev).2,
      ev.Owns json.reader (State.told (reach State.init step evs))
        (State.latest (reach State.init step evs)) (State.watching (reach State.init step evs))
        e := by
  have held :
    EffectsNamed json.reader State.told State.latest State.watching
      (addsUntold State.phase State.told extra step)
      (reach State.init (addsUntold State.phase State.told extra step) evs) ev :=
    (h.2.2.2.2.1.2.2.2.2 evs ev).2.1
  rw [reach_states State.init (addsUntold_fst State.phase State.told extra step)] at held
  exact held

/-- **A connection that sends an empty `sessions/changed` when the writer is free before it told
its subscriber anything** writes `sessions/changed` before it told records, which no event owns. -/
theorem SubscriptionsExact.rejects_writesUntold :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.writesUntold impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned := h.untold_owns (cleanHandshake ++ [subscribeLine]) .writable
  rw [reach_subscribed] at owned
  exact Bool.false_ne_true ((owned _ (List.mem_singleton_self _)).1 rfl).2.1

/-- **A connection that sends a listing's records as `sessions/changed` before it told its
subscriber anything** writes `sessions/changed` at a listing, which only the writer's being free
owns. -/
theorem SubscriptionsExact.rejects_samplesLoud :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.samplesLoud impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned := h.untold_owns (cleanHandshake ++ [subscribeLine]) (.sampled [])
  rw [reach_subscribed] at owned
  cases ((owned _ (List.mem_singleton_self _)).1 rfl).1

/-- **A connection that answers the request 0 when the writer is free** answers a request at an
event that is no request's answer, no line and no watch's. -/
theorem SubscriptionsExact.rejects_answersFree :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersFree impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned := h.untold_owns cleanHandshake .writable
  rw [reach_cleanHandshake] at owned
  rcases owned _ (List.mem_singleton_self _) with ⟨_, _, answered⟩ | ⟨_, line, -⟩ |
    ⟨_, _, looked, -⟩ | ⟨_, tabled, -⟩ | ⟨⟨_, _, ended⟩, -⟩ | ⟨_, read, -⟩ | ⟨_, parted, -⟩
  · cases answered
  · cases line
  · cases looked
  · cases tabled
  · cases ended
  · cases read
  · cases parted

/-- **A connection that performs `kill` when the writer is free** performs a request at an event
that is no line. -/
theorem SubscriptionsExact.rejects_performsFree :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.performsFree impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned := h.untold_owns cleanHandshake .writable
  rw [reach_cleanHandshake] at owned
  obtain ⟨_, heard⟩ := owned _ (List.mem_singleton_self _)
  cases heard

/-- **A connection that sends the screen watch 2's latest look whole when the writer is free**
notifies the watch at an event that is not its flush or its end, and no read of an attach. -/
theorem SubscriptionsExact.rejects_screensFree :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.screensFree impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned :=
    h.untold_owns (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]) .writable
  rw [reach_shown] at owned
  obtain ⟨_, -, ⟨flushed | ⟨_, _, ended⟩, -⟩ | ⟨⟨_, read⟩, -⟩⟩ :=
    (owned _ (List.mem_singleton_self _)).2 (by decide)
  · cases flushed
  · cases ended
  · cases read

/-- **A connection that writes the line `null` when the writer is free** writes a response at an
event that is no line and no request's answer. -/
theorem SubscriptionsExact.rejects_respondsFree :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.respondsFree impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned := h.untold_owns cleanHandshake .writable
  rw [reach_cleanHandshake] at owned
  rcases owned _ (List.mem_singleton_self _) with ⟨_, heard⟩ | ⟨_, _, _, answered⟩
  · cases heard
  · cases answered

/-- **A connection that answers every control the watch 2's link awaits when the writer is free**
answers a control at an event that is not the watch's. -/
theorem SubscriptionsExact.rejects_repliesFree :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.repliesFree impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned :=
    h.untold_owns
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [], typing (.integer 3) (.integer 2) (Base64.encode [97])])
      .writable
  rw [reach_nearTyped] at owned
  rcases owned _ (List.mem_singleton_self _) with
    ⟨_, _, _, -, -, -, ⟨_, heard, -⟩ | ⟨_, read⟩ | ⟨_, parted⟩ | ⟨_, _, ended⟩ | ⟨_, replied⟩⟩
  · cases heard
  · cases read
  · cases parted
  · cases ended
  · cases replied

/-- **A connection that relays a size to the watch 2 when the writer is free** relays at an event
that is no control of the attach and no read of its connection. -/
theorem SubscriptionsExact.rejects_relaysFree :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.relaysFree impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned := h.untold_owns (cleanHandshake ++ [attachLine, .read (.integer 2) []]) .writable
  rw [reach_stream] at owned
  rcases owned _ (List.mem_singleton_self _) with ⟨_, heard, -⟩ | ⟨_, read⟩
  · cases heard
  · cases read

/-- **Each effect a connection that writes more at each event writes, at a state linger's
connection reaches, is one the event owns**, if that connection meets the frame. -/
theorem SubscriptionsExact.addsAt_owns {extra : State → Event → List Effect}
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (impl.addsAt extra) json C Sc R colCount utf8s trim P)
    (evs : List Event) (ev : Event) :
    ∀ e ∈ (addsAt extra step (reach State.init step evs) ev).2,
      ev.Owns json.reader (State.told (reach State.init step evs))
        (State.latest (reach State.init step evs)) (State.watching (reach State.init step evs))
        e := by
  have held :
    EffectsNamed json.reader State.told State.latest State.watching (addsAt extra step)
      (reach State.init (addsAt extra step) evs) ev :=
    (h.2.2.2.2.1.2.2.2.2 evs ev).2.1
  rw [reach_addsAt] at held
  exact held

/-- **A connection that answers an open screen again at its end** answers a watch at its end that
is no longer asked for, when only a watch not answered yet takes an answer there. -/
theorem SubscriptionsExact.rejects_answersEnd :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersEnd impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned :=
    h.addsAt_owns (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}])
      (.unwatched (.integer 2) .done {})
  have written :
    Effect.answer (.integer 2) .null ∈
      answersEnd State.phase State.watching
        (reach State.init step
          (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]))
        (.unwatched (.integer 2) .done {}) := by
    rw [reach_shown]
    exact List.mem_singleton_self _
  have owns := owned _ (List.mem_append_right _ written)
  rw [reach_shown] at owns
  rcases owns with ⟨_, _, answered⟩ | ⟨_, line, -⟩ | ⟨_, _, looked, -⟩ | ⟨_, tabled, -⟩ |
    ⟨-, w, held, unanswered⟩ | ⟨_, read, -⟩ | ⟨_, parted, -⟩
  · cases answered
  · cases line
  · cases looked
  · cases tabled
  · simp [State.watching] at held
    subst held
    exact unanswered
  · cases read
  · cases parted

/-- **A connection that answers an attach asked for at a screen's look** answers a watch at a look
that answers only a screen or a history asked for. -/
theorem SubscriptionsExact.rejects_answersLook :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersLook impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned :=
    h.addsAt_owns (cleanHandshake ++ [attachLine]) (.watched (.integer 2) blankScreen {})
  have written :
    Effect.answer (.integer 2) .null ∈
      answersLook State.phase State.watching
        (reach State.init step (cleanHandshake ++ [attachLine]))
        (.watched (.integer 2) blankScreen {}) := by
    rw [reach_attach]
    exact List.mem_singleton_self _
  have owns := owned _ (List.mem_append_right _ written)
  rw [reach_attach] at owns
  rcases owns with ⟨_, _, answered⟩ | ⟨_, line, -⟩ | ⟨_, _, -, _, held⟩ | ⟨_, tabled, -⟩ |
    ⟨⟨_, _, ended⟩, -⟩ | ⟨_, read, -⟩ | ⟨_, parted, -⟩
  · cases answered
  · cases line
  · simp [State.watching] at held
  · cases tabled
  · cases ended
  · cases read
  · cases parted

/-- **A connection that sends an open history's update at a read** notifies a watch at a read,
which notifies only an attach. -/
theorem SubscriptionsExact.rejects_notifiesRead :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.notifiesRead impl) json C Sc R colCount utf8s trim P := by
  intro h
  have owned :=
    h.addsAt_owns (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}])
      (.read (.integer 2) [])
  have written :
    Effect.notify "session/history/changed"
        (Log.update (.integer 2) (Log.append historyCap {} {})) ∈
      notifiesRead State.phase State.watching
        (reach State.init step
          (cleanHandshake ++ [historyLine, .watched (.integer 2) blankScreen {}]))
        (.read (.integer 2) []) := by
    rw [reach_historyShown]
    exact List.mem_singleton_self _
  have owns := owned _ (List.mem_append_right _ written)
  rw [reach_historyShown] at owns
  obtain ⟨id, names, ⟨heard, -⟩ | ⟨⟨_, read⟩, w, held, attach⟩⟩ := owns.2 (by decide)
  · rcases heard with flushed | ⟨_, _, ended⟩
    · cases flushed
    · cases ended
  · cases read
    simp [State.watching] at held
    subst held
    exact attach

/-- **A connection that answers a screen asked for at its `session/detach`** answers a watch at a
line that detaches, which answers only an attach or a table. -/
theorem SubscriptionsExact.rejects_answersDetach :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersDetach impl json.reader) json C Sc R colCount utf8s trim P := by
  intro h
  obtain ⟨line, read⟩ := detaching_line (.integer 3) (.integer 2)
  have owned := h.addsAt_owns (cleanHandshake ++ [screenLine]) (detaching (.integer 3) (.integer 2))
  have written :
    Effect.answer (.integer 2) .null ∈
      answersDetach Method.reader State.phase State.watching
        (reach State.init step (cleanHandshake ++ [screenLine]))
        (detaching (.integer 3) (.integer 2)) := by
    rw [reach_screen]
    simp only [answersDetach, detaching, line, read]
    exact List.mem_singleton_self _
  have owns := owned _ (List.mem_append_right _ written)
  rw [reach_screen] at owns
  have calls := Calls_request Method.reader line
  rw [read] at calls
  rcases owns with ⟨_, _, answered⟩ |
    ⟨_, heard, ⟨within, -⟩ | ⟨-, ⟨_, _, held⟩ | ⟨_, _, _, held⟩⟩⟩ | ⟨_, _, looked, -⟩ |
    ⟨_, tabled, -⟩ | ⟨⟨_, _, ended⟩, -⟩ | ⟨_, bytes, -⟩ | ⟨_, parted, -⟩
  · cases answered
  · cases heard
    change Method.«sessions/unsubscribe» _ ∈ Calls Method.reader _ at within
    rw [calls] at within
    simp at within
  · simp [State.watching] at held
  · simp [State.watching] at held
  · cases looked
  · cases tabled
  · cases ended
  · cases bytes
  · cases parted

end

end Linger.App.Serve
