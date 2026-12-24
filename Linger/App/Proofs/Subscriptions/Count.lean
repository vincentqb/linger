module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Table
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches

/-! # Subscriptions are exact: what an event writes once, performs and answers

The refutations behind the kills of `subscriptions_exact` whose wrong part is linger's connection
writing again, after what it writes at an event, the first effect a pick picks of them (`twice`):
keys relayed for no control, an answer to a subscription's request or a control's answer at
`sessions/unsubscribe`, an end's answer or its last update, `sessions/subscribe` performed, or
`session/send` performed at a batch of notifications; or performing at a batch another request
than the one its call asks for (`performsAs`). Each wrong connection reaches the states linger's
does, and at a state linger's connection reaches from a clean handshake and what followed it, the
event its kill gives writes a subject twice, performs a request twice or one no call asks for, or
answers a control twice, which the effects' counts refuse (`EffectsCounted`). -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

/-! ## Runs a wrong connection steps as linger's -/

/-- **A connection that writes again what a pick picks reaches linger's states.** -/
theorem reach_twice (pick : State → Event → Effect → Bool) (evs : List Event) :
    reach State.init (twice pick step) evs = reach State.init step evs :=
  reach_states State.init (fun _ _ => rfl) evs

/-- What a connection that writes again what a pick picks writes, of what linger's writes. -/
theorem twice_snd (pick : State → Event → Effect → Bool) (s : State) (ev : Event)
    {effects : List Effect} (h : (step s ev).2 = effects) :
    (twice pick step s ev).2 = effects ++ (effects.filter (pick s ev)).take 1 := by
  show (step s ev).2 ++ ((step s ev).2.filter (pick s ev)).take 1 = _
  rw [h]

/-- **A connection that performs at a batch another request steps to linger's states.** -/
theorem performsAs_fst (request : Api.Request) (s : State) (ev : Event) :
    (performsAs request step s ev).1 = (step s ev).1 := by
  unfold performsAs
  split <;> rfl

/-! ## Counts a list breaks -/

/-- A list whose head it holds again is not one of distinct elements. -/
theorem not_nodup_of_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) : ¬(a :: l).Nodup :=
  fun nodup => (List.nodup_cons.mp nodup).1 h

/-- Two elements are no sublist of a list of at most one. -/
theorem not_two_sublist {α : Type} {a b : α} {l : List α} (short : l.length ≤ 1) :
    ¬[a, b].Sublist l := fun sub => Nat.not_succ_le_self 1 (Nat.le_trans sub.length_le short)

/-- Distinct elements that are each `k` are at most one, so what `g` gives of them is at most what
it gives of `k`. -/
theorem flatMap_short {α β : Type} {g : α → List β} {ids : List α} {k : α} (distinct : ids.Nodup)
    (only : ∀ id ∈ ids, id = k) (short : (g k).length ≤ 1) : (ids.flatMap g).length ≤ 1 :=
  match ids, distinct, only with
  | [], _, _ => Nat.zero_le _
  | [x], _, only => by
    rw [only x (List.mem_singleton.mpr rfl)]
    simpa using short
  | x :: y :: _, distinct, only =>
    absurd
      ((only x (List.mem_cons_self ..)).trans
          (only y (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm ▸
        List.mem_cons_self ..)
      (List.nodup_cons.mp distinct).1

/-- A line of one request asks for at most one request to be performed. -/
theorem requests_single {v : Value} {asked : Option Id} {method : String} {params : Value}
    (h : ExactJSON.RPC.request? v = some (asked, method, params)) :
    ((Event.received (.ok v)).requests Method.reader Call.request?).length ≤ 1 := by
  show ((Calls Method.reader (.ok v)).filterMap _).length ≤ 1
  rw [Calls_request Method.reader h]
  split
  · exact List.length_filterMap_le _ _
  · exact Nat.zero_le _

/-- `sessions/unsubscribe` of `key` names only the watch `key`. -/
theorem names_unsubscribe {key id : Id} (h : (unsubscribeLine key).Names Method.reader id) :
    id = key := by
  have asked :
    ExactJSON.RPC.request?
        (request key "sessions/unsubscribe" (Subscription.json { subscription := key })) =
      some (some key, "sessions/unsubscribe", Subscription.json { subscription := key }) :=
    request?_request key "sessions/unsubscribe" [("subscription", key.value)]
  rcases h with ⟨v, params, hv, opens⟩ | ⟨m, held, ends⟩
  · cases hv
    rw [asked] at opens
    simp at opens
  · rw [Calls_request Method.reader asked, read_unsubscribe] at held
    rw [List.mem_singleton.mp held] at ends
    rcases ends with ends | ends
    · exact (Option.some.inj ends).symm
    · cases ends

/-! ## The runs and their effects -/

/-- A ready connection's line that holds one notification alone, of a call `Method.reader` reads
and that is no handshake's, whose call its handling answers at once: what the handling writes, and
no response. -/
theorem step_notified (s : State) (v : Value) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (none, method, params))
    (read : Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (greets : m.greets = false) (effects : List Effect)
    (answer : Except ExactJSON.RPC.Error (Api.Found × Shows))
    (handled : (handleCall (some none) (s.nextTicket + maxAsks) s m).2 = (effects, .now answer)) :
    (step s (.received (.ok v))).2 = effects := by
  have hs : single (.ok v) = some none := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show (received s (.ok v)).2 = _
  simp only [received, hs, hc, greets, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handled, List.append_nil]
  cases answer <;>
    simp [Slot.streams, Slot.waits, Slot.answer?, respondIn_notification Method.reader asked]

/-- What a ready connection writes at `sessions/unsubscribe` of `key`, as the request `key`: what
`unsubscribe` writes, then the answer `done`. -/
theorem unsubscribe_effects (s : State) (version : String) (ready : s.phase = .ready version)
    (key : Id) (effects : List Effect)
    (handled : (unsubscribe s key).2 = (effects, .now (.ok (.done, {})))) :
    (step s (unsubscribeLine key)).2 =
      effects ++ [.respond (ExactJSON.RPC.response key (.ok (result .done {})))] := by
  have h :=
    step_answered_call s _ key _ _ _
      (request?_request key "sessions/unsubscribe" [("subscription", key.value)])
      (read_unsubscribe key) rfl (unsubscribe s key).1 effects (.ok (.done, {}))
      (by
        simp only [handleCall, ready, readyCall]; rw [← handled])
  exact congrArg Prod.snd h

/-- `sessions/unsubscribe` is a message of its own. -/
theorem unsubscribing_line (key : Id) : unsubscribing (unsubscribeLine key) = true := by
  show
    (ExactJSON.RPC.request?
            (request key "sessions/unsubscribe" (.tableOf [("subscription", key.value)]))).any
        (fun r => r.2.1 == "sessions/unsubscribe") =
      true
  rw [request?_request]
  rfl

/-- The state of a ready connection whose screen watch 2 was asked for. -/
abbrev screenAsked : State :=
  { stage := .ready protocolVersion, clientName := "leanvim",
    watches := [(.integer 2, .asked false)] }

/-- The state of a ready connection whose attach 2 is open and writable. -/
abbrev streamOpen : State :=
  { stage := .ready protocolVersion, clientName := "leanvim",
    watches := [(.integer 2, .stream false {} [] (.near {}))], queue := [.watch (.integer 2)] }

/-- The state of a ready connection whose attach 2 awaits its daemon's confirmation of the keys
of the request 3. -/
abbrev streamTyped : State :=
  { stage := .ready protocolVersion, clientName := "leanvim",
    watches :=
      [(.integer 2,
          .stream false {} [] (.near { fenced := [{ asker := .integer 3, keys := true }] }))],
    queue := [.watch (.integer 2)] }

/-- The handshake, then a writable attach 2, open. -/
abbrev attachRun : List Event := cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]

/-- `session/input` of the key `a`, for the attach 2, as a notification. -/
def typedNote : Event :=
  .received
    (.ok
      (notification "session/input"
        (Keys.json { data := Base64.encode [97], subscription := .integer 2 })))

/-- `session/input` of the key `a`, as a notification, reads as a notification. -/
theorem typedNote_line :
    ExactJSON.RPC.request?
        (notification "session/input"
          (Keys.json { data := Base64.encode [97], subscription := .integer 2 })) =
      some
        (none, "session/input",
          Keys.json { data := Base64.encode [97], subscription := .integer 2 }) :=
  ExactJSON.RPC.request?_notification _ rfl

/-- At the attach open, `session/input` as a notification relays its keys once. -/
theorem relays_once :
    (step (reach State.init step attachRun) typedNote).2 =
      [.relay (.integer 2) none [.input [97]]] := by
  rw [reach_stream]
  exact
    step_notified streamOpen _ _ _ _ typedNote_line
      (Method.reader_json (.«session/input» (Base64.encode [97]) (.integer 2))) rfl _
      (.ok (.done, {}))
      (by
        rw [handleCall_input _ _ streamOpen protocolVersion rfl,
          keyFrames_decoded (Base64.decode_encode [97]), inputFrames_single]
        rfl)

/-- With the screen watch 2 asked for, `sessions/unsubscribe` of it answers its request `done`, then
the unsubscribe. -/
theorem unsubscribes_asked :
    (step (reach State.init step (cleanHandshake ++ [screenLine]))
          (unsubscribeLine (.integer 2))).2 =
      [.answer (.integer 2) (result .done {}),
        .respond (ExactJSON.RPC.response (.integer 2) (.ok (result .done {})))] := by
  rw [reach_screen]
  exact
    unsubscribe_effects screenAsked protocolVersion rfl _ [.answer (.integer 2) (result .done {})]
      rfl

/-- With the keys of the request 3 awaiting the daemon of the attach 2, `sessions/unsubscribe` of
the attach answers that control that its daemon did not confirm it, then the unsubscribe. -/
theorem unsubscribes_typed :
    (step
          (reach State.init step
            (cleanHandshake ++
              [attachLine, .read (.integer 2) [] {},
                typing (.integer 3) (.integer 2) (Base64.encode [97])]))
          (unsubscribeLine (.integer 2))).2 =
      [.reply (.integer 3) (.error unconfirmed),
        .respond (ExactJSON.RPC.response (.integer 2) (.ok (result .done {})))] := by
  rw [reach_nearTyped]
  exact
    unsubscribe_effects streamTyped protocolVersion rfl _ [.reply (.integer 3) (.error unconfirmed)]
      rfl

/-- After the handshake, `sessions/subscribe` performs the sessions table's request once. -/
theorem subscribes_once :
    ∃ req bytes,
      (step (reach State.init step cleanHandshake) subscribeLine).2 =
        [.perform (.stream (.integer 2)) "sessions/subscribe" req bytes "leanvim"] := by
  rw [reach_cleanHandshake]
  exact
    ⟨_, _,
      congrArg Prod.snd
        (step_streamed_call
          ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) _ (.integer 2) _
          _ _ (request?_request _ _ _) (Method.reader_json .«sessions/subscribe») rfl _ _ rfl)⟩

/-- `session/send` of the byte `a` to the session `a`, as a notification. -/
def sendNote : Value :=
  notification "session/send" (Sending.json { data := Base64.encode [97], name := "a" })

/-- `sessions/unsubscribe` of the subscription 9, as a notification. -/
def dropNote : Value := notification "sessions/unsubscribe" (Subscription.json ⟨.integer 9⟩)

/-- The batch of the two. -/
def sendBatch : Event := .received (.ok (.array #[sendNote, dropNote]))

/-- `session/kill` of the session `a`, as the request 1, alone in a batch. -/
def killBatch : Event :=
  .received (.ok (.array #[request (.integer 1) "session/kill" (Named.json { name := "a" })]))

/-- `session/send` of the byte `a` to the session `a`, as a notification, reads as its call. -/
theorem request?_sendNote :
    ExactJSON.RPC.request? sendNote =
      some (none, "session/send", Sending.json { data := Base64.encode [97], name := "a" }) :=
  ExactJSON.RPC.request?_notification _ rfl

/-- `sessions/unsubscribe` of the subscription 9, as a notification, reads as its call. -/
theorem request?_dropNote :
    ExactJSON.RPC.request? dropNote =
      some (none, "sessions/unsubscribe", Subscription.json ⟨.integer 9⟩) :=
  ExactJSON.RPC.request?_notification _ rfl

/-- The calls of `sendBatch`: `session/send` of the byte `a` to the session `a`, then
`sessions/unsubscribe` of the subscription 9. -/
theorem calls_sendBatch :
    Calls Method.reader (.ok (.array #[sendNote, dropNote])) =
      [.«session/send» (Base64.encode [97]) "a", .«sessions/unsubscribe» (.integer 9)] :=
  Calls_two Method.reader request?_sendNote
    (Method.reader_json (.«session/send» (Base64.encode [97]) "a")) request?_dropNote
    (read_unsubscribe (.integer 9))

/-- The call of `killBatch`: `session/kill` of the session `a`. -/
theorem calls_killBatch :
    Calls Method.reader
        (.ok (.array #[request (.integer 1) "session/kill" (Named.json { name := "a" })])) =
      [.«session/kill» "a"] :=
  Calls_one Method.reader (request?_request (.integer 1) "session/kill" _)
    (Method.reader_json (.«session/kill» "a"))

/-- **After a clean handshake, `sendBatch` performs `session/send` under the ticket 0**, and the
batch's response waits for it. -/
theorem step_sendBatch :
    ∃ req input,
      (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
            (.received (.ok (.array #[sendNote, dropNote])))).2 =
        [.perform (.call 0) "session/send" req input "leanvim"] := by
  simp only [step]
  rewrite [received_none (rfl : single (.ok (.array #[sendNote, dropNote])) = none)]
  unfold handleLine
  rewrite [calls_sendBatch]
  exact ⟨_, _, rfl⟩

/-- **After a clean handshake, `killBatch` performs `session/kill` of the session `a` under the
ticket 0**, and the batch's response waits for it. -/
theorem step_killBatch :
    ∃ input,
      (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
            (.received
              (.ok
                (.array #[request (.integer 1) "session/kill" (Named.json { name := "a" })])))).2 =
        [.perform (.call 0) "session/kill" (.kill "a") input "leanvim"] := by
  simp only [step]
  rewrite [received_none
      (rfl :
        single (.ok (.array #[request (.integer 1) "session/kill" (Named.json { name := "a" })])) =
          none)]
  unfold handleLine
  rewrite [calls_killBatch]
  exact ⟨_, rfl⟩

/-! ## The refutations -/

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

/-- **A connection that relays again, at a line, the keys it relays for no control** writes to
the attach twice at one event. -/
theorem SubscriptionsExact.rejects_relaysTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.relaysTwice impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching (twice relayedAlone step)
      (reach State.init (twice relayedAlone step) attachRun) typedNote :=
    (h.2.2.2.2.1.2.2.2.2 attachRun typedNote).2.2
  rw [reach_twice] at counted
  obtain ⟨nodup, -⟩ := counted
  have effects :
    (twice relayedAlone step (reach State.init step attachRun) typedNote).2 =
      [.relay (.integer 2) none [.input [97]], .relay (.integer 2) none [.input [97]]] := by
    rw [twice_snd relayedAlone _ _ relays_once]
    rfl
  rw [effects] at nodup
  exact not_nodup_of_mem (List.mem_singleton.mpr rfl) nodup

/-- **A connection that answers a subscription's request again at `sessions/unsubscribe`** answers
the screen it ends twice. -/
theorem SubscriptionsExact.rejects_answersUnsubscribeTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersUnsubscribeTwice impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching (twice answeredUnsubscribing step)
      (reach State.init (twice answeredUnsubscribing step) (cleanHandshake ++ [screenLine]))
      (unsubscribeLine (.integer 2)) :=
    (h.2.2.2.2.1.2.2.2.2 (cleanHandshake ++ [screenLine]) (unsubscribeLine (.integer 2))).2.2
  rw [reach_twice] at counted
  obtain ⟨nodup, -⟩ := counted
  have effects :
    (twice answeredUnsubscribing step (reach State.init step (cleanHandshake ++ [screenLine]))
          (unsubscribeLine (.integer 2))).2 =
      [.answer (.integer 2) (result .done {}),
        .respond (ExactJSON.RPC.response (.integer 2) (.ok (result .done {}))),
        .answer (.integer 2) (result .done {})] := by
    rw [twice_snd answeredUnsubscribing _ _ unsubscribes_asked]
    simp [answeredUnsubscribing, unsubscribing_line]
  rw [effects] at nodup
  exact not_nodup_of_mem (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) nodup

/-- **A connection that answers a control again at `sessions/unsubscribe`** answers the keys the
attach it ends awaits twice, where the one watch the line names awaits them once. -/
theorem SubscriptionsExact.rejects_settlesTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.settlesTwice impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching (twice repliedUnsubscribing step)
      (reach State.init (twice repliedUnsubscribing step)
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            typing (.integer 3) (.integer 2) (Base64.encode [97])]))
      (unsubscribeLine (.integer 2)) :=
    (h.2.2.2.2.1.2.2.2.2 _ (unsubscribeLine (.integer 2))).2.2
  rw [reach_twice] at counted
  obtain ⟨-, -, ids, distinct, named, answers⟩ := counted
  have effects :
    (twice repliedUnsubscribing step
          (reach State.init step
            (cleanHandshake ++
              [attachLine, .read (.integer 2) [] {},
                typing (.integer 3) (.integer 2) (Base64.encode [97])]))
          (unsubscribeLine (.integer 2))).2 =
      [.reply (.integer 3) (.error unconfirmed),
        .respond (ExactJSON.RPC.response (.integer 2) (.ok (result .done {}))),
        .reply (.integer 3) (.error unconfirmed)] := by
    rw [twice_snd repliedUnsubscribing _ _ unsubscribes_typed]
    simp [repliedUnsubscribing, unsubscribing_line]
  rw [effects, reach_nearTyped] at answers
  exact
    not_two_sublist
      (flatMap_short distinct (fun id held => names_unsubscribe (named id held))
        (by exact Nat.le_refl 1))
      answers

/-- **A connection that answers again, at the end of a watch asked for, what it answers** answers
the screen's request twice. -/
theorem SubscriptionsExact.rejects_endsAskedTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.endsAskedTwice impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching
      (twice (answeredAsked State.watching) step)
      (reach State.init (twice (answeredAsked State.watching) step)
        (cleanHandshake ++ [screenLine]))
      (.unwatched (.integer 2) .done {}) :=
    (h.2.2.2.2.1.2.2.2.2 (cleanHandshake ++ [screenLine]) (.unwatched (.integer 2) .done {})).2.2
  rw [reach_twice] at counted
  obtain ⟨nodup, -⟩ := counted
  have once :
    (step (reach State.init step (cleanHandshake ++ [screenLine]))
          (.unwatched (.integer 2) .done {})).2 =
      [.answer (.integer 2) (result .done (foundShows .done {}))] := by
    rw [reach_screen]
    rfl
  have effects :
    (twice (answeredAsked State.watching) step
          (reach State.init step (cleanHandshake ++ [screenLine]))
          (.unwatched (.integer 2) .done {})).2 =
      [.answer (.integer 2) (result .done (foundShows .done {})),
        .answer (.integer 2) (result .done (foundShows .done {}))] := by
    rw [twice_snd _ _ _ once, reach_screen]
    rfl
  rw [effects] at nodup
  exact not_nodup_of_mem (List.mem_singleton.mpr rfl) nodup

/-- **A connection that sends again, at the end of a screen open, what it sends** sends the
screen's last update twice. -/
theorem SubscriptionsExact.rejects_closesTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.closesTwice impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching (twice (closedOpen State.watching) step)
      (reach State.init (twice (closedOpen State.watching) step)
        (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]))
      (.unwatched (.integer 2) .done {}) :=
    (h.2.2.2.2.1.2.2.2.2 _ (.unwatched (.integer 2) .done {})).2.2
  rw [reach_twice] at counted
  obtain ⟨nodup, -⟩ := counted
  have once :
    (step
          (reach State.init step
            (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]))
          (.unwatched (.integer 2) .done {})).2 =
      [.notify "session/screen/changed"
          (Screen.changed (.integer 2) (Screen.changes blankScreen blankScreen)
            (some (closedResult .done {})))] := by
    rw [reach_shown]
    rfl
  have effects :
    (twice (closedOpen State.watching) step
          (reach State.init step
            (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]))
          (.unwatched (.integer 2) .done {})).2 =
      [.notify "session/screen/changed"
          (Screen.changed (.integer 2) (Screen.changes blankScreen blankScreen)
            (some (closedResult .done {}))),
        .notify "session/screen/changed"
          (Screen.changed (.integer 2) (Screen.changes blankScreen blankScreen)
            (some (closedResult .done {})))] := by
    rw [twice_snd _ _ _ once, reach_shown]
    rfl
  rw [effects] at nodup
  exact not_nodup_of_mem (List.mem_singleton.mpr rfl) nodup

/-- **A connection that performs `sessions/subscribe` again** performs twice the one request its
line asks for. -/
theorem SubscriptionsExact.rejects_subscribesTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.subscribesTwice impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching (twice subscribedAgain step)
      (reach State.init (twice subscribedAgain step) cleanHandshake) subscribeLine :=
    (h.2.2.2.2.1.2.2.2.2 cleanHandshake subscribeLine).2.2
  rw [reach_twice] at counted
  obtain ⟨-, performs, -⟩ := counted
  obtain ⟨req, bytes, once⟩ := subscribes_once
  have effects :
    (twice subscribedAgain step (reach State.init step cleanHandshake) subscribeLine).2 =
      [.perform (.stream (.integer 2)) "sessions/subscribe" req bytes "leanvim",
        .perform (.stream (.integer 2)) "sessions/subscribe" req bytes "leanvim"] := by
    rw [twice_snd _ _ _ once]
    rfl
  rw [effects, json_reader, json_request?] at performs
  exact
    not_two_sublist (requests_single (request?_request (.integer 2) "sessions/subscribe" []))
      performs

/-- **A connection that performs `session/send` again at a batch of notifications** performs twice
the one request the batch asks for of it. -/
theorem SubscriptionsExact.rejects_sendsTwice :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.sendsTwice impl json.reader) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching
      (twice (sentAgain json.reader step) step)
      (reach State.init (twice (sentAgain json.reader step) step) cleanHandshake) sendBatch :=
    (h.2.2.2.2.1.2.2.2.2 cleanHandshake sendBatch).2.2
  rw [reach_twice] at counted
  obtain ⟨-, performs, -⟩ := counted
  obtain ⟨req, input, stepped⟩ := step_sendBatch
  have picked :
    sentAgain json.reader step
        ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
        (.received (.ok (.array #[sendNote, dropNote])))
        (.perform (.call 0) "session/send" req input "leanvim") =
      true := by
    simp only [sentAgain, notifies, stepped, json_reader, calls_sendBatch, List.all_cons,
      List.all_nil, request?_sendNote, request?_dropNote]
    rfl
  have effects :
    (twice (sentAgain json.reader step) step (reach State.init step cleanHandshake) sendBatch).2 =
      [.perform (.call 0) "session/send" req input "leanvim",
        .perform (.call 0) "session/send" req input "leanvim"] := by
    rw [reach_cleanHandshake]
    unfold sendBatch twice
    rewrite [stepped, List.filter_cons_of_pos picked]
    rfl
  obtain ⟨x, asked⟩ : ∃ x, sendBatch.requests json.reader json.request? = [x] := by
    rewrite [json_reader, json_request?]
    show ∃ x, (Calls Method.reader (.ok (.array #[sendNote, dropNote]))).filterMap _ = [x]
    rewrite [calls_sendBatch]
    exact ⟨_, rfl⟩
  rw [effects, asked] at performs
  exact not_two_sublist (l := [x]) (Nat.le_refl 1) performs

/-- **A connection that performs at a batch the kill of `b`** performs a request its line's call,
the kill of `a`, does not ask for. -/
theorem SubscriptionsExact.rejects_performsAs :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.performsAs impl (.kill "b")) json C Sc R colCount utf8s trim P fields := by
  intro h
  have counted :
    EffectsCounted json.reader json.request? State.watching (performsAs (.kill "b") step)
      (reach State.init (performsAs (.kill "b") step) cleanHandshake) killBatch :=
    (h.2.2.2.2.1.2.2.2.2 cleanHandshake killBatch).2.2
  rw [reach_states State.init (performsAs_fst (.kill "b")) cleanHandshake] at counted
  obtain ⟨-, performs, -⟩ := counted
  obtain ⟨input, stepped⟩ := step_killBatch
  have effects :
    (performsAs (.kill "b") step (reach State.init step cleanHandshake) killBatch).2 =
      [.perform (.call 0) "session/kill" (.kill "b") input "leanvim"] := by
    rw [reach_cleanHandshake]
    simp only [killBatch, performsAs]
    rewrite [stepped]
    rfl
  obtain ⟨input', asked⟩ :
    ∃ input',
      killBatch.requests json.reader json.request? = [("session/kill", .kill "a", input')] :=
    by
    rewrite [json_reader, json_request?]
    show
      ∃ input',
        (Calls Method.reader
                (.ok
                  (.array
                    #[request (.integer 1) "session/kill" (Named.json { name := "a" })]))).filterMap
            _ =
          [("session/kill", Api.Request.kill "a", input')]
    rewrite [calls_killBatch]
    exact ⟨_, rfl⟩
  rw [effects, asked] at performs
  have same := List.mem_singleton.mp (List.singleton_sublist.mp performs)
  simp at same

end

end Linger.App.Serve
