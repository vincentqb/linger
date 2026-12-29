module

public import Linger.App.CoreSpec.Serve

public section

namespace Linger.App.Serve

open ExactJSON (Value)
open ExactJSON.RPC (request notification)

instance Sizable.decidable (cols rows : Nat) : Decidable (Sizable cols rows) :=
  inferInstanceAs (Decidable (1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000))

inductive Line.Slot where
  | now (answer : Except ExactJSON.RPC.Error Value)
  | performs (method : String) (request : Api.Request) (input : List UInt8)

structure Line.Held where
  subscription : Option Id
  watching : Id → Option Watch
  performed : Nat

@[expose]
def Line.Held.drop (h : Line.Held) (key : Id) : Line.Held :=
  { h with watching := fun id => if id = key then none else h.watching id }

@[expose]
def Line.Held.close (h : Line.Held) (key : Id) : Line.Held :=
  { h.drop key with subscription := if h.subscription = some key then none else h.subscription }

@[expose]
def Line.keys (data : String) : Except String Bool :=
  match Base64.decode data.toList with
  | some bytes => .ok !bytes.isEmpty
  | none => .error notBase64

@[expose]
def Line.strokes (strokes : List Stroke) : Except String Bool :=
  match Stroke.events? strokes with
  | some events => .ok !events.isEmpty
  | none => .error unreadStroke

@[expose]
def Line.fits (strokes : List Stroke) (link : Link) : Bool :=
  (Stroke.events? strokes).all fun events => events.all fun e => link.fits true [e]

@[expose]
def Line.size (cols rows : Nat) : Except String Bool :=
  if Sizable cols rows then .ok true else .error sizeRange

@[expose]
def Line.converse (result : Api.Found → Shows → Value) (ctx : Option (Option Id)) (h : Line.Held)
    (key : Id) (detach : Bool) (carries : Except String Bool) (fits : Link → Bool) :
    Line.Slot × Line.Held :=
  match carries with
  | .error why => (.now (.error (ExactJSON.RPC.invalidParams why)), h)
  | .ok carries =>
    match h.watching key with
    | some (.attaching ..) | some (.tabling ..) =>
      if detach then (.now (.ok (result .done {})), h.drop key)
      else (.now (.error noSuchSubscription), h)
    | some w =>
      match w.converses, w.link? with
      | some readOnly, some link =>
        if detach then (.now (.ok (result .done {})), h.drop key)
        else
          if readOnly then (.now (.error readOnlyRefused), h)
          else
            match ctx with
            | some (some _) =>
              if !fits link then (.now (.error (ExactJSON.RPC.invalidParams keysTooLong)), h)
              else
                if carries then (.now (.error link.full), h) else (.now (.ok (result .done {})), h)
            | some none => (.now (.ok (result .done {})), h)
            | none => (.now (.error (refused controlAlone)), h)
      | _, _ => (.now (.error noSuchSubscription), h)
    | none => (.now (.error noSuchSubscription), h)

@[expose]
def Line.ready (J : Json) (ctx : Option (Option Id)) (h : Line.Held) :
    Method → Line.Slot × Line.Held
  | .«sessions/unsubscribe» key =>
    if h.subscription = some key ∨ (h.watching key).isSome then
      (.now (.ok (J.result .done {})), h.close key)
    else (.now (.error noSuchSubscription), h)
  | .«session/input» data key =>
    Line.converse J.result ctx h key false (Line.keys data) fun _ => true
  | .«session/keys» strokes key =>
    Line.converse J.result ctx h key false (Line.strokes strokes) (Line.fits strokes)
  | .«session/resize» cols none rows (some key) =>
    Line.converse J.result ctx h key false (Line.size cols rows) fun _ => true
  | .«session/detach» none (some key) =>
    Line.converse J.result ctx h key true (.ok false) fun _ => true
  | .«session/resize» _ _ _ (some _) | .«session/detach» _ (some _) |
    .«session/resize» _ none _ none | .«session/detach» none none =>
    (.now (.error (ExactJSON.RPC.invalidParams oneTarget)), h)
  | m =>
    match m.call? with
    | some call =>
      match J.request? call with
      | .ok (request, input) =>
        if call.subscribes then
          match ctx with
          | some (some _) => (.now (.ok (J.result .refused {})), h)
          | _ => (.now (.error (refused alone)), h)
        else
          if h.performed < maxAsks then
            (.performs call.method request input, { h with performed := h.performed + 1 })
          else (.now (.error (refused tooMany)), h)
      | .error why => (.now (.error (ExactJSON.RPC.invalidParams why)), h)
    | none => (.now (.error notInitialized), h)

@[expose]
def Line.call (J : Json) (phase : Phase) (ctx : Option (Option Id)) (h : Line.Held) :
    Method → Line.Slot × Line.Held
  | .initialize .. | .initialized => (.now (.error (refused alone)), h)
  | m =>
    match phase with
    | .ready _ => Line.ready J ctx h m
    | _ => (.now (.error notInitialized), h)

@[expose]
def Line.calls (J : Json) (phase : Phase) (ctx : Option (Option Id)) :
    Line.Held → List Method → List Line.Slot
  | _, [] => []
  | h, m :: ms =>
    (Line.call J phase ctx h m).1 :: Line.calls J phase ctx (Line.call J phase ctx h m).2 ms

@[expose]
def Line.greet (linger : String) (build : Nat) (phase : Phase) (asked : Option Id) :
    Method → Except ExactJSON.RPC.Error Value
  | .initialize _ clientInfo protocolVersion =>
    match asked, phase with
    | some _, .fresh =>
      if ClientName clientInfo.name then
        if protocolVersion ∈ versions then .ok (welcome protocolVersion linger build)
        else .error unsupported
      else .error (ExactJSON.RPC.invalidParams unclean)
    | some _, _ => .error (refused alreadyInitialized)
    | none, _ => .error (refused alone)
  | .initialized =>
    match asked, phase with
    | none, .negotiated _ => .ok .null
    | none, _ => .error notInitialized
    | some _, _ => .error (refused alone)
  | _ => .error notInitialized

@[expose]
def Line.slots (J : Json) (linger : String) (build : Nat) (phase : Phase) (subscription : Option Id)
    (watching : Id → Option Watch) (read : Except ExactJSON.ReadError Value) : List Line.Slot :=
  match single read, Calls J.reader read with
  | some asked, [m] =>
    if m.greets then [.now (Line.greet linger build phase asked m)]
    else Line.calls J phase (some asked) { subscription, watching, performed := 0 } [m]
  | ctx, calls => Line.calls J phase ctx { subscription, watching, performed := 0 } calls

@[expose]
def Line.requests (slots : List Line.Slot) : List (String × Api.Request × List UInt8) :=
  slots.filterMap fun
    | .performs method request input => some (method, request, input)
    | .now _ => none

@[expose]
def Line.answers (result : Api.Found → Shows → Value) (results : Nat → Api.Found × Shows) :
    List Line.Slot → List Nat → List (Except ExactJSON.RPC.Error Value)
  | [], _ => []
  | .now answer :: slots, tickets => answer :: Line.answers result results slots tickets
  | .performs .. :: slots, ticket :: tickets =>
    .ok (result (results ticket).1 (results ticket).2) :: Line.answers result results slots tickets
  | .performs .. :: slots, [] => .error notInitialized :: Line.answers result results slots []

-- \cite{jsonrpc}
@[expose, reducible]
def IsJsonRpc (J : Json) (valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value)
    (M : Machine) (versionNumber : String) (C : Cli) : Prop :=
  Params.Reads Method.json J.reader Method.params ∧
    J.readLine = valueRead Linger.Display.Listing.depth ∧
    (∀ chunks : List (List UInt8),
      (J.run J.start chunks).2 = Received.lines chunks.flatten ∧
        (J.run J.start chunks).1 = (J.feed J.start (Received.held chunks.flatten)).1) ∧
    Reached M.init M.step
      (fun s =>
        ∀ read,
          Calls J.reader read = [] →
            M.step s (.received read) =
              (s, (respondIn J.reader read []).toList.map Effect.respond)) ∧
    Reached M.init M.step
      (fun s =>
        ∀ read (results : Nat → Api.Found × Shows) (order : List Nat),
          (∀ id method request input client,
              Effect.perform (.stream id) method request input client ∉
                (M.step s (.received read)).2) →
            (∀ key asker messages,
              Effect.forward key (some asker) messages ∉ (M.step s (.received read)).2) →
            order.Perm (tickets (M.step s (.received read)).2) →
            performed (M.step s (.received read)).2 =
                Line.requests
                  (Line.slots J versionNumber C.build (M.phase s) (M.subscription s) (M.watching s)
                    read) ∧
              ∀ amid : Nat → List Event,
                (∀ ticket,
                    ∀ ev ∈ amid ticket,
                      ∀ t ∈ tickets (M.step s (.received read)).2,
                        ∀ found shows, ev ≠ .answered (.call t) found shows) →
                  Responses.amid M.step s read results order amid =
                    (respondIn J.reader read
                        (Line.answers J.result results
                          (Line.slots J versionNumber C.build (M.phase s) (M.subscription s)
                            (M.watching s) read)
                          (tickets (M.step s (.received read)).2))).toList) ∧
    Reached M.init M.step
      (fun s => ∀ ev, Negotiated J.reader M.init M.phase M.subscription M.watching M.step s ev) ∧
    Reached M.init M.step
      (fun s =>
        ∀ id (asked : Initialize),
          M.phase s = .fresh →
            asked.protocolVersion ∈ versions →
            ClientName asked.clientInfo.name →
            (M.step s (.received (.ok (request id "initialize" asked.json)))).2 =
                [.respond
                    (ExactJSON.RPC.response id
                      (.ok (welcome asked.protocolVersion versionNumber C.build)))] ∧
              M.phase (M.step s (.received (.ok (request id "initialize" asked.json)))).1 =
                .negotiated asked.protocolVersion) ∧
    Reached M.init M.step
      (fun s =>
        ∀ (version : String) (v : Value) (params : Value),
          M.phase s = .negotiated version →
            ExactJSON.RPC.request? v = some (none, "initialized", params) →
            J.reader.fromValue? (.tableOf [("initialized", params)]) = .ok .initialized →
            M.phase (M.step s (.received (.ok v))).1 = .ready version) ∧
    Reached M.init M.step
      (fun s =>
        ∀ (version : String) (id : Id) (found : Api.Found) (shows : Shows),
          M.phase s = .ready version →
            id ∈ M.listings s →
            (M.step s (.answered (.stream id) found shows)).2 = [.answer id (J.result found shows)])

end Linger.App.Serve
