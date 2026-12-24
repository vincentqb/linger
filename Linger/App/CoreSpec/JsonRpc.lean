module

public import Linger.App.CoreSpec.Serve

public section

/-! # What a line's calls come to, and `serve` speaks JSON-RPC 2.0

What each call of a line comes to (`Line.slots`), an answer at once or a request performed under
the line's next ticket, a function of what the call reads; the requests a line performs
(`Line.requests`) and its answers, each at its call's place (`Line.answers`); and that a connection
speaks JSON-RPC 2.0 (`IsJsonRpc`), which `serve_is_jsonrpc` states of linger's, over what `serve`
reads and writes, which `Linger.App.CoreSpec` states. -/

namespace Linger.App.Serve

open ExactJSON (Value)
open ExactJSON.RPC (request notification)

/-- Whether `session/resize` takes a size is decided. -/
instance Sizable.decidable (cols rows : Nat) : Decidable (Sizable cols rows) :=
  inferInstanceAs (Decidable (1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000))

/-- **What a line's call comes to at once**: the answer it gets, or the request it performs, a
method, a command line's request and a standard input, whose result answers it. -/
inductive Line.Slot where
  /-- The answer it gets at once: an error, or a result. -/
  | now (answer : Except ExactJSON.RPC.Error Value)
  /-- The request it performs, under the next ticket of its line. -/
  | performs (method : String) (request : Api.Request) (input : List UInt8)

/-- What the calls of a line before a call left of its connection: the subscription open, the
watches, by id, and how many requests the line performed. -/
structure Line.Held (D : Type) where
  /-- The subscription open, by the id of the request that opened it. -/
  subscription : Option Id
  /-- The watch held under each id. -/
  watching : Id → Option (Watch D)
  /-- How many requests the line performed. -/
  performed : Nat

/-- What a line's calls leave once one ended the watch under `key`. -/
@[expose]
def Line.Held.drop {D : Type} (h : Line.Held D) (key : Id) : Line.Held D :=
  { h with watching := fun id => if id = key then none else h.watching id }

/-- What a line's calls leave once one closed the subscription `key` names: the sessions table's,
when it is open under `key`, and the watch under `key`. -/
@[expose]
def Line.Held.close {D : Type} (h : Line.Held D) (key : Id) : Line.Held D :=
  { h.drop key with subscription := if h.subscription = some key then none else h.subscription }

/-- Whether `session/input`'s keys are any, when its `data` is base64, or why its params are not
taken (`notBase64`). -/
@[expose]
def Line.keys (data : String) : Except String Bool :=
  match Base64.decode data.toList with
  | some bytes => .ok !bytes.isEmpty
  | none => .error notBase64

/-- Whether `session/keys`'s events are any, when each names an event that fits a message alone
(`Stroke.events?`), or why its params are not taken (`unreadStroke`). -/
@[expose]
def Line.strokes (strokes : List Stroke) : Except String Bool :=
  match Stroke.events? strokes with
  | some events => .ok !events.isEmpty
  | none => .error unreadStroke

/-- Whether each of `session/keys`'s events, when `Stroke.events?` reads them, fits a line to a
host's `serve` alone as a request (`Far.fits`, `Far.keysLine`). -/
@[expose]
def Line.fitsFar (strokes : List Stroke) : Bool :=
  (Stroke.events? strokes).all fun events => events.all fun e => Far.fits true (Far.keysLine [e])

/-- That `session/resize`'s size is a message, when `serve` takes it (`Sizable`), or why its params
are not taken (`sizeRange`). -/
@[expose]
def Line.size (cols rows : Nat) : Except String Bool :=
  if Sizable cols rows then .ok true else .error sizeRange

/-- The failure of a control with a message that went on no connection, at its link's cap:
`nearFull` of a link to this host's session, and `farFull` of a bridge to a host's. -/
@[expose]
def Line.full : Link → ExactJSON.RPC.Error
  | .near _ => nearFull
  | .far far => farFull far.host

/-- **What a control of an attach's conversation comes to**, of a line that relays no control to
await its daemon, nor forwards one to a host, its call held as `ctx` says, its results `result`,
after the calls before it left `h`, for the attach or the table `key`, `session/detach` (`detach`)
or a control with a message or none (`carries`), or why its params are not taken, and whether its
message fits a line to a host (`fits`): its params refused, as invalid params; a detach of an
attach or a table asked for or open answered `done`, ending it; any other control of one asked for,
or of no attach or table open, refused as naming no subscription (`noSuchSubscription`), and of a
read-only one refused (`readOnlyRefused`); then a request of its own to a host whose message does
not fit refused as invalid params (`keysTooLong`), one with no message answered `done`, and one
with a message, which went on no connection, refused at its link's cap (`Line.full`); a
notification answered `done`; and a control in a batch refused (`controlAlone`). -/
@[expose]
def Line.converse {D : Type} (result : Api.Found → Shows → Value) (ctx : Option (Option Id))
    (h : Line.Held D) (key : Id) (detach : Bool) (carries : Except String Bool) (fits : Bool) :
    Line.Slot × Line.Held D :=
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
              match link with
              | .far _ =>
                if !fits then (.now (.error (ExactJSON.RPC.invalidParams keysTooLong)), h)
                else
                  if carries then (.now (.error (Line.full link)), h)
                  else (.now (.ok (result .done {})), h)
              | .near _ =>
                if carries then (.now (.error (Line.full link)), h)
                else (.now (.ok (result .done {})), h)
            | some none => (.now (.ok (result .done {})), h)
            | none => (.now (.error (refused controlAlone)), h)
      | _, _ => (.now (.error noSuchSubscription), h)
    | none => (.now (.error noSuchSubscription), h)

/-- **What a call of a ready connection comes to**, of a line that opens no subscription and relays
no control to await its daemon, nor forwards one to a host, whose calls' requests `J.request?`
reads and whose results are `J.result`, its call held as `ctx` says, after the calls before it left
`h`: `sessions/unsubscribe` answered `done` when it names the subscription or a watch, closing
them, and else refused as naming none (`noSuchSubscription`); a control of an attach's
conversation as `Line.converse` says, its keys', its key events' or its size's params as
`Line.keys`, `Line.strokes` and `Line.size` take them, and its key events' fit as `Line.fitsFar`
measures it; `session/resize` or `session/detach` naming
both a session and a subscription, or neither, refused (`oneTarget`); a call whose request
`J.request?` refuses, refused as invalid params; a subscription's request, which opened nothing,
refused, a request of its own as its `refused` result, and else as no message of its own (`alone`);
any other call performed as its request, unless its line performed `maxAsks` already, when it is
refused (`tooMany`); and a call with no request, refused (`notInitialized`). -/
@[expose]
def Line.ready {D : Type} (J : Json) (ctx : Option (Option Id)) (h : Line.Held D) :
    Method → Line.Slot × Line.Held D
  | .«sessions/unsubscribe» key =>
    if h.subscription = some key ∨ (h.watching key).isSome then
      (.now (.ok (J.result .done {})), h.close key)
    else (.now (.error noSuchSubscription), h)
  | .«session/input» data key => Line.converse J.result ctx h key false (Line.keys data) true
  | .«session/keys» strokes key =>
    Line.converse J.result ctx h key false (Line.strokes strokes) (Line.fitsFar strokes)
  | .«session/resize» cols none rows (some key) =>
    Line.converse J.result ctx h key false (Line.size cols rows) true
  | .«session/detach» none (some key) => Line.converse J.result ctx h key true (.ok false) true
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

/-- **What a call that is no handshake of its own comes to**, in a connection at `phase`: the
handshake's calls refused, as no message of its own (`alone`); once the connection is ready, any
other as `Line.ready` says; and before, refused (`notInitialized`). -/
@[expose]
def Line.call {D : Type} (J : Json) (phase : Phase) (ctx : Option (Option Id)) (h : Line.Held D) :
    Method → Line.Slot × Line.Held D
  | .initialize .. | .initialized => (.now (.error (refused alone)), h)
  | m =>
    match phase with
    | .ready _ => Line.ready J ctx h m
    | _ => (.now (.error notInitialized), h)

/-- What a line's calls come to, each in turn (`Line.call`), from what the calls before it left. -/
@[expose]
def Line.calls {D : Type} (J : Json) (phase : Phase) (ctx : Option (Option Id)) :
    Line.Held D → List Method → List Line.Slot
  | _, [] => []
  | h, m :: ms =>
    (Line.call J phase ctx h m).1 :: Line.calls J phase ctx (Line.call J phase ctx h m).2 ms

/-- **The handshake's answer**, of a call of a message of its own, a request with an id (`some`)
or a notification (`none`), as `asked` says, in a connection at `phase`, `serve` being `linger` of
the build `build`: `initialize`, a request, before anything else, with a clean client name
(`ClientName`) and a version `serve` speaks, gets the welcome that names that version, linger's
version and the build, with a version it does not speak `unsupported`, and with a name that is not
clean invalid params (`unclean`); a later one is refused (`alreadyInitialized`), and one that is a
notification as no request (`alone`); `initialized`, a notification, once `initialize` was
answered, gets JSON-RPC's `null`, before it is refused (`notInitialized`), and as a request
refused (`alone`). -/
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

/-- **What each call of a line comes to**, of a line read as `read` that opens no subscription and
relays no control to await its daemon, nor forwards one to a host, whose calls `J.reader` reads, in
a connection at `phase` that holds the subscription `subscription` and the watches `watching`,
`serve` being `linger` of the build `build`: the handshake's call, a message of its own, gets its
answer (`Line.greet`); and each call of any other line comes to what `Line.calls` says, from the
connection as it holds them, the line having performed nothing. -/
@[expose]
def Line.slots {D : Type} (J : Json) (linger : String) (build : Nat) (phase : Phase)
    (subscription : Option Id) (watching : Id → Option (Watch D))
    (read : Except ExactJSON.ReadError Value) : List Line.Slot :=
  match single read, Calls J.reader read with
  | some asked, [m] =>
    if m.greets then [.now (Line.greet linger build phase asked m)]
    else Line.calls J phase (some asked) { subscription, watching, performed := 0 } [m]
  | ctx, calls => Line.calls J phase ctx { subscription, watching, performed := 0 } calls

/-- **The requests a line's calls perform**, in order: each method, command line's request and
standard input. -/
@[expose]
def Line.requests (slots : List Line.Slot) : List (String × Api.Request × List UInt8) :=
  slots.filterMap fun
    | .performs method request input => some (method, request, input)
    | .now _ => none

/-- **A line's answers, each at its call's place**, its results `result`, the requests performed
under `tickets` having found and shown `results`: a call answered at once keeps its answer, and the
k-th call that performs gets the result of the request performed under the k-th ticket; a call
that performs past the tickets, which the requests a line performs never leave it, is refused
(`notInitialized`). -/
@[expose]
def Line.answers (result : Api.Found → Shows → Value) (results : Nat → Api.Found × Shows) :
    List Line.Slot → List Nat → List (Except ExactJSON.RPC.Error Value)
  | [], _ => []
  | .now answer :: slots, tickets => answer :: Line.answers result results slots tickets
  | .performs .. :: slots, ticket :: tickets =>
    .ok (result (results ticket).1 (results ticket).2) :: Line.answers result results slots tickets
  | .performs .. :: slots, [] => .error notInitialized :: Line.answers result results slots []

/-- **`serve` speaks JSON-RPC 2.0**, given how it reads its lines and what it reads and writes as
JSON, `J`, whose `reader` reads a method's call, whose `feed` reads the lines of its input from its
`start`, whose `readLine` reads a line and whose `result` gives its results, JSON's reader of any
spelling, nested at most a depth deep, its connection, `M` (`Machine`), its first state, how its
states read as a phase, a subscription, watches and the listings it waits on, and its transition,
linger's version and the command line `C`, whose build is this binary's: it reads methods as
`Method.params` states them (`Params.Reads`): lawfully (`ExactJSON.LawfulValue`), seeing of a value
what their params see, and refusing a call of a method `serve` answers saying why as
`Params.callWhy` does; it reads a line's JSON text in any spelling, nested at most
`Listing.depth` deep; it reads its input, in whatever chunks it comes (`Json.run`), as the lines of
the stream they make (`Received.lines`): each up to its newline, a line of at most `lineCap` bytes
as its bytes and a longer one as overlong, each once the chunk that ends it is read, and the bytes
after the last newline as no line, and what it then holds is what it holds once it read, from its
`start`, only what it holds of the stream (`Received.held`): the bytes of the line the stream leaves
unended, at most a byte more than `lineCap`: nothing of a line a newline ended, and of a longer
line no more than tells it is longer; and at every state it holds (`Reached`), a line that holds no
call it reads gets the response JSON-RPC gives it (`respondIn`) and changes nothing; a line that
opens no subscription and relays no control to await its daemon's confirmation, nor forwards one to
a host, performs exactly the requests its calls come to (`Line.slots`), in order, and gets, once
they answered, one at a time in any order, the response JSON-RPC gives it with each call's answer at
its own place (`Line.answers`), the k-th call that performs answered with the result of the request
performed under the k-th ticket, whatever other events come between the line and its answers, its
input's end among them (`Event.ended`), so long as none answers one of its tickets
(`Responses.amid`); it negotiates before it acts and notifies only subscriptions open
(`Negotiated`); before its handshake, `initialize`, a request of its own with a version it speaks
and a clean client name, gets the welcome that names that version, linger's version and this build,
and negotiates that version; once it negotiated a version, `initialized`, a notification of its own
that its reader reads, makes it ready in that version; and once it is ready, the reply of a
subscription's listing it waits on (`Machine.listings`) answers the request that opened it, with its
results (`J.result`), and nothing else. -/
@[expose, reducible]
def IsJsonRpc {W : Session.Wire.Codec} (J : Json)
    (valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value) (M : Machine W)
    (versionNumber : String) (C : Cli) : Prop :=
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
              Effect.relay key (some asker) messages ∉ (M.step s (.received read)).2 ∧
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
