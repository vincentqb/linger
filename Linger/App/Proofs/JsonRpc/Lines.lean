module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.JsonRpc
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions

/-! # `serve` speaks JSON-RPC 2.0: each call's answer at its own place

The refutations behind the kills of `serve_is_jsonrpc` whose wrong part is linger's connection
answering again a line whose one effect is its response (`reanswered`): with the answers of a
batch's first two calls traded (`traded`), `done` for each `sessions/unsubscribe` or each control
of a batch of them, or the `refused` result for each subscription's request of one
(`batchAnswered`), or `unsupported` for `initialize` at a ready connection (`initializedAgain`).
Each wrong connection reaches the states linger's does, and at a state linger's connection
reaches from a clean handshake, or from an attach open after it, the line its kill gives gets
another response than the one its calls come to (`Line.slots`, `Line.answers`), which the
line's clause refuses. -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

/-! ## A line answered otherwise than its calls come to -/

/-- **A connection that answers again a line whose one effect is its response steps every state as
the step it wraps does.** -/
theorem reanswered_fst {σ : Type} (reader : ExactJSON.FromValue Method)
    (answers :
      σ → Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value)))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (reanswered reader answers step s ev).1 = (step s ev).1 := by
  unfold reanswered
  split
  · split <;> rfl
  · rfl

/-- **A connection whose one effect at a line, at a state it reaches, is a response other than the
one the line's calls come to** (`Line.answers`, the line performing nothing) does not speak
JSON-RPC 2.0. -/
theorem IsJsonRpc.rejects_response {W : Session.Wire.Codec} {J : Json}
    {valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value} {M : Machine W}
    {versionNumber : String} {C : Cli} (evs : List Event) (s : M.State)
    (reached : reach M.init M.step evs = s) (read : Except ExactJSON.ReadError Value) (out : Value)
    (wrote : (M.step s (.received read)).2 = [.respond out])
    (differs :
      [out] ≠
        (respondIn J.reader read
            (Line.answers J.result (fun _ => (.done, {}))
              (Line.slots J versionNumber C.build (M.phase s) (M.subscription s) (M.watching s)
                read)
              [])).toList) :
    ¬IsJsonRpc J valueRead M versionNumber C := by
  intro h
  have k := h.2.2.2.2.1 evs
  rw [reached] at k
  obtain ⟨-, amid⟩ :=
    k read (fun _ => (.done, {})) []
      (fun _ _ _ _ _ held => by
        rw [wrote] at held
        simp at held)
      (fun _ _ _ =>
        ⟨fun held => by
          rw [wrote] at held
          simp at held, fun held => by
          rw [wrote] at held
          simp at held⟩)
      (by
        rw [wrote]
        exact List.Perm.refl _)
  have same := amid (fun _ => []) fun _ _ held => by cases held
  simp only [Responses.amid, List.foldl_nil, wrote, responses, tickets, List.filterMap_cons,
    List.filterMap_nil] at same
  exact differs same

/-! ## What a wrong connection writes, and how responses differ -/

/-- **A connection that answers again a line whose one effect is its response** writes the
response JSON-RPC gives the line with the answers it gives the line, when it gives some. -/
theorem reanswered_line {σ : Type} (reader : ExactJSON.FromValue Method)
    {answers :
      σ → Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value))}
    {step : σ → Event → σ × List Effect} {s : σ} {read : Except ExactJSON.ReadError Value}
    {r out : Value} {given : List (Except ExactJSON.RPC.Error Value)}
    (once : (step s (.received read)).2 = [.respond r]) (gives : answers s read = some given)
    (responds : respondIn reader read given = some out) :
    (reanswered reader answers step s (.received read)).2 = [.respond out] := by
  simp only [reanswered, once, gives, Option.bind_some, responds]

/-- Two responses with one id differ when their outcomes do. -/
theorem response_ne {key : Id} {a b : Except ExactJSON.RPC.Error Value} (differ : a ≠ b) :
    ExactJSON.RPC.response key a ≠ ExactJSON.RPC.response key b := fun same => by
  have read := congrArg ExactJSON.RPC.response? same
  rewrite [response?_response, response?_response] at read
  exact differ (Prod.mk.inj (Option.some.inj read)).2

/-- The one response a line writes differs from the one another value is. -/
theorem toList_ne {out x : Value} (differ : out ≠ x) : [out] ≠ (some x).toList := fun same =>
  differ (List.cons.inj same).1

/-- Two batches of responses differ when their first members do. -/
theorem array_ne_of_head {r r' : Value} {rs rs' : List Value} (differ : r ≠ r') :
    Value.array (r :: rs).toArray ≠ .array (r' :: rs').toArray := fun same =>
  differ (List.cons.inj (List.toArray_inj (Value.array.inj same))).1

/-- Invalid params, -32602, are no refusal (`refused`), which is an invalid request, -32600. -/
theorem invalidParams_ne_refused (why why' : String) :
    ExactJSON.RPC.invalidParams why ≠ refused why' := fun same => by
  have codes := congrArg ExactJSON.RPC.Error.code same
  change (-32602 : Int) = -32600 at codes
  omega

/-- A key that names no subscription is no refusal (`refused`). -/
theorem noSuchSubscription_ne_refused (why : String) : noSuchSubscription ≠ refused why :=
  invalidParams_ne_refused _ _

/-- A version `serve` does not speak is no refusal (`refused`). -/
theorem unsupported_ne_refused (why : String) : unsupported ≠ refused why :=
  invalidParams_ne_refused _ _

/-! ## The response to a batch -/

/-- **A request's response**, on answers taken in turn, whose call `reader` reads: the next
answer, with its id. -/
theorem respondTo_answer (reader : ExactJSON.FromValue Method) {v : Value} {key : Id}
    {method : String} {params : Value} {m : Method}
    (asked : ExactJSON.RPC.request? v = some (some key, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (a : Except ExactJSON.RPC.Error Value) (rest : Answers) :
    (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run (a :: rest) =
      (some (ExactJSON.RPC.response key a), rest) := by
  rewrite [respondTo_request reader asked, call_read reader read a rest]
  rfl

/-- **The response to a batch of one request** whose call `reader` reads, on one answer: the
batch of that answer, with the request's id. -/
theorem respondIn_batchOne (reader : ExactJSON.FromValue Method) {v : Value} {key : Id}
    {method : String} {params : Value} {m : Method}
    (asked : ExactJSON.RPC.request? v = some (some key, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (a : Except ExactJSON.RPC.Error Value) :
    respondIn reader (.ok (.array #[v])) [a] = some (.array #[ExactJSON.RPC.response key a]) := by
  have unfolded :
    respondIn reader (.ok (.array #[v])) [a] =
      match
        [((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run [a]).1].filterMap
          _root_.id with
      | [] => none
      | outs => some (.array outs.toArray) :=
    rfl
  rewrite [unfolded, respondTo_answer reader asked read a []]
  rfl

/-- **The response to a batch of two requests** whose calls `reader` reads, on two answers: the
batch of each answer, with its request's id, in order. -/
theorem respondIn_batchTwo (reader : ExactJSON.FromValue Method) {v w : Value} {key key' : Id}
    {method method' : String} {params params' : Value} {m m' : Method}
    (asked : ExactJSON.RPC.request? v = some (some key, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (asked' : ExactJSON.RPC.request? w = some (some key', method', params'))
    (read' : reader.fromValue? (.tableOf [(method', params')]) = .ok m')
    (a b : Except ExactJSON.RPC.Error Value) :
    respondIn reader (.ok (.array #[v, w])) [a, b] =
      some (.array #[ExactJSON.RPC.response key a, ExactJSON.RPC.response key' b]) := by
  have unfolded :
    respondIn reader (.ok (.array #[v, w])) [a, b] =
      match
        [((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run [a, b]).1,
              ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn w).run
                  ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run
                      [a, b]).2).1].filterMap
          _root_.id with
      | [] => none
      | outs => some (.array outs.toArray) :=
    rfl
  rewrite [unfolded, respondTo_answer reader asked read a [b]]
  dsimp only
  rewrite [respondTo_answer reader asked' read' b []]
  rfl

/-! ## How a batch is answered -/

/-- **What the calls of a line in a batch come to**: each call's, from what the connection
holds. -/
theorem Line.slots_none {D : Type} (J : Json) (linger : String) (build : Nat) (phase : Phase)
    (subscription : Option Id) (watching : Id → Option (Watch D))
    {read : Except ExactJSON.ReadError Value} (alone : single read = none) :
    Line.slots J linger build phase subscription watching read =
      Line.calls J phase none { subscription, watching, performed := 0 } (Calls J.reader read) := by
  unfold Line.slots
  rewrite [alone]
  rfl

/-- **A line whose calls each answer at once**, none of them a subscription's: what they do, then
the response JSON-RPC gives the line with their answers. -/
theorem handleLine_now {s : State} {read : Except ExactJSON.ReadError Value} {effects : List Effect}
    {slots : List Slot} (answers : Answers)
    (handled :
      (handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)).2 =
        (effects, slots))
    (streams : slots.any Slot.streams = false) (waits : slots.any Slot.waits = false)
    (answered : slots.filterMap Slot.answer? = answers) :
    (handleLine s read).2 =
      effects ++ (respondIn Method.reader read answers).toList.map Effect.respond := by
  simp only [handleLine, handled, streams, waits, answered, Bool.false_eq_true, ↓reduceIte]

/-- **The answers `traded` gives a batch** at a ready connection: its calls' answers, the first two
traded. -/
theorem traded_batch {σ D : Type} (J : Json) (phase : σ → Phase) (subscription : σ → Option Id)
    (watching : σ → Id → Option (Watch D)) (s : σ) {items : Array Value} {version : String}
    {calls : List Method} {first second : Except ExactJSON.RPC.Error Value}
    {rest : List (Except ExactJSON.RPC.Error Value)} (ready : phase s = .ready version)
    (called : Calls J.reader (.ok (.array items)) = calls)
    (answered :
      Line.answers J.result (fun _ => (.done, {}))
          (Line.calls J (.ready version) none
            { subscription := subscription s, watching := watching s, performed := 0 } calls)
          [] =
        first :: second :: rest) :
    traded J phase subscription watching s (.ok (.array items)) =
      some (second :: first :: rest) := by
  simp only [traded, ready, called, answered]

/-- **The answers `batchAnswered` gives a batch of one call it picks** at a ready connection: the
one answer. -/
theorem batchAnswered_one {σ : Type} (reader : ExactJSON.FromValue Method) (phase : σ → Phase)
    (each : Method → Bool) (answer : Except ExactJSON.RPC.Error Value) (s : σ) {items : Array Value}
    {version : String} {m : Method} (ready : phase s = .ready version)
    (called : Calls reader (.ok (.array items)) = [m]) (picked : [m].all each = true) :
    batchAnswered reader phase each answer s (.ok (.array items)) = some [answer] := by
  simp only [batchAnswered, ready, called]
  rewrite [ite_eq_left picked]
  rfl

/-- Whether `session/input`'s keys are any, of bytes `serve` encodes in base64: whether the bytes
are. -/
theorem Line.keys_encode (bytes : List UInt8) :
    Line.keys (Base64.encode bytes) = .ok !bytes.isEmpty := by
  simp only [Line.keys, Base64.decode_encode]

/-- `sessions/subscribe`'s request: the listing of every session, with no input. -/
theorem request_subscribe :
    Call.request? (.subscribe {}) = .ok (.list (.every true false), []) := by
  have parsed : Api.parse (Call.subscribe {}).words = some (.list (.every true false)) :=
    (Api.parse_iff _ _).mpr ⟨trivial, Or.inr rfl⟩
  have input : (Call.subscribe {}).input = some [] := rfl
  simp only [Call.request?, Call.requestOf, parsed, input]

/-- `serve` reads `sessions/subscribe`'s request as `Call.request?` does. -/
theorem json_subscribe : json.request? (.subscribe {}) = .ok (.list (.every true false), []) := by
  rewrite [json_request?]
  exact request_subscribe

/-- **`sessions/subscribe` in a batch** comes to its refusal as no message of its own
(`alone`). -/
theorem Line.ready_subscribe {D : Type} (J : Json) (h : Line.Held D) {request : Api.Request}
    {input : List UInt8} (parsed : J.request? (.subscribe {}) = .ok (request, input)) :
    Line.ready J none h .«sessions/subscribe» = (.now (.error (refused alone)), h) := by
  unfold Line.ready
  simp only [Method.call?, parsed]
  rfl

/-! ## The lines of the kills -/

/-- The ready state leanvim's handshake leaves. -/
abbrev handshaken : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)

/-- The ready state with leanvim's writable attach open under the id 2. -/
abbrev writableAttach : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim",
     watches := [(.integer 2, .stream false {} [] (.near {}))], queue := [.watch (.integer 2)] } :
    StateRec)

/-- `initialized` and `sessions/unsubscribe` of the subscription 9, as the requests 1 and 2, in a
batch. -/
def tradedLine : Except ExactJSON.ReadError Value :=
  .ok
    (.array
      #[request (.integer 1) "initialized" (.tableOf []),
        request (.integer 2) "sessions/unsubscribe" (Subscription.json ⟨.integer 9⟩)])

/-- `sessions/unsubscribe` of the subscription 9, as the request 1, alone in a batch. -/
def dropLine : Except ExactJSON.ReadError Value :=
  .ok (.array #[request (.integer 1) "sessions/unsubscribe" (Subscription.json ⟨.integer 9⟩)])

/-- `session/input` of the key `a`, for the attach 2, as the request 1, alone in a batch. -/
def typedBatch : Except ExactJSON.ReadError Value :=
  .ok
    (.array
      #[request (.integer 1) "session/input"
          (Keys.json { data := Base64.encode [97], subscription := .integer 2 })])

/-- leanvim's `initialize` again, as the request 3, alone on its line. -/
def initializeAgain : Except ExactJSON.ReadError Value :=
  .ok
    (request (.integer 3) "initialize"
      ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
         protocolVersion := protocolVersion } :
          Initialize).json)

/-- `sessions/subscribe`, as the request 1, alone in a batch. -/
def subscribeBatch : Except ExactJSON.ReadError Value :=
  .ok (.array #[request (.integer 1) "sessions/subscribe" (.tableOf [])])

/-- The calls of `tradedLine`: `initialized`, then `sessions/unsubscribe` of the subscription 9. -/
theorem calls_tradedLine :
    Calls Method.reader tradedLine = [.initialized, .«sessions/unsubscribe» (.integer 9)] :=
  Calls_two Method.reader (request?_request (.integer 1) "initialized" [])
    (Method.reader_json .initialized) (request?_request (.integer 2) "sessions/unsubscribe" _)
    (read_unsubscribe (.integer 9))

/-- The response to `tradedLine` on two answers: the batch of each, with its request's id. -/
theorem respondIn_tradedLine (a b : Except ExactJSON.RPC.Error Value) :
    respondIn Method.reader tradedLine [a, b] =
      some
        (.array #[ExactJSON.RPC.response (.integer 1) a, ExactJSON.RPC.response (.integer 2) b]) :=
  respondIn_batchTwo Method.reader (request?_request (.integer 1) "initialized" [])
    (Method.reader_json .initialized) (request?_request (.integer 2) "sessions/unsubscribe" _)
    (read_unsubscribe (.integer 9)) a b

/-- The call of `dropLine`: `sessions/unsubscribe` of the subscription 9. -/
theorem calls_dropLine : Calls Method.reader dropLine = [.«sessions/unsubscribe» (.integer 9)] :=
  Calls_one Method.reader (request?_request (.integer 1) "sessions/unsubscribe" _)
    (read_unsubscribe (.integer 9))

/-- The response to `dropLine` on one answer: the batch of it, with the id 1. -/
theorem respondIn_dropLine (a : Except ExactJSON.RPC.Error Value) :
    respondIn Method.reader dropLine [a] = some (.array #[ExactJSON.RPC.response (.integer 1) a]) :=
  respondIn_batchOne Method.reader (request?_request (.integer 1) "sessions/unsubscribe" _)
    (read_unsubscribe (.integer 9)) a

/-- The call of `typedBatch`: `session/input` of the key `a`, for the attach 2. -/
theorem calls_typedBatch :
    Calls Method.reader typedBatch = [.«session/input» (Base64.encode [97]) (.integer 2)] :=
  Calls_one Method.reader (request?_request (.integer 1) "session/input" _)
    (Method.reader_json (.«session/input» (Base64.encode [97]) (.integer 2)))

/-- The response to `typedBatch` on one answer: the batch of it, with the id 1. -/
theorem respondIn_typedBatch (a : Except ExactJSON.RPC.Error Value) :
    respondIn Method.reader typedBatch [a] =
      some (.array #[ExactJSON.RPC.response (.integer 1) a]) :=
  respondIn_batchOne Method.reader (request?_request (.integer 1) "session/input" _)
    (Method.reader_json (.«session/input» (Base64.encode [97]) (.integer 2))) a

/-- The call of `subscribeBatch`: `sessions/subscribe`. -/
theorem calls_subscribeBatch : Calls Method.reader subscribeBatch = [.«sessions/subscribe»] :=
  Calls_one Method.reader (request?_request (.integer 1) "sessions/subscribe" [])
    (Method.reader_json .«sessions/subscribe»)

/-- The response to `subscribeBatch` on one answer: the batch of it, with the id 1. -/
theorem respondIn_subscribeBatch (a : Except ExactJSON.RPC.Error Value) :
    respondIn Method.reader subscribeBatch [a] =
      some (.array #[ExactJSON.RPC.response (.integer 1) a]) :=
  respondIn_batchOne Method.reader (request?_request (.integer 1) "sessions/subscribe" [])
    (Method.reader_json .«sessions/subscribe») a

/-- `initializeAgain` is a request of its own, with the id 3. -/
theorem single_initializeAgain : single initializeAgain = some (some (.integer 3)) :=
  single_request (request?_initialize (.integer 3) _)

/-- The call of `initializeAgain`: leanvim's `initialize`. -/
theorem calls_initializeAgain :
    Calls Method.reader initializeAgain =
      [.initialize none { name := "leanvim", version? := none } protocolVersion] := by
  unfold initializeAgain
  rewrite [Calls_request Method.reader (request?_initialize (.integer 3) _), read_initialize]
  rfl

/-- The response to `initializeAgain` on one answer: it, with the id 3. -/
theorem respondIn_initializeAgain (a : Except ExactJSON.RPC.Error Value) :
    respondIn Method.reader initializeAgain [a] = some (ExactJSON.RPC.response (.integer 3) a) :=
  respondIn_one (request?_initialize (.integer 3) _) (read_initialize _) a

/-! ## What linger's connection writes of each line -/

/-- **linger's connection answers `tradedLine`**, after a clean handshake, `initialized` refused
as no message of its own and `sessions/unsubscribe` as naming nothing open. -/
theorem step_tradedLine :
    (step handshaken (.received tradedLine)).2 =
      [.respond
          (.array
            #[ExactJSON.RPC.response (.integer 1) (.error (refused alone)),
              ExactJSON.RPC.response (.integer 2) (.error noSuchSubscription)])] := by
  have handled :
    (handleCalls (single tradedLine) (handshaken.nextTicket + maxAsks) handshaken
          (Calls Method.reader tradedLine)).2 =
      ([], [.now (.error (refused alone)), .now (.error noSuchSubscription)]) := by
    rewrite [calls_tradedLine]
    rfl
  show (received handshaken tradedLine).2 = _
  rewrite [received_none (rfl : single tradedLine = none),
    handleLine_now [.error (refused alone), .error noSuchSubscription] handled rfl rfl rfl,
    respondIn_tradedLine]
  rfl

/-- **linger's connection answers `dropLine`**, after a clean handshake, as naming nothing
open. -/
theorem step_dropLine :
    (step handshaken (.received dropLine)).2 =
      [.respond (.array #[ExactJSON.RPC.response (.integer 1) (.error noSuchSubscription)])] := by
  have handled :
    (handleCalls (single dropLine) (handshaken.nextTicket + maxAsks) handshaken
          (Calls Method.reader dropLine)).2 =
      ([], [.now (.error noSuchSubscription)]) := by
    rewrite [calls_dropLine]
    rfl
  show (received handshaken dropLine).2 = _
  rewrite [received_none (rfl : single dropLine = none),
    handleLine_now [.error noSuchSubscription] handled rfl rfl rfl, respondIn_dropLine]
  rfl

/-- **linger's connection answers `typedBatch`**, at a writable attach open, as a control in a
batch (`controlAlone`). -/
theorem step_typedBatch :
    (step writableAttach (.received typedBatch)).2 =
      [.respond
          (.array #[ExactJSON.RPC.response (.integer 1) (.error (refused controlAlone))])] := by
  have handled :
    (handleCalls (single typedBatch) (writableAttach.nextTicket + maxAsks) writableAttach
          (Calls Method.reader typedBatch)).2 =
      ([], [.now (.error (refused controlAlone))]) := by
    rewrite [calls_typedBatch]
    show
      ((converse writableAttach none (.integer 2) false (keyFrames (Base64.encode [97]))).2.1 ++ [],
          [(converse writableAttach none (.integer 2) false
                (keyFrames (Base64.encode [97]))).2.2]) =
        _
    rewrite [keyFrames_decoded (Base64.decode_encode [97])]
    rfl
  show (received writableAttach typedBatch).2 = _
  rewrite [received_none (rfl : single typedBatch = none),
    handleLine_now [.error (refused controlAlone)] handled rfl rfl rfl, respondIn_typedBatch]
  rfl

/-- **linger's connection answers `subscribeBatch`**, after a clean handshake, as no message of
its own (`alone`). -/
theorem step_subscribeBatch :
    (step handshaken (.received subscribeBatch)).2 =
      [.respond (.array #[ExactJSON.RPC.response (.integer 1) (.error (refused alone))])] := by
  have handled :
    (handleCalls (single subscribeBatch) (handshaken.nextTicket + maxAsks) handshaken
          (Calls Method.reader subscribeBatch)).2 =
      ([], [.now (.error (refused alone))]) := by
    rewrite [calls_subscribeBatch]
    show
      ((handleCall (single subscribeBatch) (handshaken.nextTicket + maxAsks) handshaken
                .«sessions/subscribe»).2.1 ++
            [],
          [(handleCall (single subscribeBatch) (handshaken.nextTicket + maxAsks) handshaken
                .«sessions/subscribe»).2.2]) =
        _
    rewrite [handleCall_ready (s := handshaken) (m := .«sessions/subscribe») rfl rfl,
      readyCall_call (m := .«sessions/subscribe») rfl request_subscribe]
    rfl
  show (received handshaken subscribeBatch).2 = _
  rewrite [received_none (rfl : single subscribeBatch = none),
    handleLine_now [.error (refused alone)] handled rfl rfl rfl, respondIn_subscribeBatch]
  rfl

/-- **linger's connection answers `initializeAgain`**, after a clean handshake, as answered
already (`alreadyInitialized`). -/
theorem step_initializeAgain :
    (step handshaken (.received initializeAgain)).2 =
      [.respond (ExactJSON.RPC.response (.integer 3) (.error (refused alreadyInitialized)))] := by
  unfold initializeAgain
  rewrite [handshake_line handshaken _ _ _ _ _ (request?_initialize (.integer 3) _)
      (read_initialize _) rfl,
    respondIn_one (request?_initialize (.integer 3) _) (read_initialize _)]
  rfl

/-! ## What each wrong part gives the line of its kill -/

/-- `traded` gives `tradedLine`, after a clean handshake, the answers of its calls traded. -/
theorem traded_tradedLine :
    traded json impl.phase impl.subscription impl.watching handshaken tradedLine =
      some [.error noSuchSubscription, .error (refused alone)] := by
  have called :
    Calls json.reader tradedLine = [.initialized, .«sessions/unsubscribe» (.integer 9)] := by
    rewrite [json_reader]
    exact calls_tradedLine
  exact traded_batch json impl.phase impl.subscription impl.watching handshaken rfl called rfl

/-- `batchAnswered` answers `done` `dropLine`'s `sessions/unsubscribe`, after a clean
handshake. -/
theorem batchAnswered_dropLine :
    batchAnswered json.reader impl.phase Method.unsubscribes (.ok (json.result .done {})) handshaken
        dropLine =
      some [.ok (json.result .done {})] := by
  have called : Calls json.reader dropLine = [.«sessions/unsubscribe» (.integer 9)] := by
    rewrite [json_reader]
    exact calls_dropLine
  exact batchAnswered_one json.reader impl.phase Method.unsubscribes _ handshaken rfl called rfl

/-- `batchAnswered` answers `done` `typedBatch`'s control, at a writable attach open. -/
theorem batchAnswered_typedBatch :
    batchAnswered json.reader impl.phase Method.controls (.ok (json.result .done {})) writableAttach
        typedBatch =
      some [.ok (json.result .done {})] := by
  have called :
    Calls json.reader typedBatch = [.«session/input» (Base64.encode [97]) (.integer 2)] := by
    rewrite [json_reader]
    exact calls_typedBatch
  exact batchAnswered_one json.reader impl.phase Method.controls _ writableAttach rfl called rfl

/-- `batchAnswered` answers `subscribeBatch`'s `sessions/subscribe` with the `refused` result,
after a clean handshake. -/
theorem batchAnswered_subscribeBatch :
    batchAnswered json.reader impl.phase Method.subscribes (.ok (json.result .refused {}))
        handshaken subscribeBatch =
      some [.ok (json.result .refused {})] := by
  have called : Calls json.reader subscribeBatch = [.«sessions/subscribe»] := by
    rewrite [json_reader]
    exact calls_subscribeBatch
  exact batchAnswered_one json.reader impl.phase Method.subscribes _ handshaken rfl called rfl

/-- `initializedAgain` answers leanvim's `initialize` again, after a clean handshake,
`unsupported`. -/
theorem initializedAgain_initializeAgain :
    initializedAgain json.reader impl.phase handshaken initializeAgain =
      some [.error unsupported] := by
  have again : initializing initializeAgain = true := by
    unfold initializeAgain
    rewrite [initializing, request?_initialize]
    rfl
  unfold initializedAgain
  rewrite [ite_eq_left again, json_reader, calls_initializeAgain]
  rfl

/-! ## The kills -/

/-- **A connection that trades the answers of a batch's first two calls** answers `initialized`
and `sessions/unsubscribe` of nothing open, after a clean handshake, each with the other's
refusal. -/
theorem IsJsonRpc.rejects_traded :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.traded impl json) Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    tradedLine
    (.array
      #[ExactJSON.RPC.response (.integer 1) (.error noSuchSubscription),
        ExactJSON.RPC.response (.integer 2) (.error (refused alone))])
    (reanswered_line json.reader step_tradedLine traded_tradedLine
      (by
        rewrite [json_reader]
        exact respondIn_tradedLine _ _))
    (by
      rewrite [Line.slots_none json _ _ _ _ _ (rfl : single tradedLine = none), json_reader,
        calls_tradedLine]
      change
        _ ≠
          (respondIn Method.reader tradedLine
              [.error (refused alone), .error noSuchSubscription]).toList
      rewrite [respondIn_tradedLine]
      exact
        toList_ne
          (array_ne_of_head
            (response_ne fun same => noSuchSubscription_ne_refused alone (Except.error.inj same))))

/-- **A connection that answers `done` each `sessions/unsubscribe` of a batch of them** answers so,
after a clean handshake, one of nothing open. -/
theorem IsJsonRpc.rejects_unsubscribedDone :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.unsubscribedDone impl json) Mediation.versionNumber
        cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    dropLine (.array #[ExactJSON.RPC.response (.integer 1) (.ok (json.result .done {}))])
    (reanswered_line json.reader step_dropLine batchAnswered_dropLine
      (by
        rewrite [json_reader]
        exact respondIn_dropLine _))
    (by
      rewrite [Line.slots_none json _ _ _ _ _ (rfl : single dropLine = none), json_reader,
        calls_dropLine]
      change _ ≠ (respondIn Method.reader dropLine [.error noSuchSubscription]).toList
      rewrite [respondIn_dropLine]
      exact toList_ne (array_ne_of_head (response_ne nofun)))

/-- **A connection that answers `done` each control of a batch of them** answers so, at a writable
attach open, keys a batch may not hold. -/
theorem IsJsonRpc.rejects_controlsDone :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.controlsDone impl json) Mediation.versionNumber
        cli :=
  IsJsonRpc.rejects_response (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
    writableAttach ((reach_states State.init (reanswered_fst _ _ step) _).trans reach_stream)
    typedBatch (.array #[ExactJSON.RPC.response (.integer 1) (.ok (json.result .done {}))])
    (reanswered_line json.reader step_typedBatch batchAnswered_typedBatch
      (by
        rewrite [json_reader]
        exact respondIn_typedBatch _))
    (by
      rewrite [Line.slots_none json _ _ _ _ _ (rfl : single typedBatch = none), json_reader,
        calls_typedBatch]
      change
        _ ≠
          (respondIn Method.reader typedBatch
              (Line.answers json.result (fun _ => (.done, {}))
                [(Line.converse json.result none
                      { subscription := none, watching := State.watching writableAttach,
                        performed := 0 }
                      (.integer 2) false (Line.keys (Base64.encode [97])) true).1]
                [])).toList
      rewrite [Line.keys_encode]
      change _ ≠ (respondIn Method.reader typedBatch [.error (refused controlAlone)]).toList
      rewrite [respondIn_typedBatch]
      exact toList_ne (array_ne_of_head (response_ne nofun)))

/-- **A connection that answers `initialize` at a ready connection with `unsupported`** answers so
leanvim's `initialize` again, after a clean handshake, where it is refused as answered already. -/
theorem IsJsonRpc.rejects_unsupportedAgain :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.unsupportedAgain impl json.reader)
        Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    initializeAgain (ExactJSON.RPC.response (.integer 3) (.error unsupported))
    (reanswered_line json.reader step_initializeAgain initializedAgain_initializeAgain
      (by
        rewrite [json_reader]
        exact respondIn_initializeAgain _))
    (by
      unfold Line.slots
      rewrite [json_reader, single_initializeAgain, calls_initializeAgain]
      change
        _ ≠ (respondIn Method.reader initializeAgain [.error (refused alreadyInitialized)]).toList
      rewrite [respondIn_initializeAgain]
      exact toList_ne (response_ne fun same => unsupported_ne_refused _ (Except.error.inj same)))

/-- **A connection that answers each subscription's request of a batch of them with the `refused`
result** answers so, after a clean handshake, `sessions/subscribe` in a batch, which is refused as
no message of its own. -/
theorem IsJsonRpc.rejects_asAlone :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.asAlone impl json) Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    subscribeBatch (.array #[ExactJSON.RPC.response (.integer 1) (.ok (json.result .refused {}))])
    (reanswered_line json.reader step_subscribeBatch batchAnswered_subscribeBatch
      (by
        rewrite [json_reader]
        exact respondIn_subscribeBatch _))
    (by
      rewrite [Line.slots_none json _ _ _ _ _ (rfl : single subscribeBatch = none), json_reader,
        calls_subscribeBatch]
      change
        _ ≠
          (respondIn Method.reader subscribeBatch
              (Line.answers json.result (fun _ => (.done, {}))
                [(Line.ready json none
                      { subscription := none, watching := State.watching handshaken,
                        performed := 0 }
                      .«sessions/subscribe»).1]
                [])).toList
      rewrite [Line.ready_subscribe json _ json_subscribe]
      change _ ≠ (respondIn Method.reader subscribeBatch [.error (refused alone)]).toList
      rewrite [respondIn_subscribeBatch]
      exact toList_ne (array_ne_of_head (response_ne nofun)))

end Linger.App.Serve
