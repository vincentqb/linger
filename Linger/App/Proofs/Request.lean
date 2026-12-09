module

public import Linger.App.CoreSpec
public import Linger.Target.WorldSpec
import Linger.App.CoreCode.Serve
import Linger.Os.CoreCode.Answer
import Linger.Target.CoreCode.Name
import Linger.Target.CoreCode.Remote
import Linger.Target.Proofs.Remote
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Serve

/-! # A call names one request and gets one answer

`one_request` states how `serve` reads a call as the request of its words and renders its result,
performs each request as its client at every state a connection holds (`Serve.Reached`), and how a
remote call and a host's rows read, as `Linger.App.Serve.OneRequest`. The headlines it took the
place of are derived here of any parts that meet it, `remote_exact` under the world claim
`Remote.Transport.Delivers`, which it took as a hypothesis, and it is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON (Value FromValue)
variable {σ : Type} {perform : Call → Except String (Api.Request × List UInt8)}
  {parse : List String → Option Api.Request} {answer : Api.Found → Os.Answer}
  {code : Os.Answer → UInt32} {result : Api.Found → Shows → Value} {reader : FromValue Method}
  {init : σ} {phase : σ → Phase} {client : σ → String} {step : σ → Event → σ × List Effect}
  {call : Api.Request → String → List UInt8 → Option (String × Value)}
  {heard : List Value → UInt32 → Remote.Heard} {found : Os.Answer → Shows → Api.Found}
  {said : String → Shows → List String} {clean : String → String}
  {rows : String → List Record → List Record} {accept : String → Option String}
  {argv : Linger.Target.Remote.Transport → List String}

/-- **`serve_renders_api`, which `one_request` replaced**: of any parts that name one request, a
call reads as the request its words parse as, with its input, exactly when it carries that input,
its method names the request's operation, and a result says the answer's name and code and what
the request shows. -/
theorem OneRequest.serve_renders_api
    (h :
      OneRequest perform parse answer code result reader init phase client step call heard found
        said clean rows accept argv)
    (c : Call) (request : Api.Request) (bytes : List UInt8) (f : Api.Found) (shows : Shows) :
    (perform c = .ok (request, bytes) ↔ parse c.words = some request ∧ c.input = some bytes) ∧
      (perform c = .ok (request, bytes) → (methods.lookup c.method).map (·.1) = some request.op) ∧
      result f shows =
        Result.json
          { toShows := shows, answer := answerName (answer f), code := (code (answer f)).toNat } :=
  ⟨h.1 c request bytes, h.2.1 c request bytes, h.2.2.1 f shows⟩

/-- **`serve_performs_as_client`, which `one_request` replaced**: of any parts that name one
request, at every state a connection holds, it performs each request as its client, whose name
only an `initialize` in a fresh connection that takes its clean name changes, and an `initialize`
with a name that is not clean is refused with invalid params and changes nothing. -/
theorem OneRequest.serve_performs_as_client
    (h :
      OneRequest perform parse answer code result reader init phase client step call heard found
        said clean rows accept argv)
    (evs : List Event) (ev : Event) :
    (∀ (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
        (who : String),
        Effect.perform asker method request input who ∈ (step (reach init step evs) ev).2 →
          who = client (reach init step evs)) ∧
      (client (step (reach init step evs) ev).1 = client (reach init step evs) ∨
        ∃ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo :
          Info) (version : String),
          phase (reach init step evs) = .fresh ∧
            ev = .received (.ok v) ∧
            ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
            reader.fromValue? (.table #[("initialize", params)]) =
              .ok (.initialize capabilities clientInfo version) ∧
            ClientName clientInfo.name ∧
            client (step (reach init step evs) ev).1 = clientInfo.name) ∧
      ∀ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo : Info)
        (version : String),
        phase (reach init step evs) = .fresh →
          ev = .received (.ok v) →
          ExactJSON.RPC.request? v = some (some id, "initialize", params) →
          reader.fromValue? (.table #[("initialize", params)]) =
            .ok (.initialize capabilities clientInfo version) →
          ¬ClientName clientInfo.name →
          step (reach init step evs) ev =
            (reach init step evs,
              [.respond
                  (ExactJSON.RPC.response id (.error (ExactJSON.RPC.invalidParams unclean)))]) :=
  h.2.2.2.1 evs ev

/-- **`remote_rows_exact`, which `one_request` replaced**: of any parts that name one request, a
host's rows are what its `sessions/list` returns. -/
theorem OneRequest.remote_rows_exact
    (h :
      OneRequest perform parse answer code result reader init phase client step call heard found
        said clean rows accept argv)
    (host : String) (messages : List Value) (status : UInt32) (records : List Record) :
    Remote.Rows heard rows accept code host messages status records :=
  h.2.2.2.2.2.1 host messages status records

/-- **`remote_exact`, which `one_request` replaced**: of any parts that name one request, a remote
call is exact and runs `linger serve` after its transport's command, and so, under the world claim
that the transport delivers bytes exactly or runs nothing, the bytes it writes arrive as they are
or not at all. -/
theorem OneRequest.remote_exact
    (h :
      OneRequest perform parse answer code result reader init phase client step call heard found
        said clean rows accept argv)
    (request : Api.Request) (name : String) (input : List UInt8) (messages : List Value)
    (status : UInt32) (replied : Os.Answer) (shows : Shows) (host : String)
    (t : Linger.Target.Remote.Transport) (carry : List String → List UInt8 → Option (List UInt8))
    (delivers : Linger.Target.Remote.Transport.Delivers carry t) (bytes : List UInt8) :
    Remote.Exact call reader perform heard code found answer said clean request name input messages
        status replied shows host ∧
      argv t = t.command ++ ["linger", "serve"] ∧
      (carry (argv t) bytes = none ∨ carry (argv t) bytes = some bytes) := by
  refine ⟨h.2.2.2.2.1 request name input messages status replied shows host, h.2.2.2.2.2.2 t, ?_⟩
  rw [h.2.2.2.2.2.2 t]
  exact delivers bytes

end Linger.App.Serve

end

namespace Linger.App.Serve

/-- **A host's rows are what its `sessions/list` returns**: linger reads records of a host's
answer exactly when the host shook hands and listed them, and the host's rows are its records whose
names a target takes, in order, each named `name@host`. -/
theorem Remote.rows_exact (host : String) (messages : List ExactJSON.Value) (status : UInt32)
    (records : List Record) :
    Remote.Rows Remote.heard Remote.rows Linger.Target.Name.accept Os.Answer.code host messages
      status records := by
  refine ⟨?_, Remote.rows_keys host records⟩
  unfold Remote.Lists
  constructor
  · rintro ⟨shows, heard, listed⟩
    obtain ⟨shook, answered⟩ := (Remote.heard_answered messages status .done shows).mp heard
    exact ⟨shook, shows, answered, listed⟩
  · rintro ⟨shook, shows, answered, listed⟩
    exact ⟨shows, (Remote.heard_answered messages status .done shows).mpr ⟨shook, answered⟩, listed⟩

/-- A step that renames the client of what it performs reaches the states the step reaches. -/
theorem reach_asCli {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (evs : List Event) :
    reach init (asCli step) evs = reach init step evs := rfl

/-- A handshake with a clean client name, `leanvim`'s: `initialize`, in the version `serve` speaks,
then `initialized`. -/
def cleanHandshake : List Event :=
  [.received
      (.ok
        (request (.integer 1) "initialize"
          ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
             protocolVersion := protocolVersion } :
              Initialize).json)),
    .received (.ok (notification "initialized" (.table #[])))]

/-- **A connection that heard `leanvim`'s handshake is ready, as `leanvim`.** -/
theorem reach_cleanHandshake :
    reach State.init step cleanHandshake =
      ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) := by
  have initialized :
    ExactJSON.RPC.request? (notification "initialized" (.table #[])) =
      some (none, "initialized", .table #[]) := by
    simp [ExactJSON.RPC.request?, notification, List.lookup, ExactJSON.RPC.params?,
      ExactJSON.RPC.id?]
  have clean : cleanName "leanvim" = true := (cleanName_iff _).mpr clientName_leanvim
  have spoken : protocolVersion ∈ versions := List.mem_singleton.mpr rfl
  simp only [reach, cleanHandshake, List.foldl_cons, List.foldl_nil]
  rw [handshake_line _ _ _ _ _ _ (request?_initialize _ _) (read_initialize _) rfl]
  simp only [greet, init_phase, clean, spoken, ↓reduceIte]
  rw [handshake_line _ _ _ _ _ _ initialized (Method.reader_json .initialized) rfl]
  simp only [greet, State.phase]
  rfl

/-- linger's calls name one request and get one answer. -/
theorem one_request_holds :
    OneRequest Call.request? Api.parse Api.answer Os.Answer.code result Method.reader State.init
      State.phase State.client step Remote.call Remote.heard Remote.found Remote.said
      Linger.Target.Remote.scrub Remote.rows Linger.Target.Name.accept Linger.Target.Remote.argv :=
  ⟨Call.request?_iff, fun _ _ _ => Call.request?_op, result_eq, fun _ ev =>
    ⟨performs_client _ ev, client_after _ ev,
      fun v id params capabilities clientInfo version fresh happened asked read dirty => by
      subst happened
      exact step_unclean _ v id params capabilities clientInfo version fresh asked read dirty⟩,
    fun request name input messages status replied shows host =>
    ⟨Remote.call_performed request name input, Remote.heard_answered messages status replied shows,
      Remote.heard_refused messages status, Remote.found_answer replied shows,
      Remote.said_eq host shows⟩,
    Remote.rows_exact, Linger.Target.Remote.argv_eq⟩

end Linger.App.Serve
