module

public import Linger.App.CoreSpec
import Linger.App.CoreSpec.Wrong
public import Linger.Target.WorldSpec
import Linger.App.CoreCode.Serve
import Linger.Os.CoreCode.Answer
import Linger.Target.CoreCode.Name
import Linger.Target.CoreCode.Remote
import Linger.Target.Proofs.Remote
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Serve
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json
import Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.RemoteClient
import ExactJSON.Write

/-! # A call names one request and gets one answer

`one_request` states how `serve` reads a call as the request of its words and renders its result,
performs each request as its client at every state a connection holds (`Serve.Reached`), and how a
remote call and a host's rows read, as `Linger.App.Serve.OneRequest`. The headlines it took the
place of are derived here of any parts that meet it, `remote_exact` under the world claim
`Remote.Transport.Delivers`, which it took as a hypothesis, and it is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON (Value FromValue)
variable {W : Session.Wire.Codec} {J : Json} {C : Cli} {M : Machine W} {R : RemoteClient}
  {T : Linger.Target.Targets} {S : Linger.Display.Statuses}

/-- Of any parts that name one request, a call reads as the request its words parse as, with its
input, exactly when it carries that input. -/
theorem OneRequest.request?_iff (h : OneRequest J C M R T S) (c : Call) (request : Api.Request)
    (bytes : List UInt8) :
    J.request? c = .ok (request, bytes) ↔
      C.parse c.words = some request ∧ c.input = some bytes := by
  rw [h.1]
  unfold Call.requestOf
  split <;> simp_all

/-- **`serve_renders_api`, which `one_request` replaced**: of any parts that name one request, a
call reads as the request its words parse as, with its input, exactly when it carries that input,
its method names the request's operation, and a result says the answer's name and code and what
the request shows. -/
theorem OneRequest.serve_renders_api (h : OneRequest J C M R T S) (c : Call) (request : Api.Request)
    (bytes : List UInt8) (f : Api.Found) (shows : Shows) :
    (J.request? c = .ok (request, bytes) ↔ C.parse c.words = some request ∧ c.input = some bytes) ∧
      (J.request? c = .ok (request, bytes) →
        (methods.lookup c.method).map (·.1) = some request.op) ∧
      J.result f shows =
        Result.json
          { toShows := shows, answer := answerName (C.answer f),
            code := (C.code (C.answer f)).toNat } :=
  ⟨h.request?_iff c request bytes, h.2.1 c request bytes, h.2.2.1 f shows⟩

/-- **`serve_performs_as_client`, which `one_request` replaced**: of any parts that name one
request, at every state a connection holds, it performs each request as its client, whose name
only an `initialize` in a fresh connection that takes its clean name changes, and an `initialize`
with a name that is not clean is refused with invalid params and changes nothing. -/
theorem OneRequest.serve_performs_as_client (h : OneRequest J C M R T S) (evs : List Event)
    (ev : Event) :
    (∀ (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
        (who : String),
        Effect.perform asker method request input who ∈ (M.step (reach M.init M.step evs) ev).2 →
          who = M.client (reach M.init M.step evs)) ∧
      (M.client (M.step (reach M.init M.step evs) ev).1 = M.client (reach M.init M.step evs) ∨
        ∃ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo :
          Info) (version : String),
          M.phase (reach M.init M.step evs) = .fresh ∧
            ev = .received (.ok v) ∧
            ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
            J.reader.fromValue? (.table #[("initialize", params)]) =
              .ok (.initialize capabilities clientInfo version) ∧
            ClientName clientInfo.name ∧
            M.client (M.step (reach M.init M.step evs) ev).1 = clientInfo.name) ∧
      ∀ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo : Info)
        (version : String),
        M.phase (reach M.init M.step evs) = .fresh →
          ev = .received (.ok v) →
          ExactJSON.RPC.request? v = some (some id, "initialize", params) →
          J.reader.fromValue? (.table #[("initialize", params)]) =
            .ok (.initialize capabilities clientInfo version) →
          ¬ClientName clientInfo.name →
          M.step (reach M.init M.step evs) ev =
            (reach M.init M.step evs,
              [.respond
                  (ExactJSON.RPC.response id (.error (ExactJSON.RPC.invalidParams unclean)))]) :=
  h.2.2.2.1 evs ev

/-- **`remote_rows_exact`, which `one_request` replaced**: of any parts that name one request, a
host's rows are what its `sessions/list` returns. -/
theorem OneRequest.remote_rows_exact (h : OneRequest J C M R T S) (host : String)
    (messages : List Value) (status : UInt32) (records : List Record) :
    Remote.Rows R.heard R.rows T.accept C.code S T.scrub host messages status records :=
  h.2.2.2.2.2.1 host messages status records

/-- **`remote_exact`, which `one_request` replaced**: of any parts that name one request, a remote
call is exact and runs `linger serve` after its transport's command, and so, under the world claim
that the transport delivers bytes exactly or runs nothing, the bytes it writes arrive as they are
or not at all. -/
theorem OneRequest.remote_exact (h : OneRequest J C M R T S) (request : Api.Request) (name : String)
    (input : List UInt8) (messages : List Value) (status : UInt32) (replied : Os.Answer)
    (shows : Shows) (host : String) (t : Linger.Target.Remote.Transport)
    (carry : List String → List UInt8 → Option (List UInt8))
    (delivers : Linger.Target.Remote.Transport.Delivers carry t) (bytes : List UInt8) :
    Remote.Exact R.call J.reader J.request? R.heard C.code R.found C.answer R.said T.scrub request
        name input messages status replied shows host ∧
      T.argv t = t.command ++ ["linger", "serve"] ∧
      (carry (T.argv t) bytes = none ∨ carry (T.argv t) bytes = some bytes) := by
  refine
    ⟨h.2.2.2.2.1 request name input messages status replied shows host, h.2.2.2.2.2.2.2.2.2.1 t, ?_⟩
  rw [h.2.2.2.2.2.2.2.2.2.1 t]
  exact delivers bytes

end Linger.App.Serve

end

namespace Linger.App.Serve

/-- **A host's rows are what its `sessions/list` returns**: linger reads records of a host's
answer exactly when the host shook hands and listed them, and the host's rows are its records whose
names a target takes, in order, each the spec's row of its record, so named `name@host`. -/
theorem Remote.rows_exact (host : String) (messages : List ExactJSON.Value) (status : UInt32)
    (records : List Record) :
    Remote.Rows Remote.heard Remote.rows Linger.Target.Name.accept Os.Answer.code
      Linger.Display.status Linger.Target.Remote.scrub host messages status records := by
  refine ⟨?_, Remote.rows_hostRow host records, Remote.rows_keys host records⟩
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

/-- **A ready connection performs a request alone on its line as that request, as its only
effect**: under the line's first ticket, when its call opens no subscription, and under the
request's id, opening its watch, when the call asks for a watch and the connection holds no
subscription and no watch under that id, and fewer than `maxWatches` watches, which no two of its
watches sharing an id (`Keyed`) counts. -/
theorem ready_request (s : State) (keyed : Keyed s) (version : String) (v : ExactJSON.Value)
    (id : Id) (params : ExactJSON.Value) (m : Method) (c : Call) (req : Api.Request)
    (bytes : List UInt8) (ready : s.phase = .ready version)
    (asked : ExactJSON.RPC.request? v = some (some id, c.method, params))
    (read : Method.reader.fromValue? (.table #[(c.method, params)]) = .ok m)
    (called : m.call? = some c) (parsed : c.request? = .ok (req, bytes)) :
    (c.subscribes = false →
        ∃ ticket,
          (step s (.received (.ok v))).2 = [.perform (.call ticket) c.method req bytes s.client]) ∧
      (c.watches = true →
        s.subscription ≠ some id →
        s.watching id = none →
        (∀ ids : List Id,
          ids.Nodup → (∀ i ∈ ids, (s.watching i).isSome) → ids.length < maxWatches) →
        (step s (.received (.ok v))).2 = [.perform (.stream id) c.method req bytes s.client] ∧
          ((step s (.received (.ok v))).1.watching id).isSome) := by
  have notGreet := greets_call called
  have rc :
    readyCall (some (some id)) (s.nextTicket + maxAsks) s m =
      performs s (some (some id)) (s.nextTicket + maxAsks) c.method req bytes c.host :=
    readyCall_call called parsed
  refine ⟨fun other => ?_, fun watches unopened unwatched room => ?_⟩
  · have hp :=
      performs_ticket s (some (some id)) c.method req bytes c.host
        (by
          rw [subscribes_method]; exact other)
    refine ⟨s.nextTicket, ?_⟩
    rw [line_alone s v id c.method params m asked read notGreet version ready
        (by
          rw [rc, hp]; exact .inr rfl),
      rc, hp]
  · have subscribing : subscribes c.method = true := by
      rw [subscribes_method]
      cases c <;>
        first
        | rfl
        | simp [Call.watches] at watches
    have notTable : c.method ≠ "sessions/subscribe" := by
      cases c <;>
        first
        | (simp [Call.watches] at watches; done)
        | simp [Call.method]
    have fewer : s.watches.length < maxWatches := by
      obtain ⟨nodup, held, len⟩ := keyed.counts
      rw [← len]
      exact room _ nodup held
    have hp :=
      performs_watch s id (s.nextTicket + maxAsks) c.method req bytes c.host subscribing notTable
        fewer unopened unwatched
    refine
      ⟨by
        rw [line_alone s v id c.method params m asked read notGreet version ready
            (by
              rw [rc, hp]; exact .inl rfl),
          rc, hp],
        ?_⟩
    change ((step s (.received (.ok v))).1.watches.lookup id).isSome
    rw [(line_one s v id c.method params m asked read notGreet version ready).2, rc, hp]
    change ((s.watches ++ [(id, _)]).lookup id).isSome
    rw [lookup_append_one]
    change ((s.watching id).or _).isSome
    rw [unwatched]
    simp

/-- linger's calls name one request and get one answer. -/
theorem one_request_holds :
    OneRequest json cli impl remote Linger.Target.impl Linger.Display.status := by
  -- linger's lines are rendered as ExactJSON's canonical text writes them (`ExactJSON.write`)
  have written : ExactJSON.Value.render = ExactJSON.write := funext ExactJSON.Value.render_eq_write
  rw [OneRequest, cli_parse, cli_answer, cli_code, json_request?, json_result, json_reader,
    remote_call, remote_heard, remote_found, remote_said, remote_rows, remote_refusing,
    remote_sendUncounted, remote_keysUncounted, remote_handshake, remote_request, remote_lines,
    remote_up, remote_noted, remote_forwarded, remote_leave, remote_tabling, remote_keys, written]
  exact
    ⟨Call.request?_eq, fun _ _ _ => Call.request?_op, result_eq, fun _ ev =>
      ⟨performs_client _ ev, client_after _ ev,
        fun v id params capabilities clientInfo version fresh happened asked read dirty => by
        subst happened
        exact step_unclean _ v id params capabilities clientInfo version fresh asked read dirty⟩,
      fun request name input messages status replied shows host =>
      ⟨Remote.call_performed request name input,
        Remote.heard_answered messages status replied shows, Remote.heard_refused messages status,
        Remote.found_answer replied shows, Remote.said_eq host shows⟩,
      Remote.rows_exact, Remote.refusing_iff, Remote.sendUncounted_iff, Remote.keysUncounted_iff,
      Linger.Target.Remote.argv_eq,
      fun evs version v id params m c req bytes ready asked read called parsed =>
      ready_request _ (keyed_reached evs) version v id params m c req bytes ready asked read called
        parsed,
      Linger.Target.Remote.scrub_spec, Linger.Target.Remote.checkHosts_spec,
      Linger.Target.Remote.config_spec, Linger.Target.Remote.transportFor_spec, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩

end Linger.App.Serve
