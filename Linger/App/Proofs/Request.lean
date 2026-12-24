module

public import Linger.App.CoreSpec
import Linger.App.CoreSpec.Wrong.Serve
public import Linger.Target.WorldSpec
import Linger.App.CoreCode.Serve
import Linger.Os.CoreCode.Answer
import Linger.Target.CoreCode.Name
import Linger.Target.CoreCode.Remote
import Linger.Target.Proofs.Remote
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Table
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json
import Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.HostLines
import ExactJSON.Solution.Write

/-! # A call names one request and gets one answer

`one_request` states how `serve` reads a call as the request of its words and renders its result,
performs each request as its client at every state a connection holds (`Serve.Reached`), how a
remote call and a host's rows read, and how linger reads a host's lines (`remote_hostLines`), as
`Linger.App.Serve.OneRequest`. The headlines it took the
place of are derived here of any parts that meet it, `remote_exact` under the world claim
`Remote.Transport.Delivers`, which it took as a hypothesis, and it is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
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
becomes the one an `initialize` it takes gives (`Initialize.named?`) and stays the same at every
other event, and an `initialize` with a name that is not clean is refused with invalid params and
changes nothing. -/
theorem OneRequest.serve_performs_as_client (h : OneRequest J C M R T S) (evs : List Event)
    (ev : Event) :
    (∀ (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
        (who : String),
        Effect.perform asker method request input who ∈ (M.step (reach M.init M.step evs) ev).2 →
          who = M.client (reach M.init M.step evs)) ∧
      M.client (M.step (reach M.init M.step evs) ev).1 =
        (Initialize.named? J.reader (M.phase (reach M.init M.step evs)) ev).getD
          (M.client (reach M.init M.step evs)) ∧
      ∀ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo : Info)
        (version : String),
        M.phase (reach M.init M.step evs) = .fresh →
          ev = .received (.ok v) →
          ExactJSON.RPC.request? v = some (some id, "initialize", params) →
          J.reader.fromValue? (.tableOf [("initialize", params)]) =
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
  h.2.2.2.2.2.1.1 host messages status records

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

open ExactJSON.RPC (request notification)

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
    .received (.ok (notification "initialized" (.tableOf [])))]

/-- **A connection that heard `leanvim`'s handshake is ready, as `leanvim`.** -/
theorem reach_cleanHandshake :
    reach State.init step cleanHandshake =
      ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) := by
  have initialized :
    ExactJSON.RPC.request? (notification "initialized" (.tableOf [])) =
      some (none, "initialized", .tableOf []) :=
    notification_request? "initialized" []
  have clean : cleanName "leanvim" = true := (cleanName_iff _).mpr clientName_leanvim
  have spoken : protocolVersion ∈ versions := List.mem_singleton.mpr rfl
  simp only [reach, cleanHandshake, List.foldl_cons, List.foldl_nil]
  rw [handshake_line _ _ _ _ _ _ (request?_initialize _ _) (read_initialize _) rfl]
  simp only [greet, init_phase, clean, spoken, ↓reduceIte]
  rw [handshake_line _ _ _ _ _ _ initialized (Method.reader_json .initialized) rfl]
  simp only [greet, State.phase]
  rfl

/-! ## The calls of a batch -/

/-- The calls `respond` makes of a request object or a notification whose call `reader` reads:
that call, after the calls made before it. -/
theorem respondTo_calls (reader : ExactJSON.FromValue Method) {v : ExactJSON.Value}
    {asked : Option Id} {method : String} {params : ExactJSON.Value} {m : Method}
    (h : ExactJSON.RPC.request? v = some (asked, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m) (calls : List Method) :
    ((@ExactJSON.RPC.respondTo (StateM (List Method)) _ Method reader
              (fun call => modifyGet fun calls => (.ok .null, call :: calls)) v).run
          calls).2 =
      m :: calls := by
  unfold ExactJSON.RPC.respondTo ExactJSON.RPC.call
  cases asked <;> simp only [h, read] <;> rfl

/-- **The call of a batch of one request object or notification**: the one `reader` reads of
it. -/
theorem Calls_one (reader : ExactJSON.FromValue Method) {v : ExactJSON.Value} {asked : Option Id}
    {method : String} {params : ExactJSON.Value} {m : Method}
    (h : ExactJSON.RPC.request? v = some (asked, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m) :
    Calls reader (.ok (.array #[v])) = [m] := by
  have unfolded :
    Calls reader (.ok (.array #[v])) =
      ((@ExactJSON.RPC.respondTo (StateM (List Method)) _ Method reader
              (fun call => modifyGet fun calls => (.ok .null, call :: calls)) v).run
          []).2.reverse :=
    rfl
  rewrite [unfolded, respondTo_calls reader h read]
  rfl

/-- **The calls of a batch of two request objects or notifications**: the one `reader` reads of
each, in order. -/
theorem Calls_two (reader : ExactJSON.FromValue Method) {v w : ExactJSON.Value}
    {asked asked' : Option Id} {method method' : String} {params params' : ExactJSON.Value}
    {m m' : Method} (h : ExactJSON.RPC.request? v = some (asked, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (h' : ExactJSON.RPC.request? w = some (asked', method', params'))
    (read' : reader.fromValue? (.tableOf [(method', params')]) = .ok m') :
    Calls reader (.ok (.array #[v, w])) = [m, m'] := by
  have unfolded :
    Calls reader (.ok (.array #[v, w])) =
      ((@ExactJSON.RPC.respondTo (StateM (List Method)) _ Method reader
              (fun call => modifyGet fun calls => (.ok .null, call :: calls)) w).run
          ((@ExactJSON.RPC.respondTo (StateM (List Method)) _ Method reader
                  (fun call => modifyGet fun calls => (.ok .null, call :: calls)) v).run
              []).2).2.reverse :=
    rfl
  rewrite [unfolded, respondTo_calls reader h read, respondTo_calls reader h' read']
  rfl

/-- **A line in a batch** is handled as `handleLine` handles it. -/
theorem received_none {s : State} {read : Except ExactJSON.ReadError ExactJSON.Value}
    (alone : single read = none) : received s read = handleLine s read := by
  unfold received
  rewrite [alone]
  rfl

/-- **What a watch's request asks for is the watch its call opens** (`Call.watch?`), of the
command line's request it reads as. -/
theorem asking_watch? {c : Call} (watches : c.watches = true) (req : Api.Request) :
    some (Watch.asking c.method (readsOnly req) c.host) = c.watch? {} req := by
  cases c <;>
    first
    | (simp [Call.watches] at watches; done)
    | rfl

/-- **The ids of the watches a connection holds, distinct, are at most as many as its watches.** -/
theorem held_length {s : State} {ids : List Id} (nodup : ids.Nodup)
    (held : ∀ i ∈ ids, (s.watching i).isSome) : ids.length ≤ s.watches.length := by
  have within : ids ⊆ s.watches.map Prod.fst := fun i mem => by
    have h := held i mem
    change (s.watches.lookup i).isSome at h
    obtain ⟨p, pmem, same⟩ := List.lookup_isSome_iff.mp h
    exact List.mem_map.mpr ⟨p, pmem, (beq_iff_eq.mp same).symm⟩
  have le := nodup.length_le_of_subset within
  rwa [List.length_map] at le

/-- **A connection holds at most `maxWatches` watches**, when no two share an id (`Keyed`): no list
of distinct ids it holds a watch under is longer. -/
theorem Keyed.bounded {s : State} (keyed : Keyed s) (ids : List Id) (nodup : ids.Nodup)
    (held : ∀ i ∈ ids, (s.watching i).isSome) : ids.length ≤ maxWatches :=
  Nat.le_trans (held_length nodup held) keyed.2

/-- **Every link of a connection is bounded, and a read-only one awaits nothing**, as
`Link.Bounded` and `Link.awaits` say it, when it is so as `Awaits` says it. -/
theorem Awaits.bounded {s : State} (awaits : Awaits s) (id : Id) (w : Watch Session.Wire.Decoder)
    (link : Link) (held : s.watching id = some w) (linked : w.link? = some link) :
    link.Bounded ∧ (w.converses = some true → link.awaits = []) := by
  obtain ⟨within, quiet⟩ := awaits id w held link linked
  refine ⟨by cases link <;> exact within, fun readOnly => ?_⟩
  have settled := quiet readOnly
  cases link with
  | near pending =>
    simp only [Link.settle, List.map_eq_nil_iff] at settled
    simp [Link.awaits, settled]
  | far bridge =>
    simp only [Link.settle, Far.lost, List.map_eq_nil_iff] at settled
    simp [Link.awaits, settled]

/-- `sessions/subscribe` is the one call that opens a subscription and asks for no watch. -/
theorem subscribe_call_method {c : Call} (subscribing : c.subscribes = true)
    (unwatched : c.watches = false) : c.method = "sessions/subscribe" := by
  cases c <;> simp_all [Call.subscribes, Call.watches, Call.method]

/-- A watch's request opens a subscription, by a method other than `sessions/subscribe`. -/
theorem watch_call_method {c : Call} (watches : c.watches = true) :
    subscribes c.method = true ∧ c.method ≠ "sessions/subscribe" := by
  refine ⟨?_, ?_⟩
  · rw [subscribes_method]
    cases c <;>
      first
      | rfl
      | simp [Call.watches] at watches
  · cases c <;>
      first
      | (simp [Call.watches] at watches; done)
      | simp [Call.method]

/-- **A ready connection performs a request alone on its line as that request, as its only
effect, or refuses it, changing nothing**: under the line's first ticket, when its call opens no
subscription; `sessions/subscribe` under the request's id, opening the sessions table under it,
when the connection holds no subscription and no watch under that id, and otherwise answered
`refused`; and a watch's request under the request's id, opening the watch its call asks for, when
the connection holds no subscription and no watch under that id, and fewer than `maxWatches`
watches, which no two of its watches sharing an id (`Keyed`) counts, and otherwise answered
`refused`. -/
theorem ready_request (s : State) (keyed : Keyed s) (version : String) (v : ExactJSON.Value)
    (id : Id) (params : ExactJSON.Value) (m : Method) (c : Call) (req : Api.Request)
    (bytes : List UInt8) (ready : s.phase = .ready version)
    (asked : ExactJSON.RPC.request? v = some (some id, c.method, params))
    (read : Method.reader.fromValue? (.tableOf [(c.method, params)]) = .ok m)
    (called : m.call? = some c) (parsed : c.request? = .ok (req, bytes)) :
    (c.subscribes = false →
        ∃ ticket,
          (step s (.received (.ok v))).2 = [.perform (.call ticket) c.method req bytes s.client]) ∧
      (c.subscribes = true →
        c.watches = false →
        s.subscription = none →
        s.watching id = none →
        (step s (.received (.ok v))).2 = [.perform (.stream id) c.method req bytes s.client] ∧
          (step s (.received (.ok v))).1.subscription = some id ∧
          (step s (.received (.ok v))).1.watching = s.watching) ∧
      (c.subscribes = true →
        c.watches = false →
        (s.subscription ≠ none ∨ (s.watching id).isSome) →
        step s (.received (.ok v)) =
          (s, [.respond (ExactJSON.RPC.response id (.ok (result .refused {})))])) ∧
      (c.watches = true →
        s.subscription ≠ some id →
        s.watching id = none →
        (∀ ids : List Id,
          ids.Nodup → (∀ i ∈ ids, (s.watching i).isSome) → ids.length < maxWatches) →
        (step s (.received (.ok v))).2 = [.perform (.stream id) c.method req bytes s.client] ∧
          (step s (.received (.ok v))).1.watching id = c.watch? {} req) ∧
      (c.watches = true →
        (s.subscription = some id ∨
          (s.watching id).isSome ∨
          ∃ ids : List Id,
            ids.Nodup ∧ (∀ i ∈ ids, (s.watching i).isSome) ∧ maxWatches ≤ ids.length) →
        step s (.received (.ok v)) =
          (s, [.respond (ExactJSON.RPC.response id (.ok (result .refused {})))])) := by
  have notGreet := greets_call called
  have rc :
    readyCall (some (some id)) (s.nextTicket + maxAsks) s m =
      performs s (some (some id)) (s.nextTicket + maxAsks) c.method req bytes c.host :=
    readyCall_call called parsed
  refine
    ⟨fun other => ?_, fun subscribing unwatching unopened unwatched => ?_,
      fun subscribing unwatching held => ?_, fun watches unopened unwatched room => ?_,
      fun watches full => ?_⟩
  · have hp :=
      performs_ticket s (some (some id)) c.method req bytes c.host
        (by
          rw [subscribes_method]; exact other)
    refine ⟨s.nextTicket, ?_⟩
    rw [line_alone s v id c.method params m asked read notGreet version ready
        (by
          rw [rc, hp]; exact .inr rfl),
      rc, hp]
  · have named := subscribe_call_method subscribing unwatching
    have hp := performs_subscribe s id (s.nextTicket + maxAsks) req bytes c.host unopened unwatched
    rw [← named] at hp
    have line := line_one s v id c.method params m asked read notGreet version ready
    refine
      ⟨by
        rw [line_alone s v id c.method params m asked read notGreet version ready
            (by
              rw [rc, hp]; exact .inl rfl),
          rc, hp],
        ?_, ?_⟩
    · change (step s (.received (.ok v))).1.open? = some id
      rw [line.1, rc, hp]
    · funext key
      change (step s (.received (.ok v))).1.watches.lookup key = s.watches.lookup key
      rw [line.2, rc, hp]
  · have named := subscribe_call_method subscribing unwatching
    have hp := performs_subscribe_refused s id (s.nextTicket + maxAsks) req bytes c.host held
    rw [← named] at hp
    exact
      line_now s v id c.method params m asked read notGreet version ready .refused {} (rc.trans hp)
  · obtain ⟨subscribing, notTable⟩ := watch_call_method watches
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
    change (step s (.received (.ok v))).1.watches.lookup id = _
    rw [(line_one s v id c.method params m asked read notGreet version ready).2, rc, hp]
    change (s.watches ++ [(id, _)]).lookup id = _
    rw [lookup_append_one]
    change (s.watching id).or _ = _
    rw [unwatched]
    simpa using asking_watch? watches req
  · obtain ⟨subscribing, notTable⟩ := watch_call_method watches
    have refused :
      ¬(s.watches.length < maxWatches ∧ s.subscription ≠ some id ∧ (s.watching id).isNone) := by
      rintro ⟨fewer, unopened, unwatched⟩
      rcases full with opened | held | ⟨ids, nodup, held, many⟩
      · exact unopened opened
      · rw [Option.isSome_iff_ne_none] at held
        exact held (Option.isNone_iff_eq_none.mp unwatched)
      · have := held_length nodup held
        omega
    have hp :=
      performs_watch_refused s id (s.nextTicket + maxAsks) c.method req bytes c.host subscribing
        notTable refused
    exact
      line_now s v id c.method params m asked read notGreet version ready .refused {} (rc.trans hp)

/-- What `Initialize.named?` gives some name of: a line that holds a request alone, in a fresh
connection, that `reader` reads as `initialize` in a version `serve` speaks with a clean name, that
name. -/
theorem named?_some {reader : ExactJSON.FromValue Method} {phase : Phase} {ev : Event}
    {name : String} (h : Initialize.named? reader phase ev = some name) :
    ∃ v id method params capabilities clientInfo version,
      ev = .received (.ok v) ∧
        phase = .fresh ∧
        ExactJSON.RPC.request? v = some (some id, method, params) ∧
        reader.fromValue? (.tableOf [(method, params)]) =
          .ok (.initialize capabilities clientInfo version) ∧
        version ∈ versions ∧ ClientName clientInfo.name ∧ clientInfo.name = name := by
  cases ev with
  | received read =>
    cases read with
    | error e => simp [Initialize.named?] at h
    | ok v =>
      cases phase with
      | fresh =>
        cases hr : ExactJSON.RPC.request? v with
        | none => simp [Initialize.named?, hr] at h
        | some r =>
          obtain ⟨id?, method, params⟩ := r
          cases id? with
          | none => simp [Initialize.named?, hr] at h
          | some id =>
            cases hm : reader.fromValue? (.tableOf [(method, params)]) with
            | error e => simp [Initialize.named?, hr, hm] at h
            | ok m =>
              cases m with
              | «initialize» capabilities clientInfo
                version =>
                simp only [Initialize.named?, hr, hm] at h
                by_cases c : version ∈ versions ∧ ClientName clientInfo.name
                · rw [ite_eq_left c] at h
                  exact
                    ⟨v, id, method, params, capabilities, clientInfo, version, rfl, rfl, hr, hm,
                      c.1, c.2, Option.some.inj h⟩
                · rw [ite_eq_right c] at h
                  cases h
              | _ => simp [Initialize.named?, hr, hm] at h
      | negotiated _ => simp [Initialize.named?] at h
      | ready _ => simp [Initialize.named?] at h
  | _ => simp [Initialize.named?] at h

/-- **`initialize` alone on its line names a fresh connection's client** when it asks for a version
`serve` speaks with a clean name (`Initialize.named?`). -/
theorem named?_initialize (id : Id) (asked : Initialize) (spoken : asked.protocolVersion ∈ versions)
    (named : ClientName asked.clientInfo.name) :
    Initialize.named? Method.reader .fresh (.received (.ok (request id "initialize" asked.json))) =
      some asked.clientInfo.name := by
  simp only [Initialize.named?, request?_initialize, read_initialize, spoken, named, and_self,
    ↓reduceIte]

/-- **A connection's client is the name an `initialize` it takes gives** (`Initialize.named?`), and
stays the same at every other event. -/
theorem client_named (s : State) (ev : Event) :
    (step s ev).1.client = (Initialize.named? Method.reader s.phase ev).getD s.client := by
  cases h : Initialize.named? Method.reader s.phase ev with
  | some
    name =>
    obtain
      ⟨v, id, method, params, capabilities, clientInfo, version, rfl, fresh, asked, read, spoken,
        clean, rfl⟩ :=
      named?_some h
    rw [handshake_line s v (some id) method params _ asked read rfl]
    have clean' : cleanName clientInfo.name = true := (cleanName_iff _).mpr clean
    simp only [Option.getD_some, greet, fresh, clean', spoken, ↓reduceIte]
    rfl
  | none =>
    rcases client_after s ev with same |
      ⟨v, id, params, capabilities, clientInfo, version, fresh, rfl, asked, read, clean, -⟩
    · exact same
    · have unspoken : version ∉ versions := by
        intro spoken
        simp only [Initialize.named?, fresh, asked, read, spoken, clean, and_self, ↓reduceIte] at h
        cases h
      rw [handshake_line s v (some id) "initialize" params _ asked read rfl]
      have clean' : cleanName clientInfo.name = true := (cleanName_iff _).mpr clean
      simp only [Option.getD_none, greet, fresh, clean', unspoken, ↓reduceIte]

/-- linger's calls name one request and get one answer. -/
theorem one_request_holds :
    OneRequest json cli impl remote Linger.Target.impl Linger.Display.status := by
  have written : ExactJSON.Value.render = ExactJSON.write := funext ExactJSON.Value.render_eq_write
  rw [OneRequest, cli_parse, cli_answer, cli_code, json_request?, json_result, json_reader,
    remote_call, remote_heard, remote_found, remote_said, remote_rows, remote_unheard,
    remote_listing, remote_answerMs, remote_overdue, remote_overdueSays, remote_refusing,
    remote_sendUncounted, remote_keysUncounted, remote_handshake, remote_request, remote_lines,
    remote_up, remote_noted, remote_forwarded, remote_leave, remote_tabling, remote_keys, written]
  exact
    ⟨Call.request?_eq, fun _ _ _ => Call.request?_op, result_eq, fun _ ev =>
      ⟨performs_client _ ev, client_named _ ev,
        fun v id params capabilities clientInfo version fresh happened asked read dirty => by
        subst happened
        exact step_unclean _ v id params capabilities clientInfo version fresh asked read dirty⟩,
      fun request name input messages status replied shows host =>
      ⟨Remote.call_performed request name input,
        Remote.heard_answered messages status replied shows, Remote.heard_refused messages status,
        Remote.found_answer replied shows, Remote.said_eq host shows⟩,
      ⟨Remote.rows_exact, Remote.unheard_eq, Remote.listing_eq, fun _ => rfl, fun _ => rfl,
        Remote.overdue_written, Remote.overdue_eq⟩,
      Remote.refusing_iff, Remote.sendUncounted_iff, Remote.keysUncounted_iff,
      Linger.Target.Remote.argv_eq, fun evs =>
      ⟨Keyed.bounded (keyed_reached evs), Awaits.bounded (awaits_bounded evs),
        fun version v id params m c req bytes ready asked read called parsed =>
        ready_request _ (keyed_reached evs) version v id params m c req bytes ready asked read
          called parsed⟩,
      Linger.Target.Remote.scrub_spec, Linger.Target.Remote.checkHosts_spec,
      Linger.Target.Remote.config_spec, Linger.Target.Remote.transportFor_spec, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, remote_hostLines⟩

end Linger.App.Serve
