module

import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Wrong
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Json
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Json
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches

/-! # A call names one request and gets one answer: what a connection holds and opens

The refutations behind the kills of `one_request` whose wrong part is linger's connection holding
more than it takes or opening other than its call asks: a watch under every id, more than
`maxWatches`; an attach whose link awaits more than `awaitCap`; `sessions/subscribe` answered
`refused` where it opens the sessions table; a watch's request performed past `maxWatches`, under
the id of a watch held or under the subscription's; `sessions/subscribe` performed under the id of
a watch held or while a subscription is open; and a screen's request opening a history, and an
attach's opening one of the other mode. Each holds of a state linger's connection reaches from a
clean handshake and what followed it, which the wrong connection reaches too, and of the line its
kill gives. -/

namespace Linger.App.Serve

open ExactJSON (Value)
variable {C : Cli} {R : RemoteClient} {T : Linger.Target.Targets} {S : Linger.Display.Statuses}

/-! ## Runs a wrong connection steps as linger's -/

/-- Two steps that leave the same state on each of some events reach the same state on them. -/
theorem reach_congr {σ : Type} {f g : σ → Event → σ × List Effect} :
    ∀ (init : σ) (evs : List Event),
      (∀ s, ∀ ev ∈ evs, (f s ev).1 = (g s ev).1) → reach init f evs = reach init g evs
  | _, [], _ => rfl
  | init, ev :: evs, agree => by
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [agree init ev (by simp)]
    exact reach_congr _ evs fun s e mem => agree s e (by simp [mem])

/-- **A connection that writes otherwise than a step at some events reaches the states the step
reaches** (`rewrites`). -/
theorem reach_rewrites {σ : Type} (alt : σ → Event → Option (List Effect))
    (step : σ → Event → σ × List Effect) (init : σ) (evs : List Event) :
    reach init (rewrites alt step) evs = reach init step evs :=
  reach_states init (fun _ _ => rfl) evs

/-- A notification `serve` writes is a request object with no id, with its method and params. -/
theorem notification_request? (method : String) (ms : Array (String × Value)) :
    ExactJSON.RPC.request? (notification method (.table ms)) = some (none, method, .table ms) := by
  simp [ExactJSON.RPC.request?, notification, List.lookup, ExactJSON.RPC.params?, ExactJSON.RPC.id?]

/-- **The request alone on a line, of what `J` reads**, as `OneRequest` names it: its id, its
call, and its call's request and input. -/
theorem loneCall?_eq (J : Json) {v : Value} {id : Id} {params : Value} {m : Method} {c : Call}
    {req : Api.Request} {bytes : List UInt8}
    (asked : ExactJSON.RPC.request? v = some (some id, c.method, params))
    (read : J.reader.fromValue? (.table #[(c.method, params)]) = .ok m) (called : m.call? = some c)
    (parsed : J.request? c = .ok (req, bytes)) : loneCall? J v = some (id, c, req, bytes) := by
  simp only [loneCall?, asked, read, called, parsed]

/-- **A request whose method is no call of the command line is alone on its line as no call.** -/
theorem loneCall?_uncalled (J : Json) {v : Value} {id : Id} {method : String} {params : Value}
    {m : Method} (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : J.reader.fromValue? (.table #[(method, params)]) = .ok m) (uncalled : m.call? = none) :
    loneCall? J v = none := by simp only [loneCall?, asked, read, uncalled]

/-- **A notification is alone on its line as no call.** -/
theorem loneCall?_unnamed (J : Json) {v : Value} {method : String} {params : Value}
    (asked : ExactJSON.RPC.request? v = some (none, method, params)) : loneCall? J v = none := by
  simp only [loneCall?, asked]

/-- **A connection whose line rewrites a call steps leanvim's handshake as linger's**, which
holds no call of the command line. -/
theorem retold_handshake (alter : Call → Option (String × Value)) :
    ∀ s, ∀ ev ∈ cleanHandshake, (retold json alter step s ev).1 = (step s ev).1 := by
  intro s ev mem
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have alone :=
      loneCall?_uncalled json
        (request?_initialize (.integer 1)
          { capabilities? := none, clientInfo := { name := "leanvim", version? := none },
            protocolVersion := protocolVersion })
        (read_initialize _) rfl
    simp only [retold, alone]
  · have alone := loneCall?_unnamed json (notification_request? "initialized" #[])
    simp only [retold, alone]

/-- **A connection whose line rewrites a call reaches linger's state through leanvim's
handshake.** -/
theorem reach_retold_handshake (alter : Call → Option (String × Value)) :
    reach State.init (retold json alter step) cleanHandshake =
      reach State.init step cleanHandshake := reach_congr _ _ (retold_handshake alter)

/-- **A connection whose line rewrites a call holds the state the rewritten request leaves**, under
the same id. -/
theorem retold_fst (J : Json) (alter : Call → Option (String × Value))
    (step : State → Event → State × List Effect) (s : State) {v : Value} {id : Id} {c : Call}
    {req : Api.Request} {bytes : List UInt8} (lone : loneCall? J v = some (id, c, req, bytes))
    {method : String} {params : Value} (altered : alter c = some (method, params)) :
    (retold J alter step s (.received (.ok v))).1 =
      (step s (.received (.ok (request id method params)))).1 := by
  simp only [retold, lone, altered]

/-- **A connection that performs where `OneRequest` has it refuse a request meets no refusal**:
it writes the request's performance, not its refusal. -/
theorem performedAt_refuted {J : Json} {σ : Type} {phase : σ → Phase} {client : σ → String}
    {asks : Call → Bool} {held : σ → Id → Bool} {step : σ → Event → σ × List Effect} {s s' : σ}
    {v : Value} {r : Value}
    (refused :
      rewrites (performedAt J phase client asks held) step s (.received (.ok v)) =
        (s', [.respond r]))
    {version : String} (ready : phase s = .ready version) {id : Id} {c : Call} {req : Api.Request}
    {bytes : List UInt8} (lone : loneCall? J v = some (id, c, req, bytes))
    (chosen : (asks c && held s id) = true) : False := by
  have written := congrArg Prod.snd refused
  simp only [rewrites, performedAt, ready, lone, chosen, ↓reduceIte, Option.getD_some] at written
  simp at written

/-- **A connection that answers `sessions/subscribe` `refused` where `OneRequest` has it opened
meets no opening**: it writes the refusal, not the request's performance. -/
theorem unaskedAt_refuted {J : Json} {σ : Type} {phase : σ → Phase}
    {step : σ → Event → σ × List Effect} {s : σ} {v : Value} {a : Asker} {method : String}
    {req : Api.Request} {bytes : List UInt8} {who : String}
    (performed :
      (rewrites (unaskedAt J phase) step s (.received (.ok v))).2 =
        [.perform a method req bytes who])
    {version : String} (ready : phase s = .ready version) {id : Id} {p : NoParams}
    {req' : Api.Request} {bytes' : List UInt8}
    (lone : loneCall? J v = some (id, .subscribe p, req', bytes')) : False := by
  simp only [rewrites, unaskedAt, ready, lone, Option.getD_some] at performed
  simp at performed

/-! ## States the kills hold -/

/-- `session/screen` of `a`, as the request `k`. -/
def screenAt (k : Nat) : Event :=
  .received (.ok (request (.integer k) "session/screen" (.table #[("name", .string "a")])))

/-- A connection that heard leanvim's handshake and `session/screen` of `a` as the requests 0 to
`n - 1`: each screen asked for under its request. -/
def screening (n : Nat) : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim",
     watches :=
       (List.range n).map fun k : Nat =>
         ((.integer k : Id), (.asked false : Watch Session.Wire.Decoder)) } :
    StateRec)

/-- **`screening n` holds no watch under `n`.** -/
theorem screening_fresh (n : Nat) : (screening n).watching (.integer n) = none := by
  simp only [State.watching, screening, List.lookup_eq_none_iff, List.mem_map, List.mem_range]
  rintro _ ⟨k, lt, rfl⟩
  simp only [bne_iff_ne, ne_eq, ExactJSON.RPC.RequestId.integer.injEq]
  omega

/-- **`screening n` holds a watch under each of 0 to `n - 1`.** -/
theorem screening_held (n : Nat) :
    ∀ i ∈ (List.range n).map fun k : Nat => (.integer k : Id),
      ((screening n).watching i).isSome := by
  intro i mem
  obtain ⟨k, lt, rfl⟩ := List.mem_map.mp mem
  simp only [State.watching, screening, List.lookup_isSome_iff, List.mem_map]
  exact ⟨_, ⟨k, lt, rfl⟩, by simp⟩

/-- The ids 0 to `n - 1` are distinct. -/
theorem ids_nodup (n : Nat) : ((List.range n).map fun k : Nat => (.integer k : Id)).Nodup :=
  List.Pairwise.map _
    (fun _ _ ne same =>
      ne
        (by
          injection same with same
          omega))
    List.nodup_range

/-- **`session/screen` of `a` as the requests 0 to `n - 1` after leanvim's handshake watches each
screen**, while `n` is at most `maxWatches`. -/
theorem reach_screening (n : Nat) (within : n ≤ maxWatches) :
    reach State.init step (cleanHandshake ++ (List.range n).map screenAt) = screening n := by
  induction n with
  | zero => simpa [screening] using reach_cleanHandshake
  | succ n
    ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc, reach_append, ih (by omega)]
    show (step (screening n) (screenAt n)).1 = screening (n + 1)
    obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.screen { name := "a" }) = .ok (r, b) :=
      ⟨_, _, rfl⟩
    have read :
      Method.reader.fromValue? (.table #[("session/screen", .table #[("name", .string "a")])]) =
        .ok (.«session/screen» "a") :=
      Method.reader_json (.«session/screen» "a")
    have rc :=
      readyCall_call (ctx := some (some (.integer n))) (limit := (screening n).nextTicket + maxAsks)
        (s := screening n) (m := .«session/screen» "a") rfl parsed
    have hp :=
      performs_watch (screening n) (.integer n) ((screening n).nextTicket + maxAsks)
        (Call.screen { name := "a" }).method req bytes (Call.screen { name := "a" }).host rfl
        (by decide)
        (by
          simp only [screening, List.length_map, List.length_range]
          omega)
        (by simp [screening, State.subscription]) (screening_fresh n)
    have next :
      screening (n + 1) =
        { screening n with watches := (screening n).watches ++ [(.integer n, .asked false)] } := by
      simp [screening, List.range_succ]
    unfold screenAt
    rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl
        (by rw [rc, hp]),
      rc, hp, next]
    rfl

/-! ## The kills -/

/-- **A connection that holds a watch of a screen under every id** holds more than `maxWatches`
watches from its first state. -/
theorem OneRequest.rejects_unbounded : ¬OneRequest json C (Machine.unbounded impl) R T S := by
  intro h
  have bound :=
    (h.2.2.2.2.2.2.2.2.2.2.1 []).1 ((List.range (maxWatches + 1)).map fun k : Nat => .integer k)
      (ids_nodup _) (fun _ _ => rfl)
  simp only [List.length_map, List.length_range] at bound
  omega

/-- **A connection whose every attach awaits its daemon's confirmation of one control more than
its link takes** holds an attach that awaits more than `awaitCap` once its first read came. -/
theorem OneRequest.rejects_overdue : ¬OneRequest json C (Machine.overdue impl) R T S := by
  intro h
  have bounded :=
    (h.2.2.2.2.2.2.2.2.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])).2.1
  simp only [Machine.overdue, impl] at bounded
  rw [reach_stream] at bounded
  have over := (bounded (.integer 2) _ _ rfl rfl).1
  simp [Link.Bounded, awaitCap] at over

/-- **A connection that answers `sessions/subscribe` `refused` in a ready connection** refuses
the subscription leanvim asks for once it shook hands, where it should open it. -/
theorem OneRequest.rejects_unasked : ¬OneRequest json C (Machine.unasked impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.subscribe {}) = .ok (r, b) := ⟨_, _, rfl⟩
  have asked := request?_request (.integer 2) "sessions/subscribe" #[]
  have read :
    Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  have lone := loneCall?_eq json (c := .subscribe {}) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 cleanHandshake).2.2
  simp only [Machine.unasked, impl] at k
  rw [reach_rewrites, reach_cleanHandshake, json_reader, json_request?] at k
  exact
    unaskedAt_refuted
      ((k protocolVersion _ (.integer 2) _ _ (.subscribe {}) req bytes rfl asked read rfl
              parsed).2.1
          rfl rfl rfl rfl).1
      rfl lone

/-- **A connection that performs a watch's request past `maxWatches` watches** performs leanvim's
seventeenth `session/screen`, where it should refuse it. -/
theorem OneRequest.rejects_overflowing :
    ¬OneRequest json C (Machine.overflowing impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.screen { name := "a" }) = .ok (r, b) :=
    ⟨_, _, rfl⟩
  have asked := request?_request (.integer maxWatches) "session/screen" #[("name", .string "a")]
  have read :
    Method.reader.fromValue? (.table #[("session/screen", .table #[("name", .string "a")])]) =
      .ok (.«session/screen» "a") :=
    Method.reader_json (.«session/screen» "a")
  have lone := loneCall?_eq json (c := .screen { name := "a" }) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 (cleanHandshake ++ (List.range maxWatches).map screenAt)).2.2
  simp only [Machine.overflowing, impl] at k
  rw [reach_rewrites, reach_screening _ (Nat.le_refl _), json_reader, json_request?] at k
  have full :
    ∃ ids : List Id,
      ids.Nodup ∧
        (∀ i ∈ ids, ((screening maxWatches).watching i).isSome) ∧ maxWatches ≤ ids.length :=
    ⟨_, ids_nodup maxWatches, screening_held maxWatches, by simp⟩
  have fresh := screening_fresh maxWatches
  exact
    performedAt_refuted
      ((k protocolVersion _ (.integer maxWatches) _ _ (.screen { name := "a" }) req bytes rfl asked
            read rfl parsed).2.2.2.2
        rfl (.inr (.inr full)))
      rfl lone
      (by
        show
          (Call.watches (.screen { name := "a" }) &&
              (decide (State.subscription (screening maxWatches) ≠ some (.integer maxWatches)) &&
                (State.watching (screening maxWatches) (.integer maxWatches)).isNone)) =
            true
        rw [fresh]
        rfl)

/-- **A connection that performs a watch's request under the id of a watch it holds** performs
leanvim's second `session/screen` under 2, where it should refuse it. -/
theorem OneRequest.rejects_rewatching :
    ¬OneRequest json C (Machine.rewatching impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.screen { name := "a" }) = .ok (r, b) :=
    ⟨_, _, rfl⟩
  have asked := request?_request (.integer 2) "session/screen" #[("name", .string "a")]
  have read :
    Method.reader.fromValue? (.table #[("session/screen", .table #[("name", .string "a")])]) =
      .ok (.«session/screen» "a") :=
    Method.reader_json (.«session/screen» "a")
  have lone := loneCall?_eq json (c := .screen { name := "a" }) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 (cleanHandshake ++ [screenLine])).2.2
  simp only [Machine.rewatching, impl] at k
  rw [reach_rewrites, reach_screen, json_reader, json_request?] at k
  exact
    performedAt_refuted
      ((k protocolVersion _ (.integer 2) _ _ (.screen { name := "a" }) req bytes rfl asked read rfl
            parsed).2.2.2.2
        rfl (.inr (.inl rfl)))
      rfl lone rfl

/-- **A connection that performs a watch's request under the id of the subscription it holds**
performs leanvim's `session/screen` under the 2 of its `sessions/subscribe`, where it should
refuse it. -/
theorem OneRequest.rejects_shadowing : ¬OneRequest json C (Machine.shadowing impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.screen { name := "a" }) = .ok (r, b) :=
    ⟨_, _, rfl⟩
  have asked := request?_request (.integer 2) "session/screen" #[("name", .string "a")]
  have read :
    Method.reader.fromValue? (.table #[("session/screen", .table #[("name", .string "a")])]) =
      .ok (.«session/screen» "a") :=
    Method.reader_json (.«session/screen» "a")
  have lone := loneCall?_eq json (c := .screen { name := "a" }) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 (cleanHandshake ++ [subscribeLine])).2.2
  simp only [Machine.shadowing, impl] at k
  rw [reach_rewrites, reach_subscribed, json_reader, json_request?] at k
  exact
    performedAt_refuted
      ((k protocolVersion _ (.integer 2) _ _ (.screen { name := "a" }) req bytes rfl asked read rfl
            parsed).2.2.2.2
        rfl (.inl rfl))
      rfl lone (by decide)

/-- **A connection that performs `sessions/subscribe` under the id of a watch it holds** performs
leanvim's `sessions/subscribe` under the 2 of its `session/screen`, where it should refuse it. -/
theorem OneRequest.rejects_subscribingOverWatch :
    ¬OneRequest json C (Machine.subscribingOverWatch impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.subscribe {}) = .ok (r, b) := ⟨_, _, rfl⟩
  have asked := request?_request (.integer 2) "sessions/subscribe" #[]
  have read :
    Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  have lone := loneCall?_eq json (c := .subscribe {}) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 (cleanHandshake ++ [screenLine])).2.2
  simp only [Machine.subscribingOverWatch, impl] at k
  rw [reach_rewrites, reach_screen, json_reader, json_request?] at k
  exact
    performedAt_refuted
      ((k protocolVersion _ (.integer 2) _ _ (.subscribe {}) req bytes rfl asked read rfl
            parsed).2.2.1
        rfl rfl (.inr rfl))
      rfl lone
      (by
        simp [State.watching, List.lookup]
        rfl)

/-- **A connection that performs `sessions/subscribe` while it holds a subscription** performs
leanvim's second `sessions/subscribe`, under 3, where it should refuse it. -/
theorem OneRequest.rejects_resubscribing :
    ¬OneRequest json C (Machine.resubscribing impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.subscribe {}) = .ok (r, b) := ⟨_, _, rfl⟩
  have asked := request?_request (.integer 3) "sessions/subscribe" #[]
  have read :
    Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  have lone := loneCall?_eq json (c := .subscribe {}) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 (cleanHandshake ++ [subscribeLine])).2.2
  simp only [Machine.resubscribing, impl] at k
  rw [reach_rewrites, reach_subscribed, json_reader, json_request?] at k
  exact
    performedAt_refuted
      ((k protocolVersion _ (.integer 3) _ _ (.subscribe {}) req bytes rfl asked read rfl
            parsed).2.2.1
        rfl rfl (.inl (by simp [State.subscription])))
      rfl lone (by simp [State.subscription])

/-- **A connection whose `session/screen` opens a watch of the session's history** opens the
history leanvim's `session/screen` names, where it should open its screen. -/
theorem OneRequest.rejects_screenAsHistory :
    ¬OneRequest json C (Machine.screenAsHistory impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.screen { name := "a" }) = .ok (r, b) :=
    ⟨_, _, rfl⟩
  have asked := request?_request (.integer 2) "session/screen" #[("name", .string "a")]
  have read :
    Method.reader.fromValue? (.table #[("session/screen", .table #[("name", .string "a")])]) =
      .ok (.«session/screen» "a") :=
    Method.reader_json (.«session/screen» "a")
  have lone := loneCall?_eq json (c := .screen { name := "a" }) asked read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 cleanHandshake).2.2
  simp only [Machine.screenAsHistory, impl] at k
  rw [reach_retold_handshake, reach_cleanHandshake, json_reader, json_request?] at k
  have room :
    ∀ ids : List Id,
      ids.Nodup →
        (∀ i ∈ ids,
          (State.watching ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
              i).isSome) →
        ids.length < maxWatches := by
    intro ids _ held
    cases ids with
    | nil => decide
    | cons i rest =>
      have := held i (List.mem_cons_self ..)
      simp [State.watching] at this
  have opened :=
    ((k protocolVersion _ (.integer 2) _ _ (.screen { name := "a" }) req bytes rfl asked read rfl
            parsed).2.2.2.1
        rfl (by simp [State.subscription]) rfl room).2
  rw [retold_fst json Call.historyOfScreen step _ lone rfl] at opened
  have history := reach_history
  rw [reach_append, reach_cleanHandshake] at history
  change State.watching (step _ historyLine).1 (.integer 2) = _ at opened
  rw [show (step _ historyLine).1 = _ from history] at opened
  simp [State.watching, List.lookup, Call.watch?] at opened
  exact Bool.noConfusion (Watch.asked.inj (Option.some.inj opened))

/-- **A connection whose read-only `session/attach` opens a writable attach** opens leanvim's
read-only attach writable, where it should open it read-only. -/
theorem OneRequest.rejects_escalating :
    ¬OneRequest json C (Machine.escalating impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed, readOnly⟩ :
    ∃ r b,
      Call.request? (.attach { command? := none, name := "a", readOnly? := some true }) =
          .ok (r, b) ∧
        readsOnly r = true :=
    ⟨_, _, rfl, rfl⟩
  have asked :=
    request?_request (.integer 2) "session/attach"
      #[("name", .string "a"), ("readOnly", .boolean true)]
  have read :
    Method.reader.fromValue?
        (.table
          #[("session/attach", .table #[("name", .string "a"), ("readOnly", .boolean true)])]) =
      .ok (.«session/attach» none "a" (some true)) :=
    Method.reader_json (.«session/attach» none "a" (some true))
  have lone :=
    loneCall?_eq json (c := .attach { command? := none, name := "a", readOnly? := some true }) asked
      read rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 cleanHandshake).2.2
  simp only [Machine.escalating, impl] at k
  rw [reach_retold_handshake, reach_cleanHandshake, json_reader, json_request?] at k
  have room :
    ∀ ids : List Id,
      ids.Nodup →
        (∀ i ∈ ids,
          (State.watching ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
              i).isSome) →
        ids.length < maxWatches := by
    intro ids _ held
    cases ids with
    | nil => decide
    | cons i rest =>
      have := held i (List.mem_cons_self ..)
      simp [State.watching] at this
  have opened :=
    ((k protocolVersion _ (.integer 2) _ _
            (.attach { command? := none, name := "a", readOnly? := some true }) req bytes rfl asked
            read rfl parsed).2.2.2.1
        rfl (by simp [State.subscription]) rfl room).2
  rw [retold_fst json Call.writableOfReadOnly step _ lone rfl] at opened
  have writable := reach_attach
  rw [reach_append, reach_cleanHandshake] at writable
  change State.watching (step _ attachLine).1 (.integer 2) = _ at opened
  rw [show (step _ attachLine).1 = _ from writable] at opened
  simp [State.watching, List.lookup, Call.watch?, readOnly] at opened
  exact Bool.noConfusion (Watch.attaching.inj (Option.some.inj opened)).1

/-- **A connection whose writable `session/attach` opens a read-only attach** opens leanvim's
writable attach read-only, where it should open it writable. -/
theorem OneRequest.rejects_deescalating :
    ¬OneRequest json C (Machine.deescalating impl json) R T S := by
  intro h
  obtain ⟨req, bytes, parsed, writable⟩ :
    ∃ r b,
      Call.request? (.attach { command? := none, name := "a", readOnly? := none }) = .ok (r, b) ∧
        readsOnly r = false :=
    ⟨_, _, rfl, rfl⟩
  have asked := request?_request (.integer 2) "session/attach" #[("name", .string "a")]
  have read :
    Method.reader.fromValue? (.table #[("session/attach", .table #[("name", .string "a")])]) =
      .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  have lone :=
    loneCall?_eq json (c := .attach { command? := none, name := "a", readOnly? := none }) asked read
      rfl parsed
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 cleanHandshake).2.2
  simp only [Machine.deescalating, impl] at k
  rw [reach_retold_handshake, reach_cleanHandshake, json_reader, json_request?] at k
  have room :
    ∀ ids : List Id,
      ids.Nodup →
        (∀ i ∈ ids,
          (State.watching ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)
              i).isSome) →
        ids.length < maxWatches := by
    intro ids _ held
    cases ids with
    | nil => decide
    | cons i rest =>
      have := held i (List.mem_cons_self ..)
      simp [State.watching] at this
  have opened :=
    ((k protocolVersion _ (.integer 2) _ _
            (.attach { command? := none, name := "a", readOnly? := none }) req bytes rfl asked read
            rfl parsed).2.2.2.1
        rfl (by simp [State.subscription]) rfl room).2
  rw [retold_fst json Call.readOnlyOfWritable step _ lone rfl] at opened
  have readOnly := reach_readOnlyAttach
  rw [reach_append, reach_cleanHandshake] at readOnly
  change State.watching (step _ readOnlyAttachLine).1 (.integer 2) = _ at opened
  rw [show (step _ readOnlyAttachLine).1 = _ from readOnly] at opened
  simp [State.watching, List.lookup, Call.watch?, writable] at opened
  exact Bool.noConfusion (Watch.attaching.inj (Option.some.inj opened)).1

end Linger.App.Serve
