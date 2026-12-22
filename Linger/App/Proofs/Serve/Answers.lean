module

public import Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Api
import all Linger.App.CoreCode.Commands
import all Linger.App.Proofs.Api
import all Linger.App.CoreCode.Codec
import Linger.App.Proofs.Codec
import Linger.App.Proofs.Method
import ExactJSON.ReadLaws
import ExactJSON.StreamLaws

/-! # A connection's calls and its JSON-RPC answers

How `Method.reader` reads a call: as the call, of the method it names. How a line is answered
(`respondTo`): a request gets its call's answer with its id, a notification no response, a value
that is no request object an invalid request and a line that is no JSON text the parse error, each
with id null, and a response carries as results only the answers it was given. A result is the
command line's answer, by name and code, then what the request shows; a connection starts before
its handshake, and each version's welcome is its own. The names a client may give are those
`cleanName` takes. -/

namespace Linger.App.Serve

open ExactJSON (Value toValue)

/-! ## Calls read -/

/-- The method a call is of: its constructor's name, the one key of its object (`Method.json`). -/
def Method.name : Method → String
  | .initialize .. => "initialize"
  | .initialized => "initialized"
  | .«sessions/list» _ => "sessions/list"
  | .«sessions/subscribe» => "sessions/subscribe"
  | .«sessions/unsubscribe» _ => "sessions/unsubscribe"
  | .«session/screen» _ => "session/screen"
  | .«session/history» _ => "session/history"
  | .«session/attach» .. => "session/attach"
  | .«session/table» .. => "session/table"
  | .«session/start» .. => "session/start"
  | .«session/resume» _ => "session/resume"
  | .«session/send» .. => "session/send"
  | .«session/input» .. => "session/input"
  | .«session/keys» .. => "session/keys"
  | .«session/detach» .. => "session/detach"
  | .«session/kill» _ => "session/kill"
  | .«session/rename» .. => "session/rename"
  | .«session/capture» .. => "session/capture"
  | .«session/resize» .. => "session/resize"
  | .«session/wait» _ => "session/wait"

/-- A call's object is one member, under its method, that holds its params. -/
theorem Method.json_name (m : Method) : ∃ params, m.json = .table #[(m.name, params)] := by
  cases m <;> exact ⟨_, rfl⟩

/-- **`Method.reader` reads a call's object as the call.** -/
theorem Method.reader_json (m : Method) : Method.reader.fromValue? m.json = .ok m :=
  (Method.reader_lawful.fromValue_iff m m.json).mpr (Method.reader_lawful.view_toValue m)

/-- **A call read of a method and its params is of that method.** -/
theorem Method.reader_name {method : String} {params : Value} {m : Method}
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m) : method = m.name := by
  have seen := (Method.reader_lawful.fromValue_iff m _).mp read
  obtain ⟨p, written⟩ := m.json_name
  change Value.keepWith Method.views (.table #[(method, params)]) = m.json at seen
  rw [written] at seen
  cases found : List.lookup method Method.views with
  | none => simp [Value.keepWith, found] at seen
  | some f =>
    simp [Value.keepWith, found] at seen
    exact seen.1

/-- The call of a command line's request is of the method it is a call of. -/
theorem Method.call?_name {m : Method} {call : Call} (called : m.call? = some call) :
    call.method = m.name := by
  cases m <;> simp only [Method.call?, reduceCtorEq] at called
  all_goals
    first
    | (cases called; rfl)
    | (split at called <;> (simp_all; try cases called; rfl))

/-! ## JSON-RPC's answers -/

/-- The answers `respond` takes in turn. -/
abbrev Answers : Type := List (Except ExactJSON.RPC.Error Value)

/-- An id's value reads back as the id. -/
theorem Id.of_value (id : Id) : ExactJSON.RPC.RequestId.of? id.value = some id := by
  cases id <;> rfl

/-- Two ids are one when their values are. -/
theorem Id.value_inj {id id' : Id} (same : id.value = id'.value) : id = id' := by
  have := congrArg ExactJSON.RPC.RequestId.of? same
  rw [Id.of_value, Id.of_value] at this
  exact Option.some.inj this

/-- What a response object carries as its result. -/
theorem member_result (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    member? "result" (ExactJSON.RPC.response id answer) =
      match answer with
      | .ok r => some r
      | .error _ => none := by
  cases answer <;> simp [ExactJSON.RPC.response, member?, List.lookup]

/-- The results of a response object: its result, when it carries one. -/
theorem results_response (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    results (ExactJSON.RPC.response id answer) =
      match answer with
      | .ok r => [r]
      | .error _ => [] := by
  cases answer <;> simp [results, ExactJSON.RPC.response, member?, List.lookup]

/-- A response with a result is the response of that result to that id. -/
theorem response_ok_inj {id id' : Id} {w : Value} {a : Except ExactJSON.RPC.Error Value}
    (same : ExactJSON.RPC.response id (.ok w) = ExactJSON.RPC.response id' a) :
    id = id' ∧ a = .ok w := by
  cases a with
  | ok w' =>
    simp [ExactJSON.RPC.response] at same
    exact ⟨Id.value_inj same.1, by rw [same.2]⟩
  | error e => simp [ExactJSON.RPC.response] at same

/-- What a request object is: a table. -/
theorem request?_table {v : Value} {r : Option Id × String × Value}
    (asked : ExactJSON.RPC.request? v = some r) : ∃ ms, v = .table ms := by
  cases v <;> simp [ExactJSON.RPC.request?] at asked
  exact ⟨_, rfl⟩

/-- A request `serve` writes is a request object, with its id, method and params. -/
theorem request?_request (id : Id) (method : String) (ms : Array (String × Value)) :
    ExactJSON.RPC.request? (request id method (.table ms)) = some (some id, method, .table ms) := by
  simp [ExactJSON.RPC.request?, request, List.lookup, ExactJSON.RPC.params?, ExactJSON.RPC.id?,
    Id.of_value]

/-- The answer `inTurn` gives a call, and the answers it leaves. -/
theorem inTurn_run (m : Method) (answers : Answers) :
    (inTurn m).run answers =
      match answers with
      | a :: rest => (a, rest)
      | [] => (.error ExactJSON.RPC.invalidRequest, []) := by
  cases answers <;> rfl

/-- How `respond` calls a call on answers taken in turn: a call `reader` reads takes the next
answer, or an error when none is left, and any other an error, taking none. -/
theorem call_takes (reader : ExactJSON.FromValue Method) (method : String) (params : Value)
    (answers : Answers) :
    answers =
        ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
              answers).1 ::
          ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
              answers).2 ∨
      ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run answers).2 =
          answers ∧
        ∃ e,
          ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
                answers).1 =
            .error e := by
  unfold ExactJSON.RPC.call
  simp only
  split
  · rw [inTurn_run]
    cases answers with
    | nil => exact .inr ⟨rfl, _, rfl⟩
    | cons a rest => exact .inl rfl
  · exact .inr ⟨rfl, _, rfl⟩

/-- A call `reader` reads takes the next answer. -/
theorem call_read (reader : ExactJSON.FromValue Method) {method : String} {params : Value}
    {m : Method} (read : reader.fromValue? (.table #[(method, params)]) = .ok m)
    (a : Except ExactJSON.RPC.Error Value) (rest : Answers) :
    (@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run (a :: rest) =
      (a, rest) := by
  unfold ExactJSON.RPC.call
  simp only [read]
  rfl

/-- **The response to a request**, on answers taken in turn: its call's answer, with its id. -/
theorem respondTo_request (reader : ExactJSON.FromValue Method) {v : Value} {id : Id}
    {method : String} {params : Value}
    (asked : ExactJSON.RPC.request? v = some (some id, method, params)) (answers : Answers) :
    (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers =
      (some
          (ExactJSON.RPC.response id
            ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
                answers).1),
        ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
            answers).2) := by
  unfold ExactJSON.RPC.respondTo
  simp only [asked]
  rfl

/-- **A notification gets no response**, though its call is called. -/
theorem respondTo_notification (reader : ExactJSON.FromValue Method) {v : Value} {method : String}
    {params : Value} (asked : ExactJSON.RPC.request? v = some (none, method, params))
    (answers : Answers) :
    (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers =
      (none,
        ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
            answers).2) := by
  unfold ExactJSON.RPC.respondTo
  simp only [asked]
  rfl

/-- **A value that is no request object is an invalid request**, with id null. -/
theorem respondTo_invalid (reader : ExactJSON.FromValue Method) {v : Value}
    (unasked : ExactJSON.RPC.request? v = none) (answers : Answers) :
    (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers =
      (some (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest)), answers) := by
  unfold ExactJSON.RPC.respondTo
  simp only [unasked]
  rfl

/-- The response to a line that is one value and no array is the response to that value. -/
theorem respondIn_single (reader : ExactJSON.FromValue Method) {v : Value}
    (single : ∀ items, v ≠ .array items) (answers : Answers) :
    respondIn reader (.ok v) answers =
      ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers).1 := by
  cases v with
  | array items => exact absurd rfl (single items)
  | _ => rfl

/-- **A line that is no JSON text gets the parse error**, with id null. -/
theorem respondIn_error (reader : ExactJSON.FromValue Method) (e : ExactJSON.ReadError)
    (answers : Answers) :
    respondIn reader (.error e) answers =
      some (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError e))) := rfl

/-- **A request's response is its call's answer, with its id**: the first of the answers, for a
call `reader` reads. -/
theorem respondIn_request (reader : ExactJSON.FromValue Method) {v : Value} {id : Id}
    {method : String} {params : Value}
    (asked : ExactJSON.RPC.request? v = some (some id, method, params)) (answers : Answers) :
    respondIn reader (.ok v) answers =
      some
        (ExactJSON.RPC.response id
          ((@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run
              answers).1) := by
  obtain ⟨ms, rfl⟩ := request?_table asked
  rw [respondIn_single reader (fun _ => by simp) answers, respondTo_request reader asked]

/-- **A notification's line gets no response.** -/
theorem respondIn_notification (reader : ExactJSON.FromValue Method) {v : Value} {method : String}
    {params : Value} (asked : ExactJSON.RPC.request? v = some (none, method, params))
    (answers : Answers) : respondIn reader (.ok v) answers = none := by
  obtain ⟨ms, rfl⟩ := request?_table asked
  rw [respondIn_single reader (fun _ => by simp) answers, respondTo_notification reader asked]

/-- The calls of a line that is no JSON text: none. -/
theorem Calls_error (reader : ExactJSON.FromValue Method) (e : ExactJSON.ReadError) :
    Calls reader (.error e) = [] := rfl

/-- **The call of a request object or notification**: the one `reader` reads of its method and
params, when it reads one. -/
theorem Calls_request (reader : ExactJSON.FromValue Method) {v : Value} {asked : Option Id}
    {method : String} {params : Value}
    (h : ExactJSON.RPC.request? v = some (asked, method, params)) :
    Calls reader (.ok v) =
      match reader.fromValue? (.table #[(method, params)]) with
      | .ok m => [m]
      | .error _ => [] := by
  obtain ⟨ms, rfl⟩ := request?_table h
  unfold Calls ExactJSON.RPC.respond ExactJSON.RPC.respondTo ExactJSON.RPC.call
  cases hr : reader.fromValue? (.table #[(method, params)]) <;> cases asked <;>
    simp only [h, hr] <;>
    rfl

/-- A value that is no request object, and no array, holds no call. -/
theorem Calls_invalid (reader : ExactJSON.FromValue Method) {v : Value}
    (unasked : ExactJSON.RPC.request? v = none) (single : ∀ items, v ≠ .array items) :
    Calls reader (.ok v) = [] := by
  cases v with
  | array items => exact absurd rfl (single items)
  | _ =>
    unfold Calls ExactJSON.RPC.respond ExactJSON.RPC.respondTo
    simp only [unasked]
    rfl

theorem suffix_of_cons {α : Type} {l rest : List α} {a : α} (h : l = a :: rest) : rest <:+ l := by
  subst h
  exact List.suffix_cons a rest

theorem mem_of_cons {α : Type} {l rest : List α} {a b : α} (h : l = a :: rest) (same : a = b) :
    b ∈ l := by
  subst h
  subst same
  simp

/-- **What `respondTo` answers, on answers taken in turn**: the answers it leaves are a suffix of
them, and a response it gives is a response object whose answer, when a result, is one of them. -/
theorem respondTo_results (reader : ExactJSON.FromValue Method) (v : Value) (answers : Answers) :
    ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers).2 <:+
        answers ∧
      ∀ out ∈ ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers).1,
        ∃ id a, out = ExactJSON.RPC.response id a ∧ ∀ x, a = .ok x → .ok x ∈ answers := by
  cases asked : ExactJSON.RPC.request? v with
  | none =>
    rw [respondTo_invalid reader asked]
    refine ⟨List.suffix_refl _, fun out held => ?_⟩
    cases held
    exact ⟨_, _, rfl, fun x h => by cases h⟩
  | some r =>
    obtain ⟨id?, method, params⟩ := r
    rcases call_takes reader method params answers with took | ⟨kept, e, refused⟩
    · cases id? with
      | none =>
        rw [respondTo_notification reader asked]
        exact ⟨suffix_of_cons took, fun out held => by cases held⟩
      | some id =>
        rw [respondTo_request reader asked]
        refine ⟨suffix_of_cons took, fun out held => ?_⟩
        cases held
        exact ⟨id, _, rfl, fun x h => mem_of_cons took h⟩
    · cases id? with
      | none =>
        rw [respondTo_notification reader asked, kept]
        exact ⟨List.suffix_refl _, fun out held => by cases held⟩
      | some id =>
        rw [respondTo_request reader asked, kept, refused]
        refine ⟨List.suffix_refl _, fun out held => ?_⟩
        cases held
        exact ⟨id, _, rfl, fun x h => by cases h⟩

/-- What a batch's members are answered, on answers taken in turn, each in turn: the answers left
are a suffix of them, and each response is a response object whose answer, when a result, is one
of them. -/
theorem mapM_results (reader : ExactJSON.FromValue Method) :
    ∀ (items : List Value) (answers : Answers),
      ((items.mapM (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
              answers).2 <:+
          answers ∧
        ∀
          o ∈
            ((items.mapM (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
                answers).1,
          ∀ out ∈ o, ∃ id a, out = ExactJSON.RPC.response id a ∧ ∀ x, a = .ok x → .ok x ∈ answers
  | [], answers => ⟨List.suffix_refl _, fun o held => absurd held List.not_mem_nil⟩
  | item :: items, answers => by
    obtain ⟨left, carries⟩ := respondTo_results reader item answers
    obtain ⟨left', carries'⟩ :=
      mapM_results reader items
        ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn item).run answers).2
    have split :
      ((item :: items).mapM (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
          answers =
        (((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn item).run answers).1 ::
            ((items.mapM (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
                ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn item).run
                    answers).2).1,
          ((items.mapM (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
              ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn item).run
                  answers).2).2) := by
      rw [List.mapM_cons]
      rfl
    rw [split]
    refine ⟨left'.trans left, fun o held out within => ?_⟩
    rcases List.mem_cons.mp held with rfl | held
    · exact carries out within
    · obtain ⟨id, a, rfl, carried⟩ := carries' o held out within
      exact ⟨id, a, rfl, fun x h => left.subset (carried x h)⟩

/-- **A response carries as its results only answers it was given**: each result of the response
JSON-RPC gives a line, a request's or each of a batch's, is one of the answers taken in turn. -/
theorem respondIn_results (reader : ExactJSON.FromValue Method)
    (read : Except ExactJSON.ReadError Value) (answers : Answers) {out : Value}
    (h : respondIn reader read answers = some out) : ∀ x ∈ results out, .ok x ∈ answers := by
  cases read with
  | error e =>
    rw [respondIn_error] at h
    cases h
    simp [results_response]
  | ok v =>
    cases v with
    | array items =>
      obtain ⟨items⟩ := items
      cases items with
      | nil =>
        change some (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest)) = _ at h
        cases h
        simp [results_response]
      | cons item rest =>
        obtain ⟨-, carries⟩ := mapM_results reader (item :: rest) answers
        have unfolded :
          respondIn reader (.ok (.array ⟨item :: rest⟩)) answers =
            match
              (((item :: rest).mapM
                        (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
                    answers).1.filterMap
                id with
            | [] => none
            | outs => some (.array outs.toArray) :=
          rfl
        rw [unfolded] at h
        revert h carries
        generalize
          (((item :: rest).mapM
                  (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn)).run
              answers).1 =
          rs
        intro h carries
        cases hr : rs.filterMap id with
        | nil => simp only [hr, reduceCtorEq] at h
        | cons o os =>
          simp only [hr, Option.some.injEq] at h
          subst h
          intro x held
          simp only [results, List.mem_filterMap] at held
          obtain ⟨o', within, carried⟩ := held
          rw [← hr] at within
          obtain ⟨opt, held', same⟩ := List.mem_filterMap.mp within
          obtain ⟨id, a, rfl, answered⟩ := carries opt held' o' same
          rw [member_result] at carried
          cases a with
          | ok r =>
            simp only [Option.some.injEq] at carried
            exact answered x (by rw [carried])
          | error e => simp at carried
    | _ =>
      rw [respondIn_single reader (fun _ => by simp) answers] at h
      obtain ⟨-, carries⟩ := respondTo_results reader _ answers
      obtain ⟨id, a, rfl, answered⟩ := carries out h
      intro x held
      rw [results_response] at held
      cases a with
      | ok r =>
        simp only [List.mem_singleton] at held
        exact answered x (by rw [held])
      | error e => simp at held

/-! ## Results, readings and the welcome -/

/-- **A result is the command line's answer**, by name and code, then what the request shows. -/
theorem result_eq (found : Api.Found) (shows : Shows) :
    result found shows =
      Result.json
        { toShows := shows, answer := answerName (Api.answer found),
          code := (Api.answer found).code.toNat } := toValue_result _

/-- The empty line is no JSON text. -/
theorem read_empty_refused :
    ∃ e, ExactJSON.Value.read Linger.Display.Listing.depth ByteArray.empty = .error e := by
  cases read : ExactJSON.Value.read Linger.Display.Listing.depth ByteArray.empty with
  | error e => exact ⟨e, rfl⟩
  | ok v =>
    obtain ⟨⟨s, decoded, text⟩, -⟩ := (ExactJSON.read_text _ _ _).mp read
    rw [show String.fromUTF8? ByteArray.empty = some "" by decide] at decoded
    cases decoded
    have none : ExactJSON.Rfc8259.read? "" = none := by decide
    rw [← ExactJSON.Rfc8259.read?_iff_text, none] at text
    cases text

open ExactJSON in
/-- ` 1`, a space before the integer 1, is JSON: it reads as the integer 1. -/
theorem read_spaced_one :
    ExactJSON.Value.read Linger.Display.Listing.depth " 1".toUTF8 = .ok (.integer 1) := by
  rw [read_text]
  refine ⟨⟨" 1", by decide, ?_⟩, by decide⟩
  have spaced : Rfc8259.Ws [' '] := by simp [Rfc8259.Ws]
  have bare : Rfc8259.Ws [] := by simp [Rfc8259.Ws]
  refine Rfc8259.text_iff_strict.mpr ⟨[' '], ['1'], [], rfl, spaced, .number ?_, bare⟩
  refine ⟨false, ['1'], [], [], none, none, rfl, ⟨⟨by simp, by decide⟩, by simp⟩, .none, .none, ?_⟩
  simp [Rfc8259.numberOf, Rfc8259.digitsValue_eq, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]

/-- The canonical text of the integer 1 is `1`. -/
theorem render_one : ExactJSON.Value.render (.integer 1) = "1" := by
  rw [ExactJSON.Value.render_eq_write, ExactJSON.write, Int.toString_eq_repr, Int.repr_eq_ite,
    ite_eq_left (by decide), Nat.repr_of_lt (by decide),
    Nat.digitChar_eq_one.mpr (show Int.toNat 1 = 1 by decide)]
  rfl

/-- ` 1` is not canonical: a strict reader refuses it. -/
theorem readCanonical_spaced_one :
    (ExactJSON.Value.readCanonical Linger.Display.Listing.depth " 1".toUTF8).isOk = false := by
  cases canonical : ExactJSON.Value.readCanonical Linger.Display.Listing.depth " 1".toUTF8 with
  | error _ => rfl
  | ok v =>
    obtain ⟨read, rendered⟩ := (ExactJSON.readCanonical_ok _ _ _).mp canonical
    rw [read_spaced_one] at read
    cases read
    rw [render_one] at rendered
    exact absurd rendered (by decide)

open ExactJSON Linger.Display in
/-- The canonical text of the integer 1 is canonical: a strict reader reads it. -/
theorem readCanonical_one :
    (Value.readCanonical Listing.depth (Value.render (.integer 1)).toUTF8).isOk = true := by
  obtain ⟨holds, deep⟩ := (ExactJSON.read_text _ _ _).mp read_spaced_one
  rw [(ExactJSON.readCanonical_ok _ _ _).mpr ⟨ExactJSON.read_render holds.valid deep, rfl⟩]
  rfl

/-- A connection starts before its handshake. -/
theorem init_phase : State.init.phase = .fresh := rfl

/-- No result is `initialize`'s: a result begins with its answer, `initialize`'s with its
capabilities. -/
theorem result_ne_welcome (found : Api.Found) (shows : Shows) (version linger : String)
    (build : Nat) : result found shows ≠ welcome version linger build := by
  rw [result_eq]
  simp [Result.json, welcome, Welcome.json]

/-- The welcome of one version is no other version's. -/
theorem welcome_version {version version' linger linger' : String} {build build' : Nat}
    (same : (Welcome.of version linger build).json = welcome version' linger' build') :
    version = version' := by
  simp [welcome, Welcome.json, Welcome.of] at same
  exact same.1

/-! ## The client -/

/-- A name `cleanName` takes is a `ClientName`, and back. -/
theorem cleanName_iff (name : String) : cleanName name = true ↔ ClientName name := by
  simp only [cleanName, ClientName, Linger.Display.Printable, clientNameBytes]
  simp
  intro _
  constructor <;> intro each c hc <;> have := each c hc <;> omega

/-- `leanvim` is a name a client may give. -/
theorem clientName_leanvim : ClientName "leanvim" := (cleanName_iff _).mp (by decide)

end Linger.App.Serve
