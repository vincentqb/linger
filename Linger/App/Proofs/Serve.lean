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

/-! # A connection: JSON-RPC's answers, its requests command lines, its handshake first

A line is answered as ExactJSON's JSON-RPC answers it (`respondIn`), each call `Method.reader` reads
of it answered with linger's answer: an error of its own, a result at once, or the result of the
request it performs, once that request answered. A method's request is the request of its command
line, of the method's operation, and its result is the answer that command line exits with. Until
the client says `initialized` a connection writes nothing but errors and `initialize`'s result,
which carries the version the client asked for, and performs nothing; it answers or performs every
request it hears. Its notifications go to the subscriptions open, which their requests open and
`sessions/unsubscribe` closes. A listing's records replace the latest it holds and send nothing;
each time the writer is free it sends what differs from what it last told the subscriber, which
brings the subscriber's view to the latest records. A log keeps the last entries, at most its cap,
and counts the rest. -/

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

/-! ## Watches held -/

/-- A watch set or dropped, or one more asked for, leaves the rest of a connection as it was. -/
theorem setWatch_eq (s : State) (id : Id) (w : Watch Session.Wire.Decoder) :
    ∃ ws, s.setWatch id w = { s with watches := ws } := ⟨_, rfl⟩

/-- A watch dropped, with its turn, leaves the rest of a connection as it was. -/
theorem dropWatch_eq (s : State) (id : Id) :
    ∃ ws qs,
      s.dropWatch id =
        { s with
          watches := ws, queue := qs } := ⟨_, _, rfl⟩

/-- Looking up a key among pairs, one of which is set to a value under its key. -/
theorem lookup_set {β : Type} (id : Id) (w : β) :
    ∀ (pairs : List (Id × β)) (key : Id),
      (pairs.map fun entry => if entry.1 = id then (id, w) else entry).lookup key =
        if key = id then (pairs.lookup key).map fun _ => w else pairs.lookup key
  | [], key => by simp [List.lookup]
  | (k, v) :: rest, key => by
    have ih := lookup_set id w rest key
    simp only [List.map_cons]
    by_cases asked : key = k
    · subst asked
      by_cases here : key = id
      · subst here
        simp [List.lookup_cons_self]
      · simp [List.lookup_cons_self, here]
    · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
      by_cases here : k = id
      · subst here
        have : (key == k) = false := other
        simp only [↓reduceIte, List.lookup_cons, this]
        exact ih
      · simp only [here, ↓reduceIte, List.lookup_cons, other]
        exact ih

/-- Looking up a key among pairs less those under one key. -/
theorem lookup_drop {β : Type} (id : Id) :
    ∀ (pairs : List (Id × β)) (key : Id),
      (pairs.filter fun entry => entry.1 != id).lookup key =
        if key = id then none else pairs.lookup key
  | [], key => by simp [List.lookup]
  | (k, v) :: rest, key => by
    have ih := lookup_drop id rest key
    simp only [List.filter_cons]
    by_cases here : k = id
    · subst here
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases asked : key = k
      · simp [asked]
      · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
        simp [asked, List.lookup_cons, other]
    · have keep : (k != id) = true := by simpa using here
      simp only [keep, ↓reduceIte]
      by_cases asked : key = k
      · subst asked
        simp [List.lookup_cons_self, here]
      · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
        simp only [List.lookup_cons, other]
        exact ih

/-- What a connection holds for a watch once one is set: the watch, where it held one, and for
every other id what it held. -/
theorem setWatch_watching (s : State) (id : Id) (w : Watch Session.Wire.Decoder) (key : Id) :
    (s.setWatch id w).watching key =
      if key = id then (s.watching key).map fun _ => w else s.watching key :=
  lookup_set id w s.watches key

/-- What a connection holds once a watch is dropped: none for it, and for every other id what it
held. -/
theorem dropWatch_watching (s : State) (id : Id) (key : Id) :
    (s.dropWatch id).watching key = if key = id then none else s.watching key :=
  lookup_drop id s.watches key

/-- What a connection holds once a turn is queued: what it held. -/
@[simp]
theorem queueTurn_watching (s : State) (t : Turn) (key : Id) :
    (s.queueTurn t).watching key = s.watching key := rfl

/-- What a connection holds once a turn is taken: what it held. -/
@[simp]
theorem dropTurn_watching (s : State) (t : Turn) (key : Id) :
    (s.dropTurn t).watching key = s.watching key := rfl

/-- Looking up a key among pairs, one more appended. -/
theorem lookup_append_one {β : Type} (id : Id) (w : β) :
    ∀ (pairs : List (Id × β)) (key : Id),
      (pairs ++ [(id, w)]).lookup key = (pairs.lookup key).or (if key = id then some w else none)
  | [], key => by
    by_cases asked : key = id
    · subst asked
      simp [List.lookup_cons_self]
    · have other : (key == id) = false := beq_eq_false_iff_ne.mpr asked
      simp [List.lookup_cons, other, asked, List.lookup]
  | (k, v) :: rest, key => by
    have ih := lookup_append_one id w rest key
    by_cases asked : key = k
    · subst asked
      simp [List.lookup_cons_self]
    · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
      simp only [List.cons_append, List.lookup_cons, other]
      exact ih

/-- A watch's look sets the watch it finds and queues its turn, and nothing else. -/
theorem watched_eq (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    ∃ ws qs,
      (watched s id screen left).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold watched
  split
  all_goals exact ⟨_, _, rfl⟩

/-- A free writer's update of a watch sets the watch it finds and takes its turn, and nothing
else. -/
theorem flushed_eq (s : State) (id : Id) :
    ∃ ws qs,
      (flushed s id).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold flushed
  split
  all_goals
    first
    | exact ⟨_, _, rfl⟩
    | (split <;> exact ⟨_, _, rfl⟩)

/-- A watch's end drops the watch it finds, with its turn, and nothing else. -/
theorem unwatched_eq (s : State) (id : Id) (found : Api.Found) (said : Log String) :
    ∃ ws qs,
      (unwatched s id found said).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold unwatched
  split
  all_goals
    first
    | exact dropWatch_eq _ _
    | exact ⟨s.watches, s.queue, rfl⟩

/-- A watch's look holds a watch under an id exactly where the connection held one. -/
theorem watched_watching (s : State) (id : Id) (screen : Screen) (left : Log Line) (key : Id) :
    ((watched s id screen left).1.watching key).isSome = (s.watching key).isSome := by
  unfold watched
  split
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rfl

/-- A free writer's update holds a watch under an id exactly where the connection held one. -/
theorem flushed_watching (s : State) (id : Id) (key : Id) :
    ((flushed s id).1.watching key).isSome = (s.watching key).isSome := by
  unfold flushed
  split
  · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · split
    · rfl
    · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · rfl

/-- A watch's end holds a watch under an id only where the connection held one. -/
theorem unwatched_watching (s : State) (id : Id) (found : Api.Found) (said : Log String) (key : Id)
    (held : ((unwatched s id found said).1.watching key).isSome) : (s.watching key).isSome := by
  unfold unwatched at held
  split at held
  all_goals
    first
    | exact held
    | ( rw [dropWatch_watching] at held
        split at held
        · simp at held
        · exact held)

/-- A read of an attach's connection sets the attach and queues its turn, or drops it with its
turn, and nothing else. -/
theorem streamed_eq (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    ∃ ws qs,
      (streamed s id readOnly link dec pending bytes said).1 =
        { s with
          watches := ws, queue := qs } := by
  simp only [streamed]
  split
  · exact dropWatch_eq _ _
  · split
    · exact dropWatch_eq _ _
    · exact ⟨_, _, rfl⟩

/-- A read of an attach's connection, as a connection takes it, sets the attach and queues its
turn, or drops it with its turn, and nothing else. -/
theorem readAttach_eq (s : State) (id : Id) (bytes : List UInt8) (said : Log String) :
    ∃ ws qs,
      (readAttach s id bytes said).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold readAttach
  split
  · exact streamed_eq _ _ _ _ _ _ _ _
  · exact streamed_eq _ _ _ _ _ _ _ _
  · exact ⟨_, s.queue, rfl⟩
  · split
    · exact ⟨_, s.queue, rfl⟩
    · exact ⟨_, s.queue, rfl⟩
  · exact ⟨s.watches, s.queue, rfl⟩

/-- A read of an attach's connection holds a watch under an id only where the connection held
one. -/
theorem streamed_watching (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) (key : Id)
    (held : ((streamed s id readOnly link dec pending bytes said).1.watching key).isSome) :
    (s.watching key).isSome := by
  simp only [streamed] at held
  split at held
  · rw [dropWatch_watching] at held
    split at held
    · simp at held
    · exact held
  · split at held
    · rw [dropWatch_watching] at held
      split at held
      · simp at held
      · exact held
    · rw [queueTurn_watching, setWatch_watching] at held
      split at held
      · simpa using held
      · exact held

/-- A read of an attach's connection, as a connection takes it, holds a watch under an id only
where the connection held one. -/
theorem read_watching (s : State) (id : Id) (bytes : List UInt8) (said : Log String) (key : Id)
    (held : ((readAttach s id bytes said).1.watching key).isSome) : (s.watching key).isSome := by
  unfold readAttach at held
  split at held
  · exact streamed_watching s id _ _ {} [] bytes said key held
  · exact streamed_watching s id _ _ _ _ bytes said key held
  · rw [setWatch_watching] at held
    split at held
    · simpa using held
    · exact held
  · split at held
    all_goals
      rw [setWatch_watching] at held
      split at held
      · simpa using held
      · exact held
  · exact held

/-- The sessions table's update is the one the spec states. -/
theorem changed_eq (id : Id) (records : List Record) (gone : List String) :
    changed id records gone = update id records gone := toValue_changed _

/-- A screen's update, its last too, is the one the spec states. -/
theorem Screen.changed_eq (id : Id) (u : Screen.Update) (closed : Option Result) :
    Screen.changed id u closed = Screen.update id u closed := toValue_screenChanged _

/-- A history's update, its last too, is the one the spec states. -/
theorem Log.changed_eq (id : Id) (log : Log Line) (closed : Option Result) :
    Log.changed id log closed = Log.update id log closed := toValue_historyChanged _

/-- An update's params name the subscription they update. -/
theorem update_names (id : Id) (records : List Record) (gone : List String) :
    member? "subscription" (changed id records gone) = some id.value := by
  simp [changed_eq, update, Changed.json, member?, List.lookup]

/-- A screen's update names its subscription, closed or not. -/
theorem screen_update_names (id : Id) (u : Screen.Update) (closed : Option Result) :
    member? "subscription" (Screen.changed id u closed) = some id.value := by
  simp only [Screen.changed, toValue_screenChanged, ScreenChanged.json, member?, optional]
  cases closed <;> cases u.cursor <;> simp [List.lookup]

/-- A history's update names its subscription, closed or not. -/
theorem log_update_names (id : Id) (log : Log Line) (closed : Option Result) :
    member? "subscription" (Log.changed id log closed) = some id.value := by
  simp only [Log.changed, toValue_historyChanged, HistoryChanged.json, member?, optional]
  cases closed <;> simp [List.lookup]

/-- A table's update names its subscription, closed or not. -/
theorem table_update_names (id : Id) (f : Table.Frame) (closed : Option Result) :
    member? "subscription" (Table.update id f closed) = some id.value := by
  cases closed <;>
    simp [Table.update, Table.Frame.lead, Table.Frame.head, Table.Frame.tail, member?, optional,
      List.lookup]

/-- **What a free writer sends the subscriber**: `sessions/changed`, exactly when the latest
records differ from what it last told the subscriber, with the records that differ and the keys
that went; then it has told the latest. -/
theorem step_writable (s : State) (version : String) (id : Id) (told latest : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id)
    (was : s.told = some told) (now : s.latest = some latest) :
    (step s .writable).2 =
        (if changes told latest = [] ∧ removed told latest = [] then []
        else [.notify "sessions/changed" (update id (changes told latest) (removed told latest))]) ∧
      (step s .writable).1.subscription = some id ∧
      (step s .writable).1.told = some latest ∧ (step s .writable).1.latest = some latest := by
  obtain ⟨stage, open?, toldRecords, latestRecords, watches⟩ := s
  simp only [State.phase, State.subscription, State.told, State.latest] at ready subscribed was now
  subst ready subscribed was now
  exact
    ⟨by
      simp only [step, changed_eq]; rfl, rfl, rfl, rfl⟩

/-- **The subscription's own listing is the table its subscriber first holds.** -/
theorem step_opened (s : State) (version : String) (id : Id) (records : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id) :
    (step s (.opened id records)).2 = [] ∧
      (step s (.opened id records)).1.subscription = some id ∧
      (step s (.opened id records)).1.told = some records ∧
      (step s (.opened id records)).1.latest = some records := by
  have opened :
    step s (.opened id records) =
      ({ s with
          toldRecords := some records, latestRecords := some records },
        []) := by
    simp [step, ready, subscribed]
  rw [opened]
  exact ⟨rfl, subscribed, rfl, rfl⟩

/-- **A later listing sends nothing and replaces the latest records**, keeping what the
subscriber was told. -/
theorem step_sampled (s : State) (version : String) (id : Id) (told records : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id)
    (was : s.told = some told) :
    (step s (.sampled records)).2 = [] ∧
      (step s (.sampled records)).1.subscription = some id ∧
      (step s (.sampled records)).1.told = some told ∧
      (step s (.sampled records)).1.latest = some records := by
  obtain ⟨stage, open?, toldRecords, latestRecords, watches⟩ := s
  simp only [State.phase, State.subscription, State.told] at ready subscribed was
  subst ready subscribed was
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## A watch's table and log -/

/-- **A screen's first look answers its request with the screen**, which its subscriber then
holds. -/
theorem watched_screen_opens (s : State) (version : String) (id : Id) (screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked false)) :
    (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
      (step s (.watched id screen left)).1.watching id = some (.screen screen screen) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, asked, setWatch_watching]

/-- **A screen's later look sends nothing and replaces its latest screen**, keeping what its
subscriber was told. -/
theorem watched_screen (s : State) (version : String) (id : Id) (told latest screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.screen told latest)) :
    (step s (.watched id screen left)).2 = [] ∧
      (step s (.watched id screen left)).1.watching id = some (.screen told screen) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, holds, setWatch_watching]

/-- **What a free writer sends a screen's subscriber**: its changes, exactly when the latest look
differs from what the subscriber was told; then it has told the latest. -/
theorem flush_screen (s : State) (version : String) (id : Id) (told latest : Screen)
    (ready : s.phase = .ready version) (holds : s.watching id = some (.screen told latest)) :
    (step s (.flush id)).2 =
        (if told = latest then []
        else [.notify "session/screen/changed" (Screen.update id (Screen.changes told latest))]) ∧
      (step s (.flush id)).1.watching id = some (.screen latest latest) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching, Screen.changed_eq]

/-- **A history's first look answers its request**, and keeps the lines that left since. -/
theorem watched_history_opens (s : State) (version : String) (id : Id) (screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked true)) :
    (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
      (step s (.watched id screen left)).1.watching id =
        some (.history (Log.append historyCap {} left)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, asked, setWatch_watching]

/-- **A history's later look sends nothing and adds the lines that left to its log.** -/
theorem watched_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (screen : Screen) (left : Log Line) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.history pending)) :
    (step s (.watched id screen left)).2 = [] ∧
      (step s (.watched id screen left)).1.watching id =
        some (.history (Log.append historyCap pending left)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, holds, setWatch_watching]

/-- **What a free writer sends a history's subscriber**: its log since the last update, when it
holds a line or a drop; then it holds none. -/
theorem flush_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (ready : s.phase = .ready version) (holds : s.watching id = some (.history pending)) :
    (step s (.flush id)).2 =
        (if pending.tail = [] ∧ pending.dropped = 0 then []
        else [.notify "session/history/changed" (Log.update id pending)]) ∧
      (step s (.flush id)).1.watching id = some (.history {}) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching, Log.changed_eq]

/-- The first record under a key that a filter keeps, of records no two of which share a key:
the first under it, if the filter keeps it. -/
theorem find_filter_keyed (keep : Record → Bool) (key : String) :
    ∀ (records : List Record),
      (records.map Record.key).Nodup →
        (records.filter keep).find? (·.key == key) = (records.find? (·.key == key)).filter keep
  | [], _ => rfl
  | record :: rest, keyed => by
    simp only [List.map_cons, List.nodup_cons] at keyed
    obtain ⟨fresh, keyed⟩ := keyed
    have ih := find_filter_keyed keep key rest keyed
    by_cases here : record.key = key
    · have later : rest.find? (·.key == key) = none := by
        rw [List.find?_eq_none]
        intro other member same
        apply fresh
        exact
          List.mem_map.mpr
            ⟨other, member, by
              simp at same; rw [same, here]⟩
      rw [later] at ih
      by_cases kept : keep record = true
      · simp [kept, here, Option.filter]
      · simp [kept, here, ih, Option.filter]
    · by_cases kept : keep record = true
      · simp [kept, here, ih]
      · simp [kept, here, ih]

/-- **An update brings a view to the latest records**: applying the records that differ from
`told` and the keys that went gives, under every key, the latest record, read without the clock,
when no two latest records share a key. -/
theorem View.converges (told latest : List Record) (keyed : (latest.map Record.key).Nodup)
    (key : String) :
    (View.apply (View.of told) (changes told latest) (removed told latest) key).map Record.reading =
      (View.of latest key).map Record.reading := by
  unfold View.apply View.of changes
  rw [find_filter_keyed _ key latest keyed]
  split
  · rename_i gone
    have none : latest.find? (·.key == key) = none := by
      simp only [removed, List.contains_iff_mem, List.mem_filter, Bool.not_eq_true',
        List.any_eq_false] at gone
      rw [List.find?_eq_none]
      intro record member same
      exact absurd same (by simpa using gone.2 record member)
    rw [none]
  · rename_i gone
    cases found : latest.find? (·.key == key) with
    | none =>
      have untold : told.find? (·.key == key) = none := by
        rw [List.find?_eq_none]
        intro record member same
        apply gone
        simp only [removed, List.contains_iff_mem, List.mem_filter, List.mem_map, Bool.not_eq_true',
          List.any_eq_false]
        refine ⟨⟨record, member, by simpa using same⟩, fun other inLatest hit => ?_⟩
        rw [List.find?_eq_none] at found
        exact found other inLatest hit
      simp [untold]
    | some
      latestRecord =>
      have sameKey : latestRecord.key = key := by simpa using List.find?_some found
      by_cases differs :
        ((told.find? (·.key == latestRecord.key)).map Record.reading != some latestRecord.reading) =
          true
      · simp [Option.filter, differs]
      · simp only [Option.filter, differs, Bool.false_eq_true, ↓reduceIte, Option.none_or]
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at differs
        rw [sameKey] at differs
        rw [differs]
        rfl

/-- Pushing onto a log within its cap: its tail with the entry, less the first when it held as
many as its cap already, which it counts. -/
theorem Log.push_fits {α : Type} (cap : Nat) (log : Log α) (entry : α)
    (fits : log.tail.length ≤ cap) :
    (Log.push cap log entry).tail = (log.tail ++ [entry]).drop (log.tail.length + 1 - cap) ∧
      (Log.push cap log entry).dropped = log.dropped + (log.tail.length + 1 - cap) := by
  unfold Log.push
  split
  · rename_i room
    simp only [List.length_append, List.length_singleton] at room
    simp [Nat.sub_eq_zero_of_le room]
  · rename_i full
    simp only [List.length_append, List.length_singleton] at full
    have one : log.tail.length + 1 - cap = 1 := by omega
    simp [one]

/-- **A log keeps the last entries, at most its cap, and counts the ones before them.** -/
theorem Log.fold_push {α : Type} (cap : Nat) :
    ∀ (entries : List α) (log : Log α),
      log.tail.length ≤ cap →
        (entries.foldl (Log.push cap) log).tail =
            (log.tail ++ entries).drop ((log.tail ++ entries).length - cap) ∧
          (entries.foldl (Log.push cap) log).dropped =
            log.dropped + ((log.tail ++ entries).length - cap)
  | [], log, fits => by simp [Nat.sub_eq_zero_of_le fits]
  | entry :: rest, log, fits => by
    obtain ⟨tail, dropped⟩ := Log.push_fits cap log entry fits
    have fits' : (Log.push cap log entry).tail.length ≤ cap := by
      rw [tail, List.length_drop, List.length_append, List.length_singleton]
      omega
    obtain ⟨ih₁, ih₂⟩ := Log.fold_push cap rest (Log.push cap log entry) fits'
    have pushed :
      (Log.push cap log entry).tail ++ rest =
        (log.tail ++ entry :: rest).drop (log.tail.length + 1 - cap) := by
      rw [tail, show log.tail ++ entry :: rest = (log.tail ++ [entry]) ++ rest by simp,
        List.drop_append_of_le_length (l₁ := log.tail ++ [entry])
          (by
            rw [List.length_append, List.length_singleton]; omega)]
    have size :
      ((Log.push cap log entry).tail ++ rest).length =
        log.tail.length + 1 + rest.length - (log.tail.length + 1 - cap) := by
      rw [pushed, List.length_drop, List.length_append, List.length_cons]
      omega
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rw [ih₁, pushed, List.drop_drop, ← pushed, size, List.length_append, List.length_cons]
      congr 1
      omega
    · rw [ih₂, dropped, size, List.length_append, List.length_cons]
      omega

/-! ## A call handled -/

/-- Whether a connection at `s` relays messages to what `id` names: an attach or a table open there
and writable. -/
def Relays (s : State) (id : Id) : Prop :=
  (∃ dec pending link, s.watching id = some (.stream false dec pending link)) ∨
    ∃ version told latest pending dec link,
      s.watching id = some (.table false version told latest pending dec link)

/-- A watch that converses writable is one the connection relays to. -/
theorem Relays.of {s : State} {id : Id} {w : Watch Session.Wire.Decoder}
    (held : s.watching id = some w) (writable : w.converses = some false) : Relays s id := by
  cases w <;> simp only [Watch.converses, reduceCtorEq, Option.some.injEq] at writable
  · subst writable
    exact .inl ⟨_, _, _, held⟩
  · subst writable
    exact .inr ⟨_, _, _, _, _, _, held⟩

/-- What an effect of a line's call may be, from a connection at `s`, the line holding the call as
`ctx` says: a request performed as its client, a subscription's only for the request the line
holds alone, the answer to a subscription's request, messages relayed to an attach or a table
the connection holds open and writable, or forwarded to its host, which await an answer only for
the control the line holds alone, or the answer of a control that its daemon did not confirm or
its host did not answer; never a response or a notification. -/
def Quiet (ctx : Option (Option Id)) (s : State) : Effect → Prop
  | .perform (.call _) _ _ _ client => client = s.client
  | .perform (.stream id) _ _ _ client => client = s.client ∧ ctx = some (some id)
  | .answer _ _ => True
  | .relay id asker _ => Relays s id ∧ ctx = some asker
  | .forward id asker _ => Relays s id ∧ ctx = some asker
  | .reply _ _ => True
  | .respond _ | .notify _ _ => False

/-- The answers of the controls a link awaits, settled, are quiet. -/
theorem Quiet.settle {ctx : Option (Option Id)} {s : State} (link : Link) :
    ∀ e ∈ link.settle, Quiet ctx s e := by
  intro e held
  cases link <;> simp only [Link.settle, Far.lost, List.mem_map] at held <;>
    obtain ⟨_, -, rfl⟩ := held <;>
    trivial

/-- The answers of the controls a watch's link awaits, when it has one, settled, are quiet. -/
theorem Quiet.linked {ctx : Option (Option Id)} {s : State} (w : Watch Session.Wire.Decoder) :
    ∀ e ∈ (w.link?.map Link.settle).getD [], Quiet ctx s e := by
  cases w.link? with
  | none =>
    intro e held; cases held
  | some link => exact Quiet.settle link

/-- Whether a line's calls are answered later than the line: by a subscription's request performed,
or by the daemon a control was relayed to or the host it was forwarded to. -/
def Later (effects : List Effect) : Prop :=
  (∃ id method request input client,
      Effect.perform (.stream id) method request input client ∈ effects) ∨
    ∃ key asker messages,
      Effect.relay key (some asker) messages ∈ effects ∨
        Effect.forward key (some asker) messages ∈ effects

theorem Later.left {a : List Effect} (b : List Effect) (h : Later a) : Later (a ++ b) := by
  rcases h with ⟨id, method, request, input, client, held⟩ | ⟨key, asker, messages, held | held⟩
  · exact .inl ⟨id, method, request, input, client, List.mem_append_left _ held⟩
  · exact .inr ⟨key, asker, messages, .inl (List.mem_append_left _ held)⟩
  · exact .inr ⟨key, asker, messages, .inr (List.mem_append_left _ held)⟩

theorem Later.right (a : List Effect) {b : List Effect} (h : Later b) : Later (a ++ b) := by
  rcases h with ⟨id, method, request, input, client, held⟩ | ⟨key, asker, messages, held | held⟩
  · exact .inl ⟨id, method, request, input, client, List.mem_append_right _ held⟩
  · exact .inr ⟨key, asker, messages, .inl (List.mem_append_right _ held)⟩
  · exact .inr ⟨key, asker, messages, .inr (List.mem_append_right _ held)⟩

/-- A watch that takes another link converses as it did. -/
theorem withLink_converses (w : Watch Session.Wire.Decoder) (link : Link) :
    (w.withLink link).converses = w.converses := by cases w <;> rfl

/-- A connection relays to what it relayed to before a watch it holds takes another link. -/
theorem Relays.withLink {s : State} {key k : Id} {w : Watch Session.Wire.Decoder} {link : Link}
    (held : s.watching key = some w) (h : Relays (s.setWatch key (w.withLink link)) k) :
    Relays s k := by
  by_cases same : k = key
  · subst same
    have converses : (w.withLink link).converses = some false := by
      rcases h with ⟨d, p, g, h⟩ | ⟨v, t, l, p, d, g, h⟩ <;>
        · rw [setWatch_watching, ite_eq_left rfl, held] at h
          simp only [Option.map_some, Option.some.injEq] at h
          rw [h]
          rfl
    rw [withLink_converses] at converses
    exact Relays.of held converses
  · unfold Relays at h ⊢
    rw [setWatch_watching, ite_eq_right same] at h
    exact h

/-- A connection relays to what it relayed to before a watch is dropped. -/
theorem Relays.drop {s : State} {id key : Id} (h : Relays (s.dropWatch id) key) : Relays s key := by
  unfold Relays at h ⊢
  rw [dropWatch_watching] at h
  by_cases hk : key = id
  · simp [hk] at h
  · simpa [hk] using h

/-- A connection relays to what it relayed to before a watch is asked for. -/
theorem Relays.asked {s : State} {id key : Id} {method : String} {readOnly : Bool}
    {host : Option String}
    (h : Relays { s with watches := s.watches ++ [(id, Watch.asking method readOnly host)] } key) :
    Relays s key := by
  unfold Relays State.watching at h ⊢
  rw [lookup_append_one] at h
  cases held : s.watches.lookup key with
  | some w =>
    rw [held] at h
    simpa using h
  | none =>
    rw [held] at h
    exfalso
    by_cases hk : key = id
    · simp only [hk, ↓reduceIte, Option.none_or] at h
      unfold Watch.asking at h
      split at h
      · simp at h
      · split at h <;> simp at h
    · simp [hk] at h

/-- Whether the call `m` opens what `id` names, from a connection at `s`, the line holding it as
`ctx` says: the line holds it alone, as a request with that id, the connection is ready, and the
call is a command line's request of one of `methods`. -/
def Opens (ctx : Option (Option Id)) (s : State) (m : Method) (id : Id) (methods : List String) :
    Prop :=
  ctx = some (some id) ∧
    (∃ version, s.stage = .ready version) ∧ ∃ call, m.call? = some call ∧ call.method ∈ methods

/-- A turn is among the turns `ts` with `u` queued (`enqueue`) when it was among them or is `u`. -/
theorem mem_enqueue {ts : List Turn} {t u : Turn} : t ∈ enqueue ts u ↔ t ∈ ts ∨ t = u := by
  unfold enqueue
  split
  · rename_i already
    exact ⟨.inl, fun h => h.elim id fun same => same ▸ already⟩
  · simp

/-- Distinct turns stay distinct with one more queued (`enqueue`). -/
theorem nodup_enqueue {ts : List Turn} (nodup : ts.Nodup) (u : Turn) : (enqueue ts u).Nodup := by
  unfold enqueue
  split
  · exact nodup
  · rename_i fresh
    refine List.nodup_append.mpr ⟨nodup, by simp, fun a held b other same => ?_⟩
    rw [List.mem_singleton] at other
    subst other
    subst same
    exact fresh held

/-- The turns `ts` with `u` queued (`enqueue`) are `ts`, or `ts` followed by `u`, which they did not
hold. -/
theorem enqueue_cases (ts : List Turn) (u : Turn) :
    enqueue ts u = ts ∨ u ∉ ts ∧ enqueue ts u = ts ++ [u] := by
  unfold enqueue
  split
  · exact .inl rfl
  · rename_i fresh
    exact .inr ⟨fresh, rfl⟩

/-- A turn is among the turns `ts` less `u` when it was among them and is not `u`. -/
theorem mem_dropped {ts : List Turn} {t u : Turn} : t ∈ ts.filter (· != u) ↔ t ∈ ts ∧ t ≠ u := by
  simp [List.mem_filter]

/-- Nothing passed after nothing is nothing. -/
@[simp]
theorem Table.Passed.join_empty : Table.Passed.join {} {} = {} := rfl

/-- What waits of nothing once a frame carried it is nothing. -/
@[simp]
theorem Table.Passed.flushed_empty : Table.Passed.flushed {} = {} := rfl

/-- **Whether a watch owes its subscriber an update**, which its flush sends (`flushed`): a screen
whose latest look is not what its subscriber was told, a history with lines or drops, an attach with
bytes waiting, or a table whose latest grid is not the one its subscriber holds or to which
something passed. -/
def Watch.Owes : Watch Session.Wire.Decoder → Prop
  | .screen told latest => told ≠ latest
  | .history pending => ¬(pending.tail = [] ∧ pending.dropped = 0)
  | .stream _ _ pending _ => pending ≠ []
  | .table _ _ told latest pending _ _ => ¬(told = some latest ∧ pending.isEmpty = true)
  | _ => False

/-- A watch with another link owes what it owed. -/
theorem Watch.owes_withLink (w : Watch Session.Wire.Decoder) (link : Link) :
    (w.withLink link).Owes ↔ w.Owes := by cases w <;> exact Iff.rfl

/-- A watch with another link is open when it was. -/
theorem Watch.open_withLink (w : Watch Session.Wire.Decoder) (link : Link) :
    (w.withLink link).Open ↔ w.Open := by cases w <;> exact Iff.rfl

/-- **A connection's turns are kept**: distinct; the sessions table's only of a ready connection's
open subscription that told records and holds the latest; a watch's only of a ready connection's
open watch; every watch that owes its subscriber an update has its turn; and the sessions table has
its turn when the latest records are not those its subscriber was told. -/
structure Queue (s : State) : Prop where
  /-- The turns are distinct. -/
  nodup : s.queue.Nodup
  /-- The sessions table's turn is of a ready connection's open subscription that told records and
  holds the latest. -/
  table :
    Turn.table ∈ s.queue →
      (∃ v, s.stage = .ready v) ∧ s.open?.isSome ∧ s.toldRecords.isSome ∧ s.latestRecords.isSome
  /-- A watch's turn is of a ready connection's open watch. -/
  watch :
    ∀ id, Turn.watch id ∈ s.queue → (∃ v, s.stage = .ready v) ∧ ∃ w, s.watching id = some w ∧ w.Open
  /-- Every watch that owes its subscriber an update has its turn. -/
  owed : ∀ id w, s.watching id = some w → w.Owes → Turn.watch id ∈ s.queue
  /-- The sessions table has its turn when the latest records are not those told. -/
  told :
    ∀ id was now,
      s.open? = some id →
        s.toldRecords = some was → s.latestRecords = some now → was ≠ now → Turn.table ∈ s.queue

/-- A connection before any message keeps its turns: it holds none. -/
theorem Queue.init : Queue State.init where
  nodup := List.nodup_nil
  table := fun h => by cases h
  watch := fun _ h => by cases h
  owed := fun _ _ h => by cases h
  told := fun _ _ _ h => by cases h

/-- Turns kept are kept by a connection whose turns, watches and sessions table are those of `s`,
where a ready connection stays ready. -/
theorem Queue.of {s s' : State} (q : Queue s) (watches : s'.watches = s.watches)
    (queue : s'.queue = s.queue) (ready : ∀ v, s.stage = .ready v → s'.stage = .ready v)
    (opened : s'.open? = s.open?) (told : s'.toldRecords = s.toldRecords)
    (latest : s'.latestRecords = s.latestRecords) : Queue s' := by
  have watching : ∀ id, s'.watching id = s.watching id := fun id => by
    change s'.watches.lookup id = s.watches.lookup id
    rw [watches]
  refine
    ⟨by
      rw [queue]; exact q.nodup, fun h => ?_, fun id h => ?_, fun id w h o => ?_,
      fun id was now a b c d => ?_⟩
  · rw [queue] at h
    obtain ⟨⟨v, hv⟩, rest⟩ := q.table h
    rw [opened, told, latest]
    exact ⟨⟨v, ready v hv⟩, rest⟩
  · rw [queue] at h
    obtain ⟨⟨v, hv⟩, rest⟩ := q.watch id h
    rw [watching]
    exact ⟨⟨v, ready v hv⟩, rest⟩
  · rw [watching] at h
    rw [queue]
    exact q.owed id w h o
  · rw [opened] at a
    rw [told] at b
    rw [latest] at c
    rw [queue]
    exact q.told id was now a b c d

/-- Turns kept are kept by a watch dropped, with its turn. -/
theorem Queue.dropWatch {s : State} (q : Queue s) (key : Id) : Queue (s.dropWatch key) := by
  refine
    ⟨List.filter_sublist.nodup q.nodup, fun h => q.table (mem_dropped.mp h).1, fun id h => ?_,
      fun id w h o => ?_, fun id was now a b c d => ?_⟩
  · obtain ⟨mem, other⟩ := mem_dropped.mp h
    have ne : id ≠ key := fun same => other (by rw [same])
    obtain ⟨ready, w, held, opened⟩ := q.watch id mem
    refine ⟨ready, w, ?_, opened⟩
    rw [dropWatch_watching, ite_eq_right ne]
    exact held
  · rw [dropWatch_watching] at h
    split at h
    · cases h
    · rename_i ne
      exact mem_dropped.mpr ⟨q.owed id w h o, fun same => ne (Turn.watch.inj same)⟩
  · exact mem_dropped.mpr ⟨q.told id was now a b c d, by simp⟩

/-- Turns kept are kept by the sessions table closed, with its turn. -/
theorem Queue.closed {s : State} (q : Queue s) :
    Queue
      { s with
        open? := none, toldRecords := none, latestRecords := none,
        queue := s.queue.filter (· != .table) } := by
  refine
    ⟨List.filter_sublist.nodup q.nodup, fun h => absurd rfl (mem_dropped.mp h).2, fun id h =>
      q.watch id (mem_dropped.mp h).1, fun id w h o => mem_dropped.mpr ⟨q.owed id w h o, by simp⟩,
      fun _ _ _ a => by cases a⟩

/-- Turns kept are kept by the sessions table opened, which told nothing and has no turn yet. -/
theorem Queue.subscribed {s : State} (q : Queue s) (id : Id) :
    Queue
      { s with
        open? := some id, toldRecords := none, latestRecords := none,
        queue := s.queue.filter (· != .table), listing := s.listing ++ [id] } := by
  refine
    ⟨List.filter_sublist.nodup q.nodup, fun h => absurd rfl (mem_dropped.mp h).2, fun key h =>
      q.watch key (mem_dropped.mp h).1, fun key w h o =>
      mem_dropped.mpr ⟨q.owed key w h o, by simp⟩, fun _ _ _ _ b => by cases b⟩

/-- Turns kept are kept by a watch asked for, which owes nothing yet. -/
theorem Queue.asked {s : State} (q : Queue s) {key : Id} {w : Watch Session.Wire.Decoder}
    (owes : ¬w.Owes) : Queue { s with watches := s.watches ++ [(key, w)] } := by
  have watching :
    ∀ id,
      State.watching { s with watches := s.watches ++ [(key, w)] } id =
        (s.watching id).or (if id = key then some w else none) :=
    fun id => lookup_append_one key w s.watches id
  refine ⟨q.nodup, q.table, fun id h => ?_, fun id w' h o => ?_, q.told⟩
  · obtain ⟨ready, w', held, opened⟩ := q.watch id h
    refine ⟨ready, w', ?_, opened⟩
    rw [watching, held]
    rfl
  · rw [watching] at h
    cases held : s.watching id with
    | some w'' =>
      rw [held] at h
      cases h
      exact q.owed id _ held o
    | none =>
      rw [held] at h
      split at h
      · cases h
        exact absurd o owes
      · cases h

/-- Turns kept are kept by a watch the connection holds set to one that owes only what it owed and
is open where it was. -/
theorem Queue.set {s : State} (q : Queue s) {key : Id} {w w' : Watch Session.Wire.Decoder}
    (held : s.watching key = some w) (owes : w'.Owes → w.Owes) (opened : w.Open → w'.Open) :
    Queue (s.setWatch key w') := by
  refine ⟨q.nodup, q.table, fun id h => ?_, fun id w'' h o => ?_, q.told⟩
  · obtain ⟨ready, w₀, at_, open₀⟩ := q.watch id h
    refine ⟨ready, ?_⟩
    rw [setWatch_watching]
    split
    · rename_i same
      subst same
      rw [held] at at_ ⊢
      cases at_
      exact ⟨w', rfl, opened open₀⟩
    · exact ⟨w₀, at_, open₀⟩
  · rw [setWatch_watching] at h
    split at h
    · rename_i same
      subst same
      rw [held] at h
      cases h
      exact q.owed id w held (owes o)
    · exact q.owed id w'' h o

/-- Turns kept are kept by a watch the connection holds that takes another link. -/
theorem Queue.withLink {s : State} (q : Queue s) {key : Id} {w : Watch Session.Wire.Decoder}
    (link : Link) (held : s.watching key = some w) : Queue (s.setWatch key (w.withLink link)) :=
  q.set held (Watch.owes_withLink w link).mp (Watch.open_withLink w link).mpr

/-- Turns kept are kept by a ready connection's look of a watch it holds, the watch set to an open
one, with its turn queued. -/
theorem Queue.look {s : State} (q : Queue s) {key : Id} {w w' : Watch Session.Wire.Decoder}
    (ready : ∃ v, s.stage = .ready v) (held : s.watching key = some w) (opened : w'.Open) :
    Queue ((s.setWatch key w').queueTurn (.watch key)) := by
  have set :
    ∀ id,
      ((s.setWatch key w').queueTurn (.watch key)).watching id = (s.setWatch key w').watching id :=
    fun _ => rfl
  refine
    ⟨nodup_enqueue q.nodup _, fun h => ?_, fun id h => ?_, fun id w'' h o => ?_,
      fun id was now a b c d => mem_enqueue.mpr (.inl (q.told id was now a b c d))⟩
  · rcases mem_enqueue.mp h with h | h
    · exact q.table h
    · cases h
  · rw [set, setWatch_watching]
    rcases mem_enqueue.mp h with h | h
    · obtain ⟨r, w₀, at_, open₀⟩ := q.watch id h
      refine ⟨r, ?_⟩
      split
      · rename_i same
        subst same
        rw [held]
        exact ⟨w', rfl, opened⟩
      · exact ⟨w₀, at_, open₀⟩
    · cases h
      refine ⟨ready, w', ?_, opened⟩
      rw [ite_eq_left rfl, held]
      rfl
  · rw [set, setWatch_watching] at h
    split at h
    · rename_i same
      subst same
      exact mem_enqueue.mpr (.inr rfl)
    · exact mem_enqueue.mpr (.inl (q.owed id w'' h o))

/-- Turns kept are kept by the writer's flush of a watch the connection holds, which sets it to one
that owes nothing and takes its turn. -/
theorem Queue.flush {s : State} (q : Queue s) {key : Id} {w w' : Watch Session.Wire.Decoder}
    (held : s.watching key = some w) (settled : ¬w'.Owes) :
    Queue ((s.setWatch key w').dropTurn (.watch key)) := by
  have set :
    ∀ id,
      ((s.setWatch key w').dropTurn (.watch key)).watching id = (s.setWatch key w').watching id :=
    fun _ => rfl
  refine
    ⟨List.filter_sublist.nodup q.nodup, fun h => q.table (mem_dropped.mp h).1, fun id h => ?_,
      fun id w'' h o => ?_, fun id was now a b c d =>
      mem_dropped.mpr ⟨q.told id was now a b c d, by simp⟩⟩
  · obtain ⟨mem, other⟩ := mem_dropped.mp h
    have ne : id ≠ key := fun same => other (by rw [same])
    obtain ⟨ready, w₀, at_, open₀⟩ := q.watch id mem
    refine ⟨ready, w₀, ?_, open₀⟩
    rw [set, setWatch_watching, ite_eq_right ne]
    exact at_
  · rw [set, setWatch_watching] at h
    split at h
    · rename_i same
      subst same
      rw [held] at h
      cases h
      exact absurd o settled
    · rename_i ne
      exact mem_dropped.mpr ⟨q.owed id w'' h o, fun same => ne (Turn.watch.inj same)⟩

/-- Turns kept are kept by the writer's flush of a watch that owes nothing, which takes its turn
and nothing else. -/
theorem Queue.taken {s : State} (q : Queue s) {key : Id} {w : Watch Session.Wire.Decoder}
    (held : s.watching key = some w) (settled : ¬w.Owes) : Queue (s.dropTurn (.watch key)) := by
  refine
    ⟨List.filter_sublist.nodup q.nodup, fun h => q.table (mem_dropped.mp h).1, fun id h =>
      q.watch id (mem_dropped.mp h).1, fun id w'' h o => ?_, fun id was now a b c d =>
      mem_dropped.mpr ⟨q.told id was now a b c d, by simp⟩⟩
  refine mem_dropped.mpr ⟨q.owed id w'' h o, fun same => ?_⟩
  cases same
  have at_ : s.watching key = some w'' := h
  rw [held] at at_
  cases at_
  exact settled o

/-- Turns kept are kept by a listing's records taken as the latest at a ready connection whose open
subscription told records, with the sessions table's turn queued. -/
theorem Queue.sampled {s : State} (q : Queue s) (records : List Record)
    (ready : ∃ v, s.stage = .ready v) (subscribed : s.open?.isSome) (told : s.toldRecords.isSome) :
    Queue
      { s with
        latestRecords := some records, queue := enqueue s.queue .table } := by
  refine
    ⟨nodup_enqueue q.nodup _, fun _ => ⟨ready, subscribed, told, rfl⟩, fun id h => ?_,
      fun id w h o => mem_enqueue.mpr (.inl (q.owed id w h o)), fun _ _ _ _ _ _ _ =>
      mem_enqueue.mpr (.inr rfl)⟩
  rcases mem_enqueue.mp h with h | h
  · exact q.watch id h
  · cases h

/-- Turns kept are kept by the writer's telling the latest records, with the sessions table's turn
taken. -/
theorem Queue.toldLatest {s : State} (q : Queue s) {latest : List Record}
    (at_ : s.latestRecords = some latest) :
    Queue
      { s with
        toldRecords := some latest, queue := s.queue.filter (· != .table) } := by
  refine
    ⟨List.filter_sublist.nodup q.nodup, fun h => absurd rfl (mem_dropped.mp h).2, fun id h =>
      q.watch id (mem_dropped.mp h).1, fun id w h o => mem_dropped.mpr ⟨q.owed id w h o, by simp⟩,
      fun id was now _ b c d => ?_⟩
  have b' : some latest = some was := b
  have c' : s.latestRecords = some now := c
  rw [at_] at c'
  cases b'
  cases c'
  exact absurd rfl d

/-- Turns kept are kept by the sessions table's opening, which tells its first records and holds
them as the latest. -/
theorem Queue.opened {s : State} (q : Queue s) (records : List Record) :
    Queue
      { s with
        toldRecords := some records, latestRecords := some records } := by
  refine ⟨q.nodup, fun h => ?_, q.watch, q.owed, fun id was now _ b c d => ?_⟩
  · obtain ⟨ready, subscribed, -, -⟩ := q.table h
    exact ⟨ready, subscribed, rfl, rfl⟩
  · have b' : some records = some was := b
    have c' : some records = some now := c
    cases b'
    cases c'
    exact absurd rfl d

/-- **What a line keeps of a connection's turns**, from `s` to `s'`: the turns `s'` queues are some
of those `s` queued, in their order, kept (`Queue`) when they were. -/
def Turned (s s' : State) : Prop := s'.queue.Sublist s.queue ∧ (Queue s → Queue s')

/-- A connection as it was keeps its turns. -/
theorem Turned.refl (s : State) : Turned s s := ⟨List.Sublist.refl _, id⟩

/-- A connection whose turns, watches and sessions table are those of `s`, where a ready connection
stays ready, keeps its turns. -/
theorem Turned.of {s s' : State} (watches : s'.watches = s.watches) (queue : s'.queue = s.queue)
    (ready : ∀ v, s.stage = .ready v → s'.stage = .ready v) (opened : s'.open? = s.open?)
    (told : s'.toldRecords = s.toldRecords) (latest : s'.latestRecords = s.latestRecords) :
    Turned s s' :=
  ⟨by
    rw [queue]; exact List.Sublist.refl _, fun q => q.of watches queue ready opened told latest⟩

/-- Turns kept, then kept again, are kept. -/
theorem Turned.trans {s s1 s2 : State} (first : Turned s s1) (next : Turned s1 s2) :
    Turned s s2 := ⟨next.1.trans first.1, fun q => next.2 (first.2 q)⟩

/-- A watch dropped, with its turn, keeps the connection's turns. -/
theorem Turned.drop (s : State) (key : Id) : Turned s (s.dropWatch key) :=
  ⟨List.filter_sublist, fun q => q.dropWatch key⟩

/-- The sessions table closed, with its turn, then a watch dropped, with its turn, keeps the
connection's turns. -/
theorem Turned.closed (s : State) (key : Id) :
    Turned s
      (State.dropWatch
        { s with
          open? := none, toldRecords := none, latestRecords := none,
          queue := s.queue.filter (· != .table) }
        key) := ⟨List.filter_sublist.trans List.filter_sublist, fun q => q.closed.dropWatch key⟩

/-- The sessions table opened, which told nothing and has no turn yet, keeps the connection's
turns. -/
theorem Turned.subscribed (s : State) (id : Id) :
    Turned s
      { s with
        open? := some id, toldRecords := none, latestRecords := none,
        queue := s.queue.filter (· != .table), listing := s.listing ++ [id] } :=
  ⟨List.filter_sublist, fun q => q.subscribed id⟩

/-- A watch asked for, owing nothing yet, keeps the connection's turns. -/
theorem Turned.asked {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (owes : ¬w.Owes) :
    Turned s { s with watches := s.watches ++ [(key, w)] } :=
  ⟨List.Sublist.refl _, fun q => q.asked owes⟩

/-- A watch the connection holds that takes another link keeps the connection's turns. -/
theorem Turned.withLink {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (link : Link)
    (held : s.watching key = some w) : Turned s (s.setWatch key (w.withLink link)) :=
  ⟨List.Sublist.refl _, fun q => q.withLink link held⟩

/-- **A connection keeps each table's latest grid and what passed**, from `s` to `s'`: each table
`s'` holds is one `s` held under its id, with the same latest grid and the same passed, whatever
its other fields. -/
def Tabled (s s' : State) : Prop :=
  ∀ id readOnly version told latest pending dec link,
    s'.watching id = some (.table readOnly version told latest pending dec link) →
      ∃ readOnly' version' told' dec' link',
        s.watching id = some (.table readOnly' version' told' latest pending dec' link')

/-- A connection as it was keeps its tables. -/
theorem Tabled.refl (s : State) : Tabled s s := fun _ _ _ _ _ _ _ _ held => ⟨_, _, _, _, _, held⟩

/-- Tables kept, then kept again, are kept. -/
theorem Tabled.trans {s s1 s2 : State} (first : Tabled s s1) (next : Tabled s1 s2) : Tabled s s2 :=
  fun id _ _ _ _ _ _ _ held => by
  obtain ⟨_, _, _, _, _, held⟩ := next id _ _ _ _ _ _ _ held
  exact first id _ _ _ _ _ _ _ held

/-- A connection whose watches are those of `s` keeps its tables. -/
theorem Tabled.of {s s' : State} (watches : s'.watches = s.watches) : Tabled s s' :=
  fun id _ _ _ _ _ _ _ held =>
  ⟨_, _, _, _, _, by
    change s.watches.lookup id = _
    rw [← watches]
    exact held⟩

/-- A watch dropped from a connection whose watches are those of `s` keeps its tables. -/
theorem Tabled.drop {s s' : State} (watches : s'.watches = s.watches) (key : Id) :
    Tabled s (s'.dropWatch key) := fun id _ _ _ _ _ _ _ held => by
  rw [dropWatch_watching] at held
  split at held
  · cases held
  · exact Tabled.of watches id _ _ _ _ _ _ _ held

/-- A watch asked for, with no link, keeps the connection's tables. -/
theorem Tabled.asked {s : State} {key : Id} {w : Watch Session.Wire.Decoder}
    (unlinked : w.link? = none) : Tabled s { s with watches := s.watches ++ [(key, w)] } :=
  fun id _ _ _ _ _ _ _ held => by
  change (s.watches ++ [(key, w)]).lookup id = _ at held
  rw [lookup_append_one] at held
  cases was : s.watches.lookup id with
  | some w' =>
    rw [was, Option.some_or] at held
    exact
      ⟨_, _, _, _, _, by
        rw [← held]; exact was⟩
  | none =>
    rw [was, Option.none_or] at held
    split at held
    · cases held
      cases unlinked
    · cases held

/-- A watch the connection holds that takes another link keeps the connection's tables. -/
theorem Tabled.withLink {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (link : Link)
    (held : s.watching key = some w) : Tabled s (s.setWatch key (w.withLink link)) :=
  fun id _ _ _ _ _ _ _ after => by
  rw [setWatch_watching] at after
  split at after
  · rename_i same
    subst same
    rw [held] at after
    cases w with
    | table =>
      simp only [Option.map_some, Watch.withLink, Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, rfl, rfl, -, -⟩ := after
      exact ⟨_, _, _, _, _, held⟩
    | _ => simp [Watch.withLink] at after
  · exact ⟨_, _, _, _, _, after⟩

/-- **No two watches a connection holds share an id, and it holds at most `maxWatches`**: the ids of
its watches, in order, are distinct, so that it holds as many watches as ids it holds one under
(`Keyed.counts`), and they are at most `maxWatches`. -/
def Keyed (s : State) : Prop := (s.watches.map Prod.fst).Nodup ∧ s.watches.length ≤ maxWatches

/-- A watch dropped from a connection whose watches are those of `s` leaves no two under one id,
when `s` held none. -/
theorem Keyed.drop {s s' : State} {key : Id} (same : s'.watches = s.watches) (keyed : Keyed s) :
    Keyed (s'.dropWatch key) := by
  unfold Keyed State.dropWatch
  dsimp only
  rw [same]
  exact
    ⟨(List.filter_sublist.map Prod.fst).nodup keyed.1,
      Nat.le_trans (List.length_filter_le _ _) keyed.2⟩

/-- A watch set keeps the ids of the connection's watches. -/
theorem Keyed.set {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (keyed : Keyed s) :
    Keyed (s.setWatch key w) := by
  unfold Keyed State.setWatch
  dsimp only
  rw [List.map_map, List.length_map]
  have keys :
    (Prod.fst ∘ fun entry : Id × Watch Session.Wire.Decoder =>
        if entry.1 = key then (key, w) else entry) =
      Prod.fst := by
    funext entry
    simp only [Function.comp]
    split
    · rename_i same
      exact same.symm
    · rfl
  rw [keys]
  exact keyed

/-- A watch asked for under an id the connection holds no watch under, while it holds fewer than
`maxWatches`, leaves no two under one id and at most `maxWatches`. -/
theorem Keyed.asked {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (keyed : Keyed s)
    (fresh : s.watching key = none) (room : s.watches.length < maxWatches) :
    Keyed { s with watches := s.watches ++ [(key, w)] } := by
  unfold Keyed
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append,
    List.length_singleton]
  refine ⟨List.nodup_append.mpr ⟨keyed.1, by simp, fun a held b other same => ?_⟩, by omega⟩
  rw [List.mem_singleton] at other
  subst other
  subst same
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp held
  have := List.lookup_eq_none_iff.mp fresh p mem
  simp at this

/-- **A connection holds as many watches as ids it holds one under**, when no two share an id: the
ids of its watches are distinct, each held, and as many as its watches. -/
theorem Keyed.counts {s : State} (keyed : Keyed s) :
    (s.watches.map Prod.fst).Nodup ∧
      (∀ i ∈ s.watches.map Prod.fst, (s.watching i).isSome) ∧
      (s.watches.map Prod.fst).length = s.watches.length := by
  refine ⟨keyed.1, fun i held => ?_, List.length_map _⟩
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp held
  change (s.watches.lookup p.1).isSome
  rw [List.lookup_isSome_iff]
  exact ⟨p, mem, by simp⟩

/-- What a watch's request asks for owes its subscriber nothing yet. -/
theorem asking_unowed (method : String) (readOnly : Bool) (host : Option String) :
    ¬(Watch.asking method readOnly host).Owes := by
  unfold Watch.asking
  split
  · exact id
  · split <;> exact id

/-- A watch asked for has no link yet: it opens one once its request is answered. -/
theorem asking_unlinked (method : String) (readOnly : Bool) (host : Option String) :
    (Watch.asking method readOnly host).link? = none := by
  unfold Watch.asking
  split
  · rfl
  · split <;> rfl

/-- **What a link awaits is bounded**: at most `awaitCap` controls its daemon has yet to confirm,
or requests its host has yet to answer. -/
def Link.Within : Link → Prop
  | .near pending => (pending.fenced ++ pending.waiting).length ≤ awaitCap
  | .far bridge => (bridge.awaiting.map (·.owed)).sum ≤ awaitCap

/-- **A watch's link is bounded, and a read-only one awaits nothing**, when it has one. -/
def Watch.Within (w : Watch Session.Wire.Decoder) : Prop :=
  ∀ link, w.link? = some link → link.Within ∧ (w.converses = some true → link.settle = [])

/-- **Every link of a connection is bounded, and a read-only one awaits nothing**
(`awaits_bounded`). -/
def Awaits (s : State) : Prop := ∀ id w, s.watching id = some w → w.Within

/-- A link that awaits nothing is bounded. -/
theorem Link.Within.idle : ∀ {link : Link}, link.settle = [] → link.Within
  | .near pending, settled => by
    simp only [Link.settle, List.map_eq_nil_iff] at settled
    simp only [Link.Within, settled, List.length_nil]
    exact Nat.zero_le _
  | .far bridge, settled => by
    simp only [Link.settle, Far.lost, List.map_eq_nil_iff] at settled
    simp only [Link.Within, settled, List.map_nil, List.sum_nil]
    exact Nat.zero_le _

/-- A link drained awaits nothing. -/
theorem Link.drained_settle (link : Link) : link.drained.settle = [] := by cases link <;> rfl

/-- A link just opened awaits nothing. -/
theorem Link.fresh_settle (host : Option String) : (Link.fresh host).settle = [] := by
  cases host <;> rfl

/-- A read leaves a link just opened as it was, and writes nothing of it. -/
theorem Link.fresh_heard (host : Option String) (done : Value) (key : Id)
    (ms : List Session.Wire.Msg) : (Link.fresh host).heard done key ms = (Link.fresh host, []) := by
  cases host <;> simp [Link.fresh, Link.heard]

/-- A read keeps a link bounded. -/
theorem Link.heard_within (done : Value) (key : Id) (ms : List Session.Wire.Msg) :
    ∀ {link : Link}, link.Within → (link.heard done key ms).1.Within
  | .near pending, within => by
    simp only [Link.heard]
    split
    · split
      · show (pending.waiting ++ []).length ≤ awaitCap
        simp only [Link.Within, List.length_append] at within
        simp only [List.append_nil]
        omega
      · show ([] ++ pending.waiting).length ≤ awaitCap
        simp only [Link.Within, List.length_append] at within
        simp only [List.nil_append]
        omega
    · split
      · exact within
      · exact within
  | .far _, within => within

/-- A read leaves a link that awaits nothing awaiting nothing. -/
theorem Link.heard_idle (done : Value) (key : Id) (ms : List Session.Wire.Msg) :
    ∀ {link : Link}, link.settle = [] → (link.heard done key ms).1.settle = []
  | .near pending, settled => by
    simp only [Link.settle, List.map_eq_nil_iff, List.append_eq_nil_iff] at settled
    simp only [Link.heard, settled.1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    simp only [Link.settle, settled.1, settled.2, List.append_nil, List.map_nil]
  | .far _, settled => settled

/-- A host's answer keeps a bridge bounded. -/
theorem Far.hear_sum (done : Value) (far : Far) (answer : Except ExactJSON.RPC.Error Value) :
    ((Far.hear done far answer).1.awaiting.map (·.owed)).sum ≤ (far.awaiting.map (·.owed)).sum := by
  unfold Far.hear
  split
  · exact Nat.le_refl _
  · rename_i oldest rest same
    rw [same]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega

/-- A host's answer leaves a bridge that awaits nothing awaiting nothing. -/
theorem Far.hear_idle (done : Value) (far : Far) (answer : Except ExactJSON.RPC.Error Value)
    (idle : far.awaiting = []) : (Far.hear done far answer).1.awaiting = [] := by
  unfold Far.hear
  split
  · exact idle
  · rename_i oldest rest same
    rw [idle] at same
    cases same

/-- A watch with no link is within. -/
theorem Watch.Within.unlinked {w : Watch Session.Wire.Decoder} (none : w.link? = none) :
    w.Within := fun _ h => by
  rw [none] at h
  cases h

/-- A watch whose link awaits nothing is within. -/
theorem Watch.Within.idle {w : Watch Session.Wire.Decoder}
    (idle : ∀ link, w.link? = some link → link.settle = []) : w.Within := fun link held =>
  ⟨Link.Within.idle (idle link held), fun _ => idle link held⟩

/-- A watch with the link and the conversation of another is within when that one is. -/
theorem Watch.Within.same {w w' : Watch Session.Wire.Decoder} (within : w.Within)
    (link : w'.link? = w.link?) (converses : w'.converses = w.converses) : w'.Within := fun l h =>
  by
  rw [converses]
  exact within l (link ▸ h)

/-- What a watch within says of its link. -/
theorem Watch.Within.of {w : Watch Session.Wire.Decoder} {link : Link} {readOnly : Bool}
    (within : w.Within) (held : w.link? = some link) (converses : w.converses = some readOnly) :
    link.Within ∧ (readOnly = true → link.settle = []) := by
  obtain ⟨bound, quiet⟩ := within link held
  exact ⟨bound, fun r => quiet (by rw [converses, r])⟩

/-- A watch's link replaced by one bounded, that awaits nothing when the watch is read-only, is
within. -/
theorem Watch.withLink_within (w : Watch Session.Wire.Decoder) {link : Link} (bound : link.Within)
    (quiet : w.converses = some true → link.settle = []) : (w.withLink link).Within := by
  intro l h
  cases w with
  | stream r d p g =>
    simp only [Watch.withLink, Watch.link?, Option.some.injEq] at h
    subst h
    exact ⟨bound, quiet⟩
  | table r v t l' d
    g =>
    simp only [Watch.withLink, Watch.link?, Option.some.injEq] at h
    subst h
    exact ⟨bound, quiet⟩
  | _ => simp [Watch.withLink, Watch.link?] at h

/-- An attach open with a link bounded, that awaits nothing when it is read-only, is within. -/
theorem Watch.Within.stream {readOnly : Bool} {dec : Session.Wire.Decoder} {pending : List UInt8}
    {link : Link} (bound : link.Within) (quiet : readOnly = true → link.settle = []) :
    (Watch.stream readOnly dec pending link).Within := fun l h => by
  simp only [Watch.link?, Option.some.injEq] at h
  subst h
  exact ⟨bound, fun c => quiet (by simpa [Watch.converses] using c)⟩

/-- A table open with a link bounded, that awaits nothing when it is read-only, is within. -/
theorem Watch.Within.table {readOnly : Bool} {version : Nat} {told : Option Table.Grid}
    {latest : Table.Grid} {pending : Table.Passed} {dec : Session.Wire.Decoder} {link : Link}
    (bound : link.Within) (quiet : readOnly = true → link.settle = []) :
    (Watch.table readOnly version told latest pending dec link).Within := fun l h => by
  simp only [Watch.link?, Option.some.injEq] at h
  subst h
  exact ⟨bound, fun c => quiet (by simpa [Watch.converses] using c)⟩

/-- A connection whose watches are those of another keeps its links within. -/
theorem Awaits.of {s s' : State} (same : s'.watches = s.watches) (awaits : Awaits s) : Awaits s' :=
  fun id w held => by
  have watching : s'.watching id = s.watching id := by
    change s'.watches.lookup id = s.watches.lookup id
    rw [same]
  rw [watching] at held
  exact awaits id w held

/-- A watch dropped from a connection whose watches are those of another keeps its links within. -/
theorem Awaits.drop {s s' : State} (same : s'.watches = s.watches) (key : Id) (awaits : Awaits s) :
    Awaits (s'.dropWatch key) := fun id w held => by
  rw [dropWatch_watching] at held
  split at held
  · cases held
  · exact Awaits.of same awaits id w held

/-- A watch set within keeps a connection's links within. -/
theorem Awaits.set {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (within : w.Within)
    (awaits : Awaits s) : Awaits (s.setWatch key w) := fun id w' held => by
  rw [setWatch_watching] at held
  split at held
  · simp only [Option.map_eq_some_iff] at held
    obtain ⟨_, -, rfl⟩ := held
    exact within
  · exact awaits id w' held

/-- A watch added within keeps a connection's links within. -/
theorem Awaits.asked {s : State} {key : Id} {w : Watch Session.Wire.Decoder} (within : w.Within)
    (awaits : Awaits s) : Awaits { s with watches := s.watches ++ [(key, w)] } := fun id w' held =>
  by
  change (s.watches ++ [(key, w)]).lookup id = some w' at held
  rw [lookup_append_one] at held
  cases h : s.watches.lookup id with
  | some was =>
    simp only [h, Option.some_or, Option.some.injEq] at held
    subst held
    exact awaits id _ h
  | none =>
    simp only [h, Option.none_or] at held
    split at held
    · simp only [Option.some.injEq] at held
      subst held
      exact within
    · cases held

/-- What handling the call `m` does, from `s` to `s'`, with `effects` and the slot `slot`, the line
holding it as `ctx` says and its requests performed under tickets below `limit`. -/
structure Handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s s' : State)
    (effects : List Effect) (slot : Slot) : Prop where
  /-- The handshake stands where it stood. -/
  stage : s'.stage = s.stage
  /-- The client's name is the one it was. -/
  client : s'.clientName = s.clientName
  /-- The lines that wait are those that waited. -/
  pending : s'.pending = s.pending
  /-- The listings that wait are those that waited, then those the call performed. -/
  listing : s'.listing = s.listing ++ subscribing effects
  /-- The requests performed for lines' calls are the one the slot waits for, if any. -/
  tickets : tickets effects = slot.ticket?.toList
  /-- The next ticket passes the slot's. -/
  next : s'.nextTicket = s.nextTicket + slot.ticket?.toList.length
  /-- The slot's ticket is the next one, below `limit`. -/
  ticket : ∀ t, slot.ticket? = some t → t = s.nextTicket ∧ t < limit
  /-- Every effect is quiet. -/
  quiet : ∀ e ∈ effects, Quiet ctx s e
  /-- A subscription's slot comes with its request performed, and a control's that waits with its
  messages relayed or forwarded. -/
  streams : slot.streams = true → Later effects
  /-- An attach or a table relayed to after was relayed to before. -/
  streaming : ∀ key, Relays s' key → Relays s key
  /-- The sessions table opens only as `Opens` says. -/
  opens : ∀ id, s'.open? = some id → s.open? = some id ∨ Opens ctx s m id ["sessions/subscribe"]
  /-- The sessions table is kept, its subscription, the records told and the latest, or nothing is
  told and nothing latest after the call, which opens the table as `Opens` says, or, in a ready
  connection, closes the one open by `sessions/unsubscribe` of its id. -/
  records :
    s'.open? = s.open? ∧ s'.toldRecords = s.toldRecords ∧ s'.latestRecords = s.latestRecords ∨
      s'.toldRecords = none ∧
        s'.latestRecords = none ∧
        ((∃ id, s'.open? = some id ∧ Opens ctx s m id ["sessions/subscribe"]) ∨
          ∃ id version,
            s.stage = .ready version ∧
              s.open? = some id ∧ m = .«sessions/unsubscribe» id ∧ s'.open? = none)
  /-- A watch opens only as `Opens` says. -/
  watches :
    ∀ id,
      (s'.watching id).isSome →
        (s.watching id).isSome ∨
          Opens ctx s m id ["session/screen", "session/history", "session/attach", "session/table"]
  /-- The connection's turns are kept (`Turned`). -/
  turns : Turned s s'
  /-- The connection keeps each table's latest grid and what passed (`Tabled`). -/
  tables : Tabled s s'
  /-- No two of its watches share an id after, when none did before (`Keyed`). -/
  keyed : Keyed s → Keyed s'
  /-- The connection's links stay within (`Awaits`). -/
  awaits : Awaits s → Awaits s'
  /-- Before the connection is ready, it does nothing and refuses the call. -/
  unready : (∀ version, s.stage ≠ .ready version) → effects = [] ∧ ∃ e, slot = .now (.error e)

/-- A call answered at once, changing nothing. -/
theorem Handled.idle {ctx : Option (Option Id)} {limit : Nat} {m : Method} {s : State}
    {a : Except ExactJSON.RPC.Error (Api.Found × Shows)}
    (unready : (∀ version, s.stage ≠ .ready version) → ∃ e, a = .error e) :
    Handled ctx limit m s s [] (.now a)
    where
  stage := rfl
  client := rfl
  pending := rfl
  listing := (List.append_nil _).symm
  tickets := rfl
  next := rfl
  ticket := fun _ h => by cases h
  quiet := fun _ h => by cases h
  streams := fun h => by cases h
  streaming := fun _ h => h
  opens := fun _ h => .inl h
  records := .inl ⟨rfl, rfl, rfl⟩
  watches := fun _ h => .inl h
  turns := Turned.refl s
  tables := Tabled.refl s
  keyed := fun keyed => keyed
  awaits := Awaits.of rfl
  unready := fun h =>
    ⟨rfl, by
      obtain ⟨e, rfl⟩ := unready h; exact ⟨e, rfl⟩⟩

theorem ready_unready {s : State} (ready : ∃ version, s.stage = .ready version)
    (h : ∀ version, s.stage ≠ .ready version) : False := by
  obtain ⟨version, hv⟩ := ready
  exact h version hv

/-- No request is performed for the controls a link awaits, settled. -/
theorem tickets_settle (link : Link) : tickets link.settle = [] := by
  cases link <;> simp [Link.settle, Far.lost, tickets]

/-- No request is performed for the controls a watch's link awaits, when it has one, settled. -/
theorem tickets_linked (w : Watch Session.Wire.Decoder) :
    tickets ((w.link?.map Link.settle).getD []) = [] := by
  cases w.link? with
  | none => rfl
  | some link => exact tickets_settle link

/-- No listing is performed for the controls a link awaits, settled. -/
theorem subscribing_settle (link : Link) : subscribing link.settle = [] := by
  cases link <;> simp [Link.settle, Far.lost, subscribing]

/-- No listing is performed for the controls a watch's link awaits, when it has one, settled. -/
theorem subscribing_linked (w : Watch Session.Wire.Decoder) :
    subscribing ((w.link?.map Link.settle).getD []) = [] := by
  cases w.link? with
  | none => rfl
  | some link => exact subscribing_settle link

theorem subscribing_append (a b : List Effect) :
    subscribing (a ++ b) = subscribing a ++ subscribing b := List.filterMap_append

/-- The listings that wait kept, by effects that perform none. -/
theorem listing_kept {s s' : State} {effects : List Effect} (kept : s'.listing = s.listing)
    (none : subscribing effects = []) : s'.listing = s.listing ++ subscribing effects := by
  rw [none, List.append_nil, kept]

/-- `sessions/unsubscribe`, handled. -/
theorem unsubscribe_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State)
    (key : Id) (called : m = .«sessions/unsubscribe» key)
    (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s (unsubscribe s key).1 (unsubscribe s key).2.1
      (unsubscribe s key).2.2 := by
  unfold unsubscribe
  by_cases c : s.subscription = some key ∨ (s.watching key).isSome
  · rw [ite_eq_left c]
    by_cases d : s.subscription = some key
    · rw [ite_eq_left d]
      exact
        { stage := rfl, client := rfl, pending := rfl
          listing :=
            listing_kept rfl
              (by
                split <;>
                  first
                  | rfl
                  | exact subscribing_linked _)
          tickets := by
            split <;>
              first
              | rfl
              | exact tickets_linked _
          next := rfl
          ticket := fun _ h => by cases h
          quiet := by
            split <;>
              first
              | exact Quiet.linked _
              | simp [Quiet]
          streams := fun h => by cases h
          streaming := fun _ h => Relays.drop h
          opens := fun id h => by simp [State.dropWatch] at h
          records := by
            obtain ⟨version, hv⟩ := ready
            exact .inr ⟨rfl, rfl, .inr ⟨key, version, hv, d, called, rfl⟩⟩
          watches := fun id h => by
            rw [dropWatch_watching] at h
            split at h
            · cases h
            · exact .inl h
          turns := Turned.closed s key
          tables := Tabled.drop rfl key
          keyed := Keyed.drop rfl
          awaits := Awaits.drop rfl key
          unready := fun h => (ready_unready ready h).elim }
    · rw [ite_eq_right d]
      exact
        { stage := rfl, client := rfl, pending := rfl
          listing :=
            listing_kept rfl
              (by
                split <;>
                  first
                  | rfl
                  | exact subscribing_linked _)
          tickets := by
            split <;>
              first
              | rfl
              | exact tickets_linked _
          next := rfl
          ticket := fun _ h => by cases h
          quiet := by
            split <;>
              first
              | exact Quiet.linked _
              | simp [Quiet]
          streams := fun h => by cases h
          streaming := fun _ h => Relays.drop h
          opens := fun id h => .inl h
          records := .inl ⟨rfl, rfl, rfl⟩
          watches := fun id h => by
            rw [dropWatch_watching] at h
            split at h
            · cases h
            · exact .inl h
          turns := Turned.drop s key
          tables := Tabled.drop rfl key
          keyed := Keyed.drop rfl
          awaits := Awaits.drop rfl key
          unready := fun h => (ready_unready ready h).elim }
  · rw [ite_eq_right c]
    exact Handled.idle fun h => (ready_unready ready h).elim

/-- An attach or a table dropped, with what its drop writes, handled. -/
theorem dropped_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State) (key : Id)
    (effects : List Effect) (quiet : ∀ e ∈ effects, Quiet ctx s e) (none : tickets effects = [])
    (unlisted : subscribing effects = []) (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s (s.dropWatch key) effects (.now (.ok (.done, {})))
    where
  stage := rfl
  client := rfl
  pending := rfl
  listing := listing_kept rfl unlisted
  tickets := none
  next := rfl
  ticket := fun _ h => by cases h
  quiet := quiet
  streams := fun h => by cases h
  streaming := fun _ h => Relays.drop h
  opens := fun _ h => .inl h
  records := .inl ⟨rfl, rfl, rfl⟩
  watches := fun _ h => by
    rw [dropWatch_watching] at h
    split at h
    · cases h
    · exact .inl h
  turns := Turned.drop s key
  tables := Tabled.drop rfl key
  keyed := Keyed.drop rfl
  awaits := Awaits.drop rfl key
  unready := fun h => (ready_unready ready h).elim

/-- A control's messages written on the connection of an attach or a table the connection relays
to or over its bridge, as a notification, which awaits nothing, handled. -/
theorem told_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State) (e : Effect)
    (quiet : Quiet ctx s e) (none : tickets [e] = []) (unlisted : subscribing [e] = [])
    (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s s [e] (.now (.ok (.done, {})))
    where
  stage := rfl
  client := rfl
  pending := rfl
  listing := listing_kept rfl unlisted
  tickets := none
  next := rfl
  ticket := fun _ h => by cases h
  quiet := fun _ h => by
    rw [List.mem_singleton.mp h]; exact quiet
  streams := fun h => by cases h
  streaming := fun _ h => h
  opens := fun _ h => .inl h
  records := .inl ⟨rfl, rfl, rfl⟩
  watches := fun _ h => .inl h
  turns := Turned.refl s
  tables := Tabled.refl s
  keyed := fun keyed => keyed
  awaits := Awaits.of rfl
  unready := fun h => (ready_unready ready h).elim

/-- What a control takes of a near link's room: one more control awaits. -/
theorem Near.took_length (near : Near) (n : Id) (keys : Bool) :
    ((near.took n keys).fenced ++ (near.took n keys).waiting).length =
      (near.fenced ++ near.waiting).length + 1 := by
  unfold Near.took
  split
  · rename_i none
    simp only [none, List.nil_append, List.singleton_append, List.length_cons]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- A control of a writable attach or table of this host's session, handled. -/
theorem fence_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (near : Near) (messages : List Session.Wire.Msg)
    (ready : ∃ version, s.stage = .ready version) (held : s.watching key = some w)
    (writable : w.converses = some false) :
    Handled ctx limit m s (fence s ctx key w near messages).1 (fence s ctx key w near messages).2.1
      (fence s ctx key w near messages).2.2 := by
  have relays := Relays.of held writable
  unfold fence
  split
  · rename_i n
    split
    · exact Handled.idle fun h => (ready_unready ready h).elim
    · split
      · rename_i room
        exact
          { stage := rfl, client := rfl, pending := rfl, listing := listing_kept rfl rfl
            tickets := rfl, next := rfl
            ticket := fun _ h => by cases h
            quiet := by simpa [Quiet] using relays
            streams := fun _ => .inr ⟨key, n, _, .inl (List.mem_singleton_self _)⟩
            streaming := fun _ h => Relays.withLink held h
            opens := fun _ h => .inl h
            records := .inl ⟨rfl, rfl, rfl⟩
            watches := fun _ h => by
              rw [setWatch_watching] at h
              split at h
              · rw [Option.isSome_map] at h
                exact .inl h
              · exact .inl h
            turns := Turned.withLink _ held
            tables := Tabled.withLink _ held
            keyed := Keyed.set
            awaits :=
              Awaits.set
                (w.withLink_within
                  (by
                    simp only [Link.Within]
                    rw [Near.took_length]
                    omega)
                  fun c => by
                  rw [writable] at c; cases c)
            unready := fun h => (ready_unready ready h).elim }
      · exact Handled.idle fun h => (ready_unready ready h).elim
  · exact told_handled _ limit m s _ (by simpa [Quiet] using relays) rfl rfl ready
  · exact Handled.idle fun h => (ready_unready ready h).elim

/-- A control forwarded over the bridge of a writable attach or table to its host, handled. -/
theorem forward_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (far : Far) (messages : List Session.Wire.Msg)
    (ready : ∃ version, s.stage = .ready version) (held : s.watching key = some w)
    (writable : w.converses = some false) :
    Handled ctx limit m s (forward s ctx key w far messages).1
      (forward s ctx key w far messages).2.1 (forward s ctx key w far messages).2.2 := by
  have relays := Relays.of held writable
  unfold forward
  split
  · rename_i n
    split
    · exact Handled.idle fun h => (ready_unready ready h).elim
    · split
      · rename_i room
        exact
          { stage := rfl, client := rfl, pending := rfl, listing := listing_kept rfl rfl
            tickets := rfl, next := rfl
            ticket := fun _ h => by cases h
            quiet := by simpa [Quiet] using relays
            streams := fun _ => .inr ⟨key, n, messages, .inr (List.mem_singleton_self _)⟩
            streaming := fun _ h => Relays.withLink held h
            opens := fun _ h => .inl h
            records := .inl ⟨rfl, rfl, rfl⟩
            watches := fun _ h => by
              rw [setWatch_watching] at h
              split at h
              · rw [Option.isSome_map] at h
                exact .inl h
              · exact .inl h
            turns := Turned.withLink _ held
            tables := Tabled.withLink _ held
            keyed := Keyed.set
            awaits :=
              Awaits.set
                (w.withLink_within
                  (by
                    simp only [Link.Within, List.map_append, List.sum_append, List.map_cons,
                      List.map_nil, List.sum_cons, List.sum_nil]
                    omega)
                  fun c => by
                  rw [writable] at c; cases c)
            unready := fun h => (ready_unready ready h).elim }
      · exact Handled.idle fun h => (ready_unready ready h).elim
  · exact told_handled _ limit m s _ (by simpa [Quiet] using relays) rfl rfl ready
  · exact Handled.idle fun h => (ready_unready ready h).elim

/-- A request of an attach's conversation, handled. -/
theorem converse_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State)
    (key : Id) (detach : Bool) (messages : Except String (List Session.Wire.Msg))
    (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s (converse s ctx key detach messages).1
      (converse s ctx key detach messages).2.1 (converse s ctx key detach messages).2.2 := by
  have idle : ∀ e : ExactJSON.RPC.Error, Handled ctx limit m s s [] (.now (.error e)) := fun e =>
    Handled.idle fun _ => ⟨e, rfl⟩
  unfold converse
  cases messages with
  | error why => exact idle _
  | ok messages =>
    dsimp only
    cases held : s.watching key with
    | none => exact idle _
    | some w =>
      cases w with
      | attaching r h =>
        dsimp only
        split
        · exact dropped_handled ctx limit m s key _ (by simp [Quiet]) rfl rfl ready
        · exact idle _
      | tabling r h d =>
        dsimp only
        split
        · exact dropped_handled ctx limit m s key _ (by simp [Quiet]) rfl rfl ready
        · exact idle _
      | asked h => exact idle _
      | screen t l => exact idle _
      | history p => exact idle _
      | stream r d p g =>
        dsimp only [Watch.converses, Watch.link?]
        split
        · exact
            dropped_handled ctx limit m s key _ (Quiet.settle _) (tickets_settle _)
              (subscribing_settle _) ready
        · split
          · exact idle _
          · rename_i writable
            simp only [Bool.not_eq_true] at writable
            subst writable
            cases g with
            | far far => exact forward_handled ctx limit m s key _ far messages ready held rfl
            | near near => exact fence_handled ctx limit m s key _ near messages ready held rfl
      | table r v t l p d g =>
        dsimp only [Watch.converses, Watch.link?]
        split
        · exact
            dropped_handled ctx limit m s key _ (Quiet.settle _) (tickets_settle _)
              (subscribing_settle _) ready
        · split
          · exact idle _
          · rename_i writable
            simp only [Bool.not_eq_true] at writable
            subst writable
            cases g with
            | far far => exact forward_handled ctx limit m s key _ far messages ready held rfl
            | near near => exact fence_handled ctx limit m s key _ near messages ready held rfl

/-- A call of `session/keys` of an attach or a table, handled. -/
theorem converseKeys_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State)
    (key : Id) (strokes : List Stroke) (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s (converseKeys s ctx key strokes).1 (converseKeys s ctx key strokes).2.1
      (converseKeys s ctx key strokes).2.2 := by
  unfold converseKeys
  split
  · exact Handled.idle fun h => (ready_unready ready h).elim
  · split
    · split
      · split
        · split
          · exact forward_handled _ limit m s key _ _ _ ready (by assumption) (by assumption)
          · split
            · exact Handled.idle fun h => (ready_unready ready h).elim
            · exact Handled.idle fun h => (ready_unready ready h).elim
        · exact Handled.idle fun h => (ready_unready ready h).elim
      · exact converse_handled ctx limit m s key false _ ready
    · exact converse_handled ctx limit m s key false _ ready

/-- A call of a method `methods` lists, performed as its command line's request, handled. -/
theorem performs_handled (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State)
    (call : Call) (called : m.call? = some call) (req : Api.Request) (bytes : List UInt8)
    (host : Option String) (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s (performs s ctx limit call.method req bytes host).1
      (performs s ctx limit call.method req bytes host).2.1
      (performs s ctx limit call.method req bytes host).2.2 := by
  unfold performs
  split
  · rename_i subscribing
    split
    · rename_i id
      split
      · rename_i subscribe
        split
        · exact
            { stage := rfl, client := rfl, pending := rfl
              listing := by simp [Serve.subscribing, subscribe]
              tickets := rfl, next := rfl
              ticket := fun _ h => by cases h
              quiet := by simp [Quiet]
              streams := fun _ => .inl ⟨_, _, _, _, _, List.mem_singleton_self _⟩
              streaming := fun _ h => h
              opens := fun id' h => by
                simp only [Option.some.injEq] at h
                subst h
                exact .inr ⟨rfl, ready, call, called, by simp [subscribe]⟩
              records :=
                .inr ⟨rfl, rfl, .inl ⟨id, rfl, rfl, ready, call, called, by simp [subscribe]⟩⟩
              watches := fun id h => .inl h
              turns := Turned.subscribed s id
              tables := Tabled.of rfl
              keyed := fun keyed => keyed
              awaits := Awaits.of rfl
              unready := fun h => (ready_unready ready h).elim }
        · exact Handled.idle fun h => (ready_unready ready h).elim
      · rename_i other
        split
        · rename_i room
          exact
            { stage := rfl, client := rfl, pending := rfl
              listing := listing_kept rfl (by simp [Serve.subscribing, other])
              tickets := rfl, next := rfl
              ticket := fun _ h => by cases h
              quiet := by simp [Quiet]
              streams := fun _ => .inl ⟨_, _, _, _, _, List.mem_singleton_self _⟩
              streaming := fun _ h => Relays.asked h
              opens := fun id' h => .inl h
              records := .inl ⟨rfl, rfl, rfl⟩
              watches := fun id' h => by
                change
                  ((s.watches ++ [(id, Watch.asking call.method (readsOnly req) host)]).lookup
                      id').isSome at h
                rw [lookup_append_one] at h
                cases held : s.watches.lookup id' with
                | some w => exact .inl (by simp [State.watching, held])
                | none =>
                  rw [held] at h
                  split at h
                  · rename_i same
                    subst same
                    refine .inr ⟨rfl, ready, call, called, ?_⟩
                    have spoken :
                      call.method = "sessions/subscribe" ∨
                        call.method = "session/screen" ∨
                        call.method = "session/history" ∨
                        call.method = "session/attach" ∨ call.method = "session/table" := by
                      simpa [subscribes, or_assoc] using subscribing
                    rcases spoken with h | h | h | h | h
                    · exact absurd h other
                    · simp [h]
                    · simp [h]
                    · simp [h]
                    · simp [h]
                  · simp at h
              turns := Turned.asked (asking_unowed _ _ _)
              tables := Tabled.asked (asking_unlinked _ _ _)
              keyed := fun keyed => keyed.asked (Option.isNone_iff_eq_none.mp room.2.2) room.1
              awaits := Awaits.asked (Watch.Within.unlinked (asking_unlinked _ _ _))
              unready := fun h => (ready_unready ready h).elim }
        · exact Handled.idle fun h => (ready_unready ready h).elim
    · exact Handled.idle fun h => (ready_unready ready h).elim
  · split
    · rename_i below
      exact
        { stage := rfl, client := rfl, pending := rfl, listing := listing_kept rfl rfl
          tickets := rfl, next := rfl
          ticket := fun t h => by
            cases h
            exact ⟨rfl, below⟩
          quiet := by simp [Quiet]
          streams := fun h => by cases h
          streaming := fun _ h => h
          opens := fun id h => .inl h
          records := .inl ⟨rfl, rfl, rfl⟩
          watches := fun id h => .inl h
          turns := Turned.of rfl rfl (fun _ h => h) rfl rfl rfl
          tables := Tabled.of rfl
          keyed := fun keyed => keyed
          awaits := Awaits.of rfl
          unready := fun h => (ready_unready ready h).elim }
    · exact Handled.idle fun h => (ready_unready ready h).elim

/-- What a ready connection does with a call: closes a subscription, carries a request of an
attach's conversation, refuses it at once, or performs its command line's request. -/
theorem readyCall_cases (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method) :
    (∃ key, m = .«sessions/unsubscribe» key ∧ readyCall ctx limit s m = unsubscribe s key) ∨
      (∃ key detach messages, readyCall ctx limit s m = converse s ctx key detach messages) ∨
      (∃ key strokes, readyCall ctx limit s m = converseKeys s ctx key strokes) ∨
      (∃ e, readyCall ctx limit s m = (s, [], .now (.error e))) ∨
      ∃ call req bytes,
        m.call? = some call ∧
          readyCall ctx limit s m = performs s ctx limit call.method req bytes call.host := by
  unfold readyCall
  split <;> (try split) <;> (try split) <;>
    first
    | exact .inl ⟨_, rfl, rfl⟩
    | exact .inr (.inl ⟨_, _, _, rfl⟩)
    | exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    | exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
    | exact .inr (.inr (.inr (.inr ⟨_, _, _, by assumption, rfl⟩)))

/-- A ready connection's call, handled. -/
theorem readyCall_handled (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method)
    (ready : ∃ version, s.stage = .ready version) :
    Handled ctx limit m s (readyCall ctx limit s m).1 (readyCall ctx limit s m).2.1
      (readyCall ctx limit s m).2.2 := by
  rcases readyCall_cases ctx limit s m with ⟨key, hm, h⟩ | ⟨key, detach, messages, h⟩ |
    ⟨key, strokes, h⟩ | ⟨e, h⟩ | ⟨call, req, bytes, called, h⟩
  · rw [h]
    exact unsubscribe_handled ctx limit m s key hm ready
  · rw [h]
    exact converse_handled ctx limit m s key detach messages ready
  · rw [h]
    exact converseKeys_handled ctx limit m s key strokes ready
  · rw [h]
    exact Handled.idle fun h => (ready_unready ready h).elim
  · rw [h]
    exact performs_handled ctx limit m s call called req bytes call.host ready

/-- **A ready connection performs a call its method reads as**, as its command line's request with
its input, when it reads as one. -/
theorem readyCall_call {ctx : Option (Option Id)} {limit : Nat} {s : State} {m : Method} {c : Call}
    (called : m.call? = some c) {req : Api.Request} {bytes : List UInt8}
    (parsed : c.request? = .ok (req, bytes)) :
    readyCall ctx limit s m = performs s ctx limit c.method req bytes c.host := by
  unfold readyCall
  split
  all_goals
    first
    | (simp [Method.call?] at called; done)
    | (rw [called]; simp only [parsed])

/-- A call's method opens a subscription exactly when the call does (`Call.subscribes`). -/
theorem subscribes_method (c : Call) : subscribes c.method = c.subscribes := by cases c <;> rfl

/-- **A request that opens no subscription is performed under the next ticket**, when the line has
performed none yet. -/
theorem performs_ticket (s : State) (ctx : Option (Option Id)) (method : String) (req : Api.Request)
    (bytes : List UInt8) (host : Option String) (other : subscribes method = false) :
    performs s ctx (s.nextTicket + maxAsks) method req bytes host =
      ({ s with nextTicket := s.nextTicket + 1 },
        [.perform (.call s.nextTicket) method req bytes s.client], .later s.nextTicket) := by
  unfold performs
  rw [ite_eq_right (by simp [other]),
    ite_eq_left
      (by
        unfold maxAsks; omega)]

/-- **A watch's request, alone with its id, opens the watch**, when the connection holds fewer than
`maxWatches` watches and no subscription and no watch under the id. -/
theorem performs_watch (s : State) (id : Id) (limit : Nat) (method : String) (req : Api.Request)
    (bytes : List UInt8) (host : Option String) (subscribing : subscribes method = true)
    (notTable : method ≠ "sessions/subscribe") (room : s.watches.length < maxWatches)
    (unopened : s.subscription ≠ some id) (unwatched : s.watching id = none) :
    performs s (some (some id)) limit method req bytes host =
      ({ s with watches := s.watches ++ [(id, Watch.asking method (readsOnly req) host)] },
        [.perform (.stream id) method req bytes s.client], .stream) := by
  unfold performs
  rw [ite_eq_left subscribing]
  simp only [notTable, ↓reduceIte]
  rw [ite_eq_left
      ⟨room, unopened, by
        rw [unwatched]; rfl⟩]

/-- **A watch's request, alone with its id, is refused, changing nothing**, when the connection
holds `maxWatches` watches, or a subscription or a watch under the id. -/
theorem performs_watch_refused (s : State) (id : Id) (limit : Nat) (method : String)
    (req : Api.Request) (bytes : List UInt8) (host : Option String)
    (subscribing : subscribes method = true) (notTable : method ≠ "sessions/subscribe")
    (full : ¬(s.watches.length < maxWatches ∧ s.subscription ≠ some id ∧ (s.watching id).isNone)) :
    performs s (some (some id)) limit method req bytes host =
      (s, [], .now (.ok (.refused, {}))) := by
  unfold performs
  rw [ite_eq_left subscribing]
  simp only [notTable, ↓reduceIte]
  rw [ite_eq_right full]

/-- **`sessions/subscribe`, alone with its id, opens the sessions table under the id**, when the
connection holds no subscription and no watch under the id. -/
theorem performs_subscribe (s : State) (id : Id) (limit : Nat) (req : Api.Request)
    (bytes : List UInt8) (host : Option String) (unopened : s.subscription = none)
    (unwatched : s.watching id = none) :
    performs s (some (some id)) limit "sessions/subscribe" req bytes host =
      ({ s with
          open? := some id, toldRecords := none, latestRecords := none,
          queue := s.queue.filter (· != .table), listing := s.listing ++ [id] },
        [.perform (.stream id) "sessions/subscribe" req bytes s.client], .stream) := by
  have opens : subscribes "sessions/subscribe" = true := rfl
  unfold performs
  rw [ite_eq_left opens]
  simp only [↓reduceIte]
  rw [ite_eq_left
      ⟨unopened, by
        rw [unwatched]; rfl⟩]

/-- **`sessions/subscribe`, alone with its id, is refused, changing nothing**, when the connection
holds a subscription, or a watch under the id. -/
theorem performs_subscribe_refused (s : State) (id : Id) (limit : Nat) (req : Api.Request)
    (bytes : List UInt8) (host : Option String)
    (held : s.subscription ≠ none ∨ (s.watching id).isSome) :
    performs s (some (some id)) limit "sessions/subscribe" req bytes host =
      (s, [], .now (.ok (.refused, {}))) := by
  have opens : subscribes "sessions/subscribe" = true := rfl
  unfold performs
  rw [ite_eq_left opens]
  simp only [↓reduceIte]
  refine ite_eq_right fun fresh => ?_
  rcases held with opened | watched
  · exact opened fresh.1
  · rw [Option.isSome_iff_ne_none] at watched
    exact watched (Option.isNone_iff_eq_none.mp fresh.2)

/-- **A call, handled.** -/
theorem handleCall_handled (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method) :
    Handled ctx limit m s (handleCall ctx limit s m).1 (handleCall ctx limit s m).2.1
      (handleCall ctx limit s m).2.2 := by
  unfold handleCall
  split
  · exact Handled.idle fun _ => ⟨_, rfl⟩
  · exact Handled.idle fun _ => ⟨_, rfl⟩
  · split
    · exact readyCall_handled ctx limit s _ ⟨_, ‹_›⟩
    · exact Handled.idle fun _ => ⟨_, rfl⟩

/-! ## A line's calls handled -/

/-- What handling a line's calls `ms` in turn does, from `s` to `s'`, with `effects` and `slots`,
the line holding them as `ctx` says and its requests performed under tickets below `limit`. -/
structure HandledAll (ctx : Option (Option Id)) (limit : Nat) (ms : List Method) (s s' : State)
    (effects : List Effect) (slots : List Slot) : Prop where
  /-- The handshake stands where it stood. -/
  stage : s'.stage = s.stage
  /-- The client's name is the one it was. -/
  client : s'.clientName = s.clientName
  /-- The lines that wait are those that waited. -/
  pending : s'.pending = s.pending
  /-- The listings that wait are those that waited, then those the calls performed, in order. -/
  listing : s'.listing = s.listing ++ subscribing effects
  /-- A slot for each call. -/
  length : slots.length = ms.length
  /-- The requests performed for the calls are those their slots wait for, in order. -/
  tickets : tickets effects = slots.filterMap Slot.ticket?
  /-- The tickets are the next ones, in turn. -/
  range : slots.filterMap Slot.ticket? = List.range' s.nextTicket (s'.nextTicket - s.nextTicket)
  /-- The next ticket only grows. -/
  grows : s.nextTicket ≤ s'.nextTicket
  /-- The next ticket passes no limit. -/
  bound : s'.nextTicket ≤ max s.nextTicket limit
  /-- Every effect is quiet. -/
  quiet : ∀ e ∈ effects, Quiet ctx s e
  /-- A subscription's slot comes with its request performed, and a forwarded control's with its
  messages forwarded. -/
  streams : slots.any Slot.streams = true → Later effects
  /-- An attach or a table relayed to after was relayed to before. -/
  streaming : ∀ key, Relays s' key → Relays s key
  /-- The sessions table opens only as `Opens` says, for one of the calls. -/
  opens :
    ∀ id, s'.open? = some id → s.open? = some id ∨ ∃ m ∈ ms, Opens ctx s m id ["sessions/subscribe"]
  /-- Unless the line holds its call alone as a request, the sessions table is kept, or nothing is
  told and nothing latest after the calls, in a ready connection, which close the table open by
  `sessions/unsubscribe` of its id, one of them. -/
  records :
    (∀ id, ctx ≠ some (some id)) →
      s'.open? = s.open? ∧ s'.toldRecords = s.toldRecords ∧ s'.latestRecords = s.latestRecords ∨
        s'.toldRecords = none ∧
          s'.latestRecords = none ∧
          ∃ id version,
            s.stage = .ready version ∧
              s.open? = some id ∧ .«sessions/unsubscribe» id ∈ ms ∧ s'.open? = none
  /-- A watch opens only as `Opens` says, for one of the calls. -/
  watches :
    ∀ id,
      (s'.watching id).isSome →
        (s.watching id).isSome ∨
          ∃ m ∈ ms,
            Opens ctx s m id
              ["session/screen", "session/history", "session/attach", "session/table"]
  /-- The connection's turns are kept (`Turned`). -/
  turns : Turned s s'
  /-- The connection keeps each table's latest grid and what passed (`Tabled`). -/
  tables : Tabled s s'
  /-- No two of its watches share an id after, when none did before (`Keyed`). -/
  keyed : Keyed s → Keyed s'
  /-- The connection's bridges stay within the cap (`Awaits`). -/
  awaits : Awaits s → Awaits s'
  /-- Before the connection is ready, it does nothing and refuses every call. -/
  unready :
    (∀ version, s.stage ≠ .ready version) →
      effects = [] ∧ ∀ slot ∈ slots, ∃ e, slot = .now (.error e)

theorem tickets_append (a b : List Effect) : tickets (a ++ b) = tickets a ++ tickets b :=
  List.filterMap_append

theorem responses_append (a b : List Effect) : responses (a ++ b) = responses a ++ responses b :=
  List.filterMap_append

theorem responses_respond (l : List Value) : responses (l.map Effect.respond) = l := by
  induction l with
  | nil => rfl
  | cons v l ih => simpa [responses] using ih

theorem tickets_respond (l : List Value) : tickets (l.map Effect.respond) = [] := by simp [tickets]

theorem responses_quiet {ctx : Option (Option Id)} {s : State} :
    ∀ {effects : List Effect}, (∀ e ∈ effects, Quiet ctx s e) → responses effects = []
  | [], _ => rfl
  | e :: effects, quiet => by
    have rest := responses_quiet fun e' held => quiet e' (List.mem_cons.mpr (.inr held))
    have here := quiet e (List.mem_cons.mpr (.inl rfl))
    cases e <;> simp_all [responses, Quiet]

theorem Quiet.back {ctx : Option (Option Id)} {s s' : State} {e : Effect}
    (client : s'.clientName = s.clientName) (streaming : ∀ key, Relays s' key → Relays s key)
    (quiet : Quiet ctx s' e) : Quiet ctx s e := by
  cases e with
  | perform asker method request input c =>
    cases asker with
    | call t =>
      change c = s'.clientName at quiet
      change c = s.clientName
      rw [quiet, client]
    | stream id =>
      obtain ⟨named, alone⟩ := quiet
      refine ⟨?_, alone⟩
      change c = s.clientName
      change c = s'.clientName at named
      rw [named, client]
  | relay id asker messages => exact ⟨streaming id quiet.1, quiet.2⟩
  | forward id asker messages => exact ⟨streaming id quiet.1, quiet.2⟩
  | answer => trivial
  | reply => trivial
  | respond => exact quiet.elim
  | notify => exact quiet.elim

theorem Opens.back {ctx : Option (Option Id)} {s s' : State} {m : Method} {id : Id}
    {methods : List String} (stage : s'.stage = s.stage) (opens : Opens ctx s' m id methods) :
    Opens ctx s m id methods := by
  obtain ⟨alone, ⟨version, ready⟩, rest⟩ := opens
  exact ⟨alone, ⟨version, stage ▸ ready⟩, rest⟩

/-- **A line's calls, handled in turn.** -/
theorem handleCalls_handled (ctx : Option (Option Id)) (limit : Nat) :
    ∀ (s : State) (ms : List Method),
      HandledAll ctx limit ms s (handleCalls ctx limit s ms).1 (handleCalls ctx limit s ms).2.1
        (handleCalls ctx limit s ms).2.2
  | s, [] =>
    { stage := rfl, client := rfl, pending := rfl, listing := (List.append_nil _).symm
      length := rfl, tickets := rfl
      range := by simp [handleCalls]
      grows := Nat.le_refl _
      bound := Nat.le_max_left _ _
      quiet := fun _ h => by cases h
      streams := fun h => by cases h
      streaming := fun _ h => h
      opens := fun _ h => .inl h
      records := fun _ => .inl ⟨rfl, rfl, rfl⟩
      watches := fun _ h => .inl h
      turns := Turned.refl s
      tables := Tabled.refl s
      keyed := fun keyed => keyed
      awaits := Awaits.of rfl
      unready := fun _ => ⟨rfl, fun _ h => by cases h⟩ }
  | s, m :: ms => by
    have first := handleCall_handled ctx limit s m
    have rest := handleCalls_handled ctx limit (handleCall ctx limit s m).1 ms
    show
      HandledAll ctx limit (m :: ms) s (handleCalls ctx limit (handleCall ctx limit s m).1 ms).1
        ((handleCall ctx limit s m).2.1 ++
          (handleCalls ctx limit (handleCall ctx limit s m).1 ms).2.1)
        ((handleCall ctx limit s m).2.2 ::
          (handleCalls ctx limit (handleCall ctx limit s m).1 ms).2.2)
    generalize handleCall ctx limit s m = one at first rest ⊢
    obtain ⟨s1, e1, slot⟩ := one
    generalize handleCalls ctx limit s1 ms = more at rest ⊢
    obtain ⟨s2, e2, slots⟩ := more
    dsimp only at first rest ⊢
    have hn := first.next
    have hg := rest.grows
    have hb := rest.bound
    exact
      { stage := rest.stage.trans first.stage
        client := rest.client.trans first.client
        pending := rest.pending.trans first.pending
        listing := by rw [rest.listing, first.listing, subscribing_append, List.append_assoc]
        length := by simp [rest.length]
        tickets := by
          rw [tickets_append, first.tickets, rest.tickets]
          cases h : slot.ticket? <;> simp [h]
        range := by
          cases h : slot.ticket? with
          | none =>
            simp only [List.filterMap_cons, h]
            rw [rest.range]
            simp [h] at hn
            rw [hn]
          | some t =>
            obtain ⟨rfl, -⟩ := first.ticket t h
            simp only [List.filterMap_cons, h]
            rw [rest.range]
            simp [h] at hn
            rw [hn] at hg ⊢
            rw [show s2.nextTicket - s.nextTicket = s2.nextTicket - (s.nextTicket + 1) + 1 by omega,
              List.range'_succ]
        grows := by cases h : slot.ticket? <;> simp [h] at hn <;> omega
        bound := by
          cases h : slot.ticket? with
          | none =>
            simp [h] at hn
            rw [hn] at hb
            exact hb
          | some t =>
            obtain ⟨ht, hlt⟩ := first.ticket t h
            simp [h] at hn
            omega
        quiet := fun e held => by
          rcases List.mem_append.mp held with h | h
          · exact first.quiet e h
          · exact Quiet.back first.client first.streaming (rest.quiet e h)
        streams := fun h => by
          simp only [List.any_cons, Bool.or_eq_true] at h
          rcases h with h | h
          · exact (first.streams h).left _
          · exact (rest.streams h).right _
        streaming := fun k h => first.streaming k (rest.streaming k h)
        opens := fun id h => by
          rcases rest.opens id h with h | ⟨m', held, o⟩
          · rcases first.opens id h with h | o
            · exact .inl h
            · exact .inr ⟨m, List.mem_cons.mpr (.inl rfl), o⟩
          · exact .inr ⟨m', List.mem_cons.mpr (.inr held), Opens.back first.stage o⟩
        records := fun notAlone => by
          rcases first.records with ⟨o1, t1, l1⟩ |
            ⟨t1, l1, ⟨id, -, alone, -⟩ | ⟨id, version, ready, was, rfl, o1⟩⟩
          · rcases rest.records notAlone with ⟨o2, t2, l2⟩ |
              ⟨t2, l2, id, version, ready, was, within, o2⟩
            · exact .inl ⟨o2.trans o1, t2.trans t1, l2.trans l1⟩
            · exact
                .inr
                  ⟨t2, l2, id, version, first.stage ▸ ready, o1 ▸ was,
                    List.mem_cons_of_mem _ within, o2⟩
          · exact absurd alone (notAlone id)
          · rcases rest.records notAlone with ⟨o2, t2, l2⟩ | ⟨-, -, id', -, -, was', -, -⟩
            · exact
                .inr
                  ⟨t2.trans t1, l2.trans l1, id, version, ready, was, List.mem_cons_self ..,
                    o2.trans o1⟩
            · rw [o1] at was'
              cases was'
        watches := fun id h => by
          rcases rest.watches id h with h | ⟨m', held, o⟩
          · rcases first.watches id h with h | o
            · exact .inl h
            · exact .inr ⟨m, List.mem_cons.mpr (.inl rfl), o⟩
          · exact .inr ⟨m', List.mem_cons.mpr (.inr held), Opens.back first.stage o⟩
        turns := first.turns.trans rest.turns
        tables := first.tables.trans rest.tables
        keyed := fun keyed => rest.keyed (first.keyed keyed)
        awaits := fun a => rest.awaits (first.awaits a)
        unready := fun h => by
          obtain ⟨none1, e, he⟩ := first.unready h
          have h' : ∀ version, s1.stage ≠ .ready version := by
            rw [first.stage]
            exact h
          obtain ⟨none2, all⟩ := rest.unready h'
          refine ⟨by simp [none1, none2], fun sl held => ?_⟩
          rcases List.mem_cons.mp held with rfl | held
          · exact ⟨e, he⟩
          · exact all sl held }

/-! ## A line received -/

/-- How a line holds its call alone: it reads as a request object with this id, or a notification.
-/
theorem single_some {read : Except ExactJSON.ReadError Value} {asked : Option Id}
    (h : single read = some asked) :
    ∃ v method params, read = .ok v ∧ ExactJSON.RPC.request? v = some (asked, method, params) := by
  cases read with
  | error e => cases h
  | ok v =>
    cases hr : ExactJSON.RPC.request? v with
    | none => simp [single, hr] at h
    | some r =>
      obtain ⟨a, method, params⟩ := r
      simp [single, hr] at h
      subst h
      exact ⟨v, method, params, rfl, hr⟩

/-- A request object or notification, alone, is held so. -/
theorem single_request {v : Value} {asked : Option Id} {method : String} {params : Value}
    (h : ExactJSON.RPC.request? v = some (asked, method, params)) :
    single (.ok v) = some asked := by simp [single, h]

/-- **What a connection does with a line**: the handshake's call, alone, answered as `greet` answers
it, or the line handled (`handleLine`). -/
theorem received_line (s : State) (read : Except ExactJSON.ReadError Value) :
    (∃ asked m,
        single read = some asked ∧
          Calls Method.reader read = [m] ∧
          m.greets = true ∧
          step s (.received read) =
            ((greet s asked m).1,
              (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond)) ∨
      step s (.received read) = handleLine s read := by
  show
    (∃ asked m,
        single read = some asked ∧
          Calls Method.reader read = [m] ∧
          m.greets = true ∧
          received s read =
            ((greet s asked m).1,
              (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond)) ∨
      received s read = handleLine s read
  cases hs : single read with
  | none => exact .inr (by simp [received, hs])
  | some asked =>
    cases hc : Calls Method.reader read with
    | nil => exact .inr (by simp [received, hs, hc])
    | cons m rest =>
      cases rest with
      | cons m' rest' => exact .inr (by simp [received, hs, hc])
      | nil =>
        by_cases hg : m.greets = true
        · exact .inl ⟨asked, m, rfl, rfl, hg, by simp [received, hs, hc, hg]⟩
        · exact .inr (by simp [received, hs, hc, hg])

/-- **What a connection does with a line that is no handshake of its own**: each call handled in
turn, and then, unless a subscription answers it, its response, at once when every call answered,
or once the requests it performed answer, the line waiting for them. -/
theorem handleLine_cases (s : State) (read : Except ExactJSON.ReadError Value) :
    ∃ s' effects slots,
      HandledAll (single read) (s.nextTicket + maxAsks) (Calls Method.reader read) s s' effects
          slots ∧
        (slots.any Slot.streams = true ∧ handleLine s read = (s', effects) ∨
          slots.any Slot.streams = false ∧
            slots.any Slot.waits = true ∧
            handleLine s read = ({ s' with pending := { read, slots } :: s'.pending }, effects) ∨
          slots.any Slot.streams = false ∧
            slots.any Slot.waits = false ∧
            handleLine s read =
              (s',
                effects ++
                  (respondIn Method.reader read (slots.filterMap Slot.answer?)).toList.map
                    Effect.respond)) := by
  have facts :=
    handleCalls_handled (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)
  unfold handleLine
  generalize handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read) =
    handled at facts ⊢
  obtain ⟨s', effects, slots⟩ := handled
  refine ⟨s', effects, slots, facts, ?_⟩
  dsimp only
  cases st : slots.any Slot.streams with
  | true => exact .inl ⟨rfl, by simp⟩
  | false =>
    cases wt : slots.any Slot.waits with
    | true => exact .inr (.inl ⟨rfl, rfl, by simp⟩)
    | false => exact .inr (.inr ⟨rfl, rfl, by simp⟩)

/-! ## A line's response -/

/-- A slot once every request performed for it answered, with what `results` gives its ticket. -/
def Slot.settle (results : Nat → Api.Found × Shows) : Slot → Slot
  | .later t => .now (.ok ((results t).1, (results t).2))
  | slot => slot

theorem Slot.settle_fill (results : Nat → Api.Found × Shows) (t : Nat) (slot : Slot) :
    (slot.fill t (results t).1 (results t).2).settle results = slot.settle results := by
  cases slot with
  | later t' =>
    by_cases h : t' = t
    · subst h
      simp [Slot.fill, Slot.settle]
    · simp [Slot.fill, Slot.settle, h]
  | now a => rfl
  | stream => rfl

theorem fill_tickets (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ slots : List Slot,
      (slots.map (Slot.fill t found shows)).filterMap Slot.ticket? =
        (slots.filterMap Slot.ticket?).filter (· != t)
  | [] => rfl
  | slot :: slots => by
    have ih := fill_tickets t found shows slots
    cases slot with
    | later t' =>
      by_cases h : t' = t
      · subst h
        simp [List.filterMap_cons, Slot.fill, Slot.ticket?, ih]
      · simp [Slot.fill, Slot.ticket?, h, ih]
    | now a => simp [List.filterMap_cons, Slot.fill, Slot.ticket?, ih]
    | stream => simp [List.filterMap_cons, Slot.fill, Slot.ticket?, ih]

theorem waits_tickets :
    ∀ slots : List Slot, slots.any Slot.waits = true ↔ slots.filterMap Slot.ticket? ≠ []
  | [] => by simp
  | slot :: slots => by
    have ih := waits_tickets slots
    cases slot <;> simp [Slot.waits, Slot.ticket?, ih]

theorem no_tickets (slots : List Slot) (wt : slots.any Slot.waits = false) :
    slots.filterMap Slot.ticket? = [] := by
  cases h : slots.filterMap Slot.ticket? with
  | nil => rfl
  | cons x
    xs =>
    have waits :=
      (waits_tickets slots).mpr
        (by
          rw [h]; exact List.cons_ne_nil _ _)
    rw [wt] at waits
    cases waits

theorem streams_fill (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ slots : List Slot,
      (slots.map (Slot.fill t found shows)).any Slot.streams = slots.any Slot.streams
  | [] => rfl
  | slot :: slots => by
    have ih := streams_fill t found shows slots
    cases slot with
    | later t' => by_cases h : t' = t <;> simp [Slot.fill, Slot.streams, h, ih]
    | now a => simp [Slot.fill, Slot.streams, ih]
    | stream => simp [Slot.fill, Slot.streams]

theorem settle_quiet (results : Nat → Api.Found × Shows) :
    ∀ slots : List Slot, slots.any Slot.waits = false → slots.map (Slot.settle results) = slots
  | [] => fun _ => rfl
  | slot :: slots => fun h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨here, rest⟩ := h
    rw [List.map_cons, settle_quiet results slots rest]
    cases slot with
    | later t => simp [Slot.waits] at here
    | now a => rfl
    | stream => rfl

theorem holds_of_ticket {t : Nat} {read : Except ExactJSON.ReadError Value} {slots : List Slot}
    (h : t ∈ slots.filterMap Slot.ticket?) : Pending.holds t { read, slots } = true := by
  simp only [Pending.holds, List.any_eq_true]
  obtain ⟨slot, held, ticket⟩ := List.mem_filterMap.mp h
  refine ⟨slot, held, ?_⟩
  cases slot <;> simp_all [Slot.ticket?]

/-- **The responses a waiting line gets**, as the requests it performed answer, one at a time, in any
order of their tickets: none until the last answers, and then the one JSON-RPC gives the line,
each call answered with its slot's answer, a request's with what it found and shows. -/
theorem fold_answers (results : Nat → Api.Found × Shows) (read : Except ExactJSON.ReadError Value)
    (rest : List Pending) :
    ∀ (ts : List Nat) (σ : State) (slots : List Slot) (acc : List Value),
      (∃ version, σ.stage = .ready version) →
        σ.pending = { read, slots } :: rest →
        ts.Perm (slots.filterMap Slot.ticket?) →
        ts ≠ [] →
        slots.any Slot.streams = false →
        (slots.filterMap Slot.ticket?).Nodup →
        (ts.foldl
              (fun (acc : State × List Value) ticket =>
                ((step acc.1 (.answered (.call ticket) (results ticket).1 (results ticket).2)).1,
                  acc.2 ++
                    responses
                      (step acc.1
                          (.answered (.call ticket) (results ticket).1 (results ticket).2)).2))
              (σ, acc)).2 =
          acc ++
            (respondIn Method.reader read
                ((slots.map (Slot.settle results)).filterMap Slot.answer?)).toList
  | [], _, _, _, _, _, _, nonempty, _, _ => absurd rfl nonempty
  | t :: ts, σ, slots, acc, ⟨version, ready⟩, pending, perm, _, quiet, nodup => by
    have held : t ∈ slots.filterMap Slot.ticket? := perm.subset (List.mem_cons.mpr (.inl rfl))
    have holds := holds_of_ticket (read := read) held
    have erased :
      ts.Perm ((slots.map (Slot.fill t (results t).1 (results t).2)).filterMap Slot.ticket?) := by
      rw [fill_tickets, ← nodup.erase_eq_filter]
      simpa using perm.erase t
    have settled :
      (slots.map (Slot.fill t (results t).1 (results t).2)).map (Slot.settle results) =
        slots.map (Slot.settle results) := by
      rw [List.map_map]
      exact List.map_congr_left fun slot _ => Slot.settle_fill results t slot
    rw [List.foldl_cons]
    cases wt : (slots.map (Slot.fill t (results t).1 (results t).2)).any Slot.waits with
    | true =>
      have stepped :
        step σ (.answered (.call t) (results t).1 (results t).2) =
          ({ σ with
              pending :=
                { read, slots := slots.map (Slot.fill t (results t).1 (results t).2) } :: rest },
            []) := by
        simp [step, State.phase, ready, pending, answerLine, holds, wt]
      rw [stepped]
      have more :=
        fold_answers results read rest ts
          { σ with
            pending :=
              { read, slots := slots.map (Slot.fill t (results t).1 (results t).2) } :: rest }
          (slots.map (Slot.fill t (results t).1 (results t).2)) (acc ++ responses [])
          ⟨version, ready⟩ rfl erased
          (fun h => by
            subst h
            exact (waits_tickets _).mp wt (List.Perm.nil_eq erased).symm)
          (by
            rw [streams_fill]; exact quiet)
          (by
            rw [fill_tickets]; exact nodup.filter _)
      rw [more, settled]
      simp [responses]
    | false =>
      have stepped :
        step σ (.answered (.call t) (results t).1 (results t).2) =
          ({ σ with pending := rest },
            (Pending.response
                  { read, slots := slots.map (Slot.fill t (results t).1 (results t).2) }).toList.map
              Effect.respond) := by
        simp [step, State.phase, ready, pending, answerLine, holds, wt]
      rw [stepped]
      have none : ts = [] := by
        have empty := no_tickets _ wt
        rw [empty] at erased
        exact List.Perm.eq_nil erased
      subst none
      simp only [List.foldl_nil, responses_respond, Pending.response]
      rw [← settle_quiet results _ wt, settled]

/-- **A line performs at most `maxAsks` requests.** -/
theorem received_asks (s : State) (read : Except ExactJSON.ReadError Value) :
    (tickets (step s (.received read)).2).length ≤ maxAsks := by
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · rw [hstep, tickets_respond]
    simp
  · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
    have asked : (tickets effects).length ≤ maxAsks := by
      rw [facts.tickets, facts.range, List.length_range']
      have := facts.bound
      have := facts.grows
      omega
    rw [hstep]
    rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact asked
    · exact asked
    · rw [tickets_append, tickets_respond, List.append_nil]
      exact asked

/-! ## The handshake -/

/-- **The handshake's answers**: `initialize`, a request, before anything else, with a clean name
and a version `serve` speaks, chooses the version and keeps the name, its result the welcome;
`initialized`, a notification, after it, makes the connection ready; anything else is refused and
changes nothing. -/
theorem greet_cases (s : State) (asked : Option Id) (m : Method) :
    (∃ capabilities info version id,
        m = .initialize capabilities info version ∧
          asked = some id ∧
          s.stage = .fresh ∧
          cleanName info.name = true ∧
          version ∈ versions ∧
          greet s asked m =
            ({ s with
                stage := .negotiated version, clientName := info.name },
              .ok (welcome version Terminal.Mediation.versionNumber Session.Build.number))) ∨
      (∃ version,
        m = .initialized ∧
          asked = none ∧
          s.stage = .negotiated version ∧
          greet s asked m = ({ s with stage := .ready version }, .ok .null)) ∨
      ∃ e, greet s asked m = (s, .error e) := by
  cases m
  case «initialize» capabilities info version =>
    cases asked with
    | none => exact .inr (.inr ⟨refused alone, rfl⟩)
    | some id =>
      cases stage : s.stage with
      | fresh =>
        by_cases clean : cleanName info.name = true
        · by_cases spoken : version ∈ versions
          · refine .inl ⟨capabilities, info, version, id, rfl, rfl, rfl, clean, spoken, ?_⟩
            simp only [greet, State.phase, stage, clean, spoken, ↓reduceIte, toValue_welcome,
              welcome]
          · exact
              .inr
                (.inr
                  ⟨unsupported, by
                    simp only [greet, State.phase, stage, clean, spoken, ↓reduceIte]⟩)
        · exact
            .inr
              (.inr
                ⟨ExactJSON.RPC.invalidParams unclean, by
                  simp only [greet, State.phase, stage, clean, Bool.false_eq_true, ↓reduceIte]⟩)
      | negotiated v =>
        exact .inr (.inr ⟨refused alreadyInitialized, by simp only [greet, State.phase, stage]⟩)
      | ready v =>
        exact .inr (.inr ⟨refused alreadyInitialized, by simp only [greet, State.phase, stage]⟩)
  case initialized =>
    cases asked with
    | some id => exact .inr (.inr ⟨refused alone, rfl⟩)
    | none =>
      cases stage : s.stage with
      | negotiated v =>
        exact .inr (.inl ⟨v, rfl, rfl, rfl, by simp only [greet, State.phase, stage]⟩)
      | fresh => exact .inr (.inr ⟨notInitialized, by simp only [greet, State.phase, stage]⟩)
      | ready v => exact .inr (.inr ⟨notInitialized, by simp only [greet, State.phase, stage]⟩)
  all_goals exact .inr (.inr ⟨notInitialized, rfl⟩)

/-- **A line keeps a connection's turns**: the handshake's call, which makes a connection ready
or leaves it so, changes none, and the calls of any other line keep them (`Handled.turns`). -/
theorem received_turned (s : State) (read : Except ExactJSON.ReadError Value) :
    Turned s (step s (.received read)).1 := by
  rcases received_line s read with ⟨asked, m, -, -, -, h⟩ | h
  · rw [h]
    rcases greet_cases s asked m with ⟨_, _, _, _, -, -, fresh, -, -, g⟩ | ⟨_, -, -, was, g⟩ |
        ⟨_, g⟩ <;>
      rw [g]
    · exact
        Turned.of rfl rfl
          (fun _ h => by
            rw [fresh] at h; cases h)
          rfl rfl rfl
    · exact
        Turned.of rfl rfl
          (fun _ h => by
            rw [was] at h; cases h)
          rfl rfl rfl
    · exact Turned.refl s
  · rw [h]
    obtain ⟨s', effects, slots, handled, cases⟩ := handleLine_cases s read
    rcases cases with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> rw [h']
    · exact handled.turns
    · exact handled.turns.trans (Turned.of rfl rfl (fun _ h => h) rfl rfl rfl)
    · exact handled.turns

/-- **A line keeps a connection's tables**: the handshake's call changes no watch, and the calls of
any other line keep each table's latest grid and what passed (`Handled.tables`). -/
theorem received_tabled (s : State) (read : Except ExactJSON.ReadError Value) :
    Tabled s (step s (.received read)).1 := by
  rcases received_line s read with ⟨asked, m, -, -, -, h⟩ | h
  · rw [h]
    rcases greet_cases s asked m with ⟨_, _, _, _, -, -, -, -, -, g⟩ | ⟨_, -, -, -, g⟩ | ⟨_, g⟩ <;>
      rw [g]
    · exact Tabled.of rfl
    · exact Tabled.of rfl
    · exact Tabled.refl s
  · rw [h]
    obtain ⟨s', effects, slots, handled, cases⟩ := handleLine_cases s read
    rcases cases with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> rw [h']
    · exact handled.tables
    · exact handled.tables.trans (Tabled.of rfl)
    · exact handled.tables

/-- **A line keeps no two watches under one id**: the handshake's call changes no watch, and the
calls of any other line keep them so (`Handled.keyed`). -/
theorem received_keyed (s : State) (read : Except ExactJSON.ReadError Value) (keyed : Keyed s) :
    Keyed (step s (.received read)).1 := by
  rcases received_line s read with ⟨asked, m, -, -, -, h⟩ | h
  · rw [h]
    rcases greet_cases s asked m with ⟨_, _, _, _, -, -, -, -, -, g⟩ | ⟨_, -, -, -, g⟩ | ⟨_, g⟩ <;>
      rw [g] <;>
      exact keyed
  · rw [h]
    obtain ⟨s', effects, slots, handled, cases⟩ := handleLine_cases s read
    rcases cases with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> rw [h'] <;> exact handled.keyed keyed

/-- A screen's or a history's look keeps no two watches under one id. -/
theorem Keyed.watched {s : State} (keyed : Keyed s) (id : Id) (screen : Screen) (left : Log Line) :
    Keyed (Serve.watched s id screen left).1 := by
  unfold Serve.watched
  split
  all_goals
    first
    | exact keyed.set
    | exact keyed

/-- A table's look keeps no two watches under one id. -/
theorem Keyed.tabled {s : State} (keyed : Keyed s) (id : Id) (look : Table.Look) :
    Keyed (Serve.tabled s id look).1 := by
  unfold Serve.tabled
  split
  all_goals
    first
    | exact keyed.set
    | exact keyed

/-- A free writer's update keeps no two watches under one id. -/
theorem Keyed.flushed {s : State} (keyed : Keyed s) (id : Id) : Keyed (Serve.flushed s id).1 := by
  unfold Serve.flushed
  split
  all_goals
    first
    | exact keyed.set
    | exact keyed
    |
      split <;>
        first
        | exact keyed.set
        | exact keyed

/-- A watch's end keeps no two watches under one id. -/
theorem Keyed.unwatched {s : State} (keyed : Keyed s) (id : Id) (found : Api.Found)
    (said : Log String) : Keyed (Serve.unwatched s id found said).1 := by
  unfold Serve.unwatched
  split
  all_goals
    first
    | exact Keyed.drop rfl keyed
    | exact keyed

/-- A read of an attach's connection keeps no two watches under one id. -/
theorem Keyed.streamed {s : State} (keyed : Keyed s) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    Keyed (Serve.streamed s id readOnly link dec pending bytes said).1 := by
  simp only [Serve.streamed]
  split
  · exact Keyed.drop rfl keyed
  · split
    · exact Keyed.drop rfl keyed
    · exact keyed.set

/-- A read of an attach's or a table's connection, as a connection takes it, keeps no two watches
under one id. -/
theorem Keyed.readAttach {s : State} (keyed : Keyed s) (id : Id) (bytes : List UInt8)
    (said : Log String) : Keyed (Serve.readAttach s id bytes said).1 := by
  unfold Serve.readAttach
  split
  · exact keyed.streamed _ _ _ _ _ _ _
  · exact keyed.streamed _ _ _ _ _ _ _
  · exact keyed.set
  · split <;> exact keyed.set
  · exact keyed

/-- A conversation's parting keeps no two watches under one id. -/
theorem Keyed.parted {s : State} (keyed : Keyed s) (id : Id) (last : Option Table.Look) :
    Keyed (Serve.parted s id last).1 := by
  unfold Serve.parted
  split
  all_goals
    first
    | exact keyed.set
    | exact keyed
    | split <;> exact keyed.set

/-- A host's answer keeps no two watches under one id. -/
theorem Keyed.replied {s : State} (keyed : Keyed s) (id : Id)
    (answer : Except ExactJSON.RPC.Error Value) : Keyed (Serve.replied s id answer).1 := by
  unfold Serve.replied
  split
  · split
    · exact keyed.set
    · exact keyed
  · exact keyed

/-- **Every event keeps no two watches under one id.** -/
theorem Keyed.step {s : State} (keyed : Keyed s) (ev : Event) : Keyed (Serve.step s ev).1 := by
  cases ev with
  | received read => exact received_keyed s read keyed
  | ended => exact keyed
  | answered asker found shows =>
    cases asker <;> simp only [Serve.step] <;> split <;> (try split) <;> exact keyed
  | opened id records =>
    simp only [Serve.step]
    split
    · split <;> exact keyed
    · exact keyed
  | sampled records =>
    simp only [Serve.step]
    split
    · split <;> exact keyed
    · exact keyed
  | writable =>
    simp only [Serve.step]
    split <;> exact keyed
  | watched id screen left => exact keyed.watched id screen left
  | tabled id look => exact keyed.tabled id look
  | flush id => exact keyed.flushed id
  | unwatched id found said => exact keyed.unwatched id found said
  | read id bytes said => exact keyed.readAttach id bytes said
  | parted id last => exact keyed.parted id last
  | replied id answer => exact keyed.replied id answer

/-- **At every state a connection reaches, no two of its watches share an id**: a watch is asked
for only under an id it holds none under. -/
theorem keyed_reached : Reached State.init step Keyed := by
  intro evs
  suffices kept : ∀ s, Keyed s → Keyed (evs.foldl (fun s ev => (step s ev).1) s) from
    kept State.init ⟨List.nodup_nil, Nat.zero_le _⟩
  induction evs with
  | nil => exact fun _ keyed => keyed
  | cons ev rest ih => exact fun s keyed => ih _ (keyed.step ev)

/-- **A line keeps a connection's bridges within the cap**: the handshake's call changes no watch,
and the calls of any other line keep them within it (`Handled.awaits`). -/
theorem received_awaits (s : State) (read : Except ExactJSON.ReadError Value) (awaits : Awaits s) :
    Awaits (step s (.received read)).1 := by
  rcases received_line s read with ⟨asked, m, -, -, -, h⟩ | h
  · rw [h]
    rcases greet_cases s asked m with ⟨_, _, _, _, -, -, -, -, -, g⟩ | ⟨_, -, -, -, g⟩ | ⟨_, g⟩ <;>
      rw [g] <;>
      exact Awaits.of rfl awaits
  · rw [h]
    obtain ⟨s', effects, slots, handled, cases⟩ := handleLine_cases s read
    rcases cases with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> rw [h']
    · exact handled.awaits awaits
    · exact Awaits.of rfl (handled.awaits awaits)
    · exact handled.awaits awaits

/-- The call a line holds alone: the method and params of its request object or notification, which
`Method.reader` reads as the call. -/
theorem single_call {read : Except ExactJSON.ReadError Value} {asked : Option Id} {m : Method}
    (hs : single read = some asked) (hc : Calls Method.reader read = [m]) :
    ∃ v method params,
      read = .ok v ∧
        ExactJSON.RPC.request? v = some (asked, method, params) ∧
        Method.reader.fromValue? (.table #[(method, params)]) = .ok m ∧ method = m.name := by
  obtain ⟨v, method, params, rfl, hr⟩ := single_some hs
  rw [Calls_request Method.reader hr] at hc
  cases hm : Method.reader.fromValue? (.table #[(method, params)]) with
  | error e => simp only [hm, reduceCtorEq] at hc
  | ok m' =>
    simp only [hm, List.cons.injEq, and_true] at hc
    subst hc
    exact ⟨v, method, params, rfl, hr, hm, Method.reader_name hm⟩

/-- Whether an event is a line. -/
theorem event_line (ev : Event) : (∃ read, ev = .received read) ∨ ∀ read, ev ≠ .received read := by
  cases ev <;> simp

/-! ## What a connection writes -/

theorem no_results {slots : List Slot} (errors : ∀ slot ∈ slots, ∃ e, slot = .now (.error e))
    (x : Value) : .ok x ∉ slots.filterMap Slot.answer? := by
  intro held
  obtain ⟨slot, within, answer⟩ := List.mem_filterMap.mp held
  obtain ⟨e, rfl⟩ := errors slot within
  simp [Slot.answer?] at answer

theorem answers_result {slots : List Slot} {x : Value}
    (held : .ok x ∈ slots.filterMap Slot.answer?) : ∃ found shows, x = result found shows := by
  obtain ⟨slot, -, answer⟩ := List.mem_filterMap.mp held
  cases slot with
  | now a =>
    obtain e | ⟨found, shows⟩ := a
    · simp [Slot.answer?] at answer
    · simp only [Slot.answer?, Option.some.injEq, Except.ok.injEq] at answer
      exact ⟨found, shows, answer.symm⟩
  | later t => simp [Slot.answer?] at answer
  | stream => simp [Slot.answer?] at answer

/-- What answering a performed request writes: the responses of lines whose calls all answered,
each result the result of what a request found. -/
theorem answerLine_effects (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ (pending : List Pending),
      ∀ e ∈ (answerLine t found shows pending).2,
        ∃ r, e = .respond r ∧ ∀ x ∈ results r, ∃ f sh, x = result f sh
  | [] => fun _ h => by cases h
  | p :: rest => by
    unfold answerLine
    split
    · dsimp only
      split
      · intro e h
        cases h
      · intro e h
        simp only [List.mem_map, Option.mem_toList] at h
        obtain ⟨r, hr, rfl⟩ := h
        refine ⟨r, rfl, fun x within => ?_⟩
        exact answers_result (respondIn_results Method.reader _ _ hr x within)
    · exact answerLine_effects t found shows rest

/-- What a watch's look writes: the result of the request that asked for it. -/
theorem watched_effects (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    ∀ e ∈ (watched s id screen left).2, ∃ found shows, e = .answer id (result found shows) := by
  unfold watched
  split
  all_goals simp only [List.mem_singleton, List.not_mem_nil, false_imp_iff, implies_true]
  all_goals
    intro e sent
    exact ⟨_, _, sent⟩

/-- An update of an attach's stream names its subscription, closed or not. -/
theorem output_update_names (id : Id) (bytes : List UInt8) (closed : Option Result) :
    member? "subscription" (Output.update id bytes closed) = some id.value := by
  cases closed <;> simp [Output.update, toValue_output, Output.json, member?, optional, List.lookup]

/-- The controls a link awaits, settled, are answers of controls. -/
theorem settle_replies (link : Link) : ∀ e ∈ link.settle, ∃ key heard, e = .reply key heard := by
  intro e held
  cases link <;> simp only [Link.settle, Far.lost, List.mem_map] at held <;>
    obtain ⟨_, -, rfl⟩ := held <;>
    exact ⟨_, _, rfl⟩

/-- What a read writes of the controls a link awaits: answers of controls, and an `info` that
covers those whose frames went after the ones it confirmed. -/
theorem heard_effects (done : Value) (key : Id) (ms : List Session.Wire.Msg) (link : Link) :
    ∀ e ∈ (link.heard done key ms).2,
      (∃ n heard, e = .reply n heard) ∨ e = .relay key none [.info] := by
  cases link with
  | near near =>
    simp only [Link.heard]
    split
    · split
      · intro e held
        rcases List.mem_append.mp held with replied | refenced
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp replied
          exact .inl ⟨_, _, rfl⟩
        · exact .inr (List.mem_singleton.mp refenced)
      · intro e held
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp held
        exact .inl ⟨_, _, rfl⟩
    · split
      · intro e held
        cases held
      · intro e held
        cases held
  | far far =>
    intro e held
    cases held

/-- A read writes nothing of a link that awaits nothing. -/
theorem heard_quiet (done : Value) (key : Id) (ms : List Session.Wire.Msg) :
    ∀ {link : Link}, link.settle = [] → (link.heard done key ms).2 = []
  | .near near, settled => by
    simp only [Link.settle, List.map_eq_nil_iff, List.append_eq_nil_iff] at settled
    simp only [Link.heard, settled.1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  | .far far, _ => rfl

/-- A read that relays an `info` for a link's controls reads a link that awaits some. -/
theorem heard_relay {done : Value} {key k : Id} {ms : List Session.Wire.Msg} {link : Link}
    {asker : Option Id} {messages : List Session.Wire.Msg}
    (held : Effect.relay k asker messages ∈ (link.heard done key ms).2) : link.settle ≠ [] :=
  fun settled => by
  rw [heard_quiet done key ms settled] at held
  cases held

/-- What a host's answer writes of the controls its bridge awaits: answers of controls. -/
theorem hear_replies (done : Value) (far : Far) (answer : Except ExactJSON.RPC.Error Value) :
    ∀ e ∈ (Far.hear done far answer).2, ∃ key heard, e = .reply key heard := by
  unfold Far.hear
  split
  · simp
  · split <;> simp

/-- What a read of an attach's connection writes: the answers of the controls its link awaited,
an `info` that covers those whose frames went after the ones it confirmed, and the stream's
updates, each naming the attach. -/
theorem streamed_effects (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    ∀ e ∈ (streamed s id readOnly link dec pending bytes said).2,
      (∃ params,
          e = .notify "session/output" params ∧ member? "subscription" params = some id.value) ∨
        (∃ key heard, e = .reply key heard) ∨ e = .relay id none [.info] := by
  simp only [streamed]
  split
  · intro e sent
    rcases List.mem_append.mp sent with settled | sent
    · exact .inr (.inl (settle_replies link e settled))
    · exact .inl ⟨_, List.mem_singleton.mp sent, output_update_names _ _ _⟩
  · split
    · intro e sent
      rcases List.mem_append.mp sent with sent | sent
      · rcases List.mem_append.mp sent with heard | settled
        · exact .inr (heard_effects _ _ _ _ e heard)
        · exact .inr (.inl (settle_replies _ e settled))
      · exact .inl ⟨_, List.mem_singleton.mp sent, output_update_names _ _ _⟩
    · exact fun e sent => .inr (heard_effects _ _ _ _ e sent)

/-- A read of an attach's connection relays only to the attach, and only for a link that awaits
some control. -/
theorem streamed_relay {s : State} {id : Id} {readOnly : Bool} {link : Link}
    {dec : Session.Wire.Decoder} {pending bytes : List UInt8} {said : Log String} {k : Id}
    {asker : Option Id} {messages : List Session.Wire.Msg}
    (held :
      Effect.relay k asker messages ∈ (streamed s id readOnly link dec pending bytes said).2) :
    link.settle ≠ [] := by
  simp only [streamed] at held
  split at held
  · rcases List.mem_append.mp held with settled | sent
    · obtain ⟨_, _, same⟩ := settle_replies link _ settled
      cases same
    · cases List.mem_singleton.mp sent
  · split at held
    · rcases List.mem_append.mp held with sent | sent
      · rcases List.mem_append.mp sent with heard | settled
        · exact heard_relay heard
        · obtain ⟨_, _, same⟩ := settle_replies _ _ settled
          cases same
      · cases List.mem_singleton.mp sent
    · exact heard_relay held

/-- What a read of an attach's or a table's connection, as a connection takes it, writes: an
attach's first answers its request `done`, and each writes the answers of the controls its link
awaited and an `info` that covers those whose frames went after the ones it confirmed, and an
attach's the stream's updates, each naming the attach. -/
theorem read_effects (s : State) (id : Id) (bytes : List UInt8) (said : Log String) :
    ∀ e ∈ (readAttach s id bytes said).2,
      e = .answer id (result .done {}) ∨
        (∃ params,
          e = .notify "session/output" params ∧ member? "subscription" params = some id.value) ∨
        (∃ key heard, e = .reply key heard) ∨ e = .relay id none [.info] := by
  unfold readAttach
  split
  · simp only [List.mem_cons]
    rintro e (sent | sent)
    · exact .inl sent
    · exact .inr (streamed_effects s id _ _ {} [] bytes said e sent)
  · intro e sent
    exact .inr (streamed_effects s id _ _ _ _ bytes said e sent)
  · simp
  · split
    · exact fun e sent => .inr (.inr (.inl (settle_replies _ e sent)))
    · exact fun e sent => .inr (.inr (heard_effects _ _ _ _ e sent))
  · simp

/-- A read of an attach's connection notifies only of an attach the connection holds. -/
theorem read_holds (s : State) (id : Id) (bytes : List UInt8) (said : Log String) (method : String)
    (params : Value) (sends : Effect.notify method params ∈ (readAttach s id bytes said).2) :
    (∃ readOnly host, s.watching id = some (.attaching readOnly host)) ∨
      ∃ readOnly decoder pending link,
        s.watching id = some (.stream readOnly decoder pending link) := by
  unfold readAttach at sends
  split at sends
  · rename_i readOnly host _ holds
    exact .inl ⟨readOnly, host, holds⟩
  · rename_i readOnly decoder pending link _ holds
    exact .inr ⟨readOnly, decoder, pending, link, holds⟩
  · simp at sends
  · exfalso
    split at sends
    · obtain ⟨_, _, same⟩ := settle_replies _ _ sends
      cases same
    · rcases heard_effects _ _ _ _ _ sends with ⟨_, _, same⟩ | same <;> cases same
  · simp at sends

/-- **A read relays only to the attach or the table it reads, open and writable**: its `info`
covers the controls of a link that awaits some, and only a writable one does (`Awaits`). -/
theorem read_relays (s : State) (awaits : Awaits s) (id : Id) (bytes : List UInt8)
    (said : Log String) :
    ∀ e ∈ (readAttach s id bytes said).2,
      ∀ key asker messages,
        (e = .relay key asker messages ∨ e = .forward key asker messages) → Relays s key := by
  intro e held key asker messages relayed
  rcases relayed with rfl | rfl
  · have named : key = id := by
      rcases read_effects s id bytes said _ held with same | ⟨_, same, -⟩ | ⟨_, _, same⟩ | same
      all_goals
        first
        | (cases same; done)
        | (simp only [Effect.relay.injEq] at same; exact same.1)
    subst named
    unfold readAttach at held
    split at held
    · rename_i _ host _ _
      rcases List.mem_cons.mp held with same | held
      · cases same
      · exact absurd (Link.fresh_settle host) (streamed_relay held)
    · rename_i readOnly dec pending link _ holds
      have awaiting := streamed_relay held
      cases readOnly with
      | false => exact .inl ⟨dec, pending, link, holds⟩
      | true => exact (awaiting (((awaits _ _ holds).of rfl rfl).2 rfl)).elim
    · cases held
    · rename_i readOnly version told latest pending dec link _ holds
      split at held
      · obtain ⟨_, _, same⟩ := settle_replies _ _ held
        cases same
      · have awaiting := heard_relay held
        cases readOnly with
        | false => exact .inr ⟨version, told, latest, pending, dec, link, holds⟩
        | true => exact (awaiting (((awaits _ _ holds).of rfl rfl).2 rfl)).elim
    · cases held
  · rcases read_effects s id bytes said _ held with same | ⟨_, same, -⟩ | ⟨_, _, same⟩ | same <;>
      cases same

/-- A table's look sets the table it finds and queues its turn, and nothing else. -/
theorem tabled_eq (s : State) (id : Id) (look : Table.Look) :
    ∃ ws qs,
      (tabled s id look).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold tabled
  split
  all_goals exact ⟨_, _, rfl⟩

/-- A table's look holds a watch under an id exactly where the connection held one. -/
theorem tabled_watching (s : State) (id : Id) (look : Table.Look) (key : Id) :
    ((tabled s id look).1.watching key).isSome = (s.watching key).isSome := by
  unfold tabled
  split
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rfl

/-- What a table's look writes: at most the answer `done` to the request that asked for it. -/
theorem tabled_effects (s : State) (id : Id) (look : Table.Look) :
    ∀ e ∈ (tabled s id look).2, e = .answer id (result .done {}) := by
  unfold tabled
  split <;> simp

/-- A parting changes only the watches and the turns. -/
theorem parted_eq (s : State) (id : Id) (last : Option Table.Look) :
    ∃ ws qs,
      (parted s id last).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold parted
  split
  · split <;> exact ⟨_, _, rfl⟩
  · split <;> exact ⟨_, _, rfl⟩
  all_goals exact ⟨_, _, rfl⟩

/-- A parting holds a watch under an id exactly where the connection held one. -/
theorem parted_watching (s : State) (id : Id) (last : Option Table.Look) (key : Id) :
    ((parted s id last).1.watching key).isSome = (s.watching key).isSome := by
  unfold parted
  split
  · split <;> (simp only [queueTurn_watching]; rw [setWatch_watching]; split <;> simp)
  · split <;> (simp only [queueTurn_watching]; rw [setWatch_watching]; split <;> simp)
  all_goals
    first
    | (dsimp only; rw [setWatch_watching]; split <;> simp)
    | rfl

/-- What a parting writes: at most the answer `done` to the request of a table not answered yet,
and the answers of the controls an open one's bridge awaited. -/
theorem parted_effects (s : State) (id : Id) (last : Option Table.Look) :
    ∀ e ∈ (parted s id last).2,
      e = .answer id (result .done {}) ∨ ∃ key heard, e = .reply key heard := by
  unfold parted
  split
  · split <;> simp
  · split <;> exact fun e held => .inr (settle_replies _ e held)
  · simp
  · exact fun e held => .inr (settle_replies _ e held)
  · simp

/-- A host's answer sets the watch it is of, and nothing else. -/
theorem replied_eq (s : State) (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    ∃ ws, (replied s id answer).1 = { s with watches := ws } := by
  unfold replied
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨s.watches, rfl⟩
  · exact ⟨s.watches, rfl⟩

/-- A host's answer holds a watch under an id exactly where the connection held one. -/
theorem replied_watching (s : State) (id : Id) (answer : Except ExactJSON.RPC.Error Value)
    (key : Id) : ((replied s id answer).1.watching key).isSome = (s.watching key).isSome := by
  unfold replied
  split
  · split
    · rw [setWatch_watching]; split <;> simp
    · rfl
  · rfl

/-- What a host's answer writes: the answers of the controls it answers. -/
theorem replied_effects (s : State) (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    ∀ e ∈ (replied s id answer).2, ∃ key heard, e = .reply key heard := by
  unfold replied
  split
  · split
    · exact hear_replies _ _ _
    · simp
  · simp

/-- **What an event other than a line does to a connection**: its handshake, its subscription and
its client stay as they were, and it holds no watch it did not hold. -/
theorem other_state (s : State) (ev : Event) (notLine : ∀ read, ev ≠ .received read) :
    (step s ev).1.stage = s.stage ∧
      (step s ev).1.open? = s.open? ∧
      (step s ev).1.clientName = s.clientName ∧
      ∀ id, ((step s ev).1.watching id).isSome → (s.watching id).isSome := by
  cases ev with
  | received read => exact absurd rfl (notLine read)
  | ended => exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | answered asker found shows =>
    cases asker <;> simp only [step] <;> split <;> (try split) <;>
      exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | opened id records =>
    simp only [step]
    split
    · split <;> exact ⟨rfl, rfl, rfl, fun _ h => h⟩
    · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | sampled records =>
    simp only [step]
    split
    · split <;> exact ⟨rfl, rfl, rfl, fun _ h => h⟩
    · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | writable =>
    simp only [step]
    split <;> exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | watched id screen left =>
    obtain ⟨ws, qs, h⟩ := watched_eq s id screen left
    refine ⟨?_, ?_, ?_, fun key held => ?_⟩
    · show (watched s id screen left).1.stage = s.stage
      rw [h]
    · show (watched s id screen left).1.open? = s.open?
      rw [h]
    · show (watched s id screen left).1.clientName = s.clientName
      rw [h]
    · rw [← watched_watching s id screen left key]
      exact held
  | flush id =>
    obtain ⟨ws, qs, h⟩ := flushed_eq s id
    refine ⟨?_, ?_, ?_, fun key held => ?_⟩
    · show (flushed s id).1.stage = s.stage
      rw [h]
    · show (flushed s id).1.open? = s.open?
      rw [h]
    · show (flushed s id).1.clientName = s.clientName
      rw [h]
    · rw [← flushed_watching s id key]
      exact held
  | unwatched id found said =>
    obtain ⟨ws, qs, h⟩ := unwatched_eq s id found said
    refine ⟨?_, ?_, ?_, fun key held => unwatched_watching s id found said key held⟩
    · show (unwatched s id found said).1.stage = s.stage
      rw [h]
    · show (unwatched s id found said).1.open? = s.open?
      rw [h]
    · show (unwatched s id found said).1.clientName = s.clientName
      rw [h]
  | read id bytes said =>
    obtain ⟨ws, qs, h⟩ := readAttach_eq s id bytes said
    refine ⟨?_, ?_, ?_, fun key held => read_watching s id bytes said key held⟩
    · show (readAttach s id bytes said).1.stage = s.stage
      rw [h]
    · show (readAttach s id bytes said).1.open? = s.open?
      rw [h]
    · show (readAttach s id bytes said).1.clientName = s.clientName
      rw [h]
  | tabled id look =>
    obtain ⟨ws, qs, h⟩ := tabled_eq s id look
    refine ⟨?_, ?_, ?_, fun key held => ?_⟩
    · show (tabled s id look).1.stage = s.stage
      rw [h]
    · show (tabled s id look).1.open? = s.open?
      rw [h]
    · show (tabled s id look).1.clientName = s.clientName
      rw [h]
    · rw [← tabled_watching s id look key]
      exact held
  | parted id last =>
    obtain ⟨ws, qs, h⟩ := parted_eq s id last
    refine ⟨?_, ?_, ?_, fun key held => ?_⟩
    · show (parted s id last).1.stage = s.stage
      rw [h]
    · show (parted s id last).1.open? = s.open?
      rw [h]
    · show (parted s id last).1.clientName = s.clientName
      rw [h]
    · rw [← parted_watching s id last key]
      exact held
  | replied id answer =>
    obtain ⟨ws, h⟩ := replied_eq s id answer
    refine ⟨?_, ?_, ?_, fun key held => ?_⟩
    · show (replied s id answer).1.stage = s.stage
      rw [h]
    · show (replied s id answer).1.open? = s.open?
      rw [h]
    · show (replied s id answer).1.clientName = s.clientName
      rw [h]
    · rw [← replied_watching s id answer key]
      exact held

/-- What an event `ev` other than a line or a performed request's answer may write. -/
def Told (ev : Event) (e : Effect) : Prop :=
  (∃ id r, e = .answer id r) ∨
    (∃ method params, e = .notify method params) ∨
    (∃ id heard, e = .reply id heard) ∨
    ∃ id bytes said, ev = .read id bytes said ∧ e = .relay id none [.info]

theorem told_one {ev : Event} {e x : Effect} (held : e ∈ [x]) (told : Told ev x) : Told ev e := by
  rw [List.mem_singleton.mp held]
  exact told

theorem told_settled {ev : Event} {e : Effect} {link : Link} {rest : List Effect}
    (held : e ∈ link.settle ++ rest) (told : ∀ x ∈ rest, Told ev x) : Told ev e := by
  rcases List.mem_append.mp held with settled | held
  · exact .inr (.inr (.inl (settle_replies link e settled)))
  · exact told e held

/-- **What an event other than a line or a performed request's answer writes**: answers to
subscriptions' requests, notifications, answers of controls their daemon or their host confirmed or
did not, and, of a read, an `info` relayed to the attach or the table it reads; never a response, a
performance or a forward. -/
theorem other_effects (s : State) (ev : Event) (notLine : ∀ read, ev ≠ .received read)
    (notCall : ∀ t found shows, ev ≠ .answered (.call t) found shows) :
    ∀ e ∈ (step s ev).2, Told ev e := by
  intro e held
  cases ev with
  | received read => exact absurd rfl (notLine read)
  | ended =>
    simp only [step] at held
    cases held
  | answered asker found shows =>
    cases asker with
    | call t => exact absurd rfl (notCall t found shows)
    | stream id =>
      simp only [step] at held
      split at held
      · split at held
        · exact told_one held (.inl ⟨_, _, rfl⟩)
        · cases held
      · cases held
  | opened id records =>
    simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held
  | sampled records =>
    simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held
  | writable =>
    simp only [step] at held
    split at held
    · split at held
      · cases held
      · exact told_one held (.inr (.inl ⟨_, _, rfl⟩))
    · cases held
  | watched id screen
    left =>
    obtain ⟨found, shows, rfl⟩ := watched_effects s id screen left e held
    exact .inl ⟨_, _, rfl⟩
  | flush id =>
    simp only [step, flushed] at held
    split at held
    all_goals
      first
      | (cases held; done)
      | ( split at held
          · cases held
          · exact told_one held (.inr (.inl ⟨_, _, rfl⟩)))
  | unwatched id found said =>
    simp only [step, unwatched] at held
    split at held
    all_goals
      first
      | (cases held; done)
      | exact told_one held (.inl ⟨_, _, rfl⟩)
      | exact told_one held (.inr (.inl ⟨_, _, rfl⟩))
      | exact told_settled held fun x within => told_one within (.inr (.inl ⟨_, _, rfl⟩))
  | read id bytes
    said =>
    rcases read_effects s id bytes said e held with rfl | ⟨params, rfl, -⟩ | replies | rfl
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inr (.inr (.inl replies))
    · exact .inr (.inr (.inr ⟨id, bytes, said, rfl, rfl⟩))
  | tabled id grid =>
    obtain rfl := tabled_effects s id grid e held
    exact .inl ⟨_, _, rfl⟩
  | parted id last =>
    rcases parted_effects s id last e held with rfl | replies
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr (.inr (.inl replies))
  | replied id answer => exact .inr (.inr (.inl (replied_effects s id answer e held)))

/-- **Before it is ready, an event other than a line does nothing.** -/
theorem others_unready (s : State) (ev : Event) (unready : ∀ version, s.phase ≠ .ready version)
    (notLine : ∀ read, ev ≠ .received read) : (step s ev).2 = [] := by
  cases ev with
  | received read => exact absurd rfl (notLine read)
  | ended => rfl
  | answered asker found shows => cases asker <;> simp only [step]
  | opened id records => simp only [step]
  | sampled records => simp only [step]
  | writable =>
    simp only [step]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | watched id screen left =>
    simp only [step, watched]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | flush id =>
    simp only [step, flushed]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | unwatched id found said =>
    simp only [step, unwatched]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | read id bytes said =>
    simp only [step, readAttach]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | tabled id grid =>
    simp only [step, tabled]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | parted id last =>
    simp only [step, parted]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)
  | replied id answer =>
    simp only [step, replied]
    split <;>
      first
      | rfl
      | (exfalso; apply unready; assumption)

/-! ## How many responses an event writes -/

theorem toList_short (o : Option Value) : o.toList.length ≤ 1 := by cases o <;> simp

theorem responses_told {ev : Event} :
    ∀ {effects : List Effect}, (∀ e ∈ effects, Told ev e) → responses effects = []
  | [], _ => rfl
  | e :: effects, told => by
    have rest := responses_told fun e' held => told e' (List.mem_cons.mpr (.inr held))
    rcases told e (List.mem_cons.mpr (.inl rfl)) with ⟨id, r, rfl⟩ | ⟨method, params, rfl⟩ |
        ⟨id, heard, rfl⟩ | ⟨id, bytes, said, -, rfl⟩ <;>
      simpa [responses] using rest

theorem answerLine_responds (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ pending : List Pending, (responses (answerLine t found shows pending).2).length ≤ 1
  | [] => by simp [answerLine, responses]
  | p :: rest => by
    have ih := answerLine_responds t found shows rest
    unfold answerLine
    split
    · dsimp only
      split
      · simp [responses]
      · rw [responses_respond]
        exact toList_short _
    · exact ih

/-- **An event writes at most one response**: a line gets at most one when it is read, and the line
a performed request's answer completes, at most one then; any other event writes none. -/
theorem step_responds (s : State) (ev : Event) : (responses (step s ev).2).length ≤ 1 := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
    · rw [hstep, responses_respond]
      exact toList_short _
    · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
      have quiet := responses_quiet facts.quiet
      rw [hstep]
      rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
      · simp [quiet]
      · simp [quiet]
      · rw [responses_append, quiet, responses_respond]
        exact toList_short _
  · by_cases call : ∃ t found shows, ev = .answered (.call t) found shows
    · obtain ⟨t, found, shows, rfl⟩ := call
      simp only [step]
      split
      · exact answerLine_responds t found shows s.pending
      · simp [responses]
    · have none : responses (step s ev).2 = [] :=
        responses_told (other_effects s ev notLine fun t found shows h => call ⟨t, found, shows, h⟩)
      rw [none]
      simp

/-! ## The handshake held -/

theorem Quiet.not_respond {ctx : Option (Option Id)} {s : State} {r : Value} :
    ¬Quiet ctx s (.respond r) := fun h => h

theorem Quiet.not_notify {ctx : Option (Option Id)} {s : State} {method : String} {params : Value} :
    ¬Quiet ctx s (.notify method params) := fun h => h

/-- **What a connection does with a line**, in the terms its claims need: the handshake's call
alone, answered as `greet` answers it, or the line's calls handled, the connection after them
holding the handshake, the subscription, the watches and the client they leave, and writing what
they do, then, unless a subscription answers the line or it waits, the line's response. -/
theorem line_forms (s : State) (read : Except ExactJSON.ReadError Value) :
    (∃ asked m,
        single read = some asked ∧
          Calls Method.reader read = [m] ∧
          m.greets = true ∧
          step s (.received read) =
            ((greet s asked m).1,
              (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond)) ∨
      ∃ s' effects slots,
        HandledAll (single read) (s.nextTicket + maxAsks) (Calls Method.reader read) s s' effects
            slots ∧
          (step s (.received read)).1.stage = s'.stage ∧
          (step s (.received read)).1.open? = s'.open? ∧
          (step s (.received read)).1.watches = s'.watches ∧
          (step s (.received read)).1.clientName = s'.clientName ∧
          (slots.any Slot.streams = true ∧ (step s (.received read)).2 = effects ∨
            slots.any Slot.streams = false ∧
              slots.any Slot.waits = true ∧ (step s (.received read)).2 = effects ∨
            slots.any Slot.streams = false ∧
              slots.any Slot.waits = false ∧
              (step s (.received read)).2 =
                effects ++
                  (respondIn Method.reader read (slots.filterMap Slot.answer?)).toList.map
                    Effect.respond) := by
  rcases received_line s read with greets | hstep
  · exact .inl greets
  · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
    refine .inr ⟨s', effects, slots, facts, ?_⟩
    rw [hstep]
    rcases form with ⟨st, h⟩ | ⟨st, wt, h⟩ | ⟨st, wt, h⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, .inl ⟨st, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, .inr (.inl ⟨st, wt, rfl⟩)⟩
    · exact ⟨rfl, rfl, rfl, rfl, .inr (.inr ⟨st, wt, rfl⟩)⟩

/-- What the handshake leaves of a connection: its subscription, its watches and, but for an
accepted `initialize`, its client. -/
theorem greet_keeps (s : State) (asked : Option Id) (m : Method) :
    (greet s asked m).1.open? = s.open? ∧ (greet s asked m).1.watches = s.watches := by
  rcases greet_cases s asked m with ⟨_, _, _, _, -, -, -, -, -, h⟩ | ⟨_, -, -, -, h⟩ | ⟨_, h⟩ <;>
    rw [h] <;>
    exact ⟨rfl, rfl⟩

/-- What answering a performed request writes: responses, each result a performed request's. -/
theorem call_effects (s : State) (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ e ∈ (step s (.answered (.call t) found shows)).2,
      ∃ r, e = .respond r ∧ ∀ x ∈ results r, ∃ f sh, x = result f sh := by
  intro e held
  simp only [step] at held
  split at held
  · exact answerLine_effects t found shows s.pending e held
  · cases held

/-- **What an event other than a line writes**: responses whose results are performed requests',
answers to subscriptions' requests, notifications, answers of controls and, of a read, an `info`
relayed to the attach or the table it reads. -/
theorem nonline_effects (s : State) (ev : Event) (notLine : ∀ read, ev ≠ .received read) :
    ∀ e ∈ (step s ev).2,
      (∃ r, e = .respond r ∧ ∀ x ∈ results r, ∃ f sh, x = result f sh) ∨ Told ev e := by
  intro e held
  by_cases call : ∃ t found shows, ev = .answered (.call t) found shows
  · obtain ⟨t, found, shows, rfl⟩ := call
    exact .inl (call_effects s t found shows e held)
  · exact
      .inr (other_effects s ev notLine (fun t found shows h => call ⟨t, found, shows, h⟩) e held)

/-- **Before it is ready, a connection writes only responses whose results are welcomes.** -/
theorem unready_negotiating (s : State) (ev : Event)
    (unready : ∀ version, s.phase ≠ .ready version) : ∀ e ∈ (step s ev).2, e.Negotiating := by
  intro e held
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨asked, m, hs, hc, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, -, -, form⟩
    · rw [hstep] at held
      simp only [List.mem_map, Option.mem_toList] at held
      obtain ⟨r, hr, rfl⟩ := held
      show ∀ x ∈ results r, ∃ version linger build, x = welcome version linger build
      intro x within
      have answered := List.mem_singleton.mp (respondIn_results Method.reader read _ hr x within)
      rcases greet_cases s asked m with ⟨_, _, version, _, -, -, -, -, -, h⟩ |
        ⟨version, rfl, rfl, -, h⟩ | ⟨err, h⟩
      · simp only [h, Except.ok.injEq] at answered
        exact ⟨version, _, _, answered⟩
      · obtain ⟨v, method, params, rfl, asked, -, -⟩ := single_call hs hc
        rw [respondIn_notification Method.reader asked] at hr
        cases hr
      · simp only [h, reduceCtorEq] at answered
    · have none := facts.unready unready
      rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h, none.1] at held
      · cases held
      · cases held
      · simp only [List.nil_append, List.mem_map, Option.mem_toList] at held
        obtain ⟨r, hr, rfl⟩ := held
        intro x within
        exact absurd (respondIn_results Method.reader read _ hr x within) (no_results none.2 x)
  · rw [others_unready s ev unready notLine] at held
    cases held

/-- **A connection becomes ready only by `initialized`**, a notification of its own, once its
version is chosen. -/
theorem ready_after (s : State) (ev : Event) (version : String)
    (after : (step s ev).1.phase = .ready version) :
    s.phase = .ready version ∨
      s.phase = .negotiated version ∧
        ∃ v params,
          ev = .received (.ok v) ∧
            ExactJSON.RPC.request? v = some (none, "initialized", params) := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨asked, m, hs, hc, -, hstep⟩ |
      ⟨s', effects, slots, facts, stage, -, -, -, -⟩
    · rw [hstep] at after
      rcases greet_cases s asked m with ⟨_, _, _, _, -, -, -, -, -, h⟩ |
        ⟨v', rfl, rfl, negotiated, h⟩ | ⟨_, h⟩
      · simp [h, State.phase] at after
      · simp only [h, State.phase, Phase.ready.injEq] at after
        subst after
        obtain ⟨v, method, params, rfl, asked, -, named⟩ := single_call hs hc
        refine .inr ⟨negotiated, v, params, rfl, ?_⟩
        rw [asked, named]
        rfl
      · simp only [h] at after
        exact .inl after
    · refine .inl ?_
      show s.stage = _
      rw [← facts.stage, ← stage]
      exact after
  · refine .inl ?_
    show s.stage = _
    rw [← (other_state s ev notLine).1]
    exact after

/-- Two responses are to one id only when their ids are one. -/
theorem response_id_inj {id id' : Id} {a a' : Except ExactJSON.RPC.Error Value}
    (same : ExactJSON.RPC.response id a = ExactJSON.RPC.response id' a') : id = id' := by
  cases a <;> cases a' <;> simp [ExactJSON.RPC.response] at same
  · exact Id.value_inj same.2
  · exact Id.value_inj same.1

/-- **A welcome answers only `initialize`**, a request of its own in a version `serve` speaks, with
that version. -/
theorem welcome_from (s : State) (ev : Event) (id : Id) (version linger : String) (build : Nat)
    (held :
      Effect.respond (ExactJSON.RPC.response id (.ok (welcome version linger build))) ∈
        (step s ev).2) :
    version ∈ versions ∧
      ∃ v params capabilities clientInfo,
        ev = .received (.ok v) ∧
          ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
          Method.reader.fromValue? (.table #[("initialize", params)]) =
            .ok (.initialize capabilities clientInfo version) := by
  have notResult : ∀ f sh, welcome version linger build ≠ result f sh := fun f sh same =>
    result_ne_welcome f sh version linger build same.symm
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨asked, m, hs, hc, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, -, -, form⟩
    · rw [hstep] at held
      simp only [List.mem_map, Option.mem_toList, Effect.respond.injEq] at held
      obtain ⟨r, hr, rfl⟩ := held
      have answered :=
        List.mem_singleton.mp
          (respondIn_results Method.reader read _ hr _
            (by
              rw [results_response]; exact List.mem_singleton.mpr rfl))
      rcases greet_cases s asked m with
        ⟨capabilities, info, version', id', rfl, rfl, -, -, spoken, h⟩ | ⟨_, rfl, rfl, -, h⟩ |
        ⟨_, h⟩
      · simp only [h, Except.ok.injEq] at answered
        have same : version' = version := welcome_version answered.symm
        subst same
        obtain ⟨v, method, params, rfl, asked, read, named⟩ := single_call hs hc
        rw [respondIn_request Method.reader asked] at hr
        have ids := response_id_inj (Option.some.inj hr)
        subst ids
        refine ⟨spoken, v, params, capabilities, info, rfl, ?_, ?_⟩
        · rw [asked, named]
          rfl
        · rw [named] at read
          exact read
      · obtain ⟨v, method, params, rfl, asked, -, -⟩ := single_call hs hc
        rw [respondIn_notification Method.reader asked] at hr
        cases hr
      · simp only [h, reduceCtorEq] at answered
    · rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at held
      · exact (Quiet.not_respond (facts.quiet _ held)).elim
      · exact (Quiet.not_respond (facts.quiet _ held)).elim
      · rcases List.mem_append.mp held with inEffects | inResponse
        · exact (Quiet.not_respond (facts.quiet _ inEffects)).elim
        · simp only [List.mem_map, Option.mem_toList, Effect.respond.injEq] at inResponse
          obtain ⟨r, hr, rfl⟩ := inResponse
          have answered :=
            respondIn_results Method.reader read _ hr _
              (by
                rw [results_response]; exact List.mem_singleton.mpr rfl)
          obtain ⟨f, sh, same⟩ := answers_result answered
          exact absurd same (notResult f sh)
  · rcases nonline_effects s ev notLine _ held with ⟨r, same, results⟩ | ⟨_, _, same⟩ |
      ⟨_, _, same⟩ | ⟨_, _, same⟩ | ⟨_, _, _, -, same⟩
    · cases same
      obtain ⟨f, sh, same⟩ :=
        results _
          (by
            rw [results_response]; exact List.mem_singleton.mpr rfl)
      exact absurd same (notResult f sh)
    all_goals cases same

/-- A ticket among effects is a request performed for a line's call. -/
theorem tickets_mem {effects : List Effect} {t : Nat} (held : t ∈ tickets effects) :
    ∃ method request input client,
      Effect.perform (.call t) method request input client ∈ effects := by
  obtain ⟨e, within, ticket⟩ := List.mem_filterMap.mp held
  cases e with
  | perform asker method request input client =>
    cases asker with
    | call t' =>
      simp only [Option.some.injEq] at ticket
      subst ticket
      exact ⟨method, request, input, client, within⟩
    | stream _ => cases ticket
  | _ => cases ticket

/-- **Every request of a line of its own is answered**: by its response, by the request it performs
or by its subscription's. -/
theorem request_answered (s : State) (v : Value) (id : Id) (method : String) (params : Value)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params)) :
    ∃ e ∈ (step s (.received (.ok v))).2, e.Answers id := by
  rcases line_forms s (.ok v) with ⟨_, _, -, -, -, hstep⟩ |
    ⟨s', effects, slots, facts, -, -, -, -, form⟩
  · rw [hstep, respondIn_request Method.reader asked]
    exact ⟨_, List.mem_singleton.mpr rfl, _, rfl⟩
  · rcases form with ⟨st, h⟩ | ⟨-, wt, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · rcases facts.streams st with ⟨id', method', request', input', client', held⟩ |
        ⟨key, asker, messages, held | held⟩
      · obtain ⟨-, ctx⟩ := facts.quiet _ held
        rw [single_request asked] at ctx
        exact ⟨_, held, (Option.some.inj (Option.some.inj ctx)).symm⟩
      · obtain ⟨-, ctx⟩ := facts.quiet _ held
        rw [single_request asked] at ctx
        exact ⟨_, held, (Option.some.inj ctx).symm⟩
      · obtain ⟨-, ctx⟩ := facts.quiet _ held
        rw [single_request asked] at ctx
        exact ⟨_, held, (Option.some.inj ctx).symm⟩
    · have some := (waits_tickets slots).mp wt
      rw [← facts.tickets] at some
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ some
      obtain ⟨method', request', input', client', held⟩ := tickets_mem ht
      exact ⟨_, held, trivial⟩
    · rw [respondIn_request Method.reader asked]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), _, rfl⟩

/-- **A connection's notifications name a subscription open**, of their kind: `sessions/changed`
the sessions table's, `session/screen/changed` a screen's, `session/history/changed` a history's,
`session/output` an attach's and `session/table/changed` a table's. -/
theorem notify_open (s : State) (ev : Event) :
    ∀ e ∈ (step s ev).2,
      ∀ method params,
        e = .notify method params →
          ∃ id,
            member? "subscription" params = some id.value ∧
              (method = "sessions/changed" ∧ s.subscription = some id ∨
                method = "session/screen/changed" ∧
                  (∃ told latest, s.watching id = some (.screen told latest)) ∨
                method = "session/history/changed" ∧
                  (∃ pending, s.watching id = some (.history pending)) ∨
                method = "session/output" ∧
                  ((∃ readOnly host, s.watching id = some (.attaching readOnly host)) ∨
                    ∃ readOnly decoder pending link,
                      s.watching id = some (.stream readOnly decoder pending link)) ∨
                method = "session/table/changed" ∧
                  ∃ readOnly version told latest pending decoder link,
                    s.watching id =
                      some (.table readOnly version told latest pending decoder link)) := by
  intro e held method params notified
  subst notified
  cases ev with
  | received
    read =>
    rcases line_forms s read with ⟨_, _, -, -, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, -, -, form⟩
    · rw [hstep] at held
      simp at held
    · rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at held
      · exact (Quiet.not_notify (facts.quiet _ held)).elim
      · exact (Quiet.not_notify (facts.quiet _ held)).elim
      · rcases List.mem_append.mp held with inEffects | inResponse
        · exact (Quiet.not_notify (facts.quiet _ inEffects)).elim
        · simp at inResponse
  | ended =>
    simp only [step] at held
    cases held
  | answered asker found shows =>
    cases asker with
    | call t =>
      obtain ⟨r, same, -⟩ := call_effects s t found shows _ held
      cases same
    | stream id =>
      simp only [step] at held
      split at held
      · split at held <;> simp at held
      · cases held
  | opened id records =>
    simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held
  | sampled records =>
    simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held
  | writable =>
    simp only [step] at held
    split at held
    · rename_i version id told latest _ subscribed _ _
      split at held
      · cases held
      · simp only [List.mem_singleton, Effect.notify.injEq] at held
        obtain ⟨rfl, rfl⟩ := held
        exact ⟨id, update_names _ _ _, .inl ⟨rfl, subscribed⟩⟩
    · cases held
  | watched id screen
    left =>
    obtain ⟨_, _, same⟩ := watched_effects s id screen left _ held
    cases same
  | flush id =>
    simp only [step, flushed] at held
    split at held
    · rename_i version told latest _ holds
      split at held
      · cases held
      · simp only [List.mem_singleton, Effect.notify.injEq] at held
        obtain ⟨rfl, rfl⟩ := held
        exact ⟨id, screen_update_names _ _ _, .inr (.inl ⟨rfl, told, latest, holds⟩)⟩
    · rename_i version pending _ holds
      split at held
      · cases held
      · simp only [List.mem_singleton, Effect.notify.injEq] at held
        obtain ⟨rfl, rfl⟩ := held
        exact ⟨id, log_update_names _ _ _, .inr (.inr (.inl ⟨rfl, pending, holds⟩))⟩
    · rename_i version readOnly decoder pending far _ holds
      split at held
      · cases held
      · simp only [List.mem_singleton, Effect.notify.injEq] at held
        obtain ⟨rfl, rfl⟩ := held
        exact
          ⟨id, output_update_names _ _ _,
            .inr (.inr (.inr (.inl ⟨rfl, .inr ⟨readOnly, decoder, pending, far, holds⟩⟩)))⟩
    · rename_i _ readOnly version told latest pending decoder link _ holds
      split at held
      · simp at held
      · simp only [List.mem_singleton, Effect.notify.injEq] at held
        obtain ⟨rfl, rfl⟩ := held
        exact
          ⟨id, table_update_names _ _ _,
            .inr
              (.inr
                (.inr
                  (.inr ⟨rfl, readOnly, version, told, latest, pending, decoder, link, holds⟩)))⟩
    · cases held
  | unwatched id found said =>
    simp only [step, unwatched] at held
    split at held
    · simp at held
    · simp at held
    · simp at held
    · rename_i _ readOnly version told latest pending decoder link _ holds
      rcases List.mem_append.mp held with settled | held
      · obtain ⟨_, _, same⟩ := settle_replies link _ settled
        cases same
      simp only [List.mem_singleton, Effect.notify.injEq] at held
      obtain ⟨rfl, rfl⟩ := held
      exact
        ⟨id, table_update_names _ _ _,
          .inr
            (.inr
              (.inr (.inr ⟨rfl, readOnly, version, told, latest, pending, decoder, link, holds⟩)))⟩
    · rename_i version readOnly decoder pending link _ holds
      rcases List.mem_append.mp held with settled | held
      · obtain ⟨_, _, same⟩ := settle_replies link _ settled
        cases same
      simp only [List.mem_singleton, Effect.notify.injEq] at held
      obtain ⟨rfl, rfl⟩ := held
      exact
        ⟨id, output_update_names _ _ _,
          .inr (.inr (.inr (.inl ⟨rfl, .inr ⟨readOnly, decoder, pending, link, holds⟩⟩)))⟩
    · rename_i version told latest _ holds
      simp only [List.mem_singleton, Effect.notify.injEq] at held
      obtain ⟨rfl, rfl⟩ := held
      exact ⟨id, screen_update_names _ _ _, .inr (.inl ⟨rfl, told, latest, holds⟩)⟩
    · rename_i version pending _ holds
      simp only [List.mem_singleton, Effect.notify.injEq] at held
      obtain ⟨rfl, rfl⟩ := held
      exact ⟨id, log_update_names _ _ _, .inr (.inr (.inl ⟨rfl, pending, holds⟩))⟩
    · cases held
  | read id bytes
    said =>
    rcases read_effects s id bytes said _ held with same | ⟨params', same, names⟩ | ⟨_, _, same⟩ |
      same
    · cases same
    · simp only [Effect.notify.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨id, names, .inr (.inr (.inr (.inl ⟨rfl, read_holds s id bytes said _ _ held⟩)))⟩
    · cases same
    · cases same
  | tabled id look => cases tabled_effects s id look _ held
  | parted id last => rcases parted_effects s id last _ held with same | ⟨_, _, same⟩ <;> cases same
  | replied id answer =>
    obtain ⟨_, _, same⟩ := replied_effects s id answer _ held
    cases same

/-- **A connection relays or forwards messages only to an attach or a table it holds open and
writable**, its links within (`Awaits`). -/
theorem relay_streams (s : State) (awaits : Awaits s) (ev : Event) :
    ∀ e ∈ (step s ev).2,
      ∀ id asker messages,
        (e = .relay id asker messages ∨ e = .forward id asker messages) →
          (∃ decoder pending link, s.watching id = some (.stream false decoder pending link)) ∨
            ∃ version told latest pending decoder link,
              s.watching id = some (.table false version told latest pending decoder link) := by
  intro e held id asker messages relayed
  have relays : ∀ {ctx : Option (Option Id)}, Quiet ctx s e → Relays s id := fun quiet => by
    rcases relayed with rfl | rfl
    · exact quiet.1
    · exact quiet.1
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨_, _, -, -, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, -, -, form⟩
    · rw [hstep] at held
      rcases relayed with rfl | rfl <;> simp at held
    · rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at held
      · exact relays (facts.quiet _ held)
      · exact relays (facts.quiet _ held)
      · rcases List.mem_append.mp held with inEffects | inResponse
        · exact relays (facts.quiet _ inEffects)
        · rcases relayed with rfl | rfl <;> simp at inResponse
  · cases ev with
    | read key bytes said =>
      exact read_relays s awaits key bytes said e held id asker messages relayed
    | _ =>
      rcases relayed with rfl | rfl <;>
        rcases nonline_effects s _ notLine _ held with ⟨_, same, -⟩ | ⟨_, _, same⟩ | ⟨_, _, same⟩ |
          ⟨_, _, same⟩ | ⟨_, _, _, happened, same⟩ <;>
        first
        | cases happened
        | cases same

/-- A call that `Opens` what an id names, from a line, is the line's request of its own with that
id, of one of the methods, in a ready connection. -/
theorem opens_request {read : Except ExactJSON.ReadError Value} {s : State} {m : Method} {id : Id}
    {methods : List String} (within : m ∈ Calls Method.reader read)
    (opens : Opens (single read) s m id methods) :
    ∃ v method params version,
      s.phase = .ready version ∧
        read = .ok v ∧
        ExactJSON.RPC.request? v = some (some id, method, params) ∧ method ∈ methods := by
  obtain ⟨ctx, ⟨version, ready⟩, call, called, named⟩ := opens
  obtain ⟨v, method, params, rfl, asked⟩ := single_some ctx
  rw [Calls_request Method.reader asked] at within
  cases hm : Method.reader.fromValue? (.table #[(method, params)]) with
  | error e =>
    rw [hm] at within
    cases within
  | ok m' =>
    rw [hm] at within
    have same : m = m' := List.mem_singleton.mp within
    subst same
    refine ⟨v, method, params, version, ready, rfl, asked, ?_⟩
    rw [Method.reader_name hm, ← Method.call?_name called]
    exact named

/-- **A subscription opens only by `sessions/subscribe`**, a request of its own with its id, in a
ready connection. -/
theorem opens_subscription (s : State) (ev : Event) (id : Id)
    (after : (step s ev).1.subscription = some id) :
    s.subscription = some id ∨
      ∃ v params version,
        s.phase = .ready version ∧
          ev = .received (.ok v) ∧
          ExactJSON.RPC.request? v = some (some id, "sessions/subscribe", params) := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨asked, m, -, -, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, opened, -, -, -⟩
    · rw [hstep] at after
      refine .inl ?_
      show s.open? = some id
      rw [← (greet_keeps s asked m).1]
      exact after
    · change (step s (.received read)).1.open? = some id at after
      rw [opened] at after
      rcases facts.opens id after with was | ⟨m, within, opens⟩
      · exact .inl was
      · obtain ⟨v, method, params, version, ready, rfl, asked, named⟩ := opens_request within opens
        rw [List.mem_singleton] at named
        subst named
        exact .inr ⟨v, params, version, ready, rfl, asked⟩
  · refine .inl ?_
    show s.open? = some id
    rw [← (other_state s ev notLine).2.1]
    exact after

/-- **A watch opens only by its request**, `session/screen`, `session/history`, `session/attach`
or `session/table`, a request of its own with its id, in a ready connection. -/
theorem opens_watch (s : State) (ev : Event) (id : Id)
    (after : ((step s ev).1.watching id).isSome) :
    (s.watching id).isSome ∨
      ∃ v params version,
        s.phase = .ready version ∧
          ev = .received (.ok v) ∧
          (ExactJSON.RPC.request? v = some (some id, "session/screen", params) ∨
            ExactJSON.RPC.request? v = some (some id, "session/history", params) ∨
            ExactJSON.RPC.request? v = some (some id, "session/attach", params) ∨
            ExactJSON.RPC.request? v = some (some id, "session/table", params)) := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨asked, m, -, -, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, watches, -, -⟩
    · rw [hstep] at after
      refine .inl ?_
      change (s.watches.lookup id).isSome = true
      rw [← (greet_keeps s asked m).2]
      exact after
    · have held : (s'.watching id).isSome := by
        change (s'.watches.lookup id).isSome = true
        rw [← watches]
        exact after
      rcases facts.watches id held with was | ⟨m, within, opens⟩
      · exact .inl was
      · obtain ⟨v, method, params, version, ready, rfl, asked, named⟩ := opens_request within opens
        refine .inr ⟨v, params, version, ready, rfl, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with rfl | rfl | rfl | rfl
        · exact .inl asked
        · exact .inr (.inl asked)
        · exact .inr (.inr (.inl asked))
        · exact .inr (.inr (.inr asked))
  · exact .inl ((other_state s ev notLine).2.2.2 id after)

/-! ## The sessions table's frame -/

/-- What the handshake leaves of the sessions table: its subscription, the records told and the
latest. -/
theorem greet_table (s : State) (asked : Option Id) (m : Method) :
    (greet s asked m).1.open? = s.open? ∧
      (greet s asked m).1.toldRecords = s.toldRecords ∧
      (greet s asked m).1.latestRecords = s.latestRecords := by
  rcases greet_cases s asked m with ⟨_, _, _, _, -, -, -, -, -, h⟩ | ⟨_, -, -, -, h⟩ | ⟨_, h⟩ <;>
    rw [h] <;>
    exact ⟨rfl, rfl, rfl⟩

/-- A line's handling leaves the sessions table its calls leave. -/
theorem handleLine_table (s : State) (read : Except ExactJSON.ReadError Value) :
    (handleLine s read).1.open? =
        (handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)).1.open? ∧
      (handleLine s read).1.toldRecords =
        (handleCalls (single read) (s.nextTicket + maxAsks) s
            (Calls Method.reader read)).1.toldRecords ∧
      (handleLine s read).1.latestRecords =
        (handleCalls (single read) (s.nextTicket + maxAsks) s
            (Calls Method.reader read)).1.latestRecords := by
  unfold handleLine
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- A lone call's calls are the call. -/
theorem handleCalls_one (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method) :
    (handleCalls ctx limit s [m]).1 = (handleCall ctx limit s m).1 := rfl

/-- **What a line does to the sessions table**: it keeps the subscription, the records told and
the latest, or nothing is told and nothing latest after it: it is a `sessions/subscribe`, a request
of its own in a ready connection, which opens the table under its id, or, in a ready connection, it
calls `sessions/unsubscribe` of the one open, which closes it. -/
theorem line_table (s : State) (read : Except ExactJSON.ReadError Value) :
    (step s (.received read)).1.open? = s.open? ∧
        (step s (.received read)).1.toldRecords = s.toldRecords ∧
        (step s (.received read)).1.latestRecords = s.latestRecords ∨
      (step s (.received read)).1.toldRecords = none ∧
        (step s (.received read)).1.latestRecords = none ∧
        ((∃ v id params version,
            s.phase = .ready version ∧
              read = .ok v ∧
              ExactJSON.RPC.request? v = some (some id, "sessions/subscribe", params) ∧
              (step s (.received read)).1.open? = some id) ∨
          ∃ id version,
            s.phase = .ready version ∧
              s.open? = some id ∧
              .«sessions/unsubscribe» id ∈ Calls Method.reader read ∧
              (step s (.received read)).1.open? = none) := by
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · rw [hstep]
    exact .inl (greet_table s asked m)
  · rw [hstep]
    obtain ⟨ho, ht, hl⟩ := handleLine_table s read
    rw [ho, ht, hl]
    by_cases alone : ∃ id, single read = some (some id)
    · obtain ⟨id, hs⟩ := alone
      obtain ⟨v, method, params, rfl, asked⟩ := single_some hs
      cases hm : Method.reader.fromValue? (.table #[(method, params)]) with
      | error
        e =>
        have calls : Calls Method.reader (.ok v) = [] := by
          rw [Calls_request Method.reader asked, hm]
        rw [calls]
        exact .inl ⟨rfl, rfl, rfl⟩
      | ok
        m =>
        have calls : Calls Method.reader (.ok v) = [m] := by
          rw [Calls_request Method.reader asked, hm]
        have within : m ∈ Calls Method.reader (.ok v) := by
          rw [calls]
          exact List.mem_singleton_self m
        rw [calls, handleCalls_one]
        rcases (handleCall_handled (single (.ok v)) (s.nextTicket + maxAsks) s m).records with
          keep | ⟨t, l, ⟨id', o, opens⟩ | ⟨id', version, ready, was, rfl, o⟩⟩
        · exact .inl keep
        · obtain ⟨v', method', params', version, ready, same, asked', named⟩ :=
            opens_request within opens
          rw [List.mem_singleton] at named
          subst named
          exact .inr ⟨t, l, .inl ⟨v', id', params', version, ready, same, asked', o⟩⟩
        · exact .inr ⟨t, l, .inr ⟨id', version, ready, was, List.mem_singleton_self _, o⟩⟩
    · have notAlone : ∀ id, single read ≠ some (some id) := fun id h => alone ⟨id, h⟩
      rcases
        (handleCalls_handled (single read) (s.nextTicket + maxAsks) s
              (Calls Method.reader read)).records
          notAlone with
        keep | ⟨t, l, id, version, ready, was, within, o⟩
      · exact .inl keep
      · exact .inr ⟨t, l, .inr ⟨id, version, ready, was, within, o⟩⟩

/-- **What an event other than a line does to the sessions table**: it keeps the subscription, the
records told and the latest, or the connection is ready with a subscription open and the event is
its listing's opening, or, once it told records, a later listing, or, once it also holds the latest,
the writer's being free. -/
theorem other_table (s : State) (ev : Event) (notLine : ∀ read, ev ≠ .received read) :
    (step s ev).1.open? = s.open? ∧
        (step s ev).1.toldRecords = s.toldRecords ∧ (step s ev).1.latestRecords = s.latestRecords ∨
      ∃ id version,
        s.phase = .ready version ∧
          s.open? = some id ∧
          ((∃ rows, ev = .opened id rows) ∨
            s.toldRecords.isSome ∧ (∃ rows, ev = .sampled rows) ∨
            s.toldRecords.isSome ∧ s.latestRecords.isSome ∧ ev = .writable) := by
  cases ev with
  | received read => exact absurd rfl (notLine read)
  | ended => exact .inl ⟨rfl, rfl, rfl⟩
  | answered asker found shows =>
    cases asker <;> cases hp : s.phase <;> refine .inl ⟨?_, ?_, ?_⟩ <;> simp only [step, hp] <;>
      split <;>
      rfl
  | opened id rows =>
    cases hp : s.phase with
    | ready version =>
      by_cases hs : s.subscription = some id
      · exact .inr ⟨id, version, rfl, hs, .inl ⟨rows, rfl⟩⟩
      · refine .inl ⟨?_, ?_, ?_⟩ <;> simp only [step, hp, hs, ↓reduceIte]
    | _ => refine .inl ⟨?_, ?_, ?_⟩ <;> simp only [step, hp]
  | sampled rows =>
    cases hp : s.phase with
    | ready version =>
      by_cases hs : s.subscription.isSome ∧ s.told.isSome
      · obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hs.1
        exact .inr ⟨id, version, rfl, hid, .inr (.inl ⟨hs.2, rows, rfl⟩)⟩
      · refine .inl ⟨?_, ?_, ?_⟩ <;> simp only [step, hp, hs, ↓reduceIte]
    | _ => refine .inl ⟨?_, ?_, ?_⟩ <;> simp only [step, hp]
  | writable =>
    by_cases special :
      ∃ version id told latest,
        s.phase = .ready version ∧
          s.subscription = some id ∧ s.told = some told ∧ s.latest = some latest
    · obtain ⟨version, id, told, latest, hp, hs, ht, hl⟩ := special
      refine .inr ⟨id, version, hp, hs, .inr (.inr ⟨?_, ?_, rfl⟩)⟩
      · change s.told.isSome = true
        rw [ht]
        rfl
      · change s.latest.isSome = true
        rw [hl]
        rfl
    · have same : step s .writable = (s, []) := by
        simp only [step]
        split
        · next version id told latest hp hs ht hl =>
            exact absurd ⟨version, id, told, latest, hp, hs, ht, hl⟩ special
        · rfl
      rw [same]
      exact .inl ⟨rfl, rfl, rfl⟩
  | watched id screen left =>
    obtain ⟨ws, qs, h⟩ := watched_eq s id screen left
    have h' :
      (step s (.watched id screen left)).1 =
        { s with
          watches := ws, queue := qs } :=
      h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩
  | tabled id grid =>
    obtain ⟨ws, qs, h⟩ := tabled_eq s id grid
    have h' :
      (step s (.tabled id grid)).1 =
        { s with
          watches := ws, queue := qs } :=
      h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩
  | flush id =>
    obtain ⟨ws, qs, h⟩ := flushed_eq s id
    have h' :
      (step s (.flush id)).1 =
        { s with
          watches := ws, queue := qs } :=
      h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩
  | unwatched id found said =>
    obtain ⟨ws, qs, h⟩ := unwatched_eq s id found said
    have h' :
      (step s (.unwatched id found said)).1 =
        { s with
          watches := ws, queue := qs } :=
      h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩
  | read id bytes said =>
    obtain ⟨ws, qs, h⟩ := readAttach_eq s id bytes said
    have h' :
      (step s (.read id bytes said)).1 =
        { s with
          watches := ws, queue := qs } :=
      h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩
  | parted id last =>
    obtain ⟨ws, qs, h⟩ := parted_eq s id last
    have h' :
      (step s (.parted id last)).1 =
        { s with
          watches := ws, queue := qs } :=
      h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩
  | replied id answer =>
    obtain ⟨ws, h⟩ := replied_eq s id answer
    have h' : (step s (.replied id answer)).1 = { s with watches := ws } := h
    rw [h']
    exact .inl ⟨rfl, rfl, rfl⟩

/-- A connection that told its subscriber records holds the latest, and keeps doing so on every
event. -/
theorem paired_step (s : State) (ev : Event)
    (paired : s.toldRecords.isSome → s.latestRecords.isSome) :
    (step s ev).1.toldRecords.isSome → (step s ev).1.latestRecords.isSome := by
  intro told
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_table s read with ⟨-, t, l⟩ | ⟨t, -, -⟩
    · rw [l]
      rw [t] at told
      exact paired told
    · rw [t] at told
      simp at told
  · rcases other_table s ev notLine with ⟨-, t, l⟩ | ⟨id, version, ready, subscribed, happened⟩
    · rw [l]
      rw [t] at told
      exact paired told
    · rcases happened with ⟨rows, rfl⟩ | ⟨toldSome, rows, rfl⟩ | ⟨toldSome, latestSome, rfl⟩
      · change (step s (.opened id rows)).1.latest.isSome = true
        rw [(step_opened s version id rows ready subscribed).2.2.2]
        rfl
      · obtain ⟨was, hwas⟩ := Option.isSome_iff_exists.mp toldSome
        change (step s (.sampled rows)).1.latest.isSome = true
        rw [(step_sampled s version id was rows ready subscribed hwas).2.2.2]
        rfl
      · obtain ⟨was, hwas⟩ := Option.isSome_iff_exists.mp toldSome
        obtain ⟨now, hnow⟩ := Option.isSome_iff_exists.mp latestSome
        change (step s .writable).1.latest.isSome = true
        rw [(step_writable s version id was now ready subscribed hwas hnow).2.2.2]
        rfl

/-- **At every state a connection holds, if it told its subscriber records, it holds the
latest.** -/
theorem reach_paired (evs : List Event) :
    ∀ s : State,
      (s.toldRecords.isSome → s.latestRecords.isSome) →
        (evs.foldl (fun s ev => (step s ev).1) s).toldRecords.isSome →
        (evs.foldl (fun s ev => (step s ev).1) s).latestRecords.isSome := by
  induction evs with
  | nil => exact fun _ paired => paired
  | cons ev evs ih => exact fun s paired => ih _ (paired_step s ev paired)

/-- **linger's connection keeps its sessions table as `TableKept` says**, at every state it
holds. -/
theorem table_kept :
    Reached State.init step fun s =>
      ∀ ev,
        TableKept Method.reader State.phase State.subscription State.told State.latest step s
          ev := by
  intro evs ev
  have paired := reach_paired evs State.init fun h => by cases h
  change
    TableKept Method.reader State.phase State.subscription State.told State.latest step
      (evs.foldl (fun s ev => (step s ev).1) State.init) ev
  generalize evs.foldl (fun s ev => (step s ev).1) State.init = s at paired ⊢
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_table s read with keep |
      ⟨t, l, ⟨v, id, params, version, ready, rfl, asked, o⟩ | ⟨id, version, ready, was, within, o⟩⟩
    · exact .inl keep
    · exact .inr (.inl ⟨t, l, .inl ⟨v, id, params, version, ready, rfl, asked, o⟩⟩)
    · exact .inr (.inl ⟨t, l, .inr ⟨id, read, version, ready, was, rfl, within, o⟩⟩)
  · rcases other_table s ev notLine with keep | ⟨id, version, ready, subscribed, happened⟩
    · exact .inl keep
    · rcases happened with opening | ⟨toldSome, sampling⟩ | ⟨toldSome, latestSome, writing⟩
      · exact .inr (.inr ⟨id, version, ready, subscribed, .inl opening⟩)
      · exact
          .inr
            (.inr ⟨id, version, ready, subscribed, .inr ⟨toldSome, paired toldSome, .inr sampling⟩⟩)
      · exact
          .inr (.inr ⟨id, version, ready, subscribed, .inr ⟨toldSome, latestSome, .inl writing⟩⟩)

/-! ## Subscriptions opened and closed -/

/-- A ready connection handles a call that is no handshake's as a ready call. -/
theorem handleCall_ready {ctx : Option (Option Id)} {limit : Nat} {s : State} {m : Method}
    (notGreet : m.greets = false) {version : String} (ready : s.phase = .ready version) :
    handleCall ctx limit s m = readyCall ctx limit s m := by
  cases m <;> simp only [Method.greets, Bool.true_eq_false] at notGreet <;>
    simp only [handleCall, ready]

/-- **A ready connection's request of its own**, of a call that is no handshake's, leaves the
subscription and the watches its call leaves. -/
theorem line_one (s : State) (v : Value) (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
    (notGreet : m.greets = false) (version : String) (ready : s.phase = .ready version) :
    (step s (.received (.ok v))).1.open? =
        (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).1.open? ∧
      (step s (.received (.ok v))).1.watches =
        (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).1.watches := by
  have hs := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show (received s (.ok v)).1.open? = _ ∧ (received s (.ok v)).1.watches = _
  simp only [received, hs, hc, notGreet, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handleCall_ready notGreet ready, List.append_nil]
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- **A ready connection's request of its own that its call answers at once, keeping the
state**, of a call that is no handshake's: the line writes the call's answer, with its id, and
nothing more. -/
theorem line_now (s : State) (v : Value) (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
    (notGreet : m.greets = false) (version : String) (ready : s.phase = .ready version)
    (found : Api.Found) (shows : Shows)
    (now :
      readyCall (some (some id)) (s.nextTicket + maxAsks) s m =
        (s, [], .now (.ok (found, shows)))) :
    step s (.received (.ok v)) =
      (s, [.respond (ExactJSON.RPC.response id (.ok (result found shows)))]) := by
  have hs := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show received s (.ok v) = _
  simp only [received, hs, hc, notGreet, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handleCall_ready notGreet ready, now, List.append_nil, List.any_cons, List.any_nil,
    Slot.streams, Slot.waits, Bool.or_false, List.filterMap_cons, List.filterMap_nil, Slot.answer?,
    List.nil_append]
  rw [respondIn_request Method.reader asked, call_read Method.reader read]
  rfl

/-- A call of a command line's request is no handshake's. -/
theorem greets_call {m : Method} {c : Call} (called : m.call? = some c) : m.greets = false := by
  cases m <;>
    first
    | rfl
    | simp [Method.call?] at called

/-- **A ready connection's request of its own that its call leaves unanswered**, streaming or
waiting, of a call that is no handshake's, does what its call does and nothing more: the line
writes no response yet. -/
theorem line_alone (s : State) (v : Value) (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
    (notGreet : m.greets = false) (version : String) (ready : s.phase = .ready version)
    (unanswered :
      (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).2.2.streams = true ∨
        (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).2.2.waits = true) :
    (step s (.received (.ok v))).2 =
      (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).2.1 := by
  have hs := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader asked, read]
  show (received s (.ok v)).2 = _
  simp only [received, hs, hc, notGreet, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handleCall_ready notGreet ready, List.append_nil, List.any_cons, List.any_nil, Bool.or_false]
  split
  · rfl
  · rename_i notStreams
    rcases unanswered with streams | waits
    · exact absurd streams notStreams
    · rw [ite_eq_left waits]

/-- **A `sessions/subscribe` in a ready connection that holds no subscription and no watch under
its id opens its subscription**, named by its id. -/
theorem subscribe_opens (s : State) (id : Id) (version : String) (ready : s.phase = .ready version)
    (unopened : s.subscription = none) (unwatched : s.watching id = none) :
    (step s (.received (.ok (request id "sessions/subscribe" (.table #[]))))).1.subscription =
      some id := by
  have asked := request?_request id "sessions/subscribe" #[]
  have read :
    Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  have parsed : Api.parse (Call.subscribe {}).words = some (.list (.every true false)) :=
    (Api.parse_iff _ _).mpr ⟨trivial, Or.inr rfl⟩
  have input : (Call.subscribe {}).input = some [] := rfl
  have method : (Call.subscribe {}).method = "sessions/subscribe" := rfl
  have opens : subscribes "sessions/subscribe" = true := rfl
  have fresh : s.subscription = none ∧ (s.watching id).isNone :=
    ⟨unopened, by
      rw [unwatched]; rfl⟩
  show (step s _).1.open? = some id
  rw [(line_one s _ id _ _ _ asked read rfl version ready).1]
  simp only [readyCall, Method.call?, Call.request?, Call.requestOf, parsed, input, method, opens,
    performs, fresh, and_self, ↓reduceIte]

/-- `sessions/unsubscribe`'s params read as the call. -/
theorem read_unsubscribe (id : Id) :
    Method.reader.fromValue? (.table #[("sessions/unsubscribe", Subscription.json ⟨id⟩)]) =
      .ok (.«sessions/unsubscribe» id) := Method.reader_json (.«sessions/unsubscribe» id)

/-- **A `sessions/unsubscribe` of the subscription open closes it.** -/
theorem unsubscribe_closes (s : State) (id other : Id) (version : String)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id) :
    (step s
          (.received
            (.ok (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩))))).1.subscription =
      none := by
  have asked :
    ExactJSON.RPC.request? (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩)) =
      some (some other, "sessions/unsubscribe", Subscription.json ⟨id⟩) :=
    request?_request other "sessions/unsubscribe" #[("subscription", id.value)]
  show (step s _).1.open? = none
  rw [(line_one s _ other _ _ _ asked (read_unsubscribe id) rfl version ready).1]
  simp only [readyCall, unsubscribe, subscribed, true_or, ↓reduceIte]
  obtain ⟨ws, qs, same⟩ :=
    dropWatch_eq
      ({ s with
          open? := none, toldRecords := none, latestRecords := none,
          queue := s.queue.filter (· != .table) } :
        State)
      id
  rw [same]

/-- **A `sessions/unsubscribe` of a watch closes it.** -/
theorem unsubscribe_closes_watch (s : State) (id other : Id) (version : String)
    (ready : s.phase = .ready version) (held : (s.watching id).isSome) :
    (step s
            (.received
              (.ok (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩))))).1.watching
        id =
      none := by
  have asked :
    ExactJSON.RPC.request? (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩)) =
      some (some other, "sessions/unsubscribe", Subscription.json ⟨id⟩) :=
    request?_request other "sessions/unsubscribe" #[("subscription", id.value)]
  show (step s _).1.watches.lookup id = none
  rw [(line_one s _ other _ _ _ asked (read_unsubscribe id) rfl version ready).2]
  change (readyCall _ _ s (.«sessions/unsubscribe» id)).1.watching id = none
  simp only [readyCall, unsubscribe, held, or_true, ↓reduceIte, dropWatch_watching]

/-- **A connection negotiates before it acts** (`serve_is_jsonrpc`): the handshake comes first and
alone, each request of its own is answered, and a notification goes only to the subscription it
names. -/
theorem negotiated (s : State) (awaits : Awaits s) (ev : Event) :
    Negotiated Method.reader State.init State.phase State.subscription State.watching step s ev :=
  ⟨init_phase, unready_negotiating s ev, ready_after s ev, fun id version linger build held =>
    welcome_from s ev id version linger build held, fun v id method params happened asked => by
    subst happened
    exact request_answered s v id method params asked, notify_open s ev, relay_streams s awaits ev,
    opens_subscription s ev, fun id version ready unopened unwatched happened => by
    subst happened
    exact subscribe_opens s id version ready unopened unwatched,
    fun id other version ready subscribed happened => by
    subst happened
    exact unsubscribe_closes s id other version ready subscribed, opens_watch s ev,
    fun id other version ready held happened => by
    subst happened
    exact unsubscribe_closes_watch s id other version ready held⟩

/-! ## A method's request -/

/-- Each method's command word names the method's operation. -/
theorem methods_words : ∀ e ∈ methods, (Commands.lookup e.2.2.1).map (·.op) = some e.2.1 := by
  decide

/-- The method a call names is one `methods` lists, with its command word. -/
theorem Call.words_head (call : Call) :
    ∃ op shape, methods.lookup call.method = some (op, call.words.headD "", shape) := by
  cases call <;> exact ⟨_, _, rfl⟩

/-- A call reads as `Call.requestOf` reads it with `Api.parse`, the command line's. -/
theorem Call.request?_eq : Call.request? = Call.requestOf Api.parse := rfl

/-- **A call's request is its command line's**: it is performed just when its command line reads
as the request, with the call's standard input. -/
theorem Call.request?_iff (call : Call) (request : Api.Request) (bytes : List UInt8) :
    call.request? = .ok (request, bytes) ↔
      Api.parse call.words = some request ∧ call.input = some bytes := by
  unfold Call.request? Call.requestOf
  split <;> simp_all

/-- **A call is one operation**: the request it is performed as is of its method's operation. -/
theorem Call.request?_op {call : Call} {request : Api.Request} {bytes : List UInt8}
    (performed : call.request? = .ok (request, bytes)) :
    (methods.lookup call.method).map (·.1) = some request.op := by
  obtain ⟨parsedWords, -⟩ := (Call.request?_iff call request bytes).mp performed
  obtain ⟨op, shape, found⟩ := Call.words_head call
  have byWord := Api.parse_op parsedWords
  obtain ⟨before, after, split, -⟩ := List.lookup_eq_some_iff.mp found
  have member : (call.method, op, call.words.headD "", shape) ∈ methods := by simp [split]
  have named := methods_words _ member
  simp only [found, Option.map_some, Option.some.injEq]
  simp only at named
  rw [named] at byWord
  exact Option.some.inj byWord

/-! ## The handshake answered -/

/-- A line holding a handshake's call alone is answered as `greet` answers it. -/
theorem handshake_line (s : State) (v : Value) (asked : Option Id) (method : String)
    (params : Value) (m : Method) (h : ExactJSON.RPC.request? v = some (asked, method, params))
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
    (greets : m.greets = true) :
    step s (.received (.ok v)) =
      ((greet s asked m).1,
        (respondIn Method.reader (.ok v) [(greet s asked m).2]).toList.map Effect.respond) := by
  have hs := single_request h
  have hc : Calls Method.reader (.ok v) = [m] := by rw [Calls_request Method.reader h, read]
  show received s (.ok v) = _
  simp only [received, hs, hc, greets, ↓reduceIte]

/-- A request whose call `Method.reader` reads, on one answer: that answer, with its id. -/
theorem respondIn_one {v : Value} {id : Id} {method : String} {params : Value} {m : Method}
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
    (a : Except ExactJSON.RPC.Error Value) :
    respondIn Method.reader (.ok v) [a] = some (ExactJSON.RPC.response id a) := by
  rw [respondIn_request Method.reader asked, call_read Method.reader read a []]

/-- `initialize`'s params read as its call. -/
theorem read_initialize (asked : Initialize) :
    Method.reader.fromValue? (.table #[("initialize", asked.json)]) =
      .ok (.initialize asked.capabilities? asked.clientInfo asked.protocolVersion) :=
  Method.reader_json (.initialize asked.capabilities? asked.clientInfo asked.protocolVersion)

/-- `initialize`, a request `serve` writes, is a request object. -/
theorem request?_initialize (id : Id) (asked : Initialize) :
    ExactJSON.RPC.request? (request id "initialize" asked.json) =
      some (some id, "initialize", asked.json) := request?_request id "initialize" _

/-- **`initialize` in a fresh connection, in a version `serve` speaks and with a clean name, is
answered with the welcome**, and nothing else. -/
theorem step_initialize (s : State) (id : Id) (asked : Initialize) (fresh : s.phase = .fresh)
    (spoken : asked.protocolVersion ∈ versions) (named : ClientName asked.clientInfo.name) :
    (step s (.received (.ok (request id "initialize" asked.json)))).2 =
      [.respond
          (ExactJSON.RPC.response id
            (.ok
              (welcome asked.protocolVersion Terminal.Mediation.versionNumber
                Session.Build.number)))] := by
  rw [handshake_line s _ _ _ _ _ (request?_initialize id asked) (read_initialize asked) rfl]
  have clean : cleanName asked.clientInfo.name = true := (cleanName_iff _).mpr named
  have greeted :
    greet s (some id) (.initialize asked.capabilities? asked.clientInfo asked.protocolVersion) =
      ({ s with
          stage := .negotiated asked.protocolVersion, clientName := asked.clientInfo.name },
        .ok
          (welcome asked.protocolVersion Terminal.Mediation.versionNumber
            Session.Build.number)) := by
    simp only [greet, fresh, clean, spoken, ↓reduceIte, toValue_welcome, welcome]
  rw [greeted, respondIn_one (request?_initialize id asked) (read_initialize asked)]
  rfl

/-- **A connection that negotiated a version is ready in it once it hears `initialized`**, a
notification of its own that its reader reads. -/
theorem step_initialized (s : State) (version : String) (v : Value) (params : Value)
    (agreed : s.phase = .negotiated version)
    (asked : ExactJSON.RPC.request? v = some (none, "initialized", params))
    (read : Method.reader.fromValue? (.table #[("initialized", params)]) = .ok .initialized) :
    (step s (.received (.ok v))).1.phase = .ready version := by
  rw [handshake_line s v none "initialized" params .initialized asked read rfl]
  simp only [greet, agreed]
  rfl

/-- **A ready connection answers the request that opened a subscription**, whose listing it waits
on, with the results of what the request it performed for it found and shows, and does nothing
else. -/
theorem step_answered_stream (s : State) (version : String) (id : Id) (found : Api.Found)
    (shows : Shows) (ready : s.phase = .ready version) (waited : id ∈ s.listing) :
    (step s (.answered (.stream id) found shows)).2 = [.answer id (result found shows)] := by
  simp only [step, ready, waited, ↓reduceIte]

/-- **`initialize` with a name that is no `ClientName` is refused** with invalid params and its
reason, and changes nothing. -/
theorem step_unclean (s : State) (v : Value) (id : Id) (params : Value)
    (capabilities : Option NoParams) (clientInfo : Info) (version : String)
    (fresh : s.phase = .fresh) (h : ExactJSON.RPC.request? v = some (some id, "initialize", params))
    (read :
      Method.reader.fromValue? (.table #[("initialize", params)]) =
        .ok (.initialize capabilities clientInfo version))
    (dirty : ¬ClientName clientInfo.name) :
    step s (.received (.ok v)) =
      (s,
        [.respond (ExactJSON.RPC.response id (.error (ExactJSON.RPC.invalidParams unclean)))]) := by
  rw [handshake_line s v _ _ _ _ h read rfl]
  have unclean' : cleanName clientInfo.name = false := by
    cases c : cleanName clientInfo.name
    · rfl
    · exact absurd ((cleanName_iff _).mp c) dirty
  have greeted :
    greet s (some id) (.initialize capabilities clientInfo version) =
      (s, .error (ExactJSON.RPC.invalidParams unclean)) := by
    simp only [greet, fresh, unclean', Bool.false_eq_true, ↓reduceIte]
  rw [greeted, respondIn_one h read]
  rfl

/-! ## The client -/

/-- A request a line's call performs is performed as the connection's client. -/
theorem Quiet.client {ctx : Option (Option Id)} {s : State} {asker : Asker} {method : String}
    {request : Api.Request} {input : List UInt8} {client : String}
    (quiet : Quiet ctx s (.perform asker method request input client)) : client = s.client := by
  cases asker with
  | call t => exact quiet
  | stream id => exact quiet.1

/-- **A connection performs every request as its client.** -/
theorem performs_client (s : State) (ev : Event) (asker : Asker) (method : String)
    (request : Api.Request) (input : List UInt8) (client : String)
    (held : Effect.perform asker method request input client ∈ (step s ev).2) :
    client = s.client := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨_, _, -, -, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, -, -, form⟩
    · rw [hstep] at held
      simp at held
    · rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at held
      · exact Quiet.client (facts.quiet _ held)
      · exact Quiet.client (facts.quiet _ held)
      · rcases List.mem_append.mp held with inEffects | inResponse
        · exact Quiet.client (facts.quiet _ inEffects)
        · simp at inResponse
  · rcases nonline_effects s ev notLine _ held with ⟨_, same, -⟩ | ⟨_, _, same⟩ | ⟨_, _, same⟩ |
        ⟨_, _, same⟩ | ⟨_, _, _, -, same⟩ <;>
      cases same

/-- **A connection's client changes only by an `initialize` it accepts**, a request of its own in
a fresh connection whose name is clean text, to that name. -/
theorem client_after (s : State) (ev : Event) :
    (step s ev).1.client = s.client ∨
      ∃ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo : Info)
        (version : String),
        s.phase = .fresh ∧
          ev = .received (.ok v) ∧
          ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
          Method.reader.fromValue? (.table #[("initialize", params)]) =
            .ok (.initialize capabilities clientInfo version) ∧
          ClientName clientInfo.name ∧ (step s ev).1.client = clientInfo.name := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · rcases line_forms s read with ⟨asked, m, hs, hc, -, hstep⟩ |
      ⟨s', effects, slots, facts, -, -, -, client, -⟩
    · rcases greet_cases s asked m with
        ⟨capabilities, info, version, id, rfl, rfl, fresh, clean, -, h⟩ | ⟨_, -, -, -, h⟩ | ⟨_, h⟩
      · obtain ⟨v, method, params, rfl, asked, read, named⟩ := single_call hs hc
        refine
          .inr
            ⟨v, id, params, capabilities, info, version, fresh, rfl, ?_, ?_,
              (cleanName_iff _).mp clean, ?_⟩
        · rw [asked, named]
          rfl
        · rw [named] at read
          exact read
        · rw [hstep, h]
          rfl
      · left
        rw [hstep, h]
        rfl
      · left
        rw [hstep, h]
    · left
      show (step s _).1.clientName = s.clientName
      rw [client, facts.client]
  · exact .inl (other_state s ev notLine).2.2.1

/-! ## A line no call is read of -/

/-- **A line `Method.reader` reads no call of is answered as JSON-RPC answers it**, and changes
nothing. -/
theorem refuses_unread (s : State) (read : Except ExactJSON.ReadError Value)
    (none : Calls Method.reader read = []) :
    step s (.received read) = (s, (respondIn Method.reader read []).toList.map Effect.respond) := by
  rcases received_line s read with ⟨_, _, -, hc, -, -⟩ | hstep
  · rw [none] at hc
    cases hc
  · rw [hstep]
    simp only [handleLine, none, handleCalls, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      List.filterMap_nil, List.nil_append]

/-- A subscription's request in a ready connection that holds no subscription and no watch under
its id performs it as the connection's client and writes nothing else. -/
theorem subscribe_effects (s : State) (id : Id) (version : String)
    (ready : s.phase = .ready version) (unopened : s.subscription = none)
    (unwatched : s.watching id = none) :
    (step s (.received (.ok (request id "sessions/subscribe" (.table #[]))))).2 =
      [.perform (.stream id) "sessions/subscribe" (.list (.every true false)) [] s.client] := by
  have asked := request?_request id "sessions/subscribe" #[]
  have read :
    Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
      .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  have parsed : Api.parse (Call.subscribe {}).words = some (.list (.every true false)) :=
    (Api.parse_iff _ _).mpr ⟨trivial, Or.inr rfl⟩
  have input : (Call.subscribe {}).input = some [] := rfl
  have method : (Call.subscribe {}).method = "sessions/subscribe" := rfl
  have opens : subscribes "sessions/subscribe" = true := rfl
  have hs := single_request asked
  have hc :
    Calls Method.reader (.ok (request id "sessions/subscribe" (.table #[]))) =
      [.«sessions/subscribe»] := by
    rw [Calls_request Method.reader asked, read]
  have fresh : s.subscription = none ∧ (s.watching id).isNone :=
    ⟨unopened, by
      rw [unwatched]; rfl⟩
  show (received s _).2 = _
  simp only [received, hs, hc, Method.greets, Bool.false_eq_true, ↓reduceIte, handleLine,
    handleCalls, handleCall_ready (m := .«sessions/subscribe») rfl ready, List.append_nil,
    readyCall, Method.call?, Call.request?, Call.requestOf, parsed, input, method, opens, performs,
    fresh, and_self, List.any_cons, Slot.streams, List.any_nil, Bool.or_false]

end Linger.App.Serve
