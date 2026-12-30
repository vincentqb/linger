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
import Linger.App.Proofs.Readers
import ExactJSON.Solution.RPC.MessageLaws
import ExactJSON.TextLaws
import ExactJSON.ReadSpec

namespace Linger.App.Serve

open ExactJSON (Value toValue)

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

theorem Method.json_name (m : Method) : ∃ params, m.json = .tableOf [(m.name, params)] := by
  cases m <;> exact ⟨_, rfl⟩

theorem Method.reader_json (m : Method) : Method.reader.fromValue? m.json = .ok m :=
  (Method.reader_lawful.fromValue_iff m m.json).mpr (Method.reader_lawful.view_toValue m)

theorem Method.reader_name {method : String} {params : Value} {m : Method}
    (read : Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m) : method = m.name := by
  have seen := (Method.reader_lawful.fromValue_iff m _).mp read
  obtain ⟨p, written⟩ := m.json_name
  change Value.keepWith Method.views (.tableOf [(method, params)]) = m.json at seen
  have one (k : String) (v : Value) : Value.tableOf [(k, v)] = .table (.cons k rfl v .nil) :=
    ExactJSON.Derive.ofTag_eq k v
  rw [written, one method params, one m.name p] at seen
  cases found : List.lookup method Method.views with
  | none =>
    simp [Value.keepWith, ExactJSON.Members.toList, ExactJSON.Members.ofSorted, found] at seen
  | some
    f =>
    simp [Value.keepWith, ExactJSON.Members.toList, ExactJSON.Members.ofSorted, found] at seen
    exact seen.1

theorem Method.call?_name {m : Method} {call : Call} (called : m.call? = some call) :
    call.method = m.name := by
  cases m <;> simp only [Method.call?, reduceCtorEq] at called
  all_goals
    first
    | (cases called; rfl)
    | (split at called <;> (simp_all; try cases called; rfl))

abbrev Answers : Type := List (Except ExactJSON.RPC.Error Value)

theorem Id.of_value (id : Id) : ExactJSON.RPC.RequestId.of? id.value = some id := by
  cases id <;> rfl

theorem Id.value_inj {id id' : Id} (same : id.value = id'.value) : id = id' := by
  have := congrArg ExactJSON.RPC.RequestId.of? same
  rw [Id.of_value, Id.of_value] at this
  exact Option.some.inj this

theorem member_result (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    member? "result" (ExactJSON.RPC.response id answer) =
      match answer with
      | .ok r => some r
      | .error _ => none := by
  cases answer <;> simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

theorem results_tableOf (l : List (String × Value)) :
    results (Value.tableOf l) = (l.lookup "result").toList := by
  show (member? "result" (Value.tableOf l)).toList = _
  rw [member?_tableOf]

theorem results_response (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    results (ExactJSON.RPC.response id answer) =
      match answer with
      | .ok r => [r]
      | .error _ => [] := by
  cases answer <;> simp [ExactJSON.RPC.response, results_tableOf, List.lookup]

theorem response_ok_inj {id id' : Id} {w : Value} {a : Except ExactJSON.RPC.Error Value}
    (same : ExactJSON.RPC.response id (.ok w) = ExactJSON.RPC.response id' a) :
    id = id' ∧ a = .ok w := by
  have read := congrArg ExactJSON.RPC.response? same
  rw [response?_response, response?_response] at read
  simp only [Option.some.injEq, Prod.mk.injEq] at read
  exact ⟨read.1, read.2.symm⟩

theorem request?_table {v : Value} {r : Option Id × String × Value}
    (asked : ExactJSON.RPC.request? v = some r) : ∃ ms, v = .table ms := by
  cases v with
  | table ms => exact ⟨ms, rfl⟩
  | _ => simp [ExactJSON.RPC.request?, ExactJSON.Value.get?] at asked

theorem request?_request (id : Id) (method : String) (ms : List (String × Value)) :
    ExactJSON.RPC.request? (ExactJSON.RPC.request id method (.tableOf ms)) =
      some (some id, method, .tableOf ms) := ExactJSON.RPC.request?_request id method rfl

theorem inTurn_run (m : Method) (answers : Answers) :
    (inTurn m).run answers =
      match answers with
      | a :: rest => (a, rest)
      | [] => (.error ExactJSON.RPC.invalidRequest, []) := by
  cases answers <;> rfl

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

theorem call_read (reader : ExactJSON.FromValue Method) {method : String} {params : Value}
    {m : Method} (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (a : Except ExactJSON.RPC.Error Value) (rest : Answers) :
    (@ExactJSON.RPC.call (StateM Answers) _ Method reader inTurn method params).run (a :: rest) =
      (a, rest) := by
  unfold ExactJSON.RPC.call
  simp only [read]
  rfl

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

theorem respondTo_invalid (reader : ExactJSON.FromValue Method) {v : Value}
    (unasked : ExactJSON.RPC.request? v = none) (answers : Answers) :
    (@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers =
      (some (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest)), answers) := by
  unfold ExactJSON.RPC.respondTo
  simp only [unasked]
  rfl

theorem respondIn_single (reader : ExactJSON.FromValue Method) {v : Value}
    (single : ∀ items, v ≠ .array items) (answers : Answers) :
    respondIn reader (.ok v) answers =
      ((@ExactJSON.RPC.respondTo (StateM Answers) _ Method reader inTurn v).run answers).1 := by
  cases v with
  | array items => exact absurd rfl (single items)
  | _ => rfl

theorem respondIn_error (reader : ExactJSON.FromValue Method) (e : ExactJSON.ReadError)
    (answers : Answers) :
    respondIn reader (.error e) answers =
      some (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError e))) := rfl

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

theorem respondIn_notification (reader : ExactJSON.FromValue Method) {v : Value} {method : String}
    {params : Value} (asked : ExactJSON.RPC.request? v = some (none, method, params))
    (answers : Answers) : respondIn reader (.ok v) answers = none := by
  obtain ⟨ms, rfl⟩ := request?_table asked
  rw [respondIn_single reader (fun _ => by simp) answers, respondTo_notification reader asked]

theorem Calls_error (reader : ExactJSON.FromValue Method) (e : ExactJSON.ReadError) :
    Calls reader (.error e) = [] := rfl

theorem Calls_request (reader : ExactJSON.FromValue Method) {v : Value} {asked : Option Id}
    {method : String} {params : Value}
    (h : ExactJSON.RPC.request? v = some (asked, method, params)) :
    Calls reader (.ok v) =
      match reader.fromValue? (.tableOf [(method, params)]) with
      | .ok m => [m]
      | .error _ => [] := by
  obtain ⟨ms, rfl⟩ := request?_table h
  unfold Calls ExactJSON.RPC.respond ExactJSON.RPC.respondTo ExactJSON.RPC.call
  cases hr : reader.fromValue? (.tableOf [(method, params)]) <;> cases asked <;>
    simp only [h, hr] <;>
    rfl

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

theorem result_eq (found : Api.Found) (shows : Shows) :
    result found shows =
      Result.json
        { toShows := shows, answer := answerName (Api.answer found),
          code := (Api.answer found).code.toNat } := toValue_result _

theorem read_empty_refused :
    ∃ e, ExactJSON.readSpec Linger.Display.Listing.depth ByteArray.empty = .error e := by
  cases read : ExactJSON.readSpec Linger.Display.Listing.depth ByteArray.empty with
  | error e => exact ⟨e, rfl⟩
  | ok v =>
    obtain ⟨⟨s, decoded, text⟩, -⟩ := ExactJSON.readSpec_ok.mp read
    have empty : String.fromUTF8? ByteArray.empty = some "" := by decide
    rw [empty, Option.some.injEq] at decoded
    subst decoded
    have nothing : ExactJSON.Rfc8259.read? "" = none := by decide
    rw [← ExactJSON.Rfc8259.read?_iff_text, nothing] at text
    cases text

open ExactJSON in
theorem read_spaced_one :
    ExactJSON.readSpec Linger.Display.Listing.depth " 1".toUTF8 = .ok (.integer 1) := by
  rw [readSpec_ok]
  refine ⟨⟨" 1", by decide, ?_⟩, by decide⟩
  have spaced : Rfc8259.Ws [' '] := by simp [Rfc8259.Ws]
  have bare : Rfc8259.Ws [] := by simp [Rfc8259.Ws]
  refine Rfc8259.text_iff_strict.mpr ⟨[' '], ['1'], [], rfl, spaced, .number ?_, bare⟩
  refine ⟨false, ['1'], [], [], none, none, rfl, ⟨⟨by simp, by decide⟩, by simp⟩, .none, .none, ?_⟩
  simp [Rfc8259.numberOf, Rfc8259.digitsValue_eq, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]

theorem write_one : ExactJSON.write (.integer 1) = "1" := by
  rw [ExactJSON.write, ExactJSON.writeWith, Int.toString_eq_repr, Int.repr_eq_ite,
    ite_eq_left (by decide), Nat.repr_of_lt (by decide),
    Nat.digitChar_eq_one.mpr (show Int.toNat 1 = 1 by decide)]
  rfl

theorem init_phase : State.init.phase = .fresh := rfl

theorem result_ne_welcome (found : Api.Found) (shows : Shows) (version linger : String)
    (build : Nat) : result found shows ≠ welcome version linger build := by
  rw [result_eq]
  intro same
  have answer := congrArg (·.get? "answer") same
  simp [Result.json, welcome, Welcome.json, ExactJSON.get?_tableOf, List.lookup] at answer

theorem welcome_version {version version' linger linger' : String} {build build' : Nat}
    (same : (Welcome.of version linger build).json = welcome version' linger' build') :
    version = version' := by
  have chosen := congrArg (·.get? "protocolVersion") same
  simp [welcome, Welcome.json, Welcome.of, ExactJSON.get?_tableOf, List.lookup] at chosen
  exact chosen

theorem cleanName_iff (name : String) : cleanName name = true ↔ ClientName name := by
  simp only [cleanName, ClientName, Linger.Display.Printable, clientNameBytes]
  simp
  intro _
  constructor <;> intro each c hc <;> have := each c hc <;> omega

theorem clientName_leanvim : ClientName "leanvim" := (cleanName_iff _).mp (by decide)

end Linger.App.Serve
