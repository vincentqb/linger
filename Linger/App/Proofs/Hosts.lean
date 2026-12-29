module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Commands
import all Linger.App.CoreCode.Serve
import all Linger.Os.CoreCode.Answer
import all Linger.App.CoreCode.Api
import all Linger.App.CoreCode.Commands
import all Linger.App.CoreCode.Codec
import all Linger.Display.CoreCode.Listing
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Commands
import Linger.App.Proofs.Readers
import all Linger.Session.Proofs.Wire
import all Linger.Session.CoreCode.Wire
import all Linger.Target.CoreCode.Remote
import Std.Data.String.ToNat

namespace Linger.App.Serve

open ExactJSON (Value toValue)

theorem Remote.exactly_iff {α : Type} [ExactJSON.ToValue α] [ExactJSON.FromValue α]
    [ExactJSON.LawfulValue α] (value : Value) (a : α) :
    Remote.exactly value = some a ↔ toValue a = value := by
  unfold Remote.exactly
  constructor
  · intro h
    split at h
    · split at h
      · rename_i same
        cases h
        exact beq_iff_eq.mp same
      · cases h
    · cases h
  · intro h
    subst h
    simp [ExactJSON.LawfulValue.fromValue_toValue]

theorem Remote.shook_iff (messages : List Value) :
    Remote.shook messages = true ↔ Remote.Shook messages := by
  unfold Remote.shook Remote.Shook
  cases answered : Remote.answerOf messages 1 "result" with
  | none => simp
  | some result =>
    simp only [Option.bind_some, Option.some.injEq]
    cases read : (exactly result : Option Welcome) with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro welcome same _ _
      rw [same, (exactly_iff _ welcome).mpr (toValue_welcome welcome)] at read
      cases read
    | some welcome =>
      have written := (exactly_iff result welcome).mp read
      rw [toValue_welcome] at written
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro fits
        exact ⟨welcome, written.symm, by simpa [versions] using fits.1, fits.2⟩
      · rintro ⟨other, same, speaks, built⟩
        have : other = welcome := by
          rw [same, (exactly_iff _ other).mpr (toValue_welcome other)] at read
          exact Option.some.inj read
        subst this
        exact ⟨by simpa [versions] using speaks, built⟩

theorem signal_code (signal : UInt8) : (128 + signal.toUInt32).toNat = 128 + signal.toNat := by
  have small := signal.toNat_lt
  simp only [UInt32.toNat_add, UInt8.toNat_toUInt32]
  rw [show (128 : UInt32).toNat = 128 from rfl]
  omega

theorem answerNamed_answerName (answer : Os.Answer) :
    answerNamed (answerName answer) answer.code.toNat = some answer := by
  cases answer with
  | stopped signal =>
    have small := signal.toNat_lt
    simp only [Linger.Os.Answer.code, signal_code]
    simp only [answerNamed, show 128 ≤ 128 + signal.toNat by omega,
      show 128 + signal.toNat < 384 by omega, and_self, ↓reduceIte,
      show 128 + signal.toNat < 4294967296 by omega, List.cons_append, List.nil_append,
      List.find?_cons]
    simp [answerName, Linger.Os.Answer.code, UInt8.ofNat_toNat,
      Nat.mod_eq_of_lt (show 128 + signal.toNat < 4294967296 by omega)]
  | saved signal =>
    have small := signal.toNat_lt
    simp only [Linger.Os.Answer.code, signal_code]
    simp only [answerNamed, show 128 ≤ 128 + signal.toNat by omega,
      show 128 + signal.toNat < 384 by omega, and_self, ↓reduceIte,
      show 128 + signal.toNat < 4294967296 by omega, List.cons_append, List.nil_append,
      List.find?_cons]
    simp [answerName, Linger.Os.Answer.code, UInt8.ofNat_toNat,
      Nat.mod_eq_of_lt (show 128 + signal.toNat < 4294967296 by omega)]
  | program status =>
    have small := status.toNat_lt
    simp only [Linger.Os.Answer.code]
    unfold answerNamed
    rw [List.find?_append, List.find?_append]
    have own :
      ([.done, .notDone, .usage, .timedOut, .failed, .cannotRun, .notFound, .cancelled] :
              List Os.Answer).find?
          (fun answer => answerName answer == "program" && answer.code.toNat == status.toNat) =
        none := by
      simp [answerName]
    have signals :
      ((if 128 ≤ status.toNat ∧ status.toNat < 384 then
                [Os.Answer.stopped (status.toNat - 128).toUInt8,
                  .saved (status.toNat - 128).toUInt8]
              else []) :
              List Os.Answer).find?
          (fun answer => answerName answer == "program" && answer.code.toNat == status.toNat) =
        none := by
      split <;> simp [answerName]
    simp only [answerName] at own signals ⊢
    rw [own, signals]
    simp [small, UInt32.ofNat_toNat, Nat.toUInt32, Linger.Os.Answer.code]
  | _ => rfl

theorem answerNamed_eq_some {name : String} {code : Nat} {answer : Os.Answer}
    (read : answerNamed name code = some answer) :
    answerName answer = name ∧ answer.code.toNat = code := by
  unfold answerNamed at read
  have found := List.find?_some read
  simpa using found

theorem Remote.answerIn_eq_some (value : Value) (answer : Os.Answer) (shows : Shows) :
    Remote.answerIn value = some (answer, shows) ↔
      ∃ result : Result,
        value = result.json ∧
          result.answer = answerName answer ∧
          result.code = answer.code.toNat ∧ result.toShows = shows := by
  unfold Remote.answerIn
  constructor
  · intro read
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at read
    obtain ⟨result, exact, found, named, rfl, rfl⟩ := read
    obtain ⟨nameIs, codeIs⟩ := answerNamed_eq_some named
    refine ⟨result, ?_, nameIs.symm, codeIs.symm, rfl⟩
    rw [← toValue_result, (exactly_iff value result).mp exact]
  · rintro ⟨result, rfl, named, coded, rfl⟩
    rw [show (exactly result.json : Option Result) = some result from
        (exactly_iff _ _).mpr (toValue_result result)]
    simp only [Option.bind_some, named, coded, answerNamed_answerName, Option.map_some]

theorem Remote.heard_answered (messages : List Value) (status : UInt32) (answer : Os.Answer)
    (shows : Shows) :
    Remote.heard messages status = .answered answer shows ↔
      Remote.Shook messages ∧ Remote.Answered Linger.Os.Answer.code messages answer shows := by
  have called :
    Remote.callAnswer messages = some (answer, shows) ↔
      Remote.Answered Linger.Os.Answer.code messages answer shows := by
    unfold Remote.callAnswer Remote.Answered
    cases Remote.answerOf messages 2 "result" with
    | some value =>
      simp only [Remote.answerIn_eq_some, Option.some.injEq, reduceCtorEq, false_and, or_false]
    | none => cases (Remote.answerOf messages 2 "error").isSome <;> simp [eq_comm]
  rw [← Remote.shook_iff, ← called]
  unfold Remote.heard
  by_cases shook : Remote.shook messages = true
  · simp only [shook, ↓reduceIte, true_and]
    cases Remote.callAnswer messages with
    | none => simp
    | some pair =>
      obtain ⟨a, ms⟩ := pair
      simp [eq_comm]
  · simp only [shook, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    split <;> simp

theorem Remote.heard_refused (messages : List Value) (status : UInt32) :
    Remote.heard messages status = .refused ↔ Remote.Foreign messages status := by
  unfold Remote.heard Remote.Foreign
  rw [← Remote.shook_iff]
  split
  · rename_i shook
    simp only [shook, not_true_eq_false, false_and, iff_false]
    split <;> simp
  · rename_i notShook
    split <;> simp_all [or_assoc]

theorem Remote.answers_one_two (message : Value) :
    ¬(Remote.answers 1 message = true ∧ Remote.answers 2 message = true) := by
  unfold Remote.answers
  cases ExactJSON.RPC.response? message with
  | none => simp
  | some read =>
    simp only [Option.any_some, beq_iff_eq]
    rintro ⟨one, two⟩
    exact absurd (ExactJSON.RPC.RequestId.integer.inj (one.symm.trans two)) (by decide)

theorem Remote.keep_find (kept seen : List Value) (message : Value)
    (same :
      ∀ k : Int, k = 1 ∨ k = 2 → kept.find? (Remote.answers k) = seen.find? (Remote.answers k))
    (j : Int) (named : j = 1 ∨ j = 2) :
    (Remote.keep kept message).find? (Remote.answers j) =
      (seen ++ [message]).find? (Remote.answers j) := by
  rw [List.find?_append, ← same j named]
  unfold Remote.keep
  split
  · rw [List.find?_append]
  · rename_i dropped
    cases found : kept.find? (Remote.answers j) with
    | some first => rfl
    | none =>
      have unkept : kept.any (Remote.answers j) = false := by
        rw [← Bool.not_eq_true, List.any_eq_true]
        rintro ⟨x, member, answering⟩
        exact absurd (List.find?_eq_none.mp found x member) (by simp [answering])
      have unanswering : Remote.answers j message = false := by
        rcases named with rfl | rfl <;> simp_all
      simp [List.find?, unanswering]

theorem Remote.foldl_keep_find (more : List Value) :
    ∀ kept seen : List Value,
      (∀ k : Int, k = 1 ∨ k = 2 → kept.find? (Remote.answers k) = seen.find? (Remote.answers k)) →
        ∀ k : Int,
          k = 1 ∨ k = 2 →
            (more.foldl Remote.keep kept).find? (Remote.answers k) =
              (seen ++ more).find? (Remote.answers k) := by
  induction more with
  | nil =>
    intro kept seen same k named
    simpa using same k named
  | cons message more ih =>
    intro kept seen same k named
    rw [List.foldl_cons,
      ih (Remote.keep kept message) (seen ++ [message])
        (fun j named => Remote.keep_find kept seen message same j named) k named,
      List.append_assoc, List.singleton_append]

theorem Remote.answerOf_firsts (messages : List Value) (n : Int) (named : n = 1 ∨ n = 2)
    (key : String) :
    Remote.answerOf (Remote.firsts messages) n key = Remote.answerOf messages n key := by
  have first := Remote.foldl_keep_find messages [] [] (fun _ _ => rfl) n named
  simp only [List.nil_append] at first
  unfold Remote.answerOf Remote.firsts
  exact congrArg (·.bind (member? key)) first

theorem Remote.firsts_length (messages : List Value) : (Remote.firsts messages).length ≤ 2 := by
  let bound (kept : List Value) : Nat :=
    (if kept.any (Remote.answers 1) then 1 else 0) + (if kept.any (Remote.answers 2) then 1 else 0)
  have step :
    ∀ (kept : List Value) (message : Value),
      kept.length ≤ bound kept →
        (Remote.keep kept message).length ≤ bound (Remote.keep kept message) := by
    intro kept message within
    have apart := Remote.answers_one_two message
    unfold Remote.keep
    split
    · rename_i added
      simp only [bound, List.length_append, List.length_singleton, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false] at within ⊢
      cases a1 : Remote.answers 1 message <;> cases a2 : Remote.answers 2 message <;>
        cases k1 : kept.any (Remote.answers 1) <;>
        cases k2 : kept.any (Remote.answers 2) <;>
        simp_all
    · exact within
  have kept :
    ∀ (more kept : List Value),
      kept.length ≤ bound kept →
        (more.foldl Remote.keep kept).length ≤ bound (more.foldl Remote.keep kept) := by
    intro more
    induction more with
    | nil =>
      intro kept within; exact within
    | cons message more ih =>
      intro kept within
      exact ih _ (step kept message within)
  have := kept messages [] (by simp [bound])
  have capped : bound (messages.foldl Remote.keep []) ≤ 2 := by
    simp only [bound]
    split <;> split <;> omega
  exact Nat.le_trans this capped

theorem Remote.shook_firsts (messages : List Value) :
    Remote.shook (Remote.firsts messages) = Remote.shook messages := by
  unfold Remote.shook
  rw [Remote.answerOf_firsts messages 1 (.inl rfl) "result"]

theorem Remote.callAnswer_firsts (messages : List Value) :
    Remote.callAnswer (Remote.firsts messages) = Remote.callAnswer messages := by
  unfold Remote.callAnswer
  rw [Remote.answerOf_firsts messages 2 (.inr rfl) "result",
    Remote.answerOf_firsts messages 2 (.inr rfl) "error"]

theorem Remote.heard_firsts (messages : List Value) (status : UInt32) :
    Remote.heard (Remote.firsts messages) status = Remote.heard messages status := by
  unfold Remote.heard
  rw [Remote.shook_firsts, Remote.callAnswer_firsts,
    Remote.answerOf_firsts messages 1 (.inl rfl) "result",
    Remote.answerOf_firsts messages 1 (.inl rfl) "error"]

theorem reader_object {m : Method} {method : String} {params : Value}
    (written : m.json = .tableOf [(method, params)]) :
    Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m := by
  rw [← written]
  exact Method.reader_json m

theorem reader_list (p : Listed) :
    Method.reader.fromValue? (.tableOf [("sessions/list", p.json)]) =
      .ok (Method.«sessions/list» p.names?) := reader_object rfl

theorem reader_attach (p : Attaching) :
    Method.reader.fromValue? (.tableOf [("session/attach", p.json)]) =
      .ok (Method.«session/attach» p.command? p.name p.readOnly?) := reader_object rfl

theorem reader_start (p : Starting) :
    Method.reader.fromValue? (.tableOf [("session/start", p.json)]) =
      .ok (Method.«session/start» p.args? p.name p.program) := reader_object rfl

theorem reader_resume (p : Named) :
    Method.reader.fromValue? (.tableOf [("session/resume", p.json)]) =
      .ok (Method.«session/resume» p.name) := reader_object rfl

theorem reader_send (p : Sending) :
    Method.reader.fromValue? (.tableOf [("session/send", p.json)]) =
      .ok (Method.«session/send» p.data p.name) := reader_object rfl

theorem reader_detach (p : Named) :
    Method.reader.fromValue? (.tableOf [("session/detach", p.json)]) =
      .ok (Method.«session/detach» (some p.name) none) := reader_object rfl

theorem reader_kill (p : Named) :
    Method.reader.fromValue? (.tableOf [("session/kill", p.json)]) =
      .ok (Method.«session/kill» p.name) := reader_object rfl

theorem reader_rename (p : Renaming) :
    Method.reader.fromValue? (.tableOf [("session/rename", p.json)]) =
      .ok (Method.«session/rename» p.name p.new) := reader_object rfl

theorem reader_capture (p : Capturing) :
    Method.reader.fromValue? (.tableOf [("session/capture", p.json)]) =
      .ok (Method.«session/capture» p.history? p.name) := reader_object rfl

theorem reader_resize (p : Resizing) :
    Method.reader.fromValue? (.tableOf [("session/resize", p.json)]) =
      .ok (Method.«session/resize» p.cols (some p.name) p.rows none) := reader_object rfl

theorem reader_wait (p : Named) :
    Method.reader.fromValue? (.tableOf [("session/wait", p.json)]) =
      .ok (Method.«session/wait» p.name) := reader_object rfl

attribute [local simp] Remote.named Remote.attaching List.lookup Api.parse Commands.lookup
  Commands.table Api.readLine Api.readOptions Api.endOptions Api.splitNames Api.ofLine Api.listView
  Call.words Call.operands Call.input Call.method Remote.call Call.request? Call.requestOf
  Method.call? Except.toOption Remote.asked toValue_named toValue_listed toValue_attaching
  toValue_starting toValue_sending toValue_renaming toValue_capturing toValue_resizing

theorem Remote.attach_performed (readOnly : Bool) (t : String) (command : List String)
    (name : String) (input : List UInt8) :
    (Remote.call (.attach readOnly t command) name input).bind
        (fun called =>
          ((Method.reader.fromValue? (.tableOf [called])).toOption.bind Method.call?).bind
            fun read => read.request?.toOption) =
      Remote.asked (.attach readOnly t command) name input := by
  cases command with
  | nil => cases readOnly <;> simp (config := { decide := true }) [reader_attach, methods]
  | cons word words =>
    have bound : 0 < Commands.table.length := by simp [Commands.table]
    have row : Commands.lookup "attach" = some Commands.table[0] :=
      Commands.lookup_word _ (List.getElem_mem bound)
    have attach : Commands.table[0].op = .attach := by simp [Commands.table]
    have flags := Api.table_flags _ (List.getElem_mem bound)
    have fits : Commands.table[0].named.Fits [name] (word :: words) := by
      simp [Commands.table, Commands.Named.Fits]
    cases readOnly
    · have read :
        Api.readLine Commands.table[0] ("--" :: name :: word :: words) =
          some ⟨"attach", [], [name], word :: words⟩ :=
        (Api.readLine_line (line := ⟨"attach", [], [name], word :: words⟩)
            (by simp [Commands.table]) (by simp) flags fits (by simp)).2
      have parsed :
        Api.parse ("attach" :: "--" :: name :: word :: words) =
          some (.attach false name (word :: words)) := by
        simp only [Api.parse, row, Option.bind_some, read, attach]
        rfl
      simp (config := { decide := true }) [reader_attach, methods, parsed, -Api.parse]
    · have read :
        Api.readLine Commands.table[0] ("--read-only" :: "--" :: name :: word :: words) =
          some ⟨"attach", ["--read-only"], [name], word :: words⟩ :=
        (Api.readLine_line (line := ⟨"attach", ["--read-only"], [name], word :: words⟩)
            (by simp [Commands.table]) (by simp [Commands.table]) flags fits (by simp)).2
      have unparsed :
        Api.parse ("attach" :: "--read-only" :: "--" :: name :: word :: words) = none := by
        simp only [Api.parse, row, Option.bind_some, read, attach]
        rfl
      simp (config := { decide := true }) [reader_attach, methods, unparsed, -Api.parse]

theorem Remote.call_performed (request : Api.Request) (name : String) (input : List UInt8) :
    (Remote.call request name input).bind
        (fun called =>
          ((Method.reader.fromValue? (.tableOf [called])).toOption.bind Method.call?).bind
            fun read => read.request?.toOption) =
      Remote.asked request name input := by
  cases request with
  | kill t => simp (config := { decide := true }) [reader_kill, methods]
  | detach t => simp (config := { decide := true }) [reader_detach, methods]
  | resume t => simp (config := { decide := true }) [reader_resume, methods]
  | rename t new => simp (config := { decide := true }) [reader_rename, methods]
  | serve => simp
  | serveTable readOnly t => simp
  | wait ts => simp (config := { decide := true }) [reader_wait, methods]
  | start t program args => simp (config := { decide := true }) [reader_start, methods]
  | capture history t =>
    cases history <;> simp (config := { decide := true }) [reader_capture, methods]
  | list view => cases view <;> simp (config := { decide := true }) [reader_list, methods]
  | resize t cols
    rows =>
    simp (config := { decide := true }) [reader_resize, methods, Api.parseSize, Nat.toNat?_repr]
    by_cases c : Terminal.Vt.clampDim cols = cols <;>
      by_cases r : Terminal.Vt.clampDim rows = rows <;>
      simp [c, r]
  | send t input =>
    cases input <;> simp (config := { decide := true }) [reader_send, methods, Base64.decode_encode]
  | attach readOnly t command => exact Remote.attach_performed readOnly t command name input

theorem Remote.rows_keys (host : String) (records : List Record) :
    (Remote.rows host records).map Record.key =
      (records.filter fun record => Linger.Target.Name.accept record.key == some record.key).map
        fun record => record.key ++ "@" ++ host := by
  simp only [Remote.rows, Remote.row, List.map_map, Function.comp_def]
  congr 1

theorem Remote.row_hostRow (host : String) (record : Record) :
    Remote.row host record =
      Remote.hostRow Linger.Display.status Linger.Target.Remote.scrub host record := by
  simp only [Remote.row, Remote.hostRow, Linger.Display.Listing.rowStatus_ofRow,
    Linger.Display.Listing.statusFields, Linger.Display.status_name,
    Linger.Display.status_attentionName, List.cons_append, List.nil_append]

theorem Remote.rows_hostRow (host : String) (records : List Record) :
    Remote.rows host records =
      (records.filter fun record => Linger.Target.Name.accept record.key == some record.key).map
        (Remote.hostRow Linger.Display.status Linger.Target.Remote.scrub host) := by
  unfold Remote.rows
  congr 1
  funext record
  exact Remote.row_hostRow host record

theorem Remote.found_answer (answer : Os.Answer) (shows : Shows) :
    Api.answer (Remote.found answer shows) = answer := by
  unfold Remote.found
  split
  · rename_i ending _
    split
    · rename_i same
      simp [Api.answer, Api.Found.answer, same]
    · simp [Api.answer, Api.Found.answer]
  · simp [Api.answer, Api.Found.answer]

theorem Remote.said_eq (host : String) (shows : Shows) :
    Remote.said host shows =
      (shows.said?.getD []).map fun text =>
        Linger.Target.Remote.scrub host ++ ": " ++ Linger.Target.Remote.scrub text := rfl

theorem Remote.unheard_eq (host : String) (errors : List String) :
    Remote.Unheard Remote.unheard Linger.Target.Remote.scrub host errors := rfl

theorem Remote.listing_eq (hosts : List (String × Option (List Record))) :
    Remote.Listing Remote.rows Remote.listing hosts := rfl

theorem Remote.overdue_eq (host : String) (untold : Bool) (errors : List String) :
    Remote.Overdue Remote.overdueSays Linger.Target.Remote.scrub host untold errors := rfl

theorem Remote.overdue_written (method : String) :
    Remote.overdue method true = if method ∈ Remote.reads then .late else .untold := by
  by_cases h : method ∈ Remote.reads <;> simp [Remote.overdue, h]

theorem Remote.dead_eq (host : String) (untold : Bool) (errors : List String) :
    Remote.Dead Remote.deadSays Linger.Target.Remote.scrub host untold errors := rfl

theorem shown_ends {m : Session.Wire.Msg} (ends : m.ends = true) (rest : List Session.Wire.Msg) :
    Session.Wire.shown (m :: rest) = [] := by
  cases m <;>
    first
    | rfl
    | cases ends

theorem ending_ends (closed : Value) :
    (Remote.ending closed).ends = true ∧ (Remote.ending closed).Fits := by
  unfold Remote.ending
  split <;> refine ⟨rfl, ?_⟩
  · simp [Session.Wire.Msg.Fits]
  · simp [Session.Wire.Msg.Fits]
  · simp only [Session.Wire.Msg.Fits, Session.Wire.maxPayload, Remote.endedText]
    decide

theorem output_notification {update : Value} {value : Value}
    (named : member? "subscription" update = some value) :
    ExactJSON.RPC.notification? (Remote.output update) = some ("session/output", update) := by
  cases update with
  | table members => exact notification?_table "session/output" members
  | _ => simp [member?] at named

theorem relay_output {id : Id} {bytes : List UInt8} {update : Value}
    (carried : Carries id bytes update) :
    Remote.relay id (Remote.output update) =
      Remote.outputFrames bytes ++
        match member? "closed" update with
        | some closed => [Remote.ending closed]
        | none => [] := by
  obtain ⟨named, text, data, decoded⟩ := carried
  simp only [Remote.relay, output_notification named, named, Option.bind_some, Id.of_value,
    ↓reduceIte, data, decoded, Option.getD_some]
  rfl

theorem Remote.relays (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8) :
    Remote.Relays Remote.relay Remote.keys id stream typed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction stream with
    | nil => simp [shown_nil]
    | cons first rest ih =>
      intro carried closedLast
      have relayed := relay_output (carried first (by simp))
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, relayed, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil]
        constructor
        · intro m member
          rw [List.mem_append] at member
          rcases member with frame | closedPart
          · exact outputFrames_fit _ m frame
          · split at closedPart
            · simp only [List.mem_singleton] at closedPart
              exact closedPart ▸ (ending_ends _).2
            · cases closedPart
        · rw [shown_outputFrames]
          split
          · simp [shown_ends (ending_ends _).1]
          · simp [shown_nil]
      | cons second
        more =>
        have opened : member? "closed" first.1 = none := closedLast first (by simp)
        obtain ⟨fits, shows⟩ :=
          ih (fun update member => carried update (List.mem_cons_of_mem _ member))
            (fun update member =>
              closedLast update
                (by
                  rw [List.dropLast_cons_of_ne_nil (by simp)]
                  exact List.mem_cons_of_mem _ member))
        rw [opened] at relayed
        simp only [List.append_nil] at relayed
        constructor
        · intro m member
          rw [List.flatMap_cons, relayed, List.mem_append] at member
          rcases member with frame | later
          · exact outputFrames_fit _ m frame
          · exact fits m later
        · rw [List.flatMap_cons, relayed, shown_outputFrames, shows]
          simp
  · intro params named closed
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp closed
    refine ⟨Remote.ending value, ?_, (ending_ends value).1⟩
    simp only [Remote.relay, output_notification named, named, Option.bind_some, Id.of_value,
      ↓reduceIte, found]
    simp
  · intro message unnotified unanswered
    simp only [Remote.relay, unnotified, unanswered]
  · refine ⟨?_, Base64.encode typed, ?_, Base64.decode_encode typed⟩ <;>
      simp [Remote.keys, Keys.json, member?_tableOf, List.lookup]

theorem Remote.relays_rejects_undecoded :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays Remote.undecoded Remote.keys id stream typed := by
  intro h
  have carried : Carries (.integer 2) [0] (Remote.keys (.integer 2) [0]) :=
    (Remote.relays (.integer 2) [] [0]).2.2.2
  have shown :=
    ((h (.integer 2) [(Remote.keys (.integer 2) [0], [0])] []).1
        (fun update member => by
          simp at member; subst member; exact carried)
        (by simp)).2
  simp [Remote.undecoded, Remote.keys, Keys.json, Remote.output, member?_tableOf, List.lookup,
    Base64.encode, Base64.encodeTo, ExactJSON.RPC.RequestId.value, shown_nil,
    shown_cons_output] at shown

theorem Remote.outputRequest_output (l : List (String × Value))
    (output : l.lookup "method" = some (.string "session/output")) :
    Remote.outputRequest (Value.tableOf l) =
      .tableOf (l.filter fun member => member.1 != "id") := by
  obtain ⟨ms, eq, listed⟩ := tableOf_members l
  rw [eq]
  simp only [Remote.outputRequest, listed, output]
  exact tableOf_filterKeys l (fun k => k != "id") ms listed

theorem Remote.relays_rejects_outputRequest :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays (fun id message => Remote.relay id (Remote.outputRequest message)) Remote.keys
          id stream typed := by
  intro h
  have carried : Carries (.integer 2) [97] (Remote.keys (.integer 2) [97]) :=
    (Remote.relays (.integer 2) [] [97]).2.2.2
  have relayed :
    Remote.relay (.integer 2)
        (Remote.outputRequest
          (.tableOf
            [("id", .integer 3), ("jsonrpc", .string "2.0"), ("method", .string "session/output"),
              ("params", Remote.keys (.integer 2) [97])])) =
      [] :=
    (h (.integer 2) [] []).2.2.1
      (.tableOf
        [("id", .integer 3), ("jsonrpc", .string "2.0"), ("method", .string "session/output"),
          ("params", Remote.keys (.integer 2) [97])])
      (notification?_id (k := .integer 3)
        (by simp [member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.value]))
      (by simp [ExactJSON.RPC.response?, ExactJSON.get?_tableOf, List.lookup])
  have taken :
    Remote.outputRequest
        (.tableOf
          [("id", .integer 3), ("jsonrpc", .string "2.0"), ("method", .string "session/output"),
            ("params", Remote.keys (.integer 2) [97])]) =
      Remote.output (Remote.keys (.integer 2) [97]) := by
    rw [Remote.outputRequest_output]
    · simp [Remote.output]
    · simp [List.lookup]
  rw [taken, relay_output carried] at relayed
  have shown := congrArg Session.Wire.shown relayed
  rw [shown_outputFrames] at shown
  simp [shown_nil] at shown

theorem targetHost_parseTarget (target : String) (parsed : Linger.Target.Remote.Target)
    (taken : Linger.Target.Remote.parseTarget target = some parsed) :
    targetHost target = parsed.host := by
  simp only [Linger.Target.Remote.parseTarget, Linger.Target.impl,
    Linger.Target.Remote.targetOf] at taken
  split at taken
  · cases taken
    rfl
  · cases taken

end Linger.App.Serve
