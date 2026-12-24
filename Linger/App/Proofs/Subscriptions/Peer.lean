module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Peer
import all Linger.App.Proofs.Serve
import Linger.App.Proofs.Readers
import all Linger.App.Proofs.Table

/-! # Subscriptions are exact: what a peer gets wrong

The refutations behind the kills of `subscriptions_exact` whose wrong part is serve-table 2's peer,
linger's (`Linger.App.Serve.peer`), with one way it starts, reads its states, reads the pane's
controls or steps made wrong (`Peer.Machine`). Each refutes a leaf of `Peer.Projects`, of the
peer's start, of a state it starts in or reaches, its table ended or not, and of a line of the
pane's or a message of `serve`'s chosen for it. -/

namespace Linger.App.Serve.Table

open ExactJSON.RPC (request notification)
open ExactJSON

/-! ## Lines and states -/

/-- A writable peer's table has not ended when it starts. -/
theorem Peer.fresh_live : Peer.State.ended (Peer.start "x" false).1 = false := rfl

/-- A notification's method. -/
theorem Peer.method_notification (method : String) (params : Value) :
    member? "method" (notification method params) = some (.string method) := by
  simp [notification, member?_tableOf, List.lookup]

/-- A notification's params. -/
theorem Peer.params_notification (method : String) (params : Value) :
    member? "params" (notification method params) = some params := by
  simp [notification, member?_tableOf, List.lookup]

/-- A request's id. -/
theorem Peer.id_request (id : Id) (method : String) (params : Value) :
    member? "id" (request id method params) = some id.value := by
  simp [request, member?_tableOf, List.lookup]

/-- A notification of the pane's is a request object with no id, its method and its params. -/
theorem Peer.request?_notification (method : String) (ms : List (String × Value)) :
    RPC.request? (notification method (.tableOf ms)) = some (none, method, .tableOf ms) :=
  RPC.request?_notification method rfl

/-- `ui/resize` to 1 by 1, by the id 1. -/
theorem Peer.sized_line :
    RPC.request?
          (request (.integer 1) "ui/resize"
            (.tableOf [("cols", .integer 1), ("rows", .integer 1)])) =
        some
          (some (.integer 1), "ui/resize", .tableOf [("cols", .integer 1), ("rows", .integer 1)]) ∧
      Peer.Control.reader.fromValue?
          (.tableOf [("ui/resize", .tableOf [("cols", .integer 1), ("rows", .integer 1)])]) =
        .ok (.«ui/resize» 1 1) :=
  ⟨request?_request (.integer 1) "ui/resize" _, Peer.Control.reader_json (.«ui/resize» 1 1)⟩

/-- What a writable peer that has handed `serve` nothing does with a request of the pane's, by the
id 1, of a control it reads: it hands `serve` the control's request, under the id 2. -/
theorem Peer.fresh_control {v : Value} {method : String} {params : Value} {c : Peer.Control}
    (asked : RPC.request? v = some (some (.integer 1), method, params))
    (read : Peer.Control.reader.fromValue? (.tableOf [(method, params)]) = .ok c) :
    Peer.step (Peer.start "x" false).1 (.pane (.ok v)) =
      ({ readsOnly := false, handed := 1, asked := [(.integer 2, .integer 1)] },
        [.ask (Peer.handing (.integer 2) c)]) := by
  rw [Peer.step_pane Peer.fresh_live]
  simp only [Peer.heard, asked, Peer.control_read _ _ _ _ _ read]
  rfl

/-- A frame of an empty grid, the first. -/
abbrev Peer.firstFrame : Frame :=
  { version := 1, rows := 0, cols := 0, changed := [],
    cursor := { x := 0, y := 0, visible := true }, title := "" }

/-! ## Parts of values -/

/-- An object is a part of another only when it has at most as many members. -/
theorem Peer.part_size {ms ns : ExactJSON.Members none} (part : (Value.table ms).Part (.table ns)) :
    ms.toList.length ≤ ns.toList.length := by
  cases part with
  | table members => exact members.length_le

/-- An object of one member is a part of another of one member only when their keys are one, and
the first member's value is a part of the second's. -/
theorem Peer.part_one {k k' : String} {v w : Value}
    (part : (Value.tableOf [(k, v)]).Part (.tableOf [(k', w)])) : k = k' ∧ v.Part w := by
  have one (k : String) (v : Value) : Value.tableOf [(k, v)] = .table (.cons k rfl v .nil) :=
    ExactJSON.Derive.ofTag_eq k v
  rw [one k v, one k' w] at part
  cases part with
  | table members =>
    cases members with
    | keep inner _ => exact ⟨rfl, inner⟩
    | drop rest => cases rest

/-- The peer reads no control of the object whose one member is `x`, which is no method of
serve-table 2's: a control's object, which is what the reader sees of the value it reads, is no
part of it. -/
theorem Peer.unread_x :
    ∃ why, Peer.Control.reader.fromValue? (.tableOf [("x", .tableOf [])]) = .error why := by
  cases read : Peer.Control.reader.fromValue? (.tableOf [("x", .tableOf [])]) with
  | error why => exact ⟨why, rfl⟩
  | ok c =>
    have seen := (Peer.Control.reader_lawful.fromValue_iff c _).mp read
    have part := Peer.Control.reader_lawful.view_part (.tableOf [("x", .tableOf [])])
    rw [seen] at part
    change (Peer.Control.json c).Part _ at part
    cases c <;> simp [Peer.Control.json] at part <;> exact absurd (Peer.part_one part).1 (by decide)

/-! ## A wrong start or a wrong reading of states -/

/-- A start whose first line is serve-table 1's hello is no projection: the hello is
serve-table 2's. -/
theorem Peer.rejects_oldHello :
    ¬Peer.Projects (Peer.oldHello Peer.start) Peer.State.readOnly Peer.State.version
        Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have first := (h.1 "x" false).1
  simp [Peer.oldHello, hello, helloOne, notification, tableOf_eq_tableOf_iff, List.lookup] at first

/-- A start that asks `serve` for a writable table, whether or not it was asked to be read-only, is
no projection: a read-only start asks for none read-only. -/
theorem Peer.rejects_writableTable :
    ¬Peer.Projects (Peer.startsWritable .table Peer.start) Peer.State.readOnly Peer.State.version
        Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have asked := (h.1 "x" true).2.1
  simp [Peer.startsWritable, Peer.start, Peer.asks, Peer.handshake, request, notification,
    Tabling.json, optional, tableOf_eq_tableOf_iff, List.lookup] at asked

/-- A start that starts in a writable state, whether or not it was asked to be read-only, is no
projection: a read-only start starts writable. -/
theorem Peer.rejects_writableState :
    ¬Peer.Projects (Peer.startsWritable .state Peer.start) Peer.State.readOnly Peer.State.version
        Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have kept := (h.1 "x" true).2.2.1
  simp [Peer.startsWritable, Peer.start, Peer.State.readOnly] at kept

/-- A peer that reads the number of the last frame written as one past it is no projection: it
starts having written frame 1. -/
theorem Peer.rejects_countsFrames :
    ¬Peer.Projects Peer.start Peer.State.readOnly (fun s => Peer.State.version s + 1)
        Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have counted := (h.1 "x" false).2.2.2.1
  simp at counted

/-- A peer that reads every state as one whose table ended is no projection: it starts ended. -/
theorem Peer.rejects_endedAlways :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version (fun _ => true)
        Peer.Control.reader Peer.step := by
  intro h
  have fresh := (h.1 "x" false).2.2.2.2
  simp at fresh

/-- A peer that reads a state whose table ended as read-only is no projection: a writable peer
whose table's request `serve` refuses becomes read-only. -/
theorem Peer.rejects_endedReadOnly :
    ¬Peer.Projects Peer.start (fun s => Peer.State.readOnly s || Peer.State.ended s)
        Peer.State.version Peer.State.ended Peer.Control.reader Peer.step := by
  intro h
  have kept :=
    h.2.1 (Peer.start "x" false).1 (.serve (RPC.response Peer.table (.error RPC.invalidRequest)))
  rw [Peer.step_serve Peer.fresh_live, Peer.told_table] at kept
  simp [Peer.start, Peer.State.readOnly, Peer.State.ended] at kept

/-! ## A wrong reader of controls -/

/-- A reader that reads `ui/resize`'s columns as its rows is no projection: it reads the object of
`ui/resize` to 2 by 1 as `ui/resize` to 1 by 2, though it sees the object whole. -/
theorem Peer.rejects_crossed :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        (Peer.Control.crossed Peer.Control.reader) Peer.step := by
  intro h
  have own :=
    (h.2.2.1.1.fromValue_iff (.«ui/resize» 2 1) (Peer.Control.json (.«ui/resize» 2 1))).mpr
      (h.2.2.1.1.view_toValue _)
  have crossed :
    (Peer.Control.crossed Peer.Control.reader).fromValue? (Peer.Control.json (.«ui/resize» 2 1)) =
      .ok (.«ui/resize» 1 2) := by
    show
      (match Peer.Control.reader.fromValue? (Peer.Control.json (.«ui/resize» 2 1)) with
        | .ok (.«ui/resize» cols rows) =>
          (.ok (.«ui/resize» rows cols) : Except String Peer.Control)
        | read => read) =
        _
    rw [Peer.Control.reader_json]
  change
    (Peer.Control.crossed Peer.Control.reader).fromValue? (Peer.Control.json (.«ui/resize» 2 1)) =
      .ok (.«ui/resize» 2 1) at own
  rw [crossed] at own
  simp at own

/-- A reader that reads and sees `ui/resize` of columns alone as a square of them is no projection:
what it sees of `ui/resize` of 3 columns, `ui/resize` to 3 by 3, is no part of it. -/
theorem Peer.rejects_square :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        (Peer.Control.square Peer.Control.reader) Peer.step := by
  intro h
  have part := h.2.2.1.1.view_part (.tableOf [("ui/resize", .tableOf [("cols", .integer 3)])])
  have squared :
    Peer.Control.squared (.tableOf [("ui/resize", .tableOf [("cols", .integer 3)])]) =
      Peer.Control.json (.«ui/resize» 3 3) := by
    simp [Peer.Control.squared, member?_tableOf, List.lookup, Peer.Control.json]
  have seen :
    Peer.Control.reader.view (Peer.Control.json (.«ui/resize» 3 3)) =
      Peer.Control.json (.«ui/resize» 3 3) :=
    Peer.Control.reader_lawful.view_toValue _
  change (Peer.Control.reader.view (Peer.Control.squared _)).Part _ at part
  rw [squared, seen] at part
  have inner := (Peer.part_one part).2
  have kept := tableOf_part_lookup inner "rows" (by simp [List.lookup])
  simp [List.lookup] at kept

/-- A reader that sees nothing of an object of more than one member is no projection: of the object
of `ui/input` of `a` and `ui/resize` to 1 by 1, it sees nothing, though `ui/input` of `a`'s object is
a part of it. -/
theorem Peer.rejects_blindToMany :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        (Peer.Control.blindToMany Peer.Control.reader) Peer.step := by
  intro h
  obtain ⟨ms, -, listed⟩ :=
    tableOf_listed
      [("ui/input", .tableOf [("bytes", .string "a")]),
        ("ui/resize", .tableOf [("cols", .integer 1), ("rows", .integer 1)])]
      (by
        apply ExactJSON.Derive.keysIncrease_cons
        repeat refine ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl) ?_
        exact ExactJSON.Derive.keysIncreaseFrom_nil)
  have part : (Peer.Control.json (.«ui/input» "a")).Part (.table ms) := by
    show Value.Part (.tableOf [("ui/input", .tableOf [("bytes", .string "a")])]) _
    rw [tableOf_one "ui/input"]
    exact
      .table
        (by
          rw [listed]; exact .keep (Value.Part.refl _) (.drop .nil))
  have maximal :
    (Value.tableOf [("ui/input", .tableOf [("bytes", .string "a")])]).Part (.tableOf []) := by
    have seen := h.2.2.1.1.view_max (.«ui/input» "a") (.table ms) part
    change
      (Peer.Control.json (.«ui/input» "a")).Part
        (if ms.toList.length ≤ 1 then Peer.Control.reader.view (.table ms) else .tableOf []) at seen
    rw [listed] at seen
    exact seen
  have kept := tableOf_part_lookup maximal "ui/input" (by simp)
  simp at kept

/-- A reader that sees all of a value, an exact codec, is no projection: of a call of `ui/foo`, a
method no control has, it sees the call, where the controls' params see nothing. -/
theorem Peer.rejects_strict {σ : Type} {start : String → Bool → σ × List Peer.Effect}
    {readOnly : σ → Bool} {version : σ → Nat} {ended : σ → Bool}
    {step : σ → Peer.Event → σ × List Peer.Effect} :
    ¬Peer.Projects start readOnly version ended (Peer.Control.strict Peer.Control.reader) step := by
  intro h
  have seen := congrFun h.2.2.1.2.1 (.tableOf [("ui/foo", .tableOf [])])
  rw [tableOf_nil, tableOf_one] at seen
  revert seen
  decide

/-- A reader that sees nothing of a call by position is no projection: of `ui/input` called with an
array, it sees nothing, where the controls' params see the call's method. -/
theorem Peer.rejects_blindToArrays {σ : Type} {start : String → Bool → σ × List Peer.Effect}
    {readOnly : σ → Bool} {version : σ → Nat} {ended : σ → Bool}
    {step : σ → Peer.Event → σ × List Peer.Effect} :
    ¬Peer.Projects start readOnly version ended (Peer.Control.blindToArrays Peer.Control.reader)
        step := by
  intro h
  have seen := congrFun h.2.2.1.2.1 (.tableOf [("ui/input", .array #[])])
  rw [tableOf_one] at seen
  change Value.tableOf [] = _ at seen
  rw [tableOf_nil] at seen
  revert seen
  decide

/-- A reader that refuses each control saying `why`, whatever it lacks, is no projection when `why`
is not why: of `ui/input` without its bytes, it says `why`, where the controls' params say its key
`bytes` is missing. -/
theorem Peer.rejects_saying {σ : Type} {start : String → Bool → σ × List Peer.Effect}
    {readOnly : σ → Bool} {version : σ → Nat} {ended : σ → Bool}
    {step : σ → Peer.Event → σ × List Peer.Effect} {why : String}
    (differs : Params.callWhy Peer.Control.params "ui/input" (.table .nil) ≠ some why) :
    ¬Peer.Projects start readOnly version ended (Peer.Control.saying why Peer.Control.reader)
        step := by
  intro h
  obtain ⟨e, unread⟩ :
    ∃ e, Peer.Control.reader.fromValue? (.tableOf [("ui/input", .tableOf [])]) = .error e := by
    cases read : Peer.Control.reader.fromValue? (.tableOf [("ui/input", .tableOf [])]) with
    | error e => exact ⟨e, rfl⟩
    | ok c =>
      have seen := (Peer.Control.reader_lawful.fromValue_iff c _).mp read
      have part := Peer.Control.reader_lawful.view_part (.tableOf [("ui/input", .tableOf [])])
      rw [seen] at part
      change (Peer.Control.json c).Part _ at part
      cases c <;> simp [Peer.Control.json] at part
      all_goals
        first
        | exact absurd (Peer.part_one part).1 (by decide)
        | exact absurd (tableOf_part_lookup (Peer.part_one part).2 "bytes" (by simp)) (by simp)
  have refused :
    (Peer.Control.saying why Peer.Control.reader).fromValue?
        (.tableOf [("ui/input", .tableOf [])]) =
      .error why := by
    show (Peer.Control.reader.fromValue? _).mapError _ = _
    rw [unread]
    rfl
  have says := h.2.2.1.2.2 "ui/input" (.tableOf []) why (List.mem_cons_self ..) refused
  rw [tableOf_nil] at says
  exact differs says

/-! ## A wrong ending -/

/-- A peer that starts over once its table ended is no projection: its table no longer ended. -/
theorem Peer.rejects_restarts :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader
        (Peer.restarts Peer.start Peer.State.readOnly Peer.State.ended Peer.step) := by
  intro h
  have stays :=
    (h.2.2.2.1 ({ readsOnly := false, ending := some Peer.refused } : Peer.StateRec)
        (.pane (.error { offset := 0, message := "" })) rfl).2
  simp [Peer.restarts, Peer.State.ended, Peer.start] at stays

/-- An update of a table as a wrong peer reads it, without its `closed`: the update that is not its
table's last. -/
theorem Peer.unclosed_update (f : Frame) (closed : Result) :
    Peer.unclosed (notification "session/table/changed" (update Peer.table f (some closed))) =
      notification "session/table/changed" (update Peer.table f none) := by
  simp [Peer.unclosed_tableOf, update, optional, Frame.lead, Frame.head, Frame.tail]

/-- A peer that takes no update of its table for its last is no projection: the last update of a
writable peer's table leaves it not ended. -/
theorem Peer.rejects_unclosing :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.unclosing Peer.step) := by
  intro h
  have last := h.2.2.2.2.1 (Peer.start "x" false).1 Peer.firstFrame { answer := "done", code := 0 }
  simp only [Peer.unclosing, Peer.unclosed_update] at last
  rw [Peer.step_serve Peer.fresh_live, Peer.told_update] at last
  simp [Peer.start, Peer.State.ended] at last

/-- A peer that keeps its state at the answer of its table's request is no projection: an answer
that is no `done` leaves a writable peer's table not ended. -/
theorem Peer.rejects_keptAnswer :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.keepsOn .answer Peer.step) := by
  intro h
  have ends := h.2.2.2.2.2.1 (Peer.start "x" false).1 (.tableOf []) (by simp [member?_tableOf])
  obtain ⟨method, id, result, _⟩ := Peer.response_members Peer.table (.ok (.tableOf []))
  simp [Peer.keepsOn, Peer.Event.occasion?, method, id, result, Peer.start,
    Peer.State.ended] at ends

/-- A peer that keeps its state at `serve`'s refusal of its table's request is no projection: the
refusal leaves a writable peer's table not ended. -/
theorem Peer.rejects_keptRefusal :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.keepsOn .refusal Peer.step) := by
  intro h
  have ends := h.2.2.2.2.2.2.1 (Peer.start "x" false).1 RPC.invalidRequest
  obtain ⟨method, id, result, error⟩ := Peer.response_members Peer.table (.error RPC.invalidRequest)
  simp [Peer.keepsOn, Peer.Event.occasion?, method, id, result, error, Peer.start,
    Peer.State.ended] at ends

/-! ## A wrong answer of the pane's lines -/

/-- A peer that answers a line that is no JSON text with a parse error without its data is no
projection. -/
theorem Peer.rejects_dataless :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.dataless Peer.step) := by
  intro h
  have answered := h.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 { offset := 0, message := "" } rfl
  simp only [Peer.dataless] at answered
  rw [Peer.step_pane Peer.fresh_live] at answered
  simp [Peer.heard, RPC.response, RPC.Error.value, RPC.parseError, tableOf_eq_tableOf_iff,
    List.lookup] at answered

/-- A peer that answers nothing to a line that is no request object is no projection: it answers
nothing to `null`. -/
theorem Peer.rejects_ignoresInvalid :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.ignoresInvalid Peer.step) := by
  intro h
  have answered := h.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 .null rfl rfl
  simp [Peer.ignoresInvalid, RPC.request?, ExactJSON.Value.get?] at answered

/-- A peer that takes a notification of the pane's for a request with id null is no projection: a
writable peer hands `serve` the keys of a notification `ui/input`. -/
theorem Peer.rejects_nullId :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.nullId Peer.step) := by
  intro h
  have quiet :=
    h.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1
      (notification "ui/input" (.tableOf [("bytes", .string "")])) "ui/input"
      (.tableOf [("bytes", .string "")]) (Peer.request?_notification _ _)
  simp only [Peer.nullId, Peer.request?_notification] at quiet
  rw [Peer.step_pane Peer.fresh_live] at quiet
  simp only [Peer.heard, request?_request, Peer.control_read _ _ _ _ _ Peer.typed_line.2] at quiet
  simp [Peer.start, Peer.State.readOnly] at quiet

/-- A peer that refuses a control it does not read by id null is no projection: it refuses `x`, of
the id 1, by id null. -/
theorem Peer.rejects_nullRefusal :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.nullRefusal Peer.Control.reader Peer.step) := by
  intro h
  obtain ⟨why, unread⟩ := Peer.unread_x
  have refused :
    Peer.refusal Peer.Control.reader "x" (.tableOf []) =
      some (Peer.callError "x" (.tableOf []) why) := by
    rw [Peer.refusal_reader, unread]
  have answered :=
    h.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 (request (.integer 1) "x" (.tableOf []))
      (.integer 1) "x" (.tableOf []) _ rfl (request?_request _ _ _) refused
  simp only [Peer.nullRefusal, request?_request, refused] at answered
  simp [RPC.response, RPC.RequestId.value, tableOf_eq_tableOf_iff, List.lookup] at answered

/-! ## A wrong control -/

/-- A peer that takes `serve`'s refusal of a control it handed it for its success is no
projection: it answers a writable peer's `ui/input` of no text, refused, with frame 0. -/
theorem Peer.rejects_takesRefusals :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.takesRefusals Peer.step) := by
  intro h
  obtain ⟨_, k, _, asked, _, answers⟩ :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 _ (.integer 1) "ui/input"
      (.tableOf [("bytes", .string "")]) "" _ rfl rfl Peer.typed_line.1 Peer.typed_line.2 rfl
  have pane :
    ∀ read,
      Peer.takesRefusals Peer.step (Peer.start "x" false).1 (.pane read) =
        Peer.step (Peer.start "x" false).1 (.pane read) :=
    fun _ => rfl
  simp only [pane, Peer.fresh_control Peer.typed_line.1 Peer.typed_line.2] at asked answers
  simp only [Peer.asks, List.filterMap_cons, List.filterMap_nil, List.cons.injEq, and_true,
    Peer.handing] at asked
  have same := congrArg (member? "id") asked
  rw [Peer.id_request, Peer.id_request] at same
  have named : k = .integer 2 := (Id.value_inj (Option.some.inj same)).symm
  subst named
  have refused := answers [] (.error RPC.invalidRequest) (fun _ no => by cases no) rfl
  obtain ⟨_, id, _, error⟩ := Peer.response_members (.integer 2) (.error RPC.invalidRequest)
  have other : ((RPC.RequestId.integer 2 : Id) = Peer.table) = False := eq_false (by decide)
  simp only [Peer.run, List.foldl_nil, Peer.takesRefusals, id, error, Option.bind_some, Id.of_value,
    other, ↓reduceIte] at refused
  rw [Peer.step_serve rfl,
    Peer.told_answer _ (.integer 2) (.integer 1) [] rfl (by decide) (.ok .null)] at refused
  simp [RPC.response, Except.map, tableOf_eq_tableOf_iff, List.lookup] at refused

/-- A peer that answers `ui/resize` at once, before `serve` took its size, is no projection. -/
theorem Peer.rejects_eagerResize :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.eagerOn .resize Peer.step) := by
  intro h
  have handed :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 _ (.integer 1) "ui/resize"
        (.tableOf [("cols", .integer 1), ("rows", .integer 1)]) 1 1 _ rfl rfl Peer.sized_line.1
        Peer.sized_line.2 rfl).1
  simp only [Peer.eagerOn, Peer.Kind.method, Peer.sized_line.1, ↓reduceIte, Peer.writes,
    List.filterMap_cons] at handed
  simp at handed

/-- `ui/keys` of no key events, by the id 1. -/
theorem Peer.keyed_line :
    RPC.request? (request (.integer 1) "ui/keys" (.tableOf [("events", .array #[])])) =
        some (some (.integer 1), "ui/keys", .tableOf [("events", .array #[])]) ∧
      Peer.Control.reader.fromValue? (.tableOf [("ui/keys", .tableOf [("events", .array #[])])]) =
        .ok (.«ui/keys» []) :=
  ⟨request?_request (.integer 1) "ui/keys" _, Peer.Control.reader_json (.«ui/keys» [])⟩

/-- A peer that hands `serve` nothing of a `ui/keys` request is no projection: a writable peer
hands it no `session/keys` of no key events. -/
theorem Peer.rejects_keyless :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.keyless Peer.step) := by
  intro h
  obtain ⟨k, asked, _⟩ :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 _ (.integer 1) "ui/keys"
        (.tableOf [("events", .array #[])]) [] _ rfl rfl Peer.keyed_line.1 Peer.keyed_line.2 rfl).2
  simp only [Peer.keyless, Peer.keyed_line.1] at asked
  simp [Peer.asks] at asked

/-- A peer that hands `serve` each `ui/resize` twice is no projection. -/
theorem Peer.rejects_sizesTwice :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.sizesTwice Peer.step) := by
  intro h
  obtain ⟨k, asked, _⟩ :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Peer.start "x" false).1 _ (.integer 1) "ui/resize"
        (.tableOf [("cols", .integer 1), ("rows", .integer 1)]) 1 1 _ rfl rfl Peer.sized_line.1
        Peer.sized_line.2 rfl).2
  simp only [Peer.sizesTwice, Peer.sized_line.1,
    Peer.fresh_control Peer.sized_line.1 Peer.sized_line.2] at asked
  simp [Peer.asks] at asked

/-! ## A wrong answer of `serve`'s messages -/

/-- A peer that writes to the pane `serve`'s other notifications is no projection: it writes
`sessions/changed`, which is no frame and no answer. -/
theorem Peer.rejects_passesThrough :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.passesThrough Peer.step) := by
  intro h
  have passed :
    notification "sessions/changed" (.tableOf []) ∈
      Peer.writes
        (Peer.passesThrough Peer.step (Peer.start "x" false).1
            (.serve (notification "sessions/changed" (.tableOf [])))).2 := by
    simp [Peer.passesThrough, Peer.method_notification, Peer.writes, List.filterMap_append]
  rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ passed with ⟨_, same⟩ | ⟨_, r, same⟩
  · simp [notification, tableOf_eq_tableOf_iff, List.lookup] at same
  · cases r <;> simp [notification, RPC.response, tableOf_eq_tableOf_iff, List.lookup] at same

/-- A peer that writes an update of its table with all its params as its frame is no projection: the
frame carries the table's subscription. -/
theorem Peer.rejects_wholeParams :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.wholeParams Peer.step) := by
  intro h
  have framed :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Peer.start "x" false).1 Peer.firstFrame none rfl).1
  simp only [Peer.wholeParams, Peer.method_notification, Peer.params_notification] at framed
  rw [Peer.step_serve Peer.fresh_live, Peer.told_update] at framed
  simp [notification, update, Frame.json, Frame.lead, Frame.head, Frame.tail, optional,
    tableOf_eq_tableOf_iff, List.lookup] at framed

/-- A peer that keeps its state at an update of its table is no projection: it does not hold the
update's number. -/
theorem Peer.rejects_keptUpdate :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.keepsOn .update Peer.step) := by
  intro h
  have held :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Peer.start "x" false).1 Peer.firstFrame none rfl).2
  simp [Peer.keepsOn, Peer.Event.occasion?, Peer.method_notification, Peer.start,
    Peer.State.version] at held

/-! ## A wrong reading of `serve`'s messages -/

/-- No peer awaits an answer before any event. -/
theorem Peer.awaits_nil {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) (k : Id) :
    ¬Peer.Awaits step s [] k := by
  rintro ⟨a, ev, b, split, _, _⟩
  simp at split

/-- A peer that also hands `serve` Ctrl-C at an update of its open table is no projection: the
update's effects are not its frame alone. -/
theorem Peer.rejects_asksAtUpdate :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.asksAtUpdate Peer.State.ended Peer.step) := by
  intro h
  have whole :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Peer.start "x" false).1 Peer.firstFrame none rfl).1
  simp only [Peer.asksAtUpdate, Peer.Event.occasion?, Peer.method_notification, ↓reduceIte,
    Peer.fresh_live, and_self] at whole
  rw [Peer.step_serve Peer.fresh_live, Peer.told_update] at whole
  simp at whole

/-- A peer whose table ends at each update of it is no projection: it ends at one that is no
last. -/
theorem Peer.rejects_endsAtUpdate :
    ¬Peer.Projects (Peer.Machine.endsAtUpdate App.Serve.peer).start
        (Peer.Machine.endsAtUpdate App.Serve.peer).readOnly
        (Peer.Machine.endsAtUpdate App.Serve.peer).version
        (Peer.Machine.endsAtUpdate App.Serve.peer).ended
        (Peer.Machine.endsAtUpdate App.Serve.peer).reader
        (Peer.Machine.endsAtUpdate App.Serve.peer).step := by
  intro h
  have open_ :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ((Peer.start "x" false).1, false) Peer.firstFrame
          none rfl).2.2
      rfl
  simp [Peer.Machine.endsAtUpdate, App.Serve.peer, Peer.Event.occasion?,
    Peer.method_notification] at open_

/-- A peer that, after an update of its table, does nothing with the answer of a control it handed
`serve` is no projection: it does not answer the pane's `ui/input` whose keys `serve` took after
an update. -/
theorem Peer.rejects_forgetsAtUpdate :
    ¬Peer.Projects (Peer.Machine.forgetsAtUpdate App.Serve.peer).start
        (Peer.Machine.forgetsAtUpdate App.Serve.peer).readOnly
        (Peer.Machine.forgetsAtUpdate App.Serve.peer).version
        (Peer.Machine.forgetsAtUpdate App.Serve.peer).ended
        (Peer.Machine.forgetsAtUpdate App.Serve.peer).reader
        (Peer.Machine.forgetsAtUpdate App.Serve.peer).step := by
  intro h
  obtain ⟨_, k, _, asked, _, answers⟩ :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((Peer.start "x" false).1, false) _ (.integer 1) "ui/input"
      (.tableOf [("bytes", .string "")]) "" _ rfl rfl Peer.typed_line.1 Peer.typed_line.2 rfl
  have pane :
    (Peer.Machine.forgetsAtUpdate App.Serve.peer).step ((Peer.start "x" false).1, false)
        (.pane (.ok (request (.integer 1) "ui/input" (.tableOf [("bytes", .string "")])))) =
      (({ readsOnly := false, handed := 1, asked := [(.integer 2, .integer 1)] }, false),
        [.ask (Peer.handing (.integer 2) (.«ui/input» ""))]) := by
    simp only [Peer.Machine.forgetsAtUpdate, App.Serve.peer,
      Peer.fresh_control Peer.typed_line.1 Peer.typed_line.2]
  simp only [pane] at asked answers
  simp only [Peer.asks, List.filterMap_cons, List.filterMap_nil, List.cons.injEq, and_true,
    Peer.handing] at asked
  have same := congrArg (member? "id") asked
  rw [Peer.id_request, Peer.id_request] at same
  have named : k = .integer 2 := (Id.value_inj (Option.some.inj same)).symm
  subst named
  have updated :
    ¬Peer.Answers (notification "session/table/changed" (update Peer.table Peer.firstFrame none))
        (.integer 2) := by
    rintro ⟨r, read⟩
    rw [response?_notification (Peer.notification?_update _ _ _)] at read
    cases read
  have stepped :
    Peer.step
        ({ readsOnly := false, handed := 1, asked := [(.integer 2, .integer 1)] } : Peer.State)
        (.serve (notification "session/table/changed" (update Peer.table Peer.firstFrame none))) =
      ({ readsOnly := false, frames := 1, handed := 1, asked := [(.integer 2, .integer 1)] },
        [.write (notification "screen/changed" Peer.firstFrame.json)]) := by
    rw [Peer.step_serve rfl, Peer.told_update]
    rfl
  have forgot :=
    answers [.serve (notification "session/table/changed" (update Peer.table Peer.firstFrame none))]
      (.ok .null)
      (fun m mem => by
        rw [List.mem_singleton] at mem
        injection mem with mem
        subst mem
        exact updated)
      (by
        simp only [Peer.run, List.foldl_cons, List.foldl_nil, Peer.Machine.forgetsAtUpdate,
          App.Serve.peer, stepped]
        simp [Peer.State.ended])
  have updates :
    (Peer.Event.serve
          (notification "session/table/changed"
            (update Peer.table Peer.firstFrame none))).occasion? =
      some .update := by
    simp [Peer.Event.occasion?, Peer.method_notification]
  have answers : (Peer.Event.serve (RPC.response (.integer 2) (.ok .null))).occasion? = none := by
    simp [Peer.Event.occasion?, RPC.response, member?_tableOf, List.lookup, Peer.table,
      RPC.RequestId.value]
  simp only [Peer.run, List.foldl_cons, List.foldl_nil, Peer.Machine.forgetsAtUpdate,
    App.Serve.peer, stepped, updates, answers] at forgot
  simp at forgot

/-- A peer that writes the pane a frame for a message of `serve`'s it otherwise does nothing with
is no projection: it writes one for an answer of a request it never handed `serve`. -/
theorem Peer.rejects_writesAtIgnored :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader
        (Peer.writesAtIgnored Peer.State.ended Peer.State.version Peer.step) := by
  intro h
  have quiet :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "x" false [] (RPC.response (.integer 7) (.ok .null))
      (fun ⟨_, note, _⟩ => by
        rw [notification?_response] at note; cases note)
      (fun k _ => Peer.awaits_nil _ _ k)
  have told :
    Peer.told (Peer.start "x" false).1 (RPC.response (.integer 7) (.ok .null)) =
      ((Peer.start "x" false).1, []) := by
    simp [Peer.told, notification?_response, response?_response, Peer.table, Peer.answered,
      Peer.start]
  simp only [Peer.run, List.foldl_nil, Peer.writesAtIgnored] at quiet
  simp [Peer.step_serve Peer.fresh_live, told, Peer.fresh_live] at quiet

/-- A peer whose table ends at a message of `serve`'s by its table's request's id that is no
response is no projection: it ends at one whose `error` is no error object. -/
theorem Peer.rejects_endsAtMalformed :
    ¬Peer.Projects (Peer.Machine.endsAtMalformed App.Serve.peer).start
        (Peer.Machine.endsAtMalformed App.Serve.peer).readOnly
        (Peer.Machine.endsAtMalformed App.Serve.peer).version
        (Peer.Machine.endsAtMalformed App.Serve.peer).ended
        (Peer.Machine.endsAtMalformed App.Serve.peer).reader
        (Peer.Machine.endsAtMalformed App.Serve.peer).step := by
  intro h
  have unread :
    ExactJSON.RPC.response? (.tableOf [("error", .integer 5), ("id", .integer 1)]) = none := by
    simp [ExactJSON.RPC.response?, ExactJSON.get?_tableOf, List.lookup]
  have told :
    Peer.told (Peer.start "x" false).1 (.tableOf [("error", .integer 5), ("id", .integer 1)]) =
      ((Peer.start "x" false).1, []) := by
    simp [Peer.told, ExactJSON.RPC.notification?, RPC.request?, ExactJSON.get?_tableOf, List.lookup,
      unread]
  obtain ⟨m, same, reads⟩ :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((Peer.start "x" false).1, false)
      (.serve (.tableOf [("error", .integer 5), ("id", .integer 1)])) rfl
      (by
        simp only [Peer.Machine.endsAtMalformed, App.Serve.peer, Bool.false_eq_true, ↓reduceIte,
          Peer.step_serve Peer.fresh_live, told, unread]
        simp [member?_tableOf, List.lookup, Peer.table, RPC.RequestId.value])
  injection same with same
  subst same
  rcases reads with ⟨_, note, _⟩ | ⟨_, read⟩
  · simp [ExactJSON.RPC.notification?, RPC.request?, ExactJSON.get?_tableOf, List.lookup] at note
  · rw [unread] at read
    cases read

/-- A peer that takes a request of `serve`'s for a notification is no projection: it writes a frame
for a request of `session/table/changed`. -/
theorem Peer.rejects_framesRequests :
    ¬Peer.Projects Peer.start Peer.State.readOnly Peer.State.version Peer.State.ended
        Peer.Control.reader (Peer.framesRequests Peer.step) := by
  intro h
  have asked :
    RPC.request?
        (request (.integer 5) "session/table/changed" (update Peer.table Peer.firstFrame none)) =
      some (some (.integer 5), "session/table/changed", update Peer.table Peer.firstFrame none) :=
    request?_request _ _ _
  have quiet :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "x" false []
      (request (.integer 5) "session/table/changed" (update Peer.table Peer.firstFrame none))
      (fun ⟨_, note, _⟩ => by simp [ExactJSON.RPC.notification?, asked] at note)
      (fun k _ => Peer.awaits_nil _ _ k)
  simp only [Peer.run, List.foldl_nil, Peer.framesRequests, asked] at quiet
  rw [Peer.step_serve Peer.fresh_live, Peer.told_update] at quiet
  simp at quiet

end Linger.App.Serve.Table
