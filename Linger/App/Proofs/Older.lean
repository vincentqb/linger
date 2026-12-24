module

public import Linger.App.CoreCode.RemoteClient
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Frozen
import all Linger.App.CoreSpec.Remote
import all Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.RemoteTable
import all Linger.App.Proofs.Stream
import Linger.App.Proofs.Readers
import all Linger.App.Proofs.RemoteClient

/-! # Older hosts' lines, read as what they are

linger reads the lines older hosts' `serve` wrote (`Frozen.hosts`) as what they are: of each, its
welcome and then its result of a listing are a listing of no record, its welcome and then its
refusal of a call are the usage answer, and its update of an attach shows the bytes it carries; and
257's update of a table, a frame of serve-table 1, gives no look and ends the table. A client that
reads no error whose data is no text reads 243's refusal as no answer, and one that takes no welcome
that lists no `session/table` reads 243's listing as no handshake. -/

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)

/-- A welcome of version 1, of linger 0.1.0 of the build `build`, that lists these methods and
notifications. -/
private def welcomeOf (methods notifications : List String) (build : Nat) : Welcome :=
  { capabilities := { methods, notifications }, protocolVersion := "1",
    serverInfo := { build, name := "linger", version := "0.1.0" } }

/-- The methods the welcome of the `serve` of builds 243 and 245 lists. -/
private def methods243 : List String :=
  ["initialize", "sessions/list", "sessions/subscribe", "session/screen", "session/history",
    "session/attach", "session/start", "session/resume", "session/send", "session/detach",
    "session/kill", "session/rename", "session/capture", "session/resize", "session/wait",
    "session/upgrade", "sessions/unsubscribe", "session/input"]

/-- The notifications the welcome of the `serve` of builds 243 and 245 lists. -/
private def notifications243 : List String :=
  ["sessions/changed", "session/screen/changed", "session/history/changed", "session/output"]

/-- The methods the welcome of the `serve` of build 257 lists. -/
private def methods257 : List String :=
  ["initialize", "sessions/list", "sessions/subscribe", "session/screen", "session/history",
    "session/attach", "session/table", "session/start", "session/resume", "session/send",
    "session/detach", "session/kill", "session/rename", "session/capture", "session/resize",
    "session/wait", "session/upgrade", "sessions/unsubscribe", "session/input"]

/-- The notifications the welcome of the `serve` of build 257 lists. -/
private def notifications257 : List String :=
  ["sessions/changed", "session/screen/changed", "session/history/changed", "session/output",
    "session/table/changed"]

/-- 243's welcome answers `initialize` with a welcome. -/
private theorem welcome243_eq :
    Frozen.welcome243 =
      ExactJSON.RPC.response (.integer 1) (.ok (welcomeOf methods243 notifications243 243).json) :=
  rfl

/-- 245's welcome answers `initialize` with a welcome. -/
private theorem welcome245_eq :
    Frozen.welcome245 =
      ExactJSON.RPC.response (.integer 1) (.ok (welcomeOf methods243 notifications243 245).json) :=
  rfl

/-- 257's welcome answers `initialize` with a welcome. -/
private theorem welcome257_eq :
    Frozen.welcome257 =
      ExactJSON.RPC.response (.integer 1) (.ok (welcomeOf methods257 notifications257 257).json) :=
  rfl

/-- The result of a listing of no record, which says nothing. -/
private def listing : Result :=
  { records? := some [], said? := some [], saidDropped? := some 0, answer := "done", code := 0 }

/-- The listing the older hosts wrote answers the call with a listing of no record. -/
private theorem listed_eq :
    Frozen.listed = ExactJSON.RPC.response (.integer 2) (.ok listing.json) := rfl

/-- 243's refusal answers the call with an error whose data is an object. -/
private theorem refused243_eq :
    Frozen.refused243 =
      ExactJSON.RPC.response (.integer 2)
        (.error
          { code := -32602, message := "invalid params",
            data? := some (.tableOf [("answer", .string "usage"), ("code", .integer 2)]) }) := rfl

/-- 245's and 257's refusal answers the call with an error whose data is text. -/
private theorem refused245_eq :
    Frozen.refused245 =
      ExactJSON.RPC.response (.integer 2)
        (.error
          { code := -32602, message := "Invalid params",
            data? := some (.string "session/kill: missing key \"name\"") }) := rfl

/-- linger reads a host's answer to `initialize`, request 1, in its first line, a response to it.
-/
private theorem answerOf_first {first second : Value} {r : Except ExactJSON.RPC.Error Value}
    (read : ExactJSON.RPC.response? first = some (.integer 1, r)) (key : String) :
    Remote.answerOf [first, second] 1 key = member? key first := by simp [Remote.answerOf, read]

/-- linger reads a host's answer to the call, request 2, in its second line, a response to it,
after a response to `initialize`. -/
private theorem answerOf_second {first second : Value} {r r' : Except ExactJSON.RPC.Error Value}
    (welcomed : ExactJSON.RPC.response? first = some (.integer 1, r))
    (read : ExactJSON.RPC.response? second = some (.integer 2, r')) (key : String) :
    Remote.answerOf [first, second] 2 key = member? key second := by
  simp [Remote.answerOf, welcomed, read]

/-- A host that wrote only a response to `initialize` answered no call. -/
private theorem answerOf_alone {first : Value} {r : Except ExactJSON.RPC.Error Value}
    (read : ExactJSON.RPC.response? first = some (.integer 1, r)) (key : String) :
    Remote.answerOf [first] 2 key = none := by simp [Remote.answerOf, read]

/-- A host that wrote only a response to the call did not answer `initialize`. -/
private theorem answerOf_unwelcomed {first : Value} {r : Except ExactJSON.RPC.Error Value}
    (read : ExactJSON.RPC.response? first = some (.integer 2, r)) (key : String) :
    Remote.answerOf [first] 1 key = none := by simp [Remote.answerOf, read]

/-- A host whose first line answers `initialize` with exactly a welcome of version 1 shook hands.
-/
private theorem shook_first (welcome : Welcome) (speaks : welcome.protocolVersion = "1")
    (second : Value) :
    Remote.Shook [ExactJSON.RPC.response (.integer 1) (.ok welcome.json), second] := by
  refine ⟨welcome, ?_, by simp [versions, protocolVersion, speaks]⟩
  rw [answerOf_first (response?_response _ _)]
  simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

/-- A host's welcome and then its listing of no record are a listing of no record, which says
nothing. -/
private theorem heard_listed (welcome : Welcome) (speaks : welcome.protocolVersion = "1") :
    Remote.heard [ExactJSON.RPC.response (.integer 1) (.ok welcome.json), Frozen.listed] 0 =
      .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } := by
  refine
    (Remote.heard_answered _ _ _ _).mpr
      ⟨shook_first welcome speaks _, .inl ⟨listing, ?_, rfl, rfl, rfl⟩⟩
  rw [listed_eq, answerOf_second (response?_response _ _) (response?_response _ _)]
  simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

/-- A host's welcome and then its refusal of the call are the usage answer, showing nothing. -/
private theorem heard_refusal (welcome : Welcome) (speaks : welcome.protocolVersion = "1")
    (e : ExactJSON.RPC.Error) :
    Remote.heard
        [ExactJSON.RPC.response (.integer 1) (.ok welcome.json),
          ExactJSON.RPC.response (.integer 2) (.error e)]
        0 =
      .answered .usage {} := by
  refine
      (Remote.heard_answered _ _ _ _).mpr
        ⟨shook_first welcome speaks _, .inr ⟨?_, ?_, rfl, rfl⟩⟩ <;>
    rw [answerOf_second (response?_response _ _) (response?_response _ _)] <;>
    simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

/-- An update of the attach 2 that carries bytes in base64 shows exactly those bytes. -/
private theorem shown_output (bytes : List UInt8) :
    Session.Wire.shown
        (Remote.relay (.integer 2)
          (Remote.output
            (.tableOf [("data", .string (Base64.encode bytes)), ("subscription", .integer 2)]))) =
      bytes := by
  have carried :
    Carries (.integer 2) bytes
      (.tableOf [("data", .string (Base64.encode bytes)), ("subscription", .integer 2)]) :=
    ⟨by simp [member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.value], Base64.encode bytes, by
      simp [member?_tableOf, List.lookup], Base64.decode_encode bytes⟩
  rw [relay_output carried, shown_outputFrames]
  simp [member?_tableOf, List.lookup, Session.Wire.shown]

/-- 257's update of a table is the notification of params that name the table 2 and write no
clipboard. -/
private theorem changed257_eq :
    ∃ ms : List (String × Value),
      Frozen.changed257 = notification "session/table/changed" (.tableOf ms) ∧
        member? "subscription" (.tableOf ms) = some (ExactJSON.RPC.RequestId.integer 2).value ∧
        member? "clipboard" (.tableOf ms) = none :=
  ⟨_, rfl, by simp [member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.value], by
    simp [member?_tableOf, List.lookup]⟩

/-- 257's update of a table, a frame of serve-table 1, gives no look and ends the table. -/
private theorem table257 :
    Remote.tableRelay (.integer 2) none Frozen.changed257 = (none, [.err Remote.unadmitted]) := by
  obtain ⟨ms, changed, named, clipless⟩ := changed257_eq
  refine (Remote.tables (.integer 2)).2.1 none _ _ ?_ named fun f _ written => ?_
  · rw [changed]
    exact ExactJSON.RPC.notification?_notification _ rfl
  · rw [((Table.Frame.writtenIn_iff f _).mp written).1] at clipless
    cases clipless

/-- **linger reads what older hosts' `serve` wrote as what it is.** -/
theorem Remote.older : Remote.Older remote.heard remote.relay remote.tableRelay := by
  rw [remote_heard, remote_relay, remote_tableRelay]
  refine ⟨?_, table257⟩
  intro host mem
  simp only [Frozen.hosts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · refine ⟨?_, ?_, shown_output Frozen.shown243⟩
    · rw [welcome243_eq]
      exact heard_listed _ rfl
    · rw [welcome243_eq, refused243_eq]
      exact heard_refusal _ rfl _
  · refine ⟨?_, ?_, shown_output Frozen.shown245⟩
    · rw [welcome245_eq]
      exact heard_listed _ rfl
    · rw [welcome245_eq, refused245_eq]
      exact heard_refusal _ rfl _
  · refine ⟨?_, ?_, shown_output Frozen.shown257⟩
    · rw [welcome257_eq]
      exact heard_listed _ rfl
    · rw [welcome257_eq, refused245_eq]
      exact heard_refusal _ rfl _

/-- 243's host, the first of the older hosts. -/
private theorem host243_mem :
    ({ welcome := Frozen.welcome243, listed := Frozen.listed, refused := Frozen.refused243,
       output := Frozen.output243, shown := Frozen.shown243 } :
        Frozen.Host) ∈
      Frozen.hosts := by
  unfold Frozen.hosts
  exact List.mem_cons_self

/-- **A client that reads no error whose data is no text reads 243's refusal as no answer**: it
drops the refusal, and 243's welcome alone answers no call. -/
theorem Remote.older_rejects_textData :
    ¬Remote.Older (RemoteClient.textData remote).heard (RemoteClient.textData remote).relay
        (RemoteClient.textData remote).tableRelay := by
  intro h
  have refused :
    Remote.heard (Remote.textData [Frozen.welcome243, Frozen.refused243]) 0 = .answered .usage {} :=
    (h.1 _ host243_mem).2.1
  have dropped : Remote.textData [Frozen.welcome243, Frozen.refused243] = [Frozen.welcome243] := by
    simp [Remote.textData, refused243_eq, welcome243_eq, ExactJSON.RPC.response,
      ExactJSON.RPC.Error.value, member?_tableOf, List.lookup, List.filter_cons]
    rfl
  rw [dropped, welcome243_eq] at refused
  have alone :=
    answerOf_alone
      (response?_response (.integer 1) (.ok (welcomeOf methods243 notifications243 243).json))
  obtain ⟨-, answered⟩ := (Remote.heard_answered _ _ _ _).mp refused
  rcases answered with ⟨_, found, -⟩ | ⟨-, anError, -⟩
  · rw [alone] at found
    cases found
  · rw [alone] at anError
    cases anError

/-- **A client that takes no welcome that lists no `session/table` reads 243's listing as no
handshake**: it drops 243's welcome, and the listing alone answers no `initialize`. -/
theorem Remote.older_rejects_dropsOldWelcome :
    ¬Remote.Older (RemoteClient.dropsOldWelcome remote).heard
        (RemoteClient.dropsOldWelcome remote).relay
        (RemoteClient.dropsOldWelcome remote).tableRelay := by
  intro h
  have listed :
    Remote.heard (Remote.dropsOldWelcome [Frozen.welcome243, Frozen.listed]) 0 =
      .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } :=
    (h.1 _ host243_mem).1
  have dropped : Remote.dropsOldWelcome [Frozen.welcome243, Frozen.listed] = [Frozen.listed] := by
    simp [Remote.dropsOldWelcome, Frozen.welcome243, Frozen.listed, member?_tableOf, List.lookup]
  rw [dropped, listed_eq] at listed
  obtain ⟨⟨welcome, found, -⟩, -⟩ := (Remote.heard_answered _ _ _ _).mp listed
  rw [answerOf_unwelcomed (response?_response _ _)] at found
  cases found

end Linger.App.Serve
