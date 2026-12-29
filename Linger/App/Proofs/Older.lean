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

/-! # An older host's lines, read as what they are

linger reads the lines the `serve` of build 619 wrote (`Frozen.hosts`) as what they are: its welcome
and then its result of a listing are a listing of no record, its welcome and then its refusal of a
call are the usage answer, its update of an attach shows the bytes it carries, and its update of a
table gives the look it carries. A client whose oldest host is one build later reads that listing as
no handshake, one that writes base64 undecoded shows its text, and one that takes no more of a frame
than its grid gives another look. -/

public section

namespace Linger.App.Serve

open ExactJSON (Value)

/-- The welcome of the `serve` of build 619: of version 1, of linger 0.1.0. -/
private def welcome619 : Welcome :=
  {
    capabilities :=
      {
        methods :=
          ["initialize", "sessions/list", "sessions/subscribe", "session/screen", "session/history",
            "session/attach", "session/table", "session/start", "session/resume", "session/send",
            "session/detach", "session/kill", "session/rename", "session/capture", "session/resize",
            "session/wait", "sessions/unsubscribe", "session/input", "session/keys"],
        notifications :=
          ["sessions/changed", "session/screen/changed", "session/history/changed",
            "session/output", "session/table/changed", "serve/pending"] },
    protocolVersion := "1", serverInfo := { build := 619, name := "linger", version := "0.1.0" } }

/-- 619's welcome answers `initialize` with a welcome. -/
private theorem welcome619_eq :
    Frozen.welcome619 = ExactJSON.RPC.response (.integer 1) (.ok welcome619.json) := rfl

/-- The result of a listing of no record, which says nothing. -/
private def listing : Result :=
  { records? := some [], said? := some [], saidDropped? := some 0, answer := "done", code := 0 }

/-- 619's listing answers the call with a listing of no record. -/
private theorem listed619_eq :
    Frozen.listed619 = ExactJSON.RPC.response (.integer 2) (.ok listing.json) := rfl

/-- 619's refusal answers the call with an error whose data is text. -/
private theorem refused619_eq :
    Frozen.refused619 =
      ExactJSON.RPC.response (.integer 2)
        (.error
          { code := -32602, message := "Invalid params",
            data? := some (.string "session/kill: missing key \"name\"") }) := rfl

/-- linger reads a host's answer to the call, request 2, in its second line, a response to it,
after a response to `initialize`. -/
private theorem answerOf_second {first second : Value} {r r' : Except ExactJSON.RPC.Error Value}
    (welcomed : ExactJSON.RPC.response? first = some (.integer 1, r))
    (read : ExactJSON.RPC.response? second = some (.integer 2, r')) (key : String) :
    Remote.answerOf [first, second] 2 key = member? key second := by
  simp [Remote.answerOf, welcomed, read]

/-- A host that wrote 619's welcome first shook hands. -/
private theorem shook619 (second : Value) : Remote.Shook [Frozen.welcome619, second] := by
  refine ⟨welcome619, ?_, List.mem_singleton.mpr rfl, by decide⟩
  rw [welcome619_eq]
  simp only [Remote.answerOf, List.find?_cons, response?_response, Option.any_some,
    beq_self_eq_true, Option.bind_some]
  simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

/-- 619's welcome and then its listing of no record are a listing of no record, which says nothing.
-/
private theorem heard_listed :
    Remote.heard [Frozen.welcome619, Frozen.listed619] 0 =
      .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } := by
  refine (Remote.heard_answered _ _ _ _).mpr ⟨shook619 _, .inl ⟨listing, ?_, rfl, rfl, rfl⟩⟩
  rw [welcome619_eq, listed619_eq,
    answerOf_second (response?_response _ _) (response?_response _ _)]
  simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

/-- 619's welcome and then its refusal of the call are the usage answer, showing nothing. -/
private theorem heard_refusal :
    Remote.heard [Frozen.welcome619, Frozen.refused619] 0 = .answered .usage {} := by
  refine (Remote.heard_answered _ _ _ _).mpr ⟨shook619 _, .inr ⟨?_, ?_, rfl, rfl⟩⟩ <;>
    rw [welcome619_eq, refused619_eq,
      answerOf_second (response?_response _ _) (response?_response _ _)] <;>
    simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

/-- 619's update of an attach shows the bytes it carries. -/
private theorem shown_output :
    Session.Wire.shown (Remote.relay (.integer 2) Frozen.output619) = Frozen.shown619 := by
  have carried :
    Carries (.integer 2) Frozen.shown619
      (.tableOf
        [("data", .string (Base64.encode Frozen.shown619)), ("subscription", .integer 2)]) :=
    ⟨by simp [member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.value],
      Base64.encode Frozen.shown619, by simp [member?_tableOf, List.lookup], Base64.decode_encode _⟩
  show Session.Wire.shown (Remote.relay (.integer 2) (Remote.output _)) = _
  rw [relay_output carried, shown_outputFrames]
  simp [member?_tableOf, List.lookup, shown_nil]

/-- The frame 619's update of a table carries: the first of its table, of one row. -/
private def frame619 : Table.Frame :=
  { version := 1, rows := 1, cols := 3,
    changed :=
      [(0,
          [{ pen := { fg := .own, bg := .own, attrs := 0 },
             cells := [{ width := 1, scalars := ['a'] }, { width := 1, scalars := ['b'] }] },
            { pen := { fg := .own, bg := .own, attrs := 1 },
              cells := [{ width := 1, scalars := ['c'] }] }])],
    cursor := { x := 2, y := 0, visible := true }, title := "t619",
    passed := { history := { erase := true } } }

/-- 619's update of a table is the notification of its frame. -/
private theorem changed619_eq :
    Frozen.changed619 =
      ExactJSON.RPC.notification "session/table/changed"
        (Table.update (.integer 2) frame619 none) := rfl

/-- serve-table 2 admits the frame 619's update carries. -/
private theorem frame619_admits : Table.Admits frame619 := by
  simp [Table.Admits, frame619, Table.Spans.Admitted, Table.Cell.Admitted, Terminal.Vt.Ref.Tracking]

/-- 619's update of a table gives the look it carries and relays nothing. -/
private theorem table619 :
    Remote.tableRelay (.integer 2) none Frozen.changed619 = (some Frozen.look619, []) := by
  rw [changed619_eq,
    (Remote.tables (.integer 2)).1 none _ _ frame619 (Table.update_notification _ _ _)
      (Table.update_subscription _ _ _) frame619_admits (Table.update_writtenIn _ _ _),
    Remote.tableEnd_relay, Table.update_closed]
  rfl

/-- 619's host, the one older host linger speaks with. -/
private theorem host619_mem :
    ({ welcome := Frozen.welcome619, listed := Frozen.listed619, refused := Frozen.refused619,
       output := Frozen.output619, shown := Frozen.shown619, changed := Frozen.changed619,
       look := Frozen.look619 } :
        Frozen.Host) ∈
      Frozen.hosts := by
  unfold Frozen.hosts
  exact List.mem_cons_self

/-- **linger reads what an older host's `serve` wrote as what it is.** -/
theorem Remote.older : Remote.Older remote.heard remote.relay remote.tableRelay := by
  rw [remote_heard, remote_relay, remote_tableRelay]
  intro host mem
  simp only [Frozen.hosts, List.mem_singleton] at mem
  subst mem
  exact ⟨heard_listed, heard_refusal, shown_output, table619⟩

/-- **A client whose oldest host is one build later reads 619's listing as no handshake**: it drops
619's welcome, and the listing alone answers no `initialize`. -/
theorem Remote.older_rejects_dropsFloor :
    ¬Remote.Older (RemoteClient.dropsFloor remote).heard (RemoteClient.dropsFloor remote).relay
        (RemoteClient.dropsFloor remote).tableRelay := by
  intro h
  have listed :
    Remote.heard (Remote.dropsFloor [Frozen.welcome619, Frozen.listed619]) 0 =
      .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } :=
    (h _ host619_mem).1
  have dropped : Remote.dropsFloor [Frozen.welcome619, Frozen.listed619] = [Frozen.listed619] := by
    simp [Remote.dropsFloor, Remote.floor, Frozen.welcome619, Frozen.listed619, member?_tableOf,
      List.lookup]
  rw [dropped, listed619_eq] at listed
  obtain ⟨⟨welcome, found, -⟩, -⟩ := (Remote.heard_answered _ _ _ _).mp listed
  simp [Remote.answerOf, response?_response] at found

/-- **A relay that writes base64 undecoded shows the text of 619's update of an attach**, which is
not the bytes it carries. -/
theorem Remote.older_rejects_undecoded :
    ¬Remote.Older (RemoteClient.undecoded remote).heard (RemoteClient.undecoded remote).relay
        (RemoteClient.undecoded remote).tableRelay := by
  intro h
  have shown :
    Session.Wire.shown (Remote.undecoded (.integer 2) Frozen.output619) = Frozen.shown619 :=
    (h _ host619_mem).2.2.1
  simp [Remote.undecoded, Frozen.output619, member?_tableOf, List.lookup, Base64.encode,
    Base64.encodeTo_toList, shown_cons_output, shown_nil] at shown
  replace shown := congrArg List.head? shown
  revert shown
  decide +kernel

/-- **A client that takes only the grid of a frame gives of 619's update of a table another look**:
one in which no history was erased. -/
theorem Remote.older_rejects_passless :
    ¬Remote.Older (RemoteClient.passless remote).heard (RemoteClient.passless remote).relay
        (RemoteClient.passless remote).tableRelay := by
  intro h
  have looked := (h _ host619_mem).2.2.2
  simp [RemoteClient.passless, remote_tableRelay, table619, Frozen.look619] at looked

end Linger.App.Serve
