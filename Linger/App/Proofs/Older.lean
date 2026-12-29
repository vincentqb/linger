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

public section

namespace Linger.App.Serve

open ExactJSON (Value)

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

private theorem welcome619_eq :
    Frozen.welcome619 = ExactJSON.RPC.response (.integer 1) (.ok welcome619.json) := rfl

private def listing : Result :=
  { records? := some [], said? := some [], saidDropped? := some 0, answer := "done", code := 0 }

private theorem listed619_eq :
    Frozen.listed619 = ExactJSON.RPC.response (.integer 2) (.ok listing.json) := rfl

private theorem refused619_eq :
    Frozen.refused619 =
      ExactJSON.RPC.response (.integer 2)
        (.error
          { code := -32602, message := "Invalid params",
            data? := some (.string "session/kill: missing key \"name\"") }) := rfl

private theorem answerOf_second {first second : Value} {r r' : Except ExactJSON.RPC.Error Value}
    (welcomed : ExactJSON.RPC.response? first = some (.integer 1, r))
    (read : ExactJSON.RPC.response? second = some (.integer 2, r')) (key : String) :
    Remote.answerOf [first, second] 2 key = member? key second := by
  simp [Remote.answerOf, welcomed, read]

private theorem shook619 (second : Value) : Remote.Shook [Frozen.welcome619, second] := by
  refine ⟨welcome619, ?_, List.mem_singleton.mpr rfl, by decide⟩
  rw [welcome619_eq]
  simp only [Remote.answerOf, List.find?_cons, response?_response, Option.any_some,
    beq_self_eq_true, Option.bind_some]
  simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

private theorem heard_listed :
    Remote.heard [Frozen.welcome619, Frozen.listed619] 0 =
      .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } := by
  refine (Remote.heard_answered _ _ _ _).mpr ⟨shook619 _, .inl ⟨listing, ?_, rfl, rfl, rfl⟩⟩
  rw [welcome619_eq, listed619_eq,
    answerOf_second (response?_response _ _) (response?_response _ _)]
  simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

private theorem heard_refusal :
    Remote.heard [Frozen.welcome619, Frozen.refused619] 0 = .answered .usage {} := by
  refine (Remote.heard_answered _ _ _ _).mpr ⟨shook619 _, .inr ⟨?_, ?_, rfl, rfl⟩⟩ <;>
    rw [welcome619_eq, refused619_eq,
      answerOf_second (response?_response _ _) (response?_response _ _)] <;>
    simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]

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

private theorem changed619_eq :
    Frozen.changed619 =
      ExactJSON.RPC.notification "session/table/changed"
        (Table.update (.integer 2) frame619 none) := rfl

private theorem frame619_admits : Table.Admits frame619 := by
  simp [Table.Admits, frame619, Table.Spans.Admitted, Table.Cell.Admitted, Terminal.Vt.Ref.Tracking]

private theorem table619 :
    Remote.tableRelay (.integer 2) none Frozen.changed619 = (some Frozen.look619, []) := by
  rw [changed619_eq,
    (Remote.tables (.integer 2)).1 none _ _ frame619 (Table.update_notification _ _ _)
      (Table.update_subscription _ _ _) frame619_admits (Table.update_writtenIn _ _ _),
    Remote.tableEnd_relay, Table.update_closed]
  rfl

private theorem host619_mem :
    ({ welcome := Frozen.welcome619, listed := Frozen.listed619, refused := Frozen.refused619,
       output := Frozen.output619, shown := Frozen.shown619, changed := Frozen.changed619,
       look := Frozen.look619 } :
        Frozen.Host) ∈
      Frozen.hosts := by
  unfold Frozen.hosts
  exact List.mem_cons_self

theorem Remote.older : Remote.Older remote.heard remote.relay remote.tableRelay := by
  rw [remote_heard, remote_relay, remote_tableRelay]
  intro host mem
  simp only [Frozen.hosts, List.mem_singleton] at mem
  subst mem
  exact ⟨heard_listed, heard_refusal, shown_output, table619⟩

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

theorem Remote.older_rejects_passless :
    ¬Remote.Older (RemoteClient.passless remote).heard (RemoteClient.passless remote).relay
        (RemoteClient.passless remote).tableRelay := by
  intro h
  have looked := (h _ host619_mem).2.2.2
  simp [RemoteClient.passless, remote_tableRelay, table619, Frozen.look619] at looked

end Linger.App.Serve
