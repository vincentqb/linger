module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
import ExactJSON.Solution.Read
import Linger.App.CoreCode.Serve
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Method
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Table
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json
import all Linger.App.Proofs.Line
import all Linger.App.Proofs.InFlight
import Linger.App.Proofs.Params

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request)
open ExactJSON (Value FromValue)
variable {J : Json} {valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value} {M : Machine}
  {versionNumber : String} {C : Cli} {T : Target.Targets}

theorem IsJsonRpc.methods_read (h : IsJsonRpc J valueRead M versionNumber C) :
    @ExactJSON.LawfulValue Method ⟨Method.json⟩ J.reader := h.1.1

theorem IsJsonRpc.serve_reads_any_spelling (h : IsJsonRpc J valueRead M versionNumber C)
    (bytes : ByteArray) : J.readLine bytes = valueRead Linger.Display.Listing.depth bytes :=
  congrFun h.2.1 bytes

theorem IsJsonRpc.serve_refuses_unread (h : IsJsonRpc J valueRead M versionNumber C)
    (evs : List Event) (read : Except ExactJSON.ReadError Value) (none : Calls J.reader read = []) :
    M.step (reach M.init M.step evs) (.received read) =
      (reach M.init M.step evs, (respondIn J.reader read []).toList.map Effect.respond) :=
  h.2.2.2.1 evs read none

theorem IsJsonRpc.serve_responds (h : IsJsonRpc J valueRead M versionNumber C) (evs : List Event)
    (read : Except ExactJSON.ReadError Value) (results : Nat → Api.Found × Shows) (order : List Nat)
    (asks :
      ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
        Effect.perform (.stream id) method request input client ∉
          (M.step (reach M.init M.step evs) (.received read)).2)
    (forwards :
      ∀ (key asker : Id) (handed : List Handed),
        Effect.forward key (some asker) handed ∉
          (M.step (reach M.init M.step evs) (.received read)).2)
    (answering : order.Perm (tickets (M.step (reach M.init M.step evs) (.received read)).2)) :
    ∃ answers : List (Except ExactJSON.RPC.Error Value),
      answers.length = (Calls J.reader read).length ∧
        ((tickets (M.step (reach M.init M.step evs) (.received read)).2).map fun ticket =>
              (.ok (J.result (results ticket).1 (results ticket).2) :
                Except ExactJSON.RPC.Error Value)).Sublist
          answers ∧
        Responses M.step (reach M.init M.step evs) read results order =
          (respondIn J.reader read answers).toList := by
  obtain ⟨asked, amid⟩ := h.2.2.2.2.1 evs read results order asks forwards answering
  refine ⟨_, ?_, ?_, amid (fun _ => []) fun _ _ held => by cases held⟩
  · rw [Line.answers_length, Line.slots_length]
  · refine Line.answers_sublist _ _ _ _ ?_
    rw [← asked]
    exact tickets_length_le _

theorem IsJsonRpc.serve_negotiated (h : IsJsonRpc J valueRead M versionNumber C) (evs : List Event)
    (ev : Event) :
    Negotiated J.reader M.init M.phase M.subscription M.watching M.step (reach M.init M.step evs)
      ev := h.2.2.2.2.2.1 evs ev

theorem IsJsonRpc.version_one_source (meaning : CliOneMeaning C T versionNumber)
    (h : IsJsonRpc J valueRead M versionNumber C) (evs : List Event) (id : Id) (asked : Initialize)
    (fresh : M.phase (reach M.init M.step evs) = .fresh) (spoken : asked.protocolVersion ∈ versions)
    (named : ClientName asked.clientInfo.name) :
    C.versionLine =
        "linger " ++ versionNumber ++ " build " ++ toString C.build ++ " serve " ++
          protocolVersion ∧
      (M.step (reach M.init M.step evs) (.received (.ok (request id "initialize" asked.json)))).2 =
        [.respond
            (ExactJSON.RPC.response id
              (.ok (welcome asked.protocolVersion versionNumber C.build)))] :=
  ⟨meaning.versionLine_eq, (h.2.2.2.2.2.2.1 evs id asked fresh spoken named).1⟩

end Linger.App.Serve

end

namespace Linger.App.Serve

open ExactJSON.RPC (request)

theorem initialize_negotiates (s : State) (id : Id) (asked : Initialize) (fresh : s.phase = .fresh)
    (spoken : asked.protocolVersion ∈ versions) (named : ClientName asked.clientInfo.name) :
    (step s (.received (.ok (request id "initialize" asked.json)))).1.phase =
      .negotiated asked.protocolVersion := by
  rw [handshake_line s _ _ _ _ _ (request?_initialize id asked) (read_initialize asked) rfl]
  have clean : cleanName asked.clientInfo.name = true := (cleanName_iff _).mpr named
  simp only [greet, fresh, clean, spoken, ↓reduceIte]
  rfl

theorem is_jsonrpc_holds :
    IsJsonRpc json ExactJSON.readSpec impl Terminal.Mediation.versionNumber cli := by
  rw [IsJsonRpc, cli_build, json_reader, json_readLine, json_result]
  exact
    ⟨Method.reader_reads, readLine_eq, fun chunks => ⟨json_lines chunks, json_held chunks⟩, fun _ =>
      refuses_unread _, fun evs read results order asks forwards answering =>
      ⟨(responds_line _ read results order asks forwards answering).1, fun amid untouched =>
        (responds_amid _ (waiting_reached evs) read results order amid asks forwards answering
              untouched).trans
          (responds_line _ read results order asks forwards answering).2⟩,
      fun evs => negotiated _, fun _ id asked fresh spoken named =>
      ⟨step_initialize _ id asked fresh spoken named,
        initialize_negotiates _ id asked fresh spoken named⟩,
      fun _ => step_initialized _, fun _ => step_answered_stream _⟩

end Linger.App.Serve
