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

/-! # `serve` speaks JSON-RPC 2.0

`serve_is_jsonrpc` states how `serve` reads methods and lines, answers the lines it reads no call
of, answers the calls of a line, negotiates before it acts and welcomes a client, once, as
`Linger.App.Serve.IsJsonRpc`, at every state a connection holds (`Serve.Reached`). The headlines it
took the place of are derived here of any connection that meets it, at every state it holds, and it
is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request)
open ExactJSON (Value FromValue)
variable {W : Session.Wire.Codec} {J : Json}
  {valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value} {M : Machine W}
  {versionNumber : String} {C : Cli} {T : Target.Targets}

/-- **`methods_read`, which `serve_is_jsonrpc` replaced**: of any connection that speaks JSON-RPC,
the reader of methods is lawful. -/
theorem IsJsonRpc.methods_read (h : IsJsonRpc J valueRead M versionNumber C) :
    @ExactJSON.LawfulValue Method ⟨Method.json⟩ J.reader := h.1.1

/-- **`serve_reads_any_spelling`, which `serve_is_jsonrpc` replaced**: of any connection that speaks
JSON-RPC, a line reads as JSON's reader of any spelling reads it, nested at most `Listing.depth`
deep. -/
theorem IsJsonRpc.serve_reads_any_spelling (h : IsJsonRpc J valueRead M versionNumber C)
    (bytes : ByteArray) : J.readLine bytes = valueRead Linger.Display.Listing.depth bytes :=
  congrFun h.2.1 bytes

/-- **`serve_refuses_unread`, which `serve_is_jsonrpc` replaced**: of any connection that speaks
JSON-RPC, at every state it holds, a line that holds no call it reads gets the response JSON-RPC
gives it and changes nothing. -/
theorem IsJsonRpc.serve_refuses_unread (h : IsJsonRpc J valueRead M versionNumber C)
    (evs : List Event) (read : Except ExactJSON.ReadError Value) (none : Calls J.reader read = []) :
    M.step (reach M.init M.step evs) (.received read) =
      (reach M.init M.step evs, (respondIn J.reader read []).toList.map Effect.respond) :=
  h.2.2.2.1 evs read none

/-- **`serve_responds`, which `serve_is_jsonrpc` replaced**: of any connection that speaks JSON-RPC,
at every state it holds, a line that opens no subscription and hands no control on to await its
daemon's or its host's answer gets, once the requests it performs answered, the response JSON-RPC
gives it with an answer for each of its calls, the results of those requests among them, in ticket
order: each call's answer at its own place (`Line.answers`), of which there is one for each slot,
one for each call (`Line.slots_length`), and a request performed for each ticket, so that each
ticket's result is the answer of a call that performs (`Line.answers_sublist`). -/
theorem IsJsonRpc.serve_responds (h : IsJsonRpc J valueRead M versionNumber C) (evs : List Event)
    (read : Except ExactJSON.ReadError Value) (results : Nat → Api.Found × Shows) (order : List Nat)
    (asks :
      ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
        Effect.perform (.stream id) method request input client ∉
          (M.step (reach M.init M.step evs) (.received read)).2)
    (forwards :
      ∀ (key asker : Id) (messages : List Session.Wire.Msg),
        Effect.relay key (some asker) messages ∉
            (M.step (reach M.init M.step evs) (.received read)).2 ∧
          Effect.forward key (some asker) messages ∉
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

/-- **`serve_negotiated`, which `serve_is_jsonrpc` replaced**: of any connection that speaks
JSON-RPC, at every state it holds, it negotiates before it acts and notifies only subscriptions
open. -/
theorem IsJsonRpc.serve_negotiated (h : IsJsonRpc J valueRead M versionNumber C) (evs : List Event)
    (ev : Event) :
    Negotiated J.reader M.init M.phase M.subscription M.watching M.step (reach M.init M.step evs)
      ev := h.2.2.2.2.2.1 evs ev

/-- **`version_one_source`, which `cli_one_meaning` and `serve_is_jsonrpc` replaced**: of any
command line that means one thing and any connection that speaks JSON-RPC with the same version and
the same command line's build, the version line names linger's version, this build and the protocol
version `serve` speaks, and at every state the connection holds before its handshake, `initialize`,
in a version it speaks and with a clean client name, gets the welcome that names them. -/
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

/-- **`initialize` in a fresh connection, in a version `serve` speaks and with a clean name,
negotiates that version.** -/
theorem initialize_negotiates (s : State) (id : Id) (asked : Initialize) (fresh : s.phase = .fresh)
    (spoken : asked.protocolVersion ∈ versions) (named : ClientName asked.clientInfo.name) :
    (step s (.received (.ok (request id "initialize" asked.json)))).1.phase =
      .negotiated asked.protocolVersion := by
  rw [handshake_line s _ _ _ _ _ (request?_initialize id asked) (read_initialize asked) rfl]
  have clean : cleanName asked.clientInfo.name = true := (cleanName_iff _).mpr named
  simp only [greet, fresh, clean, spoken, ↓reduceIte]
  rfl

/-- linger's `serve` speaks JSON-RPC 2.0. -/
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
      fun evs => negotiated _ (awaits_bounded evs), fun _ id asked fresh spoken named =>
      ⟨step_initialize _ id asked fresh spoken named,
        initialize_negotiates _ id asked fresh spoken named⟩,
      fun _ => step_initialized _, fun _ => step_answered_stream _⟩

end Linger.App.Serve
