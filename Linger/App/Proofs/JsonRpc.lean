module

public import Linger.App.CoreSpec
import ExactJSON.Read
import Linger.App.CoreCode.Serve
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation
import all Linger.App.Proofs.Method
import all Linger.App.Proofs.Serve

/-! # `serve` speaks JSON-RPC 2.0

`serve_is_jsonrpc` states how `serve` reads methods and lines, answers the lines it reads no call
of, answers the calls of a line, negotiates before it acts and welcomes a client, once, as
`Linger.App.Serve.IsJsonRpc`, at every state a connection holds (`Serve.Reached`). The headlines it
took the place of are derived here of any connection that meets it, at every state it holds, and it
is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON (Value FromValue)
variable {σ : Type} {reader : FromValue Method}
  {readLine : ByteArray → Except ExactJSON.ReadError Value}
  {valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value} {init : σ} {phase : σ → Phase}
  {subscription : σ → Option Id} {watching : σ → Id → Option Watch}
  {step : σ → Event → σ × List Effect} {result : Api.Found → Shows → Value} {versionNumber : String}
  {build : Nat}

/-- **`methods_read`, which `serve_is_jsonrpc` replaced**: of any connection that speaks JSON-RPC,
the reader of methods is lawful. -/
theorem IsJsonRpc.methods_read
    (h :
      IsJsonRpc reader readLine valueRead init phase subscription watching step result versionNumber
        build) :
    @ExactJSON.LawfulValue Method ⟨Method.json⟩ reader := h.1

/-- **`serve_reads_any_spelling`, which `serve_is_jsonrpc` replaced**: of any connection that speaks
JSON-RPC, a line reads as JSON's reader of any spelling reads it, nested at most `Listing.depth`
deep. -/
theorem IsJsonRpc.serve_reads_any_spelling
    (h :
      IsJsonRpc reader readLine valueRead init phase subscription watching step result versionNumber
        build)
    (bytes : ByteArray) : readLine bytes = valueRead Linger.Display.Listing.depth bytes :=
  congrFun h.2.1 bytes

/-- **`serve_refuses_unread`, which `serve_is_jsonrpc` replaced**: of any connection that speaks
JSON-RPC, at every state it holds, a line that holds no call it reads gets the response JSON-RPC
gives it and changes nothing. -/
theorem IsJsonRpc.serve_refuses_unread
    (h :
      IsJsonRpc reader readLine valueRead init phase subscription watching step result versionNumber
        build)
    (evs : List Event) (read : Except ExactJSON.ReadError Value) (none : Calls reader read = []) :
    step (reach init step evs) (.received read) =
      (reach init step evs, (respondIn reader read []).toList.map Effect.respond) :=
  h.2.2.1 evs read none

/-- **`serve_responds`, which `serve_is_jsonrpc` replaced**: of any connection that speaks JSON-RPC,
at every state it holds, a line that opens no subscription gets, once the requests it performs
answered, the response JSON-RPC gives it with an answer for each of its calls, the results of those
requests among them. -/
theorem IsJsonRpc.serve_responds
    (h :
      IsJsonRpc reader readLine valueRead init phase subscription watching step result versionNumber
        build)
    (evs : List Event) (read : Except ExactJSON.ReadError Value) (results : Nat → Api.Found × Shows)
    (order : List Nat)
    (asks :
      ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
        Effect.perform (.stream id) method request input client ∉
          (step (reach init step evs) (.received read)).2)
    (answering : order.Perm (tickets (step (reach init step evs) (.received read)).2)) :
    ∃ answers : List (Except ExactJSON.RPC.Error Value),
      answers.length = (Calls reader read).length ∧
        ((tickets (step (reach init step evs) (.received read)).2).map fun ticket =>
              (.ok (result (results ticket).1 (results ticket).2) :
                Except ExactJSON.RPC.Error Value)).Sublist
          answers ∧
        Responses step (reach init step evs) read results order =
          (respondIn reader read answers).toList := h.2.2.2.1 evs read results order asks answering

/-- **`serve_negotiated`, which `serve_is_jsonrpc` replaced**: of any connection that speaks
JSON-RPC, at every state it holds, it negotiates before it acts and notifies only subscriptions
open. -/
theorem IsJsonRpc.serve_negotiated
    (h :
      IsJsonRpc reader readLine valueRead init phase subscription watching step result versionNumber
        build)
    (evs : List Event) (ev : Event) :
    Negotiated reader init phase subscription watching step (reach init step evs) ev :=
  h.2.2.2.2.1 evs ev

/-- **`version_one_source`, which `cli_one_meaning` and `serve_is_jsonrpc` replaced**: of any
command line that means one thing and any connection that speaks JSON-RPC with the same version and
build, the version line names linger's version, this build and the protocol version `serve` speaks,
and at every state the connection holds before its handshake, `initialize`, in a version it speaks
and with a clean client name, gets the welcome that names them. -/
theorem IsJsonRpc.version_one_source {route : List String → Entry.Route}
    {table : List Commands.Command} {lookup : String → Option Commands.Command}
    {helpLine : Commands.Command → String} {helpLines : List String} {versionLine : String}
    {parse : List String → Option Api.Request} {plan : Api.Request → Api.Act}
    {answer : Api.Found → Os.Answer} {render : Api.Said → String}
    (cli :
      CliOneMeaning route table lookup helpLine helpLines versionLine parse plan answer render
        versionNumber build)
    (h :
      IsJsonRpc reader readLine valueRead init phase subscription watching step result versionNumber
        build)
    (evs : List Event) (id : Id) (asked : Initialize) (fresh : phase (reach init step evs) = .fresh)
    (spoken : asked.protocolVersion ∈ versions) (named : ClientName asked.clientInfo.name) :
    versionLine =
        "linger " ++ versionNumber ++ " build " ++ toString build ++ " serve " ++ protocolVersion ∧
      (step (reach init step evs) (.received (.ok (request id "initialize" asked.json)))).2 =
        [.respond
            (ExactJSON.RPC.response id
              (.ok (welcome asked.protocolVersion versionNumber build)))] :=
  ⟨cli.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2 evs id asked fresh spoken named⟩

end Linger.App.Serve

end

namespace Linger.App.Serve

/-- linger's `serve` speaks JSON-RPC 2.0. -/
theorem is_jsonrpc_holds :
    IsJsonRpc Method.reader readLine ExactJSON.Value.read State.init State.phase State.subscription
      State.watching step result Terminal.Mediation.versionNumber Session.Build.number :=
  ⟨Method.reader_lawful, funext readLine_eq, fun _ => refuses_unread _, fun _ => responds _,
    fun _ => negotiated _, fun _ => step_initialize _⟩

end Linger.App.Serve
