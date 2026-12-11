module

public import Linger.App.CoreCode.Cli
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreCode.Serve
public import Linger.App.CoreCode.Json
public import Linger.App.CoreCode.RemoteClient
public import Linger.App.CoreCode.Screener
public import Linger.App.CoreCode.Codec
public import Linger.App.CoreCode.Peer
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
public import Terminal.CoreCode.Render
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.JsonRpc
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Table
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Fetch
import all Linger.App.CoreCode.Codec
import all Linger.App.Proofs.Codec
import Linger.Display.Proofs.Record
import all Linger.Display.Proofs.Title
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreCode.Wire
public import Terminal.CoreCode.Mediation
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Vt.State
import all Linger.App.Proofs.Json
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.Screener
public import Linger.Session.WorldSpec
public import Linger.Session.CoreCode.Machine

/-! # Part 4 of `Challenge.lean`, interfaces: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem cli_one_meaning :
    App.CliOneMeaning App.cli Terminal.Mediation.versionNumber := App.cli_one_meaning_holds

theorem cli_one_meaning_rejects_selector :
    ¬App.CliOneMeaning (App.Cli.noSelector App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- a selector-less route would hand `attach` alone to the session CLI
  have := congrFun h.1 ["attach"]
  simp [App.Cli.noSelector, App.Entry.Route.of] at this

theorem cli_one_meaning_rejects_crossed :
    ¬App.CliOneMeaning (App.Cli.crossed App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- `detach x` would take `kill`'s transition
  have := congrFun h.2.2.1 (.detach "x")
  simp [App.Cli.crossed, App.Api.Request.crossed, App.Api.Request.act] at this

theorem cli_one_meaning_rejects_outside :
    ¬App.CliOneMeaning (App.Cli.timesOut App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- a command that did what was asked would answer that its time ran out
  have := congrFun h.2.2.2.1 .done
  simp [App.Cli.timesOut, App.Api.Found.answer] at this

theorem cli_one_meaning_rejects_bare :
    ¬App.CliOneMeaning (App.Cli.bare App.cli) Terminal.Mediation.versionNumber := by
  intro h
  have := h.2.2.2.2.1 { text := "" }
  simp [App.Cli.bare] at this

theorem cli_one_meaning_rejects_aliased :
    ¬App.CliOneMeaning (App.Cli.aliased App.cli) Terminal.Mediation.versionNumber := by
  intro h
  obtain ⟨word, _, unique⟩ := h.2.2.2.2.2.1 .attach
  have long : "attach" = word := unique "attach" (by decide)
  have short : "a" = word := unique "a" (by decide)
  exact absurd (long.trans short.symm) (by decide)

theorem cli_one_meaning_rejects_hardcoded :
    ¬App.CliOneMeaning (App.Cli.hardcoded App.cli Terminal.Mediation.versionNumber)
        Terminal.Mediation.versionNumber := by
  intro h
  -- a line that writes its build by hand names build 241, which this binary is not
  exact App.Commands.hardcoded_ne h.2.2.2.2.2.2.2.2.2

theorem one_request :
    App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote Target.impl :=
  App.Serve.one_request_holds

theorem one_request_rejects_crossed :
    ¬App.Serve.OneRequest (App.Serve.Json.crossedCalls App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl := by
  intro h
  -- `session/detach x` would take `kill x`'s request
  have killed : App.Serve.Call.request? (.kill ⟨"x"⟩) = .ok (.kill "x", []) :=
    (App.Serve.Call.request?_iff _ _ _).mpr ⟨by decide, rfl⟩
  have crossed := (h.1 (.detach ⟨"x"⟩) (.kill "x") []).mp killed
  revert crossed
  decide

theorem one_request_rejects_outside :
    ¬App.Serve.OneRequest (App.Serve.Json.outside App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl := by
  intro h
  -- a request that found no session would answer that it did what was asked
  have := h.2.2.1 .missing {}
  simp [App.Serve.Json.outside, App.Serve.Result.json, App.Serve.answerName, App.Api.answer,
    App.Api.Found.answer] at this

theorem one_request_rejects_cli :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.asCli App.Serve.impl)
        App.Serve.remote Target.impl := by
  intro h
  -- a connection whose client, leanvim, shook hands would subscribe as the command line
  have k :=
    (h.2.2.2.1 App.Serve.cleanHandshake
          (.received (.ok (App.Serve.request (.integer 1) "sessions/subscribe" (.table #[]))))).1
      (.stream (.integer 1)) "sessions/subscribe" (.list (.every true none)) [] "cli"
      (by
        simp only [App.Serve.Machine.asCli, App.Serve.impl]
        rw [App.Serve.reach_asCli, App.Serve.reach_cleanHandshake, App.Serve.asCli,
          App.Serve.subscribe_effects _ (.integer 1) App.Serve.protocolVersion rfl]
        simp)
  simp only [App.Serve.Machine.asCli, App.Serve.impl] at k
  rw [App.Serve.reach_asCli, App.Serve.reach_cleanHandshake] at k
  simp [App.Serve.State.client] at k

theorem one_request_rejects_unshaken :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unshaken App.Serve.remote) Target.impl := by
  intro h
  -- a reading that takes request 2's answer whatever request 1 got lists a host that never
  -- shook hands
  have listed :=
    (h.2.2.2.2.2.1 "far"
        [.table
            #[("id", .integer 2),
              ("result", .table #[("answer", .string "done"), ("code", .integer 0)])]]
        0 []).1
  have shook :=
    (listed.mp
        ⟨{ records? := some [] }, by
          simp [App.Serve.RemoteClient.unshaken, App.Serve.Remote.unshaken,
            App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?, List.lookup],
          rfl⟩).1
  obtain ⟨welcome, found, -⟩ := shook
  simp [App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?,
    List.lookup] at found

theorem one_request_rejects_remote_crossed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.crossed App.Serve.remote) Target.impl := by
  intro h
  -- a call that crosses `detach` to `kill` has the host kill the session it was to detach
  have crossed := (h.2.2.2.2.1 (.detach "x") "x" [] [] 0 .done {} "far").1
  simp only [App.Serve.RemoteClient.crossed, App.Api.Request.op, ↓reduceIte] at crossed
  rw [App.Serve.json_request?, App.Serve.json_reader, App.Serve.remote_call,
    App.Serve.Remote.call_performed] at crossed
  simp [App.Serve.Remote.asked] at crossed

/-- Some host's `serve` is of a build before the fence: one that welcomes as the build before
`Remote.fencedBuild`, request 1's answer. -/
private theorem stale_hello :
    ∃ messages, App.Serve.Remote.Stale messages (App.Serve.Remote.fencedBuild - 1) :=
  ⟨[.table
        #[("id", .integer 1),
          ("result",
            (App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0"
                (App.Serve.Remote.fencedBuild - 1)).json)]],
    App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" (App.Serve.Remote.fencedBuild - 1), by
    simp [App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?, List.lookup],
    List.mem_singleton.mpr rfl, rfl, by decide⟩

theorem one_request_rejects_lenient :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.lenient App.Serve.remote) Target.impl := by
  intro h
  -- a client that refuses no open would open a writable attach on a host before the fence
  obtain ⟨messages, stale⟩ := stale_hello
  have refused :=
    (h.2.2.2.2.2.2.1 false messages (App.Serve.Remote.fencedBuild - 1)).mpr ⟨rfl, stale⟩
  simp [App.Serve.RemoteClient.lenient] at refused

theorem one_request_rejects_modeless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.modeless App.Serve.remote) Target.impl := by
  intro h
  -- a client that refuses a read-only open as a writable one refuses one there too
  obtain ⟨messages, stale⟩ := stale_hello
  have refused :=
    (h.2.2.2.2.2.2.1 true messages (App.Serve.Remote.fencedBuild - 1)).mp
      (by
        simp only [App.Serve.RemoteClient.modeless, App.Serve.remote_refusing]
        exact (App.Serve.Remote.refusing_iff false messages _).mpr ⟨rfl, stale⟩)
  exact Bool.noConfusion refused.1

theorem serve_is_jsonrpc :
    App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.impl
      Terminal.Mediation.versionNumber App.cli := App.Serve.is_jsonrpc_holds

theorem serve_is_jsonrpc_rejects_crossed :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.crossedMethods App.Serve.json) ExactJSON.Value.read
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a reader that crosses `session/detach x` to `session/kill x` does not read detach's object as
  -- detach
  have lawful := h.1
  have own :=
    (lawful.fromValue_iff (.«session/detach» (some "x") none)
          (App.Serve.Method.json (.«session/detach» (some "x") none))).mpr
      (lawful.view_toValue _)
  have crossed :
    (App.Serve.Method.crossed App.Serve.Method.reader).fromValue?
        (App.Serve.Method.json (.«session/detach» (some "x") none)) =
      .ok (.«session/kill» "x") := by
    show
      (match
          App.Serve.Method.reader.fromValue?
            (App.Serve.Method.json (.«session/detach» (some "x") none)) with
        | .ok (.«session/detach» (some name) none) =>
          (.ok (.«session/kill» name) : Except String App.Serve.Method)
        | read => read) =
        _
    rw [App.Serve.Method.reader_json]
  change
    (App.Serve.Method.crossed App.Serve.Method.reader).fromValue?
        (App.Serve.Method.json (.«session/detach» (some "x") none)) =
      .ok (.«session/detach» (some "x") none) at own
  rw [crossed] at own
  cases own

theorem serve_is_jsonrpc_rejects_strict :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.strict App.Serve.json) ExactJSON.Value.read App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- ` 1`, a space before the integer 1, is JSON that is not canonical: a strict reader refuses it
  have spelled :
    ExactJSON.Value.readCanonical Listing.depth " 1".toUTF8 =
      ExactJSON.Value.read Listing.depth " 1".toUTF8 :=
    congrFun h.2.1 " 1".toUTF8
  have strict := App.Serve.readCanonical_spaced_one
  rw [spelled, App.Serve.read_spaced_one] at strict
  cases strict

theorem serve_is_jsonrpc_rejects_dataless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.dataless App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a text that is no JSON gets the parse error with its data, where reading stopped and why
  have := h.2.2.1 [] (.error ⟨0, "x"⟩) (App.Serve.Calls_error _ _)
  simp only [App.Serve.Machine.dataless, App.Serve.impl, App.Serve.reach, List.foldl_nil] at this
  rw [App.Serve.respondIn_error] at this
  simp [App.Serve.dataless, ExactJSON.RPC.response, ExactJSON.RPC.Error.value,
    ExactJSON.RPC.parseError] at this

theorem serve_is_jsonrpc_rejects_one_by_one :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.oneByOne App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a batch of two values that are no requests gets one array of two errors, where answering
  -- each as a line of its own writes two responses
  have unasked : ∀ n : Int, ExactJSON.RPC.request? (.integer n) = none := fun _ => rfl
  have single : ∀ (n : Int) items, (ExactJSON.Value.integer n) ≠ .array items := fun _ _ => by simp
  have one :
    ∀ n : Int,
      App.Serve.step App.Serve.State.init (.received (.ok (.integer n))) =
        (App.Serve.State.init,
          [.respond (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest))]) := by
    intro n
    rw [App.Serve.refuses_unread _ _
        (App.Serve.Calls_invalid App.Serve.Method.reader (unasked n) (single n)),
      App.Serve.respondIn_single App.Serve.Method.reader (single n),
      App.Serve.respondTo_invalid App.Serve.Method.reader (unasked n)]
    rfl
  have stepped :
    App.Serve.oneByOne App.Serve.step App.Serve.State.init
        (.received (.ok (.array #[.integer 1, .integer 2]))) =
      (App.Serve.State.init,
        [.respond (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest)),
          .respond (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest))]) := by
    simp [App.Serve.oneByOne, one]
  have responds := h.2.2.2.1 []
  simp only [App.Serve.Machine.oneByOne, App.Serve.impl, App.Serve.reach,
    List.foldl_nil] at responds
  obtain ⟨answers, -, -, same⟩ :=
    responds (.ok (.array #[.integer 1, .integer 2])) (fun _ => (.done, {})) []
      (fun _ _ _ _ _ held => by
        rw [stepped] at held
        simp at held)
      (fun _ _ _ =>
        ⟨fun held => by
          rw [stepped] at held
          simp at held, fun held => by
          rw [stepped] at held
          simp at held⟩)
      (by
        rw [stepped]
        simp [App.Serve.tickets])
  have counted := congrArg List.length same
  simp only [App.Serve.Responses, List.foldl_nil, stepped, App.Serve.responses] at counted
  have short :=
    App.Serve.toList_short
      (App.Serve.respondIn App.Serve.Method.reader (.ok (.array #[.integer 1, .integer 2])) answers)
  simp at counted
  omega

theorem serve_is_jsonrpc_rejects_eager :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.eager App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a fresh connection would answer `sessions/list` before its handshake
  have heard :=
    h.2.2.2.2.1 [] (.received (.ok (App.Serve.request (.integer 1) "sessions/list" (.table #[]))))
  simp only [App.Serve.Machine.eager, App.Serve.impl, App.Serve.reach, List.foldl_nil] at heard
  unfold App.Serve.Negotiated at heard
  have negotiating :=
    heard.2.1 (fun _ ready => by simp [App.Serve.State.init, App.Serve.State.phase] at ready)
  simp only [App.Serve.eager, App.Serve.request?_request] at negotiating
  have := negotiating _ (List.mem_singleton.mpr rfl)
  simp [App.Serve.Effect.Negotiating, App.Serve.results_response, App.Serve.welcome,
    App.Serve.Welcome.json] at this

theorem serve_is_jsonrpc_rejects_chatty :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.chatty App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a connection with no subscription open would notify when its writer is free
  have heard := h.2.2.2.2.1 [] .writable
  simp only [App.Serve.Machine.chatty, App.Serve.impl, App.Serve.reach, List.foldl_nil] at heard
  unfold App.Serve.Negotiated at heard
  have :=
    heard.2.2.2.2.2.1 (.notify "sessions/changed" (.table #[])) (by simp [App.Serve.chatty])
      "sessions/changed" (.table #[]) rfl
  obtain ⟨id, names, -⟩ := this
  simp [App.Serve.member?] at names

theorem subscriptions_exact :
    App.Serve.SubscriptionsExact
      (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
      Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
      Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
      Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer :=
  App.Serve.subscriptions_exact_holds

theorem subscriptions_exact_rejects_untrimmed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untrimmed App.Serve.screen
          (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow))
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a renderer that keeps a fresh cell's trailing blank prints it, where `capture` prints nothing
  have := (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).1
  simp only [App.Serve.Screener.untrimmed] at this
  rw [App.Serve.untrimmed_init_one, App.Serve.screenText_init_one] at this
  simp at this

theorem subscriptions_exact_rejects_uncounted :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.uncounted App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a connection that forgets how many lines a history's first look dropped reads no gap there
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.historyLine])
  simp only [App.Serve.Machine.uncounted, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.uncounted App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_history] at held
  let screen : App.Serve.Screen := { lines := [], cursor := ⟨0, 0, true⟩, title := "" }
  obtain ⟨-, kept, holds, masks⟩ :=
    ((held App.Serve.protocolVersion rfl).1 (.integer 2) {} screen { tail := [], dropped := 1 }).1
      rfl
  simp [App.Serve.uncounted, App.Serve.step, App.Serve.watched, App.Serve.State.phase,
    App.Serve.State.watching, App.Serve.State.setWatch, App.Serve.Log.append] at holds
  cases holds
  simp [App.Serve.Log.reads, App.Serve.Log.Masks] at masks

theorem subscriptions_exact_rejects_unpainted :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unpainted App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a stream that drops its first read's bytes, which open the repaint, leaves its subscriber
  -- waiting for none of them
  have painted :
    Wire.Decoder.feed {} (Wire.encode (.output [65])) =
      ({ buf := [], errored := false }, [.output [65]]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.output [65]]
        (by simpa using Wire.fits_wf _ (by simp [Wire.Msg.Fits, Wire.maxPayload]))
  have quiet : Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Wire.decode] using Wire.decode_encode_stream [] (by simp)
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine])
  simp only [App.Serve.Machine.unpainted, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f :=
      App.Serve.unpainted (D := wire.D) App.Serve.State.watching App.Serve.step) (g :=
      App.Serve.step) _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_attach] at held
  obtain ⟨rest, sent, streamed⟩ :=
    (((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} [] (Wire.encode (.output [65])) []
            .done {} false none (.near {})).1
        rfl).1
  simp [App.Serve.unpainted, App.Serve.State.watching, App.Serve.step, App.Serve.readAttach,
    App.Serve.State.phase, App.Serve.streamed, quiet, App.Serve.State.setWatch] at sent streamed
  subst sent
  simp [App.Serve.Streamed, painted, Wire.shown, Wire.Msg.ends,
    App.Serve.Link.fresh_heard] at streamed
  cases streamed

theorem subscriptions_exact_rejects_unframed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unframed App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a screen read as its bytes, unframed, is read as frames: the bytes of an input frame leave
  -- nothing waiting for the subscriber, where the screen should
  have framed :
    Wire.Decoder.feed {} (Wire.encode (.input [66])) =
      ({ buf := [], errored := false }, [.input [66]]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.input [66]]
        (by simpa using Wire.fits_wf _ (by simp [Wire.Msg.Fits, Wire.maxPayload]))
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine])
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_attach] at held
  obtain ⟨_, _, shown, _⟩ :=
    ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} [] [] (Wire.encode (.input [66]))
          .done {} false none (.near {})).1
      rfl
  simp [App.Serve.Screener.unframed, App.Serve.unframed, App.Serve.State.watching, App.Serve.step,
    App.Serve.readAttach, App.Serve.State.phase, App.Serve.streamed, framed, Wire.shown,
    Wire.Msg.ends, App.Serve.State.setWatch] at shown
  simp [Wire.encode] at shown
  cases shown

theorem subscriptions_exact_rejects_done_anyway :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json (App.Cli.doneAnyway App.cli) App.Serve.screen
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- the last update of an attach that found no session says `notFound`, not `done`
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) []])
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_stream] at held
  obtain ⟨_, _, _, _, ⟨params, closed, last, _, closedIs, named, -⟩, _⟩ :=
    ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .missing {} false none
          (.near {})).2
      rfl
  simp [App.Serve.State.watching, App.Serve.step, App.Serve.unwatched,
    App.Serve.State.phase] at last
  subst last
  rw [App.Serve.Output.update_closing] at closedIs
  have same := congrArg (App.Serve.member? "answer") (Option.some.inj closedIs)
  rw [App.Serve.Result.json_answer, App.Serve.Result.json_answer, named] at same
  simp [App.Cli.doneAnyway, App.Serve.closedResult, App.Serve.answered, App.Serve.doneAnyway,
    App.Api.answer, App.Api.Found.answer, App.Serve.answerName] at same

theorem subscriptions_exact_rejects_every_line :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyLine App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- an update of every line sends a line the subscriber holds already
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  let line : App.Serve.Line := { text := [], spans := [] }
  let screen : App.Serve.Screen := { lines := [line], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    ((held App.Serve.protocolVersion rfl).2.2.1 (.integer 1) screen screen screen {}).2.2
  have :=
    (exact.2.2.2.1 0 line).mp
      (by simp [App.Serve.Screener.everyLine, App.Serve.Screen.everyLine, screen])
  simp [screen] at this

theorem subscriptions_exact_rejects_first_change :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstChange App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- an update of the first changed line alone leaves the second as the subscriber held it
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  let before : App.Serve.Line := { text := [], spans := [] }
  let after : App.Serve.Line := { text := [0x41], spans := [] }
  let told : App.Serve.Screen := { lines := [before, before], cursor := ⟨0, 0, true⟩, title := "" }
  let latest : App.Serve.Screen := { lines := [after, after], cursor := ⟨0, 0, true⟩, title := "" }
  have exact := ((held App.Serve.protocolVersion rfl).2.2.1 (.integer 1) told latest latest {}).2.2
  have := exact.1 1
  simp [App.Serve.Screener.firstChange, App.Serve.Screen.View.line, App.Serve.Screen.firstChange,
    told, latest, before, after, List.lookup] at this

theorem subscriptions_exact_rejects_chatty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.chatty App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- with nothing changed, a free writer would still send an update
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []])
  simp only [App.Serve.Machine.chatty, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.chatty App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_opened] at held
  have := ((held App.Serve.protocolVersion rfl).2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).1
  simp [App.Serve.chatty, App.Serve.changes, App.Serve.removed] at this

theorem subscriptions_exact_rejects_queued :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.queued App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a listing would be queued as an update as it comes
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []])
  simp only [App.Serve.Machine.queued, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.queued App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_opened] at held
  have :=
    ((held App.Serve.protocolVersion rfl).2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2 []
  simp [App.Serve.queued] at this

theorem subscriptions_exact_rejects_keep_all :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepAll App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a log that keeps every entry keeps one past a cap of none
  have := (h.2.2.2.2.2 (α := Unit) 0 [()]).1
  simp [App.Serve.Screener.keepAll, App.Serve.Log.keepAll] at this

theorem subscriptions_exact_rejects_undecoded :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.undecoded App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Remote.relays_rejects_undecoded h.2.2.2.1

theorem subscriptions_exact_rejects_unmarked :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmarked App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a marked cell's runs drop its mark
  exact App.Serve.Table.rejects_unmarked h.2.1

theorem subscriptions_exact_rejects_spelled_shadow :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.spelledShadow App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a wide character's right half is spelled with the blank it holds
  exact App.Serve.Table.rejects_spelledShadow h.2.1

theorem subscriptions_exact_rejects_every_row :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyRow App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a frame of every row carries one the subscriber holds already
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  exact App.Serve.table_follows_rejects_everyRow _ (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_first_row :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstRow App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a frame of the first changed row alone leaves the second as the subscriber held it
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  exact App.Serve.table_follows_rejects_firstRow _ (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_kept_rows :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepsRows App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a frame of another size that keeps the grid's rows leaves a row of the new size blank
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  exact App.Serve.table_follows_rejects_keepsRows _ (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_gridless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.gridless App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a table its session left answers its request with no frame of the grid the program left
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.tableLine])
  simp only [App.Serve.Machine.gridless, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.Table.gridless App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_tabling] at held
  exact
    App.Serve.table_follows_rejects_gridless _ App.Serve.protocolVersion rfl (.integer 2) false none
      {} (by simp [App.Serve.State.watching]) (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_unrelayed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unrelayed App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a writable attach's keys are answered `done` and never reach its session
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) []])
  simp only [App.Serve.Machine.unrelayed, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.unrelayed App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) _,
    App.Serve.reach_stream] at held
  exact
    App.Serve.controls_reach_rejects_unrelayed _ (.integer 2) (.stream false {} [] (.near {}))
      (by simp [App.Serve.State.watching]) rfl rfl (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_types_always :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.typesAlways App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a read-only attach's keys reach its session though they are refused
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.readOnlyAttachLine, .read (.integer 2) []])
  simp only [App.Serve.Machine.typesAlways, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.typesAlways App.Serve.step) (g := App.Serve.step) _
      (App.Serve.typesAlways_state App.Serve.step) _,
    App.Serve.reach_readOnlyStream] at held
  exact
    App.Serve.controls_reach_rejects_typesAlways _
      (by simp [App.Serve.State.watching, App.Serve.Watch.converses])
      (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_hasty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.hasty App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- the size of an attach of a host's session is answered `done` before its host answers it
  obtain ⟨host, named⟩ := App.Serve.targetHost_ah
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.farAttachLine, .read (.integer 2) []])
  simp only [App.Serve.Machine.hasty, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.hasty App.Serve.json.result App.Serve.step) (g :=
      App.Serve.step) _ (fun _ _ => rfl) _,
    App.Serve.reach_farStream host named] at held
  exact
    App.Serve.controls_reach_rejects_hasty _ _ (.integer 2) (.stream false {} [] (.far { host }))
      { host } (by simp [App.Serve.State.watching]) rfl rfl (by simp [App.Serve.awaitCap])
      (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_written :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.written App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a writable attach's size is answered `done` before its daemon confirmed it
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) []])
  simp only [App.Serve.Machine.written, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.written App.Serve.json.result App.Serve.step) (g :=
      App.Serve.step) _ (fun _ _ => rfl) _,
    App.Serve.reach_stream] at held
  exact
    App.Serve.controls_reach_rejects_written _ _ (.integer 2) (.stream false {} [] (.near {}))
      (by simp [App.Serve.State.watching]) rfl rfl (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_early :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.early App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- a read of nothing answers `done` a size its daemon has yet to confirm
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.attachLine, .read (.integer 2) [],
          App.Serve.sizing (.integer 3) (.integer 2) 1 1])
  simp only [App.Serve.Machine.early, App.Serve.impl] at held
  rw [App.Serve.reach_states (f :=
      App.Serve.early (D := wire.D) App.Serve.State.watching (App.Serve.json.result .done {})
        App.Serve.step)
      (g := App.Serve.step) _ (App.Serve.early_state _ _ App.Serve.step) _,
    App.Serve.reach_nearSized] at held
  exact
    App.Serve.attach_stream_rejects_early _ _ (.integer 2) { fenced := [.integer 3] }
      (by simp [App.Serve.State.watching]) (by simp)
      ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .done {})

theorem subscriptions_exact_rejects_agreeable :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.agreeable App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- an error a host answers to a forwarded size is taken for `done`
  obtain ⟨host, named⟩ := App.Serve.targetHost_ah
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.farAttachLine, .read (.integer 2) [],
          App.Serve.sizing (.integer 3) (.integer 2) 1 1])
  simp only [App.Serve.Machine.agreeable, App.Serve.impl] at held
  rw [App.Serve.reach_agreeable _ _ _ _ rfl, App.Serve.reach_farSized host named] at held
  exact
    App.Serve.controls_reach_rejects_agreeable _ _ (.integer 2)
      (.stream false {} [] (.far { host, awaiting := [{ asker := .integer 3, owed := 1 }] }))
      { host, awaiting := [{ asker := .integer 3, owed := 1 }] }
      (by simp [App.Serve.State.watching]) rfl rfl (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_frames_first :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.framesFirst App.Serve.peer) := by
  intro h
  -- its first line is a frame, not the hello
  exact App.Serve.Table.Peer.rejects_framesFirst h.2.2.2.2.1

theorem subscriptions_exact_rejects_typist :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.typist App.Serve.peer) := by
  intro h
  -- a read-only peer hands `serve` the keys of a `ui/input` it refuses
  exact App.Serve.Table.Peer.rejects_typist h.2.2.2.2.1

theorem subscriptions_exact_rejects_eager :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.eager App.Serve.peer) := by
  intro h
  -- a writable peer answers `ui/input` before `serve` took its keys
  exact App.Serve.Table.Peer.rejects_eager h.2.2.2.2.1

theorem subscriptions_exact_rejects_late_parser :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.lateParser App.Serve.peer) := by
  intro h
  -- a peer whose table ended answers a line of the pane's
  exact App.Serve.Table.Peer.rejects_lateParser h.2.2.2.2.1

private theorem init_quiet : (Vt.Vt.init 1 1).quiesce = Vt.Vt.init 1 1 := Vt.quiesce_of_quiet rfl

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip.of Session.wire Session.impl Session.store Vt.Vt.init Vt.Vt.feed
      Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  ⟨fun ms fits chunks cut =>
    ⟨(Wire.feedAll_feed _ _).trans
        (Wire.decode_encode_chunked ms (fun m hm => Wire.fits_wf m (fits m hm)) chunks cut),
      rfl⟩,
    Wire.inputFrames_exact, Wire.admits_iff, Wire.named_reads, fun _ _ s _ =>
    ⟨(Session.infoFields_wire s).1, Handoff.save_headed s⟩, Handoff.decode_unknown,
    Checkpoint.loadBytes_saveBytes_live, fun _ _ loaded =>
    ⟨Checkpoint.loadBytes_decodable loaded, Checkpoint.loadBytes_resave loaded⟩,
    fun c live undescribed old format3 => by
    rw [store_load, Checkpoint.loadBytes_format3 c live old format3,
      Checkpoint.readFields_three c.fields undescribed],
    fun c live old format4 => by
    rw [store_load, Checkpoint.loadBytes_format4 c live old format4, Checkpoint.readFields_four],
    Record.reads_back kept⟩

private theorem formats_round_trip_rejects_silence_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.silent Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a file system that keeps every record whole, as the claim says, and a message sent as nothing
  have read :=
    (h some (fun _ => rfl)).1 [.done] (by simp [Wire.Msg.Fits]) [] (by simp [Wire.Codec.silent])
  exact absurd (congrArg Prod.snd read.1) (by simp [Wire.feedAll])

theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.silent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_silence_parts

private theorem formats_round_trip_rejects_one_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.uncut Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- typed bytes one frame over the cap, sent as one frame
  obtain ⟨_, _, _, fits⟩ := (h some (fun _ => rfl)).2.1 (List.replicate (Wire.maxPayload + 1) 0)
  have whole := fits _ (List.mem_singleton_self _)
  simp only [Wire.Msg.Fits, List.length_replicate] at whole
  omega

theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.uncut Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_one_parts

private theorem formats_round_trip_rejects_any_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.anyLevel Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- an attach that names no protocol level
  cases ((h some (fun _ => rfl)).2.2.1 none).1 rfl

theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.anyLevel Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_any_parts

private theorem formats_round_trip_rejects_unread_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.asSent Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that leaves an older daemon's field as it was still reads `protocol`
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("protocol", "4")]).1
  simp [Wire.Codec.asSent] at k

theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.asSent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_unread_parts

private theorem formats_round_trip_rejects_dropped_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.dropsProtocol Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that drops an older daemon's `protocol` reads no `wire` from it
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("protocol", "4")]).2.1
  simp [Wire.Codec.dropsProtocol] at k

theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of (Wire.Codec.dropsProtocol Session.wire) Session.impl Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_dropped_parts

private theorem formats_round_trip_rejects_broken_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.broken Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.decode Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- no message, cut into no chunk: the decoder of a connection that brought nothing has failed
  have fresh := ((h some (fun _ => rfl)).1 [] (by simp) [] rfl).2
  simp [Wire.Codec.broken] at fresh

theorem formats_round_trip_rejects_broken :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.broken Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_broken_parts

private theorem formats_round_trip_rejects_empty_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            (fun (_ : State) => ([] : List (String × String))) Handoff.save Handoff.decode
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  intro h
  -- a daemon just booted, whose `info` answer lists nothing
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
          (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
      (by simp)

theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire (Session.Machine.unreported Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_empty_parts

private theorem formats_round_trip_rejects_unversioned_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
            (fun (bytes : List UInt8) =>
              Handoff.decode
                (Handoff.header Handoff.version ++
                  bytes.drop (Handoff.header Handoff.version).length))
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  intro h
  -- a reader that ignores the version a handoff names reads one of format 200
  let s := State.boot (Vt.Vt.init 1 1) [] []
  let rest := (Handoff.encode s Handoff.someWorld).drop (Handoff.header Handoff.version).length
  have refused := (h some (fun _ => rfl)).2.2.2.2.2.1 200 rest (by decide) (by decide)
  have dropped :
    (Handoff.header 200 ++ rest).drop (Handoff.header Handoff.version).length = rest := by
    simp [Handoff.header]
  have whole : Handoff.header Handoff.version ++ rest = Handoff.encode s Handoff.someWorld := by
    simp [rest, Handoff.encode]
  dsimp only at refused
  rw [dropped, whole, Handoff.decode_encode _ _ (.init 1 1) init_quiet] at refused
  cases refused

theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_unversioned_parts

private theorem formats_round_trip_rejects_refusal_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.decode
            (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that refuses every checkpoint, a fresh screen's among them
  cases (h some (fun _ => rfl)).2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)

theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_refusal_parts

private theorem formats_round_trip_rejects_fixed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.decode
            (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", []⟩) Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a writer that saves one checkpoint whatever it is given, so another saved one reads as it
  have empty := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
  have other := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "x", []⟩ (.init 1 1)
  have same := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.1 _ _ empty).2.symm.trans other
  exact absurd (congrArg (Option.map Checkpoint.Ckpt.cwd) same) (by decide)

theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", []⟩) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_fixed_parts

private theorem formats_round_trip_rejects_stored_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.decode
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that drops the description an older record reads with
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩
      (.init 1 1) (by simp)
      ⟨([0x4C, 0x4E, 0x47, 0x52, 3] ++
            (Checkpoint.saveBytes
                  ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩).data.toList.drop
              5).toArray⟩
      (by simp [Checkpoint.Store.forgetsDescription])
  simp only [Checkpoint.Store.forgetsDescription] at k
  rw [(formats_round_trip some (fun _ => rfl)).2.2.2.2.2.2.2.2.1
      ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")]⟩ (.init 1 1) (by simp) _ (by simp)] at k
  simp [Checkpoint.importDescription] at k

theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_stored_parts

private theorem formats_round_trip_rejects_current_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.decode
            (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that takes a format 4 record for today's keeps its `started_by` label as a starter
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [("started_by", "x")]⟩
      (.init 1 1) ⟨(Checkpoint.saveV4 ⟨Vt.Vt.init 1 1, "", [("started_by", "x")]⟩).toArray⟩
      (by simp [Checkpoint.saveV4_bytes, Checkpoint.Store.versionBlind])
  simp only [Checkpoint.Store.versionBlind, store_load] at k
  rw [Checkpoint.saveV4_retag, Checkpoint.loadBytes_saveBytes_live _ (.init 1 1)] at k
  simp at k

theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire Session.impl (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_current_parts

end Linger
