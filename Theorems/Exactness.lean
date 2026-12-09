module

public import Linger.App.CoreCode.Api
public import Linger.App.CoreCode.Commands
public import Linger.App.CoreCode.Entry
public import Linger.App.CoreCode.Serve
public import Linger.App.CoreCode.Codec
public import Linger.App.CoreCode.Wait
public import Linger.Import.CoreCode.Resurrect
public import Linger.Os.CoreCode.Answer
public import Linger.Session.CoreCode.Names
public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec
public import Linger.Target.CoreCode.Name
public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
public import Terminal.CoreCode.Render
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.JsonRpc
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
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
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode.Build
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

/-! # Part 3 of `Challenge.lean`, exactness: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem cli_one_meaning :
    App.CliOneMeaning App.Entry.route App.Commands.table App.Commands.lookup App.Commands.helpLine
      App.Commands.helpLines App.Commands.versionLine App.Api.parse App.Api.plan App.Api.answer
      App.Api.Said.render Terminal.Mediation.versionNumber Session.Build.number :=
  App.cli_one_meaning_holds

theorem cli_one_meaning_rejects_selector :
    ¬App.CliOneMeaning (fun (args : List String) => App.Entry.Route.session args) App.Commands.table
        App.Commands.lookup App.Commands.helpLine App.Commands.helpLines App.Commands.versionLine
        App.Api.parse App.Api.plan App.Api.answer App.Api.Said.render
        Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- a selector-less route would hand `attach` alone to the session CLI
  have := congrFun h.1 ["attach"]
  simp [App.Entry.Route.of] at this

theorem cli_one_meaning_rejects_crossed :
    ¬App.CliOneMeaning App.Entry.route App.Commands.table App.Commands.lookup App.Commands.helpLine
        App.Commands.helpLines App.Commands.versionLine App.Api.parse App.Api.Request.crossed
        App.Api.answer App.Api.Said.render Terminal.Mediation.versionNumber
        Session.Build.number := by
  intro h
  -- `detach x` would take `kill`'s transition
  have := congrFun h.2.2.1 (.detach "x")
  simp [App.Api.Request.crossed, App.Api.Request.act] at this

theorem cli_one_meaning_rejects_outside :
    ¬App.CliOneMeaning App.Entry.route App.Commands.table App.Commands.lookup App.Commands.helpLine
        App.Commands.helpLines App.Commands.versionLine App.Api.parse App.Api.plan
        (fun (_ : App.Api.Found) => Os.Answer.timedOut) App.Api.Said.render
        Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- a command that did what was asked would answer that its time ran out
  have := congrFun h.2.2.2.1 .done
  simp [App.Api.Found.answer] at this

theorem cli_one_meaning_rejects_bare :
    ¬App.CliOneMeaning App.Entry.route App.Commands.table App.Commands.lookup App.Commands.helpLine
        App.Commands.helpLines App.Commands.versionLine App.Api.parse App.Api.plan App.Api.answer
        (fun (said : App.Api.Said) => said.text ++ "\n") Terminal.Mediation.versionNumber
        Session.Build.number := by
  intro h
  have := h.2.2.2.2.1 { text := "" }
  simp at this

theorem cli_one_meaning_rejects_aliased :
    ¬App.CliOneMeaning App.Entry.route App.Commands.table
        (fun (word : String) => App.Commands.aliased.find? fun command => command.word == word)
        App.Commands.helpLine App.Commands.helpLines App.Commands.versionLine App.Api.parse
        App.Api.plan App.Api.answer App.Api.Said.render Terminal.Mediation.versionNumber
        Session.Build.number := by
  intro h
  obtain ⟨word, _, unique⟩ := h.2.2.2.2.2.1 .attach
  have long : "attach" = word := unique "attach" (by decide)
  have short : "a" = word := unique "a" (by decide)
  exact absurd (long.trans short.symm) (by decide)

theorem cli_one_meaning_rejects_hardcoded :
    ¬App.CliOneMeaning App.Entry.route App.Commands.table App.Commands.lookup App.Commands.helpLine
        App.Commands.helpLines
        ("linger " ++ Terminal.Mediation.versionNumber ++ " build " ++ toString (241 : Nat) ++
          " serve " ++
          App.Serve.protocolVersion)
        App.Api.parse App.Api.plan App.Api.answer App.Api.Said.render
        Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- a line that writes its build by hand names build 241, which this binary is not
  exact App.Commands.hardcoded_ne h.2.2.2.2.2.2.2.2.2

theorem one_request :
    App.Serve.OneRequest App.Serve.Call.request? App.Api.parse App.Api.answer Os.Answer.code
      App.Serve.result App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
      App.Serve.State.client App.Serve.step App.Serve.Remote.call App.Serve.Remote.heard
      App.Serve.Remote.found App.Serve.Remote.said Remote.scrub App.Serve.Remote.rows Name.accept
      Remote.argv := App.Serve.one_request_holds

theorem one_request_rejects_crossed :
    ¬App.Serve.OneRequest (fun (call : App.Serve.Call) => App.Serve.Call.request? call.crossed)
        App.Api.parse App.Api.answer Os.Answer.code App.Serve.result App.Serve.Method.reader
        App.Serve.State.init App.Serve.State.phase App.Serve.State.client App.Serve.step
        App.Serve.Remote.call App.Serve.Remote.heard App.Serve.Remote.found App.Serve.Remote.said
        Remote.scrub App.Serve.Remote.rows Name.accept Remote.argv := by
  intro h
  -- `session/detach x` would take `kill x`'s request
  have killed : App.Serve.Call.request? (.kill ⟨"x"⟩) = .ok (.kill "x", []) :=
    (App.Serve.Call.request?_iff _ _ _).mpr ⟨by decide, rfl⟩
  have crossed := (h.1 (.detach ⟨"x"⟩) (.kill "x") []).mp killed
  revert crossed
  decide

theorem one_request_rejects_outside :
    ¬App.Serve.OneRequest App.Serve.Call.request? App.Api.parse App.Api.answer Os.Answer.code
        (fun (_ : App.Api.Found) (shows : App.Serve.Shows) =>
          App.Serve.Result.json { toShows := shows, answer := "done", code := 0 })
        App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase App.Serve.State.client
        App.Serve.step App.Serve.Remote.call App.Serve.Remote.heard App.Serve.Remote.found
        App.Serve.Remote.said Remote.scrub App.Serve.Remote.rows Name.accept Remote.argv := by
  intro h
  -- a request that found no session would answer that it did what was asked
  have := h.2.2.1 .missing {}
  simp [App.Serve.Result.json, App.Serve.answerName, App.Api.answer, App.Api.Found.answer] at this

theorem one_request_rejects_cli :
    ¬App.Serve.OneRequest App.Serve.Call.request? App.Api.parse App.Api.answer Os.Answer.code
        App.Serve.result App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
        App.Serve.State.client (App.Serve.asCli App.Serve.step) App.Serve.Remote.call
        App.Serve.Remote.heard App.Serve.Remote.found App.Serve.Remote.said Remote.scrub
        App.Serve.Remote.rows Name.accept Remote.argv := by
  intro h
  -- a connection whose client, leanvim, shook hands would subscribe as the command line
  have k :=
    (h.2.2.2.1 App.Serve.cleanHandshake
          (.received (.ok (App.Serve.request (.integer 1) "sessions/subscribe" (.table #[]))))).1
      (.stream (.integer 1)) "sessions/subscribe" (.list (.every true none)) [] "cli"
      (by
        rw [App.Serve.reach_asCli, App.Serve.reach_cleanHandshake, App.Serve.asCli,
          App.Serve.subscribe_effects _ (.integer 1) App.Serve.protocolVersion rfl]
        simp)
  rw [App.Serve.reach_asCli, App.Serve.reach_cleanHandshake] at k
  simp [App.Serve.State.client] at k

theorem one_request_rejects_unshaken :
    ¬App.Serve.OneRequest App.Serve.Call.request? App.Api.parse App.Api.answer Os.Answer.code
        App.Serve.result App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
        App.Serve.State.client App.Serve.step App.Serve.Remote.call App.Serve.Remote.unshaken
        App.Serve.Remote.found App.Serve.Remote.said Remote.scrub App.Serve.Remote.rows Name.accept
        Remote.argv := by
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
          simp [App.Serve.Remote.unshaken, App.Serve.Remote.answerOf, App.Serve.member?,
            ExactJSON.RPC.RequestId.of?, List.lookup],
          rfl⟩).1
  obtain ⟨welcome, found, -⟩ := shook
  simp [App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?,
    List.lookup] at found

theorem one_request_rejects_remote_crossed :
    ¬App.Serve.OneRequest App.Serve.Call.request? App.Api.parse App.Api.answer Os.Answer.code
        App.Serve.result App.Serve.Method.reader App.Serve.State.init App.Serve.State.phase
        App.Serve.State.client App.Serve.step
        (fun (request : App.Api.Request) (name : String) (input : List UInt8) =>
          App.Serve.Remote.call (if request.op = .detach then .kill name else request) name input)
        App.Serve.Remote.heard App.Serve.Remote.found App.Serve.Remote.said Remote.scrub
        App.Serve.Remote.rows Name.accept Remote.argv := by
  intro h
  -- a call that crosses `detach` to `kill` has the host kill the session it was to detach
  have crossed := (h.2.2.2.2.1 (.detach "x") "x" [] [] 0 .done {} "far").1
  simp only [App.Api.Request.op, ↓reduceIte] at crossed
  rw [App.Serve.Remote.call_performed] at crossed
  simp [App.Serve.Remote.asked] at crossed

theorem serve_is_jsonrpc :
    App.Serve.IsJsonRpc App.Serve.Method.reader App.Serve.readLine ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching App.Serve.step App.Serve.result Terminal.Mediation.versionNumber Session.Build.number :=
  App.Serve.is_jsonrpc_holds

theorem serve_is_jsonrpc_rejects_crossed :
    ¬App.Serve.IsJsonRpc (App.Serve.Method.crossed App.Serve.Method.reader) App.Serve.readLine ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching App.Serve.step App.Serve.result Terminal.Mediation.versionNumber Session.Build.number := by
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
    ¬App.Serve.IsJsonRpc App.Serve.Method.reader (fun (bytes : ByteArray) => ExactJSON.Value.readCanonical Listing.depth bytes) ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching App.Serve.step App.Serve.result Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- ` 1`, a space before the integer 1, is JSON that is not canonical: a strict reader refuses it
  have spelled := congrFun h.2.1 " 1".toUTF8
  have strict := App.Serve.readCanonical_spaced_one
  rw [spelled, App.Serve.read_spaced_one] at strict
  cases strict

theorem serve_is_jsonrpc_rejects_dataless :
    ¬App.Serve.IsJsonRpc App.Serve.Method.reader App.Serve.readLine ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching (App.Serve.dataless App.Serve.step) App.Serve.result Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- a text that is no JSON gets the parse error with its data, where reading stopped and why
  have := h.2.2.1 [] (.error ⟨0, "x"⟩) (App.Serve.Calls_error _ _)
  simp only [App.Serve.reach, List.foldl_nil] at this
  rw [App.Serve.respondIn_error] at this
  simp [App.Serve.dataless, ExactJSON.RPC.response, ExactJSON.RPC.Error.value,
    ExactJSON.RPC.parseError] at this

theorem serve_is_jsonrpc_rejects_one_by_one :
    ¬App.Serve.IsJsonRpc App.Serve.Method.reader App.Serve.readLine ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching (App.Serve.oneByOne App.Serve.step) App.Serve.result Terminal.Mediation.versionNumber Session.Build.number := by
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
  simp only [App.Serve.reach, List.foldl_nil] at responds
  obtain ⟨answers, -, -, same⟩ :=
    responds (.ok (.array #[.integer 1, .integer 2])) (fun _ => (.done, {})) []
      (fun _ _ _ _ _ held => by
        rw [stepped] at held
        simp at held)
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
    ¬App.Serve.IsJsonRpc App.Serve.Method.reader App.Serve.readLine ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching (App.Serve.eager App.Serve.step) App.Serve.result Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- a fresh connection would answer `sessions/list` before its handshake
  have heard :=
    h.2.2.2.2.1 [] (.received (.ok (App.Serve.request (.integer 1) "sessions/list" (.table #[]))))
  simp only [App.Serve.reach, List.foldl_nil] at heard
  unfold App.Serve.Negotiated at heard
  have negotiating :=
    heard.2.1 (fun _ ready => by simp [App.Serve.State.init, App.Serve.State.phase] at ready)
  simp only [App.Serve.eager, App.Serve.request?_request] at negotiating
  have := negotiating _ (List.mem_singleton.mpr rfl)
  simp [App.Serve.Effect.Negotiating, App.Serve.results_response, App.Serve.welcome,
    App.Serve.Welcome.json] at this

theorem serve_is_jsonrpc_rejects_chatty :
    ¬App.Serve.IsJsonRpc App.Serve.Method.reader App.Serve.readLine ExactJSON.Value.read App.Serve.State.init App.Serve.State.phase App.Serve.State.subscription App.Serve.State.watching (App.Serve.chatty App.Serve.step) App.Serve.result Terminal.Mediation.versionNumber Session.Build.number := by
  intro h
  -- a connection with no subscription open would notify when its writer is free
  have heard := h.2.2.2.2.1 [] .writable
  simp only [App.Serve.reach, List.foldl_nil] at heard
  unfold App.Serve.Negotiated at heard
  have :=
    heard.2.2.2.2.2.1 (.notify "sessions/changed" (.table #[])) (by simp [App.Serve.chatty])
      "sessions/changed" (.table #[]) rfl
  obtain ⟨id, names, -⟩ := this
  simp [App.Serve.member?] at names

theorem one_renderer (v : Vt.Vt) (row : Vt.Row)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    ((App.Serve.Screen.render v).lines.map fun line => line.text ++ [0x0A]).flatten =
        Render.screenText v ∧
      (App.Serve.Screen.render v).lines =
        (List.range v.rowCount).map (fun y => App.Serve.Line.of (v.getRow y)) ∧
      (App.Serve.Line.of row).text = Render.rowText row ∧
      App.Serve.Span.expand (App.Serve.Line.of row).spans = App.Serve.Line.pens row ∧
      App.Serve.Span.Compact (App.Serve.Line.of row).spans ∧
      (App.Serve.Screen.render v).cursor =
        { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible } ∧
      (App.Serve.Screen.render v).title = v.windowTitle.map Render.textChar :=
  ⟨App.Serve.Screen.render_capture v hv, App.Serve.Screen.render_lines v,
    App.Serve.Line.of_text row, App.Serve.Line.of_spans row, App.Serve.Line.of_compact row,
    App.Serve.Screen.render_cursor v, App.Serve.Screen.render_title v⟩

theorem one_renderer_rejects_untrimmed :
    ¬∀ (v : Vt.Vt) (row : Vt.Row),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          ((App.Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                      v).lines.map
                  fun line => line.text ++ [0x0A]).flatten =
              Render.screenText v ∧
            (App.Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                  v).lines =
              (List.range v.rowCount).map (fun y => App.Serve.Line.of (v.getRow y)) ∧
            (App.Serve.Line.of row).text = Render.rowText row ∧
            App.Serve.Span.expand (App.Serve.Line.of row).spans = App.Serve.Line.pens row ∧
            App.Serve.Span.Compact (App.Serve.Line.of row).spans ∧
            (App.Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                  v).cursor =
              { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible } ∧
            (App.Serve.Screen.untrimmed (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow)
                  v).title =
              v.windowTitle.map Render.textChar := by
  intro h
  -- a renderer that keeps a fresh cell's trailing blank prints it, where `capture` prints nothing
  have := (h (Vt.Vt.init 1 1) #[] (.init 1 1)).1
  rw [App.Serve.untrimmed_init_one, App.Serve.screenText_init_one] at this
  simp at this

theorem history_log_exact (s : App.Serve.State) (version : String) (id : App.Serve.Id)
    (pending left : App.Serve.Log App.Serve.Line) (screen : App.Serve.Screen)
    (ready : s.phase = .ready version) :
    App.Serve.HistoryLog App.Serve.State.watching App.Serve.step App.Serve.result s id pending
      screen left :=
  ⟨fun asked =>
    ⟨(App.Serve.watched_history_opens s version id screen left ready asked).1, _,
      (App.Serve.watched_history_opens s version id screen left ready asked).2, by
      simpa [App.Serve.Log.reads] using App.Serve.Log.append_masks App.Serve.historyCap {} left⟩,
    fun holds =>
    ⟨(App.Serve.watched_history s version id pending screen left ready holds).1,
      ⟨_, (App.Serve.watched_history s version id pending screen left ready holds).2,
        App.Serve.Log.append_masks _ pending left⟩,
      (App.Serve.flush_history s version id pending ready holds).1,
      (App.Serve.flush_history s version id pending ready holds).2⟩⟩

theorem history_log_exact_rejects_uncounted :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id)
        (pending left : App.Serve.Log App.Serve.Line) (screen : App.Serve.Screen),
        s.phase = .ready version →
          App.Serve.HistoryLog App.Serve.State.watching (App.Serve.uncounted App.Serve.step)
            App.Serve.result s id pending screen left := by
  intro h
  -- a connection that forgets a look's count of drops reads no gap where the look dropped a line
  let screen : App.Serve.Screen := { lines := [], cursor := ⟨0, 0, true⟩, title := "" }
  have held :=
    (h ({ stage := .ready "1", watches := [(.integer 1, .history {})] } : App.Serve.StateRec) "1"
          (.integer 1) {} { tail := [], dropped := 1 } screen rfl).2
      (by simp [App.Serve.State.watching])
  obtain ⟨kept, holds, masks⟩ := held.2.1
  simp [App.Serve.uncounted, App.Serve.step, App.Serve.watched, App.Serve.State.phase,
    App.Serve.State.watching, App.Serve.State.setWatch, App.Serve.Log.append] at holds
  subst holds
  simp [App.Serve.Log.reads, App.Serve.Log.Masks] at masks

theorem serve_attach_exact (s : App.Serve.State) (version : String) (id : App.Serve.Id)
    (dec : Wire.Decoder) (pending bytes screen : List UInt8) (found : App.Api.Found)
    (said : App.Serve.Log String) (ready : s.phase = .ready version) :
    App.Serve.AttachStream App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
      Os.Answer.code App.Serve.paint Wire.Decoder.feed s id dec pending bytes screen found said :=
  App.Serve.attach_stream s version id dec pending bytes screen found said ready

theorem serve_attach_exact_rejects_unpainted :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id) (dec : Wire.Decoder)
        (pending bytes screen : List UInt8) (found : App.Api.Found) (said : App.Serve.Log String),
        s.phase = .ready version →
          App.Serve.AttachStream App.Serve.State.watching
            (App.Serve.unpainted App.Serve.State.watching App.Serve.step) App.Serve.result
            App.Api.answer Os.Answer.code App.Serve.paint Wire.Decoder.feed s id dec pending bytes
            screen found said := by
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
  obtain ⟨rest, sent, streamed⟩ :=
    ((h ({ stage := .ready "1", watches := [(.integer 1, .attaching false)] } : App.Serve.StateRec)
            "1" (.integer 1) {} [] (Wire.encode (.output [65])) [] .done {} rfl false).1
        (by simp [App.Serve.State.watching])).1
  simp [App.Serve.unpainted, App.Serve.State.watching, App.Serve.step, App.Serve.readAttach,
    App.Serve.State.phase, App.Serve.streamed, quiet, App.Serve.State.setWatch] at sent streamed
  subst sent
  simp [App.Serve.Streamed, painted, Wire.shown, Wire.Msg.ends] at streamed

theorem serve_attach_exact_rejects_unframed :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id) (dec : Wire.Decoder)
        (pending bytes screen : List UInt8) (found : App.Api.Found) (said : App.Serve.Log String),
        s.phase = .ready version →
          App.Serve.AttachStream App.Serve.State.watching App.Serve.step App.Serve.result
            App.Api.answer Os.Answer.code App.Serve.unframed Wire.Decoder.feed s id dec pending
            bytes screen found said := by
  intro h
  -- a screen read as its bytes, unframed, is read as frames: the bytes of an input frame leave
  -- nothing waiting for the subscriber, where the screen should
  have framed :
    Wire.Decoder.feed {} (Wire.encode (.input [66])) =
      ({ buf := [], errored := false }, [.input [66]]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.input [66]]
        (by simpa using Wire.fits_wf _ (by simp [Wire.Msg.Fits, Wire.maxPayload]))
  obtain ⟨_, _, shown, _⟩ :=
    (h ({ stage := .ready "1", watches := [(.integer 1, .attaching false)] } : App.Serve.StateRec)
          "1" (.integer 1) {} [] [] (Wire.encode (.input [66])) .done {} rfl false).1
      (by simp [App.Serve.State.watching])
  simp [App.Serve.unframed, App.Serve.State.watching, App.Serve.step, App.Serve.readAttach,
    App.Serve.State.phase, App.Serve.streamed, framed, Wire.shown, Wire.Msg.ends,
    App.Serve.State.setWatch] at shown
  simp [Wire.encode] at shown

theorem serve_attach_exact_rejects_done_anyway :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id) (dec : Wire.Decoder)
        (pending bytes screen : List UInt8) (found : App.Api.Found) (said : App.Serve.Log String),
        s.phase = .ready version →
          App.Serve.AttachStream App.Serve.State.watching App.Serve.step App.Serve.result
            App.Serve.doneAnyway Os.Answer.code App.Serve.paint Wire.Decoder.feed s id dec pending
            bytes screen found said := by
  intro h
  -- the last update of an attach that found no session says `notFound`, not `done`
  obtain ⟨_, _, _, _, ⟨params, closed, last, _, closedIs, named, -⟩, _⟩ :=
    (h
          ({ stage := .ready "1", watches := [(.integer 1, .stream false {} [])] } :
            App.Serve.StateRec)
          "1" (.integer 1) {} [] [] [] .missing {} rfl false).2
      (by simp [App.Serve.State.watching])
  simp [App.Serve.State.watching, App.Serve.step, App.Serve.unwatched,
    App.Serve.State.phase] at last
  subst last
  rw [App.Serve.Output.update_closing] at closedIs
  have same := congrArg (App.Serve.member? "answer") (Option.some.inj closedIs)
  rw [App.Serve.Result.json_answer, App.Serve.Result.json_answer, named] at same
  simp [App.Serve.closedResult, App.Serve.answered, App.Serve.doneAnyway, App.Api.answer,
    App.Api.Found.answer, App.Serve.answerName] at same

theorem remote_attach_exact (id : App.Serve.Id) (stream : List (ExactJSON.Value × List UInt8))
    (typed : List UInt8) :
    App.Serve.Remote.Relays App.Serve.Remote.relay App.Serve.Remote.keys id stream typed :=
  App.Serve.Remote.relays id stream typed

theorem remote_attach_exact_rejects_undecoded :
    ¬∀ (id : App.Serve.Id) (stream : List (ExactJSON.Value × List UInt8)) (typed : List UInt8),
        App.Serve.Remote.Relays App.Serve.Remote.undecoded App.Serve.Remote.keys id stream typed :=
  App.Serve.Remote.relays_rejects_undecoded

theorem listed_unrecorded (records : Session.Records) (panes : List Import.Resurrect.Pane)
    (pane : Import.Resurrect.Pane) :
    pane ∈ Import.Resurrect.listed records panes ↔ pane ∈ panes ∧ records.holds pane.name = false :=
  Import.Resurrect.mem_listed records panes pane

theorem listed_unrecorded_rejects_never :
    ¬∀ (records : Session.Records) (panes : List Import.Resurrect.Pane)
        (pane : Import.Resurrect.Pane),
        pane ∈
            (fun (_ : Session.Records) (_ : List Import.Resurrect.Pane) =>
                ([] : List Import.Resurrect.Pane))
              records panes ↔
          pane ∈ panes ∧ records.holds pane.name = false := by
  intro h
  have :=
    (h ⟨[], [], [], [], [], []⟩ [{ name := "a", dir := "", line := 0 }]
          { name := "a", dir := "", line := 0 }).mpr
      ⟨by simp, by decide⟩
  simp at this

theorem adopt_exclusive (records : Session.Records) (pane : Import.Resurrect.Pane)
    (contents : Option String) :
    Import.Resurrect.adopt records pane contents =
      if records.holds pane.name then none else some (Import.Resurrect.checkpoint pane contents) :=
  Import.Resurrect.adopt_eq records pane contents

theorem adopt_exclusive_rejects_overwrite :
    ¬∀ (records : Session.Records) (pane : Import.Resurrect.Pane) (contents : Option String),
        (fun (_ : Session.Records) (pane : Import.Resurrect.Pane) (contents : Option String) =>
              some (Import.Resurrect.checkpoint pane contents))
            records pane contents =
          if records.holds pane.name then none
          else some (Import.Resurrect.checkpoint pane contents) := by
  intro h
  have := h ⟨["a"], [], [], [], [], []⟩ { name := "a", dir := "", line := 0 } none
  simp [Session.Records.holds] at this

theorem dismissal_happened (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) (deadline heldSince : Option Nat) (now : Nat) :
    Record.answer (afterSave (Record.encode Import.Resurrect.dismissal)) = some .dismissed ∧
      App.Wait.Next.told
          (App.Wait.decide deadline heldSince now
            (.recorded (Record.answer (afterSave (Record.encode Import.Resurrect.dismissal))))) =
        some .notFound := by
  have read :
    Record.answer (afterSave (Record.encode Import.Resurrect.dismissal)) = some .dismissed := by
    rw [kept]; rfl
  exact
    ⟨read, by
      rw [read]; rfl⟩

theorem dismissal_happened_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          ∀ (deadline heldSince : Option Nat) (now : Nat),
            Record.answer (afterSave (Record.encode (Record.ended (.signaled 1)))) =
                some .dismissed ∧
              App.Wait.Next.told
                  (App.Wait.decide deadline heldSince now
                    (.recorded
                      (Record.answer (afterSave (Record.encode (Record.ended (.signaled 1))))))) =
                some .notFound := by
  intro h
  have := (h some (fun _ => rfl) none none 0).1
  rw [Record.answer_ended] at this
  cases this

theorem names_round_trip (s name : String) :
    (Name.accept s = some name ↔ name = s ∧ Name.Accepted s) ∧
      (Name.Usable name →
        Remote.targetArgs ["--", name] = some (name, []) ∧
          Names.entryName (Names.entryFile name) = some name) ∧
      Name.accept "build · ✓ tests" = some "build · ✓ tests" :=
  ⟨Name.accept_eq_some_iff s name, fun usable =>
    ⟨Remote.targetArgs_separated name [], Names.entryName_entryFile name usable⟩,
    (Name.accept_eq_some_iff _ _).mpr ⟨rfl, .inl ((Name.usable_iff _).mp (by decide))⟩⟩

theorem names_round_trip_rejects_keyed :
    ¬∀ (s name : String),
        (Name.keyed s = some name ↔ name = s ∧ Name.Accepted s) ∧
          (Name.Usable name →
            Remote.targetArgs ["--", name] = some (name, []) ∧
              Names.entryName (Names.entryFile name) = some name) ∧
          Name.keyed "build · ✓ tests" = some "build · ✓ tests" := by
  intro h
  have := (h "a b" "a b").1.mpr ⟨rfl, .inl ((Name.usable_iff _).mp (by decide))⟩
  revert this
  decide

theorem check_eq_some_iff (s result : String) :
    Name.check s = some result ↔ result = s ∧ Name.Valid s := Name.check_eq_some_iff s result

theorem check_eq_some_iff_rejects_any :
    ¬∀ (s result : String), (fun s => some s) s = some result ↔ result = s ∧ Name.Valid s := by
  intro h
  exact absurd ((h "" "").mp rfl).2.1 (by simp)

theorem checkHosts_ok_iff (hosts result : List String) :
    Remote.checkHosts hosts = .ok result ↔
      result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Remote.hostClean x = true :=
  Remote.checkHosts_ok_iff hosts result

theorem checkHosts_ok_iff_rejects_any :
    ¬∀ (hosts result : List String),
        (fun (hosts : List String) => (.ok hosts : Except String (List String))) hosts =
            .ok result ↔
          result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Remote.hostClean x = true := by
  intro h
  have twice := ((h ["a", "a"] ["a", "a"]).mp rfl).2.1
  simp at twice

theorem metadata_dirs (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ Start.metadata name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ Start.metadata name pid created cmd dir saved ↔
          saved = some d ∧ d ≠ dir := Start.metadata_dirs name pid created cmd dir saved

theorem metadata_dirs_rejects_silent :
    ¬∀ (name pid created cmd dir : String) (saved : Option String),
        ("start_dir", dir) ∈
            (fun (_ _ _ _ dir : String) (_ : Option String) => [("start_dir", dir)]) name pid
              created cmd dir saved ∧
          ∀ d,
            ("saved_dir", d) ∈
                (fun (_ _ _ _ dir : String) (_ : Option String) => [("start_dir", dir)]) name pid
                  created cmd dir saved ↔
              saved = some d ∧ d ≠ dir := by
  intro h
  have moved := ((h "" "" "" "" "b" (some "a")).2 "a").2 ⟨rfl, by decide⟩
  simp at moved

end Linger
