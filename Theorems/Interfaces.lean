module

public import Linger.App.CoreCode.Cli
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreCode.Serve
public import Linger.App.CoreCode.Json
public import Linger.App.CoreCode.RemoteClient
public import Linger.App.CoreCode.Screener
public import Linger.App.CoreCode.Codec
public import Linger.App.CoreCode.Peer
public import Linger.Display.CoreCode.Status
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
public import Linger.Target.CoreSpec.Wrong
public import Terminal.CoreCode.Render
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.JsonRpc
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Screens
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Subscriptions.Tables
import all Linger.App.Proofs.Subscriptions.Controls
import all Linger.App.Proofs.Subscriptions.Peer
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
  exact App.Commands.hardcoded_ne h.2.2.2.2.2.2.2.2.2.1

theorem cli_one_meaning_rejects_attach_by_name :
    ¬App.CliOneMeaning (App.Cli.attachByName App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- a first word no command has would attach the session of that name
  have := h.2.1 ["x"] ["x"] (.attach false "x" []) (by simp [App.Entry.Route.of]) (by decide)
  revert this
  decide

theorem cli_one_meaning_rejects_hidden :
    ¬App.CliOneMeaning (App.Cli.hidden App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- the table would hold no row of the last command
  have := h.2.2.2.2.2.2.1
  revert this
  decide

theorem cli_one_meaning_rejects_stale_help :
    ¬App.CliOneMeaning (App.Cli.staleHelp App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- the help would hold a line fewer than the table holds commands
  have := congrArg List.length h.2.2.2.2.2.2.2.1
  revert this
  decide

theorem cli_one_meaning_rejects_argless :
    ¬App.CliOneMeaning (App.Cli.argless App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- `attach`'s word would name it without the arguments its row gives it
  have := (h.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)).1
  revert this
  decide

theorem cli_one_meaning_rejects_indented :
    ¬App.CliOneMeaning (App.Cli.indented App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- a command's help line would begin with two spaces, not its word
  obtain ⟨rest, line⟩ := (h.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
  have := congrArg (fun s => s.toList.head?) line
  simp [App.Cli.indented, String.toList_append] at this

theorem cli_one_meaning_rejects_one_word :
    ¬App.CliOneMeaning (App.Cli.refusesOneWord App.cli) Terminal.Mediation.versionNumber := by
  intro h
  -- `linger ls`, which lists every session, would be a usage error
  have := h.2.2.2.2.2.2.2.2.2.2 (.list (.every false none)) trivial
  revert this
  decide

theorem one_request :
    App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote Target.impl
      Display.status := App.Serve.one_request_holds

theorem one_request_rejects_crossed :
    ¬App.Serve.OneRequest (App.Serve.Json.crossedCalls App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  intro h
  -- `session/detach x` would take `kill x`'s request
  have killed : App.Serve.Call.request? (.kill ⟨"x"⟩) = .ok (.kill "x", []) :=
    (App.Serve.Call.request?_iff _ _ _).mpr ⟨by decide, rfl⟩
  have crossed := (h.1 (.detach ⟨"x"⟩) (.kill "x") []).mp killed
  revert crossed
  decide

theorem one_request_rejects_outside :
    ¬App.Serve.OneRequest (App.Serve.Json.outside App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  intro h
  -- a request that found no session would answer that it did what was asked
  have := h.2.2.1 .missing {}
  simp [App.Serve.Json.outside, App.Serve.Result.json, App.Serve.answerName, App.Api.answer,
    App.Api.Found.answer] at this

theorem one_request_rejects_cli :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.asCli App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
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
        (App.Serve.RemoteClient.unshaken App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a reading that takes request 2's answer whatever request 1 got hears a host that never
  -- shook hands answer
  have answered :=
    (h.2.2.2.2.1 (.detach "x") "x" []
        [.table
            #[("id", .integer 2),
              ("result", .table #[("answer", .string "done"), ("code", .integer 0)])]]
        0 .done { records? := some [] } "far").2.1
  have shook :=
    (answered.mp
        (by
          simp [App.Serve.RemoteClient.unshaken, App.Serve.Remote.unshaken,
            App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?,
            List.lookup])).1
  obtain ⟨welcome, found, -⟩ := shook
  simp [App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?,
    List.lookup] at found

theorem one_request_rejects_remote_crossed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.crossed App.Serve.remote) Target.impl Display.status := by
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
        (App.Serve.RemoteClient.lenient App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a client that refuses no open would open a writable attach on a host before the fence
  obtain ⟨messages, stale⟩ := stale_hello
  have refused :=
    (h.2.2.2.2.2.2.1 false messages (App.Serve.Remote.fencedBuild - 1)).mpr ⟨rfl, stale⟩
  simp [App.Serve.RemoteClient.lenient] at refused

theorem one_request_rejects_modeless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.modeless App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a client that refuses a read-only open as a writable one refuses one there too
  obtain ⟨messages, stale⟩ := stale_hello
  have refused :=
    (h.2.2.2.2.2.2.1 true messages (App.Serve.Remote.fencedBuild - 1)).mp
      (by
        simp only [App.Serve.RemoteClient.modeless, App.Serve.remote_refusing]
        exact (App.Serve.Remote.refusing_iff false messages _).mpr ⟨rfl, stale⟩)
  exact Bool.noConfusion refused.1

/-- Some host's `serve` is of a build before a threshold: one that welcomes as that build, request
1's answer. -/
private theorem hello_before (build threshold : Nat) (before : build < threshold) :
    ∃ messages, App.Serve.Remote.Before messages build threshold :=
  ⟨[.table
        #[("id", .integer 1),
          ("result", (App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" build).json)]],
    App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" build, by
    simp [App.Serve.Remote.answerOf, App.Serve.member?, ExactJSON.RPC.RequestId.of?, List.lookup],
    List.mem_singleton.mpr rfl, rfl, before⟩

theorem one_request_rejects_trusting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.trusting App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a client that takes every host's send as its own takes one of a host before the count so
  obtain ⟨messages, before⟩ := hello_before 0 App.Serve.Remote.sendCountBuild (by decide)
  have taken :=
    (h.2.2.2.2.2.2.2.1 (.send "x" (.text [])) messages .done 0).mpr ⟨rfl, .inl rfl, before⟩
  simp [App.Serve.RemoteClient.trusting] at taken

theorem one_request_rejects_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.doubting App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a client that doubts every request of a host before the count doubts a `kill` there
  obtain ⟨messages, before⟩ := hello_before 0 App.Serve.Remote.sendCountBuild (by decide)
  have doubted :=
    (h.2.2.2.2.2.2.2.1 (.kill "x") messages .done 0).mp
      (by
        simp only [App.Serve.RemoteClient.doubting, App.Serve.remote_sendUncounted]
        exact (App.Serve.Remote.sendUncounted_iff _ messages .done 0).mpr ⟨rfl, .inl rfl, before⟩)
  simp [App.Api.Request.op] at doubted

theorem one_request_rejects_keys_trusting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.keysTrusting App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a client that takes every host's answers of keys as its own takes one before the count so
  obtain ⟨messages, before⟩ :=
    hello_before (App.Serve.Remote.keyCountBuild - 1) App.Serve.Remote.keyCountBuild (by decide)
  have taken :=
    (h.2.2.2.2.2.2.2.2.1 true messages (App.Serve.Remote.keyCountBuild - 1)).mpr ⟨rfl, before⟩
  simp [App.Serve.RemoteClient.keysTrusting] at taken

theorem one_request_rejects_size_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.sizeDoubting App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a client that doubts a size as keys doubts one of a host before the count
  obtain ⟨messages, before⟩ :=
    hello_before (App.Serve.Remote.keyCountBuild - 1) App.Serve.Remote.keyCountBuild (by decide)
  have doubted :=
    (h.2.2.2.2.2.2.2.2.1 false messages (App.Serve.Remote.keyCountBuild - 1)).mp
      (by
        simp only [App.Serve.RemoteClient.sizeDoubting, App.Serve.remote_keysUncounted]
        exact (App.Serve.Remote.keysUncounted_iff true messages _).mpr ⟨rfl, before⟩)
  exact Bool.noConfusion doubted.1

/-- A notification, which has no id, is read as its method and params. -/
private theorem request?_notification (method : String) (ms : Array (String × ExactJSON.Value)) :
    ExactJSON.RPC.request? (App.Serve.notification method (.table ms)) =
      some (none, method, .table ms) := by
  simp [ExactJSON.RPC.request?, App.Serve.notification, List.lookup, ExactJSON.RPC.params?,
    ExactJSON.RPC.id?]

/-- The state `leanvim`'s `initialize` leaves a fresh connection in. -/
private theorem step_leanvim :
    (App.Serve.step App.Serve.State.init
          (.received
            (.ok
              (App.Serve.request (.integer 1) "initialize"
                ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                   protocolVersion := App.Serve.protocolVersion } :
                    App.Serve.Initialize).json)))).1 =
      ({ stage := .negotiated App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
  have clean : App.Serve.cleanName "leanvim" = true :=
    (App.Serve.cleanName_iff _).mpr App.Serve.clientName_leanvim
  have spoken : App.Serve.protocolVersion ∈ App.Serve.versions := List.mem_singleton.mpr rfl
  rw [App.Serve.handshake_line _ _ _ _ _ _ (App.Serve.request?_initialize _ _)
      (App.Serve.read_initialize _) rfl]
  simp only [App.Serve.greet, App.Serve.init_phase, clean, spoken, ↓reduceIte]
  rfl

/-- `reinitialized` steps leanvim's handshake as the step it wraps does. -/
private theorem reach_reinitialized :
    App.Serve.reach App.Serve.State.init
        (App.Serve.reinitialized App.Serve.State.init App.Serve.State.phase App.Serve.step)
        App.Serve.cleanHandshake =
      App.Serve.reach App.Serve.State.init App.Serve.step App.Serve.cleanHandshake := by
  simp only [App.Serve.reach, App.Serve.cleanHandshake, List.foldl_cons, List.foldl_nil,
    App.Serve.reinitialized, App.Serve.init_phase]
  rw [step_leanvim]
  simp only [App.Serve.State.phase, request?_notification]

theorem one_request_rejects_reinitialized :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.reinitialized App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  intro h
  -- after leanvim's handshake, a second `initialize` would rename the connection's client
  have clean : App.Serve.cleanName "other" = true := by decide
  have spoken : App.Serve.protocolVersion ∈ App.Serve.versions := List.mem_singleton.mpr rfl
  have k :=
    (h.2.2.2.1 App.Serve.cleanHandshake
        (.received
          (.ok
            (App.Serve.request (.integer 2) "initialize"
              ({ capabilities? := none, clientInfo := { name := "other", version? := none },
                 protocolVersion := App.Serve.protocolVersion } :
                  App.Serve.Initialize).json)))).2.1
  simp only [App.Serve.Machine.reinitialized, App.Serve.impl] at k
  rw [reach_reinitialized, App.Serve.reach_cleanHandshake] at k
  simp only [App.Serve.reinitialized, App.Serve.State.phase, App.Serve.request?_initialize] at k
  rw [App.Serve.handshake_line _ _ _ _ _ _ (App.Serve.request?_initialize _ _)
      (App.Serve.read_initialize _) rfl] at k
  have fresh : App.Serve.State.init.stage = .fresh := rfl
  simp [App.Serve.greet, fresh, clean, spoken, App.Serve.State.client, App.Serve.State.phase] at k

theorem one_request_rejects_miscoded :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.miscoded App.Serve.impl App.Serve.json.reader) App.Serve.remote
        Target.impl Display.status := by
  intro h
  -- a fresh connection would refuse a client's name that is not clean as an invalid request
  have dirty : ¬App.Serve.ClientName "\x07" := by
    simp [App.Serve.ClientName, Display.Printable, App.Serve.clientNameBytes]
  have k :=
    (h.2.2.2.1 []
          (.received
            (.ok
              (App.Serve.request (.integer 1) "initialize"
                ({ capabilities? := none, clientInfo := { name := "\x07", version? := none },
                   protocolVersion := App.Serve.protocolVersion } :
                    App.Serve.Initialize).json)))).2.2
      _ (.integer 1) _ none { name := "\x07", version? := none } App.Serve.protocolVersion
      App.Serve.init_phase rfl (App.Serve.request?_initialize _ _) (App.Serve.read_initialize _)
      dirty
  simp only [App.Serve.Machine.miscoded, App.Serve.impl, App.Serve.reach, List.foldl_nil,
    App.Serve.miscoded, App.Serve.request?_initialize, App.Serve.json_reader,
    App.Serve.read_initialize] at k
  rw [App.Serve.step_unclean _ _ (.integer 1) _ none { name := "\x07", version? := none }
      App.Serve.protocolVersion App.Serve.init_phase (App.Serve.request?_initialize _ _)
      (App.Serve.read_initialize _) dirty] at k
  simp [App.Serve.init_phase, App.Serve.versions, ExactJSON.RPC.response, ExactJSON.RPC.Error.value,
    App.Serve.refused, ExactJSON.RPC.invalidParams, ExactJSON.RPC.invalidRequest] at k

theorem one_request_rejects_mute :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.mute App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a host that wrote nothing and exited 2, as a linger without `serve` does, would read as silent
  have refused := (h.2.2.2.2.1 .serve "x" [] [] 2 .done {} "far").2.2.1
  have usage : App.Serve.Remote.Usage [] 2 := by
    simp [App.Serve.Remote.Usage, App.Serve.Remote.Shook, App.Serve.Remote.answerOf]
  have real : App.Serve.Remote.heard [] 2 = .refused :=
    (App.Serve.Remote.heard_refused [] 2).mpr usage
  have := refused.mpr usage
  simp [App.Serve.RemoteClient.mute, App.Serve.remote_heard, real] at this

theorem one_request_rejects_by_status :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.byStatus App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a host that found no session would answer as a program that exited 127
  have := (h.2.2.2.2.1 .serve "x" [] [] 0 .notFound {} "far").2.2.2.1
  revert this
  decide

theorem one_request_rejects_unscrubbed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unscrubbed App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a host that says an escape would have it written to the terminal
  have := (h.2.2.2.2.1 .serve "x" [] [] 0 .done { said? := some ["\x1bx"] } "far").2.2.2.2
  revert this
  decide

theorem one_request_rejects_unqualified :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unqualified App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a host's record with no name, which no target takes, would be listed
  have := congrArg List.length (h.2.2.2.2.2.1 "far" [] 0 [∅]).2.2
  simp [App.Serve.RemoteClient.unqualified, App.Serve.Record.key, Linger.Display.Listing.Record.key,
    Linger.Display.Listing.Record.text?] at this
  have refused : Target.impl.accept "" = none := by decide
  simp [refused] at this

theorem one_request_rejects_one_word :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.oneWord Target.impl) Display.status := by
  intro h
  -- a transport that runs its words as given would look for a program named `linger serve`
  have := h.2.2.2.2.2.2.2.2.2.1 ⟨["ssh", "far"]⟩
  revert this
  decide

/-- Two steps that leave the same state on each of some events reach the same state on them. -/
private theorem reach_agree {σ : Type} {f g : σ → App.Serve.Event → σ × List App.Serve.Effect} :
    ∀ (init : σ) (evs : List App.Serve.Event),
      (∀ s, ∀ ev ∈ evs, (f s ev).1 = (g s ev).1) →
        App.Serve.reach init f evs = App.Serve.reach init g evs
  | _, [], _ => rfl
  | init, ev :: evs, agree => by
    show App.Serve.reach (f init ev).1 f evs = App.Serve.reach (g init ev).1 g evs
    rw [agree init ev (by simp)]
    exact reach_agree _ evs fun s e mem => agree s e (by simp [mem])

/-- Each line of leanvim's handshake performs nothing under a ticket and changes no watch. -/
private theorem handshake_quiet (s : App.Serve.State) :
    ∀ ev ∈ App.Serve.cleanHandshake,
      App.Serve.tickets (App.Serve.step s ev).2 = [] ∧
        (App.Serve.step s ev).1.watches = s.watches := by
  intro ev mem
  simp only [App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · rw [App.Serve.handshake_line _ _ _ _ _ _ (App.Serve.request?_initialize _ _)
        (App.Serve.read_initialize _) rfl]
    refine ⟨App.Serve.tickets_respond _, ?_⟩
    rcases
        App.Serve.greet_cases s (some (.integer 1))
          (.initialize none { name := "leanvim", version? := none } App.Serve.protocolVersion) with
        ⟨_, _, _, _, -, -, -, -, -, g⟩ | ⟨_, -, -, -, g⟩ | ⟨_, g⟩ <;>
      rw [g]
  · rw [App.Serve.handshake_line _ _ _ _ _ _ (request?_notification "initialized" #[])
        (App.Serve.Method.reader_json .initialized) rfl]
    refine ⟨App.Serve.tickets_respond _, ?_⟩
    rcases App.Serve.greet_cases s none .initialized with ⟨_, _, _, _, -, -, -, -, -, g⟩ |
        ⟨_, -, -, -, g⟩ | ⟨_, g⟩ <;>
      rw [g]

/-- `asksNone` steps leanvim's handshake as the step it wraps does. -/
private theorem asksNone_handshake :
    ∀ s,
      ∀ ev ∈ App.Serve.cleanHandshake,
        (App.Serve.asksNone App.Serve.json.reader App.Serve.step s ev).1 =
          (App.Serve.step s ev).1 := by
  intro s ev mem
  have quiet := handshake_quiet s ev mem
  simp only [App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp only [App.Serve.asksNone, quiet.1, ↓reduceIte]

/-- `watchesNone` steps leanvim's handshake as the step it wraps does. -/
private theorem watchesNone_handshake :
    ∀ s,
      ∀ ev ∈ App.Serve.cleanHandshake,
        (App.Serve.watchesNone (D := Session.wire.D) App.Serve.json.result App.Serve.State.watching
              App.Serve.step s ev).1 =
          (App.Serve.step s ev).1 := by
  intro s ev mem
  have quiet := handshake_quiet s ev mem
  simp only [App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have same :
      ∀ id,
        App.Serve.State.watching
            (App.Serve.step s
                (.received
                  (.ok
                    (App.Serve.request (.integer 1) "initialize"
                      ({ capabilities? := none,
                         clientInfo := { name := "leanvim", version? := none },
                         protocolVersion := App.Serve.protocolVersion } :
                          App.Serve.Initialize).json)))).1
            id =
          App.Serve.State.watching s id :=
      fun id => by
      unfold App.Serve.State.watching
      rw [quiet.2]
    simp only [App.Serve.watchesNone, App.Serve.request?_initialize, same]
    split
    · rename_i both
      exfalso
      revert both
      cases App.Serve.State.watching s (.integer 1)
      · exact fun h => by cases h
      · exact fun h => by cases h
    · rfl
  · simp only [App.Serve.watchesNone, request?_notification]

/-- A line's responses, as effects, are no other effect. -/
private theorem responds_only {o : Option ExactJSON.Value} {e : App.Serve.Effect}
    (other : ∀ v, e ≠ .respond v) : o.toList.map App.Serve.Effect.respond ≠ [e] := by
  cases o with
  | none => simp
  | some v => simpa using (other v).symm

theorem one_request_rejects_asks_none :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.asksNone App.Serve.impl App.Serve.json.reader) App.Serve.remote
        Target.impl Display.status := by
  intro h
  -- once leanvim shook hands, its `sessions/list` would be refused, not performed
  obtain ⟨req, bytes, parsed⟩ :
    ∃ r b, App.Serve.Call.request? (.list { names? := none }) = .ok (r, b) := ⟨_, _, rfl⟩
  have reached :
    App.Serve.reach App.Serve.State.init (App.Serve.asksNone App.Serve.json.reader App.Serve.step)
        App.Serve.cleanHandshake =
      ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
    rw [reach_agree _ _ asksNone_handshake, App.Serve.reach_cleanHandshake]
  have asked := App.Serve.request?_request (.integer 2) "sessions/list" #[]
  have read :
    App.Serve.Method.reader.fromValue? (.table #[("sessions/list", .table #[])]) =
      .ok (.«sessions/list» none) :=
    App.Serve.Method.reader_json (.«sessions/list» none)
  obtain ⟨t, lin⟩ :=
    (App.Serve.ready_request
          ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
            App.Serve.StateRec)
          List.nodup_nil App.Serve.protocolVersion _ (.integer 2) _ _ (.list { names? := none }) req
          bytes rfl asked read rfl parsed).1
      rfl
  have k := h.2.2.2.2.2.2.2.2.2.2 App.Serve.cleanHandshake
  simp only [App.Serve.Machine.asksNone, App.Serve.impl] at k
  rw [reached, App.Serve.json_reader, App.Serve.json_request?] at k
  obtain ⟨ticket, k⟩ :=
    (k App.Serve.protocolVersion _ (.integer 2) _ _ (.list { names? := none }) req bytes rfl asked
          read rfl parsed).1
      rfl
  have some :
    App.Serve.tickets
        (App.Serve.step
            ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
              App.Serve.StateRec)
            (.received (.ok (App.Serve.request (.integer 2) "sessions/list" (.table #[]))))).2 ≠
      [] := by
    rw [lin]
    simp [App.Serve.tickets]
  simp only [App.Serve.asksNone, some, ↓reduceIte] at k
  exact responds_only (fun _ h => by cases h) k

theorem one_request_rejects_watches_none :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.watchesNone App.Serve.impl App.Serve.json.result) App.Serve.remote
        Target.impl Display.status := by
  intro h
  -- once leanvim shook hands, its watch of a session's history would be refused, never opened
  obtain ⟨req, bytes, parsed⟩ :
    ∃ r b, App.Serve.Call.request? (.history { name := "a" }) = .ok (r, b) := ⟨_, _, rfl⟩
  have reached :
    App.Serve.reach App.Serve.State.init
        (App.Serve.watchesNone (D := Session.wire.D) App.Serve.json.result App.Serve.State.watching
          App.Serve.step)
        App.Serve.cleanHandshake =
      ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
    rw [reach_agree _ _ watchesNone_handshake, App.Serve.reach_cleanHandshake]
  have asked := App.Serve.request?_request (.integer 2) "session/history" #[("name", .string "a")]
  have read :
    App.Serve.Method.reader.fromValue?
        (.table #[("session/history", .table #[("name", .string "a")])]) =
      .ok (.«session/history» "a") :=
    App.Serve.Method.reader_json (.«session/history» "a")
  have unopened :
    App.Serve.State.subscription
        ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
          App.Serve.StateRec) ≠
      some (.integer 2) := by
    simp [App.Serve.State.subscription]
  have unwatched :
    App.Serve.State.watching
        ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
          App.Serve.StateRec)
        (.integer 2) =
      none :=
    rfl
  have room :
    ∀ ids : List App.Serve.Id,
      ids.Nodup →
        (∀ i ∈ ids,
          (App.Serve.State.watching
              ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
                App.Serve.StateRec)
              i).isSome) →
        ids.length < App.Serve.maxWatches := by
    intro ids _ held
    cases ids with
    | nil => decide
    | cons i rest =>
      have := held i (List.mem_cons_self ..)
      simp [App.Serve.State.watching] at this
  obtain ⟨-, after⟩ :=
    (App.Serve.ready_request
          ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
            App.Serve.StateRec)
          List.nodup_nil App.Serve.protocolVersion _ (.integer 2) _ _ (.history { name := "a" }) req
          bytes rfl asked read rfl parsed).2
      rfl unopened unwatched room
  have k := h.2.2.2.2.2.2.2.2.2.2 App.Serve.cleanHandshake
  simp only [App.Serve.Machine.watchesNone, App.Serve.impl] at k
  rw [reached, App.Serve.json_reader, App.Serve.json_request?] at k
  have k1 :=
    ((k App.Serve.protocolVersion _ (.integer 2) _ _ (.history { name := "a" }) req bytes rfl asked
            read rfl parsed).2
        rfl unopened unwatched room).1
  simp only [App.Serve.watchesNone, asked] at k1
  split at k1
  · simp at k1
  · rename_i cond
    exact
      absurd
        (by
          simp only [Bool.and_eq_true]; exact ⟨rfl, after⟩)
        cond

theorem one_request_rejects_name_only :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.nameOnly App.Serve.remote) Target.impl Display.status := by
  intro h
  -- a host's live session `a` would be listed by its name alone, its state gone
  have rows := (h.2.2.2.2.2.1 "far" [] 0 [Display.Listing.Record.ofRow [("name", "a")]]).2.1
  have states := congrArg (List.map fun row => Display.Listing.Record.text? row "state") rows
  revert states
  decide +kernel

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

theorem serve_is_jsonrpc_rejects_defaulted :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.defaulted App.Serve.json) ExactJSON.Value.read
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a reader that fills in `readOnly` for an attach that leaves it out sees what the call lacks
  have part := h.1.view_part (App.Serve.Method.json (.«session/attach» none "x" none))
  have seen :
    (App.Serve.Method.defaulted App.Serve.Method.reader).view
        (App.Serve.Method.json (.«session/attach» none "x" none)) =
      App.Serve.Method.json (.«session/attach» none "x" (some false)) := by
    show
      (match
          App.Serve.Method.reader.fromValue?
            (App.Serve.Method.json (.«session/attach» none "x" none)) with
        | .ok (.«session/attach» command? name none) =>
          App.Serve.Method.json (.«session/attach» command? name (some false))
        | _ =>
          App.Serve.Method.reader.view (App.Serve.Method.json (.«session/attach» none "x" none))) =
        _
    rw [App.Serve.Method.reader_json]
  change
    ((App.Serve.Method.defaulted App.Serve.Method.reader).view
          (App.Serve.Method.json (.«session/attach» none "x" none))).Part
      _ at part
  rw [seen] at part
  simp only [App.Serve.Method.json, App.Serve.Attaching.json, App.Serve.optional] at part
  cases part with
  | table members =>
    cases members with
    | keep inner _ =>
      cases inner with
      | table fields =>
        have := fields.length_le
        simp at this
    | drop rest => cases rest

theorem serve_is_jsonrpc_rejects_blind_to_many :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.blindToMany App.Serve.json) ExactJSON.Value.read
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a reader that sees nothing of an object naming two calls loses each call it holds
  have kept :=
    h.1.view_max (.«session/kill» "x")
      (.table
        #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
          ("session/screen", App.Serve.Named.json ⟨"y"⟩)])
      (by
        show (App.Serve.Method.json _).Part _
        simp only [App.Serve.Method.json]
        exact .table (.keep (ExactJSON.Value.Part.refl _) (.drop .nil)))
  obtain ⟨e, refused⟩ :
    ∃ e,
      App.Serve.Method.reader.fromValue?
          (.table
            #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
              ("session/screen", App.Serve.Named.json ⟨"y"⟩)]) =
        .error e :=
    ⟨_, rfl⟩
  have blind :
    (App.Serve.Method.blindToMany App.Serve.Method.reader).view
        (.table
          #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
            ("session/screen", App.Serve.Named.json ⟨"y"⟩)]) =
      .table #[] := by
    show
      (match
          App.Serve.Method.reader.fromValue?
            (.table
              #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
                ("session/screen", App.Serve.Named.json ⟨"y"⟩)]),
          ExactJSON.Value.table
            #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
              ("session/screen", App.Serve.Named.json ⟨"y"⟩)] with
        | .error _, .table members =>
          if 2 ≤ members.size then (.table #[] : ExactJSON.Value)
          else
            App.Serve.Method.reader.view
              (.table
                #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
                  ("session/screen", App.Serve.Named.json ⟨"y"⟩)])
        | _, _ =>
          App.Serve.Method.reader.view
            (.table
              #[("session/kill", App.Serve.Named.json ⟨"x"⟩),
                ("session/screen", App.Serve.Named.json ⟨"y"⟩)])) =
        _
    rw [refused]
    rfl
  change
    (App.Serve.Method.json _).Part
      ((App.Serve.Method.blindToMany App.Serve.Method.reader).view _) at kept
  rw [blind] at kept
  simp only [App.Serve.Method.json] at kept
  cases kept with
  | table members =>
    have := members.length_le
    simp at this

theorem serve_is_jsonrpc_rejects_handshakeless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.handshakeless App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  intro h
  -- a connection that starts ready, as if leanvim had shaken hands, starts past its handshake
  have heard := h.2.2.2.2.1 [] .writable
  unfold App.Serve.Negotiated at heard
  have first := heard.1
  simp only [App.Serve.Machine.handshakeless, App.Serve.impl] at first
  change
    App.Serve.State.phase
        (App.Serve.reach App.Serve.State.init App.Serve.step App.Serve.cleanHandshake) =
      _ at first
  rw [App.Serve.reach_cleanHandshake] at first
  simp [App.Serve.State.phase] at first

theorem serve_is_jsonrpc_rejects_self_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.selfReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a fresh connection would be ready on its own welcome, before the client's `initialized`
  have heard :=
    h.2.2.2.2.1 []
      (.received
        (.ok
          (App.Serve.request (.integer 1) "initialize"
            ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
               protocolVersion := App.Serve.protocolVersion } :
                App.Serve.Initialize).json)))
  unfold App.Serve.Negotiated at heard
  have ready := heard.2.2.1 App.Serve.protocolVersion
  simp only [App.Serve.Machine.selfReady, App.Serve.impl, App.Serve.reach, List.foldl_nil,
    App.Serve.selfReady, step_leanvim, App.Serve.State.phase] at ready
  have done := App.Serve.reach_cleanHandshake
  simp only [App.Serve.reach, App.Serve.cleanHandshake, List.foldl_cons, List.foldl_nil,
    step_leanvim] at done
  rw [done] at ready
  simp [App.Serve.State.init] at ready

theorem serve_is_jsonrpc_rejects_any_version :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.anyVersion App.Serve.impl App.Serve.json.reader
          Terminal.Mediation.versionNumber App.cli.build)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a fresh connection would welcome a client in a version `serve` does not speak
  have heard :=
    h.2.2.2.2.1 []
      (.received
        (.ok
          (App.Serve.request (.integer 1) "initialize"
            ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
               protocolVersion := "2" } :
                App.Serve.Initialize).json)))
  unfold App.Serve.Negotiated at heard
  have spoken :=
    (heard.2.2.2.1 (.integer 1) "2" Terminal.Mediation.versionNumber App.cli.build
        (by
          simp only [App.Serve.Machine.anyVersion, App.Serve.impl, App.Serve.reach, List.foldl_nil,
            App.Serve.anyVersion, App.Serve.request?_initialize, App.Serve.json_reader,
            App.Serve.read_initialize, App.Serve.init_phase]
          simp [App.Serve.versions, App.Serve.protocolVersion])).1
  simp [App.Serve.versions, App.Serve.protocolVersion] at spoken

theorem serve_is_jsonrpc_rejects_own_version :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.ownVersion App.Serve.impl App.Serve.json.reader)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a fresh connection would welcome a client asking for version 2 in version 1
  have heard :=
    h.2.2.2.2.1 []
      (.received
        (.ok
          (App.Serve.request (.integer 1) "initialize"
            ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
               protocolVersion := "2" } :
                App.Serve.Initialize).json)))
  unfold App.Serve.Negotiated at heard
  obtain ⟨_, _, _, _, said, asked, read⟩ :=
    (heard.2.2.2.1 (.integer 1) App.Serve.protocolVersion Terminal.Mediation.versionNumber
        Session.Build.number
        (by
          simp only [App.Serve.Machine.ownVersion, App.Serve.impl, App.Serve.reach, List.foldl_nil,
            App.Serve.ownVersion, App.Serve.request?_initialize, App.Serve.json_reader,
            App.Serve.read_initialize, App.Serve.init_phase]
          simp only [App.Serve.versions, App.Serve.protocolVersion, List.mem_singleton]
          simp only [show ¬("2" = "1") from by decide, ↓reduceIte]
          rw [App.Serve.step_initialize _ _ _ App.Serve.init_phase (List.mem_singleton.mpr rfl)
              App.Serve.clientName_leanvim]
          simp)).2
  cases said
  rw [App.Serve.request?_initialize] at asked
  cases asked
  rw [App.Serve.json_reader, App.Serve.read_initialize] at read
  simp [App.Serve.protocolVersion] at read

theorem serve_is_jsonrpc_rejects_misasked :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.misasked App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a writable attach's size would await its daemon under the attach's id, so nothing would
  -- answer its request
  have heard :=
    h.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) []])
      (App.Serve.sizing (.integer 3) (.integer 2) 1 1)
  simp only [App.Serve.Machine.misasked, App.Serve.impl] at heard
  rw [App.Serve.reach_states (f := App.Serve.misasked App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) _,
    App.Serve.reach_stream] at heard
  unfold App.Serve.Negotiated at heard
  obtain ⟨e, mem, answers⟩ :=
    heard.2.2.2.2.1 _ (.integer 3) "session/resize" _ rfl
      (App.Serve.sizing_line (.integer 3) (.integer 2) 1 1).1
  have fenced :=
    ((App.Serve.controls_reach_spec
              ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim",
                 watches := [(.integer 2, .stream false {} [] (.near {}))] } :
                App.Serve.StateRec)
              App.Serve.protocolVersion rfl (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
              ⟨"", none⟩ ⟨none, "", none⟩).2.1
          (by
            unfold App.Serve.Sizable; decide)).1
      (.stream false {} [] (.near {})) {} rfl rfl rfl
  have sent := (fenced.1 (List.cons_ne_nil _ _) (by decide)).1
  simp only [App.Serve.misasked, sent, List.map_cons, List.map_nil, List.mem_singleton] at mem
  subst mem
  simp [App.Serve.Effect.Answers] at answers

theorem serve_is_jsonrpc_rejects_types_always :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.typesAlways App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  intro h
  -- a read-only attach's keys would reach its session
  have heard :=
    h.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.readOnlyAttachLine, .read (.integer 2) []])
      (App.Serve.typing (.integer 3) (.integer 2) "")
  simp only [App.Serve.Machine.typesAlways, App.Serve.impl] at heard
  rw [App.Serve.reach_states (f := App.Serve.typesAlways App.Serve.step) (g := App.Serve.step) _
      (App.Serve.typesAlways_state App.Serve.step) _,
    App.Serve.reach_readOnlyStream] at heard
  unfold App.Serve.Negotiated at heard
  have asked := (App.Serve.typing_line (.integer 3) (.integer 2) "").1
  have typed :
    .relay (.integer 2) none [.input []] ∈
      (App.Serve.typesAlways App.Serve.step
          ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim",
             watches := [(.integer 2, .stream true {} [] (.near {}))] } :
            App.Serve.StateRec)
          (App.Serve.typing (.integer 3) (.integer 2) "")).2 := by
    simp only [App.Serve.typing, App.Serve.typesAlways, asked]
    exact List.mem_cons_self ..
  rcases heard.2.2.2.2.2.2.1 _ typed (.integer 2) none [.input []] (.inl rfl) with ⟨_, _, _, held⟩ |
    ⟨_, _, _, _, _, held⟩
  · have read := congrArg (fun w => w.bind App.Serve.Watch.converses) held
    change some true = some false at read
    cases read
  · have read := congrArg (fun w => w.bind App.Serve.Watch.converses) held
    change some true = some false at read
    cases read

/-- `nullId` of any method but `initialized` steps leanvim's handshake as the step it wraps does. -/
private theorem nullId_handshake (method : String) (other : "initialized" ≠ method) :
    ∀ s,
      ∀ ev ∈ App.Serve.cleanHandshake,
        (App.Serve.nullId method App.Serve.step s ev).1 = (App.Serve.step s ev).1 := by
  intro s ev mem
  simp only [App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [App.Serve.nullId, App.Serve.request?_initialize]
  · simp only [App.Serve.nullId, request?_notification, other]
    rfl

theorem serve_is_jsonrpc_rejects_null_subscribe :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.nullId App.Serve.impl "sessions/subscribe")
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a `sessions/subscribe` notification, which has no id, would subscribe under id null
  have heard :=
    h.2.2.2.2.1 App.Serve.cleanHandshake
      (.received (.ok (App.Serve.notification "sessions/subscribe" (.table #[]))))
  simp only [App.Serve.Machine.nullId, App.Serve.impl] at heard
  rw [reach_agree _ _ (nullId_handshake "sessions/subscribe" (by decide)),
    App.Serve.reach_cleanHandshake] at heard
  unfold App.Serve.Negotiated at heard
  have opened := heard.2.2.2.2.2.2.2.1 .null
  simp only [App.Serve.nullId, request?_notification, ↓reduceIte] at opened
  rcases opened (App.Serve.subscribe_opens _ .null App.Serve.protocolVersion rfl) with held |
    ⟨v, _, _, _, same, asked⟩
  · simp [App.Serve.State.subscription] at held
  · simp only [App.Serve.Event.received.injEq, Except.ok.injEq] at same
    subst same
    rw [request?_notification] at asked
    simp at asked

/-- `listOnce` steps leanvim's handshake as the step it wraps does. -/
private theorem listOnce_handshake :
    ∀ s,
      ∀ ev ∈ App.Serve.cleanHandshake,
        (App.Serve.listOnce App.Serve.step s ev).1 = (App.Serve.step s ev).1 := by
  intro s ev mem
  simp only [App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [App.Serve.listOnce, App.Serve.request?_initialize]
    rfl
  · simp only [App.Serve.listOnce, request?_notification]

theorem serve_is_jsonrpc_rejects_list_once :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.listOnce App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- a ready connection's `sessions/subscribe` would list the sessions once and open nothing
  have heard := h.2.2.2.2.1 App.Serve.cleanHandshake App.Serve.subscribeLine
  simp only [App.Serve.Machine.listOnce, App.Serve.impl] at heard
  rw [reach_agree _ _ listOnce_handshake, App.Serve.reach_cleanHandshake] at heard
  unfold App.Serve.Negotiated at heard
  have opens := heard.2.2.2.2.2.2.2.2.1 (.integer 2) App.Serve.protocolVersion rfl rfl
  simp only [App.Serve.subscribeLine, App.Serve.listOnce, App.Serve.request?_request] at opens
  rcases App.Serve.opens_subscription _ _ _ opens with held | ⟨v, _, _, _, same, asked⟩
  · simp [App.Serve.State.subscription] at held
  · simp only [App.Serve.Event.received.injEq, Except.ok.injEq] at same
    subst same
    rw [App.Serve.request?_request] at asked
    simp at asked

/-- `unclosed` steps leanvim's handshake, its subscription and the listing that opens it as the step
it wraps does. -/
private theorem unclosed_opened (done : ExactJSON.Value) :
    ∀ s,
      ∀ ev ∈ App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []],
        (App.Serve.unclosed (D := Session.wire.D) App.Serve.State.subscription
              App.Serve.State.watching done App.Serve.step s ev).1 =
          (App.Serve.step s ev).1 := by
  intro s ev mem
  simp only [App.Serve.cleanHandshake, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · simp only [App.Serve.unclosed, App.Serve.request?_initialize]
    rfl
  · simp only [App.Serve.unclosed, request?_notification]
  · simp only [App.Serve.subscribeLine, App.Serve.unclosed, App.Serve.request?_request]
    rfl
  · rfl

theorem serve_is_jsonrpc_rejects_unclosed :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.unclosed App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- `sessions/unsubscribe` of the subscription to the sessions would be answered, it left open
  have heard :=
    h.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []])
      (.received
        (.ok
          (App.Serve.request (.integer 3) "sessions/unsubscribe"
            (App.Serve.Subscription.json ⟨.integer 2⟩))))
  simp only [App.Serve.Machine.unclosed, App.Serve.impl] at heard
  rw [reach_agree _ _ (unclosed_opened _), App.Serve.reach_opened] at heard
  unfold App.Serve.Negotiated at heard
  have closes :=
    heard.2.2.2.2.2.2.2.2.2.1 (.integer 2) (.integer 3) App.Serve.protocolVersion rfl rfl rfl
  simp only [App.Serve.unclosed] at closes
  change some (ExactJSON.RPC.RequestId.integer 2) = none at closes
  cases closes

theorem serve_is_jsonrpc_rejects_null_watch :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.nullId App.Serve.impl "session/history") Terminal.Mediation.versionNumber
        App.cli := by
  intro h
  -- a `session/history` notification, which has no id, would open a watch under id null
  have heard :=
    h.2.2.2.2.1 App.Serve.cleanHandshake
      (.received (.ok (App.Serve.notification "session/history" (.table #[("name", .string "a")]))))
  simp only [App.Serve.Machine.nullId, App.Serve.impl] at heard
  rw [reach_agree _ _ (nullId_handshake "session/history" (by decide)),
    App.Serve.reach_cleanHandshake] at heard
  unfold App.Serve.Negotiated at heard
  have read :
    App.Serve.Method.reader.fromValue?
        (.table #[("session/history", .table #[("name", .string "a")])]) =
      .ok (.«session/history» "a") :=
    App.Serve.Method.reader_json (.«session/history» "a")
  have opened := heard.2.2.2.2.2.2.2.2.2.2.1 .null
  simp only [App.Serve.nullId, request?_notification, ↓reduceIte] at opened
  rw [App.Serve.stream_line _ _ _ _ _ _ (App.Serve.request?_request _ _ _) read rfl
      App.Serve.protocolVersion rfl (by rfl)] at opened
  rcases opened rfl with held | ⟨v, _, _, _, same, asked⟩
  · exact absurd held (by decide)
  · simp only [App.Serve.Event.received.injEq, Except.ok.injEq] at same
    subst same
    simp [request?_notification] at asked

/-- `kept` steps leanvim's handshake and its attach as the step it wraps does. -/
private theorem kept_attach (done : ExactJSON.Value) :
    ∀ s,
      ∀ ev ∈ App.Serve.cleanHandshake ++ [App.Serve.attachLine],
        (App.Serve.kept (D := Session.wire.D) App.Serve.State.subscription App.Serve.State.watching
              done App.Serve.step s ev).1 =
          (App.Serve.step s ev).1 := by
  intro s ev mem
  simp only [App.Serve.cleanHandshake, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · simp only [App.Serve.kept, App.Serve.request?_initialize]
    rfl
  · simp only [App.Serve.kept, request?_notification]
  · simp only [App.Serve.attachLine, App.Serve.kept, App.Serve.request?_request]
    rfl

theorem serve_is_jsonrpc_rejects_kept :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.kept App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- `sessions/unsubscribe` of an attach would be answered with the attach left open
  have heard :=
    h.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine])
      (.received
        (.ok
          (App.Serve.request (.integer 3) "sessions/unsubscribe"
            (App.Serve.Subscription.json ⟨.integer 2⟩))))
  simp only [App.Serve.Machine.kept, App.Serve.impl] at heard
  rw [reach_agree _ _ (kept_attach _), App.Serve.reach_attach] at heard
  unfold App.Serve.Negotiated at heard
  have closes :=
    heard.2.2.2.2.2.2.2.2.2.2.2 (.integer 2) (.integer 3) App.Serve.protocolVersion rfl rfl rfl
  simp only [App.Serve.kept] at closes
  have still := congrArg Option.isNone closes
  change false = true at still
  cases still

theorem serve_is_jsonrpc_rejects_off_build :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.impl
        Terminal.Mediation.versionNumber (App.Cli.offBuild App.cli) := by
  intro h
  -- the welcome names the build the binary was built at, not the command line's other one
  have k :=
    h.2.2.2.2.2.1 [] (.integer 1)
      { capabilities? := none, clientInfo := { name := "leanvim", version? := none },
        protocolVersion := App.Serve.protocolVersion }
      App.Serve.init_phase (List.mem_singleton.mpr rfl) App.Serve.clientName_leanvim
  simp only [App.Serve.impl, App.Serve.reach, List.foldl_nil] at k
  rw [App.Serve.step_initialize _ _ _ App.Serve.init_phase (List.mem_singleton.mpr rfl)
      App.Serve.clientName_leanvim] at k
  simp [App.Cli.offBuild, App.cli_build, App.Serve.welcome, App.Serve.Welcome.json,
    App.Serve.Welcome.of, App.Serve.Server.json, ExactJSON.RPC.response] at k
  omega

theorem serve_is_jsonrpc_rejects_never_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.neverReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- once leanvim's `initialize` negotiated a version, its `initialized` would leave it unready
  have init :
    App.Serve.reach App.Serve.State.init (App.Serve.neverReady App.Serve.State.phase App.Serve.step)
        [.received
            (.ok
              (App.Serve.request (.integer 1) "initialize"
                ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                   protocolVersion := App.Serve.protocolVersion } :
                    App.Serve.Initialize).json))] =
      ({ stage := .negotiated App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
    simp only [App.Serve.reach, List.foldl_cons, List.foldl_nil, App.Serve.neverReady,
      App.Serve.init_phase]
    rw [step_leanvim]
  have k :=
    h.2.2.2.2.2.2.1
      [.received
          (.ok
            (App.Serve.request (.integer 1) "initialize"
              ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                 protocolVersion := App.Serve.protocolVersion } :
                  App.Serve.Initialize).json))]
  simp only [App.Serve.Machine.neverReady, App.Serve.impl] at k
  rw [init, App.Serve.json_reader] at k
  have line :=
    App.Serve.handshake_line
      ({ stage := .negotiated App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec)
      (App.Serve.notification "initialized" (.table #[])) none "initialized" (.table #[])
      .initialized (request?_notification "initialized" #[])
      (App.Serve.Method.reader_json .initialized) rfl
  have k1 :=
    k App.Serve.protocolVersion (App.Serve.notification "initialized" (.table #[])) (.table #[]) rfl
      (request?_notification "initialized" #[]) (App.Serve.Method.reader_json .initialized)
  simp only [App.Serve.neverReady, line, App.Serve.greet, App.Serve.State.phase] at k1
  simp at k1

theorem serve_is_jsonrpc_rejects_unanswered :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.unanswered App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  -- once leanvim shook hands, the reply of its subscription's request would answer nothing
  have reached :
    App.Serve.reach App.Serve.State.init (App.Serve.unanswered App.Serve.step)
        App.Serve.cleanHandshake =
      ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
    rw [reach_agree _ _ fun s ev mem => ?_, App.Serve.reach_cleanHandshake]
    simp only [App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  have k := h.2.2.2.2.2.2.2 App.Serve.cleanHandshake
  simp only [App.Serve.Machine.unanswered, App.Serve.impl] at k
  rw [reached] at k
  have k1 := k App.Serve.protocolVersion (.integer 2) .done {} rfl
  simp [App.Serve.unanswered] at k1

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
  have := ((held App.Serve.protocolVersion rfl).2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).1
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
    ((held App.Serve.protocolVersion rfl).2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2 []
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
    App.Serve.attach_stream_rejects_early _ _ (.integer 2)
      { fenced := [{ asker := .integer 3, keys := false }] } (by simp [App.Serve.State.watching])
      (by simp) ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .done {})

theorem subscriptions_exact_rejects_drops_confirmed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.dropsConfirmed App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  -- keys whose daemon told a byte of keys dropped before the `done` that confirms them are answered
  -- `done`
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.attachLine, .read (.integer 2) [],
          App.Serve.typing (.integer 3) (.integer 2) (App.Serve.Base64.encode [97])])
  simp only [App.Serve.Machine.dropsConfirmed, App.Serve.impl] at held
  rw [App.Serve.reach_states (f :=
      App.Serve.dropsConfirmed (D := wire.D) App.Serve.State.watching
        (App.Serve.json.result .done {}) App.Serve.step)
      (g := App.Serve.step) _ (App.Serve.dropsConfirmed_state _ _ App.Serve.step) _,
    App.Serve.reach_nearTyped] at held
  exact
    App.Serve.attach_stream_rejects_drops_confirmed _ App.Serve.protocolVersion (.integer 2)
      (.integer 3) rfl (by simp [App.Serve.State.watching])
      ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} []
        (Wire.encode (.dropped 1) ++ Wire.encode .done) [] .done {})

theorem subscriptions_exact_rejects_keyless_dropped :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keylessDropped App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  -- a size whose daemon told a byte of keys dropped before the `done` that confirms it is answered
  -- that its daemon dropped keys
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.attachLine, .read (.integer 2) [],
          App.Serve.sizing (.integer 3) (.integer 2) 1 1])
  simp only [App.Serve.Machine.keylessDropped, App.Serve.impl] at held
  rw [App.Serve.reach_states (f :=
      App.Serve.keylessDropped (D := wire.D) App.Serve.State.watching App.Serve.step) (g :=
      App.Serve.step) _ (App.Serve.keylessDropped_state _ App.Serve.step) _,
    App.Serve.reach_nearSized] at held
  exact
    App.Serve.attach_stream_rejects_keyless_dropped _ App.Serve.protocolVersion (.integer 2)
      (.integer 3) rfl (by simp [App.Serve.State.watching])
      ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} []
        (Wire.encode (.dropped 1) ++ Wire.encode .done) [] .done {})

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

theorem subscriptions_exact_rejects_bottomless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bottomless App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_bottomless (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.1

theorem subscriptions_exact_rejects_newlined :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.newlined App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Line.rejects_newlined (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.2.1

theorem subscriptions_exact_rejects_trailing_pens :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.trailingPens App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Line.rejects_trailingPens (h.1 (Vt.Vt.init 1 1) #[{}] (.init 1 1)).2.2.2.1

theorem subscriptions_exact_rejects_empty_run :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptyRun App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Line.rejects_emptyRun (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.2.2.2.1.1

theorem subscriptions_exact_rejects_unmerged :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmerged App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact
    App.Serve.Line.rejects_unmerged
      (h.1 (Vt.Vt.init 1 1) #[{ base := 'a' }, { base := 'a' }] (.init 1 1)).2.2.2.2.1.2

theorem subscriptions_exact_rejects_one_based :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.oneBased App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_oneBased _ (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.2.2.2.2.1

theorem subscriptions_exact_rejects_untitled :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitled App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact
    App.Serve.Screen.rejects_untitled
      (h.1 ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) #[]
          (.feed (.init 1 1) _)).2.2.2.2.2.2

theorem subscriptions_exact_rejects_transposed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.transposed App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_transposed h.2.1

theorem subscriptions_exact_rejects_penless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.penless App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_penless h.2.1

theorem subscriptions_exact_rejects_empty_span :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptySpan App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_emptySpan h.2.1

theorem subscriptions_exact_rejects_cell_runs :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cellRuns App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_cellRuns h.2.1

theorem subscriptions_exact_rejects_held_size :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.heldSize App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_heldSize h.2.1

theorem subscriptions_exact_rejects_cursor_room :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cursorRoom App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_cursorRoom h.2.1

theorem subscriptions_exact_rejects_clears_below :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.clearsBelow App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_clearsBelow h.2.1

theorem subscriptions_exact_rejects_shifted_bits :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.shiftedBits App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_shiftedBits h.2.1

theorem subscriptions_exact_rejects_bare_blanks :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bareBlanks App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Table.rejects_bareBlanks h.2.1

theorem subscriptions_exact_rejects_added_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.addedTwice App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_addedTwice (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_never_removes :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.neverRemoves App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_neverRemoves (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_removed_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.removedTwice App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_removedTwice (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_always_cursor :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysCursor App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_alwaysCursor (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_always_title :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysTitle App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Screen.rejects_alwaysTitle (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_zero_based :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.zeroBased App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.table_follows_rejects_zeroBased _ (App.Serve.SubscriptionsExact.follows_ready h)

theorem subscriptions_exact_rejects_untitled_frames :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitledFrames App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.table_follows_rejects_untitled _ (App.Serve.SubscriptionsExact.follows_ready h)

theorem subscriptions_exact_rejects_rows_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.rowsTwice App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.table_follows_rejects_rowsTwice _ (App.Serve.SubscriptionsExact.follows_ready h)

theorem subscriptions_exact_rejects_unsplit :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.unsplit App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Remote.relays_rejects_unsplit h.2.2.2.1

theorem subscriptions_exact_rejects_endless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.endless App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Remote.relays_rejects_endless h.2.2.2.1

theorem subscriptions_exact_rejects_unnamed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.unnamed App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Remote.relays_rejects_unnamed h.2.2.2.1

theorem subscriptions_exact_rejects_text_keys :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.textKeys App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Remote.relays_rejects_textKeys h.2.2.2.1

theorem subscriptions_exact_rejects_uncounted_log :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.uncountedLog App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.Log.rejects_uncounted (h.2.2.2.2.2 (α := Unit) 0 [()]).2.1

theorem subscriptions_exact_rejects_history_shown :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.historyShown App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_historyShown h

theorem subscriptions_exact_rejects_history_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_history h

theorem subscriptions_exact_rejects_kept_history_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .look .history App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_look_history h

theorem subscriptions_exact_rejects_drops_unsent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.dropsUnsent App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_dropsUnsent h

theorem subscriptions_exact_rejects_kept_history_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .history App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_history h

theorem subscriptions_exact_rejects_unopened_update :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unopenedUpdate App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unopenedUpdate h

theorem subscriptions_exact_rejects_kept_unopened_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .attaching App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_attaching h

theorem subscriptions_exact_rejects_framing_ignored :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.framingIgnored App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_framingIgnored h

theorem subscriptions_exact_rejects_silent_reads :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.silentReads App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_silentReads h

theorem subscriptions_exact_rejects_kept_stream_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .read .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_read_stream h

theorem subscriptions_exact_rejects_notifies_first :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.notifiesFirst App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_notifiesFirst h

theorem subscriptions_exact_rejects_lossy :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lossy App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lossy h

theorem subscriptions_exact_rejects_empty_output :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.emptyOutput App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_emptyOutput h

theorem subscriptions_exact_rejects_holds_updates :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.holdsUpdates App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_holdsUpdates h

theorem subscriptions_exact_rejects_kept_stream_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_stream h

theorem subscriptions_exact_rejects_kept_stream_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_stream h

theorem subscriptions_exact_rejects_screen_unshown :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.screenUnshown App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_screenUnshown h

theorem subscriptions_exact_rejects_kept_asked_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .look .asked App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_look_asked h

theorem subscriptions_exact_rejects_screen_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_screen h

theorem subscriptions_exact_rejects_screen_flushed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookFlushes .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookFlushes_screen h

theorem subscriptions_exact_rejects_chatty_screen :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.chattyScreen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_chattyScreen h

theorem subscriptions_exact_rejects_kept_screen_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .screen App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_screen h

theorem subscriptions_exact_rejects_tells_once :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.tellsOnce App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_tellsOnce h

theorem subscriptions_exact_rejects_retells :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.retells App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_retells h

theorem subscriptions_exact_rejects_forgets_latest :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.forgetsLatest App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_forgetsLatest h

theorem subscriptions_exact_rejects_opening_notifies :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.openingNotifies App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_openingNotifies h

theorem subscriptions_exact_rejects_opens_once :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.opensOnce App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_opensOnce h

theorem subscriptions_exact_rejects_opened_empty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.openedEmpty App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_openedEmpty h

theorem subscriptions_exact_rejects_closes_when_empty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.closesWhenEmpty App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_closesWhenEmpty h

theorem subscriptions_exact_rejects_sampled_told :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.sampledTold App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_sampledTold h

theorem subscriptions_exact_rejects_first_listing_only :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.firstListingOnly App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_firstListingOnly h

theorem subscriptions_exact_rejects_table_as_attach :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.tableAsAttach App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_tableAsAttach h

theorem subscriptions_exact_rejects_tabling_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_tabling h

theorem subscriptions_exact_rejects_tabling_flushed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookFlushes .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookFlushes_tabling h

theorem subscriptions_exact_rejects_tabling_read_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .read .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_read_tabling h

theorem subscriptions_exact_rejects_kept_tabling_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .read .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_read_tabling h

theorem subscriptions_exact_rejects_parted_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.partedLook App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_partedLook h

theorem subscriptions_exact_rejects_tabling_parting_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .parting .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_parting_tabling h

theorem subscriptions_exact_rejects_kept_tabling_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .parting .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_parting_tabling h

theorem subscriptions_exact_rejects_muted_tabling_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .ending .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_tabling h

theorem subscriptions_exact_rejects_kept_tabling_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_tabling h

theorem subscriptions_exact_rejects_table_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_table h

theorem subscriptions_exact_rejects_kept_table_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .look .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_look_table h

theorem subscriptions_exact_rejects_break_unsettled :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.breakUnsettled App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_breakUnsettled h

theorem subscriptions_exact_rejects_table_framing_ignored :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.tableFramingIgnored App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_tableFramingIgnored h

theorem subscriptions_exact_rejects_muted_table_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .read .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_read_table h

theorem subscriptions_exact_rejects_kept_table_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .read .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_read_table h

theorem subscriptions_exact_rejects_muted_table_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .parting .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_parting_table h

theorem subscriptions_exact_rejects_kept_table_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .parting .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_parting_table h

theorem subscriptions_exact_rejects_parted_to_told :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.partedToTold App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_partedToTold h

theorem subscriptions_exact_rejects_muted_table_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .flush .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_flush_table h

theorem subscriptions_exact_rejects_kept_table_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_table h

theorem subscriptions_exact_rejects_muted_table_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .ending .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_table h

theorem subscriptions_exact_rejects_kept_table_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_table h

theorem subscriptions_exact_rejects_kept_table_input :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .input .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_input_table h

theorem subscriptions_exact_rejects_muted_stream_input :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .input .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_input_stream h

theorem subscriptions_exact_rejects_muted_unopened_input :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .input .attaching App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_input_attaching h

theorem subscriptions_exact_rejects_kept_table_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .resize .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_resize_table h

theorem subscriptions_exact_rejects_muted_table_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_table h

theorem subscriptions_exact_rejects_kept_stream_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .resize .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_resize_stream h

theorem subscriptions_exact_rejects_muted_stream_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_stream h

theorem subscriptions_exact_rejects_stream_resize_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .resize .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_resize_stream h

theorem subscriptions_exact_rejects_muted_unopened_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .attaching App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_attaching h

theorem subscriptions_exact_rejects_muted_tabling_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_tabling h

theorem subscriptions_exact_rejects_muted_stream_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .parting .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_parting_stream h

theorem subscriptions_exact_rejects_parted_ends :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.partedEnds App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_partedEnds h

theorem subscriptions_exact_rejects_kept_stream_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .parting .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_parting_stream h

theorem subscriptions_exact_rejects_kept_stream_reply :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .reply .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_reply_stream h

theorem subscriptions_exact_rejects_stream_reply_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .reply .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_reply_stream h

theorem subscriptions_exact_rejects_hostless_table :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.hostless .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_hostless_table h

theorem subscriptions_exact_rejects_hostless_attach :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.hostless .attach App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_hostless_attach h

theorem subscriptions_exact_rejects_writable_table :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.startsWritable .table App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_writableTable h.2.2.2.2.1

theorem subscriptions_exact_rejects_writable_state :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.startsWritable .state App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_writableState h.2.2.2.2.1

theorem subscriptions_exact_rejects_counts_frames :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.countsFrames App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_countsFrames h.2.2.2.2.1

theorem subscriptions_exact_rejects_ended_always :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.endedAlways App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_endedAlways h.2.2.2.2.1

theorem subscriptions_exact_rejects_ended_read_only :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.endedReadOnly App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_endedReadOnly h.2.2.2.2.1

theorem subscriptions_exact_rejects_crossed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.crossed App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_crossed h.2.2.2.2.1

theorem subscriptions_exact_rejects_square :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.square App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_square h.2.2.2.2.1

theorem subscriptions_exact_rejects_blind_to_many :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.blindToMany App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_blindToMany h.2.2.2.2.1

theorem subscriptions_exact_rejects_restarts :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.restarts App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_restarts h.2.2.2.2.1

theorem subscriptions_exact_rejects_unclosing :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.unclosing App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_unclosing h.2.2.2.2.1

theorem subscriptions_exact_rejects_kept_peer_answer :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.keepsOn .answer App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_keptAnswer h.2.2.2.2.1

theorem subscriptions_exact_rejects_kept_peer_refusal :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.keepsOn .refusal App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_keptRefusal h.2.2.2.2.1

theorem subscriptions_exact_rejects_dataless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.dataless App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_dataless h.2.2.2.2.1

theorem subscriptions_exact_rejects_ignores_invalid :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.ignoresInvalid App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_ignoresInvalid h.2.2.2.2.1

theorem subscriptions_exact_rejects_null_id :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.nullId App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_nullId h.2.2.2.2.1

theorem subscriptions_exact_rejects_null_refusal :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.nullRefusal App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_nullRefusal h.2.2.2.2.1

theorem subscriptions_exact_rejects_takes_refusals :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.takesRefusals App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_takesRefusals h.2.2.2.2.1

theorem subscriptions_exact_rejects_eager_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.eagerOn .resize App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_eagerResize h.2.2.2.2.1

theorem subscriptions_exact_rejects_sizes_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.sizesTwice App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_sizesTwice h.2.2.2.2.1

theorem subscriptions_exact_rejects_passes_through :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.passesThrough App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_passesThrough h.2.2.2.2.1

theorem subscriptions_exact_rejects_whole_params :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.wholeParams App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_wholeParams h.2.2.2.2.1

theorem subscriptions_exact_rejects_kept_peer_update :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (App.Serve.Table.Peer.Machine.keepsOn .update App.Serve.peer) := by
  intro h
  exact App.Serve.Table.Peer.rejects_keptUpdate h.2.2.2.2.1

theorem subscriptions_exact_rejects_detach_kept :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.detachKept App.Serve.impl App.Serve.json.reader)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_detachKept h

theorem subscriptions_exact_rejects_unopened :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unopened App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unopened h

theorem subscriptions_exact_rejects_toldless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.toldless App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_toldless h

theorem subscriptions_exact_rejects_latestless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.latestless App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_latestless h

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
    ⟨(Session.infoFields_wire s).1, Handoff.save_headed s⟩, Handoff.load_unknown,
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
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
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
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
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
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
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
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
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
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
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
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init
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
            (fun (_ : State) => ([] : List (String × String))) Handoff.save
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
          Session.FormatsRoundTrip Session.wire State.boot
            (fun (bytes : List UInt8) =>
              Handoff.load
                (Handoff.header Handoff.version ++
                  bytes.drop (Handoff.header Handoff.version).length))
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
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
  rw [dropped, whole,
    Handoff.reach_load_encode (o := .boot (Vt.Vt.init 1 1) [] []) (pre := []) (s := s)
      (fun _ _ _ e => by cases e; exact .init 1 1) rfl rfl init_quiet Handoff.someWorld] at refused
  cases refused

theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_unversioned_parts

private theorem formats_round_trip_rejects_refusal_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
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
            Session.infoFields Handoff.save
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
            Session.infoFields Handoff.save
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
            Session.infoFields Handoff.save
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

private theorem formats_round_trip_rejects_level_only_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.levelOnly Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a reader that keeps only the protocol level would lose a daemon's pid
  have k := ((h some (fun _ => rfl)).2.2.2.1 [("pid", "1")]).2.2 "pid" (by decide) (by decide)
  revert k
  decide

theorem formats_round_trip_rejects_level_only :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.levelOnly Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave :=
  formats_round_trip_rejects_level_only_parts

private theorem formats_round_trip_rejects_stale_header_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields
            (fun s w =>
              (Handoff.save s w).map fun bytes =>
                Handoff.header 3 ++ bytes.drop (Handoff.header 3).length)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable afterSave := by
  intro h
  -- a handoff of a daemon just booted, headed as format 3
  have k :=
    ((h some (fun _ => rfl)).2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
        (State.boot (Vt.Vt.init 1 1) [] []) rfl).2 Handoff.someWorld
  have saved :
      Handoff.save (State.boot (Vt.Vt.init 1 1) [] []) Handoff.someWorld =
        some (Handoff.encode (State.boot (Vt.Vt.init 1 1) [] []) Handoff.someWorld) := by
    have q : (Vt.Vt.init 1 1).quiet = true := rfl
    simp [Handoff.save, State.boot, Handoff.someWorld, q]
  dsimp only at k
  rw [saved] at k
  simp [Handoff.headed, Handoff.header, Handoff.version, Handoff.magic] at k

theorem formats_round_trip_rejects_stale_header :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.staleHeader Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave :=
  formats_round_trip_rejects_stale_header_parts

private theorem formats_round_trip_rejects_falls_back_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
            (Checkpoint.Store.fallsBack Session.store ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", []⟩)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- no bytes, which no checkpoint is, would load as a screen caught in an escape
  have refused : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have loaded :
      (Checkpoint.Store.fallsBack Session.store ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", []⟩).load
          ByteArray.empty =
        some ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", []⟩ := by
    simp [Checkpoint.Store.fallsBack, Session.store, refused]
  have door := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.1 _ _ loaded).1
  have esc : (Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B]).pstate = .esc := by decide +kernel
  unfold Vt.Vt.Decodable Vt.Vt.ofDecoded at door
  split at door
  · have := congrArg (fun v : Vt.Vt => v.pstate) (Option.some.inj door)
    simp only [esc] at this
    cases this
  · cases door

theorem formats_round_trip_rejects_falls_back :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.fallsBack Session.store ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", []⟩)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_falls_back_parts

private theorem formats_round_trip_rejects_unreaped_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
            (Checkpoint.Store.unreaped Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a program that exited 0 would read as an ending linger did not see
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2 (.exited 0) 0 none none).1
  change some (Ending.program .unknown) = _ at k
  simp at k

theorem formats_round_trip_rejects_unreaped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.unreaped Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_unreaped_parts

private theorem formats_round_trip_rejects_leaves_running_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
            (Checkpoint.Store.leavesRunning Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a session SIGTERM stopped would read as an ending linger did not see
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2 .unknown 15 none none).2.1
  change some (Ending.program .unknown) = _ at k
  simp at k

theorem formats_round_trip_rejects_leaves_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.leavesRunning Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_leaves_running_parts

private theorem formats_round_trip_rejects_presumes_success_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
            (Checkpoint.Store.presumesSuccess Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a running session's record would read as that of a program that exited 0
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2 .unknown 0 none none).2.2.1
  change some (Ending.program (.exited 0)) = _ at k
  simp at k

theorem formats_round_trip_rejects_presumes_success :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.presumesSuccess Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_presumes_success_parts

private theorem formats_round_trip_rejects_answers_missing_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save
            (Checkpoint.Store.answersMissing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  intro h
  -- a name with no record file would read as an ending linger did not see
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2 .unknown 0 none none).2.2.2
  revert k
  decide

theorem formats_round_trip_rejects_answers_missing :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.answersMissing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave :=
  formats_round_trip_rejects_answers_missing_parts

end Linger
