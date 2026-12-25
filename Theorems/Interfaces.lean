module

public import Linger.App.CoreCode.Cli
public import Linger.App.CoreSpec.Ops
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreCode.Serve
public import Linger.App.CoreCode.Json
public import Linger.App.CoreCode.RemoteClient
public import Linger.App.CoreCode.Screener
public import Linger.App.CoreCode.Codec
public import Linger.App.CoreCode.Peer
public import Linger.Display.CoreCode.Status
public import Linger.Session.CoreSpec
public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
public import Linger.Target.CoreSpec.Wrong
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Ops
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.JsonRpc
import all Linger.App.Proofs.JsonRpc.Lines
import all Linger.App.Proofs.Pending
import all Linger.App.Proofs.Dead
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.HostLines
import all Linger.App.Proofs.Request.Counts
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Screens
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Subscriptions.Tables
import all Linger.App.Proofs.Subscriptions.Controls
import all Linger.App.Proofs.Subscriptions.Peer
import all Linger.App.Proofs.Subscriptions.Frame
import all Linger.App.Proofs.Subscriptions.Count
import all Linger.App.Proofs.Passed
import all Linger.App.Proofs.Passed.Kills
import all Linger.App.Proofs.Turns
import all Linger.App.Proofs.InFlight
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Table
import all Linger.App.Proofs.Hosts
import Linger.App.Proofs.Older
import Linger.App.Proofs.Readers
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
import ExactJSON.Solution.Write
import ExactJSON.Solution.StreamLaws
import ExactJSON.Printable
public import ExactJSON.ReadSpec
import Std.Data.String.ToNat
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
import all Terminal.Proofs.Vt.HistoryLaid
import all Linger.App.Proofs.Json
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.Screener
import all Init.Data.String.Defs
public import Linger.Session.CoreCode.Machine

/-! # Part 4 of `Challenge.lean`, interfaces: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open ExactJSON.RPC (request notification)
open Linger.Display Linger.Session Linger.Target Terminal

theorem cli_one_meaning : App.CliOneMeaning App.cli Target.impl Terminal.Mediation.versionNumber :=
  App.cli_one_meaning_holds

theorem cli_one_meaning_rejects_selector :
    ¬App.CliOneMeaning (App.Cli.noSelector App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have := congrFun h.1 ["attach"]
  simp [App.Cli.noSelector, App.Entry.Route.of] at this

theorem cli_one_meaning_rejects_crossed :
    ¬App.CliOneMeaning (App.Cli.crossed App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have := congrFun h.2.2.1 (.detach "x")
  simp [App.Cli.crossed, App.Api.Request.crossed, App.Api.Request.act] at this

theorem cli_one_meaning_rejects_outside :
    ¬App.CliOneMeaning (App.Cli.timesOut App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have := congrFun h.2.2.2.1 .done
  simp [App.Cli.timesOut, App.Api.Found.answer] at this

theorem cli_one_meaning_rejects_bare :
    ¬App.CliOneMeaning (App.Cli.bare App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have := congrArg String.length (h.2.2.2.2.1 { text := "" })
  revert this
  simp only [App.Cli.bare, String.length_append, String.length_map]
  decide +kernel

theorem cli_one_meaning_rejects_raw :
    ¬App.CliOneMeaning (App.Cli.raw App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have := congrArg String.toList (h.2.2.2.2.1 { text := "\u202E" })
  simp [App.Cli.raw, String.toList_map, App.Api.Said.drawn, Target.Name.bidiControl] at this

theorem cli_one_meaning_rejects_aliased :
    ¬App.CliOneMeaning (App.Cli.aliased App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  obtain ⟨word, _, unique⟩ := h.2.2.2.2.2.1 .attach
  have long : "attach" = word := unique "attach" (by decide)
  have short : "a" = word := unique "a" (by decide)
  exact absurd (long.trans short.symm) (by decide)

theorem cli_one_meaning_rejects_hardcoded :
    ¬App.CliOneMeaning (App.Cli.hardcoded App.cli Terminal.Mediation.versionNumber) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  exact App.Commands.hardcoded_ne h.2.2.2.2.2.2.2.2.2.1

theorem cli_one_meaning_rejects_attach_by_name :
    ¬App.CliOneMeaning (App.Cli.attachByName App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have := h.2.1 ["x"] ["x"] (.attach false "x" []) (by simp [App.Entry.Route.of]) (by decide)
  revert this
  decide

theorem cli_one_meaning_rejects_hidden :
    ¬App.CliOneMeaning (App.Cli.hidden App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have := h.2.2.2.2.2.2.1
  revert this
  decide

theorem cli_one_meaning_rejects_stale_help :
    ¬App.CliOneMeaning (App.Cli.staleHelp App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have := congrArg List.length h.2.2.2.2.2.2.2.1
  revert this
  decide

theorem cli_one_meaning_rejects_argless :
    ¬App.CliOneMeaning (App.Cli.argless App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have := (h.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)).1
  revert this
  decide

theorem cli_one_meaning_rejects_indented :
    ¬App.CliOneMeaning (App.Cli.indented App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  obtain ⟨rest, line⟩ := (h.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2
  have := congrArg (fun s => s.toList.head?) line
  simp [App.Cli.indented, String.toList_append] at this

theorem cli_one_meaning_rejects_one_word :
    ¬App.CliOneMeaning (App.Cli.refusesOneWord App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have := h.2.2.2.2.2.2.2.2.2.2.1 (.list (.every false false)) trivial
  revert this
  decide

theorem cli_one_meaning_rejects_bare_help :
    ¬App.CliOneMeaning (App.Cli.bareHelp App.cli) Target.impl Terminal.Mediation.versionNumber := by
  intro h
  have line := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨"attach", .attach, [], .all, "", "s"⟩
  change "attach" ++ " " = App.Commands.helpLine ⟨"attach", .attach, [], .all, "", "s"⟩ at line
  unfold App.Commands.helpLine at line
  conv at line =>
    lhs; rw [← @String.append_empty ("attach" ++ " ")]
  rw [String.append_right_inj, eq_comm, String.append_eq_empty_iff] at line
  exact absurd line.2 (by decide)

theorem cli_one_meaning_rejects_summaryless :
    ¬App.CliOneMeaning (App.Cli.summaryless App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have table : App.cli.table.map App.Commands.Command.wordOnly = App.Commands.table :=
    h.2.2.2.2.2.2.2.2.2.2.2.1
  rw [App.cli_table] at table
  revert table
  decide

theorem cli_one_meaning_rejects_bare_usage :
    ¬App.CliOneMeaning (App.Cli.bareUsage App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have line := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨"a", .attach, [], .all, "b", ""⟩
  change "usage: linger " ++ "a" = App.Commands.usageLine ⟨"a", .attach, [], .all, "b", ""⟩ at line
  have args : App.Commands.Command.args ⟨"a", .attach, [], .all, "b", ""⟩ = "b" := by
    simp [App.Commands.Command.args, String.intercalate_singleton]
  simp only [App.Commands.usageLine, args] at line
  revert line
  decide

theorem cli_one_meaning_rejects_uncomplaining :
    ¬App.CliOneMeaning (App.Cli.uncomplaining App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  have said :=
    congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .attach) ["--read-only", "--", "a", "b"]
  simp [App.Cli.uncomplaining, App.Api.complaint, Linger.Target.Remote.impl_targetArgs,
    Linger.Target.Remote.targetArgs_separated] at said

theorem cli_one_meaning_rejects_first_found :
    ¬App.CliOneMeaning (App.Cli.firstFound App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  exact absurd (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .done) .missing) (by decide)

theorem cli_one_meaning_rejects_last_found :
    ¬App.CliOneMeaning (App.Cli.lastFound App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  intro h
  exact absurd (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .missing) .done) (by decide)

theorem cli_orthogonal : App.CliOrthogonal App.cli Target.impl := App.cli_orthogonal_holds

theorem cli_orthogonal_rejects_dashless :
    ¬App.CliOrthogonal (App.Cli.dashless App.cli) Target.impl := by
  intro h
  have parsed : (App.Cli.dashless App.cli).parse ["kill", "-x"] = some (.kill "-x") := by
    simp [App.Cli.dashless, App.Api.parse, App.Commands.lookup, App.Commands.table,
      App.Api.readLine, App.Api.readOptions, App.Api.endOptions, App.Api.splitNames, App.Api.ofLine]
  obtain ⟨-, written | ended⟩ := (h.1 _ _).mp parsed
  · revert written
    simp [App.Api.Request.argv, App.Api.Request.line, App.Commands.Line.render]
  · revert ended
    simp [App.Api.Request.line, App.Commands.Line.ended]

theorem cli_orthogonal_rejects_padded :
    ¬App.CliOrthogonal (App.Cli.padded App.cli) Target.impl := by
  intro h
  have padded : "080".toNat? = some 80 := by
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by decide))]
    simp [Nat.ofDigitChars_cons]
  have rows : "24".toNat? = some 24 := by
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by decide))]
    simp [Nat.ofDigitChars_cons]
  have short : Nat.repr 80 ≠ "080" := by
    intro same
    have := (Nat.length_repr_le_iff (n := 80) (k := 2) (by decide)).mpr (by decide)
    rw [same] at this
    revert this
    decide
  have parsed :
    (App.Cli.padded App.cli).parse ["resize", "x", "080", "24"] = some (.resize "x" 80 24) := by
    simp [App.Cli.padded, App.Api.parse, App.Commands.lookup, App.Commands.table, App.Api.readLine,
      App.Api.readOptions, App.Api.endOptions, App.Api.splitNames, App.Api.ofLine,
      App.Api.parseSize, padded, rows, short, Terminal.Vt.clampDim]
  obtain ⟨-, written | ended⟩ := (h.1 _ _).mp parsed
  · revert written
    simp [App.Api.Request.argv, App.Api.Request.line, App.Commands.Line.render, Ne.symm short]
  · revert ended
    simp [App.Api.Request.line, App.Commands.Line.ended]

theorem cli_orthogonal_rejects_unended :
    ¬App.CliOrthogonal (App.Cli.unended App.cli) Target.impl := by
  intro h
  have := (h.1 ["kill", "--", "x"] (.kill "x")).mpr ⟨trivial, Or.inr rfl⟩
  simp [App.Cli.unended] at this

theorem cli_orthogonal_rejects_repeats :
    ¬App.CliOrthogonal (App.Cli.repeats App.cli) Target.impl := by
  intro h
  have parsed :
    (App.Cli.repeats App.cli).parse ["ls", "--porcelain", "--porcelain"] =
      some (.list (.every true false)) := by
    simp [App.Cli.repeats, App.Api.parse, App.Commands.lookup, App.Commands.table, App.Api.readLine,
      App.Api.readOptions, App.Api.endOptions, App.Api.splitNames, App.Api.ofLine, App.Api.listView,
      List.eraseDups_cons]
  obtain ⟨-, written | ended⟩ := (h.1 _ _).mp parsed
  · revert written
    simp [App.Api.Request.argv, App.Api.Request.line, App.Commands.Line.render]
  · revert ended
    simp [App.Api.Request.line, App.Commands.Line.ended]

theorem cli_orthogonal_rejects_history_ignored :
    ¬App.CliOrthogonal (App.Cli.historyIgnored App.cli) Target.impl := by
  intro h
  have := h.2.1 (.capture true "x") (.capture false "x") trivial trivial rfl rfl
  simp at this

theorem cli_orthogonal_rejects_table_as_attach :
    ¬App.CliOrthogonal (App.Cli.tableAsAttach App.cli) Target.impl := by
  intro h
  have := h.2.1 (.serveTable false "x") (.attach false "x" []) trivial (fun _ => rfl) rfl rfl
  simp at this

theorem cli_orthogonal_rejects_dead_option :
    ¬App.CliOrthogonal (App.Cli.deadOption App.cli) Target.impl := by
  intro h
  obtain ⟨request, -, op, given⟩ :=
    h.2.2.1 { App.Commands.table[6] with options := ["--force"] } (by decide) "--force" (by simp)
  cases request <;> simp_all [App.Api.Request.op, App.Api.Request.line, App.Commands.table]

theorem cli_orthogonal_rejects_undocumented :
    ¬App.CliOrthogonal (App.Cli.undocumented App.cli) Target.impl := by
  intro h
  obtain ⟨command, member, op, -, sub, -⟩ := h.2.2.2.1 (.list .resurrect) trivial
  have unlisted :
    ∀ command ∈ (App.Cli.undocumented App.cli).table,
      command.op = .list → ¬["--resurrect"].Sublist command.options := by
    decide
  exact unlisted command member op sub

theorem cli_orthogonal_rejects_help_as_usage :
    ¬App.CliOrthogonal (App.Cli.helpAsUsage App.cli) Target.impl := by
  intro h
  have := congrFun h.2.2.2.2.1 ["--help"]
  simp [App.Cli.helpAsUsage, App.Entry.top] at this

theorem cli_orthogonal_rejects_unparsed_help :
    ¬App.CliOrthogonal (App.Cli.unparsedHelp App.cli) Target.impl := by
  intro h
  have := congrFun h.2.2.2.2.1 ["kill"]
  revert this
  decide

theorem cli_orthogonal_rejects_fresh_accepts :
    ¬App.CliOrthogonal App.cli (Target.freshAccepts Target.impl) := by
  intro h
  have kept : (Target.freshAccepts Target.impl).fresh "-x" = some "-x" :=
    (Name.accept_eq_some_iff "-x" "-x").mpr
      ⟨rfl,
        .inr
          (by
            unfold Name.Valid; decide)⟩
  exact ((h.2.2.2.2.2 "-x" "-x").mp kept).2.2.2.2 (by decide)

theorem cli_orthogonal_rejects_bidi_fresh :
    ¬App.CliOrthogonal App.cli (Target.bidiFresh Target.impl) := by
  intro h
  have kept : (Target.bidiFresh Target.impl).fresh "a\u202Eb" = some "a\u202Eb" := by decide +kernel
  exact absurd ((h.2.2.2.2.2 "a\u202Eb" "a\u202Eb").mp kept).2 (by decide)

theorem help_exact : App.HelpExact App.cli Display.status := App.help_exact_holds

theorem help_exact_rejects_exits_dropped :
    ¬App.HelpExact (App.Cli.exitsDropped App.cli) Display.status := by
  intro h
  exact absurd (congrArg List.length h) (by decide)

theorem help_exact_rejects_glyph_added :
    ¬App.HelpExact (App.Cli.glyphAdded App.cli) Display.status := by
  intro h
  exact absurd h (by decide)

theorem one_request :
    App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote Target.impl
      Display.status := App.Serve.one_request_holds

theorem one_request_rejects_crossed :
    ¬App.Serve.OneRequest (App.Serve.Json.crossedCalls App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  intro h
  have killed : App.Serve.Call.request? (.kill ⟨"x"⟩) = .ok (.kill "x", []) :=
    (App.Serve.Call.request?_iff _ _ _).mpr ⟨by decide, rfl⟩
  have crossed := (App.Serve.OneRequest.request?_iff h (.detach ⟨"x"⟩) (.kill "x") []).mp killed
  revert crossed
  decide

theorem one_request_rejects_outside :
    ¬App.Serve.OneRequest (App.Serve.Json.outside App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  intro h
  have := h.2.2.1 .missing {}
  simp [App.Serve.Json.outside, App.Serve.Result.json, App.Serve.answerName, App.Api.answer,
    App.Api.Found.answer, App.Serve.Shows.members, App.Serve.optional,
    App.Serve.tableOf_eq_tableOf_iff, List.lookup] at this

theorem one_request_rejects_cli :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.asCli App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  intro h
  have k :=
    (h.2.2.2.1 App.Serve.cleanHandshake
          (.received
            (.ok (ExactJSON.RPC.request (.integer 1) "sessions/subscribe" (.tableOf []))))).1
      (.stream (.integer 1)) "sessions/subscribe" (.list (.every true false)) [] "cli"
      (by
        simp only [App.Serve.Machine.asCli, App.Serve.impl]
        rw [App.Serve.reach_asCli, App.Serve.reach_cleanHandshake, App.Serve.asCli,
          App.Serve.subscribe_effects _ (.integer 1) App.Serve.protocolVersion rfl rfl rfl]
        simp)
  simp only [App.Serve.Machine.asCli, App.Serve.impl] at k
  rw [App.Serve.reach_asCli, App.Serve.reach_cleanHandshake] at k
  simp [App.Serve.State.client] at k

theorem one_request_rejects_unshaken :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unshaken App.Serve.remote) Target.impl Display.status := by
  intro h
  have answered :=
    (h.2.2.2.2.1 (.detach "x") "x" []
        [.tableOf
            [("id", .integer 2), ("jsonrpc", .string "2.0"),
              ("result", .tableOf [("answer", .string "done"), ("code", .integer 0)])]]
        0 .done { records? := some [] } "far").2.1
  have shook :=
    (answered.mp
        (by
          simp [App.Serve.RemoteClient.unshaken, App.Serve.Remote.unshaken,
            App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
            App.Serve.member?_tableOf, ExactJSON.RPC.RequestId.of?, List.lookup])).1
  obtain ⟨welcome, found, -⟩ := shook
  simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
    ExactJSON.RPC.RequestId.of?, List.lookup] at found

theorem one_request_rejects_remote_crossed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.crossed App.Serve.remote) Target.impl Display.status := by
  intro h
  have crossed := (h.2.2.2.2.1 (.detach "x") "x" [] [] 0 .done {} "far").1
  simp only [App.Serve.RemoteClient.crossed, App.Api.Request.op, ↓reduceIte] at crossed
  rw [App.Serve.json_request?, App.Serve.json_reader, App.Serve.remote_call,
    App.Serve.Remote.call_performed] at crossed
  simp [App.Serve.Remote.asked] at crossed

/-- Some host's `serve` is of a build before the fence: one that welcomes as the build before
`Remote.fencedBuild`, request 1's answer. -/
private theorem stale_hello :
    ∃ messages, App.Serve.Remote.Stale messages (App.Serve.Remote.fencedBuild - 1) :=
  ⟨[.tableOf
        [("id", .integer 1), ("jsonrpc", .string "2.0"),
          ("result",
            (App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0"
                (App.Serve.Remote.fencedBuild - 1)).json)]],
    App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" (App.Serve.Remote.fencedBuild - 1), by
    simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      App.Serve.member?_tableOf, ExactJSON.RPC.RequestId.of?, List.lookup],
    List.mem_singleton.mpr rfl, rfl, by decide⟩

theorem one_request_rejects_lenient :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.lenient App.Serve.remote) Target.impl Display.status := by
  intro h
  obtain ⟨messages, stale⟩ := stale_hello
  have refused :=
    (h.2.2.2.2.2.2.1 false messages (App.Serve.Remote.fencedBuild - 1)).mpr ⟨rfl, stale⟩
  simp [App.Serve.RemoteClient.lenient] at refused

theorem one_request_rejects_modeless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.modeless App.Serve.remote) Target.impl Display.status := by
  intro h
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
  ⟨[.tableOf
        [("id", .integer 1), ("jsonrpc", .string "2.0"),
          ("result", (App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" build).json)]],
    App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" build, by
    simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      App.Serve.member?_tableOf, ExactJSON.RPC.RequestId.of?, List.lookup],
    List.mem_singleton.mpr rfl, rfl, before⟩

theorem one_request_rejects_trusting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.trusting App.Serve.remote) Target.impl Display.status := by
  intro h
  obtain ⟨messages, before⟩ := hello_before 0 App.Serve.Remote.sendCountBuild (by decide)
  have taken :=
    (h.2.2.2.2.2.2.2.1 (.send "x" (.text "")) messages .done 0).mpr ⟨rfl, .inl rfl, before⟩
  simp [App.Serve.RemoteClient.trusting] at taken

theorem one_request_rejects_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.doubting App.Serve.remote) Target.impl Display.status := by
  intro h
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
  obtain ⟨messages, before⟩ :=
    hello_before (App.Serve.Remote.keyCountBuild - 1) App.Serve.Remote.keyCountBuild (by decide)
  have taken :=
    (h.2.2.2.2.2.2.2.2.1 true messages (App.Serve.Remote.keyCountBuild - 1)).mpr ⟨rfl, before⟩
  simp [App.Serve.RemoteClient.keysTrusting] at taken

theorem one_request_rejects_size_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.sizeDoubting App.Serve.remote) Target.impl Display.status := by
  intro h
  obtain ⟨messages, before⟩ :=
    hello_before (App.Serve.Remote.keyCountBuild - 1) App.Serve.Remote.keyCountBuild (by decide)
  have doubted :=
    (h.2.2.2.2.2.2.2.2.1 false messages (App.Serve.Remote.keyCountBuild - 1)).mp
      (by
        simp only [App.Serve.RemoteClient.sizeDoubting, App.Serve.remote_keysUncounted]
        exact (App.Serve.Remote.keysUncounted_iff true messages _).mpr ⟨rfl, before⟩)
  exact Bool.noConfusion doubted.1

/-- A notification, which has no id, is read as its method and params. -/
private theorem request?_notification (method : String) (ms : List (String × ExactJSON.Value)) :
    ExactJSON.RPC.request? (ExactJSON.RPC.notification method (.tableOf ms)) =
      some (none, method, .tableOf ms) := ExactJSON.RPC.request?_notification method rfl

/-- The state `leanvim`'s `initialize` leaves a fresh connection in. -/
private theorem step_leanvim :
    (App.Serve.step App.Serve.State.init
          (.received
            (.ok
              (ExactJSON.RPC.request (.integer 1) "initialize"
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
  have clean : App.Serve.cleanName "other" = true := by decide
  have spoken : App.Serve.protocolVersion ∈ App.Serve.versions := List.mem_singleton.mpr rfl
  have k :=
    (h.2.2.2.1 App.Serve.cleanHandshake
        (.received
          (.ok
            (ExactJSON.RPC.request (.integer 2) "initialize"
              ({ capabilities? := none, clientInfo := { name := "other", version? := none },
                 protocolVersion := App.Serve.protocolVersion } :
                  App.Serve.Initialize).json)))).2.1
  simp only [App.Serve.Machine.reinitialized, App.Serve.impl] at k
  rw [reach_reinitialized, App.Serve.reach_cleanHandshake] at k
  simp only [App.Serve.reinitialized, App.Serve.State.phase, App.Serve.request?_initialize] at k
  rw [App.Serve.handshake_line _ _ _ _ _ _ (App.Serve.request?_initialize _ _)
      (App.Serve.read_initialize _) rfl] at k
  have fresh : App.Serve.State.init.stage = .fresh := rfl
  simp [App.Serve.greet, fresh, clean, spoken, App.Serve.State.client, App.Serve.State.phase,
    App.Serve.Initialize.named?] at k

theorem one_request_rejects_miscoded :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.miscoded App.Serve.impl App.Serve.json.reader) App.Serve.remote
        Target.impl Display.status := by
  intro h
  have dirty : ¬App.Serve.ClientName "\x07" := by
    simp [App.Serve.ClientName, Display.Printable, App.Serve.clientNameBytes]
  have k :=
    (h.2.2.2.1 []
          (.received
            (.ok
              (ExactJSON.RPC.request (.integer 1) "initialize"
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
    App.Serve.refused, ExactJSON.RPC.invalidParams, ExactJSON.RPC.invalidRequest,
    App.Serve.tableOf_eq_tableOf_iff, List.lookup] at k

theorem one_request_rejects_mute :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.mute App.Serve.remote) Target.impl Display.status := by
  intro h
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
  have := (h.2.2.2.2.1 .serve "x" [] [] 0 .notFound {} "far").2.2.2.1
  revert this
  decide

theorem one_request_rejects_unscrubbed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unscrubbed App.Serve.remote) Target.impl Display.status := by
  intro h
  have := (h.2.2.2.2.1 .serve "x" [] [] 0 .done { said? := some ["\x1bx"] } "far").2.2.2.2
  revert this
  decide

theorem one_request_rejects_unqualified :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unqualified App.Serve.remote) Target.impl Display.status := by
  intro h
  have := congrArg List.length (h.2.2.2.2.2.1.1 "far" [] 0 [∅]).2.2
  simp [App.Serve.RemoteClient.unqualified, App.Serve.Record.key, Linger.Display.Listing.Record.key,
    Linger.Display.Listing.Record.text?] at this
  have refused : Target.impl.accept "" = none := by decide
  simp [refused] at this

theorem one_request_rejects_one_word :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.oneWord Target.impl) Display.status := by
  intro h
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
  · rw [App.Serve.handshake_line _ _ _ _ _ _ (request?_notification "initialized" [])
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
                    (ExactJSON.RPC.request (.integer 1) "initialize"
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
  obtain ⟨req, bytes, parsed⟩ :
    ∃ r b, App.Serve.Call.request? (.list { names? := none }) = .ok (r, b) := ⟨_, _, rfl⟩
  have reached :
    App.Serve.reach App.Serve.State.init (App.Serve.asksNone App.Serve.json.reader App.Serve.step)
        App.Serve.cleanHandshake =
      ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
    rw [reach_agree _ _ asksNone_handshake, App.Serve.reach_cleanHandshake]
  have asked := App.Serve.request?_request (.integer 2) "sessions/list" []
  have read :
    App.Serve.Method.reader.fromValue? (.tableOf [("sessions/list", .tableOf [])]) =
      .ok (.«sessions/list» none) :=
    App.Serve.Method.reader_json (.«sessions/list» none)
  obtain ⟨t, lin⟩ :=
    (App.Serve.ready_request
          ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim" } :
            App.Serve.StateRec)
          ⟨List.nodup_nil, Nat.zero_le _⟩ App.Serve.protocolVersion _ (.integer 2) _ _
          (.list { names? := none }) req bytes rfl asked read rfl parsed).1
      rfl
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 App.Serve.cleanHandshake).2.2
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
            (.received
              (.ok (ExactJSON.RPC.request (.integer 2) "sessions/list" (.tableOf []))))).2 ≠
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
  have asked := App.Serve.request?_request (.integer 2) "session/history" [("name", .string "a")]
  have read :
    App.Serve.Method.reader.fromValue?
        (.tableOf [("session/history", .tableOf [("name", .string "a")])]) =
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
          ⟨List.nodup_nil, Nat.zero_le _⟩ App.Serve.protocolVersion _ (.integer 2) _ _
          (.history { name := "a" }) req bytes rfl asked read rfl parsed).2.2.2.1
      rfl unopened unwatched room
  have k := (h.2.2.2.2.2.2.2.2.2.2.1 App.Serve.cleanHandshake).2.2
  simp only [App.Serve.Machine.watchesNone, App.Serve.impl] at k
  rw [reached, App.Serve.json_reader, App.Serve.json_request?] at k
  have k1 :=
    ((k App.Serve.protocolVersion _ (.integer 2) _ _ (.history { name := "a" }) req bytes rfl asked
            read rfl parsed).2.2.2.1
        rfl unopened unwatched room).1
  simp only [App.Serve.watchesNone, asked] at k1
  split at k1
  · simp at k1
  · rename_i cond
    exact
      absurd
        (by
          simp only [Bool.and_eq_true]
          exact
            ⟨rfl, by
              rw [after]
              rfl⟩)
        cond

theorem one_request_rejects_unbounded :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.unbounded App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  exact App.Serve.OneRequest.rejects_unbounded

theorem one_request_rejects_overdue :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.overdue App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  exact App.Serve.OneRequest.rejects_overdue

theorem one_request_rejects_unasked :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.unasked App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_unasked

theorem one_request_rejects_overflowing :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.overflowing App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_overflowing

theorem one_request_rejects_rewatching :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.rewatching App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_rewatching

theorem one_request_rejects_shadowing :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.shadowing App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_shadowing

theorem one_request_rejects_subscribing_over_watch :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.subscribingOverWatch App.Serve.impl App.Serve.json) App.Serve.remote
        Target.impl Display.status := by
  exact App.Serve.OneRequest.rejects_subscribingOverWatch

theorem one_request_rejects_resubscribing :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.resubscribing App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_resubscribing

theorem one_request_rejects_screen_as_history :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.screenAsHistory App.Serve.impl App.Serve.json) App.Serve.remote
        Target.impl Display.status := by
  exact App.Serve.OneRequest.rejects_screenAsHistory

theorem one_request_rejects_escalating :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.escalating App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_escalating

theorem one_request_rejects_deescalating :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.deescalating App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  exact App.Serve.OneRequest.rejects_deescalating

theorem one_request_rejects_name_only :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.nameOnly App.Serve.remote) Target.impl Display.status := by
  intro h
  have rows := (h.2.2.2.2.2.1.1 "far" [] 0 [Display.Listing.Record.ofRow [("name", "a")]]).2.1
  have states := congrArg (List.map fun row => Display.Listing.Record.text? row "state") rows
  revert states
  decide +kernel

theorem one_request_rejects_no_remotes :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.noRemotes Target.impl) Display.status := by
  intro h
  exact Target.Remote.config_rejects_no_remotes (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ["dev"])

theorem one_request_rejects_any_file :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.anyFile Target.impl) Display.status := by
  intro h
  exact Target.Remote.config_rejects_any_file (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ["dev", "dev"])

theorem one_request_rejects_fileless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.fileless Target.impl) Display.status := by
  intro h
  exact
    Target.Remote.transportFor_rejects_fileless
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("box", { command := ["docker", "exec", "-i", "box"] })]
        "box")

theorem one_request_rejects_dashless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.dashless Target.impl) Display.status := by
  intro h
  exact
    Target.Remote.transportFor_rejects_dashless
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [] "-oProxyCommand=x")

theorem one_request_rejects_terminal :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.withTerminal Target.impl) Display.status := by
  intro h
  exact Target.Remote.transportFor_rejects_terminal (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [] "dev")

theorem one_request_rejects_clean_first :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.cleanFirst Target.impl) Display.status := by
  intro h
  exact
    Target.Remote.checkHosts_rejects_clean_first (h.2.2.2.2.2.2.2.2.2.2.2.2.1 ["b\x01", "a", "a"])

theorem one_request_rejects_nameless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.nameless Target.impl) Display.status := by
  intro h
  exact Target.Remote.checkHosts_rejects_nameless (h.2.2.2.2.2.2.2.2.2.2.2.2.1 ["a", "a"])

theorem one_request_rejects_blank :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.blank Target.impl) Display.status := by
  intro h
  exact Target.Remote.scrub_rejects_blank (h.2.2.2.2.2.2.2.2.2.2.2.1 "a")

/-- `1` as an integer's text. -/
private theorem repr_one : Int.repr 1 = "1" := by
  rw [Int.repr_eq_ite, ite_eq_left (by decide), Nat.repr_of_lt (by decide),
    Nat.digitChar_eq_one.mpr (show Int.toNat 1 = 1 by decide)]
  rfl

/-- `2` as an integer's text. -/
private theorem repr_two : Int.repr 2 = "2" := by
  rw [Int.repr_eq_ite, ite_eq_left (by decide), Nat.repr_of_lt (by decide),
    Nat.digitChar_eq_two.mpr (show Int.toNat 2 = 2 by decide)]
  rfl

/-- Values whose canonical texts are the same are the same value. -/
private theorem write_inj {v w : ExactJSON.Value} (h : ExactJSON.write v = ExactJSON.write w) :
    v = w := by
  have hv := ExactJSON.read_render (d := max v.depth w.depth) (v := v) (Nat.le_max_left _ _)
  have hw := ExactJSON.read_render (d := max v.depth w.depth) (v := w) (Nat.le_max_right _ _)
  rw [ExactJSON.Value.render_eq_write, h, ← ExactJSON.Value.render_eq_write, hw] at hv
  exact (Except.ok.inj hv).symm

/-- No canonical text holds a newline. -/
private theorem write_newline (v : ExactJSON.Value) : ∀ c ∈ (ExactJSON.write v).toList, c ≠ '\n' :=
  fun c hc same => by
  have := ExactJSON.write_no_control v c hc
  rw [same] at this
  exact absurd this (by decide)

/-- Texts that hold no newline before one are the same when what follows them from there is. -/
private theorem lines_eq :
    ∀ {a b r s : List Char},
      (∀ c ∈ a, c ≠ '\n') → (∀ c ∈ b, c ≠ '\n') → a ++ '\n' :: r = b ++ '\n' :: s → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], c :: _, _, _, _, hb, h => absurd (List.cons.inj h).1.symm (hb c (List.mem_cons_self ..))
  | c :: _, [], _, _, ha, _, h => absurd (List.cons.inj h).1 (ha c (List.mem_cons_self ..))
  | _ :: _, _ :: _, _, _, ha, hb, h => by
    obtain ⟨same, rest⟩ := List.cons.inj h
    rw [same,
      lines_eq (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) rest]

/-- Texts whose first lines are canonical texts are the same only when those are of one value. -/
private theorem line_inj {v w : ExactJSON.Value} {r s : String}
    (h : (ExactJSON.write v).push '\n' ++ r = (ExactJSON.write w).push '\n' ++ s) : v = w := by
  have := congrArg String.toList h
  simp only [String.toList_append, String.toList_push, List.append_assoc,
    List.singleton_append] at this
  exact write_inj (String.ext (lines_eq (write_newline v) (write_newline w) this))

/-- Lines of canonical texts are the same only when those are of one value. -/
private theorem line_eq {v w : ExactJSON.Value}
    (h : (ExactJSON.write v).push '\n' = (ExactJSON.write w).push '\n') : v = w :=
  write_inj (String.push_inj.mp h).1

theorem one_request_rejects_silent :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.silent App.Serve.remote) Target.impl Display.status := by
  intro h
  have written := congrArg String.length (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "c")
  simp [App.Serve.RemoteClient.silent, App.Serve.Remote.handshake, App.Serve.Remote.request,
    App.Serve.Remote.notification, String.length_append, String.length_push] at written

theorem one_request_rejects_reordered :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.reordered App.Serve.remote) Target.impl Display.status := by
  intro h
  have written := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "c"
  simp only [App.Serve.RemoteClient.reordered, App.Serve.Remote.reordered,
    App.Serve.Remote.handshake, App.Serve.Remote.request, App.Serve.Remote.notification] at written
  have same := line_inj written
  simp [ExactJSON.RPC.request, ExactJSON.RPC.notification, App.Serve.tableOf_eq_tableOf_iff,
    List.lookup] at same

theorem one_request_rejects_unversioned :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unversioned App.Serve.remote) Target.impl Display.status := by
  intro h
  have written := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "c"
  simp only [App.Serve.RemoteClient.unversioned, App.Serve.Remote.unversioned,
    App.Serve.Remote.handshake, App.Serve.Remote.request, App.Serve.Remote.notification] at written
  have same := line_inj written
  simp [ExactJSON.RPC.request, App.Serve.Initialize.json, App.Serve.Info.json,
    App.Serve.NoParams.json, App.Serve.optional, App.Serve.tableOf_eq_tableOf_iff,
    List.lookup] at same

theorem one_request_rejects_callless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.callless App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrArg String.length
      (congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "c") "m") .null)
  simp [App.Serve.RemoteClient.callless, App.Serve.Remote.lines, App.Serve.Remote.handshake,
    App.Serve.Remote.request, App.Serve.Remote.notification, ExactJSON.Value.render_eq_write,
    String.length_append, String.length_push] at written

theorem one_request_rejects_renumbered :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.renumbered App.Serve.remote) Target.impl Display.status := by
  intro h
  have written := congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1) "m") .null
  simp only [App.Serve.RemoteClient.renumbered, App.Serve.remote_request, App.Serve.Remote.request,
    ExactJSON.Value.render_eq_write] at written
  have same := line_eq written
  simp [ExactJSON.RPC.request, ExactJSON.RPC.RequestId.value, App.Serve.tableOf_eq_tableOf_iff,
    List.lookup] at same

theorem one_request_rejects_sizeless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.sizeless App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrArg List.length
      (congrFun
        (congrFun
          (congrFun
            (congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.integer 2)) "a")
              [])
            true)
          3)
        (.attach .writable 80 24))
  simp +decide at written

theorem one_request_rejects_deaf :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.deaf App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrFun
      (congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.integer 2)) true) 3)
      (.input [97])
  simp [App.Serve.RemoteClient.deaf, App.Serve.Remote.noted] at written

theorem one_request_rejects_dropping :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.dropping App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrFun
      (congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.integer 2)) false)
        3)
      (.input [97])
  simp [App.Serve.RemoteClient.dropping, App.Serve.Remote.forwarded] at written

theorem one_request_rejects_staying :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.staying App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrArg String.length
      (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.integer 2)) 3)
  simp [App.Serve.RemoteClient.staying, App.Serve.Remote.leave, App.Serve.Remote.request,
    String.length_push] at written

theorem one_request_rejects_writable_table :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.writableTable App.Serve.remote) Target.impl Display.status := by
  intro h
  have written := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a") true
  simp only [App.Serve.RemoteClient.writableTable, App.Serve.remote_tabling,
    App.Serve.Remote.tabling, App.Serve.Remote.request, ExactJSON.Value.render_eq_write] at written
  have same := line_eq written
  simp [ExactJSON.RPC.request, App.Serve.Tabling.json, App.Serve.optional,
    App.Serve.tableOf_eq_tableOf_iff, List.lookup] at same

theorem one_request_rejects_padded :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.padded App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrFun
      (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.attach false "a" []))
        "a")
      []
  simp [App.Serve.RemoteClient.padded, App.Serve.remote_call, App.Serve.Remote.call,
    App.Serve.Remote.attaching, App.Serve.Attaching.json, App.Serve.optional,
    App.Serve.tableOf_eq_tableOf_iff, List.lookup] at written

theorem one_request_rejects_whyless :
    ¬App.Serve.OneRequest (App.Serve.Json.whyless App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  intro h
  have refused :=
    congrArg
      (fun read : Except String (App.Api.Request × List UInt8) =>
        match read with
        | .error why => decide (why = "")
        | .ok _ => false)
      (congrFun h.1 (.send { data := "!", name := "x" }))
  revert refused
  decide

theorem one_request_rejects_cli_named :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.cliNamed App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  intro h
  have k :
    "cli" =
      (App.Serve.Initialize.named? App.Serve.Method.reader .fresh
            (.received
              (.ok
                (ExactJSON.RPC.request (.integer 1) "initialize"
                  ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                     protocolVersion := App.Serve.protocolVersion } :
                      App.Serve.Initialize).json)))).getD
        "cli" :=
    (h.2.2.2.1 []
        (.received
          (.ok
            (ExactJSON.RPC.request (.integer 1) "initialize"
              ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                 protocolVersion := App.Serve.protocolVersion } :
                  App.Serve.Initialize).json)))).2.1
  rw [App.Serve.named?_initialize _ _ (List.mem_singleton.mpr rfl)
      App.Serve.clientName_leanvim] at k
  simp at k

/-- A remote client that reads what a host wrote, `messages`, as linger reads `read`, of a host
that shook hands, does not read the refusal of a host that refused `serve` with a usage answer. -/
private theorem misreads {R : App.Serve.RemoteClient} {messages read : List ExactJSON.Value}
    {status : UInt32}
    (h : App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl R Target.impl Display.status)
    (usage : App.Serve.Remote.Usage messages status)
    (heard : R.heard messages status = App.Serve.Remote.heard read status)
    (shook : App.Serve.Remote.Shook read) : False := by
  have refused := ((h.2.2.2.2.1 .serve "x" [] messages status .done {} "far").2.2.1).mpr usage
  rw [heard] at refused
  exact ((App.Serve.Remote.heard_refused read status).mp refused).1 shook

theorem one_request_rejects_methodless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.methodless App.Serve.remote) Target.impl Display.status := by
  intro h
  let welcome := App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" 0
  obtain ⟨ms, listed, toList⟩ :=
    App.Serve.tableOf_listed
      [("id", .integer 1), ("jsonrpc", .string "2.0"), ("method", .string "initialize"),
        ("result", welcome.json)]
      (ExactJSON.Derive.keysIncrease_cons
        (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
          (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
            (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
              ExactJSON.Derive.keysIncreaseFrom_nil))))
  refine
    misreads (messages :=
      [.tableOf
          [("id", .integer 1), ("jsonrpc", .string "2.0"), ("method", .string "initialize"),
            ("result", welcome.json)]])
      (read :=
      [.tableOf [("id", .integer 1), ("jsonrpc", .string "2.0"), ("result", welcome.json)]])
      (status := 2) h ⟨?_, .inl rfl⟩ ?_ ⟨welcome, ?_, List.mem_singleton.mpr rfl⟩
  · rintro ⟨w, found, -⟩
    simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      List.lookup] at found
  · simp [App.Serve.RemoteClient.methodless, App.Serve.remote_heard, App.Serve.Remote.methodless,
      listed, toList]
  · simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      App.Serve.member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.of?]

theorem one_request_rejects_stamped :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.stamped App.Serve.remote) Target.impl Display.status := by
  intro h
  let welcome := App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" 0
  obtain ⟨ms, listed, toList⟩ :=
    App.Serve.tableOf_listed [("id", .integer 1), ("result", welcome.json)]
      (ExactJSON.Derive.keysIncrease_cons
        (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
          ExactJSON.Derive.keysIncreaseFrom_nil))
  refine
    misreads (messages := [.tableOf [("id", .integer 1), ("result", welcome.json)]]) (read :=
      [.tableOf [("id", .integer 1), ("result", welcome.json), ("jsonrpc", .string "2.0")]])
      (status := 2) h ⟨?_, .inl rfl⟩ ?_ ⟨welcome, ?_, List.mem_singleton.mpr rfl⟩
  · rintro ⟨w, found, -⟩
    simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      List.lookup] at found
  · simp [App.Serve.RemoteClient.stamped, App.Serve.remote_heard, App.Serve.Remote.stamped, listed,
      toList]
  · simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      App.Serve.member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.of?]

theorem one_request_rejects_errorless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.errorless App.Serve.remote) Target.impl Display.status := by
  intro h
  let welcome := App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" 0
  obtain ⟨ms, listed, toList⟩ :=
    App.Serve.tableOf_listed
      [("error", (ExactJSON.RPC.invalidParams "x").value), ("id", .integer 1),
        ("jsonrpc", .string "2.0"), ("result", welcome.json)]
      (ExactJSON.Derive.keysIncrease_cons
        (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
          (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
            (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
              ExactJSON.Derive.keysIncreaseFrom_nil))))
  refine
    misreads (messages :=
      [.tableOf
          [("error", (ExactJSON.RPC.invalidParams "x").value), ("id", .integer 1),
            ("jsonrpc", .string "2.0"), ("result", welcome.json)]])
      (read :=
      [.tableOf [("id", .integer 1), ("jsonrpc", .string "2.0"), ("result", welcome.json)]])
      (status := 2) h ⟨?_, .inl rfl⟩ ?_ ⟨welcome, ?_, List.mem_singleton.mpr rfl⟩
  · rintro ⟨w, found, -⟩
    simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      List.lookup] at found
  · simp [App.Serve.RemoteClient.errorless, App.Serve.remote_heard, App.Serve.Remote.errorless,
      listed, toList, List.lookup]
  · simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      App.Serve.member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.of?]

theorem one_request_rejects_takes_later :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.takesLater App.Serve.remote) Target.impl Display.status := by
  intro h
  let welcome := App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" 0
  let refusal := ExactJSON.RPC.response (.integer 1) (.error (ExactJSON.RPC.invalidParams "x"))
  let welcomed := ExactJSON.RPC.response (.integer 1) (.ok welcome.json)
  have refused :
    ExactJSON.RPC.response? refusal = some (.integer 1, .error (ExactJSON.RPC.invalidParams "x")) :=
    App.Serve.response?_response _ _
  have answered : ExactJSON.RPC.response? welcomed = some (.integer 1, .ok welcome.json) :=
    App.Serve.response?_response _ _
  have noResult : App.Serve.member? "result" refusal = none := by
    simp [refusal, ExactJSON.RPC.response, App.Serve.member?_tableOf, List.lookup]
  have anError : (App.Serve.member? "error" refusal).isSome := by
    simp [refusal, ExactJSON.RPC.response, App.Serve.member?_tableOf, List.lookup]
  have result : App.Serve.member? "result" welcomed = some welcome.json := by
    simp [welcomed, ExactJSON.RPC.response, App.Serve.member?_tableOf, List.lookup]
  refine
    misreads (messages := [refusal, welcomed]) (read := [welcomed]) (status := 0) h ⟨?_, .inr ?_⟩ ?_
      ⟨welcome, ?_, List.mem_singleton.mpr rfl⟩
  · rintro ⟨w, found, -⟩
    simp [App.Serve.Remote.answerOf, refused, noResult] at found
  · simp [App.Serve.Remote.answerOf, refused, anError]
  · simp [App.Serve.RemoteClient.takesLater, App.Serve.remote_heard, App.Serve.Remote.takesLater,
      refused, answered]
  · simp [App.Serve.Remote.answerOf, answered, result]

/-- A reader of no line reads none of chunks of a host's stream, whatever it holds. -/
private theorem deafHost_run (R : App.Serve.RemoteClient) (chunks : List (List UInt8)) :
    ∀ held, ((App.Serve.RemoteClient.deafHost R).hostRun held chunks).2 = [] := by
  induction chunks with
  | nil =>
    intro held; rfl
  | cons c cs ih =>
    intro held
    simp only [App.Serve.RemoteClient.hostRun]
    rw [ih]
    rfl

theorem one_request_rejects_deaf_host :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.deafHost App.Serve.remote) Target.impl Display.status := by
  intro h
  have lines := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [[123, 125, 10]]).1
  rw [deafHost_run] at lines
  simp [App.Serve.Received.linesAt, App.Serve.Received.linesAfter] at lines

/-- A reader with `serve`'s own cap reads of chunks the lines `R` reads, each as `serve`'s reader of
lines up to `lineCap` reads it. -/
private theorem serveCapped_run (R : App.Serve.RemoteClient) (chunk : List UInt8) :
    ((App.Serve.RemoteClient.serveCapped R).hostRun (App.Serve.RemoteClient.serveCapped R).hostStart
          [chunk]).2 =
      (R.hostRun R.hostStart [chunk]).2.map App.Serve.HostLine.capped := by
  simp [App.Serve.RemoteClient.hostRun, App.Serve.RemoteClient.serveCapped]

/-- A line of more than `lineCap` bytes, read with `serve`'s own cap, is overlong. -/
private theorem capped_heard {lines : List App.Serve.HostLine} {line : List UInt8}
    (heard : lines.map App.Serve.HostLine.received = [.text line])
    (long : App.Serve.lineCap < line.length) :
    (lines.map App.Serve.HostLine.capped).map App.Serve.HostLine.received ≠ [.text line] := by
  obtain ⟨l, rfl, read⟩ := List.map_eq_singleton_iff.mp heard
  cases l with
  | text bytes =>
    simp only [App.Serve.HostLine.received, App.Serve.Received.text.injEq] at read
    have size : bytes.size = line.length := by
      rw [← read]; simp
    simp [App.Serve.HostLine.capped, size, Nat.not_le.mpr long, App.Serve.HostLine.received]
  | overlong => cases read

theorem one_request_rejects_serve_capped :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.serveCapped App.Serve.remote) Target.impl Display.status := by
  intro h
  have fits : App.Serve.lineCap + 1 ≤ App.Serve.hostLineCap := by decide
  have stream :
    App.Serve.Received.linesAt App.Serve.hostLineCap
        [List.replicate (App.Serve.lineCap + 1) (32 : UInt8) ++ [10]].flatten =
      [.text (List.replicate (App.Serve.lineCap + 1) 32)] := by
    rw [List.flatten_cons, List.flatten_nil, List.append_nil, App.Serve.linesAt_line _ (by simp)]
    simp [App.Serve.Received.ofLineAt, fits]
  have heard := (App.Serve.remote_hostLines [List.replicate (App.Serve.lineCap + 1) 32 ++ [10]]).1
  have capped :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        [List.replicate (App.Serve.lineCap + 1) 32 ++ [10]]).1
  rw [stream] at heard capped
  rw [serveCapped_run] at capped
  exact capped_heard heard (by simp) capped

/-- A hoarding reader holds every byte of the chunk it read. -/
private theorem hoarding_run (R : App.Serve.RemoteClient) (chunk : List UInt8) :
    ((App.Serve.RemoteClient.hoarding R).hostRun (App.Serve.RemoteClient.hoarding R).hostStart
          [chunk]).1.2 =
      chunk := by
  simp [App.Serve.RemoteClient.hostRun, App.Serve.RemoteClient.hoarding]

/-- A hoarding reader holds every byte it read afresh. -/
private theorem hoarding_fresh (R : App.Serve.RemoteClient) (bytes : List UInt8) :
    ((App.Serve.RemoteClient.hoarding R).hostFeed (App.Serve.RemoteClient.hoarding R).hostStart
          (ByteArray.mk bytes.toArray)).1.2 =
      bytes := by
  simp [App.Serve.RemoteClient.hoarding]

theorem one_request_rejects_hoarding :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.hoarding App.Serve.remote) Target.impl Display.status := by
  intro h
  have held :=
    congrArg Prod.snd (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [[1, 2, 3, 10]]).2
  rw [hoarding_run, hoarding_fresh] at held
  simp [App.Serve.Received.heldAt, App.Serve.Received.heldAfter] at held

theorem one_request_rejects_mutes :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.mutes App.Serve.remote) Target.impl Display.status := by
  intro h
  have said := congrArg List.length (h.2.2.2.2.2.1.2.1 "far" ["x"])
  simp [App.Serve.RemoteClient.mutes, App.Serve.Remote.unheard] at said

theorem one_request_rejects_rows_silent :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.rowsSilent App.Serve.remote) Target.impl Display.status := by
  intro h
  have listed := congrArg (fun l => l.1.length) (h.2.2.2.2.2.1.2.2.1 [("far", none)])
  simp [App.Serve.RemoteClient.rowsSilent] at listed

theorem one_request_rejects_lists_done :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.listsDone App.Serve.remote) Target.impl Display.status := by
  intro h
  have found := congrArg Prod.snd (h.2.2.2.2.2.1.2.2.1 [("far", none)])
  simp [App.Serve.RemoteClient.listsDone] at found

theorem one_request_rejects_hurried :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.hurried App.Serve.remote) Target.impl Display.status := by
  intro h
  have waits := h.2.2.2.2.2.1.2.2.2.1 "session/start"
  simp [App.Serve.RemoteClient.hurried, App.Serve.Remote.answerMs, App.Serve.Remote.unawaited,
    App.Patience.remoteWaitMs, Os.hangMs] at waits

theorem one_request_rejects_waits_an_hour :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.waitsAnHour App.Serve.remote) Target.impl Display.status := by
  intro h
  have waits := h.2.2.2.2.2.1.2.2.2.1 "session/start"
  simp [App.Serve.RemoteClient.waitsAnHour, App.Serve.Remote.answerMs, App.Serve.Remote.unawaited,
    App.Patience.remoteWaitMs] at waits

theorem one_request_rejects_waits_forever :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.waitsForever App.Serve.remote) Target.impl Display.status := by
  intro h
  have waits := h.2.2.2.2.2.1.2.2.2.1 "session/start"
  simp [App.Serve.RemoteClient.waitsForever, App.Serve.Remote.answerMs,
    App.Serve.Remote.unawaited] at waits

theorem one_request_rejects_bounds_wait :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.boundsWait App.Serve.remote) Target.impl Display.status := by
  intro h
  have waits := h.2.2.2.2.2.1.2.2.2.1 "session/wait"
  simp [App.Serve.RemoteClient.boundsWait, App.Serve.Remote.answerMs,
    App.Serve.Remote.unawaited] at waits

theorem one_request_rejects_overdue_refused :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueRefused App.Serve.remote) Target.impl Display.status := by
  intro h
  have found := h.2.2.2.2.2.1.2.2.2.2.2.1 "session/kill"
  simp [App.Serve.RemoteClient.overdueRefused, App.Serve.Remote.reads] at found

theorem one_request_rejects_overdue_late :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueLate App.Serve.remote) Target.impl Display.status := by
  intro h
  have found := h.2.2.2.2.2.1.2.2.2.2.2.1 "session/kill"
  simp [App.Serve.RemoteClient.overdueLate, App.Serve.Remote.reads] at found

theorem one_request_rejects_overdue_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueDoubting App.Serve.remote) Target.impl Display.status := by
  intro h
  have found := h.2.2.2.2.2.1.2.2.2.2.1 "session/kill"
  simp [App.Serve.RemoteClient.overdueDoubting] at found

theorem one_request_rejects_reads_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.readsDoubting App.Serve.remote) Target.impl Display.status := by
  intro h
  have found := h.2.2.2.2.2.1.2.2.2.2.2.1 "sessions/list"
  simp [App.Serve.RemoteClient.readsDoubting, App.Serve.Remote.reads] at found

theorem one_request_rejects_overdue_mutes :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueMutes App.Serve.remote) Target.impl Display.status := by
  intro h
  have said := congrArg List.length (h.2.2.2.2.2.1.2.2.2.2.2.2 "far" true ["x"])
  simp [App.Serve.RemoteClient.overdueMutes, App.Serve.Remote.overdueSays] at said

theorem one_request_rejects_keys_unforwarded :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.keysUnforwarded App.Serve.remote) Target.impl Display.status := by
  intro h
  have written :=
    congrFun
      (congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.integer 2)) false)
        3)
      (.keys [])
  simp [App.Serve.RemoteClient.keysUnforwarded, App.Serve.Remote.forwarded] at written

theorem dead_links_found : App.Serve.DeadLinksFound App.Serve.impl App.Serve.remote Target.impl :=
  App.Serve.dead_links_found_holds

/-- Some host's `serve` is of a build or a later one: one that welcomes as that build, request 1's
answer. -/
private theorem hello_since (build threshold : Nat) (since : threshold ≤ build) :
    ∃ messages, App.Serve.Remote.Since messages threshold :=
  ⟨[.tableOf
        [("id", .integer 1), ("jsonrpc", .string "2.0"),
          ("result", (App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" build).json)]],
    App.Serve.Welcome.of App.Serve.protocolVersion "0.1.0" build, by
    simp [App.Serve.Remote.answerOf, ExactJSON.RPC.response?, ExactJSON.get?_tableOf,
      App.Serve.member?_tableOf, ExactJSON.RPC.RequestId.of?, List.lookup],
    List.mem_singleton.mpr rfl, since⟩

/-- A host whose `serve` is of `Remote.noticeBuild` is one linger waits for, as it awaits its
`wait`'s answer, as long as `Patience.remoteWaitMs`. -/
private theorem waits_noticed :
    ∃ messages,
      App.Serve.Remote.Since messages App.Serve.Remote.noticeBuild ∧
        App.Serve.Remote.deadMs messages "session/wait" = some App.Patience.remoteWaitMs := by
  obtain ⟨messages, since⟩ := hello_since _ _ (Nat.le_refl App.Serve.Remote.noticeBuild)
  exact
    ⟨messages, since,
      (App.Serve.Remote.deadMs_iff messages "session/wait" _).mpr
        ⟨by simp [App.Serve.Remote.noticed], rfl, since⟩⟩

theorem dead_links_found_rejects_sparse :
    ¬App.Serve.DeadLinksFound (App.Serve.Machine.sparse App.Serve.impl) App.Serve.remote
        Target.impl := by
  intro h
  obtain ⟨messages, _, waits⟩ := waits_noticed
  have longer := h.2.1 messages "session/wait" App.Patience.remoteWaitMs (by simpa using waits)
  simp only [App.Serve.Machine.sparse] at longer
  exact absurd longer (by decide)

theorem dead_links_found_rejects_waits_dead :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.waitsDead App.Serve.remote)
        Target.impl := by
  intro h
  obtain ⟨messages, since, _⟩ := waits_noticed
  have waits :=
    (h.1 messages "session/wait" App.Patience.remoteWaitMs).mpr
      ⟨by simp [App.Serve.Remote.noticed], rfl, since⟩
  simp [App.Serve.RemoteClient.waitsDead] at waits

theorem dead_links_found_rejects_impatient :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.impatient App.Serve.remote)
        Target.impl := by
  intro h
  obtain ⟨messages, _, waits⟩ := waits_noticed
  have impatient :=
    (h.1 messages "session/wait" App.Patience.noticeMs).mp
      (by simp [App.Serve.RemoteClient.impatient, waits])
  exact absurd impatient.2.1 (by decide)

theorem dead_links_found_rejects_unfenced :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.unfenced App.Serve.remote)
        Target.impl := by
  intro h
  obtain ⟨_, _, welcome, answered, _⟩ :=
    (h.1 [] "session/wait" App.Patience.remoteWaitMs).mp
      (by simp [App.Serve.RemoteClient.unfenced, App.Serve.Remote.noticed])
  simp [App.Serve.Remote.answerOf] at answered

theorem dead_links_found_rejects_unscoped :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.unscoped App.Serve.remote)
        Target.impl := by
  intro h
  obtain ⟨messages, _, waits⟩ := waits_noticed
  have attached :=
    (h.1 messages "session/attach" App.Patience.remoteWaitMs).mp
      (by simp [App.Serve.RemoteClient.unscoped, waits])
  simp [App.Serve.Remote.noticed] at attached

theorem dead_links_found_rejects_dead_mutes :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.deadMutes App.Serve.remote)
        Target.impl := by
  intro h
  have said := congrArg List.length (h.2.2 "far" false ["x"])
  simp [App.Serve.RemoteClient.deadMutes, App.Serve.Remote.deadSays] at said

theorem dead_links_found_rejects_dead_certain :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.deadCertain App.Serve.remote)
        Target.impl := by
  intro h
  have said := h.2.2 "" true []
  unfold App.Serve.Remote.Dead at said
  revert said
  decide +kernel

theorem older_hosts :
    App.Serve.Remote.Older App.Serve.remote.heard App.Serve.remote.relay
      App.Serve.remote.tableRelay := App.Serve.Remote.older

theorem older_hosts_rejects_text_data :
    ¬App.Serve.Remote.Older (App.Serve.RemoteClient.textData App.Serve.remote).heard
        (App.Serve.RemoteClient.textData App.Serve.remote).relay
        (App.Serve.RemoteClient.textData App.Serve.remote).tableRelay := by
  exact App.Serve.Remote.older_rejects_textData

theorem older_hosts_rejects_drops_old_welcome :
    ¬App.Serve.Remote.Older (App.Serve.RemoteClient.dropsOldWelcome App.Serve.remote).heard
        (App.Serve.RemoteClient.dropsOldWelcome App.Serve.remote).relay
        (App.Serve.RemoteClient.dropsOldWelcome App.Serve.remote).tableRelay := by
  exact App.Serve.Remote.older_rejects_dropsOldWelcome

theorem serve_is_jsonrpc :
    App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec App.Serve.impl
      Terminal.Mediation.versionNumber App.cli := App.Serve.is_jsonrpc_holds

theorem serve_is_jsonrpc_rejects_crossed :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.crossedMethods App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lawful := h.1.1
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
    ¬App.Serve.IsJsonRpc (App.Serve.Json.strict App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have spelled := congrFun h.2.1 " 1".toUTF8
  have strict :
    (App.Serve.Json.strict App.Serve.json).readLine " 1".toUTF8 = .error ⟨0, "not canonical"⟩ := by
    show
      (match App.Serve.json.readLine " 1".toUTF8 with
        | .ok v =>
          (if (ExactJSON.write v).toUTF8 = " 1".toUTF8 then .ok v else .error ⟨0, "not canonical"⟩ :
            Except ExactJSON.ReadError ExactJSON.Value)
        | .error e => .error e) =
        _
    rw [App.Serve.json_readLine, App.Serve.readLine_eq, App.Serve.read_spaced_one]
    dsimp only
    rw [App.Serve.write_one]
    exact ite_eq_right (by decide)
  rw [strict, App.Serve.read_spaced_one] at spelled
  cases spelled

theorem serve_is_jsonrpc_rejects_dataless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.dataless App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  have := h.2.2.2.1 [] (.error ⟨0, "x"⟩) (App.Serve.Calls_error _ _)
  simp only [App.Serve.Machine.dataless, App.Serve.impl, App.Serve.reach, List.foldl_nil] at this
  rw [App.Serve.respondIn_error] at this
  simp [App.Serve.dataless, ExactJSON.RPC.response, ExactJSON.RPC.Error.value,
    ExactJSON.RPC.parseError, App.Serve.tableOf_eq_tableOf_iff, List.lookup] at this

theorem serve_is_jsonrpc_rejects_one_by_one :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.oneByOne App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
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
  have responds := App.Serve.IsJsonRpc.serve_responds h []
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec (App.Serve.Machine.eager App.Serve.impl)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 []
      (.received (.ok (ExactJSON.RPC.request (.integer 1) "sessions/list" (.tableOf []))))
  simp only [App.Serve.Machine.eager, App.Serve.impl, App.Serve.reach, List.foldl_nil] at heard
  unfold App.Serve.Negotiated at heard
  have negotiating :=
    heard.2.1 (fun _ ready => by simp [App.Serve.State.init, App.Serve.State.phase] at ready)
  simp only [App.Serve.eager, App.Serve.request?_request] at negotiating
  have := negotiating _ (List.mem_singleton.mpr rfl)
  simp [App.Serve.Effect.Negotiating, App.Serve.results_response, App.Serve.welcome,
    App.Serve.Welcome.json, ExactJSON.Value.tableOf] at this

theorem serve_is_jsonrpc_rejects_chatty :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec (App.Serve.Machine.chatty App.Serve.impl)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard := h.2.2.2.2.2.1 [] .writable
  simp only [App.Serve.Machine.chatty, App.Serve.impl, App.Serve.reach, List.foldl_nil] at heard
  unfold App.Serve.Negotiated at heard
  have :=
    heard.2.2.2.2.2.1 (.notify "sessions/changed" (.tableOf [])) (by simp [App.Serve.chatty])
      "sessions/changed" (.tableOf []) rfl
  rcases this with ⟨same, -⟩ | ⟨id, names, -⟩
  · exact absurd same (by decide)
  · simp [App.Serve.member?_tableOf] at names

theorem serve_is_jsonrpc_rejects_defaulted :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.defaulted App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have part := h.1.1.view_part (App.Serve.Method.json (.«session/attach» none "x" none))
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
  simp only [App.Serve.Method.json, App.Serve.tableOf_one] at part
  cases part with
  | table members =>
    cases members with
    | keep inner
      _ =>
      simp only [App.Serve.Attaching.json, App.Serve.optional, Option.map_none, Option.map_some,
        Option.toList_none, Option.toList_some, List.nil_append, List.cons_append] at inner
      have := App.Serve.tableOf_part_lookup inner "readOnly" (by simp)
      simp at this
    | drop rest => cases rest

theorem serve_is_jsonrpc_rejects_blind_to_many :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.blindToMany App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  obtain ⟨ms, listed, toList⟩ :=
    App.Serve.tableOf_listed
      [("session/kill", App.Serve.Named.json ⟨"x"⟩), ("session/screen", App.Serve.Named.json ⟨"y"⟩)]
      (ExactJSON.Derive.keysIncrease_cons
        (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
          ExactJSON.Derive.keysIncreaseFrom_nil))
  have killed : (App.Serve.Method.json (.«session/kill» "x")).Part (.table ms) := by
    simp only [App.Serve.Method.json, App.Serve.tableOf_one]
    exact
      .table
        (by
          rw [toList]; exact .keep (ExactJSON.Value.Part.refl _) (.drop .nil))
  have screened : (App.Serve.Method.json (.«session/screen» "y")).Part (.table ms) := by
    simp only [App.Serve.Method.json, App.Serve.tableOf_one]
    exact
      .table
        (by
          rw [toList]; exact .drop (.keep (ExactJSON.Value.Part.refl _) .nil))
  have blind :
    (App.Serve.Method.blindToMany App.Serve.Method.reader).view (.table ms) = .tableOf [] := by
    cases read : App.Serve.Method.reader.fromValue? (.table ms) with
    | error
      e =>
      show
        (match App.Serve.Method.reader.fromValue? (.table ms), ExactJSON.Value.table ms with
          | .error _, .table members =>
            if 2 ≤ members.toList.length then (.tableOf [] : ExactJSON.Value)
            else App.Serve.Method.reader.view (.table ms)
          | _, _ => App.Serve.Method.reader.view (.table ms)) =
          _
      rw [read]
      dsimp only
      rw [toList]
      rfl
    | ok m =>
      have seen := (App.Serve.Method.reader_lawful.fromValue_iff m _).mp read
      have kill := App.Serve.Method.reader_lawful.view_max _ _ killed
      have screen := App.Serve.Method.reader_lawful.view_max _ _ screened
      rw [seen] at kill screen
      obtain ⟨p, written⟩ := m.json_name
      change (App.Serve.Method.json (.«session/kill» "x")).Part (App.Serve.Method.json m) at kill
      change
        (App.Serve.Method.json (.«session/screen» "y")).Part (App.Serve.Method.json m) at screen
      rw [written] at kill screen
      simp only [App.Serve.Method.json] at kill screen
      have named := App.Serve.tableOf_part_lookup kill "session/kill" (by simp)
      have screens := App.Serve.tableOf_part_lookup screen "session/screen" (by simp)
      cases m <;> simp [App.Serve.Method.name, List.lookup] at named screens
  have kept := h.1.1.view_max (.«session/kill» "x") (.table ms) killed
  change
    (App.Serve.Method.json _).Part
      ((App.Serve.Method.blindToMany App.Serve.Method.reader).view _) at kept
  rw [blind] at kept
  simp only [App.Serve.Method.json] at kept
  have := App.Serve.tableOf_part_lookup kept "session/kill" (by simp)
  simp at this

theorem serve_is_jsonrpc_rejects_handshakeless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.handshakeless App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  intro h
  have heard := h.2.2.2.2.2.1 [] .writable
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.selfReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 []
      (.received
        (.ok
          (ExactJSON.RPC.request (.integer 1) "initialize"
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.anyVersion App.Serve.impl App.Serve.json.reader
          Terminal.Mediation.versionNumber App.cli.build)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 []
      (.received
        (.ok
          (ExactJSON.RPC.request (.integer 1) "initialize"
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.ownVersion App.Serve.impl App.Serve.json.reader)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 []
      (.received
        (.ok
          (ExactJSON.RPC.request (.integer 1) "initialize"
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.misasked App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) [] {}])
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
                 watches := [(.integer 2, .stream false {} [] (.near {}))],
                 queue := [.watch (.integer 2)] } :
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.typesAlways App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1
      (App.Serve.cleanHandshake ++ [App.Serve.readOnlyAttachLine, .read (.integer 2) [] {}])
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
             watches := [(.integer 2, .stream true {} [] (.near {}))],
             queue := [.watch (.integer 2)] } :
            App.Serve.StateRec)
          (App.Serve.typing (.integer 3) (.integer 2) "")).2 := by
    simp only [App.Serve.typing, App.Serve.typesAlways, asked]
    simp only [App.Serve.Keys.json, App.Serve.member?_tableOf]
    simp [List.lookup, ExactJSON.RPC.RequestId.value, ExactJSON.RPC.RequestId.of?,
      App.Serve.Base64.decode]
  rcases heard.2.2.2.2.2.2.1 _ typed (.integer 2) none [.input []] (.inl rfl) with ⟨_, _, _, held⟩ |
    ⟨_, _, _, _, _, _, held⟩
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.nullId App.Serve.impl "sessions/subscribe")
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 App.Serve.cleanHandshake
      (.received (.ok (ExactJSON.RPC.notification "sessions/subscribe" (.tableOf []))))
  simp only [App.Serve.Machine.nullId, App.Serve.impl] at heard
  rw [reach_agree _ _ (nullId_handshake "sessions/subscribe" (by decide)),
    App.Serve.reach_cleanHandshake] at heard
  unfold App.Serve.Negotiated at heard
  have opened := heard.2.2.2.2.2.2.2.1 .null
  simp only [App.Serve.nullId, request?_notification, ↓reduceIte] at opened
  rcases opened (App.Serve.subscribe_opens _ .null App.Serve.protocolVersion rfl rfl rfl) with
    held | ⟨v, _, _, _, same, asked⟩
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.listOnce App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard := h.2.2.2.2.2.1 App.Serve.cleanHandshake App.Serve.subscribeLine
  simp only [App.Serve.Machine.listOnce, App.Serve.impl] at heard
  rw [reach_agree _ _ listOnce_handshake, App.Serve.reach_cleanHandshake] at heard
  unfold App.Serve.Negotiated at heard
  have opens := heard.2.2.2.2.2.2.2.2.1 (.integer 2) App.Serve.protocolVersion rfl rfl rfl rfl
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unclosed App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []])
      (.received
        (.ok
          (ExactJSON.RPC.request (.integer 3) "sessions/unsubscribe"
            (App.Serve.Subscription.json ⟨.integer 2⟩))))
  simp only [App.Serve.Machine.unclosed, App.Serve.impl] at heard
  rw [reach_agree _ _ (unclosed_opened _), App.Serve.reach_opened] at heard
  unfold App.Serve.Negotiated at heard
  have closes :=
    heard.2.2.2.2.2.2.2.2.2.1 (.integer 2) (.integer 3) App.Serve.protocolVersion rfl rfl rfl
  simp only [App.Serve.unclosed, App.Serve.Subscription.json, App.Serve.request?_request,
    App.Serve.member?_tableOf] at closes
  change some (ExactJSON.RPC.RequestId.integer 2) = none at closes
  cases closes

theorem serve_is_jsonrpc_rejects_null_watch :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.nullId App.Serve.impl "session/history") Terminal.Mediation.versionNumber
        App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 App.Serve.cleanHandshake
      (.received
        (.ok (ExactJSON.RPC.notification "session/history" (.tableOf [("name", .string "a")]))))
  simp only [App.Serve.Machine.nullId, App.Serve.impl] at heard
  rw [reach_agree _ _ (nullId_handshake "session/history" (by decide)),
    App.Serve.reach_cleanHandshake] at heard
  unfold App.Serve.Negotiated at heard
  have read :
    App.Serve.Method.reader.fromValue?
        (.tableOf [("session/history", .tableOf [("name", .string "a")])]) =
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
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.kept App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have heard :=
    h.2.2.2.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine])
      (.received
        (.ok
          (ExactJSON.RPC.request (.integer 3) "sessions/unsubscribe"
            (App.Serve.Subscription.json ⟨.integer 2⟩))))
  simp only [App.Serve.Machine.kept, App.Serve.impl] at heard
  rw [reach_agree _ _ (kept_attach _), App.Serve.reach_attach] at heard
  unfold App.Serve.Negotiated at heard
  have closes :=
    heard.2.2.2.2.2.2.2.2.2.2.2 (.integer 2) (.integer 3) App.Serve.protocolVersion rfl rfl rfl
  simp only [App.Serve.kept, App.Serve.Subscription.json, App.Serve.request?_request,
    App.Serve.member?_tableOf] at closes
  have still := congrArg Option.isNone closes
  change false = true at still
  cases still

theorem serve_is_jsonrpc_rejects_off_build :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber (App.Cli.offBuild App.cli) := by
  intro h
  have k :=
    h.2.2.2.2.2.2.1 [] (.integer 1)
      { capabilities? := none, clientInfo := { name := "leanvim", version? := none },
        protocolVersion := App.Serve.protocolVersion }
      App.Serve.init_phase (List.mem_singleton.mpr rfl) App.Serve.clientName_leanvim
  simp only [App.Serve.impl, App.Serve.reach, List.foldl_nil] at k
  rw [App.Serve.step_initialize _ _ _ App.Serve.init_phase (List.mem_singleton.mpr rfl)
      App.Serve.clientName_leanvim] at k
  simp [App.Cli.offBuild, App.cli_build, App.Serve.welcome, App.Serve.Welcome.json,
    App.Serve.Welcome.of, App.Serve.Server.json, ExactJSON.RPC.response,
    App.Serve.tableOf_eq_tableOf_iff, List.lookup] at k
  omega

theorem serve_is_jsonrpc_rejects_never_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.neverReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  have init :
    App.Serve.reach App.Serve.State.init (App.Serve.neverReady App.Serve.State.phase App.Serve.step)
        [.received
            (.ok
              (ExactJSON.RPC.request (.integer 1) "initialize"
                ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                   protocolVersion := App.Serve.protocolVersion } :
                    App.Serve.Initialize).json))] =
      ({ stage := .negotiated App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec) := by
    simp only [App.Serve.reach, List.foldl_cons, List.foldl_nil, App.Serve.neverReady,
      App.Serve.init_phase]
    rw [step_leanvim]
  have k :=
    h.2.2.2.2.2.2.2.1
      [.received
          (.ok
            (ExactJSON.RPC.request (.integer 1) "initialize"
              ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                 protocolVersion := App.Serve.protocolVersion } :
                  App.Serve.Initialize).json))]
  simp only [App.Serve.Machine.neverReady, App.Serve.impl] at k
  rw [init, App.Serve.json_reader] at k
  have line :=
    App.Serve.handshake_line
      ({ stage := .negotiated App.Serve.protocolVersion, clientName := "leanvim" } :
        App.Serve.StateRec)
      (ExactJSON.RPC.notification "initialized" (.tableOf [])) none "initialized" (.tableOf [])
      .initialized (request?_notification "initialized" [])
      (App.Serve.Method.reader_json .initialized) rfl
  have k1 :=
    k App.Serve.protocolVersion (ExactJSON.RPC.notification "initialized" (.tableOf []))
      (.tableOf []) rfl (request?_notification "initialized" [])
      (App.Serve.Method.reader_json .initialized)
  simp only [App.Serve.neverReady, line, App.Serve.greet, App.Serve.State.phase] at k1
  simp at k1

theorem serve_is_jsonrpc_rejects_unanswered :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unanswered App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  intro h
  have reached :
    App.Serve.reach App.Serve.State.init (App.Serve.unanswered App.Serve.step)
        (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine]) =
      ({ stage := .ready App.Serve.protocolVersion, clientName := "leanvim",
         open? := some (.integer 2), listing := [.integer 2] } :
        App.Serve.StateRec) := by
    rw [reach_agree _ _ fun s ev mem => ?_, App.Serve.reach_subscribed]
    simp only [List.mem_append, App.Serve.cleanHandshake, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with (rfl | rfl) | rfl <;> rfl
  have k := h.2.2.2.2.2.2.2.2 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine])
  simp only [App.Serve.Machine.unanswered, App.Serve.impl] at k
  rw [reached] at k
  have k1 := k App.Serve.protocolVersion (.integer 2) .done {} rfl (List.mem_singleton_self _)
  simp [App.Serve.unanswered] at k1

theorem serve_is_jsonrpc_rejects_traded :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.traded App.Serve.impl App.Serve.json) Terminal.Mediation.versionNumber
        App.cli := App.Serve.IsJsonRpc.rejects_traded

theorem serve_is_jsonrpc_rejects_unsubscribed_done :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unsubscribedDone App.Serve.impl App.Serve.json)
        Terminal.Mediation.versionNumber App.cli := App.Serve.IsJsonRpc.rejects_unsubscribedDone

theorem serve_is_jsonrpc_rejects_controls_done :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.controlsDone App.Serve.impl App.Serve.json)
        Terminal.Mediation.versionNumber App.cli := App.Serve.IsJsonRpc.rejects_controlsDone

theorem serve_is_jsonrpc_rejects_unsupported_again :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unsupportedAgain App.Serve.impl App.Serve.json.reader)
        Terminal.Mediation.versionNumber App.cli := App.Serve.IsJsonRpc.rejects_unsupportedAgain

theorem serve_is_jsonrpc_rejects_as_alone :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.asAlone App.Serve.impl App.Serve.json) Terminal.Mediation.versionNumber
        App.cli := App.Serve.IsJsonRpc.rejects_asAlone

/-- Bytes that are no newline end no line of `Received.linesAfter`, whatever its cap. -/
private theorem linesAfter_replicate {cap : Nat} {b : UInt8} (hb : b ≠ 10) (rest : List UInt8) :
    ∀ (n : Nat) (held : List UInt8),
      App.Serve.Received.linesAfter cap held (List.replicate n b ++ rest) =
        App.Serve.Received.linesAfter cap (held ++ List.replicate n b) rest := by
  intro n
  induction n with
  | zero =>
    intro held; simp
  | succ n ih =>
    intro held
    rw [List.replicate_succ, List.cons_append, App.Serve.Received.linesAfter, ite_eq_right hb, ih]
    simp

/-- Bytes that are no newline end no line of `Received.cut`. -/
private theorem cut_replicate (as : List UInt8 → App.Serve.Received) {b : UInt8} (hb : b ≠ 10)
    (rest : List UInt8) :
    ∀ (n : Nat) (held : List UInt8),
      App.Serve.Received.cut as held (List.replicate n b ++ rest) =
        App.Serve.Received.cut as (held ++ List.replicate n b) rest := by
  intro n
  induction n with
  | zero =>
    intro held; simp
  | succ n ih =>
    intro held
    rw [List.replicate_succ, List.cons_append, App.Serve.Received.cut, ite_eq_right hb, ih]
    simp

/-- Bytes that are no newline end no line of `Received.cutStuck`. -/
private theorem cutStuck_replicate (over : Bool) {b : UInt8} (hb : b ≠ 10) (rest : List UInt8) :
    ∀ (n : Nat) (held : List UInt8),
      App.Serve.Received.cutStuck over held (List.replicate n b ++ rest) =
        App.Serve.Received.cutStuck over (held ++ List.replicate n b) rest := by
  intro n
  induction n with
  | zero =>
    intro held; simp
  | succ n ih =>
    intro held
    rw [List.replicate_succ, List.cons_append, App.Serve.Received.cutStuck, ite_eq_right hb, ih]
    simp

theorem serve_is_jsonrpc_rejects_unlined :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.unlined App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines : ([] : List App.Serve.Received) = [.text []] := (h.2.2.1 [[10]]).1
  simp at lines

theorem serve_is_jsonrpc_rejects_hasty :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.hasty App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines : [App.Serve.Received.text [0x31], .text [], .text []] = [.text [0x31]] :=
    (h.2.2.1 [[0x31], [10]]).1
  simp at lines

theorem serve_is_jsonrpc_rejects_forgetful :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.forgetful App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines : [App.Serve.Received.text []] = [.text [0x31]] := (h.2.2.1 [[0x31], [10]]).1
  simp at lines

theorem serve_is_jsonrpc_rejects_with_newline :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.withNewline App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines : [App.Serve.Received.text [10]] = [.text []] := (h.2.2.1 [[10]]).1
  simp at lines

theorem serve_is_jsonrpc_rejects_uncapped :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.uncapped App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines := (h.2.2.1 [List.replicate (App.Serve.lineCap + 1) 32 ++ [10]]).1
  simp only [App.Serve.Received.lines, App.Serve.Received.linesAt, List.flatten_cons,
    List.flatten_nil, List.append_nil] at lines
  rw [linesAfter_replicate (by decide), List.nil_append] at lines
  change
    (App.Serve.Received.cut .text [] (List.replicate (App.Serve.lineCap + 1) 32 ++ [10])).2 ++ [] =
      _ at lines
  rw [cut_replicate _ (by decide), List.nil_append] at lines
  simp [App.Serve.Received.cut, App.Serve.Received.linesAfter, App.Serve.Received.ofLineAt] at lines

theorem serve_is_jsonrpc_rejects_cap_short :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.capShort App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines := (h.2.2.1 [List.replicate App.Serve.lineCap 32 ++ [10]]).1
  simp only [App.Serve.Received.lines, App.Serve.Received.linesAt, List.flatten_cons,
    List.flatten_nil, List.append_nil] at lines
  rw [linesAfter_replicate (by decide), List.nil_append] at lines
  change
    (App.Serve.Received.cut _ [] (List.replicate App.Serve.lineCap 32 ++ [10])).2 ++ [] = _ at lines
  rw [cut_replicate _ (by decide), List.nil_append] at lines
  simp [App.Serve.Received.cut, App.Serve.Received.linesAfter, App.Serve.Received.ofLineAt] at lines

theorem serve_is_jsonrpc_rejects_stuck_over :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.stuckOver App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have lines := (h.2.2.1 [List.replicate (App.Serve.lineCap + 1) 32 ++ [10, 10]]).1
  simp only [App.Serve.Received.lines, App.Serve.Received.linesAt, List.flatten_cons,
    List.flatten_nil, List.append_nil] at lines
  rw [linesAfter_replicate (by decide), List.nil_append] at lines
  change
    (App.Serve.Received.cutStuck false []
            (List.replicate (App.Serve.lineCap + 1) 32 ++ [10, 10])).2 ++
        [] =
      _ at lines
  rw [cutStuck_replicate _ (by decide), List.nil_append] at lines
  simp [App.Serve.Received.cutStuck, App.Serve.Received.linesAfter,
    App.Serve.Received.ofLineAt] at lines

/-- Spaces end no line of `Received.cut`, which holds them after what it held. -/
private theorem cut_spaces (n : Nat) (held : List UInt8) :
    (App.Serve.Received.cut App.Serve.Received.ofLine held (List.replicate n 32)).1 =
      held ++ List.replicate n 32 := by
  have spaces := cut_replicate App.Serve.Received.ofLine (b := 32) (by decide) [] n held
  rw [List.append_nil] at spaces
  rw [spaces]
  rfl

/-- The hoarding reader holds, after one chunk, what `Received.cut` holds of it. -/
private theorem hoarding_run_one (bytes : List UInt8) :
    ((App.Serve.Json.hoarding App.Serve.json).run (App.Serve.Json.hoarding App.Serve.json).start
          [bytes]).1 =
      (App.Serve.Received.cut App.Serve.Received.ofLine [] bytes).1 := rfl

/-- The hoarding reader holds, after bytes, what `Received.cut` holds of them. -/
private theorem hoarding_feed (bytes : List UInt8) :
    ((App.Serve.Json.hoarding App.Serve.json).feed (App.Serve.Json.hoarding App.Serve.json).start
          bytes).1 =
      (App.Serve.Received.cut App.Serve.Received.ofLine [] bytes).1 := rfl

theorem serve_is_jsonrpc_rejects_hoarding :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.hoarding App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have same := congrArg List.length (h.2.2.1 [List.replicate (App.Serve.lineCap + 2) 32]).2
  have kept :
    App.Serve.Received.held [List.replicate (App.Serve.lineCap + 2) (32 : UInt8)].flatten =
      List.replicate (App.Serve.lineCap + 1) 32 := by
    rw [List.flatten_cons, List.flatten_nil, List.append_nil, App.Serve.Received.held,
      App.Serve.Received.heldAt, App.Serve.heldAfter_free (by simp), List.nil_append,
      List.take_replicate]
    congr 1
  rw [hoarding_run_one, hoarding_feed, kept, cut_spaces, cut_spaces, List.nil_append,
    List.nil_append, List.length_replicate, List.length_replicate] at same
  omega

/-- What a call sees of an object under `views`, under a key: the first of its members under that
key that `views` sees, as it sees it. -/
private theorem get?_keepWith (views : List (String × (ExactJSON.Value → ExactJSON.Value)))
    (ms : ExactJSON.Members none) (k : String) :
    (ExactJSON.Value.keepWith views (.table ms)).get? k =
      (ms.toList.filterMap fun (key, v) => (List.lookup key views).map fun f => (key, f v)).lookup
        k := by
  show (ExactJSON.Members.ofSorted none _).toList.lookup k = _
  rw [ExactJSON.Value.keepWith_members]

/-- An object's member under a key is the first of its members under that key. -/
private theorem get?_table (ms : ExactJSON.Members none) (k : String) :
    (ExactJSON.Value.table ms).get? k = ms.toList.lookup k := rfl

/-- A text shows as itself. -/
private theorem toString_text (s : String) : toString s = s := rfl

theorem serve_is_jsonrpc_rejects_exact_calls :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.exactCalls App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  obtain ⟨ms, listed, toList⟩ :=
    App.Serve.tableOf_listed [("name", .string "x"), ("zz", .integer 1)]
      (ExactJSON.Derive.keysIncrease_cons
        (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
          ExactJSON.Derive.keysIncreaseFrom_nil))
  have seen := congrFun h.1.2.1 (.tableOf [("session/kill", .table ms)])
  change ExactJSON.Value.tableOf [("session/kill", .table ms)] = _ at seen
  rw [App.Serve.tableOf_one] at seen
  have zz := congrArg (fun w => (w.get? "session/kill").bind (·.get? "zz")) seen
  simp [App.Serve.Params.callView, App.Serve.Params.view, get?_keepWith, get?_table,
    ExactJSON.Members.toList, toList, App.Serve.Method.params, App.Serve.Params.Member.must,
    App.Serve.Params.Member.may, App.Serve.Params.Member.table, List.lookup] at zz

theorem serve_is_jsonrpc_rejects_blind_to_arrays :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.blindToArrays App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  have seen := congrFun h.1.2.1 (.tableOf [("session/kill", .array #[])])
  rw [App.Serve.tableOf_one] at seen
  change ExactJSON.Value.tableOf [] = _ at seen
  have killed := congrArg (·.get? "session/kill") seen
  simp [ExactJSON.get?_tableOf, App.Serve.Params.callView, get?_keepWith, ExactJSON.Members.toList,
    App.Serve.Method.params, List.lookup] at killed

theorem serve_is_jsonrpc_rejects_forgiving :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.forgiving App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  obtain ⟨ms, listed, toList⟩ :=
    App.Serve.tableOf_listed [("name", .string "x"), ("readOnly", .string "yes")]
      (ExactJSON.Derive.keysIncrease_cons
        (ExactJSON.Derive.keysIncreaseFrom_cons (ExactJSON.Derive.string_lt rfl)
          ExactJSON.Derive.keysIncreaseFrom_nil))
  have seen := congrFun h.1.2.1 (.tableOf [("session/attach", .table ms)])
  rw [App.Serve.tableOf_one] at seen
  change App.Serve.Method.reader.view (App.Serve.Method.forgive _) = _ at seen
  rw [App.Serve.Method.reader_view] at seen
  have kept := congrArg (fun w => (w.get? "session/attach").bind (·.get? "readOnly")) seen
  simp [App.Serve.Method.forgive, toList, App.Serve.tableOf_one, App.Serve.Params.callView,
    App.Serve.Params.view, get?_keepWith, ExactJSON.Members.toList, App.Serve.Method.params,
    App.Serve.Params.Member.must, App.Serve.Params.Member.may, App.Serve.Params.Member.table,
    App.Serve.Params.flag, List.lookup] at kept

/-- `serve` refuses a `session/kill` that names no session. -/
private theorem kill_nameless :
    "session/kill" ∈ App.Serve.Method.params.map (·.1) ∧
      ∃ e,
        App.Serve.Method.reader.fromValue? (.tableOf [("session/kill", .tableOf [])]) =
          .error e := by
  have member : "session/kill" ∈ App.Serve.Method.params.map (·.1) := by
    simp [App.Serve.Method.params]
  refine ⟨member, ?_⟩
  have some := App.Serve.Method.reason_isSome member (.tableOf [])
  have why :
    (App.Serve.Params.callWhy App.Serve.Method.params "session/kill" (.tableOf [])).isSome =
      true := by
    simp [App.Serve.Params.callWhy, App.Serve.Method.params, App.Serve.Params.why,
      App.Serve.tableOf_nil, ExactJSON.Members.toList, App.Serve.Params.Member.must, List.lookup]
  rw [why] at some
  cases read :
    (ExactJSON.fromValue? (ExactJSON.Value.tableOf [("session/kill", ExactJSON.Value.tableOf [])]) :
      Except String App.Serve.Method) with
  | ok m =>
    rw [read] at some
    cases some
  | error
    e =>
    refine ⟨App.Serve.Method.refusal (.tableOf [("session/kill", .tableOf [])]) e, ?_⟩
    show Except.mapError _ (ExactJSON.fromValue? _ : Except String App.Serve.Method) = _
    rw [read]
    rfl

theorem serve_is_jsonrpc_rejects_reasonless :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.saying "" App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  obtain ⟨member, e, refused⟩ := kill_nameless
  have said :=
    h.1.2.2 "session/kill" (.tableOf []) "" member
      (show Except.mapError _ (App.Serve.Method.reader.fromValue? _) = _ by
        rw [refused]; rfl)
  simp [App.Serve.Params.callWhy, App.Serve.Method.params, App.Serve.Params.why,
    App.Serve.tableOf_nil, ExactJSON.Members.toList, App.Serve.Params.Member.must, List.lookup,
    toString_text, ExactJSON.stringText, ExactJSON.escapeChar, ExactJSON.mustEscape,
    String.join] at said

theorem serve_is_jsonrpc_rejects_vague :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.saying "Invalid params" App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  intro h
  obtain ⟨member, e, refused⟩ := kill_nameless
  have said :=
    h.1.2.2 "session/kill" (.tableOf []) "Invalid params" member
      (show Except.mapError _ (App.Serve.Method.reader.fromValue? _) = _ by
        rw [refused]; rfl)
  simp [App.Serve.Params.callWhy, App.Serve.Method.params, App.Serve.Params.why,
    App.Serve.tableOf_nil, ExactJSON.Members.toList, App.Serve.Params.Member.must, List.lookup,
    toString_text, ExactJSON.stringText, ExactJSON.escapeChar, ExactJSON.mustEscape,
    String.join] at said

theorem serve_is_jsonrpc_rejects_forgets_amid :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.forgetsAmid App.Serve.impl) Terminal.Mediation.versionNumber App.cli :=
  App.Serve.IsJsonRpc.rejects_forgetsAmid

theorem serve_is_jsonrpc_rejects_unpipelined :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unpipelined App.Serve.impl) Terminal.Mediation.versionNumber App.cli :=
  App.Serve.IsJsonRpc.rejects_unpipelined

theorem serve_is_jsonrpc_rejects_exits_at_end :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.exitsAtEnd App.Serve.impl) Terminal.Mediation.versionNumber App.cli :=
  App.Serve.IsJsonRpc.rejects_exitsAtEnd

theorem serve_is_jsonrpc_rejects_frozen :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec (App.Serve.Machine.frozen App.Serve.impl)
        Terminal.Mediation.versionNumber App.cli := by
  intro h
  have k :=
    (h.2.2.2.2.2.2.1 [] (.integer 1)
        { capabilities? := none, clientInfo := { name := "leanvim", version? := none },
          protocolVersion := App.Serve.protocolVersion }
        App.Serve.init_phase (List.mem_singleton.mpr rfl) App.Serve.clientName_leanvim).2
  simp [App.Serve.Machine.frozen, App.Serve.frozen, App.Serve.impl, App.Serve.reach,
    App.Serve.init_phase] at k

theorem subscriptions_exact :
    App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
      App.Serve.screen App.Serve.remote App.Serve.peer Session.impl :=
  App.Serve.subscriptions_exact_holds

theorem subscriptions_exact_rejects_untrimmed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untrimmed App.Serve.screen
          (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow))
        App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have := (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).1
  simp only [App.Serve.Screener.untrimmed] at this
  rw [App.Serve.untrimmed_init_one, App.Serve.screenText_init_one] at this
  simp at this

theorem subscriptions_exact_rejects_uncounted :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.uncounted App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.historyLine])
  simp only [App.Serve.Machine.uncounted, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.uncounted App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_history] at held
  let screen : App.Serve.Screen := { lines := [], cursor := ⟨0, 0, true⟩, title := "" }
  obtain ⟨-, ⟨kept, holds, masks⟩, -⟩ :=
    ((held App.Serve.protocolVersion rfl).1 (.integer 2) {} screen { tail := [], dropped := 1 }
          .done {}).1
      rfl
  simp [App.Serve.uncounted, App.Serve.step, App.Serve.watched, App.Serve.State.phase,
    App.Serve.State.watching, App.Serve.State.setWatch, App.Serve.Log.append] at holds
  cases holds
  simp [App.Serve.Log.reads, App.Serve.Log.Masks] at masks

theorem subscriptions_exact_rejects_unpainted :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unpainted App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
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
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unframed App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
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
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json
        (App.Cli.doneAnyway App.cli) App.Serve.screen App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) [] {}])
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_stream] at held
  obtain ⟨_, _, _, _, ⟨params, last, _, closedIs⟩, _⟩ :=
    ((held App.Serve.protocolVersion rfl).2.1 (.integer 2) {} [] [] [] .missing {} false none
          (.near {})).2
      rfl
  simp [App.Serve.State.watching, App.Serve.step, App.Serve.unwatched,
    App.Serve.State.phase] at last
  subst last
  rw [App.Serve.Output.update_closing] at closedIs
  have same := congrArg (App.Serve.member? "answer") (Option.some.inj closedIs)
  rw [App.Serve.Result.json_answer, App.Serve.Result.json_answer] at same
  simp [App.Cli.doneAnyway, App.Serve.closedResult, App.Serve.answered, App.Serve.endResult,
    App.Serve.Result.of, App.Serve.doneAnyway, App.Api.answer, App.Api.Found.answer,
    App.Serve.answerName] at same

theorem subscriptions_exact_rejects_every_line :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyLine App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  let line : App.Serve.Line := { text := [], spans := [] }
  let screen : App.Serve.Screen := { lines := [line], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    ((held App.Serve.protocolVersion rfl).2.2.1 (.integer 1) screen screen screen {} .done {}).2.2
  have :=
    (exact.2.2.2.1 0 line).mp
      (by simp [App.Serve.Screener.everyLine, App.Serve.Screen.everyLine, screen])
  simp [screen] at this

theorem subscriptions_exact_rejects_first_change :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstChange App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  let before : App.Serve.Line := { text := [], spans := [] }
  let after : App.Serve.Line := { text := [0x41], spans := [] }
  let told : App.Serve.Screen := { lines := [before, before], cursor := ⟨0, 0, true⟩, title := "" }
  let latest : App.Serve.Screen := { lines := [after, after], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    ((held App.Serve.protocolVersion rfl).2.2.1 (.integer 1) told latest latest {} .done {}).2.2
  have := exact.1 1
  simp [App.Serve.Screener.firstChange, App.Serve.Screen.View.line, App.Serve.Screen.firstChange,
    told, latest, before, after, List.lookup] at this

theorem subscriptions_exact_rejects_chatty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.chatty App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []])
  simp only [App.Serve.Machine.chatty, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.chatty App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_opened] at held
  have := ((held App.Serve.protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).1
  simp [App.Serve.chatty, App.Serve.changes, App.Serve.removed] at this

theorem subscriptions_exact_rejects_queued :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.queued App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.subscribeLine, .opened (.integer 2) []])
  simp only [App.Serve.Machine.queued, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.queued App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_opened] at held
  have :=
    ((held App.Serve.protocolVersion rfl).2.2.2.2.2.2.2 (.integer 2) [] [] rfl rfl rfl).2.2.2.2.2 []
  simp [App.Serve.queued] at this

theorem subscriptions_exact_rejects_keep_all :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepAll App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have := (h.2.2.2.2.2.2.2.1 (α := Unit) 0 [()]).1
  simp [App.Serve.Screener.keepAll, App.Serve.Log.keepAll] at this

theorem subscriptions_exact_rejects_undecoded :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.undecoded App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.relays_rejects_undecoded h.2.2.2.2.2.1

theorem subscriptions_exact_rejects_output_request :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.outputRequest App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.relays_rejects_outputRequest h.2.2.2.2.2.1

theorem subscriptions_exact_rejects_unmarked :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmarked App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_unmarked h.2.1

theorem subscriptions_exact_rejects_spelled_shadow :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.spelledShadow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_spelledShadow h.2.1

theorem subscriptions_exact_rejects_every_row :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyRow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  exact App.Serve.table_follows_rejects_everyRow _ (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_first_row :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstRow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  exact App.Serve.table_follows_rejects_firstRow _ (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_kept_rows :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepsRows App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  have held := h.2.2.1 App.Serve.cleanHandshake
  simp only [App.Serve.impl] at held
  rw [App.Serve.reach_cleanHandshake] at held
  exact App.Serve.table_follows_rejects_keepsRows _ (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_gridless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.gridless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held := h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.tableLine])
  simp only [App.Serve.Machine.gridless, App.Serve.impl] at held
  rw [App.Serve.reach_heard (f := App.Serve.Table.gridless App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) (fun _ _ _ => rfl) _ rfl,
    App.Serve.reach_tabling] at held
  exact
    App.Serve.table_follows_rejects_gridless _ App.Serve.protocolVersion rfl (.integer 2) false none
      {} (by simp [App.Serve.State.watching]) (held App.Serve.protocolVersion rfl).2.2.2.1

theorem subscriptions_exact_rejects_unrelayed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unrelayed App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) [] {}])
  simp only [App.Serve.Machine.unrelayed, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.unrelayed App.Serve.step) (g := App.Serve.step) _
      (fun _ _ => rfl) _,
    App.Serve.reach_stream] at held
  exact
    App.Serve.controls_reach_rejects_unrelayed _ (.integer 2) (.stream false {} [] (.near {}))
      (by simp [App.Serve.State.watching]) rfl rfl (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_types_always :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.typesAlways App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.readOnlyAttachLine, .read (.integer 2) [] {}])
  simp only [App.Serve.Machine.typesAlways, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.typesAlways App.Serve.step) (g := App.Serve.step) _
      (App.Serve.typesAlways_state App.Serve.step) _,
    App.Serve.reach_readOnlyStream] at held
  exact
    App.Serve.controls_reach_rejects_typesAlways _
      (by simp [App.Serve.State.watching, App.Serve.Watch.converses])
      (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_hasty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.hasty App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  obtain ⟨host, named⟩ := App.Serve.targetHost_ah
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.farAttachLine, .read (.integer 2) [] {}])
  simp only [App.Serve.Machine.hasty, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.hasty App.Serve.json.result App.Serve.step) (g :=
      App.Serve.step) _ (fun _ _ => rfl) _,
    App.Serve.reach_farStream host named] at held
  exact
    App.Serve.controls_reach_rejects_hasty _ _ (.integer 2) (.stream false {} [] (.far { host }))
      { host } (by simp [App.Serve.State.watching]) rfl rfl (by simp [App.Serve.awaitCap])
      (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_written :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.written App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1 (App.Serve.cleanHandshake ++ [App.Serve.attachLine, .read (.integer 2) [] {}])
  simp only [App.Serve.Machine.written, App.Serve.impl] at held
  rw [App.Serve.reach_states (f := App.Serve.written App.Serve.json.result App.Serve.step) (g :=
      App.Serve.step) _ (fun _ _ => rfl) _,
    App.Serve.reach_stream] at held
  exact
    App.Serve.controls_reach_rejects_written _ _ (.integer 2) (.stream false {} [] (.near {}))
      (by simp [App.Serve.State.watching]) rfl rfl (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_early :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.early App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.attachLine, .read (.integer 2) [] {},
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
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.dropsConfirmed App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.attachLine, .read (.integer 2) [] {},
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
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.keylessDropped App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.attachLine, .read (.integer 2) [] {},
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
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.agreeable App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  obtain ⟨host, named⟩ := App.Serve.targetHost_ah
  have held :=
    h.2.2.1
      (App.Serve.cleanHandshake ++
        [App.Serve.farAttachLine, .read (.integer 2) [] {},
          App.Serve.sizing (.integer 3) (.integer 2) 1 1])
  simp only [App.Serve.Machine.agreeable, App.Serve.impl] at held
  rw [App.Serve.reach_agreeable _ _ _ _ rfl, App.Serve.reach_farSized host named] at held
  exact
    App.Serve.controls_reach_rejects_agreeable _ _ (.integer 2)
      (.stream false {} [] (.far { host, awaiting := [{ asker := .integer 3, owed := 1 }] }))
      { host, awaiting := [{ asker := .integer 3, owed := 1 }] }
      (by simp [App.Serve.State.watching]) rfl rfl (held App.Serve.protocolVersion rfl).2.2.2.2.1

theorem subscriptions_exact_rejects_frames_first :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.framesFirst App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_framesFirst h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_typist :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.typist App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_typist h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_eager :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.eager App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_eager h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_late_parser :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.lateParser App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_lateParser h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_bottomless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bottomless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_bottomless (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.1

theorem subscriptions_exact_rejects_newlined :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.newlined App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Line.rejects_newlined (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.2.1

theorem subscriptions_exact_rejects_trailing_pens :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.trailingPens App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Line.rejects_trailingPens (h.1 (Vt.Vt.init 1 1) #[{}] (.init 1 1)).2.2.2.1

theorem subscriptions_exact_rejects_empty_run :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptyRun App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Line.rejects_emptyRun (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.2.2.2.1.1

theorem subscriptions_exact_rejects_unmerged :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmerged App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact
    App.Serve.Line.rejects_unmerged
      (h.1 (Vt.Vt.init 1 1) #[{ base := 'a' }, { base := 'a' }] (.init 1 1)).2.2.2.2.1.2

theorem subscriptions_exact_rejects_one_based :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.oneBased App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_oneBased _ (h.1 (Vt.Vt.init 1 1) #[] (.init 1 1)).2.2.2.2.2.1

theorem subscriptions_exact_rejects_untitled :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitled App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact
    App.Serve.Screen.rejects_untitled
      (h.1 ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) #[]
          (Vt.Live.feed (.init 1 1) _ : Vt.LiveReachableVt _)).2.2.2.2.2.2

theorem subscriptions_exact_rejects_transposed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.transposed App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_transposed h.2.1

theorem subscriptions_exact_rejects_penless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.penless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_penless h.2.1

theorem subscriptions_exact_rejects_empty_span :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptySpan App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_emptySpan h.2.1

theorem subscriptions_exact_rejects_cell_runs :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cellRuns App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_cellRuns h.2.1

theorem subscriptions_exact_rejects_held_size :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.heldSize App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_heldSize h.2.1

theorem subscriptions_exact_rejects_cursor_room :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cursorRoom App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_cursorRoom h.2.1

theorem subscriptions_exact_rejects_clears_below :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.clearsBelow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_clearsBelow h.2.1

theorem subscriptions_exact_rejects_shifted_bits :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.shiftedBits App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_shiftedBits h.2.1

theorem subscriptions_exact_rejects_bare_blanks :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bareBlanks App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_bareBlanks h.2.1

theorem subscriptions_exact_rejects_added_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.addedTwice App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_addedTwice (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_never_removes :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.neverRemoves App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_neverRemoves (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_removed_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.removedTwice App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_removedTwice (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_always_cursor :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysCursor App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_alwaysCursor (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_always_title :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysTitle App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Screen.rejects_alwaysTitle (App.Serve.SubscriptionsExact.changes_exact h)

theorem subscriptions_exact_rejects_zero_based :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.zeroBased App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.table_follows_rejects_zeroBased _ (App.Serve.SubscriptionsExact.follows_ready h)

theorem subscriptions_exact_rejects_untitled_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitledFrames App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.table_follows_rejects_untitled _ (App.Serve.SubscriptionsExact.follows_ready h)

theorem subscriptions_exact_rejects_rows_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.rowsTwice App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.table_follows_rejects_rowsTwice _ (App.Serve.SubscriptionsExact.follows_ready h)

theorem subscriptions_exact_rejects_unsplit :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.unsplit App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.relays_rejects_unsplit h.2.2.2.2.2.1

theorem subscriptions_exact_rejects_endless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.endless App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.relays_rejects_endless h.2.2.2.2.2.1

theorem subscriptions_exact_rejects_unnamed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.unnamed App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.relays_rejects_unnamed h.2.2.2.2.2.1

theorem subscriptions_exact_rejects_text_keys :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.textKeys App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.relays_rejects_textKeys h.2.2.2.2.2.1

theorem subscriptions_exact_rejects_tableless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.tableless App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_tableless (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_fresh_grids :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.freshGrids App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_freshGrids (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_uncapped_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.uncappedFrames App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_uncappedFrames (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_quiet_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.quietFrames App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_quietFrames (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_any_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.anyTable App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_anyTable (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_endless_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.endlessTable App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_endlessTable (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_table_only :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.tableOnly App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_tableOnly (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_uncounted_log :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.uncountedLog App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Log.rejects_uncounted (h.2.2.2.2.2.2.2.1 (α := Unit) 0 [()]).2.1

theorem subscriptions_exact_rejects_history_shown :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.historyShown App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_historyShown h

theorem subscriptions_exact_rejects_history_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_history h

theorem subscriptions_exact_rejects_kept_history_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .look .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_look_history h

theorem subscriptions_exact_rejects_drops_unsent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.dropsUnsent App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_dropsUnsent h

theorem subscriptions_exact_rejects_kept_history_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_history h

theorem subscriptions_exact_rejects_unopened_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unopenedUpdate App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unopenedUpdate h

theorem subscriptions_exact_rejects_kept_unopened_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .attaching App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_attaching h

theorem subscriptions_exact_rejects_framing_ignored :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.framingIgnored App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_framingIgnored h

theorem subscriptions_exact_rejects_silent_reads :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.silentReads App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_silentReads h

theorem subscriptions_exact_rejects_kept_stream_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .read .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_read_stream h

theorem subscriptions_exact_rejects_notifies_first :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.notifiesFirst App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_notifiesFirst h

theorem subscriptions_exact_rejects_lossy :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.lossy App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lossy h

theorem subscriptions_exact_rejects_empty_output :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.emptyOutput App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_emptyOutput h

theorem subscriptions_exact_rejects_holds_updates :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.holdsUpdates App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_holdsUpdates h

theorem subscriptions_exact_rejects_kept_stream_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_stream h

theorem subscriptions_exact_rejects_kept_stream_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_stream h

theorem subscriptions_exact_rejects_screen_unshown :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.screenUnshown App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_screenUnshown h

theorem subscriptions_exact_rejects_kept_asked_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .look .asked App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_look_asked h

theorem subscriptions_exact_rejects_screen_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .screen App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_screen h

theorem subscriptions_exact_rejects_screen_flushed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookFlushes .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookFlushes_screen h

theorem subscriptions_exact_rejects_chatty_screen :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.chattyScreen App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_chattyScreen h

theorem subscriptions_exact_rejects_kept_screen_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_screen h

theorem subscriptions_exact_rejects_tells_once :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.tellsOnce App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_tellsOnce h

theorem subscriptions_exact_rejects_retells :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.retells App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_retells h

theorem subscriptions_exact_rejects_forgets_latest :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.forgetsLatest App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_forgetsLatest h

theorem subscriptions_exact_rejects_opening_notifies :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.openingNotifies App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_openingNotifies h

theorem subscriptions_exact_rejects_opens_once :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.opensOnce App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_opensOnce h

theorem subscriptions_exact_rejects_opened_empty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.openedEmpty App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_openedEmpty h

theorem subscriptions_exact_rejects_closes_when_empty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.closesWhenEmpty App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_closesWhenEmpty h

theorem subscriptions_exact_rejects_forgets_on_answer :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.forgetsOnAnswer App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_forgetsOnAnswer h

theorem subscriptions_exact_rejects_subscribed_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.subscribedAtStart App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_subscribedAtStart h

theorem subscriptions_exact_rejects_watched_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.watchedAtStart App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_watchedAtStart h

theorem subscriptions_exact_rejects_told_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.toldAtStart App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_toldAtStart h

theorem subscriptions_exact_rejects_latest_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.latestAtStart App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_latestAtStart h

theorem subscriptions_exact_rejects_told_on_open :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.toldOnOpen App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_toldOnOpen h

theorem subscriptions_exact_rejects_writes_untold :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.writesUntold App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_writesUntold h

theorem subscriptions_exact_rejects_samples_loud :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.samplesLoud App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_samplesLoud h

theorem subscriptions_exact_rejects_drops_watch_on_answer :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.dropsWatchOnAnswer App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_dropsWatchOnAnswer h

theorem subscriptions_exact_rejects_answers_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.answersFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersFree h

theorem subscriptions_exact_rejects_performs_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.performsFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_performsFree h

theorem subscriptions_exact_rejects_screens_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.screensFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_screensFree h

theorem subscriptions_exact_rejects_responds_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.respondsFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_respondsFree h

theorem subscriptions_exact_rejects_replies_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.repliesFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_repliesFree h

theorem subscriptions_exact_rejects_relays_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.relaysFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_relaysFree h

theorem subscriptions_exact_rejects_answers_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.answersEnd App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersEnd h

theorem subscriptions_exact_rejects_answers_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.answersLook App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersLook h

theorem subscriptions_exact_rejects_notifies_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.notifiesRead App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_notifiesRead h

theorem subscriptions_exact_rejects_answers_detach :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersDetach App.Serve.impl App.Serve.json.reader) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersDetach h

theorem subscriptions_exact_rejects_relays_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.relaysTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_relaysTwice h

theorem subscriptions_exact_rejects_answers_unsubscribe_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersUnsubscribeTwice App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersUnsubscribeTwice h

theorem subscriptions_exact_rejects_settles_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.settlesTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_settlesTwice h

theorem subscriptions_exact_rejects_ends_asked_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.endsAskedTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_endsAskedTwice h

theorem subscriptions_exact_rejects_closes_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.closesTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_closesTwice h

theorem subscriptions_exact_rejects_subscribes_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.subscribesTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_subscribesTwice h

theorem subscriptions_exact_rejects_sends_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.sendsTwice App.Serve.impl App.Serve.json.reader) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_sendsTwice h

theorem subscriptions_exact_rejects_performs_as :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.performsAs App.Serve.impl (.kill "b")) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_performsAs h

theorem subscriptions_exact_rejects_sampled_told :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.sampledTold App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_sampledTold h

theorem subscriptions_exact_rejects_first_listing_only :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.firstListingOnly App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_firstListingOnly h

theorem subscriptions_exact_rejects_table_as_attach :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.tableAsAttach App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_tableAsAttach h

theorem subscriptions_exact_rejects_tabling_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_tabling h

theorem subscriptions_exact_rejects_tabling_flushed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookFlushes .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookFlushes_tabling h

theorem subscriptions_exact_rejects_tabling_read_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .read .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_read_tabling h

theorem subscriptions_exact_rejects_kept_tabling_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .read .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_read_tabling h

theorem subscriptions_exact_rejects_parted_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.partedLook App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_partedLook h

theorem subscriptions_exact_rejects_tabling_parting_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .parting .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_parting_tabling h

theorem subscriptions_exact_rejects_kept_tabling_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .parting .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_parting_tabling h

theorem subscriptions_exact_rejects_muted_tabling_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_tabling h

theorem subscriptions_exact_rejects_kept_tabling_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_tabling h

theorem subscriptions_exact_rejects_table_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .table App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_lookSends_table h

theorem subscriptions_exact_rejects_kept_table_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .look .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_look_table h

theorem subscriptions_exact_rejects_break_unsettled :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.breakUnsettled App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_breakUnsettled h

theorem subscriptions_exact_rejects_table_framing_ignored :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.tableFramingIgnored App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_tableFramingIgnored h

theorem subscriptions_exact_rejects_muted_table_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .read .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_read_table h

theorem subscriptions_exact_rejects_kept_table_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .read .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_read_table h

theorem subscriptions_exact_rejects_muted_table_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .parting .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_parting_table h

theorem subscriptions_exact_rejects_kept_table_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .parting .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_parting_table h

theorem subscriptions_exact_rejects_parted_to_told :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.partedToTold App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_partedToTold h

theorem subscriptions_exact_rejects_muted_table_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .flush .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_flush_table h

theorem subscriptions_exact_rejects_kept_table_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_flush_table h

theorem subscriptions_exact_rejects_muted_table_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_table h

theorem subscriptions_exact_rejects_kept_table_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_table h

theorem subscriptions_exact_rejects_kept_table_input :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .input .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_input_table h

theorem subscriptions_exact_rejects_muted_stream_input :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .input .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_input_stream h

theorem subscriptions_exact_rejects_muted_unopened_input :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .input .attaching App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_input_attaching h

theorem subscriptions_exact_rejects_kept_table_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .resize .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_resize_table h

theorem subscriptions_exact_rejects_muted_table_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_table h

theorem subscriptions_exact_rejects_kept_stream_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .resize .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_resize_stream h

theorem subscriptions_exact_rejects_muted_stream_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_stream h

theorem subscriptions_exact_rejects_stream_resize_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .resize .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_resize_stream h

theorem subscriptions_exact_rejects_muted_unopened_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .attaching App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_attaching h

theorem subscriptions_exact_rejects_muted_tabling_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_resize_tabling h

theorem subscriptions_exact_rejects_muted_stream_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .parting .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_parting_stream h

theorem subscriptions_exact_rejects_parted_ends :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.partedEnds App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_partedEnds h

theorem subscriptions_exact_rejects_kept_stream_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .parting .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_parting_stream h

theorem subscriptions_exact_rejects_kept_stream_reply :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .reply .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_reply_stream h

theorem subscriptions_exact_rejects_stream_reply_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .reply .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_answersOn_reply_stream h

theorem subscriptions_exact_rejects_hostless_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.hostless .table App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_hostless_table h

theorem subscriptions_exact_rejects_hostless_attach :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.hostless .attach App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_hostless_attach h

theorem subscriptions_exact_rejects_writable_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.startsWritable .table App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_writableTable h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_writable_state :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.startsWritable .state App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_writableState h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_counts_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.countsFrames App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_countsFrames h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_ended_always :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.endedAlways App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_endedAlways h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_ended_read_only :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.endedReadOnly App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_endedReadOnly h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_crossed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.crossed App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_crossed h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_square :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.square App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_square h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_blind_to_many :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.blindToMany App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_blindToMany h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_strict_controls :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.strict App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_strict h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_blind_to_arrays :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.blindToArrays App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_blindToArrays h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_reasonless_controls :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.saying "" App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_saying (by decide) h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_vague_controls :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.saying "Invalid params" App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_saying (by decide) h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_restarts :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.restarts App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_restarts h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_unclosing :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.unclosing App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_unclosing h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_kept_peer_answer :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.keepsOn .answer App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_keptAnswer h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_kept_peer_refusal :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.keepsOn .refusal App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_keptRefusal h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_dataless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.dataless App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_dataless h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_ignores_invalid :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.ignoresInvalid App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_ignoresInvalid h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_null_id :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.nullId App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_nullId h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_null_refusal :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.nullRefusal App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_nullRefusal h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_takes_refusals :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.takesRefusals App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_takesRefusals h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_eager_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.eagerOn .resize App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_eagerResize h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_sizes_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.sizesTwice App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_sizesTwice h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_passes_through :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.passesThrough App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_passesThrough h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_whole_params :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.wholeParams App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_wholeParams h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_kept_peer_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.keepsOn .update App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_keptUpdate h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_asks_at_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.asksAtUpdate App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_asksAtUpdate h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_ends_at_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.endsAtUpdate App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_endsAtUpdate h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_forgets_at_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.forgetsAtUpdate App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_forgetsAtUpdate h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_writes_at_ignored :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.writesAtIgnored App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_writesAtIgnored h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_ends_at_malformed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.endsAtMalformed App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_endsAtMalformed h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_frames_requests :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (App.Serve.Table.Peer.Machine.framesRequests App.Serve.peer) Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_framesRequests h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_detach_kept :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.detachKept App.Serve.impl App.Serve.json.reader) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_detachKept h

theorem subscriptions_exact_rejects_unopened :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unopened App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unopened h

theorem subscriptions_exact_rejects_toldless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.toldless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_toldless h

theorem subscriptions_exact_rejects_latestless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.latestless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_latestless h

theorem subscriptions_exact_rejects_unnoted :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unnoted App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unnoted h

theorem subscriptions_exact_rejects_muted_asked_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .asked App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_asked h

theorem subscriptions_exact_rejects_kept_asked_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .asked App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_asked h

theorem subscriptions_exact_rejects_muted_screen_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_screen h

theorem subscriptions_exact_rejects_kept_screen_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_screen h

theorem subscriptions_exact_rejects_muted_history_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_mutesOn_ending_history h

theorem subscriptions_exact_rejects_kept_history_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keepsOn_ending_history h

theorem subscriptions_exact_rejects_unsubscribed_unanswered :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.unsubscribedUnanswered App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unsubscribedUnanswered h

theorem subscriptions_exact_rejects_unsubscribed_unsettled :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.unsubscribedUnsettled App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unsubscribedUnsettled h

theorem subscriptions_exact_rejects_unsubscribe_kept :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.unsubscribeKept App.Serve.impl App.Serve.json.reader) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unsubscribeKept h

theorem subscriptions_exact_rejects_unsaid :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unsaid App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unsaid h

theorem subscriptions_exact_rejects_unrecorded :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unrecorded App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_unrecorded h

theorem subscriptions_exact_rejects_ends_refused :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.endsRefused
          (App.Serve.Result.of App.cli.answer App.cli.code .refused {}).json App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_endsRefused h

theorem subscriptions_exact_rejects_blinkless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.blinkless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_blinkless h.2.1

theorem subscriptions_exact_rejects_modeless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.modeless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Table.rejects_modeless h.2.1

theorem subscriptions_exact_rejects_passless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.passless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_passless h

theorem subscriptions_exact_rejects_still_quiet :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.stillQuiet App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_stillQuiet h

theorem subscriptions_exact_rejects_keys_typed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keysTyped App.Serve.impl App.Serve.json.reader) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  intro h
  exact App.Serve.SubscriptionsExact.rejects_keysTyped h

theorem subscriptions_exact_rejects_remote_passless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.passless App.Serve.remote) App.Serve.peer
        Session.impl := by
  intro h
  exact App.Serve.Remote.tables_rejects_passless (h.2.2.2.2.2.2.2.2.2 (.integer 2))

theorem subscriptions_exact_rejects_old_hello :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.oldHello App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_oldHello h.2.2.2.2.2.2.1

theorem subscriptions_exact_rejects_keyless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (App.Serve.Table.Peer.Machine.keyless App.Serve.peer)
        Session.impl := by
  intro h
  exact App.Serve.Table.Peer.rejects_keyless h.2.2.2.2.2.2.1

theorem history_resumes : App.Serve.Resumes.of Terminal.ops App.Serve.screen :=
  App.Serve.history_resumes_holds

theorem history_resumes_rejects_skipping :
    ¬App.Serve.Resumes.of Terminal.ops (App.Serve.Screener.skipsMissed App.Serve.screen) := by
  intro h
  have kept :
    (App.Serve.Screener.skipsMissed App.Serve.screen).resumed (Vt.Vt.init 1 1) [] 1 0 {} = {} := rfl
  have missed :
    App.Serve.Log.resumed Terminal.ops.feed Terminal.ops.scrollback
        (App.Serve.Screener.skipsMissed App.Serve.screen).line
        ((App.Serve.Screener.skipsMissed App.Serve.screen).push App.Serve.historyCap)
        (Vt.Vt.init 1 1) [] 1 0 {} =
      { tail := [], dropped := 1 } :=
    rfl
  exact absurd (kept.symm.trans ((h (Vt.Vt.init 1 1) [] 1 0 {}).trans missed)) (by decide)

theorem history_resumes_rejects_rereporting :
    ¬App.Serve.Resumes.of Terminal.ops
        (App.Serve.Screener.rereports Terminal.ops App.Serve.screen) := by
  intro h
  have kept :
    (App.Serve.Screener.rereports Terminal.ops App.Serve.screen).resumed (Vt.Vt.init 1 1) [] 1 0
        {} =
      {} :=
    rfl
  have missed :
    App.Serve.Log.resumed Terminal.ops.feed Terminal.ops.scrollback
        (App.Serve.Screener.rereports Terminal.ops App.Serve.screen).line
        ((App.Serve.Screener.rereports Terminal.ops App.Serve.screen).push App.Serve.historyCap)
        (Vt.Vt.init 1 1) [] 1 0 {} =
      { tail := [], dropped := 1 } :=
    rfl
  exact absurd (kept.symm.trans ((h (Vt.Vt.init 1 1) [] 1 0 {}).trans missed)) (by decide)

theorem table_history (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
    (told : List (List (Option Terminal.Mediation.Clip)))
    (_seen : ∃ ev ∈ evs, (ev.look? key).isSome)
    (looks :
      App.Serve.Table.Told.of Terminal.ops App.Serve.screen App.Serve.impl key evs states told) :
    App.Serve.Table.Sent.of Terminal.ops App.Serve.screen App.Serve.impl key evs states told :=
  App.Serve.table_history_holds evs key states told looks

theorem table_history_rejects_backless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.backless App.Serve.screen)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.backless App.Serve.screen)
            App.Serve.impl key evs states told := App.Serve.Table.Sent.rejects_backless

theorem table_history_rejects_eraseless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.eraseless Terminal.ops)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.eraseless Terminal.ops)
            App.Serve.impl key evs states told := App.Serve.Table.Sent.rejects_eraseless

theorem table_history_rejects_erase_once :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.eraseOnce Terminal.ops)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.eraseOnce Terminal.ops)
            App.Serve.impl key evs states told := App.Serve.Table.Sent.rejects_eraseOnce

theorem table_history_rejects_dropless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.dropless Terminal.ops)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.dropless Terminal.ops)
            App.Serve.impl key evs states told := App.Serve.Table.Sent.rejects_dropless

theorem table_history_rejects_clipless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.clipless App.Serve.screen)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.clipless App.Serve.screen)
            App.Serve.impl key evs states told := App.Serve.Table.Sent.rejects_clipless

theorem remote_table_joined (evs : List App.Serve.Event) (key : App.Serve.Id)
    (frames : List App.Serve.Table.Frame) (_seen : ∃ ev ∈ evs, (ev.look? key).isSome)
    (relayed : App.Serve.Table.Relayed.of App.Serve.remote App.Serve.impl key evs frames) :
    App.Serve.Table.Joined.of App.Serve.impl key evs frames :=
  App.Serve.remote_table_joined_holds evs key frames relayed

theorem remote_table_joined_rejects_passless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (frames : List App.Serve.Table.Frame),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Relayed.of App.Serve.remote (App.Serve.Machine.passless App.Serve.impl)
            key evs frames →
          App.Serve.Table.Joined.of (App.Serve.Machine.passless App.Serve.impl) key evs frames :=
  App.Serve.Table.Joined.rejects_passless

theorem remote_table_joined_rejects_remote_passless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (frames : List App.Serve.Table.Frame),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Relayed.of (App.Serve.RemoteClient.passless App.Serve.remote)
            App.Serve.impl key evs frames →
          App.Serve.Table.Joined.of App.Serve.impl key evs frames :=
  App.Serve.Table.Joined.rejects_remotePassless

theorem updates_in_turn : App.Serve.UpdatesInTurn App.Serve.impl := App.Serve.updates_in_turn_holds

theorem updates_in_turn_rejects_unqueued :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.unqueued App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_unqueued

theorem updates_in_turn_rejects_favouring :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.favouring (.integer 3) App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_favouring

theorem updates_in_turn_rejects_table_first :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.tableFirst App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_tableFirst

theorem updates_in_turn_rejects_newest_first :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.newestFirst App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_newestFirst

theorem updates_in_turn_rejects_repeated :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.repeated App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_repeated

theorem updates_in_turn_rejects_always_table :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.alwaysTable App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_alwaysTable

theorem updates_in_turn_rejects_ghost :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.ghost (.integer 0) App.Serve.impl) :=
  App.Serve.UpdatesInTurn.rejects_ghost

theorem lines_bounded : App.Serve.LinesBounded App.Serve.impl := App.Serve.lines_bounded_holds

theorem lines_bounded_rejects_unlined :
    ¬App.Serve.LinesBounded (App.Serve.Machine.unlined App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_unlined

theorem lines_bounded_rejects_doubled :
    ¬App.Serve.LinesBounded (App.Serve.Machine.doubled App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_doubled

theorem lines_bounded_rejects_unerased :
    ¬App.Serve.LinesBounded (App.Serve.Machine.unerased App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_unerased

theorem lines_bounded_rejects_reanswering :
    ¬App.Serve.LinesBounded (App.Serve.Machine.reanswering App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_reanswering

theorem lines_bounded_rejects_forgetful :
    ¬App.Serve.LinesBounded (App.Serve.Machine.forgetful App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_forgetful

theorem lines_bounded_rejects_forgetful_at_end :
    ¬App.Serve.LinesBounded (App.Serve.Machine.forgetfulAtEnd App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_forgetfulAtEnd

theorem lines_bounded_rejects_relisting :
    ¬App.Serve.LinesBounded (App.Serve.Machine.relisting App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_relisting

theorem lines_bounded_rejects_unlisted :
    ¬App.Serve.LinesBounded (App.Serve.Machine.unlisted App.Serve.impl) :=
  App.Serve.LinesBounded.rejects_unlisted

theorem pending_noticed : App.Serve.PendingNoticed App.Serve.impl := App.Serve.pending_noticed_holds

theorem pending_noticed_rejects_unnoticing :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.unnoticing App.Serve.impl) :=
  App.Serve.PendingNoticed.rejects_unnoticing

theorem pending_noticed_rejects_noticing_idle :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.noticingIdle App.Serve.impl) :=
  App.Serve.PendingNoticed.rejects_noticingIdle

theorem pending_noticed_rejects_noticing_early :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.noticingEarly App.Serve.impl) :=
  App.Serve.PendingNoticed.rejects_noticingEarly

theorem pending_noticed_rejects_tick_forgets :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.tickForgets App.Serve.impl) :=
  App.Serve.PendingNoticed.rejects_tickForgets

theorem pending_noticed_rejects_sparse :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.sparse App.Serve.impl) :=
  App.Serve.PendingNoticed.rejects_sparse

end Linger
