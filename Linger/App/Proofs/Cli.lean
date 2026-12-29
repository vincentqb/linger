module

public import Linger.App.CoreSpec
import all Linger.App.CoreCode.Api
import all Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Commands
import Linger.App.CoreCode.Entry
import Linger.Os.CoreCode.Answer
import Linger.Session.CoreCode.Build
import Linger.Target.CoreCode.Remote
import Linger.Target.Proofs.Remote
import Terminal.CoreCode.Mediation
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.Display.Proofs.Status

public section

namespace Linger.App

variable {C : Cli} {T : Target.Targets} {versionNumber : String}

theorem CliOneMeaning.route_exact (h : CliOneMeaning C T versionNumber) (args : List String) :
    C.route args = Entry.Route.of args := congrFun h.1 args

theorem CliOneMeaning.op_meaning (h : CliOneMeaning C T versionNumber) (args argv : List String)
    (request : Api.Request) (found : Api.Found) :
    C.route args = .session argv →
      C.parse argv = some request →
      (C.lookup (argv.headD "")).map (·.op) = some request.op ∧
        C.plan request = request.act ∧
        (request.op.finds found = true → C.answer found = found.answer) := by
  obtain ⟨routes, reads, plans, answers, -⟩ := h
  intro routed parsed
  rw [routes] at routed
  exact ⟨reads args argv request routed parsed, by rw [plans], fun _ => by rw [answers]⟩

theorem CliOneMeaning.said_rendered (h : CliOneMeaning C T versionNumber) (said : Api.Said) :
    C.render said =
      (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text.map Api.Said.drawn ++ "\n" :=
  h.2.2.2.2.1 said

theorem CliOneMeaning.commands_minimal (h : CliOneMeaning C T versionNumber) :
    (∀ op : Commands.Op,
        ∃ word,
          (C.lookup word).map (·.op) = some op ∧
            ∀ other, (C.lookup other).map (·.op) = some op → other = word) ∧
      C.table.map (·.op) = Commands.Op.all ∧
      C.helpLines = C.table.map C.helpLine ∧
      ∀ command ∈ C.table,
        C.lookup command.word = some command ∧
          ∃ rest, C.helpLine command = command.word ++ " " ++ rest := by
  obtain ⟨-, -, -, -, -, spelling, ops, help, words, -⟩ := h
  exact ⟨spelling, ops, help, words⟩

theorem CliOneMeaning.versionLine_eq (h : CliOneMeaning C T versionNumber) :
    C.versionLine =
      "linger " ++ versionNumber ++ " build " ++ toString C.build ++ " serve " ++
        Serve.protocolVersion := h.2.2.2.2.2.2.2.2.2.1

end Linger.App

end

namespace Linger.App

@[simp]
theorem cli_route : cli.route = Entry.route := rfl

@[simp]
theorem cli_table : cli.table = Commands.table := rfl

@[simp]
theorem cli_lookup : cli.lookup = Commands.lookup := rfl

@[simp]
theorem cli_helpLine : cli.helpLine = Commands.helpLine := rfl

@[simp]
theorem cli_helpLines : cli.helpLines = Commands.helpLines := rfl

@[simp]
theorem cli_helpFooter :
    cli.helpFooter =
      Commands.helpFooter Linger.Display.status.legend
        (Linger.Display.Status.counted.map Linger.Display.status.mark) Linger.Os.Answer.code := rfl

@[simp]
theorem cli_usageLine : cli.usageLine = Commands.usageLine := rfl

@[simp]
theorem cli_complaint : cli.complaint = Api.complaint Linger.Target.Remote.targetArgs := rfl

@[simp]
theorem cli_versionLine : cli.versionLine = Commands.versionLine := rfl

@[simp]
theorem cli_parse : cli.parse = Api.parse := rfl

@[simp]
theorem cli_plan : cli.plan = Api.plan := rfl

@[simp]
theorem cli_answer : cli.answer = Api.answer := rfl

@[simp]
theorem cli_render : cli.render = Api.Said.render := rfl

@[simp]
theorem cli_fields : cli.fields = Fields.table := rfl

@[simp]
theorem cli_code : cli.code = Linger.Os.Answer.code := rfl

@[simp]
theorem cli_build : cli.build = Linger.Session.Build.number := rfl

@[simp]
theorem cli_worse : cli.worse = Api.Found.worse := rfl

@[simp]
theorem cli_ofCode : cli.ofCode = Linger.Os.Answer.ofCode := rfl

@[simp]
theorem cli_top : cli.top = Entry.top Api.parse Commands.lookup := rfl

@[simp]
theorem cli_uncaught : cli.uncaught = Linger.Os.Answer.failed := rfl

@[simp]
theorem cli_noThread : cli.noThread = .unknown := rfl

theorem cli_one_meaning_holds :
    CliOneMeaning cli Linger.Target.impl Terminal.Mediation.versionNumber :=
  ⟨funext Entry.route_eq, fun _ _ _ _ parsed => Api.parse_op parsed, funext Api.plan_act,
    funext Api.answer_eq, fun _ => rfl, Commands.one_spelling, Commands.table_ops,
    Commands.helpLines_eq, fun command member =>
    ⟨Commands.lookup_word command member, Commands.helpLine_word command⟩, Commands.versionLine_eq,
    Api.parse_argv, rfl, rfl, rfl, rfl, rfl⟩

theorem cli_orthogonal_holds : CliOrthogonal cli Linger.Target.impl :=
  ⟨Api.parse_iff, fun _ _ spelled spelled' same targets =>
    Api.act_inj spelled spelled' same targets, Api.options_read, Api.line_fits, rfl,
    Linger.Target.impl_fresh_iff⟩

theorem help_exact_holds : HelpExact cli Linger.Display.status := by
  simp only [HelpExact, cli_helpFooter, cli_code, Linger.Display.Status.counted_eq, List.map_cons,
    List.map_nil]

end Linger.App
