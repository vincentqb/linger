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

/-! # The command line's one meaning, minimal and orthogonal

`cli_one_meaning` states where a command line goes, what its request means and does, what a
command answers and says, the command table and its help, the version line, the request the
command line help spells makes, and the usage error of words that make none and why, once, as
`Linger.App.CliOneMeaning`. The headlines it took the place of are derived here of any command
line that meets it, and it is proved of linger's own, `Linger.App.cli`, whose fields simp reads as
the functions of their names, with linger's targets (`Linger.Target.impl`). `cli_orthogonal`,
`Linger.App.CliOrthogonal`, is proved of them too: a command line makes a request exactly when it
is that request's line, as written or with `--` (`Api.parse_iff`), no two requests take one
transition of the same sessions (`Api.act_inj`), the table holds no option nothing reads and each
request's line is its row's (`Api.options_read`, `Api.line_fits`), a session command line is what
`Entry.top` says, and a new session's name is clean text. -/

public section

namespace Linger.App

variable {C : Cli} {T : Target.Targets} {versionNumber : String}

/-- **`route_exact`, which `cli_one_meaning` replaced**: of any command line that means one thing,
every command line goes where `Entry.Route.of` says. -/
theorem CliOneMeaning.route_exact (h : CliOneMeaning C T versionNumber) (args : List String) :
    C.route args = Entry.Route.of args := congrFun h.1 args

/-- **`op_meaning`, which `cli_one_meaning` replaced**: of any command line that means one thing,
the request of a command line that reaches the session CLI is its first word's operation, takes
that operation's transition, and answers what is true of what it found. -/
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

/-- **`said_rendered`, which `cli_one_meaning` replaced**: of any command line that means one
thing, what a command says is `linger: ` and the text on a line of its own, each character as
`Api.Said.drawn` writes it. -/
theorem CliOneMeaning.said_rendered (h : CliOneMeaning C T versionNumber) (said : Api.Said) :
    C.render said =
      (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text.map Api.Said.drawn ++ "\n" :=
  h.2.2.2.2.1 said

/-- **`commands_minimal`, which `cli_one_meaning` replaced**: of any command line that means one
thing, each operation has one word and no other, the table lists each operation once, in order,
help lists each command's line in table order, and each word of the table names its own command,
whose line begins with it. -/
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

/-- **The command half of `version_one_source`**: of any command line that means one thing, the
version line names linger's version, this build and the protocol version `serve` speaks. -/
theorem CliOneMeaning.versionLine_eq (h : CliOneMeaning C T versionNumber) :
    C.versionLine =
      "linger " ++ versionNumber ++ " build " ++ toString C.build ++ " serve " ++
        Serve.protocolVersion := h.2.2.2.2.2.2.2.2.2.1

end Linger.App

end

/-! ## linger's command line

Each field of linger's command line, `Linger.App.cli`, is the function of its name, by which simp
reads the bundle. -/

namespace Linger.App

/-- linger's command line routes a command line as `Entry.route` does. -/
@[simp]
theorem cli_route : cli.route = Entry.route := rfl

/-- linger's command table is `Commands.table`. -/
@[simp]
theorem cli_table : cli.table = Commands.table := rfl

/-- linger's command line looks a word up as `Commands.lookup` does. -/
@[simp]
theorem cli_lookup : cli.lookup = Commands.lookup := rfl

/-- linger's command line gives a command the line in help `Commands.helpLine` gives it. -/
@[simp]
theorem cli_helpLine : cli.helpLine = Commands.helpLine := rfl

/-- linger's help lists `Commands.helpLines`. -/
@[simp]
theorem cli_helpLines : cli.helpLines = Commands.helpLines := rfl

/-- linger's help prints after the commands' lines what `Commands.helpFooter` says of linger's
legend, the marks its titles count and its answers' codes. -/
@[simp]
theorem cli_helpFooter :
    cli.helpFooter =
      Commands.helpFooter Linger.Display.status.legend
        (Linger.Display.Status.counted.map Linger.Display.status.mark) Linger.Os.Answer.code := rfl

/-- linger's command line gives a command the usage error `Commands.usageLine` gives it. -/
@[simp]
theorem cli_usageLine : cli.usageLine = Commands.usageLine := rfl

/-- linger's command line says why a command's words make no request as `Api.complaint` does, of
the targets linger reads (`Linger.Target.Remote.targetArgs`). -/
@[simp]
theorem cli_complaint : cli.complaint = Api.complaint Linger.Target.Remote.targetArgs := rfl

/-- linger's version line is `Commands.versionLine`. -/
@[simp]
theorem cli_versionLine : cli.versionLine = Commands.versionLine := rfl

/-- linger's command line reads a session command line as `Api.parse` does. -/
@[simp]
theorem cli_parse : cli.parse = Api.parse := rfl

/-- linger's command line gives a request the transition `Api.plan` gives it. -/
@[simp]
theorem cli_plan : cli.plan = Api.plan := rfl

/-- linger's command line answers what a command found as `Api.answer` does. -/
@[simp]
theorem cli_answer : cli.answer = Api.answer := rfl

/-- linger's command line writes what a command says as `Api.Said.render` does. -/
@[simp]
theorem cli_render : cli.render = Api.Said.render := rfl

/-- linger's record holds the fields of `Fields.table`. -/
@[simp]
theorem cli_fields : cli.fields = Fields.table := rfl

/-- linger's command line exits with the code `Linger.Os.Answer.code` gives an answer. -/
@[simp]
theorem cli_code : cli.code = Linger.Os.Answer.code := rfl

/-- linger's command line names this binary's build, `Linger.Session.Build.number`. -/
@[simp]
theorem cli_build : cli.build = Linger.Session.Build.number := rfl

/-- linger's command line answers the worse of two findings as the spec's `Api.Found.worse` does. -/
@[simp]
theorem cli_worse : cli.worse = Api.Found.worse := rfl

/-- linger's command line reads a status back as the spec's `Linger.Os.Answer.ofCode` does. -/
@[simp]
theorem cli_ofCode : cli.ofCode = Linger.Os.Answer.ofCode := rfl

/-- linger's command line reads what a session command line is as `Entry.top` reads it, of its
parse and lookup. -/
@[simp]
theorem cli_top : cli.top = Entry.top Api.parse Commands.lookup := rfl

/-- linger's command line answers an error no command catches `Linger.Os.Answer.failed`, linger's
own failure. -/
@[simp]
theorem cli_uncaught : cli.uncaught = Linger.Os.Answer.failed := rfl

/-- linger's command line answers a command for which no thread can start `unknown`, that linger
failed. -/
@[simp]
theorem cli_noThread : cli.noThread = .unknown := rfl

/-- linger's command line means one thing, of linger's targets. -/
theorem cli_one_meaning_holds :
    CliOneMeaning cli Linger.Target.impl Terminal.Mediation.versionNumber :=
  ⟨funext Entry.route_eq, fun _ _ _ _ parsed => Api.parse_op parsed, funext Api.plan_act,
    funext Api.answer_eq, fun _ => rfl, Commands.one_spelling, Commands.table_ops,
    Commands.helpLines_eq, fun command member =>
    ⟨Commands.lookup_word command member, Commands.helpLine_word command⟩, Commands.versionLine_eq,
    Api.parse_argv, rfl, rfl, rfl, rfl, rfl⟩

/-- linger's command line is minimal and orthogonal, of linger's targets. -/
theorem cli_orthogonal_holds : CliOrthogonal cli Linger.Target.impl :=
  ⟨Api.parse_iff, fun _ _ spelled spelled' same targets =>
    Api.act_inj spelled spelled' same targets, Api.options_read, Api.line_fits, rfl,
    Linger.Target.impl_fresh_iff⟩

/-- linger's help says exactly what linger shows and answers, of linger's statuses: the marks
its titles count are the asks' and the unread's (`Status.counted_eq`). -/
theorem help_exact_holds : HelpExact cli Linger.Display.status := by
  simp only [HelpExact, cli_helpFooter, cli_code, Linger.Display.Status.counted_eq, List.map_cons,
    List.map_nil]

end Linger.App
