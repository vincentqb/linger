module

public import Linger.App.CoreSpec
import all Linger.App.CoreCode.Api
import Linger.App.CoreCode.Commands
import Linger.App.CoreCode.Entry
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry

/-! # The command line's one meaning

`cli_one_meaning` states where a command line goes, what its request means and does, what a
command answers and says, the command table and its help, and the version line, once, as
`Linger.App.CliOneMeaning`. The headlines it took the place of are derived here of any parts that
meet it, and it is proved of linger's own. -/

public section

namespace Linger.App

variable {route : List String → Entry.Route} {table : List Commands.Command}
  {lookup : String → Option Commands.Command} {helpLine : Commands.Command → String}
  {helpLines : List String} {versionLine : String} {parse : List String → Option Api.Request}
  {plan : Api.Request → Api.Act} {answer : Api.Found → Os.Answer} {render : Api.Said → String}
  {versionNumber : String} {build : Nat}

/-- **`route_exact`, which `cli_one_meaning` replaced**: of any parts that mean one thing, every
command line goes where `Entry.Route.of` says. -/
theorem CliOneMeaning.route_exact
    (h :
      CliOneMeaning route table lookup helpLine helpLines versionLine parse plan answer render
        versionNumber build)
    (args : List String) : route args = Entry.Route.of args := congrFun h.1 args

/-- **`op_meaning`, which `cli_one_meaning` replaced**: of any parts that mean one thing, the
request of a command line that reaches the session CLI is its first word's operation, takes that
operation's transition, and answers what is true of what it found. -/
theorem CliOneMeaning.op_meaning
    (h :
      CliOneMeaning route table lookup helpLine helpLines versionLine parse plan answer render
        versionNumber build)
    (args argv : List String) (request : Api.Request) (found : Api.Found) :
    route args = .session argv →
      parse argv = some request →
      (lookup (argv.headD "")).map (·.op) = some request.op ∧
        plan request = request.act ∧
        (request.op.finds found = true → answer found = found.answer) := by
  obtain ⟨rfl, reads, rfl, rfl, -⟩ := h
  exact fun routed parsed => ⟨reads args argv request routed parsed, rfl, fun _ => rfl⟩

/-- **`said_rendered`, which `cli_one_meaning` replaced**: of any parts that mean one thing, what
a command says is `linger: ` and the text on a line of its own. -/
theorem CliOneMeaning.said_rendered
    (h :
      CliOneMeaning route table lookup helpLine helpLines versionLine parse plan answer render
        versionNumber build)
    (said : Api.Said) :
    render said = (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n" :=
  h.2.2.2.2.1 said

/-- **`commands_minimal`, which `cli_one_meaning` replaced**: of any parts that mean one thing,
each operation has one word and no other, the table lists each operation once, in order, help
lists each command's line in table order, and each word of the table names its own command, whose
line begins with it. -/
theorem CliOneMeaning.commands_minimal
    (h :
      CliOneMeaning route table lookup helpLine helpLines versionLine parse plan answer render
        versionNumber build) :
    (∀ op : Commands.Op,
        ∃ word,
          (lookup word).map (·.op) = some op ∧
            ∀ other, (lookup other).map (·.op) = some op → other = word) ∧
      table.map (·.op) = Commands.Op.all ∧
      helpLines = table.map helpLine ∧
      ∀ command ∈ table,
        lookup command.word = some command ∧
          ∃ rest, helpLine command = command.word ++ " " ++ rest := by
  obtain ⟨-, -, -, -, -, spelling, ops, help, words, -⟩ := h
  exact ⟨spelling, ops, help, words⟩

/-- **The command half of `version_one_source`**: of any parts that mean one thing, the version
line names linger's version, this build and the protocol version `serve` speaks. -/
theorem CliOneMeaning.versionLine_eq
    (h :
      CliOneMeaning route table lookup helpLine helpLines versionLine parse plan answer render
        versionNumber build) :
    versionLine =
      "linger " ++ versionNumber ++ " build " ++ toString build ++ " serve " ++ Serve.protocolVersion :=
  h.2.2.2.2.2.2.2.2.2

end Linger.App

end

namespace Linger.App

/-- linger's command line means one thing. -/
theorem cli_one_meaning_holds :
    CliOneMeaning Entry.route Commands.table Commands.lookup Commands.helpLine Commands.helpLines
      Commands.versionLine Api.parse Api.plan Api.answer Api.Said.render
      Terminal.Mediation.versionNumber Session.Build.number :=
  ⟨funext Entry.route_eq, fun _ _ _ _ parsed => Api.parse_op parsed, funext Api.plan_act,
    funext Api.answer_eq, fun _ => rfl, Commands.one_spelling, Commands.table_ops,
    Commands.helpLines_eq,
    fun command member => ⟨Commands.lookup_word command member, Commands.helpLine_word command⟩,
    Commands.versionLine_eq⟩

end Linger.App
