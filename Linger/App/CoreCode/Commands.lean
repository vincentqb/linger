module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreSpec
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation

public section

/-! # Linger.App.Commands — what the command line does with the command table

**One command table, one command per operation.** Every command the CLI accepts is one row of the
spec's table (`Commands.table`): the word that names it, its only spelling, the operation it
performs, the arguments it takes and what it does. The session CLI dispatches a command line
through `lookup` to its row's `Op`, so a word no row has names no command. Each operation of the
session model has exactly one row, in the order of `Op.all`, so each has exactly one spelling and
no command is another's alias. `linger --help` prints a line for each row (`helpLines`), and a
usage error quotes its command's row (`usageLine`). A word no row has is a usage error like any
other. `--help` and `--version` are the program's options, spelled as every program spells them,
and no operation of a session. -/

namespace Linger.App.Commands

/-- The option that explains the command line. -/
def helpOption : String := "--help"

/-- The option that prints linger's version and the state paths. -/
def versionOption : String := "--version"

/-- **What `--version` says linger is**, its first line: `linger`, its version, which sessions see
as `TERM_PROGRAM_VERSION`, `build` and this binary's build, and `serve` and the protocol version
`serve` speaks, each from its one definition (`cli_one_meaning`). -/
def versionLine : String :=
  "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++
    toString Linger.Session.Build.number ++
    " serve " ++
    Linger.App.Serve.protocolVersion

/-- The command a word names, if any: the row whose word it is. -/
def lookup (word : String) : Option Command := table.find? fun command => command.word == word

/-- What `linger --help` lists first: one line per command, in table order. -/
def helpLines : List String := table.map helpLine

/-- The usage error a command with the wrong arguments prints: its own row's arguments. -/
def usageLine (command : Command) : String :=
  if command.args.isEmpty then s!"usage: linger {command.word}"
  else s!"usage: linger {command.word} {command.args}"

end Linger.App.Commands
