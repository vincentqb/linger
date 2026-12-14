module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreCode.Api
import Linger.App.CoreCode.Commands
import Linger.App.CoreCode.Entry
import Linger.Os.CoreCode.Answer
import Linger.Session.CoreCode.Build
import Linger.Target.CoreCode.Remote

public section

/-! # Linger.App.cli — the command line, one bundle

What the command line is, as the headlines state it: where a command line goes (`Entry.route`),
the command table, its help and its usage errors (`Commands`), the requests a session command line
makes, the transitions they take, what a command answers and what it says, and why a command's
words make no request, of the targets linger reads (`Api`), the fields a session's record holds
(`Fields.table`), each answer's exit status (`Linger.Os.Answer.code`), this binary's build
(`Linger.Session.Build.number`), and the spec's worse of two findings (`Api.Found.worse`) and
answer of a status read back (`Linger.Os.Answer.ofCode`). -/

namespace Linger.App

/-- linger's command line, the bundle `cli_one_meaning`, `one_request`, `serve_is_jsonrpc`,
`subscriptions_exact`, `fields_from_owners` and `signals_standard` state: each field is the
function of its name, which the pure code calls by that name and the `WorldCode` modules through
the bundle. -/
def cli : Cli where
  route := Entry.route
  table := Commands.table
  lookup := Commands.lookup
  helpLine := Commands.helpLine
  helpLines := Commands.helpLines
  usageLine := Commands.usageLine
  complaint := Api.complaint Linger.Target.Remote.targetArgs
  versionLine := Commands.versionLine
  parse := Api.parse
  plan := Api.plan
  answer := Api.answer
  render := Api.Said.render
  fields := Fields.table
  code := Linger.Os.Answer.code
  build := Linger.Session.Build.number
  worse := Api.Found.worse
  ofCode := Linger.Os.Answer.ofCode

end Linger.App
