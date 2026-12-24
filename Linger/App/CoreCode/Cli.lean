module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreCode.Api
import Linger.App.CoreCode.Commands
import Linger.App.CoreCode.Entry
import Linger.Display.CoreCode.Status
import Linger.Os.CoreCode.Answer
import Linger.Session.CoreCode.Build
import Linger.Target.CoreCode.Remote

public section

/-! # Linger.App.cli — the command line, one bundle

What the command line is, as the headlines state it: where a command line goes (`Entry.route`),
the command table, its help and its usage errors (`Commands`), what help prints after the commands'
lines, of linger's statuses (`Linger.Display.status`), the requests a session command line
makes, the transitions they take, what a command answers and what it says, and why a command's
words make no request, of the targets linger reads (`Api`), the fields a session's record holds
(`Fields.table`), each answer's exit status (`Linger.Os.Answer.code`), this binary's build
(`Linger.Session.Build.number`), the spec's worse of two findings (`Api.Found.worse`) and
answer of a status read back (`Linger.Os.Answer.ofCode`), what a session command line is
(`Entry.top`), the answer of an error no command catches, linger's own failure
(`Linger.Os.Answer.failed`), and what a command finds when no thread can start for it, that
linger failed (`Api.Found.unknown`); and the command lines the chooser runs, as the command line writes
their requests (`Commands.chooserList`, `Commands.chooserAttach`). -/

namespace Linger.App

/-- linger's command line, the bundle `cli_one_meaning`, `one_request`, `serve_is_jsonrpc`,
`subscriptions_exact`, `fields_from_owners`, `signals_standard`, `cli_orthogonal` and `help_exact`
state: each field is the function of its name, which the pure code calls by that name and the
`WorldCode` modules through the bundle. -/
def cli : Cli where
  route := Entry.route
  table := Commands.table
  lookup := Commands.lookup
  helpLine := Commands.helpLine
  helpLines := Commands.helpLines
  helpFooter :=
    Commands.helpFooter Linger.Display.status.legend
      (Linger.Display.Status.counted.map Linger.Display.status.mark) Linger.Os.Answer.code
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
  top := Entry.top Api.parse Commands.lookup
  uncaught := Linger.Os.Answer.failed
  noThread := .unknown

end Linger.App

namespace Linger.App.Commands

/-- **The listing the chooser runs**: of every session as records, the remotes file's hosts' too
when `remote`, as the command line writes that request (`Api.Request.argv`): `ls -r --porcelain`
or `ls --porcelain`. -/
def chooserList (remote : Bool) : Array String :=
  (Api.Request.list (.every true remote)).argv.toArray

/-- **The attach the chooser runs** of the target chosen, read-only on request, as the command line
writes that request with `--` before its operands (`Commands.Line.ended`), so that it reads back as
exactly that target, whatever it starts with (`cli_orthogonal`). -/
def chooserAttach (target : String) (readOnly : Bool) : Array String :=
  (Api.Request.attach readOnly target []).line.ended.toArray

end Linger.App.Commands
