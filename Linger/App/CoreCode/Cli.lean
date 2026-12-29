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

namespace Linger.App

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

def chooserList (remote : Bool) : Array String :=
  (Api.Request.list (.every true remote)).argv.toArray

def chooserAttach (target : String) (readOnly : Bool) : Array String :=
  (Api.Request.attach readOnly target []).line.ended.toArray

end Linger.App.Commands
