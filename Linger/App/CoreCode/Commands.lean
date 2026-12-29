module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreSpec.Remote
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation

public section

namespace Linger.App.Commands

def helpOption : String := "--help"

def versionOption : String := "--version"

def versionLine : String :=
  "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++
    toString Linger.Session.Build.number ++
    " serve " ++
    Linger.App.Serve.protocolVersion

def lookup (word : String) : Option Command := table.find? fun command => command.word == word

def helpLines : List String := table.map helpLine

end Linger.App.Commands
