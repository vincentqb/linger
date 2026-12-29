module

import Linger.App.WorldCode
import Linger.App.WorldCode.Serve
import Linger.App.CoreCode.Cli
import Linger.Selector.WorldCode
import Linger.Import.WorldCode
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Paths
import Os.WorldCode

public section

private def source : Linger.App.Api.Source where
  rows := Linger.Import.Shell.sourceRows
  row := Linger.Import.Shell.sourceRow?
  adopt name cmd deadline := (· matches .recorded) <$> Linger.Import.Shell.adopt name cmd deadline
  dismiss := Linger.Import.Shell.dismiss
  save := Linger.Import.Shell.exportSave

def main (args : List String) : IO UInt32 := do
  Os.Shell.disableThp
  let answer : Linger.Os.Answer ←
    try
      match Linger.App.cli.route args with
      | .selector readOnly =>
        Linger.App.Shell.refusing
            (do
              discard Linger.Session.Shell.Paths.dirs
              Linger.Import.Shell.readable)
            fun _ => do
            Linger.Selector.Shell.run (← IO.appPath).toString Linger.Session.Shell.Names.nameOf
                Linger.App.cli.ofCode Linger.App.Commands.chooserList
                Linger.App.Commands.chooserAttach readOnly
      | .session argv =>
        Linger.App.Shell.main source
            (fun env => do
              Linger.Import.Shell.readable
              Linger.App.Serve.Shell.run env)
            (fun env target readOnly => do
              Linger.Import.Shell.readable
              Linger.App.Serve.Shell.table env target readOnly)
            argv
    catch e =>
      IO.eprint (Linger.App.cli.render { text := toString e })
      pure Linger.App.cli.uncaught
  if let .stopped signal := answer then
    try
      Os.Shell.raiseSignal signal
    catch _ =>
      pure ()
  if ← Linger.Session.Shell.Client.sampling then
    IO.Process.exit (Linger.App.cli.code answer).toUInt8
  return Linger.App.cli.code answer
