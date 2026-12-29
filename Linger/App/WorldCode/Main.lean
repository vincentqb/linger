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

/-! Compose session commands, terminal selection and the tmux-resurrect source in one
executable.
The session library and VT toolkit do not import the manager. -/

/-- The latest tmux-resurrect save as the session CLI's source of saved sessions, which the
session library reads only through what this supplies. -/
private def source : Linger.App.Api.Source where
  rows := Linger.Import.Shell.sourceRows
  row := Linger.Import.Shell.sourceRow?
  adopt name cmd deadline := (· matches .recorded) <$> Linger.Import.Shell.adopt name cmd deadline
  dismiss := Linger.Import.Shell.dismiss
  save := Linger.Import.Shell.exportSave

/-- The executable: it opts out of transparent huge pages first (`Os.Shell.disableThp`), then the
command line's route (`Entry.route`) sends the argv to interactive selection or a session command,
each of which answers. An error no command catches is said as a command says what it says,
`linger: ` and the error drawn (`cli.render`), and answered `cli.uncaught`, linger's own failure
(`signals_standard`). The chooser, `serve` and `serve-table` list the latest tmux-resurrect save,
and the chooser its namespace's sessions: a variable they would read for a path whose bytes are
not UTF-8 is refused before they draw or write anything (`Paths.dirs`, `Import.Shell.readable`),
said and answered as a request's refusal is (`Shell.refusing`). Whatever the route, the process
exits with the code of its answer, but for one a signal stopped (`stopped`): having handed its
terminal back, it ends by that signal, as a program that does not catch it ends, so its caller
sees the signal itself, and exits with the code only if the signal does not end it. Where an attach
left its sampler making a sample (`Client.sampling`), the process exits without that thread, which
a return would wait for. -/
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
