module

import Linger.Os.CoreCode.Env
import Linger.Target.CoreCode.Remote
import Linger.Display.CoreCode.Listing
public import Linger.Os.CoreSpec
public import Linger.App.WorldCode.Api
import Linger.App.CoreCode.Cli
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Writers

public section

namespace Linger.App.Shell

open Linger.Session.Shell
open Os.Shell
open Linger.Os (Answer)

private def usage : String := String.intercalate "\n" Linger.App.cli.helpLines

private def remoteConfig : IO (List (String × Linger.Target.Remote.Transport)) := do
  let lines ←
    match Linger.Os.Env.remotesFile (← Paths.home) with
    | none =>
      pure []
    | some path =>
      if ← System.FilePath.pathExists path then
        pure ((← IO.FS.readFile path).splitOn "\n")
      else
        pure []
  match Linger.Target.Remote.config lines with
  | .ok config =>
    return config
  | .error e =>
    throw (IO.userError e)

private def humanWidth : IO (Option Nat) := do
  unless ← (← IO.getStdout).isTty do
    return none
  try
    let (cols, _) ← winsizeGet stdoutFd
    return if cols == 0 then none else some cols.toNat
  catch _ =>
    return none

private def printRows (porcelain : Bool) (rows : List (List (String × String))) : IO Unit := do
  if porcelain then
    IO.print (Linger.Display.listing.porcelain rows)
  else
    let terminal ← (← IO.getStdout).isTty
    let term ← IO.getEnv "TERM"
    let paint :=
      Linger.Display.Listing.Paint.of (Linger.Os.Env.escapes terminal term)
        (Linger.Os.Env.withColor terminal (← IO.getEnv "NO_COLOR") term)
    let named :=
      rows.map fun info =>
        info.filter fun kv => (Linger.App.cli.fields.map Linger.App.Fields.Field.key).contains kv.1
    let ordered := Linger.Display.listing.sort Linger.Display.Listing.statusOf named
    let width ← humanWidth
    let home ← accountHome
    writeAll stdoutFd
        (ByteArray.mk
          (Linger.Display.listing.terminalListing paint width
              (ordered.map (Linger.Display.Listing.atHome home))).toArray)

private def render (request : Linger.App.Api.Request) : Linger.App.Api.Shown → IO Unit
  | .nothing => pure ()
  | .bytes bytes => writeAll stdoutFd bytes
  | .rows porcelain rows =>
    match request with
    | .list (.named ..) =>
      unless rows.isEmpty do
        printRows porcelain rows
    | _ => printRows porcelain rows
  | .text text =>
    match request with
    | .list .summary =>
      unless text.isEmpty do
        IO.println text
    | _ => IO.print text

private def versionText : IO String := do
  return s!"{Linger.App.cli.versionLine}\nsockets: {← Paths.socketDir}\nstate:   {← Paths.stateDir}"

private def usageText (args : List String) : Option Linger.App.Commands.Command → String
  | some command =>
    let why :=
      match Linger.App.cli.complaint command.op args.tail with
      | some why => s!"linger: {why}\n"
      | none => ""
    why ++ Linger.App.cli.usageLine command
  | none => usage

private def says (said : Linger.App.Api.Said) : IO Unit :=
  if said.fresh then Client.sayBack (Linger.App.cli.render said)
  else IO.eprint (Linger.App.cli.render said)

private def tellOn : Linger.App.Entry.Stream → String → IO Unit
  | .out, text => IO.println text
  | .err, text => IO.eprintln text

def refusing {α : Type} (checks : IO α) (go : α → IO Answer) : IO Answer := do
  let read ←
    try
      checks
    catch err =>
      IO.eprint (Linger.App.cli.render { text := err.toString })
      return Linger.App.cli.answer
          (if ← Os.Shell.isNoThread err then Linger.App.cli.noThread else .refused)
  go read

private def daemonEntry (act : IO Answer) : IO Answer := do
  Linger.Session.Shell.Daemon.Writers.start
  let result ← act.toBaseIO
  if ← Linger.Session.Shell.Daemon.Writers.stop then
    match result with
    | .ok answer =>
      return answer
    | .error err =>
      throw err
  let answer ←
    match result with
    | .ok answer =>
      pure answer
    | .error err =>
      IO.eprint (Linger.App.cli.render { text := toString err })
      pure Linger.App.cli.uncaught
  IO.Process.exit (Linger.App.cli.code answer).toUInt8

def main (source : Linger.App.Api.Source) (server : Linger.App.Api.Env → IO Linger.App.Api.Found)
    (peer : Linger.App.Api.Env → String → Bool → IO Linger.App.Api.Found) (args : List String)
    (handed : Option (List (List UInt8)) := none) : IO Answer := do
  match args with
  | "__handed" :: rest =>
    main source server peer rest (some (← Linger.Session.Shell.Daemon.handedEnvironment))
  | "__dirs" :: sockets :: state :: rest =>
    Paths.withDirs { sockets, state } (main source server peer rest handed)
  | "__daemon" :: report :: id :: name :: cwd :: client :: cmd =>
    daemonEntry (Linger.App.Api.serveDaemon report id name cwd client cmd handed)
  | "__start" :: report :: id :: name :: cwd :: client :: argv =>
    daemonEntry (Linger.App.Api.serveStart report id name cwd client argv handed)
  | ["__resume", report, id, name, cwd, client] =>
    daemonEntry (Linger.App.Api.serveResume report id name cwd client handed)
  | "__work" :: _ =>
    match Linger.Session.talk.begun args with
    | some (id, chan, held) =>
      daemonEntry do
          Linger.App.Api.serveWorker id (UInt32.ofNat chan) held
          return .done
    | none =>
      return .usage
  | ["__handoff-formats"] =>
    IO.println Linger.Session.process.formatsText
    return .done
  | args =>
    let top := Linger.App.cli.top args
    match top, top.told with
    | .request request, _ =>
      refusing Paths.dirs fun dirs => do
          let env : Linger.App.Api.Env :=
            { dirs, client := "cli", exe := (← IO.appPath).toString, source,
              remote := some { config := remoteConfig, terminal := true }, say := says,
              tell := says }
          let served :=
            { env with
              remote := some { config := remoteConfig }, tell := fun _ => pure () }
          let env :=
            { env with
              serve := some (server served), table := some (peer served) }
          let reply ← Linger.App.Api.perform env request
          render request reply.shown
          reply.after
          return Linger.App.cli.answer reply.found
    | .help, some (stream, answer) =>
      tellOn stream (usage ++ "\n" ++ String.intercalate "\n" Linger.App.cli.helpFooter)
      return answer
    | .version, some (stream, answer) =>
      refusing versionText fun text => do
          tellOn stream text
          return answer
    | .usage command, some (stream, answer) =>
      tellOn stream (usageText args command)
      return answer
    | _, _ =>
      IO.eprintln usage
      return .usage

end Linger.App.Shell
