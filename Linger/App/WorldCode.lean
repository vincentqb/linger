module

import Os.WorldCode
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
import Linger.Session.WorldCode.Migrate

public section

/-! # Linger.App.Shell — the command line, a renderer of the Lean API

A session command line is a request: `Api.parse` reads its words as the typed request of its
command's operation, `Api.perform` performs it, and this module renders the reply: what the command
says as it goes to standard error, what it shows to standard output, and what it found as the exit
status (`Api.answer`). Words no request reads are a usage error. The command line passes the API the
namespace the environment names (`Paths.dirs`), this executable, the tmux-resurrect source and the
remote hosts of the remotes file, whose transports may share this process's terminal, as ssh asking
for a password needs. `main` routes terminal selection and import before entering this session
backend. Bare invocation reaches help. `__daemon` and its kin are the internal re-exec targets of
the detached spawn, `__dirs` names the namespace they work in, and `__handed` says the command that
began them handed them its environment. -/

namespace Linger.App.Shell

open Linger.Session.Shell
open Os.Shell
open Linger.Os (Answer)

/-- One line per command, from the command table, printed by help and bare invocation, or to
stderr for a word that names no command. -/
private def usage : String := String.intercalate "\n" Linger.App.cli.helpLines

/-- The remotes file's hosts, each with its transport (`Remote.config`): none when
`Env.remotesFile` names no file, as where there is no home (`Paths.home`), or the file does not
exist. A line with no one meaning refuses the whole file, before any command runs, and so does a
HOME whose bytes are not UTF-8, which names no file linger can open (`Paths.pathVar`). -/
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

/-- The width a human listing fits: the terminal's columns when standard output is one with a
size, else none. -/
private def humanWidth : IO (Option Nat) := do
  unless ← (← IO.getStdout).isTty do
    return none
  try
    let (cols, _) ← winsizeGet stdoutFd
    return if cols == 0 then none else some cols.toNat
  catch _ =>
    return none

/-- Print listing rows: as `k<TAB>v` records each followed by a blank line (`porcelain`), or as
the terminal listing. -/
private def printRows (porcelain : Bool) (rows : List (List (String × String))) : IO Unit := do
  if porcelain then
    IO.print (Linger.Display.listing.porcelain rows)
  else
    -- The selector consumes these same row pieces. Only the status badge has a style, painted
    -- as `Paint.of` says of `Env.escapes` and `Env.withColor`: none where no escape sequence may
    -- go, its attributes alone under NO_COLOR, and whole in color. What asks for someone comes
    -- first, as in the selector (`View.sort`). A terminal's rows fit its width, and a directory
    -- under the account's home shows as `~`. A row is built only of the fields whose kind and
    -- owner the field table gives (`Fields.table`), every field a row reads among them.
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

/-- Write what a request shows to standard output: a capture's bytes; a listing's records, a
named listing's only when there are any; the attention counts, on a line, when any session needs
attention; and a save as it is. -/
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

/-- What `--version` prints: what linger is (`Commands.versionLine`), its version, which sessions
also see as `TERM_PROGRAM_VERSION`, its build and the protocol version `serve` speaks, then the
socket and state directories this environment resolves. -/
private def versionText : IO String := do
  return s!"{Linger.App.cli.versionLine}\nsockets: {← Paths.socketDir}\nstate:   {← Paths.stateDir}"

/-- What a usage error prints: why the words make no request, when the usage line of the command
the first of them names alone does not say it (`cli.complaint`), and that line (`cli.usageLine`),
or the command table when they name no command. -/
private def usageText (args : List String) : Option Linger.App.Commands.Command → String
  | some command =>
    let why :=
      match Linger.App.cli.complaint command.op args.tail with
      | some why => s!"linger: {why}\n"
      | none => ""
    why ++ Linger.App.cli.usageLine command
  | none => usage

/-- Write what a command says to standard error, as the command line writes it (`cli.render`). What
it says on a terminal that an attach holds or has just handed back (`Said.fresh`) goes as that
terminal takes it, for no longer than the time the attach gave it to take its handback
(`Client.sayBack`), so that a terminal that takes nothing holds up the end of no attach beyond that
time. Anything else is written whole, and waits for whatever standard error is to take it. -/
private def says (said : Linger.App.Api.Said) : IO Unit :=
  if said.fresh then Client.sayBack (Linger.App.cli.render said)
  else IO.eprint (Linger.App.cli.render said)

/-- Write `text` and a newline to the standard stream `Entry.Top.told` names. -/
private def tellOn : Linger.App.Entry.Stream → String → IO Unit
  | .out, text => IO.println text
  | .err, text => IO.eprintln text

/-- Run `go` with what `checks` read, which read the namespace's variables, or the latest
tmux-resurrect save's, before a request, the chooser or the version runs: an error they throw is
said and answered as `Api.perform` says and answers one a request throws, through `cli.render` and
as `refused` (`cli.answer`), or, for a refusal to start a thread (`Os.Shell.isNoThread`), as
`cli.noThread`, so that a refusal answers alike before a request and in one. -/
def refusing {α : Type} (checks : IO α) (go : α → IO Answer) : IO Answer := do
  let read ←
    try
      checks
    catch err =>
      IO.eprint (Linger.App.cli.render { text := err.toString })
      return Linger.App.cli.answer
          (if ← Os.Shell.isNoThread err then Linger.App.cli.noThread else .refused)
  go read

/-- Run `act`, one of linger's own entries that runs a session's daemon in this process, with the
threads its image starts before its daemon's first round (`Daemon.Writers.start`), which make the
calls of its loop that can wait on a disk or on another process, and give its answer once they
stopped (`Daemon.Writers.stop`), when its log holds each line offered it. When a call of one is not
over, as a look that a stopped process holds up, the process exits at once without it, with the
code of that answer: a failure `act` threw is said and answered as `main` says and answers one. -/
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

/-- Run one session command and give its answer, whose code is its exit status: a command line is
what `cli.top` says (`Entry.top`, `cli_orthogonal`), and help, the version and a usage error write
where `Entry.Top.told` says and answer what it says: the program's two options, `--help` and
`--version`, stand alone, on standard output; any other command line is a request (`Api.parse`),
which `Api.perform` performs in the namespace the environment names, rendering what it says, what it
shows and, as the answer, what it found (`Api.answer`), or a usage error, on standard error, saying
why when its command's usage line alone does not (`cli.complaint`) and quoting that line
(`cli.usageLine`) when its first word names one, and the command table otherwise. A request and
the version read the namespace first (`Paths.dirs`, `versionText`), and an error of that read is
said and answered as one a request throws (`refusing`). The route makes
bare invocation help (`Entry.Route.of`).
`serve` performs its requests through `server`, and `serve-table` speaks serve-table 2 through
`peer`, which `main` passes, with this command line's namespace and its remote hosts, whose
transports reach no terminal: the one `serve` may have is its client's, and `serve-table`'s its
pane's. `main` routes interactive selection and tmux interchange elsewhere; `__daemon` and its kin
run a session's daemon in this process, with the threads its image starts (`daemonEntry`), in
the namespace a leading `__dirs` names, with the environment of the command that began it,
`handed`, each entry byte for byte, which that command handed it as a leading `__handed` says
(`Daemon.handedEnvironment`), and its own otherwise, and answer what that daemon answers, `notDone`
for a failure it threw, which it wrote to its log before it reported (`Api.serveDaemon`). -/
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
  | ["__upgraded", id, path, _] =>
    -- an older image names the session's ID too: a name, which was every session's ID; the last
    -- word is the program's pid, which the handoff names too
    let serve := Linger.App.Api.serveUpgraded id path
    daemonEntry do
        match Paths.handedState id path with
        | some state =>
          Paths.withDirs { sockets := ← Paths.socketDir, state } serve
        | none =>
          serve
        return .done
  | "__work" :: _ =>
    match Linger.Session.talk.begun args with
    | some (id, chan, held) =>
      daemonEntry do
          Linger.App.Api.serveWorker id (UInt32.ofNat chan) held
          return .done
    | none =>
      return .usage
  | ["__take-over", report, id, pid] =>
    match pid.toNat? with
    | some pid =>
      daemonEntry do
          Linger.App.Api.serveTakeover report id (UInt32.ofNat pid)
          return .done
    | none =>
      return .usage
  | ["__handoff-formats"] =>
    IO.println Linger.Session.process.formatsText
    return .done
  | ["__handoff-takes", path] =>
    let bytes := (← IO.FS.readBinFile path).toList
    IO.print (Linger.Session.process.takesLine (Linger.Session.process.takes bytes))
    return .done
  | args =>
    let top := Linger.App.cli.top args
    match top, top.told with
    | .request request, _ =>
      refusing Paths.dirs fun dirs => do
          Linger.Session.Shell.Migrate.atStart
          let env : Linger.App.Api.Env :=
            { dirs, client := "cli", exe := (← IO.appPath).toString, source,
              remote := some { config := remoteConfig, terminal := true }, say := says,
              tell := says }
          -- `serve` and `serve-table` perform requests in this namespace and reach the remote
          -- hosts, as this command line would, but no transport of theirs shares their terminal,
          -- which is their client's, and none tells what a listing's sweep read or what a kill
          -- waits for (`Env.tell`)
          let served :=
            { env with
              remote := some { config := remoteConfig }, tell := fun _ => pure () }
          let env :=
            { env with
              serve := some (server served), table := some (peer served) }
          -- the reply shown, a listing of every session tidies the state directory (`Reply.after`)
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
      -- one of linger's own entries, whose words no person types, malformed
      IO.eprintln usage
      return .usage

end Linger.App.Shell
