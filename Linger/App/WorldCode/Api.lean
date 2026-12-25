module

import Os.WorldCode
import Os.CoreCode.Tail
public import Os.CoreSpec
public import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Writers
public import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Takeover
import Linger.Target.CoreCode.Remote
import Terminal.CoreCode.Render
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
import Linger.Os.CoreCode.Env
public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.App.CoreSpec
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Serve
public import Linger.App.WorldCode.Remote
import Linger.Session.WorldCode.Resume
import Linger.Session.WorldCode.Record
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Std.Async.Signal
import Linger.Display.CoreCode.Status
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Process
public import Linger.Target.CoreSpec
import Linger.App.CoreCode.RemoteClient

public section

/-! # Linger.App.Api — linger as a Lean library

One function for each operation of the session model (`Commands.Op`), with typed arguments, the
`Request`'s, and typed results: what the command found (`Found`), whose answer is the exit status,
and what it shows, the listing's records or the bytes of a capture. `perform` is the one place a
request reaches its operation, through the transition `plan` gives it (`cli_one_meaning`); the
command line parses its words into a request, performs it here and renders the reply
(`Linger.App.Shell`).

The API writes nothing to standard output or standard error (`scripts/gates.sh`): what a command
says as it goes it tells the caller's `Env.say`, and what it shows it returns. It reads no
`LINGER_DIR`, XDG variable or HOME to find its sessions: the caller names the namespace,
`Env.dirs`, which the daemons it begins work in too, and the linger executable that runs them,
`Env.exe`. It runs no remote transport unless the caller passes one, `Env.remote`. An attach is
the one request that uses a terminal, this process's, as the attach client drives it.
-/

namespace Linger.App.Api

open Linger.Session.Shell
open Linger.Session.Shell.Inventory
open Os.Shell
open Linger.Session.Wire (Msg)
open Linger.Os (Answer)

/-- A source of saved sessions linger reads and never writes, a tmux-resurrect save, as `main`
supplies it: the session library imports no reader of one. `rows` lists its panes no record of
`Records` names, `row` the pane of a name no record names, `adopt` writes a pane's checkpoint
where no record is, answering whether a record named the pane by then, so that nothing was
written, `dismiss` writes the end record a kill leaves for a pane no record names, answering
whether it did, each holding the name, which another process may hold while it reads, until a
deadline on the monotonic clock, and `save` gives the sessions as the text of a save. -/
structure Source where
  /-- The listing rows of the panes no record names. -/
  rows : Linger.Session.Records → IO (List (List (String × String)))
  /-- The listing row of the pane of a name no record names. -/
  row : String → IO (Option (List (String × String)))
  /-- Write the pane's checkpoint where no record is, holding the name, which another process may
  hold until the deadline, for a session that runs the command, or its shell when that is empty,
  refusing first what its daemon would refuse to resume it with, a HOME that is unset or empty
  where the pane's directory is gone or a SHELL it would run whose bytes are not UTF-8: whether a
  record named it by then. -/
  adopt : String → List String → Nat → IO Bool
  /-- Write the end record a kill leaves for a pane no record names, holding the name, which
  another process may hold until the deadline: whether it did. -/
  dismiss : String → Nat → IO Bool
  /-- The local sessions' names and directories as the text of a save. -/
  save : IO String

/-- No source: no pane is listed, adopted or dismissed, and a save lists no session. -/
def Source.none : Source :=
  { rows := fun _ => pure [], row := fun _ => pure Option.none, adopt := fun _ _ _ => pure false,
    dismiss := fun _ _ => pure false, save := pure "" }

/-- The remote hosts a caller lets the API reach: the hosts of its remotes file, each with its
transport, and whether a transport may share this process's terminal, as ssh asking for a
password needs: the command line's may, and a caller whose terminal is another's, as `serve`'s is
its client's, may not. -/
structure Remote where
  /-- The remotes file's hosts, each with its transport (`Remote.config`). -/
  config : IO (List (String × Linger.Target.Remote.Transport))
  /-- Whether a transport shares this process's terminal. -/
  terminal : Bool := false

/-- A session a watch follows: its name, and the way to a connection to its daemon a watch attaches
over (`watchConnect`), which leads to the session the name led to when the watch began, whatever
renames follow. -/
structure Watched where
  /-- The session's name, as the watch was given it. -/
  name : String
  /-- Open a connection to the session's daemon a watch attaches over, with the fields of the
  `info` answer that admitted it; none, saying why, when there is none. -/
  connect : IO (Option (UInt32 × List (String × String)))
  /-- The screen the session's program left when it ended by itself, its final screen, which its
  daemon writes once it told how the session ended and before it gives the name up; none when there
  is none, as after a kill, or it does not decode. -/
  final : IO (Option Terminal.Vt.Vt) := pure none

/-- A terminal an attach converses on instead of this process's, as `serve` gives one for each
`session/attach` and `session/table`: given the connection to a session's daemon once its `info`
answer admitted the attach, and the way to the daemon a watch of the session attaches over, for a
local session, it converses with the daemon as the attach client does, taking the daemon's output
to whoever reads it and the keys and the size whoever writes give it, and closes the connection
when it is done; how the attach ended. It shows a saved session's screen, as the attach client
shows one, to whoever reads it, and, when nothing follows the showing (`hold`), keeps showing it
until whoever reads it lets the attach go. A table's terminal takes a host's session as the looks
of the host's `session/table` (`looks`), and an attach's as the bytes of its `session/attach`. -/
structure Tty where
  /-- Converse over the connection, as an attach in this mode, about the session of this name,
  which a watch reaches as `Watched` says, when it is local. -/
  attach :
    (name : String) → (fd : UInt32) → Linger.Session.Mode → Option Watched → IO Client.Outcome
  /-- Show the saved screen of the session of this name, and, with `hold`, keep it shown until
  whoever reads it lets the attach go. -/
  view : (name : String) → Terminal.Vt.Vt → (hold : Bool) → IO Client.Outcome
  /-- A table's: take each look a host's table gives its subscriber, the grid it then holds and
  what passed with it, in order; none for an attach's terminal. -/
  looks : Option (Serve.Table.Look → IO Unit) := none
  /-- `serve`'s: how the bridge to a host's session speaks for its step, which forwards the
  attach's or the table's controls to the host (`Remote.Asks`); none for the command line's
  terminal. -/
  asks : Option Linger.App.Remote.Asks := none

/-- Where and how the API works: the namespace its sessions live in, the linger executable that
runs their daemons, who asks, the source of saved sessions, the remote hosts it may reach, and
where what a command says as it goes goes. -/
structure Env where
  /-- The namespace: its sockets' directory and its state's. -/
  dirs : Paths.Dirs
  /-- Who asks: the name a session a request starts records as its starter (`Start.started`),
  here or at a host, `cli` for the command line and the name a client of `serve` gave; clean text
  (`Serve.ClientName`), as a host's `serve` takes it. -/
  client : String
  /-- The linger executable that runs a session's daemon, and the image an upgrade carries a
  session over to. -/
  exe : String
  /-- The saved sessions linger reads and never writes. -/
  source : Source := Source.none
  /-- The remote hosts the API may reach: none unless the caller passes them. -/
  remote : Option Remote := none
  /-- What a command says as it goes. -/
  say : Said → IO Unit := fun _ => pure ()
  /-- What a request tells the person at the command line, a line each, and nobody else: what a
  listing of every session read and did in its sweep (`Names.sweep`), each session whose records it
  keeps though no name leads to it and that it cannot re-link, each entry its re-links placed, each
  write that failed, the writes it did not start and each names entry it could not read; and what a
  kill waits for, as it waits (`Kill.says`). Only the command line tells them, on its standard
  error: `serve`, the chooser, which shows a listing's standard error only when it fails, and the
  Lean API tell none. -/
  tell : Said → IO Unit := fun _ => pure ()
  /-- The bytes a `send -` delivers as its standard input's, when the caller gives them, as
  `serve` gives a request's `data`: none to read this process's standard input. -/
  input : Option ByteArray := none
  /-- The server that `serve` runs, which answers JSON-RPC on standard input and output: none
  unless the caller passes one, since the API writes to no standard stream. -/
  serve : Option (IO Found) := none
  /-- The peer that `serve-table` runs for a session, read-only on request, which speaks
  serve-table 2 on standard input and output: none unless the caller passes one, since the API
  writes to no standard stream. -/
  table : Option (String → Bool → IO Found) := none
  /-- The terminal an attach converses on: none for this process's, the attach client's. -/
  tty : Option Tty := none
  /-- The words the person gave the command line after `linger`, with which a command that can
  neither hand a session's daemon over nor take the session over runs that daemon's image in its
  place (`Handover.runsImage`): none for a request of `serve` or of the Lean API. -/
  argv : Option (List String) := none

/-- What a request shows besides what it found. -/
inductive Shown where
  /-- Nothing. -/
  | nothing
  /-- The bytes of a capture: the session's screen or history. -/
  | bytes (bytes : ByteArray)
  /-- The records of a listing, each a session's fields, as records with `porcelain`, otherwise
  as the terminal listing. -/
  | rows (porcelain : Bool) (rows : List (List (String × String)))
  /-- Text a listing gives as it is: the attention counts or a tmux-resurrect save. -/
  | text (text : String)

/-- What a request gives back: what it found, whose answer is its exit status, what it shows, and
what it does once its caller used them. -/
structure Reply where
  /-- What it found. -/
  found : Found
  /-- What it shows. -/
  shown : Shown := .nothing
  /-- What it does once its caller used what it found and shows, as a listing of every session
  tidies the state directory once its rows are shown (`Inventory.tidy`), so that a listing prints
  its rows before its sweep writes anything: nothing for every other request. -/
  after : IO Unit := pure ()

/-- Say `text`. -/
private def say (env : Env) (text : String) : IO Unit := env.say { text }

/-- Say `text` on a terminal just handed back. -/
private def sayFresh (env : Env) (text : String) : IO Unit := env.say { text, fresh := true }

/-- Begin a daemon detached, `Env.exe` with `args` in this namespace (`Paths.childArgs`), with its
output appended to `log`, and hand it this process's environment, each entry as its exec gave it
(`Os.Shell.environ`), which it reads as its command's (`Start.handEnvironment`,
`Daemon.handedEnvironment`): `__handed`, its first word, says it was handed one. Returns the
daemon's pid once that program has started. -/
private def beginDaemon (env : Env) (log : String) (args : List String) : IO UInt32 := do
  spawnDetached Linger.Os.Env.fileMode env.exe ("__handed" :: (← Paths.childArgs) ++ args).toArray
      log (some (Linger.Session.process.handEnvironment ((← environ).toList.map (·.data.toList))))

/-- How long `connectUpsert` waits for the socket, or the report, of a daemon it spawned before it
takes the request's ticket: the client's `socketWaitCapMs`, past the hang bound (`patient`). Past
it, the attach waits on only while a daemon that took the ticket first lives, at most
`takenWaitMs` more (`awaitReport`). -/
private abbrev socketWaitCapMs : Nat := Linger.App.client.socketWaitCapMs

/-- The name's end record on disk, as a daemon of linger's session machine keeps it. -/
private def recordFile (name : String) : Daemon.RecordFile Session.impl :=
  { load := Record.load name, save := Record.save name, restore := Record.restore name,
    loadFinal := Resume.readFinal name, saveFinal := Resume.saveFinal Session.impl name,
    restoreFinal := Resume.restoreFinal name }

/-- A command named a session that does not exist: say so; it found the name `missing`, as a
shell answers for a command it cannot find. -/
private def noSession (env : Env) (name : String) : IO Found := do
  say env s!"no session '{name}'"
  return .missing

/-- A command whose daemon of the session `name` took no connection within the process's
`connectWaitMs` (`Client.dial`), as the full queue of a stopped or stuck daemon takes none: say
that no answer came, so that nothing was done, as linger's client says it
(`Linger.App.client.unconnectedSays`); it found what the client finds of such a daemon
(`Linger.App.client.unconnected`), `late`, as `timeout` reports a command that ran out of time. -/
private def unconnected (env : Env) (name : String) : IO Found := do
  say env (Linger.App.client.unconnectedSays name)
  return Linger.App.client.unconnected

/-- Whether a daemon listens for the session `s` here, as one connect tells (`Client.reach`): one
that takes the connection, which is closed at once, or one whose queue of connections is full, as
a stopped daemon's fills, which a command then dials (`Client.dial`). -/
private def listens (s : Names.Ref) : IO Bool := do
  match ← Client.reach s.id with
  | .ok fd =>
    close fd
    return true
  | .error failure =>
    return failure == .busy

/-- The line a command that finds no session of the name `name` says when the latest tmux-resurrect
save has a pane of that name that no record names: that no session has it, and that the save has
the pane, which `linger resume NAME` runs. -/
private def paneLine (name : String) : String :=
  s!"no session '{name}': the latest tmux-resurrect save has a pane of that name, which `linger \
    resume {name}` runs"

/-- Whether a daemon's `info` answer says that its session ended, as the process reads an answer
(`Process.heard`): it gives the fields of an ending, a program's `exit` or a saved session's
`saved`. A daemon whose session ended holds the name only until its last writes are over
(`Session.Disk.Fence.release`). -/
private def endedIn (info : List (String × String)) : Bool :=
  Linger.Session.process.heard (.answered info) == some .ended

/-- What a refusal of `Recovery.decide` finds: no session holds the name, its checkpoint does not
load, or its read failed, which tells nothing of what is there; and so does a refusal of a name a
read of the names directory tells nothing of (`Recovery.unresolved`). -/
private def recoveryFound (answer : Answer) : Found :=
  if answer == .notFound then .missing else if answer == .failed then .unknown else .refused

/-- Refuse the name `name`, which a read of the names directory tells nothing of, as `why` says:
say which entry and why, in the words every command says of it (`Recovery.unresolved`,
`unloaded_told`), and find the answer they come with, changing nothing (`unread_refused`). -/
private def unresolvedFound (env : Env) (name : String) (why : Linger.Session.Names.Unread) :
    IO Found := do
  let (answer, text) := Linger.App.client.unresolved name (← Paths.stateDir) why
  say env text
  return recoveryFound answer

/-- The session `name` leads to now, `none` for none (`Names.find`); or, for a name a read of the
names directory tells nothing of, what its refusal finds once it said why (`unresolvedFound`), so
that no command takes it for a name that leads nowhere. -/
private def findNamed (env : Env) (name : String) : IO (Except Found (Option Names.Ref)) := do
  match ← Names.find name with
  | .ok found =>
    return .ok found
  | .error why =>
    return .error (← unresolvedFound env name why)

/-- Why a command that found no live session starts nothing, as `Recovery.decide` answered of what
a read of the name's checkpoint found, `read`, in the words every command says of it
(`Recovery.says`, `unloaded_told`): no session holds the name, a newer linger wrote its checkpoint,
it is damaged, or its read failed, each staying as it is. -/
private def refusalText (s : Names.Ref) (read : Os.Found ByteArray) : IO String := do
  return Linger.App.client.unloaded .checkpoint s.name (← Paths.ckptPath s.id) read

/-- Say why a command that found no live session starts nothing, as `Recovery.decide` answered of
what a read of the name's checkpoint found, `read` (`refusalText`), and find that. -/
private def refused (env : Env) (s : Names.Ref) (answer : Answer) (read : Os.Found ByteArray) :
    IO Found := do
  say env (← refusalText s read)
  return recoveryFound answer

/-- What the daemon of `name` starts from, as `Recovery.decide` says from what a read of the name's
checkpoint found (`Resume.lookCkpt`), `create` when a new session may start: a refusal is the status
its command answers, and the line every command says of it (`refusalText`). -/
private def recoverFor (s : Names.Ref) (create : Bool) : IO Daemon.Recovered := do
  let read ← Resume.lookCkpt s.id
  match Linger.App.client.recover create read with
  | .fresh =>
    return .ok none
  | .resume ck =>
    return .ok (some (ck.vt, ck.cwd, ck.fields))
  | .refuse answer =>
    return .error ((Linger.App.cli.code answer).toUInt8, ← refusalText s read)

/-- Write what the daemon did to the report its command named, `start`'s, `resume`'s or an
attach's, whole, through a temporary sibling it renames onto it, so that the command, which reads
it as soon as it is there (`awaitReport`), never reads half of one. -/
private def writeReport (path : String) (report : Linger.Session.Start.Report) : IO Unit := do
  Os.Shell.writeFile Linger.Os.Env.fileMode s!"{path}.tmp" (ByteArray.mk report.encode.toArray)
  IO.FS.rename s!"{path}.tmp" path

/-- The ticket of the request whose report is at `report`. The command makes it before it begins the
daemon; whoever removes it, the daemon at its commit point or the command once its wait ran out,
decides whether the program runs, and a command that is gone as the daemon removes it called its
request off (`daemonRequest`). -/
private def ticketPath (report : String) : String := s!"{report}.ticket"

/-- Take the ticket of the request at `report`: `true` when this process removed it, and `false`
when it could not, the other side having removed it first, since of two unlinks of one name only
one succeeds. -/
private def takeTicket (report : String) : IO Bool := do
  try
    IO.FS.removeFile (ticketPath report)
    return true
  catch _ =>
    return false

/-- The wait lock of the request at `report`, `<report>.wait`: its command holds it from before it
begins the request's daemon until it reads no more of what that daemon reports, and then deletes its
file, holding it, and lets it go (`endWait`). A daemon that reported that its program started while
no command holds it removes that report, which nothing would read, and a daemon that ends the lock's
file (`settle`); one that reported that it started nothing waits for the lock to go, and then takes
its report back, unless the command took it (`reportTaken`). The kernel lets the lock go when its
holder dies, so that daemon hears that a command killed as it waited took nothing, and a daemon that
has yet to start its program hears that nobody waits for it, and starts nothing (`daemonRequest`).
-/
private def waitPath (report : String) : String := s!"{report}.wait"

/-- Take the wait lock of the request at `report` (`waitPath`), as its command does before it makes
the request's ticket: the descriptor it holds the lock by. The request's nonce makes the lock's
path the command's own, so no other process holds it. -/
private def holdWait (report : String) : IO UInt32 := do
  let fd ← Os.Shell.flock Linger.Os.Env.fileMode (waitPath report)
  if fd < 0 then
    throw (IO.userError s!"another process holds the wait lock {waitPath report}")
  return fd.toUInt64.toUInt32

/-- End a command's wait for the daemon of the request at `report`, whose wait lock it holds as
`fd`: delete the lock's file, holding it, and let the lock go. A report that the daemon started
nothing, which this command did not take, stays for that daemon, which takes it back once the lock
went, so that it keeps how the request ended, which nothing told (`reportTaken`); a report that the
program started, which nothing reads now, goes, as one does that a daemon writes once no command
waits (`settle`). -/
private def endWait (report : String) (fd : UInt32) : IO Unit := do
  try
    Os.Shell.unlinkHeld fd (waitPath report)
  catch _ =>
    pure ()
  close fd
  try
    if
        Linger.Session.Start.Report.decode (← IO.FS.readBinFile report).toList matches
          some .started then
      IO.FS.removeFile report
  catch _ =>
    pure ()

/-- What the daemon of the request at `report` does once it has reported that its program started,
and as it ends, once the request's end was decided (`reportTaken`): while no command holds the
request's wait lock, that command's wait having ended or the command having died, it removes the
report, which nothing would read, and the lock's file, holding the lock as it deletes it, as only a
holder deletes a lock file; while one does, that command reads the report, or removes it, and
deletes the file itself as its wait ends (`endWait`). It throws nothing: what it cannot remove
stays. -/
private def settle (report : String) : IO Unit := do
  try
    unless ← Os.Shell.lockHeld (waitPath report) do
      try
        IO.FS.removeFile report
      catch _ =>
        pure ()
      if ← System.FilePath.pathExists (waitPath report) then
        let fd ← Os.Shell.flock Linger.Os.Env.fileMode (waitPath report)
        if fd ≥ 0 then
          let held := fd.toUInt64.toUInt32
          try
            Os.Shell.unlinkHeld held (waitPath report)
          finally
            close held
  catch _ =>
    pure ()

/-- How long `start` and `resume` wait for their daemon's report before they take the request's
ticket: the client's `startWaitMs`, past the hang bound (`patient`). Past it, they wait on only
while a daemon that took the ticket first lives, at most `takenWaitMs` more (`awaitReport`). -/
private abbrev startWaitMs : Nat := Linger.App.client.startWaitMs

/-- How much longer than its wait, `startWaitMs` or an attach's `socketWaitCapMs`, a command waits
for a daemon that took its request's ticket first to report or end: the client's `takenWaitMs`
(`patient`). Past it, the command says that it cannot tell whether the program started, which
that daemon decides (`awaitReport`). -/
private abbrev takenWaitMs : Nat := Linger.App.client.takenWaitMs

/-- **Decide who tells how the request at `report` ended**, as its daemon does once it wrote that it
started nothing, its command waiting at most `capMs` and then `takenWaitMs` more for it: it waits
while the command holds the request's wait lock, which the command does until it reads no more of
what the daemon reports (`endWait`), every 10 ms for at most as long as that command waits, and
then takes its report back, one unlink, which only one of the two makes, as the command takes it
(`takeReport`): `true` when the command took it first, so that the command told how the request
ended, and `false` when this daemon took it back, so that nothing did. -/
private def reportTaken (report : String) (capMs : Nat) : IO Bool := do
  let deadline := (← monotonicMs) + capMs + takenWaitMs
  let waits : IO Bool := do
    try
      Os.Shell.lockHeld (waitPath report)
    catch _ =>
      pure false
  while ← waits do
    unless ← nap deadline 10 do
      break
  match ← (IO.FS.removeFile report).toBaseIO with
  | .ok () =>
    return false
  | .error (.noFileOrDirectory ..) =>
    return true
  | .error _ =>
    return false

/-- What the daemon of a request that started nothing keeps of how it ended once no command took its
report, so that nothing told it (`Process.keeps`): the line it reported, in its log, unless it is
there already (`logged`), as every line is that no session holds the name, and, of a request that
failed, the status it reported, as the ending of the session `id` in its end record, holding the
session's locks, taken at one attempt so that a start that took the ID since keeps it, when this
daemon took the request's ticket at its commit point (`committed`), so that the session is its own,
or no session of the ID is there, its checkpoint or its end record, so that it replaces no other
session's: the end record, its log and the name that leads to it then tell the ending, as `wait`
does, until a start or a kill takes the name. It throws nothing. -/
private def keepEnding (id : String) (r : Linger.Session.Start.Report) (committed logged : Bool) :
    IO Unit := do
  let line : Option (List UInt8) :=
    match r with
    | .saved why | .failed _ why | .missing why => some why
    | .started | .running => none
  if let some why := line then
    unless logged || r matches .missing _ do
      Daemon.report s!"linger: {String.fromUTF8Lossy why.toByteArray}"
  if let .failed status _ := r then
    discard <|
        (Paths.withSessionLock id do
            let there :=
              (← Paths.thereAt (← Paths.ckptPath id)) || (← Paths.thereAt (← Paths.recordPath id))
            if committed || !there then
              Record.save id (flush := true) (.ended (.exited status))).toBaseIO

/-- The daemon's side of a request (`daemonRequest`): what the daemon's session is given of it, and
what the daemon does once the request has ended. -/
private structure Asked where
  /-- What the daemon's session is given of the request (`Daemon.serve`). -/
  req : Daemon.Request
  /-- What the daemon does once `serve` returned or threw and it told what it held, of whether its
  log says why the request started nothing: it decides who told how the request ended, and keeps
  that ending or drops the session's ID as the process says (`Process.keeps`). -/
  finish : Bool → IO Unit

/-- The daemon's side of the request at `report`, for the session `id`, whose command waits at most
`capMs` and then `takenWaitMs` more for it: it takes the ticket at most once, and writes the report
only holding it, so a command that took the ticket gets no report after its answer. At its commit
point it takes the ticket as the command's own where no command holds the request's wait lock
(`waitPath`), which the kernel let go as that command went, stopped by a person or killed, while it
waited: such a command called its request off, as one that takes the ticket as it goes does
(`Start.Step`), so that nothing starts for nobody; a look at that lock that fails tells nothing, and
reads as a command that waits. A report that its program started it removes again when no command
waits for it (`settle`). Once the request ended (`Asked.finish`), the process decides what it keeps
(`Process.keeps`) of whether the command took the ticket, so that this daemon started nothing, or
the report it wrote that it started nothing, which one unlink decides (`reportTaken`): of a request
the command told, nothing, its ID's entries and files going unless a session of the ID is there
(`Names.dropOwn`), and of one nothing told, its ending (`keepEnding`). -/
private def daemonRequest (report id : String) (capMs : Nat) : IO Asked := do
  let took ← IO.mkRef (none : Option Bool)
  let committed ← IO.mkRef false
  let wrote ← IO.mkRef (none : Option Linger.Session.Start.Report)
  let takeOnce : IO Bool := do
    if let some held← took.get then
      return held
    let held ← takeTicket report
    took.set (some held)
    return held
  -- the commit point's take, when it is the first, decides that the session is this daemon's, but
  -- for a command that went while it waited, which called its request off
  let take : IO Bool := do
    if (← took.get).isNone && (← takeOnce) then
      let waits ←
        try
          Os.Shell.lockHeld (waitPath report)
        catch _ =>
          pure true
      if waits then
        committed.set true
      else
        took.set (some false)
    takeOnce
  let tell (r : Linger.Session.Start.Report) : IO Unit := do
    if ← takeOnce then
      writeReport report r
      if r matches .started then
        settle report
      else
        wrote.set (some r)
  let finish (logged : Bool) : IO Unit := do
    let taken ←
      match ← took.get, ← wrote.get with
      | some false, _ =>
        pure (some true)
      | some true, some _ =>
        some <$> reportTaken report capMs
      | _, _ =>
        pure none
    if let some taken := taken then
      if Linger.Session.process.keeps taken then
        if let some r← wrote.get then
          keepEnding id r (← committed.get) logged
      else
        Names.dropOwn id
    settle report
  return { req := { take, tell }, finish }

/-- The daemon of the session `name`, with ID `id`, its program `cmd` run in `cwd`, as `__daemon`
runs it for the client `client`, with the environment its command handed it, `handed`, if any, for
the request of the attach that began it at `report` (`daemonRequest`): it takes the request's ticket
at its commit point, as the daemon of `start` does, and starts nothing when the attach took it
first, and it reports why it started nothing, holding the ticket, as `serveRequest` reports a
start's: once it has let go of the name, its socket, its notify socket and its locks, and before it
ends. A failure before it said why is reported as linger's own failure, on the line that names the
session and says that it did not start, or, when its checkpoint was to be read, resume, but when its
claim of the name's locks gave up on a daemon that answered for the session, live or ended, which
the attach then finds (`Daemon.Request.heard`), the daemon reports nothing and takes the ticket, so
that none is left. A session it started gets no report: the attach finds it listening. A failure it
throws, it writes to its log after `linger: `, once, as `main` writes any error, and before it
reports, so that the log says why by the time the attach answers; it then answers `notDone`. As it
ends, it drops its ID or keeps how its request ended, as who told it decides (`Asked.finish`), and
removes what it reported, and the request's wait lock, when no command waits for them (`settle`). -/
def serveDaemon (report id name cwd client : String) (cmd : List String)
    (handed : Option (List (List UInt8))) : IO Answer := do
  let asked ← daemonRequest report id socketWaitCapMs
  let req := asked.req
  let told ← IO.mkRef false
  let held ← IO.mkRef (none : Option Linger.Session.Start.Report)
  let heard ← IO.mkRef (none : Option Linger.Session.Start.Heard)
  let resumes ← IO.mkRef false
  let tells (r : Linger.Session.Start.Report) : IO Unit := do
    told.set true
    unless r matches .started do
      held.set (some r)
  -- a checkpoint that cannot be read was to be resumed
  let recover (create : Bool) : IO Daemon.Recovered := do
    resumes.set true
    let recovered ← recoverFor { name, id } create
    resumes.set (recovered matches .ok (some _))
    return recovered
  try
    let saver ← Resume.saver Session.impl id
    Daemon.serve Session.impl id name cwd cmd saver (Resume.dropCkpt id) recover (recordFile id)
        client (asks :=
        { req with
          tell := tells, heard := (heard.set <| some ·) })
        (handed := handed)
    return .done
  catch err =>
    unless ← told.get do
      match ← heard.get with
      | some .live | some .ended =>
        discard <| req.take
      | _ =>
        let verb := if ← resumes.get then "resume" else "start"
        tells
            (.failed (Linger.App.cli.code .failed).toUInt8
              s!"session '{name}' did not {verb}: {err}".toUTF8.toList)
    Daemon.report s!"linger: {err}"
    return .notDone
  finally
    if let some r← held.get then
      req.tell r
    asked.finish true

/-- Serve the request at `report` for the session `name`, with ID `id`, which would `verb` it:
`serve` is given the daemon's side of it (`daemonRequest`), which reports what the daemon did once.
A report that the program runs is told at once; any other, that the daemon starts nothing, once
`serve` has returned or thrown, the daemon having let go of the name, its socket, its notify socket
and its locks, whose files go with them, so that a command that follows the answer finds none of
them. A failure before a report is reported too, as what the daemon's claim of the name's locks
heard of the daemon that holds them as it gave the claim up (`Daemon.Request.heard`), and nothing
else, so that no connection lost or silent is taken for a live daemon: `running` for a live one, and
for one that ended, that its daemon holds the name until its last writes are over
(`Daemon.endingLine`), the command's refusal; and else as linger's own failure, on the line that
names the session and says that it did not `verb`, and why. A failure `serve` throws, the daemon
writes to its log after `linger: `, once, as `main` writes any error, and before it reports, so that
the log says why by the time the command answers; it then answers `notDone`. As it ends, it drops
its ID or keeps how its request ended, as who told it decides (`Asked.finish`), and removes what it
reported, and the request's wait lock, when no command waits for them (`settle`). -/
private def serveRequest (report id name verb : String) (serve : Daemon.Request → IO Unit) :
    IO Answer := do
  let asked ← daemonRequest report id startWaitMs
  let req := asked.req
  let logged ← IO.mkRef false
  let told ← IO.mkRef false
  let held ← IO.mkRef (none : Option Linger.Session.Start.Report)
  let heard ← IO.mkRef (none : Option Linger.Session.Start.Heard)
  let tell (r : Linger.Session.Start.Report) : IO Unit := do
    told.set true
    if r matches .started then
      req.tell r
    else
      held.set (some r)
  try
    serve
        { req with
          tell, heard := (heard.set <| some ·) }
    return .done
  catch err =>
    unless ← told.get do
      match ← heard.get with
      | some .live =>
        tell .running
      | some .ended =>
        tell (.failed (Linger.App.cli.code .notDone).toUInt8 (Daemon.endingLine name).toUTF8.toList)
      | _ =>
        tell
            (.failed (Linger.App.cli.code .failed).toUInt8
              s!"session '{name}' did not {verb}: {err}".toUTF8.toList)
    Daemon.report s!"linger: {err}"
    logged.set true
    return .notDone
  finally
    if let some r← held.get then
      req.tell r
    asked.finish (← logged.get)

/-- The daemon `start` began for the client `client`, with the environment its command handed it,
`handed`, if any, which reports what it did as `serveRequest` says. -/
def serveStart (report id name cwd client : String) (argv : List String)
    (handed : Option (List (List UInt8))) : IO Answer := do
  serveRequest report id name "start" fun req => do
      let saver ← Resume.saver Session.impl id
      Daemon.serve Session.impl id name cwd argv saver (Resume.dropCkpt id)
          (recoverFor { name, id }) (recordFile id) client (some req) (handed := handed)

/-- The report a command named, once its daemon has written it, taken: read, and then removed, one
unlink, which only one of the command and its daemon makes (`reportTaken`), so that the command
tells only a report it removed, and a daemon that took its report back before the command did
keeps how its request ended, which nothing told then. A report that is not there, as before its
daemon writes it and once that daemon took it back, is none, whether the look, the read or the
unlink finds it gone, so that the command tells nothing of a report it read and its daemon took
back; any other failure throws, as a report the command cannot read does. -/
private def takeReport (path : String) : IO (Option (Option Linger.Session.Start.Report)) := do
  match ← (System.FilePath.metadata path).toBaseIO with
  | .ok _ =>
    pure ()
  | .error (.noFileOrDirectory ..) =>
    return none
  | .error err =>
    throw err
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .error (.noFileOrDirectory ..) =>
    return none
  | .error err =>
    throw err
  | .ok bytes =>
    match ← (IO.FS.removeFile path).toBaseIO with
    | .ok () =>
      return some (Linger.Session.Start.Report.decode bytes.toList)
    | .error (.noFileOrDirectory ..) =>
      return none
    | .error err =>
      throw err

/-- How a command's wait for the daemon it began ended. -/
private inductive Waited where
  /-- The daemon took the ticket and reported: what, or `none` for a report that is no report. -/
  | told (report : Option Linger.Session.Start.Report)
  /-- The command took the ticket, so the daemon starts nothing: once the wait ran out
  (`timedOut`), or once the daemon ended before its commit point. -/
  | took (timedOut : Bool)
  /-- The daemon took the ticket and ended without reporting. -/
  | silent
  /-- The daemon took the ticket and neither reported nor ended within `takenWaitMs` past the
  command's wait: that daemon decides whether the program starts, and the command cannot tell. -/
  | untold
  /-- A daemon answers on the name's socket, as an attach looks for: the connection. -/
  | answered (fd : UInt32)

/-- The report a daemon this command began writes, looked for every 10 ms while that daemon lives,
after the name's socket for an attach (`answers`), and taken as soon as it is there (`takeReport`):
the daemon writes it whole, through a temporary sibling it renames onto it (`writeReport`), so a
report found is never half of one, and it writes it before it ends, so none appears once it has
ended. Once `capMs` has passed, the command takes the request's ticket, and the daemon then starts
nothing; when the daemon took it first, the command waits on while the daemon lives, until it
reports or ends, at most `takenWaitMs` more, and then gives up, `untold`: what a daemon does past
its commit point waits on no other process, but one that hangs there, as one whose first write
waits on a FIFO, would otherwise hold the command as long as it lives; the daemon decides whether
the program starts. Of a report the command did not take, the daemon removes one that its program
started, as the command does once its wait ended (`settle`, `endWait`), and one that it started
nothing it leaves for the command while the command holds the request's wait lock, at most as long
as the command waits, and then takes back, keeping how its request ended, which nothing told
(`reportTaken`): such a daemon ends only once its report was taken or taken back. A report its
daemon took back is none, even one the command read before it, so that a command held in a look
past its whole wait, as between its look at the socket and its look at the report, goes on to find
what its next look finds, another daemon that took the name since among them. Each look asks first
whether the daemon lives, so that a look after its end sees all that came before it: its report,
or another daemon that took the name, and the last comes once the wait's deadline has passed. A
command that reaches another daemon once its own has ended takes its own's ticket and removes its
report, which nothing else reads, so that nothing of its request is left, and a report it took once
its daemon has ended, as of one killed since it wrote it, gives way to another daemon that answers,
which took the name since, as the look after that end would find it. While its own lives, that
daemon decides its ticket (`serveDaemon`). -/
private def awaitReport (pid : UInt32) (report : String) (capMs : Nat := startWaitMs)
    (answers : IO (Option UInt32) := pure none) : IO Waited := do
  let deadline := (← monotonicMs) + capMs
  let mut bounded := true
  repeat
    let ended := !(← alive pid)
    if let some fd← answers then
      unless ← alive pid do
        discard <| takeTicket report
        try
          IO.FS.removeFile report
        catch _ =>
          pure ()
      return .answered fd
    if let some told← takeReport report then
      unless ← alive pid do
        if let some fd← answers then
          return .answered fd
      return .told told
    if ended then
      return if ← takeTicket report then .took false else .silent
    if bounded then
      unless ← nap deadline 10 do
        if ← takeTicket report then
          return .took true
        bounded := false
    else
      unless ← nap (deadline + takenWaitMs) 10 do
        return .untold
  return .silent

/-- Take the wait lock of the request at `report` for the session `s` (`holdWait`), which keeps any
prune from taking the session's ID from then on, look at its name again, which then leads to the
ID, and let the claim of a fresh ID go (`Names.recheck`), make the request's ticket, then begin its
daemon, `Env.exe` with `args` (`beginDaemon`): the daemon's pid and the descriptor the command holds
the lock by until its wait ends (`endWait`). A daemon that could not begin leaves no ticket and no
lock, and the ID nothing unless its session is there (`Names.dropOwn`). -/
private def beginRequest (env : Env) (s : Names.Ref) (report log : String) (args : List String) :
    IO (UInt32 × UInt32) := do
  let wait ← holdWait report
  try
    Names.recheck s
    Os.Shell.writeFile Linger.Os.Env.fileMode (ticketPath report) ByteArray.empty (fresh := true)
  catch err =>
    endWait report wait
    throw err
  try
    return (← beginDaemon env log args, wait)
  catch err =>
    discard <| takeTicket report
    endWait report wait
    Names.dropOwn s.id
    throw err

/-- Start `name`'s daemon detached for an attach, running `Env.exe` as `__daemon report id name cwd
client cmd...`, with its output appended to `Paths.logPath`, for the client `Env.client`, once the
request's wait lock is taken and its ticket made (`beginRequest`): the daemon reports at `report`
why it started nothing, if it did (`serveDaemon`), and starts nothing once the attach took the
ticket. Returns the daemon's pid once that program has started, without waiting for it to listen,
and the descriptor of the request's wait lock; `connectUpsert` waits for its socket or its
report. -/
private def spawnDaemon (env : Env) (s : Names.Ref) (report cwd : String) (cmd : List String) :
    IO (UInt32 × UInt32) := do
  beginRequest env s report (← Paths.logPath s.id)
      (["__daemon", report, s.id, s.name, cwd, env.client] ++ cmd)

/-- End, once, the wait of an attach for the daemon `began` holds, its pid, where it reports and
the descriptor of the request's wait lock while the attach waits (`connectUpsert`): let the lock go
and remove what that daemon reported (`endWait`), as the attach does once a daemon spoke to it
(`attachSpoken`) and as it ends (`cmdAttach`). -/
private def endBegan (began : IO.Ref (Option (UInt32 × String × Option UInt32))) : IO Unit := do
  if let some (pid, report, some wait)← began.get then
    began.set (some (pid, report, none))
    endWait report wait

/-- What `start` says when a live session holds the name, `refused`: that it is running. What it
says of a saved one, the daemon it began says, holding the name's locks (`Daemon.savedLine`). -/
private def startRefused (env : Env) (s : Names.Ref) : IO Found := do
  say env s!"session '{s.name}' is running"
  return .refused

/-- Say `line`, the whole line the daemon a command began reported, or `fallback` for one whose
bytes are not UTF-8, and find `found`. -/
private def toldLine (env : Env) (line : List UInt8) (fallback : String) (found : Found) :
    IO Found := do
  say env (Client.replyText fallback line)
  return found

/-- What a command finds of the daemon it began that started nothing, answering `status`
(`Start.Report.failed`): `refused` for a refusal, and otherwise the status a shell or `env` reports
for a program that did not start, linger's own failure among them. -/
private def failedFound (status : UInt8) : Found :=
  match Linger.App.cli.ofCode status.toUInt32 with
  | .notDone => .refused
  | _ => .unstarted status

/-- The most bytes of the end of a daemon's log a command quotes (`lastLogLine`). -/
private abbrev logLineCap : Nat := 4096

/-- **The last line of the log at `log`**, as the daemon a command began wrote it last, which the
command quotes when that daemon ended, or did not answer, without saying why, since nothing keeps
that log once the request ended: the log read whole, as linger reads each file it keeps, of which
it keeps only the last lines, at most `logLineCap` bytes (`Os.Tail`), decoded as UTF-8 with each
byte that is not replaced; `none` when the log is no regular file, cannot be read, or holds no
whole line within them. Its bytes are untrusted, and a command says them as it says every line,
each control a visible mark (`Said.drawn`). -/
private def lastLogLine (log : String) : IO (Option String) := do
  try
    unless (← System.FilePath.metadata log).type == .file do
      return none
    let tail := ({} : Os.Tail).add logLineCap (← IO.FS.readBinFile log)
    let lines := (String.fromUTF8Lossy (tail.lines logLineCap)).splitOn "\n"
    return (lines.filter (!·.isEmpty)).getLast?
  catch _ =>
    return none

/-- What a command says of the log at `log` of the daemon it began, once its wait for it ended as
`waited`: when that daemon ended, or did not answer, without saying why, the log's last line
(`lastLogLine`), or that it says nothing, read while the command holds the request's wait lock,
which keeps any prune from the log, since nothing keeps that log once the request ended
(`Names.dropOwn`); nothing otherwise. -/
private def endingOf (log : String) (waited : Waited) : IO String := do
  unless waited matches .took _ | .silent do
    return ""
  match ← lastLogLine log with
  | some line =>
    return s!"its log ends: {line}"
  | none =>
    return "its log says nothing"

/-- Wait for the daemon `pid` a command began to end, once the command's wait for it ended as
`waited` and the command let the request's wait lock go, when the command took a report of it that
it started nothing: that daemon then decides who told how the request ended, and, the command having
told it, drops what the request left of the session's ID (`Process.keeps`) and ends, which this
waits for, every 10 ms for at most `takenWaitMs`, so that a command finds none of it once its answer
is out. -/
private def awaitDaemonEnd (pid : UInt32) (waited : Waited) : IO Unit := do
  let ends :=
    match waited with
    | .told (some .started) => false
    | .told _ => true
    | _ => false
  if ends then
    let deadline := (← monotonicMs) + takenWaitMs
    while ← alive pid do
      unless ← nap deadline 10 do
        return

/-- **Put back what the daemon of the session `id` left once it was killed before it said that its
program runs**, as a command does of the daemon it began that ended without a word, before it took
the request's ticket or once it had (`Waited.took`, `Waited.silent`), before it looks at the name
again or drops the ID: holding the ID's locks, taken at one attempt each, whose failure leaves every
file as it is, an end record that says the session runs goes, as the daemon would have put it back
(`Record.restore`), where no checkpoint holds the session, which a new session's first save, its
loop's, had not placed, so that the record tells of a session that, as far as its command heard,
never ran; a record that cannot be read, does not decode or says anything else stays, as does every
file where a checkpoint is there or cannot be looked at. It throws nothing. -/
private def putBackUnsaved (id : String) : IO Unit := do
  try
    Paths.withSessionLock id do
        if
            (← (System.FilePath.metadata (← Paths.ckptPath id)).toBaseIO) matches
              .error (.noFileOrDirectory ..) then
          if (← Record.load id).bind Linger.Session.Record.decode matches some (.running _) then
            Record.restore id none
  catch _ =>
    pure ()

/-- What `start` found once its wait ended: `done` exactly when the program runs (`Start.answer`);
`refused`, saying which session holds the name, for a refusal: a live one (`startRefused`), or a
saved one, on the line its daemon said (`Daemon.savedLine`); for a program that could not start, the
status a shell or `env` reports, saying the line its daemon reported (`toldLine`); `late` when the
daemon did not answer within `capMs`, as while its session's first writes wait on a slow disk, so it
starts nothing; and `untold` when the daemon took the ticket and did not say within `takenWaitMs`
more, saying that the command cannot tell whether the program started, which that daemon decides,
and where its log is, which keeps how it ended (`Process.keeps`). A report that is no report, or a
daemon that ended without one, is linger's own failure. Of a daemon that ended, or did not answer,
without saying why, it says `ending`, what that daemon's log ends with (`endingOf`), since nothing
keeps that log. An attach finds of the daemon it began what `start` finds of its own, through this
(`connectUpsert`). -/
private def startStatus (env : Env) (s : Names.Ref) (log : String) (waited : Waited)
    (ending : String) (capMs : Nat := startWaitMs) : IO Found := do
  let said := if waited matches .untold then none else some (waited matches .told (some .started))
  match Linger.Session.process.answer (waited matches .took _) said, waited with
  | .started, _ =>
    return .done
  | .notStarted, .told (some .running) =>
    startRefused env s
  | .notStarted, .told (some (.saved line)) =>
    toldLine env line s!"session '{s.name}' is saved" .refused
  | .notStarted, .told (some (.failed status line)) =>
    toldLine env line s!"session '{s.name}' did not start: no reason" (failedFound status)
  | .notStarted, .told none =>
    do
      say env s!"session '{s.name}' did not start: the daemon's report is unreadable"
      return .unknown
  | .notStarted, .took true =>
    do
      say env
          s!"session '{s.name}' did not start: its daemon did not answer within \
        {capMs / 1000} s, so it starts nothing ({ending})"
      return .late
  | .notStarted, .took false =>
    do
      say env s!"session '{s.name}' did not start: its daemon ended first ({ending})"
      return .unknown
  | .notStarted, _ =>
    do
      say env s!"session '{s.name}': its daemon ended without saying whether it started ({ending})"
      return .unknown
  | .unknown, _ =>
    do
      say env
          s!"session '{s.name}': its daemon has not said within {(capMs + takenWaitMs) / 1000} s \
          whether it started (see {log})"
      return .untold

/-- What one ask of the `info` of the daemon that answers for the session `s` tells of it, within
the one-shot reply budget, as the process reads a look (`Process.heard`): `none` when it tells
nothing, the connection lost or the daemon silent. -/
private def heardOf (s : Names.Ref) : IO (Option Linger.Session.Start.Heard) := do
  return Linger.Session.process.heard
      (← lookFor s.id ((← monotonicMs) + Client.replySilenceMs.toNatClampNeg))

/-- `start`: run `argv` exactly, with no shell, in a new session named `name`, in this directory and
with this environment, and return once the program runs, the record that says so in place before it
starts, which waits for no flush and for no save (`Process.begins`, `one_owner`): the session's
first save follows. A session that holds the name is refused, saying which, and never resumed
(`Start.result`): a live one, whose daemon answers, as one ask of its `info` tells (`heardOf`), and
a saved one, as the daemon `start` begins says holding the name, which alone says whether a saved
session holds it or none does, so that no session that starts or resumes meanwhile is taken for one.
An ended one, whose daemon says that it ended, holds the name only until its last writes are over:
the daemon `start` begins waits for it as it claims the name, and refuses it only once that claim's
wait passed, saying so (`Daemon.claimRetry`, `Daemon.endingLine`); and of a daemon that tells
nothing, its connection lost or silent, that daemon asks again. A program that cannot start finds
the status a shell or `env` reports, 125 for its directory, 127 when not found and 126 when not
runnable, and a session one of whose first writes fails, as one on a full disk does, finds 125,
linger's own failure, saying so; either leaves no session, checkpoint, record, socket, lock, log or
name behind once it answers, which its daemon drops once `start` took its report and which `start`
waits for (`awaitDaemonEnd`), while a daemon whose report `start` did not take keeps how its request
ended, as its end record, its log and its name tell it (`Process.keeps`, `serveRequest`). A daemon
that has not taken the request's ticket within `startWaitMs`, as while its session's first writes
wait on a disk that is slow, starts nothing, however long that disk then takes, and `start` says so,
`late`; one whose command goes meanwhile starts nothing either (`daemonRequest`); and `start` waits
for one that took it first while that daemon lives, at most `takenWaitMs` more, after which it says
that it cannot tell whether the program started, `untold` (`awaitReport`). However its wait ends, it
lets the request's wait lock go (`endWait`), once it read what the log ends with of a daemon that
ended, or did not answer, without saying why, which it says, since nothing keeps that log
(`endingOf`), and it drops the ID of one that ended first or without a word (`Names.dropOwn`), once
it put back what that daemon left of a session that never ran (`putBackUnsaved`). -/
private def cmdStart (env : Env) (s : Names.Ref) (argv : List String) : IO Found := do
  -- of a daemon that answers; whether a saved session holds the name, or none does, only the
  -- daemon that holds it says
  if let some heard← heardOf s then
    if let .held plan := Linger.Session.process.result heard false none then
      unless plan == .ending do
        return ← startRefused env s
  let report ← Paths.startReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
  let cwd := (← IO.Process.getCurrentDir).toString
  let log ← Paths.logPath s.id
  let (pid, wait) ←
    beginRequest env s report log (["__start", report, s.id, s.name, cwd, env.client] ++ argv)
  let (waited, ending) ←
    try
      let waited ← awaitReport pid report
      pure (waited, ← endingOf log waited)
    finally
      endWait report wait
  awaitDaemonEnd pid waited
  if waited matches .took false | .silent then
    putBackUnsaved s.id
    Names.dropOwn s.id
  startStatus env s log waited ending

/-- The daemon `resume` began for the client `client`, with the environment its command handed it,
`handed`, if any: `serveStart`'s, running only a saved session's program again, which keeps the
fields it saved. -/
def serveResume (report id name cwd client : String) (handed : Option (List (List UInt8))) :
    IO Answer := do
  serveRequest report id name "resume" fun req => do
      let saver ← Resume.saver Session.impl id
      Daemon.serve Session.impl id name cwd [] saver (Resume.dropCkpt id) (recoverFor { name, id })
          (recordFile id) client (some req) (resume := true) (handed := handed)

/-- The daemon that takes over the session the image this one replaced handed over at `path`, as
`__upgraded` runs it. -/
def serveUpgraded (id path : String) : IO Unit := do
  Daemon.adopt Session.impl id path ((← Resume.saver Session.impl id) false) (Resume.dropCkpt id)
      (recordFile id)

/-- The daemon a command began to take the session with ID `id` over from its daemon, the process
`pid`, which hands nothing over, as `__take-over` runs it, telling the command how far it went at
`report` (`Takeover.run`): it takes the session over from a daemon that linger's client reaches as
one of an older wire that cannot hand its session over (`Handover.Reach.of`), and boots it from
that daemon's last checkpoint, as an attach that may start nothing reads it (`recoverFor`). Once it
told a mark, and as it ends, it removes the report while no command waits for it, as the daemon of
a request does (`settle`). -/
def serveTakeover (report id : String) (pid : UInt32) : IO Unit := do
  try
    Linger.Session.Shell.Takeover.run Session.impl id report pid
        (fun fields => Linger.App.client.reach Linger.App.cli.build fields == .older)
        (recoverFor { name := ← Names.said id, id } false) (settle report)
        ((← Resume.saver Session.impl id) false) (Resume.dropCkpt id) (recordFile id)
  finally
    settle report

/-- A resumed session whose directory is gone runs in the home (`Paths.home`): say where it runs and
where it was saved, from its info fields start_dir and saved_dir. -/
private def sayMoved (env : Env) (s : Names.Ref) : IO Unit := do
  if let some (.ok info)← queryInfo s.id then
    if let some saved := info.lookup "saved_dir" then
      let ran := (info.lookup "start_dir").getD "$HOME"
      say env s!"session '{s.name}' resumed in {ran}: its directory {saved} is gone"

/-- What `resume` found once its wait ended: `done` exactly when the program runs (`Start.answer`),
again, saying where when its directory is gone, or in a live session that already runs it;
`missing`, as for a session that does not exist, when no session holds the name; for a saved session
that cannot be read or a program that cannot start, the status a shell or `env` reports, each saying
the line its daemon reported (`toldLine`); `late` when the daemon did not answer in time, so it
starts nothing; and `untold` when the daemon took the ticket and did not say within `takenWaitMs`
more, saying that the command cannot tell whether the program resumed, which that daemon decides,
and where its log is, which keeps how it ended (`Process.keeps`). A report that is no report, or a
daemon that ended without one, is linger's own failure. Of a daemon that ended, or did not answer,
without saying why, it says `ending`, what that daemon's log ends with (`endingOf`), since nothing
keeps that log. -/
private def resumeStatus (env : Env) (s : Names.Ref) (log : String) (waited : Waited)
    (ending : String) : IO Found := do
  let runs := waited matches .told (some .started) || waited matches .told (some .running)
  let said := if waited matches .untold then none else some runs
  match Linger.Session.process.answer (waited matches .took _) said, waited with
  | .started, .told (some .started) =>
    do
      sayMoved env s
      return .done
  | .started, _ =>
    return .done
  | .notStarted, .told (some (.missing line)) =>
    toldLine env line s!"no session '{s.name}'" .missing
  | .notStarted, .told (some (.failed status line)) =>
    toldLine env line s!"session '{s.name}' did not resume: no reason" (failedFound status)
  | .notStarted, .told _ =>
    do
      say env s!"session '{s.name}' did not resume: the daemon's report is unreadable"
      return .unknown
  | .notStarted, .took true =>
    do
      say env
          s!"session '{s.name}' did not resume: its daemon did not answer within \
        {startWaitMs / 1000} s, so it starts nothing ({ending})"
      return .late
  | .notStarted, .took false =>
    do
      say env s!"session '{s.name}' did not resume: its daemon ended first ({ending})"
      return .unknown
  | .notStarted, _ =>
    do
      say env s!"session '{s.name}': its daemon ended without saying whether it resumed ({ending})"
      return .unknown
  | .unknown, _ =>
    do
      say env
          s!"session '{s.name}': its daemon has not said within \
          {(startWaitMs + takenWaitMs) / 1000} s whether it resumed (see {log})"
      return .untold

/-- Before an attach or a resume of `name` with no daemon, whose session runs `cmd`, or its shell
when `cmd` is empty: write the latest tmux-resurrect save's pane of that name as its checkpoint
when no record names it (`Source.adopt`), refusing first what its daemon would refuse to resume it
with, a HOME that is unset or empty where the pane's directory is gone or a SHELL it would run
whose bytes are not UTF-8, so that the refusal writes nothing, holding the name, which another
process may hold while it reads, for up to `Wait.heldNameMs`, so the command resumes it as a saved
session; a name a record came to name meanwhile keeps it, and the command goes on with the session
that is there, saying so. -/
private def adoptPane (env : Env) (name : String) (cmd : List String) : IO Unit := do
  if ← env.source.adopt name cmd ((← monotonicMs) + Linger.App.client.heldNameMs) then
    say env s!"session '{name}' exists; using it, not the saved tmux pane"

/-- The saved directory of `s`'s session when the daemon a command begins for it would resume it in
HOME, that directory being gone: its checkpoint, a regular file, decodes and its directory is no
directory (`Env.resumeIn`); `none` otherwise. The command reads the checkpoint only to refuse
first what such a resume would refuse for HOME (`refuseBeforeStart`), and recovers nothing from
it: the daemon decodes it again holding the name, and alone loads a checkpoint that is no regular
file, such as a FIFO, which a read here would wait on and drain. -/
private def resumesHome (s : Names.Ref) : IO (Option String) := do
  let metadata ← (System.FilePath.metadata (← Paths.ckptPath s.id)).toBaseIO
  unless metadata.toOption.any (·.type == .file) do
    return none
  match Linger.App.client.recover false (← Resume.lookCkpt s.id) with
  | .resume saved =>
    if ← System.FilePath.isDir saved.cwd then
      return none
    return some saved.cwd
  | _ =>
    return none

/-- Before a command begins a daemon for `s` whose session runs `cmd`: refuse what that daemon
would refuse for a variable its session reads, on the line the daemon says it with, in the order
the daemon reads them, so that no daemon begins, takes the name's locks and refuses: where a
resume's saved directory is gone (`resumesHome`), no home in which it would run instead
(`Paths.home`, `Env.resumeIn`) or a HOME whose bytes are not UTF-8 (`Paths.pathVar`), and when
`cmd` is empty, so that the session runs its shell, a SHELL whose bytes are not UTF-8. The daemon
reads them of what the command hands it in the same way (`Start.varOf`), with the account's home
as this command reads it, and refuses such a one too, as where the directory goes between the
two. -/
private def refuseBeforeStart (s : Names.Ref) (cmd : List String) : IO Unit := do
  if let some dir← resumesHome s then
    discard <| IO.ofExcept (Linger.Os.Env.resumeIn s.name (← Paths.home) dir false)
  if cmd.isEmpty then
    discard <| Paths.pathVar "SHELL"

/-- Whether no session holds the name of the session `s`, as a holder of the name's locks says it:
this command takes them at once and, holding them, reads the name as the daemon `resume` begins
reads it holding them, through one ask of the `info` of a daemon that answers for it (`lookFor`),
read as the process reads a look (`Process.heard`), and whether a checkpoint is there, and finds it
missing exactly when that daemon's resume of them does (`Process.resumes`, `Start.resumeOf`);
`false` when another process holds them, as the daemon of a session that starts or resumes does,
which the daemon `resume` begins then waits for. -/
private def noneHolds (s : Names.Ref) : IO Bool := do
  try
    Paths.withSessionLock s.id do
        let look ← lookFor s.id ((← monotonicMs) + Client.replySilenceMs.toNatClampNeg)
        let saved ← Paths.thereAt (← Paths.ckptPath s.id)
        return (Linger.Session.process.heard look).map (Linger.Session.process.resumes · saved) ==
            some .missing
  catch _ =>
    return false

/-- `resume`: run a saved session's program again, an ended session's included, in its saved
directory and on its last screen, without attaching, and return once it runs. A live session is left
as it is, as one ask of its `info` tells (`heardOf`); one whose daemon says that it ended is resumed
once that daemon's last writes are over, which the daemon `resume` begins waits for as it claims the
name (`Daemon.claimRetry`); a name no record names resumes the latest tmux-resurrect save's pane of
that name (`adoptPane`); and of any other name, only a holder of the name's locks says whether a
saved session holds it: of a name with no checkpoint, `resume` itself, when it takes them at once
and finds none there, so that it begins no daemon for a name nothing holds (`noneHolds`), and else
the daemon it begins, which resumes only a saved session and says, holding them, that no session
holds the name when none does (`Start.resumeOf`), so that no session that starts meanwhile is taken
for none. What the daemon would refuse to resume a saved session with, a HOME that is unset or empty
where its saved directory is gone, or a HOME or SHELL its session would read whose bytes are not
UTF-8, is refused before the daemon begins (`refuseBeforeStart`), and before a pane's checkpoint is
written (`adoptPane`). A daemon that has not taken the request's ticket within `startWaitMs` starts
nothing, and `resume` says so, `late`, and `resume` waits for one that took it first while that
daemon lives, at most `takenWaitMs` more, after which it says that it cannot tell whether the
program resumed, `untold` (`awaitReport`). However its wait ends, it lets the request's wait lock go
(`endWait`), as `start` does, saying what the log ends with of a daemon that ended, or did not
answer, without saying why (`endingOf`), and it waits for a daemon whose report it took to end
(`awaitDaemonEnd`) and drops the ID of one that ended first or without a word (`Names.dropOwn`),
once it put back what that daemon left of a session that never ran (`putBackUnsaved`). -/
private def cmdResume (env : Env) (s : Names.Ref) : IO Found := do
  adoptPane env s.name []
  match ← heardOf s with
  | some .live =>
    return .done
  | _ =>
    -- whether a saved session holds the name, or none does, only a holder of its locks says: of a
    -- name with no checkpoint, this command, when it takes them at once and finds none there, and
    -- else the daemon it begins
    if ← Paths.thereAt (← Paths.ckptPath s.id) then
      refuseBeforeStart s []
    else
      if ← noneHolds s then
        return ← noSession env s.name
    let report ← Paths.startReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
    let cwd := (← IO.Process.getCurrentDir).toString
    let log ← Paths.logPath s.id
    let (pid, wait) ←
      beginRequest env s report log ["__resume", report, s.id, s.name, cwd, env.client]
    let (waited, ending) ←
      try
        let waited ← awaitReport pid report
        pure (waited, ← endingOf log waited)
      finally
        endWait report wait
    awaitDaemonEnd pid waited
    if waited matches .took false | .silent then
      putBackUnsaved s.id
      Names.dropOwn s.id
    resumeStatus env s log waited ending

/-- The answer of an attach whose daemon ended without listening, when the name's checkpoint
does not load or its read failed, so that daemon started nothing over it (`Recovery.decide`), with
what the read found, which says why (`refusalText`). `none` when there is no checkpoint or it
loads, which the daemon's log tells. -/
private def undecoded (name : String) : IO (Option (Answer × Os.Found ByteArray)) := do
  let read ← Resume.lookCkpt name
  match Linger.App.client.recover true read with
  | .refuse answer =>
    return some (answer, read)
  | _ =>
    return none

/-- Connect, spawning the daemon first if needed (attach-is-upsert), once at most for the command:
`began` holds the daemon it began at an earlier look, if any, and where that daemon reports, and the
client decides whether it begins one now (`Linger.App.client.starts`, `starts_once`), so that a
command whose daemon hung up before it said what it is, as one whose program cannot start does,
answers from what that daemon left and begins no other. The daemon it begins takes the request's
ticket at its commit point, as the daemon of `start` does (`spawnDaemon`). Without a socket, the
attach waits as `start` waits for its daemon (`awaitReport`), for a daemon to answer on the socket
as well as for the report: while the daemon it began lives, for `socketWaitCapMs` from this look,
after which it takes the ticket, so that the daemon starts nothing, unless the daemon took it first,
when it waits on while that daemon lives, at most `takenWaitMs` more, after which it says, as
`start` does, that it cannot tell whether the program started; once that daemon ended, it looks at
each once more: a daemon that lost the name ends only once another answers on its socket
(`claimRetry`), and one that waited for the name's locks the process's `claimWaitMs`, the hang bound
(`patient`), gave up on a holder taken as hung. Reaching another daemon once its own has ended, it
takes its own's ticket and removes its report, so that nothing of its request is left. It takes a
report as soon as it is there, whole (`writeReport`), and finds of its daemon what `start` finds of
its own (`startStatus`): the line the daemon reported (`toldLine`), or, once it took the ticket,
`late`, saying that nothing starts, but that it reads a report that no session holds the name as
`resume` does; that, of a daemon that ended without reporting, before it took the ticket or once it
had, it puts back what that daemon left of a session that never ran (`putBackUnsaved`), as `start`
does, and answers a checkpoint that does not decode with the refusal (`undecoded`); and that, once
such a daemon took the ticket, as one does whose session ended before the attach looked, it first
looks at the name once more (`lookAgain`), and finds the session that ended there as the attach
shows one, saying `start`'s line only when there is none. Without a connection, it gives what the
attach found, or the outcome of the session the second look showed. A daemon that finds another
daemon answering for the session reports nothing and takes the ticket (`serveDaemon`), but one whose
report comes once the attach answered, as when the attach reached another command's daemon, which
took the name the attach's daemon let go, while that daemon still lived, reports what nothing reads:
the attach, which holds the request's wait lock, the last of what `began` holds, until a daemon
speaks to it or it ends, removes a report that the program started then (`endBegan`), or the daemon
does, finding that the attach's wait ended (`settle`), and the daemon takes back one that it started
nothing once that lock went, keeping how its request ended (`reportTaken`). An attach no daemon
speaks to lets that lock go before it answers, once it read what the daemon's log ends with
(`endingOf`), and waits for a daemon it took a report of to end (`awaitDaemonEnd`), which then drops
what the request left of the session's ID, as the attach drops it of a daemon that ended first or
without a word (`Names.dropOwn`), so that nothing of the request is left once it answers. What the
daemon would refuse its session for, a HOME that is unset or empty where a resume's directory is
gone, or a HOME or SHELL it would read whose bytes are not UTF-8, is refused before it begins one,
on the line the daemon says it with (`refuseBeforeStart`). -/
private def connectUpsert (env : Env) (s : Names.Ref) (cmd : List String)
    (began : IO.Ref (Option (UInt32 × String × Option UInt32)))
    (lookAgain : IO (Option Client.Outcome)) : IO (Except (Except Found Client.Outcome) UInt32) :=
  do
  match ← Client.dial s.id with
  | .ok fd =>
    return .ok fd
  | .error .late =>
    return .error (.error (← unconnected env s.name))
  | .error _ =>
    -- Recovery, including its saved cwd, happens only after the daemon owns
    -- both resources. A parent-side load would race another runtime namespace.
    let cwd := (← IO.Process.getCurrentDir).toString
    if Linger.App.client.starts (← began.get).isSome then
      refuseBeforeStart s cmd
      let report ← Paths.startReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
      let (pid, wait) ← spawnDaemon env s report cwd cmd
      began.set (some (pid, report, some wait))
    let log ← Paths.logPath s.id
    let some (pid, report, _) ←
      began.get | throw (IO.userError s!"daemon for '{s.name}' did not come up (see {log})")
    -- a daemon that answers on the socket, or what the daemon this attach began reported, which it
    -- wrote once it let go of the name, before it ended, read as `start` reads its own; a daemon
    -- that ended without reporting leaves a checkpoint that does not decode as it is
    match
      ←
        awaitReport pid report socketWaitCapMs
            (do
              return (← Client.reach s.id).toOption) with
    | .answered fd =>
      sayMoved env s
      return .ok fd
    | waited =>
      -- no daemon speaks to this attach, which then ends: what the log says is read while the
      -- request's wait lock keeps any prune from it, and the wait ends before the answer, once a
      -- daemon that was told ended, so that nothing of the request is left
      let ending ← endingOf log waited
      endBegan began
      awaitDaemonEnd pid waited
      if let .told (some (.missing line)) := waited then
        return .error (.error (← toldLine env line s!"no session '{s.name}'" .missing))
      if waited matches .took false | .silent then
        putBackUnsaved s.id
      if waited matches .silent then
        if let some outcome← lookAgain then
          return .error (.ok outcome)
      if waited matches .took false | .silent then
        if let some (answer, ckpt)← undecoded s.id then
          return .error (.error (← refused env s answer ckpt))
        Names.dropOwn s.id
      return .error (.error (← startStatus env s log waited ending socketWaitCapMs))

/-- Reject an operand that is neither an exact name nor a well-formed `name@host` target: say the
name rule; it is `invalid`. -/
private def invalidTarget (env : Env) : IO Found := do
  say env s!"invalid session name or malformed name@host target (use {Paths.nameRule})"
  return .invalid

/-- Maximum simultaneous remote overview commands. -/
abbrev remoteQueryLimit : Nat := 4

/-- All remote overview commands share this polling window. -/
abbrev remoteQueryTimeoutMs : Nat := 3000

/-- Remote hosts for `-r`, each with its transport: the remotes file's hosts (`Remote.config`), or
none without `-r`, local only. With no `Env.remote`, `-r` is refused. -/
private def resolveRemotes (env : Env) (remote : Bool) :
    IO (Option (List (String × Linger.Target.Remote.Transport))) := do
  if !remote then
    return some []
  match env.remote with
  | none =>
    say env "no transport reaches a remote host: this caller runs none"
    return none
  | some remote =>
    return some (← remote.config)

/-- What a host answered `ls -r`: the records its `serve` listed (`Serve.Remote.heard`), that it
refused `serve`, as a linger without it does, that it welcomed as another build does, or that it
gave no answer linger reads. -/
private inductive Listed where
  /-- The records the host's `sessions/list` returned. -/
  | records (records : List Serve.Record)
  /-- It refused `serve` with a usage answer. -/
  | refused
  /-- It answered `initialize` with a welcome this linger does not read, as another build does. -/
  | unwelcomed
  /-- It gave no answer linger reads: the last lines its transport wrote to its standard error, or
  why the transport could not start, as clean text (`Remote.errorLines`). -/
  | silent (errors : List String)

/-- What a host's command wrote, read as `ls -r` reads it, of the messages linger kept of what its
`serve` wrote (`Remote.kept`): the records its `sessions/list` returned, its refusal of `serve`, a
welcome this linger does not read, or nothing linger reads, with what its transport wrote on
standard error. -/
private def listedOf (output : Command.Fed (List ExactJSON.Value)) : Listed :=
  let messages := output.stdout
  let silent := Listed.silent (Remote.errorLines output.stderr)
  match Linger.App.Serve.remote.heard messages output.exitCode with
  | .answered .done shows => (shows.records?.map .records).getD silent
  | .refused => .refused
  | _ => if Serve.Remote.unwelcomed messages then .unwelcomed else silent

/-- Four transport commands at most share a three-second command deadline, the bounded wait
linger keeps whatever the transport: a transport's own keepalives alone cannot bound a remote
command that never exits. Each host's command runs its `serve` (`Remote.argv`), which takes the
lines `Serve.Remote.lines` holds for `sessions/list` and ends with them: what it wrote is read as
it comes, a line at a time up to `hostLineCap`, keeping only what linger reads of it
(`Remote.kept`), and read as `Serve.Remote.heard` reads it, the records its `sessions/list`
returned, or a refusal of `serve`. The deadline ends the wait, not the answers: once it passes,
each remaining group is retired, and a command that had ended by itself before then answers as a
polled one does (`Command.Feeding.finish`), so that how late linger looks changes when it lists,
never what. Each host's answer, in host order, is the records, the refusal, the welcome of
another build, or no answer, with what its transport wrote on standard error, or why it could not
start; stop and join every remaining group. Signal waiters let a cancelled chooser's listing
retire the transports' isolated groups: a watched signal that comes before the waiters stop, even
while the groups are retired, ends the listing, which answers with the first that came
(`Watched.came`). -/
private def listRemotes (client : String)
    (hosts : Array (String × Linger.Target.Remote.Transport)) : IO (Except UInt8 (Array Listed)) :=
  do
  let signals ← IO.mkRef (#[] : Array (Std.Async.Signal.Waiter × Std.Async.AsyncTask Int))
  let jobs ← IO.mkRef (#[] : Array (Nat × IO.Ref (Option (Command.Feeding (List ExactJSON.Value)))))
  let listed ←
    try
      for signal in [Std.Async.Signal.sigterm, .sigint, .sighup] do
        let waiter ← Std.Async.Signal.Waiter.mk signal true
        try
          let task ← waiter.wait
          signals.modify (·.push (waiter, task))
        catch e =>
          waiter.stop
          throw e
      let deadline := (← monotonicMs) + remoteQueryTimeoutMs
      let mut outputs : Array Listed := Array.replicate hosts.size (.silent [])
      let mut next := 0
      while next < hosts.size || !(← jobs.get).isEmpty do
        if let some signal← ({ waiters := ← signals.get } : Os.Shell.Watched).came then
          return .error signal
        if (← monotonicMs) ≥ deadline then
          break
        while
          next < hosts.size && (← jobs.get).size < remoteQueryLimit && (← monotonicMs) < deadline do
          let index := next
          next := next + 1
          let pending ← IO.mkRef none
          jobs.modify (·.push (index, pending))
          try
            if let cmd :: args := Linger.Target.Remote.argv hosts[index]!.2 then
              pending.set
                  (some
                    (←
                      Command.startFeeding cmd args.toArray
                          (Linger.App.Serve.remote.lines client "sessions/list"
                              (Serve.Listed.json { names? := none })).toUTF8
                          Remote.kept))
          catch err =>
            outputs := outputs.set! index (.silent (Remote.errorLines (toString err)))
        let mut running := #[]
        for (index, pending) in ← jobs.get do
          try
            if let some output← Command.Feeding.poll pending then
              outputs := outputs.set! index (listedOf output)
          catch _ =>
            pure ()
          if (← pending.get).isSome then
            running := running.push (index, pending)
        jobs.set running
        if !running.isEmpty then
          unless ← nap deadline 5 do
            break
      -- what came before the deadline counts after it: a command that ended by itself answers
      -- once its group is retired, whether or not linger polled it in time
      for (index, pending) in ← jobs.get do
        try
          if let some output← Command.Feeding.finish pending then
            outputs := outputs.set! index (listedOf output)
        catch _ =>
          pure ()
      pure outputs
    finally
      for (_, pending) in ← jobs.get do
        try
          Command.Feeding.stop pending
        catch _ =>
          pure ()
      for (waiter, _) in ← signals.get do
        waiter.stop
  if let some signal← ({ waiters := ← signals.get } : Os.Shell.Watched).came then
    return .error signal
  return .ok listed

/-- Local attention counts, the text `ls --summary` gives, computed in the calling process: the
daemons it asks, all of them together, are given the client's `summaryMs`, the hang bound
(`patient`), since a summary counts attention and has no unknown count to show for a daemon that
has not answered. A daemon whose end record says what it saw is not asked. -/
private def summaryText : IO String := do
  let rows ← localRows (some ((← monotonicMs) + Linger.App.client.summaryMs)) (statusOnly := true)
  return Linger.Display.status.summary
      (rows.map fun info => (Linger.Display.Listing.statusOf info).attention)

/-- How long an attached client's sample waits for the daemons it asks, all of them together, and
then for the notification texts it asks: a second, so that a detach waits for a sample at most
that long. A sample is a provisional view, which the next one replaces: a live session whose
daemon has not answered within it counts what the sample before counted for it
(`Linger.Display.listing.held`), so that a late daemon changes no count and is told no second
time. -/
private def titleSampleMs : Nat := 1000

/-- What the attach client says once it handed its terminal back, of the session `name`, when its
daemon did not take `unsent` bytes typed for it, those it held and those it read of its terminal as
it left (`Client.attach`): how many, as linger's client says it (`Linger.App.client.unsentSays`),
on a terminal just handed back, which a hung-up one cannot show. -/
private def unsentSaid (env : Env) (name : String) (unsent : Nat) : IO Unit := do
  try
    sayFresh env (Linger.App.client.unsentSays name unsent)
  catch _ =>
    pure ()

/-- One attention sample for a client attached to `own` since `since`: each local session's
attention, which counts a live session whose daemon did not answer within `titleSampleMs` as
`previous`, the sample before, did (`Linger.Display.listing.held`), its summary, what the client
knows then of each session's asks, from `known`, what it knew before (`Alert.known`), and a
notification for each session, other than `own`, whose ask, as its end record dates it, began
after `since`, both read of the host's one monotonic clock (`before_attach_untold`, over the world
claim `Clock.Shared`), and after every ask of it in `known` (`Alert.announce`), with its
notification's text, which only those sessions are asked for, within the same window, or `bell`. -/
private def attentionSample (own : String) (since : Nat)
    (previous : Option (List (String × Linger.Display.Status.Attention)))
    (known : List (String × Nat)) : IO Client.Sample := do
  let stopAt := (← monotonicMs) + titleSampleMs
  let rows ← localRows (some stopAt) (statusOnly := true)
  let statuses := Linger.Display.listing.held Linger.Display.Listing.statusOf previous rows
  let starts := Linger.Display.Alert.starts rows
  let announced := Linger.Display.listing.announce since known starts own
  let told ←
    if announced.isEmpty then
      pure []
    else
      localRows (some stopAt) (only := some announced)
  let alerts :=
    announced.map fun name =>
      Linger.Display.listing.notification name
        (((told.find? (·.lookup "name" == some name)).bind (·.lookup "notice")).getD "")
  return { summary := Linger.Display.status.summary (statuses.map (·.2)), statuses,
           known := Linger.Display.Alert.known known starts, alerts }

/-- What an attach finds that tells how a session ended, as its daemon reported it: its
program's ending, or `saved` with the signal for a session a signal to its daemon saved; an older
daemon's status is the program's. -/
private def endingFound : Client.Ending → Found
  | .outcome outcome => .ended (.program outcome)
  | .saved signal => .ended (.saved signal)
  | .status status => .status status

/-- Bytes a reply carries that a request does not show. -/
private def unshown (_ : ByteArray) : IO Unit := pure ()

/-- How long a command that hands its daemon over waits for the daemon's answer: its probe of the
new binary, its saves and the new image's start, which a loaded host slows, as long as one that
begins a daemon to take its session over waits for that daemon to serve it or give up
(`awaitMarks`); the client's `upgradeWaitMs`, past the hang bound (`patient`). -/
private def upgradeWaitMs : Int32 := Int32.ofNat Linger.App.client.upgradeWaitMs

/-- The `info` answer of `fd`'s daemon, within `Client.replySilenceMs`, and whether that window
passed before the answer came or failed: a silent daemon's, as against one that hung up, or said
its session ended, before it answered. -/
private def hearInfo (fd : UInt32) : IO (Except IO.Error (List (String × String)) × Bool) := do
  let stopAt := (← monotonicMs) + Client.replySilenceMs.toNatClampNeg
  let heard ← (Inventory.readInfo fd (some stopAt)).toBaseIO
  return (heard, stopAt ≤ (← monotonicMs))

/-- Ask the daemon of `s` to replace its image with this binary, `Env.exe`, which carries the
session over (`Msg.upgrade`), as long as `upgradeWaitMs`: `none` once the new image answers, or
why the daemon kept its own image. -/
private def handOver (env : Env) (s : Names.Ref) : IO (Option String) := do
  let request := Msg.upgrade env.exe.toUTF8.toList
  match ← Client.oneShot s.id request unshown (silenceMs := upgradeWaitMs) with
  | .ok .done =>
    return none
  | .ok (.refused why) =>
    return some why
  | .ok (.lost why) =>
    return some why
  | .ok (.exited ending) =>
    return some s!"the session ended ({ending.describe})"
  | .ok .silent =>
    return some "it did not answer"
  | .error .late =>
    return some "it took no connection"
  | .error _ =>
    return some "no daemon answers"

/-- What a command that must speak a session's wire found of the session's daemon (`reachOn`). -/
private inductive Reached where
  /-- The daemon said, in an `info` answer with these fields on `fd`, that it speaks this linger's
  wire level; the caller closes `fd`. -/
  | spoken (fd : UInt32) (fields : List (String × String))
  /-- The daemon answered, in an `info` answer with these fields, at another level, or none, and
  was neither handed over nor taken over to this binary. -/
  | refused (fields : List (String × String))
  /-- The daemon did not answer `info`, as `why` says: it was silent through
  `Client.replySilenceMs`, when `silent`, and otherwise it hung up, refused or said that its session
  ended before it answered, as an ending daemon does. -/
  | unheard (why : String) (silent : Bool)
  /-- No daemon answered for the session once the command handed it over or took it over: the
  session ended. -/
  | gone
  /-- The daemon took no connection within the process's `connectWaitMs` once the command handed it
  over or took it over (`Client.dial`), so that the command asked it nothing more. -/
  | unconnected

/-- The process at the other end of a connection to a session's socket, as a command pins it before
the daemon answers there (`pinPeer`). -/
private inductive Pin where
  /-- Pinned by this pidfd: the process that called listen(2) on the socket, this user's. -/
  | pinned (pidfd : Os.Shell.Pidfd)
  /-- Not pinned, as `why` says: `unsupported` on a system with no pidfd, as macOS. -/
  | unpinned (unsupported : Bool) (why : String)

/-- The pidfd of a pinned process, if any. -/
private def Pin.pidfd? : Pin → Option Os.Shell.Pidfd
  | .pinned pidfd => some pidfd
  | .unpinned .. => none

/-- Pin the process at the other end of `fd`, a connection to a session's socket, by a pidfd
(`Os.Shell.pidfdOpen`): the process that called listen(2) on the socket, as the kernel recorded it
then (`Os.Shell.peerCred`), when it is this user's. A pidfd opened before the daemon answers on
`fd` is of the daemon that answered, when that daemon listened on the socket and no other process
holds it. -/
private def pinPeer (fd : UInt32) : IO Pin := do
  let untold := "the system does not tell which process listens at its socket"
  let some (pid, uid) ← peerCred fd | return .unpinned false untold
  unless uid == (← getuid) do
    return .unpinned false s!"the process {pid} that listens at its socket is another user's"
  match ← pidfdOpen pid with
  | .ok pidfd =>
    return .pinned pidfd
  | .error why =>
    return .unpinned (why == .unsupported)
        s!"the process {pid} that listens at its socket cannot be pinned: \
          {Linger.Session.Shell.Takeover.withheldText why}"

/-- Whether the pinned process `p` is the daemon of the session `s` now: the holder of the socket
that listens at the session's path, as its descriptors show (`Os.Shell.listenersAt`), and not
reaped once they were read, so that they were its own, and not those of a process that took its
pid. -/
private def holds (s : Names.Ref) (p : Os.Shell.Pidfd) : IO Bool := do
  try
    let some held ← listenersAt p.pid (← Paths.socketPath s.id) | return false
    return !held.isEmpty && (← p.alive)
  catch _ =>
    return false

/-- What a command says when it could not take the session `name` over from the daemon an older
linger started, as `why` says (`takeOver`). -/
def takeoverFailed (name why : String) : String :=
  s!"session '{name}': taking it over from the older linger that started it failed: {why}"

/-- What a command says when this system cannot take the session `name` over, as `why` says, as on
a system with no pidfd, such as macOS (`takeOver`). -/
def takeoverUnsupported (name why : String) : String :=
  s!"session '{name}': taking it over from the older linger that started it is unsupported on \
    this system: {why}"

/-- What a command says as it runs the image that started the daemon of the session `name` in its
own place (`Handover.runsImage`). -/
def runsImageSaid (name : String) : String :=
  s!"session '{name}': running the linger that started its daemon in this one's place"

/-- **What a command does with a daemon it can neither hand over nor take the session over from**,
whose `info` answer gave `fields`, as linger's client decides it (`Handover.runsImage`): of a
daemon that proved to be the session's, this user's, pinned by `pin` and holding the session's
socket (`holds`), and, of an older one, `checked`, as the takeover found before it stopped it, on
a command line whose words the daemon's linger reads as this one does, it runs the daemon's image,
`/proc/<pid>/exe`, in this process's place with those words unchanged, once it opened that image
while the pinned daemon was not reaped, so that it is that daemon's, and not this binary. Otherwise,
or when that exec fails, saying why, the daemon is refused. -/
private def stranded (env : Env) (s : Names.Ref) (fields : List (String × String))
    (reach : Handover.Reach) (checked : Bool) (pin : Pin) : IO Reached := do
  let (some argv, some p) := (env.argv, pin.pidfd?) | return .refused fields
  -- no image on a system without `/proc`, as macOS, and none of a daemon that ended
  let .ok image ← openImage p.pid | return .refused fields
  try
    let verified := checked && (← holds s p)
    let self ←
      try
        namesHeld image "/proc/self/exe"
      catch _ =>
        pure true
    let stuck : Handover.Stranded :=
      { reach, verified, argv := some argv, id := s.id, misread := ← Paths.misreadByOlder, self,
        images := true }
    if Linger.App.client.runsImage stuck then
      let name := ((← cmdlineOf (← getpid)).head?).getD "linger"
      say env (runsImageSaid s.name)
      try
        execFd image name argv.toArray
      catch err =>
        say env s!"session '{s.name}': running the linger that started its daemon failed: {err}"
    return .refused fields
  finally
    close image

/-- The daemon whose `info` answer on `fd` gave `fields`, pinned by `pin`, once any handover or
takeover is over: spoken to when it says that it speaks this version's wire level, and otherwise,
`fd` closed, one of a newer level gone on with as a command does with a daemon it cannot reach
(`stranded`), and any other refused. -/
private def spokenOn (env : Env) (s : Names.Ref) (fd : UInt32) (fields : List (String × String))
    (pin : Pin) : IO Reached := do
  let level := (fields.lookup "wire").bind String.toNat?
  if Linger.Session.wire.admits level then
    return .spoken fd fields
  close fd
  if Linger.App.client.reach Linger.App.cli.build fields == .newer then
    return ← stranded env s fields .newer true pin
  return .refused fields

/-- The daemon at the other end of `fd`, pinned (`pinPeer`) and then heard, its `info` answer on
`fd` within `Client.replySilenceMs` (`hearInfo`), which `k` goes on with, with the pin, closed once
`k` is done; `unheard`, `fd` closed, when it does not answer. -/
private def pinnedHear (fd : UInt32) (k : List (String × String) → Pin → IO Reached) : IO Reached :=
  do
  let pin ← pinPeer fd
  try
    let (heard, silent) ← hearInfo fd
    match heard with
    | .error why =>
      close fd
      return .unheard why.toString silent
    | .ok fields =>
      k fields pin
  finally
    if let some p := pin.pidfd? then
      p.close

/-- Hear the daemon of `s` anew, on a new connection, once a handover or a takeover is over
(`spokenOn`): `gone` when none answers for the session, and `unconnected` when its daemon took no
connection in time (`Client.dial`). -/
private def reconnect (env : Env) (s : Names.Ref) : IO Reached := do
  match ← Client.dial s.id with
  | .ok fd =>
    pinnedHear fd fun fields pin => spokenOn env s fd fields pin
  | .error .late =>
    return .unconnected
  | .error _ =>
    return .gone

/-- The marks the daemon this command began to take a session over told at `report`
(`Takeover.Mark`), looked for every 10 ms until it serves the session or gives up, ends, or
`upgradeWaitMs` passes; and whether it ended, as `taker`, its pidfd, tells, or, with none, whether
its pid `pid` names no process. -/
private def awaitMarks (taker : Option Os.Shell.Pidfd) (pid : UInt32) (report : String) :
    IO (List Linger.Session.Shell.Takeover.Mark × Bool) := do
  let ended : IO Bool := do
    match taker with
    | some p =>
      p.ended
    | none =>
      return !(← alive pid)
  let deadline := (← monotonicMs) + Linger.App.client.upgradeWaitMs
  repeat
    let marks ← Linger.Session.Shell.Takeover.readMarks report
    if marks.any fun m => m == .served || m matches .refused _ then
      return (marks, ← ended)
    if ← ended then
      return (← Linger.Session.Shell.Takeover.readMarks report, true)
    unless ← nap deadline 10 do
      return (← Linger.Session.Shell.Takeover.readMarks report, ← ended)
  return ([], false)

/-- **Take the session `s` over from its daemon**, pinned by `pin`, whose `info` answer gave
`fields` and which speaks an older wire and cannot hand its session over (`Handover.plan`): begin
a daemon of this binary that takes the session over (`Takeover.run`), holding the wait lock of its
report from before it begins it until it reads no more of the report, as `start` holds its
request's (`holdWait`, `endWait`), and wait for it as long as `upgradeWaitMs` (`awaitMarks`); once
it serves the session, hear the session's daemon anew on a new connection (`reconnect`). Otherwise
say why, end that daemon when it has not ended in that time,
continue the session's daemon when that daemon said it stopped it and did not say it continued it,
once it has ended, and the session's daemon is still stopped and the session's, and go on as a
command does with a daemon it cannot reach (`stranded`). On a system with no pidfd, as macOS, the
takeover is unsupported, and the daemon refused. -/
private def takeOver (env : Env) (s : Names.Ref) (fields : List (String × String)) (pin : Pin) :
    IO Reached := do
  let unable (why : String) : IO Unit := say env (takeoverFailed s.name why)
  match pin with
  | .unpinned true why =>
    say env (takeoverUnsupported s.name why)
    return .refused fields
  | .unpinned false why =>
    unable why
    stranded env s fields .older false pin
  | .pinned d =>
    unless ← d.alive do
      return .unheard "it ended as linger took it over" false
    let report ← Paths.takeoverReportPath s.id s!"{← getpid}-{← IO.rand 0 0xFFFFFFFF}"
    let log ← Paths.logPath s.id
    let wait ←
      try
        holdWait report
      catch err =>
        unable s!"its daemon could not begin: {err}"
        return ← stranded env s fields .older false pin
    let taker ←
      try
        beginDaemon env log ["__take-over", report, s.id, toString d.pid]
      catch err =>
        endWait report wait
        unable s!"its daemon could not begin: {err}"
        return ← stranded env s fields .older false pin
    let takerFd := (← pidfdOpen taker).toOption
    try
      let (marks, ended) ← awaitMarks takerFd taker report
      if marks.contains .served then
        return ← reconnect env s
      -- one that did not end in that time is ended, so that the daemon it stopped goes on alone
      if !ended then
        if let some t := takerFd then
          try
            if ← t.signal sigkill then
              discard <| t.endsBy ((← monotonicMs) + Os.hangMs)
          catch _ =>
            pure ()
      let takerEnded ←
        match takerFd with
        | some t =>
          t.ended
        | none =>
          pure ended
      if takerEnded && marks.contains .stopped && !marks.contains .resumed then
        let stopped :=
          match ← threadStates d.pid with
          | some states => !states.isEmpty && states.all (· == "T")
          | none => false
        if stopped && (← holds s d) then
          try
            discard <| d.signal sigcont
          catch _ =>
            pure ()
      let said :=
        marks.findSome? fun
          | .refused why => some why
          | _ => none
      let waited := Linger.App.client.upgradeWaitMs / 1000
      let why :=
        if takerEnded then s!"its daemon ended without saying why (see {log})"
        else s!"its daemon did not finish within {waited} s (see {log})"
      unable (said.getD why)
      stranded env s fields .older (marks.contains .checked) pin
    finally
      if let some t := takerFd then
        t.close
      endWait report wait
      -- the marks, which only this command reads, and the sibling a taker ended as it told leaves
      -- (`Os.Shell.replaceFile`)
      discard <| (IO.FS.removeFile report).toBaseIO
      discard <| (IO.FS.removeFile s!"{report}.tmp").toBaseIO

/-- **Reach the daemon of `s` over `fd` for the transition `act`**, as linger's client decides it
of the daemon's `info` answer on `fd`, the one place a command decides whether it speaks a
daemon's wire, the daemon pinned before it answers (`pinnedHear`): hand the daemon over to this
binary first when `Handover.plan` says so, as it says of a transition that must speak the
session's wire to a daemon of an older build that can hand its session over (`upgrade_continues`),
closing `fd`, saying on one line why when the daemon keeps its own image, and hearing the daemon
that answers on a new connection; take the session over from a daemon of an older wire that
cannot hand it over when the plan says so (`takeOver`); then go on over the connection only when
the daemon says that it speaks this version's wire level (`Wire.admits`), as linger's client
reaches it (`Handover.Reach.of`), and otherwise close it and find why (`spokenOn`). -/
private def reachOn (env : Env) (s : Names.Ref) (act : Act) (fd : UInt32) : IO Reached := do
  pinnedHear fd fun fields pin => do
      match Linger.App.client.handover act Linger.App.cli.build fields with
      | .handOver =>
        close fd
        if let some why← handOver env s then
          say env s!"kept the older daemon: {why}"
        reconnect env s
      | .takeOver =>
        close fd
        takeOver env s fields pin
      | .keep =>
        spokenOn env s fd fields pin

/-- A connection a watch attaches over, to the daemon of the session `s` names, reached as a
read-only attach reaches it (`reachOn`), which hands an older daemon over or takes its session
over first: open once the daemon has said, in an `info` answer on it, that it speaks this linger's
wire level, with that answer's fields, which give the terminal's size. None, saying why, when no
daemon answers for the session, or it does not say which level it speaks, or this linger does not
reach it. -/
private def watchConnect (env : Env) (s : Names.Ref) :
    IO (Option (UInt32 × List (String × String))) := do
  let fd ←
    match ← Client.dial s.id with
    | .ok fd =>
      pure fd
    | .error .late =>
      say env (Linger.App.client.unconnectedSays s.name)
      return none
    | .error _ =>
      say env s!"session '{s.name}' has no running daemon to watch"
      return none
  match ← reachOn env s (.attach .readOnly []) fd with
  | .spoken fd fields =>
    return some (fd, fields)
  | .refused fields =>
    say env (Linger.App.client.refusal s.name fields)
  | .unheard why _ =>
    say env s!"session '{s.name}' did not say which wire level it speaks ({why})"
  | .unconnected =>
    say env (Linger.App.client.unconnectedSays s.name)
  | .gone =>
    say env s!"session '{s.name}' has no running daemon to watch"
  return none

/-- The screen the program of the session `s` names left when it ended by itself: the name's final
screen, which an ending daemon writes once it told how the session ended and before it gives the
name up, looked for every 10 ms while a daemon holds the name (`Paths.holderAt`), which is asked
before each look, for at most `Wait.heldNameMs`; none when there is none, as after a kill, or it
cannot be read or does not decode (`Recovery.decide`). Never the session's checkpoint, which an
ending daemon that told its clients deletes only after, so that one read then can be older than the
screen, or go as it is read. -/
private def finalScreen (s : Names.Ref) : IO (Option Terminal.Vt.Vt) := do
  let deadline := (← monotonicMs) + Linger.App.client.heldNameMs
  repeat
    let holder ← Paths.holderAt (← Paths.socketPath s.id) (← Paths.daemonLockPath s.id)
    let found ← Resume.lookFinal s.id
    if found matches .missing then
      if holder == .daemon then
        if ← nap deadline 10 then
          continue
      break
    match Linger.App.client.recover false found with
    | .resume ck =>
      return some ck.vt
    | _ =>
      break
  return none

/-- Attach as `reachOn` reached the daemon of the session `name`: over the connection on which it
said that it speaks this linger's wire level, on the terminal `Env.tty` gives, which a watch of the
session reaches as `mirror` says, or else on this process's, as the attach client does. Otherwise
find `refused`, saying why on one line: a daemon at another level, which this linger did not hand
over, refuses this version's attach as a message it does not know, one from before the level was
reported may not read it, and one that does not answer would leave the attach waiting for the
detach key, so one silent through `Client.replySilenceMs` is refused. A daemon that hangs up, or
says its session ended, before it answers, as an ending one does, or that closes the attach before
it lets it in (`Client.Outcome.unanswered`), as an ending one closes the connections it has not
let attach, gives why, and the attach looks at the name again (`cmdAttach`); and the attach finds
no session when no daemon answers once it handed the session's over. -/
private def attachReached (env : Env) (name : String) (mode : Linger.Session.Mode)
    (mirror : Watched) : Reached → IO (Except String (Except Found Client.Outcome))
  | .spoken fd _ => do
    let outcome ←
      match env.tty with
      | some tty =>
        tty.attach name fd mode (some mirror)
      | none =>
        Client.attach name fd (attentionSample name) (mode == .readOnly) (unsentSaid env name)
    if let .unanswered := outcome then
      return .error s!"session '{name}' closed the attach before it let it in"
    return .ok (.ok outcome)
  | .refused fields => do
    say env (Linger.App.client.refusal name fields)
    return .ok (.error .refused)
  | .unheard why silent => do
    -- an ending daemon closes the connections it has not answered: such a hang-up, unlike
    -- silence, is no refusal, and the name is looked at again
    let unsaid := s!"session '{name}' did not say which wire level it speaks ({why})"
    if !silent then
      return .error unsaid
    say env unsaid
    return .ok (.error .refused)
  | .unconnected => do
    return .ok (.error (← unconnected env name))
  | .gone => do
    return .ok (.error (← noSession env name))

/-- Attach in `mode` over `fd` to the daemon of `s`, for an attach that would start `command` in a
new session, as `attachReached` attaches once `reachOn` reached the daemon for that attach, handing
it over first to this binary when `Handover.plan` says so (`upgrade_continues`): a hand-over the
daemon refuses says on one line why, and the attach goes on with the daemon that answers. Once a
daemon said that it speaks this linger's wire level, before the attach goes on, `spoke` runs, as an
attach's wait for the daemon it began then ends (`endBegan`): a daemon answers so only once its
program runs, so that the daemon it began, if it answered, reports nothing, and if another did,
reports what nothing reads. -/
private def attachSpoken (env : Env) (s : Names.Ref) (fd : UInt32) (mode : Linger.Session.Mode)
    (command : List String) (spoke : IO Unit := pure ()) :
    IO (Except String (Except Found Client.Outcome)) := do
  -- a mirror that cannot connect, as one does while the session ends, says nothing: the attach
  -- tells how the session ended, and its final screen is the last look
  let mirror : Watched :=
    { name := s.name, connect := watchConnect { env with say := fun _ => pure () } s
      final := finalScreen s }
  let reached ← reachOn env s (.attach mode command) fd
  if reached matches .spoken _ _ then
    spoke
  attachReached env s.name mode mirror reached

/-- **Watch the session `target`**, in the namespace `Env.dirs`, as `perform` works in it, as
`attach --read-only` connects to it: `follow` gets the session the name leads to (`Names.find`),
and its finding is the watch's. A malformed target is `invalid`, a name that leads to no session's
ID `missing`, a name a read of the names directory tells nothing of refused as every command
refuses it (`findNamed`), and a remote target `refused`, since no transport carries a watch. -/
def watch (env : Env) (target : String) (follow : Watched → IO Found) : IO Found :=
  Paths.withDirs env.dirs do
    match Linger.Target.Remote.parseTarget target with
    | none =>
      invalidTarget env
    | some parsed =>
      match parsed.host with
      | some host =>
        say env s!"no transport carries a watch of '{Linger.Target.Remote.scrub host}'"
        return .refused
      | none =>
        match ← findNamed env parsed.name with
        | .ok (some s) =>
          follow { name := s.name, connect := watchConnect env s }
        | .ok none =>
          noSession env parsed.name
        | .error refusal =>
          return refusal

/-- Discard the saved session `name` once a viewer has seen it, as `kill` discards one: delete its
checkpoint while holding the name, when it still holds `shown`, the bytes the viewer was shown, so
that a session resumed or replaced since is never lost. Its end record stays, for `wait` and
`ls`. A name another process holds for `Wait.heldNameMs`, or a checkpoint that cannot be read or
deleted, keeps the session and says so. -/
private def discardShown (env : Env) (s : Names.Ref) (shown : ByteArray) : IO Unit := do
  let discarded ←
    try
      Paths.withSessionLockBy s.id ((← monotonicMs) + Linger.App.client.heldNameMs) do
          if (← Resume.readCkpt s.id).map (·.data) == some shown.data then
            Resume.dropCkpt s.id
      pure none
    catch err =>
      pure (some err.toString)
  if let some why := discarded then
    sayFresh env s!"session '{s.name}' was seen but not discarded: {why}"

/-- Take the steps `Recovery.visit` names for the saved session `name`, whose checkpoint held
`shown`, decoding to the screen `vt`, under the status the listing shows for it: `none` when the
session is to be resumed, and otherwise how the attach ended. A view a signal interrupts takes no
later step, so a session it may not have shown is kept; a view the viewer leaves goes on to the
steps after it, telling how the program ended and discarding the session when they say so. -/
private def runVisit (env : Env) (s : Names.Ref) (shown : ByteArray) (vt : Terminal.Vt.Vt)
    (status : Linger.Display.Status.Status) (steps : List Linger.App.Visit.Step) :
    IO (Option Client.Outcome) := do
  let mut result : Client.Outcome := .detached
  for step in steps do
    match step with
    | .resume =>
      return none
    | .show =>
      -- a terminal `Env.tty` gives shows the saved screen and goes on at once to tell how the
      -- program ended, or, when nothing follows, keeps it shown until the attach is let go
      let viewed ←
        match env.tty with
        | some tty =>
          tty.view s.name vt (hold := steps == [.show])
        | none =>
          Client.viewSaved s.name vt status
      if let .detached := viewed then
        pure ()
      else
        return some viewed
    | .tell outcome =>
      result := .ended (.outcome outcome)
    | .discard =>
      discardShown env s shown
  return some result

/-- What an attach does with `name` when no daemon answers for it, from its end record and then,
unless the attach resumes it, its checkpoint, both read while holding the name, by who attaches:
a watcher when `readOnly`, else a typist on this process's terminal, or an agent on the terminal
`Env.tty` gives (`Visit.Viewer`): the result of a program that exited, shown, and then discarded
for a typist, or a saved session viewed or, `none`, resumed (`Recovery.visit`), or, when its
checkpoint does not decode or there is none, the refusal `Recovery.decide` answers; or, `.error`,
why the name could not be held, which another process holds, for the attach to look at again. The
record alone decides a resume, so a resume leaves the checkpoint unread, to the daemon it starts.
A fresh ID's claim, which the command holds until it begins a request of it (`Names.claim`), holds
the name as its locks would (`Ref.holdsClaim`). -/
private def visitOffline (env : Env) (s : Names.Ref) (readOnly : Bool) :
    IO (Except String (Except (Answer × Os.Found ByteArray) (Option Client.Outcome))) := do
  let entered ← IO.mkRef false
  let read :
    Except String
      (List Linger.App.Visit.Step × Except IO.Error (Option (List UInt8)) × Os.Found ByteArray)
    ←
    try
      let visit := do
        entered.set true
        let record ← (Record.load s.id).toBaseIO
        let viewer : Linger.App.Visit.Viewer :=
          if readOnly then .watcher else if env.tty.isNone then .typist else .agent
        let steps := Linger.App.client.visit viewer record.toOption.join
        if steps == [.resume] then
          return .ok (steps, record, .missing)
        return .ok (steps, record, ← Resume.lookCkpt s.id)
      -- a fresh ID's claim, which this command holds, is its checkpoint lock (`Names.claim`)
      if ← s.holdsClaim then
        visit
      else
        Paths.withSessionLock s.id visit
    catch err =>
      if ← entered.get then
        throw err
      pure (.error err.toString)
  let (steps, record, file) ←
    match read with
    | .ok found =>
      pure found
    | .error why =>
      return .error why
  if steps == [.resume] then
    return .ok (.ok none)
  let status := Linger.Display.listing.rowStatus (savedRow record).1
  match Linger.App.client.recover false file, file with
  | .resume ck, .found shown =>
    return .ok (.ok (← runVisit env s shown ck.vt status steps))
  | .refuse answer, _ =>
    return .ok (.error (answer, file))
  | _, _ =>
    return .ok (.error (.notFound, .missing))

/-- What an attach to the session `name` found, of how it went, saying how it ended on the
terminal it handed back: a refusal before it attached as it was; a session a signal to its daemon
saved, how its program ended, a signal that stopped the attach and a detach, each said on a line
of its own; and a daemon's refusal and a lost connection said, and found `refused`. -/
private def attachEnded (env : Env) (name : String) (result : Except Found Client.Outcome) :
    IO Found := do
  match result with
  | .error found =>
    return found
  | .ok (.ended (.saved signal)) =>
    -- the system stopping linger may have hung up this terminal too: the answer says it
    try
      sayFresh env
          s!"session '{name}' was saved when signal {signal} stopped its daemon; attach to \
            resume it"
    catch _ =>
      pure ()
    return endingFound (.saved signal)
  | .ok (.ended ending) =>
    sayFresh env s!"session '{name}' ended ({ending.describe})"
    return endingFound ending
  | .ok (.stopped signal) =>
    -- the terminal is handed back, but a hung-up one cannot show why: the answer says it, and
    -- `main` then ends the process by the signal
    try
      sayFresh env s!"signal {signal} stopped the attach; detached from '{name}'"
    catch _ =>
      pure ()
    return .stopped signal
  | .ok .detached =>
    sayFresh env s!"detached from '{name}'"
    return .done
  | .ok (.refused msg) =>
    sayFresh env msg
    return .refused
  | .ok (.lost why) =>
    sayFresh env s!"{why} for '{name}'"
    return .refused
  | .ok .unanswered =>
    sayFresh env s!"connection lost for '{name}'"
    return .refused

/-- Whether no process holds the name of the session `s`: its locks taken and let go at once. -/
private def nameFree (s : Names.Ref) : IO Bool := do
  try
    Paths.withSessionLock s.id (pure ())
    return true
  catch _ =>
    return false

/-- Whether a command that found the name of the session `s` held, with no daemon answering for it
here, looks at it again: after 20 ms while it waits for the holder (`Paths.heldMove`), until
`deadline`, and at once when a daemon answers for the name here, as one that began to since does;
not when a daemon holds the name that answers elsewhere, as one of another runtime directory that
shares the state directory holds it for its life, which no wait outlasts. -/
private def heldWaits (s : Names.Ref) (deadline : Nat) : IO Bool := do
  match ← Paths.heldMove (← Paths.socketPath s.id) (← Paths.daemonLockPath s.id) deadline with
  | .wait =>
    discard <| nap deadline 20
    return true
  | _ =>
    listens s

/-- The looks of an attach to the session `s` in `mode` (`cmdAttach`), `began` holding the daemon
it began, if any, where that daemon reports and the request's wait lock while the attach waits for
it (`connectUpsert`). -/
private def attachLooks (env : Env) (s : Names.Ref) (mode : Linger.Session.Mode) (cmd : List String)
    (began : IO.Ref (Option (UInt32 × String × Option UInt32))) : IO Found := do
  let mut heldSince : Option Nat := none
  repeat
    let attached : Except String (Except Found Client.Outcome) ←
      if mode == .readOnly then
        match ← Client.dial s.id with
        | .ok fd =>
          attachSpoken env s fd mode cmd
        | .error .late =>
          pure (.ok (.error (← unconnected env s.name)))
        | .error _ =>
          match ← visitOffline env s true with
          | .error why =>
            pure (.error why)
          | .ok (.ok (some outcome)) =>
            pure (.ok (.ok outcome))
          | .ok (.ok none) =>
            -- a watcher's visit never resumes (`answers_true`)
            (.ok ∘ .error) <$> refused env s .notDone (← Resume.lookCkpt s.id)
          | .ok (.error (answer, ckpt)) =>
            (.ok ∘ .error) <$> refused env s answer ckpt
      else
        -- a result is shown, not resumed: only a saved session that is no result, or none, takes
        -- the create/resume path; a name another process holds is looked at again
        match ← Client.dial s.id with
        | .ok fd =>
          attachSpoken env s fd mode cmd (spoke := endBegan began)
        | .error .late =>
          pure (.ok (.error (← unconnected env s.name)))
        | .error _ =>
          adoptPane env s.name cmd
          match ← (visitOffline env s false).toBaseIO with
          | .ok (.error why) =>
            pure (.error why)
          | .ok (.ok (.ok (some outcome))) =>
            pure (.ok (.ok outcome))
          | _ =>
            -- a daemon this attach began that ended without a word may have run its session to its
            -- end before the attach looked: the name is looked at once more (`connectUpsert`)
            let lookAgain : IO (Option Client.Outcome) := do
              match ← (visitOffline env s false).toBaseIO with
              | .ok (.ok (.ok (some outcome))) =>
                pure (some outcome)
              | _ =>
                pure none
            match ← connectUpsert env s cmd began lookAgain with
            | .ok fd =>
              attachSpoken env s fd mode cmd (spoke := endBegan began)
            | .error result =>
              pure (.ok result)
    -- a daemon that hung up before it said what it is, as an ending one hangs up on the
    -- connections it has not answered, or a name another process holds with no daemon answering,
    -- as an offline reader holds it while it reads: the name is looked at again once a daemon
    -- answers or it is free, as an ending daemon holds it until it has gone
    match attached with
    | .ok result =>
      return ← attachEnded env s.name result
    | .error why =>
      let now ← monotonicMs
      let first := heldSince.getD now
      heldSince := some first
      let mut looking := true
      while looking do
        if first + Linger.App.client.heldNameMs ≤ (← monotonicMs) then
          say env why
          return ← attachEnded env s.name (.error .refused)
        if ← nameFree s then
          looking := false
        else if ← listens s then
          looking := false
        else
          unless ← heldWaits s (first + Linger.App.client.heldNameMs) do
            say env why
            return ← attachEnded env s.name (.error .refused)
  return .refused

/-- A live connection is authoritative, once its daemon says it speaks this version's protocol
(`attachSpoken`), and the client attaches in `mode`. With no daemon, an offline checkpoint is loaded
with its end record while owning both resources and displayed after releasing them, under the status
the listing shows for it (`visitOffline`): a session whose program ended is a result, which either
mode shows, then tells how it ended and discards once the viewer leaves, since it has been seen;
read-only attachment views any other saved session, and writable attachment keeps the create/resume
path for it, starting `cmd`. Either refuses a checkpoint that does not decode, which stays as it is
(`Recovery.decide`), and the daemon that started nothing for an attach reports why, which the attach
says, finding what `start` and `resume` find of it, and one that has not taken the request's ticket
within `socketWaitCapMs` starts nothing, which the attach says, `late`, as `start` does, while the
attach waits for one that took it first as long as that daemon lives, at most `takenWaitMs` more,
after which it says, `untold`, as `start` does, that it cannot tell whether the program started
(`connectUpsert`).
One that took the ticket and ended without a word, as one does whose session ended before the
attach looked, has the attach look at the name once more and show the session that ended there
before it says `start`'s line. However the attach ends, answering or failing, it takes the ticket of
the daemon it began, so that one that has not reached its commit point by then starts nothing
after the attach has ended: one it gave up on past `Wait.heldNameMs`, and one whose wait failed;
and it ends its wait for that daemon, unless a daemon spoke to it before (`attachSpoken`), removing
what that daemon reported, which nothing reads then (`endBegan`).
A writable attach to a name no record names resumes the latest tmux-resurrect save's pane of that
name (`adoptPane`), refusing first what its daemon would refuse to resume it with. A daemon that
hangs up before it says what it is, as an ending one hangs up on the connections it has not
answered, or that closes the attach before it lets it in, as an ending one closes the connections it
has not let attach, and a name another process holds while no daemon answers, as an offline reader
holds it while it reads, is looked at again once a daemon answers for the name or the name is free,
for at most `Wait.heldNameMs`, so that an attach that came as its session ended, or as another
process read it, shows the screen the program left and tells how it ended, and one whose own daemon
hung up, as one whose program cannot start does, answers from what that daemon left, beginning no
other daemon (`connectUpsert`, `starts_once`); past that, the attach is refused, saying why, and at
once when a daemon that answers elsewhere holds the name (`heldWaits`), as one of another runtime
directory does for its life. Live titles sample `attentionSample` in this process. -/
private def cmdAttach (env : Env) (s : Names.Ref) (mode : Linger.Session.Mode) (cmd : List String) :
    IO Found := do
  let began ← IO.mkRef (none : Option (UInt32 × String × Option UInt32))
  try
    attachLooks env s mode cmd began
  finally
    if let some (_, report, _)← began.get then
      discard <| takeTicket report
      endBegan began

/-- What linger says of a host whose `serve` refused with a usage answer, as a linger without it
does: the one refusal, which tells what to do. -/
private def remoteRefusal (host : String) : String :=
  s!"{Linger.Target.Remote.scrub host} runs a linger without serve; install a current linger there"

/-- What linger says of a host whose `serve` answered `initialize` with a welcome it does not read
(`Serve.Remote.unwelcomed`), as another build of linger does, one from before its build was in
the welcome among them: the one refusal, which tells what to do. -/
private def remoteUnwelcomed (host : String) : String :=
  s!"{Linger.Target.Remote.scrub host} runs another build of linger, whose serve's welcome this \
    one does not read; run the same build on both"

/-- How this linger reaches the daemon whose `info` answer gave `info`, as a listing row's `reach`
words it (`Handover.Reach.word`), as linger's client decides it (`Handover.Reach.of`). -/
private def reachWord (info : List (String × String)) : Option String :=
  some (Linger.App.client.reach Linger.App.cli.build info).word

/-- Tell, a line each (`Env.tell`), what a listing's sweep of every session told (`Names.Told`),
each with the state directory that holds the session's records: each entry its re-links placed, the
name and the session's ID, since the session is reached by that name from then on
(`Recovery.relinked`); each session whose records it keeps though no name leads to it and that it
cannot re-link, by its ID, which stay as they are (`Recovery.orphaned`); each write that failed,
with why (`Recovery.writeFailed`), and the writes it did not start, which the next listing makes
(`Recovery.writesLeft`); and each names entry it could not read, in the words a command that names
it says (`Client.Policy.unresolved`), which gets no row and stays as it is. -/
private def tellSwept (env : Env) (told : Names.Told) : IO Unit := do
  let state ← Paths.stateDir
  for (name, id) in told.relinked do
    env.tell { text := Linger.App.Recovery.relinked name id state }
  for id in told.orphans do
    env.tell { text := Linger.App.Recovery.orphaned id state }
  for (write, why) in told.failed do
    env.tell { text := Linger.App.Recovery.writeFailed write state why }
  unless told.left.isEmpty do
    env.tell { text := Linger.App.Recovery.writesLeft told.left }
  for (name, why) in told.unread do
    env.tell { text := (Linger.App.client.unresolved name state why).2 }

/-- The rows of `ls`: local rows, each live one whose daemon answered with how this linger reaches
it (`reachWord`), then each remote host's rows named `name@host`, then the rows of the latest
tmux-resurrect save's panes no record names (`Source.rows`); once they are shown, it tidies the
state directory (`Inventory.tidy`, `Reply.after`), so that a listing prints its rows before its
sweep writes anything. A host's rows are the records its `sessions/list` returned
(`Serve.Remote.rows`); they keep only name, command, state and status, as the host's linger reports
them. A host that listed nothing has no row, since a row is a session's: of one that refused
`serve` or welcomed as another build does, linger says the one refusal, and of one that gave no
answer within the bounded wait, what a command at a session of the host says
(`Serve.Remote.unheard`); and it finds what `ls -r` finds of its hosts (`Serve.Remote.listing`),
`refused` when a host listed nothing, which exits 1. Finds `stopped`, with the signal, when a
signal stops it while it queries remote hosts. What the sweep that tidies the state directory
tells, it tells once the rows are shown (`tellSwept`). With hosts, it lists its local rows on a
thread of their own while it asks the hosts, and, where none can start (`Os.Shell.dedicated`),
first. -/
private def cmdList (env : Env) (porcelain : Bool)
    (remotes : List (String × Linger.Target.Remote.Transport)) : IO Reply := do
  let (locals, remote) ←
    if remotes.isEmpty then
      pure (← localRows (reach := reachWord), (.ok #[] : Except UInt8 (Array Listed)))
    else
      do
        let listing := localRows (reach := reachWord)
        match ← (Os.Shell.dedicated "the listing of local sessions" listing).toBaseIO with
        | .error _ =>
          let locals ← listing
          pure (locals, ← listRemotes env.client remotes.toArray)
        | .ok task =>
          try
            let remote ← listRemotes env.client remotes.toArray
            let locals ← IO.ofExcept (← IO.wait task)
            pure (locals, remote)
          finally
            discard <| IO.wait task
  let remote ←
    match remote with
    | .ok outputs =>
      pure outputs
    | .error signal =>
      return { found := .stopped signal }
  -- each host with the records its `sessions/list` returned, none for one that listed nothing, of
  -- which linger says why (`one_request`)
  let mut hosts : List (String × Option (List Serve.Record)) := []
  for ((host, _), output) in remotes.zip remote.toList do
    match output with
    | .records records =>
      hosts := hosts ++ [(host, some records)]
    | .refused =>
      say env (remoteRefusal host)
      hosts := hosts ++ [(host, none)]
    | .unwelcomed =>
      say env (remoteUnwelcomed host)
      hosts := hosts ++ [(host, none)]
    | .silent errors =>
      for line in Linger.App.Serve.remote.unheard host errors do
        say env line
      hosts := hosts ++ [(host, none)]
  -- the hosts' rows, each named `name@host`, and whether every host listed (`one_request`)
  let (listed, found) := Linger.App.Serve.remote.listing hosts
  let rows := locals ++ listed.map Linger.Display.Listing.Record.fields
  let sockets ← Paths.listSocketNames
  let checkpoints ← Paths.listCkptNames
  let endings ← Paths.listRecordNames
  -- the names table the records hold, whose IDs keep their locks once the rows are shown, which
  -- need not be fresh (`Inventory.tidy`)
  let table ← Names.load
  let records : Linger.Session.Records :=
    { sockets := sockets.map (·.name), checkpoints := checkpoints.map (·.name),
      endings := endings.map (·.name), entries := table.flatMap fun (name, id) => [name, id] }
  let shown := Shown.rows porcelain (rows ++ (← env.source.rows records))
  return { found, shown, after := tidy (table.map (·.2)) (told := tellSwept env) }

/-- What a request shows of a host's answer, of what its result shows: a capture's bytes, and a
listing's records, every field the host gave, each named `name@host` (`Serve.Remote.record`). -/
private def remoteShown (request : Request) (host : String) (shows : Serve.Shows) : Shown :=
  match request with
  | .capture .. =>
    match shows.data?.bind (Serve.Base64.decode ·.toList) with
    | some bytes => .bytes (ByteArray.mk bytes.toArray)
    | none => .nothing
  | .list (.named porcelain _) =>
    .rows porcelain
      (((shows.records?.getD []).filterMap (Serve.Remote.record host)).map
        Linger.Display.Listing.Record.fields)
  | _ => .nothing

/-- **What a request at a remote session finds and shows**, of what its host's `serve` told it: the
host's answer, as it gave it (`Serve.Remote.found`), what the host said said as its host's
(`Serve.Remote.said`), and what the request shows of its result (`remoteShown`); but of a send
whose host's `send` answers `done` whatever its session's daemon dropped, as one of a build before
`Serve.Remote.sendCountBuild` does, a `done` or not done is no confirmation, so that the send could
not find out what reached the session, saying so and that the host is to be upgraded
(`Serve.Remote.sendUncounted`, `Serve.Remote.sendUnconfirmed`). A host that
refused `serve` or welcomed as another build does is refused with the one refusal that says what
to do (`remoteRefusal`, `remoteUnwelcomed`), as is a writable attach or table of `serve`'s on a
host whose `serve` is of a build before `Serve.Remote.fencedBuild`, naming that build
(`Serve.Remote.staleRefusal`), and one that answered nothing linger reads is refused, saying what
its transport wrote and that its `serve` gave no answer (`Serve.Remote.unheard`). A host whose
`serve` gave no answer within the wait for it (`Serve.remote.answerMs`), or wrote nothing for as
long as `Serve.remote.deadMs` says while linger awaited its answer, whose transport linger ended,
finds what `Serve.remote.overdue` finds of the method it awaited and of whether linger wrote any of
its call, that it cannot tell what was done there or that nothing was, saying what its transport
wrote and so (`Linger.App.Remote.Asked.gaveUp`). -/
private def remoteReply (env : Env) (request : Request) (host : String)
    (asked : Linger.App.Remote.Asked) : IO Reply := do
  if let some (found, says) := asked.gaveUp host then
    for line in says do
      say env line
    return { found }
  if let some build := asked.stale then
    say env (Serve.Remote.staleRefusal host build)
    return { found := .refused }
  match asked.heard with
  | .answered answer shows =>
    for line in Linger.App.Serve.remote.said host shows do
      say env line
    if let some build := Linger.App.Serve.remote.sendUncounted request asked.wrote answer then
      say env (Serve.Remote.sendUnconfirmed host build)
      return { found := .unknown }
    return { found := Linger.App.Serve.remote.found answer shows,
             shown := remoteShown request host shows }
  | .refused =>
    say env (remoteRefusal host)
    return { found := .refused }
  | .silent =>
    if asked.unwelcomed then
      say env (remoteUnwelcomed host)
      return { found := .refused }
    for line in Linger.App.Serve.remote.unheard host asked.errors do
      say env line
    return { found := .refused }

/-- **An attach to a remote session**, the session `name` of `host`, starting it with `command`
when none holds the name: once the host's `serve` has shaken hands, the attach client converses
with the host's `session/attach` through a bridge (`Remote.bridge`), on the terminal `Env.tty` gives
or else on this process's, as with a daemon: the same client, detach key, title, synchronized
repaint and handback; a table's terminal, with the host's `session/table`, whose looks it takes
(`Remote.tableBridge`). It says how the attach ended as an attach does (`attachEnded`), and finds
what the host answered of the attach, but `stopped` when a signal stopped it here. -/
private def remoteAttach (env : Env) (remote : Remote) (transport : Linger.Target.Remote.Transport)
    (readOnly : Bool) (name host : String) (command : List String) : IO Found := do
  let target := s!"{name}@{host}"
  let bridged ←
    match env.tty.bind (·.looks) with
    | some looks =>
      Linger.App.Remote.tableBridge transport remote.terminal env.client host name readOnly looks
          (env.tty.bind (·.asks)) Linger.App.Serve.remote.answerMs
    | none =>
      Linger.App.Remote.bridge transport remote.terminal env.client host name readOnly command
          (env.tty.bind (·.asks)) Linger.App.Serve.remote.answerMs
  match bridged with
  | .error asked =>
    return (← remoteReply env (.attach readOnly target command) host asked).found
  | .ok bridge =>
    let mode : Linger.Session.Mode := if readOnly then .readOnly else .writable
    -- the client lets its connection go whatever happens, which ends the bridge
    let outcome ←
      try
        match env.tty with
        | some tty =>
          tty.attach target bridge.fd mode none
        | none =>
          Client.attach target bridge.fd (attentionSample target) readOnly (unsentSaid env target)
      catch err =>
        discard bridge.join
        throw err
    let asked ← bridge.join
    let found ← attachEnded env target (.ok outcome)
    match outcome, asked.heard with
    | .stopped signal, _ =>
      return .stopped signal
    | _, .answered answer shows =>
      return Linger.App.Serve.remote.found answer shows
    | _, _ =>
      return found

/-- **A request at a remote session**, the session `name` of `host`: the host's `serve`, through
the transport the remotes file gives the host or else ssh (`Remote.transportFor`), performs the
request it performs there (`Serve.Remote.asked`), which linger calls as JSON (`Serve.Remote.call`),
and what the command finds and shows is what the host answered (`remoteReply`): an attach through a
bridge (`remoteAttach`), `send -` of this process's standard input as it comes
(`Remote.stream`), and any other request as one call (`Remote.ask`), a kill telling once that it
waits, as a local one does, when the host says that it still works on it. With no `Env.remote`, a
remote target is refused, no transport run. -/
private def remoteRequest (env : Env) (request : Request) (name host : String) : IO Reply := do
  let some remote := env.remote |
    do
      say env s!"no transport reaches '{Linger.Target.Remote.scrub host}': this caller runs none"
      return { found := .refused }
  let transport := Linger.Target.Remote.transportFor (← remote.config) host
  match request, env.input with
  | .attach readOnly _ command, _ =>
    return { found := ← remoteAttach env remote transport readOnly name host command }
  | .send _ .stdin, none =>
    remoteReply env request host
        (←
          Linger.App.Remote.stream transport remote.terminal env.client name (read stdinFd 65536)
              Linger.App.Serve.remote.answerMs)
  | _, input =>
    match Linger.App.Serve.remote.call request name ((input.map (·.toList)).getD []) with
    | some (method, params) =>
      let told ← IO.mkRef false
      let pending : IO Unit := do
        if request.op == .kill && !(← told.get) then
          told.set true
          if let some text := Linger.App.client.killSays s!"{name}@{host}" .asked then
            env.tell { text }
      remoteReply env request host
          (←
            Linger.App.Remote.ask transport remote.terminal env.client method params
                Linger.App.Serve.remote.answerMs Linger.App.Serve.remote.deadMs pending)
    | none =>
      say env s!"no method of linger serve performs this on '{Linger.Target.Remote.scrub host}'"
      return { found := .invalid }

/-- What an attach says as it refuses on a terminal that takes no escape sequences, which TERM
names `dumb` (`withTarget`): an attach draws the session's screen with them, and `linger capture`
and `linger send` read and write a session without any. -/
def attachNeedsEscapes : String :=
  "attach needs a terminal that takes escape sequences, and TERM=dumb names one that takes none \
    (use `linger capture` to read a session's screen or `linger send` to type into it)"

/-- **One target boundary for every session verb**: the operand as `Remote.parseTarget` reads it, a
malformed one `invalid` (`invalidTarget`) without connecting; a local session's name goes to the
verb's local action, and a remote one to its host's `serve`, which performs the request there as it
is performed here (`remoteRequest`). An attach not on a terminal `Env.tty` gives needs this
process's input and output to be terminals. -/
private def withTarget (env : Env) (request : Request) (target : String)
    (localAction : String → IO Reply) : IO Reply := do
  match Linger.Target.Remote.parseTarget target with
  | none =>
    return { found := ← invalidTarget env }
  | some parsed =>
    let interactive := request.op == .attach && env.tty.isNone
    if interactive && (!(← stdinIsTty) || !(← (← IO.getStdout).isTty)) then
      throw
          (IO.userError
            "attach needs terminal input and output (use `start`, `resume` or `send` for scripting)")
    if interactive then
      unless Linger.Os.Env.escapes true (← IO.getEnv "TERM") do
        throw (IO.userError attachNeedsEscapes)
    match parsed.host with
    | none =>
      localAction parsed.name
    | some host =>
      remoteRequest env request parsed.name host

/-- `withTarget`, its local action given the session the name leads to now (`Names.find`): every
file of the session is the ID's for the rest of the command, whatever renames follow. A name that
leads to no session's ID is no session (`noSession`), and one a read of the names directory tells
nothing of is refused, as every command refuses it (`findNamed`). -/
private def withSession (env : Env) (request : Request) (target : String)
    (localAction : Names.Ref → IO Reply) : IO Reply :=
  withTarget env request target fun name => do
    match ← findNamed env name with
    | .ok (some s) =>
      localAction s
    | .ok none =>
      return { found := ← noSession env name }
    | .error found =>
      return { found }

/-- Whether the session `s` is there: its daemon answers, or it left a checkpoint, an end record
or a final screen, or the latest tmux-resurrect save has a pane of its name that no record names
(`Source.row`). -/
private def present (env : Env) (s : Names.Ref) : IO Bool := do
  if ← listens s then
    return true
  for path in [← Paths.ckptPath s.id, ← Paths.recordPath s.id, ← Paths.finalPath s.id] do
    if ← Paths.thereAt path then
      return true
  return (← env.source.row s.name).isSome

/-- `withTarget` for a command that may create a session, its local action given the ID the name
leads to, or, when it leads nowhere, a fresh one with an entry for the name (`Names.claim`), whose
claim the action lets go as it begins a request of the ID (`beginRequest`); an action that begins
none, as one refused before it does, lets it go as it ends, and the ID's entry and files go
unless its session is there (`Names.dropOwn`), so that no name is left leading nowhere. A new
session's name is clean text (`Linger.Target.Name.fresh`, `cli_orthogonal`): any other name, as a
key an older linger kept that starts with `-`, leads only to a session that is there (`present`),
and to no new one, which is `invalid`. A name a read of the names directory tells nothing of is
refused, as every command refuses it, and starts nothing over its entry (`findNamed`). -/
private def withNew (env : Env) (request : Request) (target : String)
    (localAction : Names.Ref → IO Reply) : IO Reply :=
  withTarget env request target fun name => do
    if (Linger.Target.Name.fresh name).isNone then
      match ← findNamed env name with
      | .ok (some s) =>
        if ← present env s then
          localAction s
        else
          return { found := ← invalidTarget env }
      | .ok none =>
        return { found := ← invalidTarget env }
      | .error found =>
        return { found }
    else
      match ← findNamed env name with
      | .ok (some s) =>
        localAction s
      | .error found =>
        return { found }
      | .ok none =>
        let s ← Names.claim name
        try
          localAction s
        finally
          if ← s.letGo then
            Names.dropOwn s.id

/-- A reply that shows nothing, once `action` has found what it found. -/
private def reply (action : IO Found) : IO Reply := do
  return { found := ← action }

/-- What a one-shot request found: `done` when the daemon completed it with `done`, otherwise
`refused` after saying why it did not complete. -/
private def requestStatus (env : Env) (name : String) (result : Client.Drained) : IO Found := do
  match result with
  | .done =>
    return .done
  | .refused why =>
    say env why
  | .lost why =>
    say env s!"{why} for '{name}'"
  | .exited ending =>
    say env s!"session '{name}' ended before the request completed ({ending.describe})"
  | .silent =>
    say env s!"no reply from '{name}'"
  return .refused

/-- What one ask of a daemon's `info` on the connection `fd`, within the one-shot reply budget,
heard of it (`askInfo`), as the process reads it (`Process.heard`), with the conversation: `none`
when it tells nothing, the connection lost or the daemon silent. -/
private def askedOn (fd : UInt32) :
    IO
      (Option Linger.Session.Start.Heard ×
        Except (Linger.Session.Start.Look × String) (List (String × String))) :=
  do
  let asked ← askInfo fd (some ((← monotonicMs) + Client.replySilenceMs.toNatClampNeg))
  let look :=
    match asked with
    | .ok info => .answered info
    | .error (look, _) => look
  return (Linger.Session.process.heard look, asked)

/-- One request to a live session, `m`, given up after `Client.replySilenceMs` of silence, as
every one-shot request is (`Client.oneShot`), asked on the connection on which the daemon first
answered `info` saying that its session has not ended: of a daemon whose session ended, which
holds the name only until its last writes are over, the request answers as of a name no daemon
holds (`noSession`), as `send` does, so that its answer does not depend on whether the daemon
still holds the name. A daemon whose `info` tells nothing (`askedOn`), silent within the one-shot
reply budget or its connection lost before it answered, is asked `m` on a connection of its own;
one whose answer fails otherwise, as an answer that is no frame does, is refused, saying why, as
the conversation of `m` would be. -/
private def requireLive (env : Env) (s : Names.Ref) (m : Msg) : IO Found := do
  let fd ←
    match ← Client.dial s.id with
    | .ok fd =>
      pure fd
    | .error .late =>
      return ← unconnected env s.name
    | .error _ =>
      return ← noSession env s.name
  try
    match ← askedOn fd with
    | (some .ended, _) =>
      return ← noSession env s.name
    | (some _, .ok _) =>
      return ← requestStatus env s.name (← Client.oneShotOn fd m unshown)
    | (some _, .error (_, why)) =>
      say env s!"{why} for '{s.name}'"
      return .refused
    | (none, _) =>
      pure ()
  finally
    close fd
  match ← Client.oneShot s.id m unshown with
  | .ok result =>
    requestStatus env s.name result
  | .error .late =>
    unconnected env s.name
  | .error _ =>
    noSession env s.name

/-- Why `send` heard no confirmation from the daemon of the session `name`, which did not answer
within `Client.replySilenceMs`: that no answer came, which `send` says with what that means of what
it sent (`Send.says`). -/
def sendSilent (name : String) : String := s!"no answer from '{name}'"

/-- Why the conversation of `send` with the daemon of the session `name` ended as `ended` before the
daemon confirmed all it wrote: the daemon's refusal, the loss of the connection, the session's
ending, or the daemon's silence (`sendSilent`). -/
private def sendWhy (name : String) : Client.Drained → String
  | .refused why => why
  | .lost why => s!"{why} for '{name}'"
  | .exited ending => s!"session '{name}' ended while sending ({ending.describe})"
  | .silent => sendSilent name
  | .done => s!"session '{name}' confirmed what was sent"

/-- What `send` heard of the daemon of the session `name`, having written nothing, when `reachOn`
did not reach it: that it did not answer within `Client.replySilenceMs`, or, saying why, that it
refused it for its wire level, as linger's client says it (`Handover.Refusal.says`), or that it
hung up, refused or said that its session ended before it answered; and that no daemon answers
for the session when none answered once the command handed it over or took it over. A daemon of
this linger's level tells every drop of the connection's input before the `done` of an `info`
(`Wire.Msg.dropped`): refusing every other level, before it writes, `send` reads a `done` with no
drop told before it as none dropped only of a daemon that tells every drop (`Send.Heard`). -/
private def unreached (name : String) : Reached → Linger.App.Send.Heard
  | .refused fields => .cut 0 (Linger.App.client.refusal name fields)
  | .unheard why silent =>
    if silent then .unanswered
    else .cut 0 s!"session '{name}' did not say which wire level it speaks ({why})"
  | .spoken .. => .unanswered
  | .unconnected => .unanswered
  | .gone => .gone

/-- What `send` heard of the daemon of the session `name` once a write of what it sends stopped as
`ended` before it wrote a byte, every fence it wrote before answered, which confirmed the `total`
bytes it sent, `dropped` of them told dropped: that the daemon answered nothing in time, when it
fell silent before `send` sent anything, and otherwise that `send` sent not all it was to send,
saying why. -/
private def unwritten (name : String) (total dropped : Nat) : Client.Drained → Linger.App.Send.Heard
  | .silent => if total == 0 then .unanswered else .cut dropped (sendWhy name .silent)
  | ended => .cut dropped (sendWhy name ended)

/-- What `send` heard of the daemon of the session `name` on `fd` once the daemon said that it
speaks this linger's wire level (`reachOn`) and `send` wrote `bytes`, the frames of what it
sends and their fence (`Client.fenced`), each write, and the fence's `done`, awaited within
`Client.replySilenceMs` of silence (`Client.writeWithin`, `Client.confirmed`): confirmed, with the
most the daemon told it dropped, once the `done` came; when the daemon took none of them, as
`unwritten` says; and unconfirmed otherwise. -/
private def sendOn (name : String) (fd : UInt32) (bytes : ByteArray) : IO Linger.App.Send.Heard :=
  do
  setNonblock fd
  if let some (ended, wrote)← Client.writeWithin fd bytes then
    return if wrote then .unconfirmed 0 (sendWhy name ended) else unwritten name 0 0 ended
  match ← Client.confirmed fd Linger.Session.wire.start 1 with
  | (.done, dropped) =>
    return .confirmed dropped
  | (ended, dropped) =>
    return .unconfirmed dropped (sendWhy name ended)

/-- What `send` answers of the session `name`, of the `total` bytes it sent, once it heard `heard`
of its daemon, as linger's client decides of what it heard (`Linger.App.client.send`), saying what
the client says of it (`Linger.App.client.sendSays`): how many bytes the daemon dropped, and why it
sent nothing, or not all, or could not confirm what it sent. -/
private def sent (env : Env) (name : String) (total : Nat) (heard : Linger.App.Send.Heard) :
    IO Found := do
  for line in Linger.App.client.sendSays name total heard do
    say env line
  return Linger.App.client.send heard

/-- `send` of `bytes`, the transition `act`, in the frames `Wire.inputFrames` cuts, written to the
session's daemon once `reachOn` reached it for `act`, handing it over first to this binary when
`Handover.plan` says so, and it said that it speaks this linger's wire level, and confirmed by the
`done` that answers the `info` after them (`sendOn`): `send` text, and `session/send`'s bytes.
With no daemon to answer for the session, `send` heard that none does (`Send.Heard.gone`), and of
a daemon whose `info` says that its session ended, that it ended (`Send.Heard.ended`), writing
nothing, which linger's client answers alike (`answers_true`). -/
private def requireLiveSend (env : Env) (s : Names.Ref) (act : Act) (bytes : List UInt8) :
    IO Found := do
  match ← Client.dial s.id with
  | .error .late =>
    sent env s.name bytes.length .unanswered
  | .error _ =>
    sent env s.name bytes.length .gone
  | .ok fd =>
    match ← reachOn env s act fd with
    | .spoken fd fields =>
      try
        if endedIn fields then
          sent env s.name bytes.length .ended
        else
          sent env s.name bytes.length
              (← sendOn s.name fd (Client.fenced (Linger.Session.wire.inputFrames bytes)))
      finally
        close fd
    | other =>
      sent env s.name bytes.length (unreached s.name other)

/-- What `capture` of a saved session has to show once it has rendered: the session, or why
there is none, with what it found. -/
private inductive Captured where
  /-- The saved session, rendered. -/
  | session (bytes : List UInt8)
  /-- None: no session holds the name, or its checkpoint does not decode, as `why` says. -/
  | refusal (found : Found) (why : String)

/-- Run the steps of `plan` through `run`, in order, in the phases `Capture.phases` cuts them into,
which hold the locks where `Capture.work` reads them held (`locks_to_read_holds`): each locked
phase inside one `Paths.withSessionLock` of `name`, which takes both of the name's locks once and
lets them go however its steps end, and the other steps outside it. -/
private def runHolding (s : Names.Ref) (plan : List Linger.App.Capture.Step)
    (run : Linger.App.Capture.Step → IO Unit) : IO Unit := do
  for phase in Linger.App.client.phases plan do
    match phase with
    | .locked inside =>
      Paths.withSessionLock s.id (inside.forM run)
    | .unlocked step =>
      run step

/-- What one offline read of `capture` found: what it showed, or that another process holds the
name, as `why` says. -/
private inductive Offline where
  /-- It took the name and showed the saved session, or said why there is none: `found`. -/
  | read (found : Found)
  /-- Another process holds the name, or its locks could not be taken, as `why` says. -/
  | held (why : String)

/-- One offline read of the name for `capture`, the steps of `Capture.plan`: it holds both locks
through loading and rendering, and lets them go before it writes what it rendered to `sink`, so a
reader that does not read holds up no attach or resume (`locks_to_read_holds`). It reads the
name's checkpoint, or, when it has none, the final screen a program that ended by itself left
(`Effect.finalScreen`), and shows what `Capture.shows` decides of them (`resume_restores`): a
terminal, rendered by `render`, or why there is none, which, of a name with neither whose pane the
latest tmux-resurrect save has, says so, as `wait` does (`paneLine`); a name another process holds
is `held`, with why. Never start or modify a session. -/
private def readOffline (env : Env) (s : Names.Ref) (render : Terminal.Vt.Vt → List UInt8)
    (sink : ByteArray → IO Unit) : IO Offline := do
  -- what it read of the checkpoint, and of the final screen when there is no checkpoint
  let files ← IO.mkRef ((.missing, .missing) : Os.Found ByteArray × Os.Found ByteArray)
  let shown ← IO.mkRef (Captured.refusal .missing (← refusalText s .missing))
  let found ← IO.mkRef Found.unknown
  -- whether a step ran: none does when the locks cannot be taken
  let entered ← IO.mkRef false
  try
    runHolding s Linger.App.client.capture fun step => do
        entered.set true
        match step with
        | .load =>
          match ← Resume.lookCkpt s.id with
          | .missing =>
            files.set (.missing, ← Resume.lookFinal s.id)
          | saved =>
            files.set (saved, .missing)
        | .render =>
          let (saved, final) ← files.get
          let says (file : Linger.App.Capture.File) : IO String := do
            match file with
            | .checkpoint =>
              refusalText s saved
            | .finalScreen =>
              return Linger.App.client.unloaded .finalScreen s.name (← Paths.finalPath s.id) final
          match Linger.App.client.shows saved final with
          | .screen vt =>
            shown.set (.session (render vt))
          | .missing =>
            shown.set (.refusal .missing (← refusalText s .missing))
          | .damaged file =>
            shown.set (.refusal .refused (← says file))
          | .unread file _ =>
            shown.set (.refusal .unknown (← says file))
        | .write =>
          match ← shown.get with
          | .session bytes =>
            sink (ByteArray.mk bytes.toArray)
            found.set .done
          | .refusal .missing why =>
            say env (if (← env.source.row s.name).isSome then paneLine s.name else why)
            found.set .missing
          | .refusal said why =>
            say env why
            found.set said
        | .acquire | .release =>
          pure ()
  catch err =>
    if ← entered.get then
      throw err
    return .held err.toString
  return .read (← found.get)

/-- Whether the daemon of the session `id` answers `info` within `Client.replySilenceMs`: one that
lost a conversation and still answers lost it itself, and one that does not answer has gone or is
going. -/
private def answers (id : String) : IO Bool := do
  match
    ←
      queryInfo id (some ((← monotonicMs) + Client.replySilenceMs.toNatClampNeg))
          (retainUnavailable := false) with
  | some (.ok _) =>
    return true
  | _ =>
    return false

/-- A connected daemon is authoritative, including its errors: the output frames of its reply to
`m` are what the capture shows. A daemon that goes before it answers, as an ending one closes the
connections it has not answered and says nothing to those it has not accepted, answers nothing,
and the capture is answered as if it came after the daemon went: it reads the name offline
(`readOffline`), the saved session, or the final screen the session's program left when it ended
by itself, which the daemon saved before it gave the name up. A daemon that lost the
conversation and still answers (`answers`) is asked once more, and a second loss is its answer;
one that stays silent for `Client.replySilenceMs`, longer than an ending holds a name, is
`refused` unless the name has come free meanwhile. A name another process holds, as an ending
daemon holds it until it has gone, is looked at again, the daemon asked again, until it has been
held for `Wait.heldNameMs` from the look that first found it so, which covers an ending daemon's
drain and its program's stop, and then the capture could not find out, as `wait` could not,
`unknown`, and says why; so it could not at once when a daemon that answers elsewhere holds the
name (`heldWaits`), as one of another runtime directory does for its life. -/
private def cmdRead (env : Env) (s : Names.Ref) (m : Msg) (render : Terminal.Vt.Vt → List UInt8) :
    IO Reply := do
  let out ← IO.mkRef ByteArray.empty
  let sink (bytes : ByteArray) : IO Unit := out.modify (· ++ bytes)
  let mut heldSince : Option Nat := none
  let mut cut := false
  repeat
    out.set ByteArray.empty
    let mut offline := true
    let mut silent := false
    match ← Client.oneShot s.id m sink with
    | .ok (.lost why) =>
      if ← answers s.id then
        if cut then
          say env s!"{why} for '{s.name}'"
          return { found := .refused, shown := .bytes ByteArray.empty }
        cut := true
        offline := false
    | .ok .silent =>
      silent := true
    | .ok (.exited _) =>
      -- the session ended before its daemon answered
      pure ()
    | .ok result =>
      let found ← requestStatus env s.name result
      return { found, shown := .bytes (← out.get) }
    | .error .late =>
      return { found := ← unconnected env s.name, shown := .bytes ByteArray.empty }
    | .error _ =>
      pure ()
    if offline then
      out.set ByteArray.empty
      match ← readOffline env s render sink with
      | .read found =>
        return { found, shown := .bytes (← out.get) }
      | .held why =>
        if silent then
          say env s!"no reply from '{s.name}'"
          return { found := .refused, shown := .bytes ByteArray.empty }
        let now ← monotonicMs
        let first := heldSince.getD now
        if first + Linger.App.client.heldNameMs ≤ now then
          say env s!"no answer for '{s.name}': {why}"
          return { found := .unknown, shown := .bytes ByteArray.empty }
        heldSince := some first
        unless ← heldWaits s (first + Linger.App.client.heldNameMs) do
          say env s!"no answer for '{s.name}': {why}"
          return { found := .unknown, shown := .bytes ByteArray.empty }

/-- What `send -` heard once its daemon's side of the conversation ended as `why` while stdin had
not, every fence it wrote answered, the daemon having told it that it dropped `dropped` bytes of
what it wrote, as when what it sent ended the session's program, as an `exit` ends its shell:
stdin's next event decides. Confirmed once stdin ends with no byte more, all it gave having reached
the daemon, and cut at its next byte, which can no longer reach it. No timeout, as on stdin before:
which of the daemon's going and stdin's end came first changes no verdict. -/
private def stdinDecides (dropped : Nat) (why : String) : IO Linger.App.Send.Heard := do
  repeat
    let _ ← poll #[stdinFd] #[POLLIN] (-1)
    match ← read stdinFd 65536 with
    | none =>
      return .confirmed dropped
    | some bs =>
      if !bs.isEmpty then
        return .cut dropped why
  return .cut dropped why

/-- What `send -` to the session `name` heard once its daemon's side of the conversation ended as
`why` before stdin did, `awaited` fences it wrote unanswered and `dropped` bytes of what it wrote
told dropped: unconfirmed while a fence is unanswered; and otherwise, every fence answered, which
confirms every byte `send -` wrote, stdin's next event decides (`stdinDecides`). -/
private def whenGone (name : String) (awaited dropped : Nat) (why : Client.Drained) :
    IO Linger.App.Send.Heard :=
  if awaited == 0 then stdinDecides dropped (sendWhy name why)
  else pure (.unconfirmed dropped (sendWhy name why))

/-- `send <name> -`: stdin to the session's pty, byte-exact, once `reachOn` reached its daemon for
a pipe, handing it over first to this binary when `Handover.plan` says so, and the daemon said that
it speaks this linger's wire level, each read (≤ 64 KiB) in the frames `Wire.inputFrames`
cuts, each within the decoder's cap (`inputFrames_exact`), written with its fence, an `info`
request whose `done` confirms them (`Client.fenced`), so that a read that ends the session's
program, as an `exit` does its shell, is confirmed before the session ends. The agent's raw input
path — Enter, ^C, ESC, arrow sequences, exact whitespace: everything argv cannot carry.
Poll-then-read so EOF (`read` = `none`) is distinguished from would-block (`some #[]`, looped past)
without spinning; no timeout on stdin on purpose — a slow producer feeding a pipe is legitimate,
and every event the loop answers, input, a reply or either side closing, wakes the poll — but each
write waits for the daemon at most `Client.replySilenceMs` of silence, and so does, once stdin
ends, the `done` of each fence still awaited. Before each `done` the daemon tells how many bytes of
the connection's input it dropped, when it dropped any, and `send -` keeps the most it told. A
daemon that goes, or a session that ends, once every fence was answered leaves the verdict to what
stdin holds (`whenGone`). What it answers and says is linger's client's of what it heard (`sent`),
and a missing session `missing`, as is one whose daemon's `info` says that its session ended, to
which it writes nothing (`Send.Heard.ended`). Nothing accumulates (each chunk is sent and
dropped), so no `Buf` is involved. -/
private def cmdSendStdin (env : Env) (s : Names.Ref) : IO Found := do
  let fd ←
    match ← Client.dial s.id with
    | .ok fd =>
      pure fd
    | .error .late =>
      return ← sent env s.name 0 .unanswered
    | .error _ =>
      return ← sent env s.name 0 .gone
  match ← reachOn env s .pipe fd with
  | .spoken fd fields =>
    if endedIn fields then
      try
        sent env s.name 0 .ended
      finally
        close fd
    else
      pipeOn env s fd
  | other =>
    sent env s.name 0 (unreached s.name other)
where
  /-- `send -` over `fd`, to the daemon `reachOn` reached, which it closes once it is done. -/
  pipeOn (env : Env) (s : Names.Ref) (fd : UInt32) : IO Found := do
    try
      setNonblock fd
      let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
      -- the fences written whose `done` has not come, the bytes of stdin written, and the most of
      -- them the daemon told it dropped
      let mut awaited : Nat := 0
      let mut total : Nat := 0
      let mut dropped : Nat := 0
      let mut go := true
      while go do
        let revs ← poll #[stdinFd, fd] #[POLLIN, POLLIN] (-1)
        if revs[1]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          -- a daemon that stopped accepting resets the connection rather than closing it
          let received ←
            try
              read fd 65536
            catch _ =>
              pure none
          match received with
          | none =>
            return ←
                sent env s.name total (← whenGone s.name awaited dropped (.lost "connection lost"))
          | some bs =>
            if !bs.isEmpty then
              let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
              dec := dec'
              if Linger.Session.wire.failed dec then
                return ←
                    sent env s.name total
                        (← whenGone s.name awaited dropped (.lost "invalid response from daemon"))
              for m in msgs do
                match m with
                | .done =>
                  awaited := awaited - 1
                | .dropped bytes =>
                  dropped := max dropped bytes.toNat
                | .err msg =>
                  return ←
                      sent env s.name total
                          (←
                            whenGone s.name awaited dropped
                                (.refused (Client.replyText "request refused" msg)))
                | .ended outcome =>
                  return ←
                      sent env s.name total
                          (← whenGone s.name awaited dropped (.exited (.outcome outcome)))
                | .exited status =>
                  return ←
                      sent env s.name total
                          (← whenGone s.name awaited dropped (.exited (.status status)))
                | .saved signal =>
                  return ←
                      sent env s.name total
                          (← whenGone s.name awaited dropped (.exited (.saved signal)))
                | _ =>
                  pure ()
        if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          match ← read stdinFd 65536 with
          | none =>
            go := false
          | some bs =>
            if !bs.isEmpty then
              let fence := Client.fenced (Linger.Session.wire.inputFrames bs.toList)
              -- a write that wrote a byte of this read may or may not have delivered it, as may
              -- the writes before while a fence is unanswered
              if let some (ended, wrote)← Client.writeWithin fd fence then
                return ←
                    sent env s.name (if wrote then total + bs.size else total)
                        (if wrote || awaited != 0 then .unconfirmed dropped (sendWhy s.name ended)
                        else unwritten s.name total dropped ended)
              awaited := awaited + 1
              total := total + bs.size
      let (ended, told) ← Client.confirmed fd dec awaited (dropped := dropped)
      sent env s.name total
          (match ended with
          | .done => .confirmed told
          | ended => .unconfirmed told (sendWhy s.name ended))
    finally
      close fd

/-- The line said of how the session `name` ended when a signal killed its program, how its program
ended is unknown, or a signal to its daemon saved it, and that no session has the name when a kill
discarded what it kept; none when its program exited, whose exit status says it. -/
private def endingLine (name : String) : Linger.Session.Ending → Option String
  | .program (.exited _) => none
  | .dismissed => some s!"no session '{name}': a kill discarded what it kept"
  | .program outcome => some s!"session '{name}' ended ({(Client.Ending.outcome outcome).describe})"
  | .saved signal =>
    some
      s!"session '{name}' was saved when signal {signal} stopped its daemon; `linger resume \
          {name}` runs it again"

/-- Say how the session ended, as `endingLine` words it. -/
private def sayEnding (env : Env) (name : String) (ending : Linger.Session.Ending) : IO Unit := do
  if let some line := endingLine name ending then
    say env line

/-- The line said of what the name `name` keeps while no daemon answers for it (`Kept`): what
`endingLine` says of what a wait hears of it (`Kept.answer`), with, of a save whose end record does
not say how it ended, that `linger resume NAME` runs it again; of a pane, that no session has the
name and that the latest tmux-resurrect save has a pane of it, which `linger resume NAME` runs; and
of a name no session took, that no session has it. -/
private def keptLine (name : String) : Linger.App.Kept → Option String
  | .save none =>
    some s!"session '{name}' ended (outcome unknown); `linger resume {name}` runs it again"
  | .pane => some (paneLine name)
  | .nothing false => some s!"no session '{name}'"
  | kept => kept.answer.bind (endingLine name)

/-- What the name of the session `s` keeps while no daemon answers for it, as every command reads
it (`Linger.App.client.kept`, `kept_alike`): from the bytes of its end record, `record`, and whether
its checkpoint and its final screen are there, and, only when it keeps none of them, as only then
`Kept.of` reads it (`Kept.of_pane`), whether the latest tmux-resurrect save has a pane of its name
that no record names (`Source.row`). -/
private def keptOf (env : Env) (s : Names.Ref) (record : Option (List UInt8)) :
    IO Linger.App.Kept := do
  let checkpoint ← Paths.thereAt (← Paths.ckptPath s.id)
  let final ← Paths.thereAt (← Paths.finalPath s.id)
  match Linger.App.client.kept record checkpoint final false with
  | .nothing false =>
    return Linger.App.client.kept record checkpoint final (← env.source.row s.name).isSome
  | kept =>
    return kept

/-- What answers for a name when no daemon does. -/
private inductive Unanswered where
  /-- Another process holds the name, as a daemon does while it starts or ends; `why` says so. -/
  | held (why : String)
  /-- What the name keeps (`keptOf`), read while holding the name when its end record needs it
  (`Record.settled`). -/
  | kept (kept : Linger.App.Kept)

/-- Read what the name of the session `s` keeps (`keptOf`). With a missing end record, or one that
says how its session ended (`Record.settled`), it reads it at once; only a running one, or bytes
that are no record, need the name held to read, since a reader that can hold the name knows the
record's daemon is gone: one look, which `wait` repeats, or, with `deadline`, looks until then, on
the monotonic clock, while another process holds the name and no daemon answers for it
(`Paths.withSessionLockBy`). A record that cannot be read throws. -/
private def unanswered (env : Env) (s : Names.Ref) (deadline : Option Nat) : IO Unanswered := do
  let record ← Record.load s.id
  if (Linger.Session.Record.settled record).isSome then
    return .kept (← keptOf env s record)
  let read : IO (Except IO.Error Linger.App.Kept) := (Record.load s.id >>= keptOf env s).toBaseIO
  let loaded ←
    try
      match deadline with
      | some due =>
        Paths.withSessionLockBy s.id due read
      | none =>
        Paths.withSessionLock s.id read
    catch err =>
      return .held err.toString
  return .kept (← IO.ofExcept loaded)

/-- One look at `name` for `wait` (`Wait.Heard`): its daemon's reply to `m`, given up after
`silenceMs` of silence, or, with no daemon to answer, what the name keeps (`Kept.answer`), that a
daemon holds it, as one of another runtime directory that shares the state directory does while it
listens there, which its daemon lock tells (`Paths.daemonLockPath`), or that another process holds
it; with what to say: why, for a refusal or a held name, and of what the name keeps, its line
(`keptLine`). -/
private def hear (env : Env) (s : Names.Ref) (m : Msg) (silenceMs : Int32) :
    IO (Wait.Heard × String) := do
  match ← Client.oneShot s.id m unshown (untilDone := false) (silenceMs := silenceMs) with
  | .ok (.exited (.outcome outcome)) =>
    return (.ended (.program outcome), "")
  | .ok (.exited (.saved signal)) =>
    return (.ended (.saved signal), "")
  | .ok (.exited (.status status)) =>
    return (.status status, "")
  | .ok .silent | .error .late =>
    return (.silent, "")
  | .ok (.refused why) =>
    return (.refused, why)
  | .ok .done =>
    return (.refused, s!"no exit status from '{s.name}'")
  | .ok (.lost _) | .error _ =>
    match ← unanswered env s none with
    | .kept kept =>
      return (.recorded kept.answer, (keptLine s.name kept).getD "")
    | .held why =>
      if ← lockHeld (← Paths.daemonLockPath s.id) then
        return (.elsewhere, why)
      return (.held, why)

/-- `wait`: block until the session ends and find what `Wait.decide` does with what each look
hears, saying why when that is not the program's own exit. The ending comes from its daemon or,
with no daemon to answer, from what the name keeps once nothing else holds the name (`keptOf`,
`kept_alike`): the program's, or `saved` with the signal for a session a signal to its daemon
saved, whose program did not end by itself and whose checkpoint `resume` runs again, which exits
with 128 plus the signal's number, as a shell's `wait` reports a job that signal stopped;
`missing`, as a shell's `wait` reports an unknown job, when no session has taken the name, when a
kill discarded what it kept, and of a tmux pane, which is no session. A daemon lost during the wait
leaves its own record, never an older one. With
a `deadline` on the monotonic clock, which only a Lean caller gives, `late` once it has passed and
the session is still running, leaving the session as it is. A refusal is `refused`; linger could
not find out only for an unknown ending or a name held with no daemon answering for
`Wait.heldNameMs`, from the look that first found it so. A daemon of another runtime directory
holds the name for as long as its session runs there, and nothing here hears it end, so a name
it holds is looked at again once a second, never past the deadline, until its end record says
how the session ended. -/
private def cmdWait (env : Env) (m : Msg) (deadline : Option Nat) (s : Names.Ref) : IO Found := do
  let mut heldSince : Option Nat := none
  repeat
    -- a silence budget ends a held wait when the time is up; `Int32` bounds one round of it
    let now ← monotonicMs
    let silenceMs : Int32 :=
      match deadline with
      | some limit => Int32.ofNat (min (limit - now) 2147483647)
      | none => -1
    let (heard, why) ← hear env s m silenceMs
    match Linger.App.client.wait deadline heldSince (← monotonicMs) heard with
    | .answer found =>
      match found, heard with
      | .late, _ =>
        say env s!"timed out waiting for '{s.name}'"
      | _, .ended ending =>
        sayEnding env s.name ending
      | _, .recorded _ =>
        unless why.isEmpty do
          say env why
      | _, .refused =>
        say env why
      | _, .held =>
        say env s!"no answer for '{s.name}': {why}"
      | _, _ =>
        pure ()
      return found
    | .again since =>
      heldSince := since
      if let some first := since then
        discard <| nap (first + Linger.App.client.heldNameMs) 20
      else if heard == .elsewhere then
        -- a cadence: the next look at a name a daemon of another runtime directory holds
        let next := (← monotonicMs) + 1000
        discard <| nap (deadline.elim next (min next)) 1000

/-- `cmdWait` of the session `name` leads to now (`Names.find`), which it waits for whatever
renames follow; a name that leads to none is no session, and one a read of the names directory
tells nothing of is refused, as every command refuses it (`findNamed`). -/
private def waitNamed (env : Env) (m : Msg) (deadline : Option Nat) (name : String) : IO Found := do
  match ← findNamed env name with
  | .ok (some s) =>
    cmdWait env m deadline s
  | .ok none =>
    noSession env name
  | .error refusal =>
    return refusal

/-- `wait` for each named session in turn and find what the last one's wait does, as a shell's
`wait` does with several jobs. A remote session's wait is its host's, which takes no deadline. -/
private def waitAll (env : Env) (m : Msg) (names : List String) (deadline : Option Nat) :
    IO Found := do
  if names.isEmpty then
    say env "wait names no session"
    return .invalid
  let some targets := names.mapM Linger.Target.Remote.parseTarget | invalidTarget env
  let mut found : Found := .done
  for target in targets do
    found ←
      match target.host with
      | none =>
        waitNamed env m deadline target.name
      | some host =>
        (·.found) <$> remoteRequest env (.wait names) target.name host
    if found == .late then
      return found
  return found

/-- Whether `name` had a checkpoint or a final screen, which this discards. -/
private def dropSaved (name : String) : IO Bool := do
  let final ← Resume.dropFinal name
  if ← Paths.thereAt (← Paths.ckptPath name) then
    Resume.dropCkpt name
    return true
  return final

/-- Discard what the session `name` left itself, its checkpoint and its final screen, while holding
the name, which another process may hold while it reads, for up to `Wait.heldNameMs`
(`Paths.withSessionLockBy`), keeping its end record: whether it had either to discard, or why
another process holds the name. -/
private def discardSaved (name : String) : IO (Except String Bool) := do
  let discarded ←
    try
      Paths.withSessionLockBy name ((← monotonicMs) + Linger.App.client.heldNameMs) do
          return ← (dropSaved name).toBaseIO
    catch err =>
      return .error err.toString
  return .ok (← IO.ofExcept discarded)

/-- Discard the newest of what the name of the session `s` keeps while no daemon answers for it
(`keptOf`), as `Kill.discard` says (`Linger.App.client.discard`, `kept_alike`): of a save, its
checkpoint and its final screen, and only then its end record, which becomes `dismissed`, so that
a kill cut short between the two leaves nothing `resume` runs; of the screen of a session whose
program ended, its checkpoint and its final screen, keeping how its program ended; of how a
program ended, when that is all the name keeps, its end record, which becomes `dismissed`; and
nothing of a pane, which the kill hides once it has let the name go (`Source.dismiss`), or of a
name that keeps nothing. What it discards. -/
private def dropKept (env : Env) (s : Names.Ref) : IO Kill.Discard := do
  let plan := Linger.App.client.discard (← keptOf env s (← Record.load s.id))
  match plan with
  | .save =>
    discard <| dropSaved s.id
    Record.save s.id (flush := true) .dismissed
  | .screen =>
    discard <| dropSaved s.id
  | .ending =>
    Record.save s.id (flush := true) .dismissed
  | .pane | .nothing =>
    pure ()
  return plan

/-- Discard what the name of the session `s` keeps as `dropKept` does, while holding the name,
which another process may hold while it reads, for up to `Wait.heldNameMs`
(`Paths.withSessionLockBy`): what it discards, or why another process holds the name. -/
private def discardKept (env : Env) (s : Names.Ref) : IO (Except String Kill.Discard) := do
  let discarded ←
    try
      Paths.withSessionLockBy s.id ((← monotonicMs) + Linger.App.client.heldNameMs) do
          return ← (dropKept env s).toBaseIO
    catch err =>
      return .error err.toString
  return .ok (← IO.ofExcept discarded)

/-- What the daemon `kill` reached did with its request to end the session. -/
private inductive Taken where
  /-- It refused the request, saying why. -/
  | refused (why : String)
  /-- It took the request; `asked` is the start its `info` answer reported (`startOf`), or `none`
  when it reported none `kill` can tell it by. -/
  | took (asked : Option (String × String))
  /-- It took no connection within the process's `connectWaitMs` (`Client.dial`), so that it was
  asked nothing. -/
  | unconnected

/-- The start a daemon's `info` answer reports, its program's pid and when it started, which tell
its session from every other session's, even one under the same name: `none` without a pid. -/
private def startOf (info : List (String × String)) : Option (String × String) :=
  (info.lookup "pid").map fun pid => (pid, (info.lookup "created").getD "")

/-- What a conversation that asked a daemon to end its session found: a refusal, or, however else
it ended, that the daemon took the request, which it answers by closing the connection. -/
private def tookOf (asked : Option (String × String)) : Client.Drained → Taken
  | .refused why => .refused why
  | _ => .took asked

/-- How long a kill waits for what it hears next before it tells the person at the command line
what it waits for (`Kill.says`): a second, so that a kill of a program that ends at once tells
nothing. It decides nothing: the kill waits on. -/
private def killTellMs : Nat := 1000

/-- Ask the daemon of the session `s` which session it serves, `Wire.Msg.info`, and, once it
answered, to end it, `m`, on the same connection, so that what `kill` learns is of the daemon that
takes `m`, and so that no request to end a session waits in the queue of a daemon that answers
nobody, as a stopped one, to end it once the person left. It waits for the answer as long as that
takes, doing `waits` once it has waited `killTellMs`, and asks again when the connection is lost
before it, as an ending daemon of an earlier build closes one: `none` when no daemon answers, and
`unconnected` when it took no connection in time (`Client.dial`). A daemon whose answer is none
this linger reads refuses it, saying why, as the conversation of `m` would. -/
private def askEnd (s : Names.Ref) (m : Msg) (waits : IO Unit) : IO (Option Taken) := do
  let due := (← monotonicMs) + killTellMs
  repeat
    let fd ←
      match ← Client.dial s.id with
      | .ok fd =>
        pure fd
      | .error .late =>
        return some .unconnected
      | .error _ =>
        return none
    try
      match ← infoOn fd (some due) waits with
      | .ok info =>
        return some (tookOf (startOf info) (← Client.oneShotOn fd m unshown))
      | .error (.refused, why) =>
        return some (.refused s!"{why} for '{s.name}'")
      | .error _ =>
        pure ()
    finally
      close fd
    if due ≤ (← monotonicMs) then
      waits
    pause 20
  return none
where
  /-- Ask the daemon on `fd` for its `info` and await its answer for as long as it takes, doing
  `waits` once `due` passed before it came. -/
  infoOn (fd : UInt32) (due : Option Nat) (waits : IO Unit) :
    IO (Except (Linger.Session.Start.Look × String) (List (String × String))) := do
    match ← (Client.sendMsg fd .info).toBaseIO with
    | .error err =>
      return .error (.lost, toString err)
    | .ok () =>
      unless ← Client.readable fd due do
        waits
        discard <| Client.readable fd none
      readAnswer fd

/-- One look at the session `id`'s name for `kill`, once its daemon has taken the request to end
the session (`Kill.Heard`), which waits for the session's end until `due`, when that is given, and
else for as long as it takes: no process holds the name; the daemon `kill` asked, whose `info`
reported the start `asked`, answers for it as itself, saying that its session ended (`endedIn`), as
it does while it holds the name for its last writes, or tells how it ended as that comes, as it
tells a `wait`, and has not by `due`; another daemon answers for it; or a process holds it that
`kill` cannot tell from the one it asked, as one that answers nothing by `due` or whose connection
is lost. -/
private def look (id : String) (asked : Option (String × String)) (due : Option Nat) :
    IO Kill.Heard := do
  if
      ←
        (try
            Paths.withSessionLock id (pure true)
          catch _ =>
            pure false) then
    return .free
  let some start := asked | return .held
  match ← Client.reach id with
  | .error _ =>
    return .held
  | .ok fd =>
    try
      match ← (Client.sendMsg fd .info).toBaseIO with
      | .error _ =>
        return .held
      | .ok () =>
        unless ← Client.readable fd due do
          return .held
        match ← readAnswer fd with
        | .error _ =>
          return .held
        | .ok info =>
          if startOf info != some start then
            return .newer
          if endedIn info then
            return .ended
          let left ←
            due.mapM fun due => do
                return due - (← monotonicMs)
          match
            ←
              Client.oneShotOn fd .wait unshown (untilDone := false) (silenceMs :=
                  (left.map Int32.ofNat).getD (-1)) with
          | .exited _ =>
            return .ended
          | .silent =>
            return .asked
          | _ =>
            return .held
    finally
      close fd

/-- `kill`: ask the session's daemon, `m`, to end the session's program, and find what
`Kill.decide` does with what each look at the name hears once the daemon has taken it. The daemon
asks the program to end as closing its terminal would, and, of a session a kill already asked to
end, by force (`Session.Stop.askOf`); it tells whoever is attached or waiting how the program ended
once it did, records that and gives the name up. So the session has ended once no process holds the
name, once a newer session does, which can take it only after that, and it says so, or once the
daemon it asked says that its session ended, which a daemon says while it holds the name only for
its last writes, and which discards what the session left itself. The daemon it asks is the one
that answers its `info` on the same connection (`askEnd`), told by the start it reports
(`startOf`). It waits for that end as long as the program takes, since a program saves its work
then: after `killTellMs` it tells the person at the command line what it waits for, once each, and
a person who leaves it leaves the program ending. Once no process holds the name, what a program
that ended by itself as the kill came left, its final screen and, when nobody saw it end, its
checkpoint, is discarded, keeping how it ended. With no daemon, the kill discards the newest of
what the name keeps and is `done` (`discardKept`, `kept_alike`): a save, whose end record then says
that a kill discarded it; the screen of a session whose program ended, seen or not, keeping how it
ended for `wait` and `ls`; how a program ended, when that is all the name keeps, which then says
that a kill discarded it; and the latest tmux-resurrect save's pane of the name, which the end
record a kill leaves hides (`Source.dismiss`), each holding the name, which another process may
hold while it reads, for up to `Wait.heldNameMs`. A name that keeps nothing is `missing`; a
refusal, or a name another process still holds then, says why and is `refused`. -/
private def cmdKill (env : Env) (m : Msg) (s : Names.Ref) : IO Found := do
  let told ← IO.mkRef ([] : List Kill.Heard)
  -- tell what a look heard, as the kill waits, once
  let waits (heard : Kill.Heard) : IO Unit := do
    unless (← told.get).contains heard do
      told.modify (heard :: ·)
      if let some text := Linger.App.client.killSays s.name heard then
        env.tell { text }
  match ← askEnd s m (waits .held) with
  | some (.refused why) =>
    say env why
    return .refused
  | some .unconnected =>
    unconnected env s.name
  | some (.took asked) =>
    let mut due := some ((← monotonicMs) + killTellMs)
    repeat
      let heard ← look s.id asked due
      match Linger.App.client.kill heard with
      | .answer found =>
        if let some text := Linger.App.client.killSays s.name heard then
          say env text
        if heard == .free then
          -- a program that ended by itself as the kill came left its final screen and, when
          -- nobody saw it end, its checkpoint: the kill discards them as it discards a saved
          -- session's, so what it leaves does not depend on which came first; a daemon that holds
          -- the name for its last writes discards what the session left itself
          discard <| discardSaved s.id
        return found
      | .again =>
        if due.all (· ≤ (← monotonicMs)) then
          waits heard
          due := none
        if heard == .held then
          pause 20
    return .unknown
  | none =>
    match ← discardKept env s with
    | .ok .pane =>
      if ← env.source.dismiss s.name ((← monotonicMs) + Linger.App.client.heldNameMs) then
        return .done
      noSession env s.name
    | .ok .nothing =>
      noSession env s.name
    | .ok plan =>
      return plan.found
    | .error why =>
      say env why
      return .refused

/-- Whether a live or saved session holds the ID `id`: a daemon answers on its socket whose
session has not ended, as one ask of its `info` within the one-shot reply budget reads as the
process reads it (`Process.heard`), or one whose ask tells nothing, silent within it or its
connection lost, or the ID's checkpoint exists. A daemon whose session ended holds the name only
until its last writes are over, and a rename reads its session as it reads one no daemon holds, so
that what the rename answers does not depend on whether the daemon still holds the name. -/
private def held (id : String) : IO Bool := do
  match
    Linger.Session.process.heard
      (← lookFor id ((← monotonicMs) + Client.replySilenceMs.toNatClampNeg)) with
  | some .ended | some .nobody =>
    Paths.thereAt (← Paths.ckptPath id)
  | _ =>
    return true

/-- What a rename to `new` says when it refuses the live session `s` for its daemon's wire level,
once `reachOn` reached the daemon for the rename, handing it over first to this binary when
`Handover.plan` says so: the refusal linger's client words (`Handover.Refusal.says`) of a daemon
this linger does not reach, as one an older linger started, which keeps no name but its ID, or
one a newer linger started; `none` for a session with no daemon, as a saved one, and for one whose
daemon speaks this linger's wire level, which keeps the session's ID apart from its name, as every
daemon that speaks it does. Each refusal comes with what the rename finds of it, `refused`, but of a
daemon that took no connection in time (`Client.dial`), which linger's client says and finds as it
does every such daemon (`unconnected`). A daemon that does not answer throws. -/
private def unrenamable (env : Env) (s : Names.Ref) (new : String) : IO (Option (String × Found)) :=
  do
  let fd ←
    match ← Client.dial s.id with
    | .ok fd =>
      pure fd
    | .error .late =>
      return some (Linger.App.client.unconnectedSays s.name, Linger.App.client.unconnected)
    | .error _ =>
      return none
  match ← reachOn env s (.rename new) fd with
  | .spoken fd _ =>
    close fd
    return none
  | .refused fields =>
    return some (Linger.App.client.refusal s.name fields, .refused)
  | .unheard why _ =>
    throw (IO.userError s!"{why}, so the session cannot be renamed")
  | .unconnected =>
    return some (Linger.App.client.unconnectedSays s.name, Linger.App.client.unconnected)
  | .gone =>
    return none

/-- How many times a rename reads the names and asks their sessions' daemons before it gives up on
names that changed each time before it took the names lock (`cmdRename`). -/
private def renameTries : Nat := 3

/-- `rename old new`: give the session `old` leads to the name `new`, as `Names.Rename.plan`
decides, holding the names lock, under which it first moves each entry an older linger left under a
name with a bidirectional control, as a command's load does (`Names.loadHeld`). It asks the
sessions' daemons what it decides on before it takes the lock, so that a rename that waits on a
daemon holds up no other command, and under the lock it reads the names again: when either name
leads elsewhere by then, it asks again, up to `renameTries` times. It refuses,
changing nothing, an invalid new name (`invalid`), an
old name no live or saved session has (`missing`), and, `refused`, a new name a live or saved
session has, and a session whose daemon this linger does not reach, saying why (`unrenamable`),
once it asked one of an older build that can hand its session over to hand it over to this
binary; a session whose daemon says that it ended it reads as one no daemon holds (`held`), as
`send` does. The session keeps its ID, and with
it its program, its terminal, its clients, its waiters, its description and its status, and its
files stay where they are: only its name changes, the old name's entry moving to the new name, or
an entry made for it, neither replacing a name (`Names.move`, `Names.create`). An entry the new
name has whose session is gone is removed first, holding that session's ID, as is a name that is
its own free ID held, so that no start takes the new name meanwhile, an ID another process holds
while it reads being tried again for up to `Wait.heldNameMs`; a start that places it first wins,
and the rename then refuses. A rename that takes a name an ended session had replaces that
session as the names directory says (`Names.replace`, `replaced_gone`): its end record goes first,
so that no sweep re-links it, then the new name's entry, then the name is placed, and then every
other file of it, the final screen its program left, as a start that takes the name removes it,
its log and its lock files (`Names.sweepReplaced`), whether or not the rename placed the name, so
that neither that name nor the session's ID leads to it again. Once the name is placed, the
session's name record carries it (`Names.writeRecord`). Each name leads where a command reads it,
a key no entry has only to the session whose name record lets it (`Names.lookupRead`), so that a
rename never replaces a session a rename named otherwise. An old name, or a valid new one, that a
read of the names directory tells nothing of is refused, as every command refuses it, changing
nothing (`unread_refused`). -/
private def cmdRename (env : Env) (new old : String) : IO Found := do
  -- a new name is clean text (`cli_orthogonal`); an older key that starts with `-` stays
  -- reachable, but is no new name
  let valid := (Linger.Target.Name.fresh new).isSome
  -- what the rename says when it refuses the session's daemon for its wire level, and what it finds
  let refusal ← IO.mkRef (none : Option (String × Found))
  -- the name a read of the names directory told nothing of, and why
  let unresolved ← IO.mkRef (none : Option (String × Linger.Session.Names.Unread))
  let mut outcome : Option Linger.Session.Names.Rename.Plan := none
  for _ in [0:renameTries] do
    refusal.set none
    -- the daemons are asked before the names lock is taken, so that a rename that waits on one
    -- holds up no other command; under the lock the names are read again, and a rename whose
    -- names changed meanwhile is tried again
    -- each name leads where a command reads it, a key no entry has as its session's name record
    -- lets it (`unread_refused`), so that no rename replaces a session a rename named otherwise
    let seen ← Names.readAll
    let leadsIn : String → IO (Option String) := fun name => do
      match ← Names.lookupRead seen name with
      | .leads id =>
        return id
      | .unread _ =>
        return none
    let oldId ← leadsIn old
    let newId ←
      if valid then
        leadsIn new
      else
        pure none
    let oldHeld ←
      match oldId with
      | some id =>
        held id
      | none =>
        pure false
    let newHeld ←
      match newId with
      | some id =>
        if oldId == some id then
          pure true
        else
          held id
      | none =>
        pure false
    let older ←
      if valid && oldHeld && !newHeld then
        oldId.mapM fun id => do
            let said ← unrenamable env { name := old, id } new
            refusal.set said
            return said.isSome
      else
        pure none
    outcome ←
      Names.withLock do
          let table ← Names.loadHeld
          let read ← Names.readAll
          let oldNow ← Names.lookupRead read old
          let newNow ←
            if valid then
              Names.lookupRead read new
            else
              pure (.leads none)
          let unread :=
            [(old, oldNow), (new, newNow)].findSome? fun (name, found) =>
              match found with
              | .unread why => some (name, why)
              | .leads _ => none
          if let some named := unread then
            unresolved.set (some named)
            return some (.refuse .missing)
          unless oldNow == .leads oldId && newNow == .leads newId do
            return none
          match Linger.Session.names.renamePlan valid oldHeld (older.getD false) newHeld, oldId with
          | .move, some id =>
            let place : IO Bool :=
              if (table.lookup old).isSome then Names.move old new else Names.create new id
            let placed ←
              match newId with
              | some free =>
                Paths.withSessionLockBy free ((← monotonicMs) + Linger.App.client.heldNameMs) do
                    if ← held free then
                      return false
                    -- the name's next session is this one, so the session it replaced goes: its
                    -- end record first, so that no sweep re-links it, then its entry, and then,
                    -- once the name is placed or not, every other file of it, its final screen as
                    -- a start's does, since the entry removed may have been its last name
                    Names.replace new free (table.lookup new).isSome place
              | none =>
                place
            unless placed do
              return some (.refuse .taken)
            -- the name placed, it leads where `Names.rename` says: to the session's ID
            -- (`rename_moves`), which no other rename can change while this one holds the lock
            let after := Linger.Session.names.rename table old new id
            unless
              Linger.Session.names.resolve (← Names.read) new ==
                Linger.Session.names.resolve after new do
              throw (IO.userError s!"the names changed while '{old}' was renamed '{new}'")
            -- the session's name record carries its new name, which a sweep writes again where
            -- this write fails (`records_named`)
            discard <| (Names.writeRecord id new).toBaseIO
            return some Linger.Session.Names.Rename.Plan.move
          | .move, none =>
            return some (.refuse .missing)
          | plan, _ =>
            return some plan
    if outcome.isSome then
      break
  if let some (name, why)← unresolved.get then
    return ← unresolvedFound env name why
  let some plan :=
    outcome | throw (IO.userError s!"the names changed while '{old}' was renamed '{new}'")
  match plan with
  | .move =>
    return .done
  | .refuse .invalid =>
    say env s!"invalid session name '{new}' (use {Paths.nameRule})"
    return .invalid
  | .refuse .missing =>
    noSession env old
  | .refuse .taken =>
    say env s!"session '{new}' exists, and rename replaces no session"
    return .refused
  | .refuse .older =>
    let some (said, found) := ← refusal.get | return .refused
    say env said
    return found

/-- What `ls NAME` found of the local name `name` (`Named.Heard`), given the rows the listing of
every session gave the names it lists, `rows`: the row it gives the name, of its live or saved
session; else what the session the name leads to keeps says (`keptOf`, `Kept.answer`), read
holding the name when the answer depends on it, for up to `Wait.heldNameMs` while another process
holds it, `none` when the name leads to no session, and of a pane, the row of the latest
tmux-resurrect save's pane of the name, which that listing lists while no record names it; or that
another process held the name throughout, with why, once that listing, asked again, still gives the
name no row, as it gives one of a daemon that came up meanwhile. A name with no row that a read of
the names directory tells nothing of is refused, as every command refuses it (`findNamed`). -/
private def namedHeard (env : Env) (rows : List (List (String × String))) (name : String) :
    IO (Except Found (Linger.App.Named.Heard × String)) := do
  if let some row := rows.find? (·.lookup "name" == some name) then
    return .ok (.listed row, "")
  let deadline := (← monotonicMs) + Linger.App.client.heldNameMs
  let found ←
    match ← findNamed env name with
    | .ok found =>
      pure found
    | .error refusal =>
      return .error refusal
  match ← found.mapM (unanswered env · (some deadline)) with
  | none =>
    return .ok (.recorded none, "")
  | some (.kept .pane) =>
    match ← env.source.row name with
    | some row =>
      return .ok (.listed row, "")
    | none =>
      return .ok (.recorded none, "")
  | some (.kept kept) =>
    return .ok (.recorded kept.answer, "")
  | some (.held why) =>
    -- the look ends once a daemon answers for the name, as one that came up meanwhile does:
    -- its row is the name's
    let again ← localRows (reach := reachWord) (only := some [name])
    match again.find? (·.lookup "name" == some name) with
    | some row =>
      return .ok (.listed row, "")
    | none =>
      return .ok (.held, why)

/-- `ls name...`: the named sessions' listing rows, as `ls` lists them, in the order named, each a
session's fields as its daemon reports them, with how this linger reaches the daemon
(`reachWord`), then its name, state and status, or the row of the latest tmux-resurrect save's pane
of that name, which `ls` lists while no record names it; with no daemon or checkpoint for a name,
what the command line's client does with what its end record says (`Linger.App.client.named`):
the row of how the last session to hold it ended, its name, status and attention and its
program's ending, or, for a name no session holds, as `resume` finds it, no row, `missing`. A
`name@host` target is listed by its host's `serve`, its record every field the host gave, named
`name@host`. A name another process holds with no daemon answering is looked at for up to
`Wait.heldNameMs` (`namedHeard`), and one still held then says why and is `refused`; a name a read
of the names directory tells nothing of is refused, as every command refuses it, and listed no
row. -/
private def cmdListNamed (env : Env) (porcelain : Bool) (names : List String) : IO Reply := do
  let some targets := names.mapM Linger.Target.Remote.parseTarget |
    do
      return { found := ← invalidTarget env }
  let rows ←
    localRows (reach := reachWord) (only :=
        some (targets.filterMap fun t => if t.host.isNone then some t.name else none))
  let mut found : Found := .done
  let mut shown : List (List (String × String)) := []
  for target in targets do
    if let some host := target.host then
      let remote ← remoteRequest env (.list (.named porcelain names)) target.name host
      if let .rows _ rows := remote.shown then
        shown := shown ++ rows
      found := Linger.App.cli.worse found remote.found
    else
      match ← namedHeard env rows target.name with
      | .error refusal =>
        found := Linger.App.cli.worse found refusal
      | .ok (heard, why) =>
        match Linger.App.client.named target.name heard with
        | .lists row =>
          shown := shown ++ [row]
        | .answer .missing =>
          found := Linger.App.cli.worse found (← noSession env target.name)
        | .answer answer =>
          say env s!"no answer for '{target.name}': {why}"
          found := Linger.App.cli.worse found answer
  return { found, shown := .rows porcelain shown }

/-- `ls`: the attention counts, the sessions as a tmux-resurrect save, or a listing of every
session, the remote hosts' too with `-r`, or of the named ones. -/
private def cmdView (env : Env) : View → IO Reply
  | .summary => do
    return { found := .done, shown := .text (← summaryText) }
  | .resurrect => do
    return { found := .done, shown := .text (← env.source.save) }
  | .every porcelain remote => do
    match ← resolveRemotes env remote with
    | some remotes =>
      cmdList env porcelain remotes
    | none =>
      return { found := .refused }
  | .named porcelain names => cmdListNamed env porcelain names

/-- `reply`, whose `after` runs in the namespace `Env.dirs` of the request that gave it, wherever
its caller runs it, and says an error it throws, as `perform` says one its request throws. -/
private def afterIn (env : Env) (reply : Reply) : Reply :=
  { reply with
    after :=
      Paths.withDirs env.dirs do
        try
          reply.after
        catch err =>
          say env err.toString }

/-- **Perform a request**: take the transition `plan` gives it (`cli_one_meaning`), in the namespace
`Env.dirs`, through the one command of its operation, and give back what it found and what it
shows, and what it does once its caller used them, which runs in that namespace too (`afterIn`).
This is the one place a request reaches its operation. A `deadline` on the monotonic clock bounds a
wait, for a Lean caller, which cannot run `timeout(1)` around a call. An error the operation throws
is said, and found `refused`, but for a refusal to start a thread, as none can start now
(`Os.Shell.isNoThread`), which is found as linger's own failure (`cli.noThread`), as every such
refusal is. -/
def perform (env : Env) (request : Request) (deadline : Option Nat := none) : IO Reply :=
  afterIn env <$>
    Paths.withDirs env.dirs do
      try
        match request, Linger.App.cli.plan request with
        | .attach _ target _, .attach mode command =>
          if mode == .readOnly then
            withSession env request target fun s => reply (cmdAttach env s mode command)
          else
            withNew env request target fun s => reply (cmdAttach env s mode command)
        | .list _, .list view =>
          cmdView env view
        | .start target _ _, .start program args =>
          withNew env request target fun s => reply (cmdStart env s (program :: args))
        | .resume target, .resume =>
          withSession env request target fun s => reply (cmdResume env s)
        | .send target (.text _), .deliver bytes =>
          withSession env request target fun s =>
              reply (requireLiveSend env s (.deliver bytes) bytes)
        | .send target .stdin, .pipe =>
          match env.input with
          | some bytes =>
            withSession env request target fun s => reply (requireLiveSend env s .pipe bytes.toList)
          | none =>
            withSession env request target fun s => reply (cmdSendStdin env s)
        | .detach target, .ask m =>
          withSession env request target fun s => reply (requireLive env s m)
        | .kill target, .ask m =>
          withSession env request target fun s => reply (cmdKill env m s)
        | .rename target _, .rename new =>
          withTarget env request target fun name => reply (cmdRename env new name)
        | .capture history target, .ask m =>
          withSession env request target fun s =>
              cmdRead env s m
                (if history then Terminal.Render.history else Terminal.Render.screenText)
        | .resize target _ _, .ask m =>
          withSession env request target fun s => reply (requireLive env s m)
        | .wait targets, .ask m =>
          reply (waitAll env m targets deadline)
        | .serve, .serve =>
          match env.serve with
          | some server =>
            reply server
          | none =>
            say env "serve needs its caller's server, which the command line passes"
            return { found := .refused }
        | .serveTable _ target, .table mode =>
          match env.table with
          | some peer =>
            reply (peer target (mode == .readOnly))
          | none =>
            say env "serve-table needs its caller's peer, which the command line passes"
            return { found := .refused }
        | _, _ =>
          -- `plan` gives each request its own operation's transition (`cli_one_meaning`)
          return { found := .unknown }
      catch err =>
        say env err.toString
        return { found := if ← Os.Shell.isNoThread err then Linger.App.cli.noThread else .refused }

/-- `attach`: connect this process's terminal to the session `target`, read-only on request,
starting it with `command`, or the shell, when none holds the name; how the attach ended. -/
def attach (env : Env) (target : String) (readOnly : Bool := false) (command : List String := []) :
    IO Found := (·.found) <$> perform env (.attach readOnly target command)

/-- `ls`: the sessions as `view` reports them, and what the listing found; a listing of every
session tidies the state directory, telling what its sweep read through `tell`, when its caller runs
the reply's `after`, once it used the rows (`Reply.after`). -/
def list (env : Env) (view : View) : IO Reply := perform env (.list view)

/-- `start`: run `program` with `args`, exactly, in a new session `target`. -/
def start (env : Env) (target program : String) (args : List String := []) : IO Found :=
  (·.found) <$> perform env (.start target program args)

/-- `resume`: run the saved or ended session `target`'s program again. -/
def resume (env : Env) (target : String) : IO Found := (·.found) <$> perform env (.resume target)

/-- `send`: deliver `input` to the session `target`'s program. -/
def send (env : Env) (target : String) (input : Input) : IO Found :=
  (·.found) <$> perform env (.send target input)

/-- `detach`: disconnect every client attached to the session `target`. -/
def detach (env : Env) (target : String) : IO Found := (·.found) <$> perform env (.detach target)

/-- `kill`: end the session `target`, or discard a saved one, and return once it has ended. -/
def kill (env : Env) (target : String) : IO Found := (·.found) <$> perform env (.kill target)

/-- `rename`: give the session `target` the name `new`. -/
def rename (env : Env) (target new : String) : IO Found :=
  (·.found) <$> perform env (.rename target new)

/-- `capture`: what the read of the session `target`'s screen, or history, found, and its
bytes. -/
def capture (env : Env) (target : String) (history : Bool := false) : IO (Found × ByteArray) := do
  let reply ← perform env (.capture history target)
  match reply.shown with
  | .bytes bytes =>
    return (reply.found, bytes)
  | _ =>
    return (reply.found, ByteArray.empty)

/-- `resize`: set the size of the session `target`, which no client is attached to. -/
def resize (env : Env) (target : String) (cols rows : Nat) : IO Found :=
  (·.found) <$> perform env (.resize target cols rows)

/-- `wait`: wait for the sessions' programs to end, and find how the last one ended; with a
`deadline` on the monotonic clock, `late` once it has passed. -/
def wait (env : Env) (targets : List String) (deadline : Option Nat := none) : IO Found :=
  (·.found) <$> perform env (.wait targets) deadline

/-- What linger's processes of the namespace `Env.dirs` listen on or are bound to, each once, as
`Os.Shell.listening` reports each of them (the world claim `Os.Listen.Reports`): this process and
each live session's daemon, which the kernel names as the process at the other end of a connection
to the session's socket (`Os.Shell.peerPid`). A daemon listens on its session's socket and is bound
to the socket its program's notifications come to, two Unix sockets, and no linger process
listens on an IP port. -/
def listening (env : Env) : IO (List Os.Listen.Endpoint) :=
  Paths.withDirs env.dirs do
    let mut pids := [← getpid]
    for listed in ← Paths.listSocketNames do
      let .ok fd ← Client.reach listed.name | continue
      let daemon ←
        try
          peerPid fd
        finally
          close fd
      if let some pid := daemon then
        unless pids.contains pid do
          pids := pids ++ [pid]
    let mut endpoints := []
    for pid in pids do
      for endpoint in ← Os.Shell.listening pid do
        unless endpoints.contains endpoint do
          endpoints := endpoints ++ [endpoint]
    return endpoints

end Linger.App.Api
