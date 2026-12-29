module

public import Linger.App.CoreSpec
public import Linger.Target.CoreSpec
import Linger.App.CoreCode.Serve
import Linger.Target.CoreCode.Remote
public import Linger.Session.CoreCode.Wire -- shake: keep (the compiler unfolds `wire.D` publicly)
public import Os.WorldCode.Command
import Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Relay
import ExactJSON.Solution.Read

public section

/-! # Linger.App.Remote — a host's `serve`, through its transport

Every command on a remote session runs `linger serve` on the host through the host's transport
(`Remote.argv`), and nothing else, and talks to it as any client of `serve` does: it writes the
handshake and, once the host's `serve` has shaken hands (`greet`), its call, one JSON-RPC message a
line, on the transport's standard input, and reads what the host's `serve` writes, a line at a time
as it comes, on its standard output (`ask`, `stream`): each line up to `hostLineCap` bytes, a longer
one no message, and of the messages it keeps the first response to the handshake and the first to
its call (`Serve.Remote.firsts`), all it reads of them. A host whose linger is none this one speaks
with is written the handshake alone, so that it is left as it is. No word of the request reaches a
shell. The transport shares this process's terminal when the caller lets it, as ssh asking for a
password needs, and otherwise leads a process group of its own.

A remote attach is a bridge (`bridge`): once the host's `serve` has shaken hands, it hands the
attach client one end of each of two connected pairs of sockets, a connection, on which the client
converses as it does with a daemon, and a line, on which it types as on its session's keyboard. It
relays the host's `session/attach` stream to the client as the frames of the bytes it carries
(`Serve.Remote.relay`), and to the host the attach's conversation, the sizes of its terminal that
the connection brings (`Serve.Remote.up`) and what the line brings, as it is typed
(`Serve.Remote.forwarded`), once the host let the attach in, and its leaving (`Serve.Remote.leave`).
What becomes of each byte typed on the line is linger's relay's to say (`Linger.App.Serve.relay`,
`remote_typed_told`): the bridge writes it the host, in order, or counts it, with what the line
still held once its client let it go, in what its `join` gives, which the attach says as it says
what a session's keyboard did not take.
A remote table is a bridge to the host's `session/table` (`tableBridge`): its updates are frames,
which it applies to the grid the table's subscriber holds and hands on as looks, with what passed as
each frame carries it, and the table converses and types on it as an attach does, its size relayed
as the table's (`Serve.Remote.noted`). A bridge of `serve`'s also takes the controls its step
forwards to the host (`Asks`), each a request or a notification of its own, and hands the step the
host's answer of each request, whichever the host answers first.

A command waits for the answer of the handshake and then for its call's as long as
`Serve.remote.answerMs` says of each method, from when it begins to write it; once one is overdue,
it ends the transport (`overdue`), with SIGTERM first when the transport shares this process's
terminal (`Command.Talk.endBy`), and says so. While it awaits the answer of a `wait` or a `kill`,
during which a host's `serve` writes that it still works on its requests, it also waits for the host
to write something as long as `Serve.remote.deadMs` says, from when it last did; once that passed
and the host has written nothing linger has yet to read (`Talk.readHeard`), it takes the link as
lost, ends the transport and says so (`Asked.dead`). A bridge waits so for the handshake alone, and,
once its client let it go, for its relay to write the host what it holds of what was typed and then
for the host's end, `endMs` each, as a command waits for the host's end once its answers came. -/

namespace Linger.App.Remote

open Os.Shell
open Linger.App.Serve

/-- What a host's `serve` told a command: its answer (`Serve.Remote.heard`), and the last lines the
transport wrote to its standard error (`Command.Talk.errors`), a line each. -/
structure Asked where
  /-- What the host's `serve` answered. -/
  heard : Serve.Remote.Heard
  /-- The last lines the transport wrote to its standard error. -/
  errors : List String
  /-- Of a host whose `serve` gave no answer in time, whose transport linger ended: the method of
  the call whose answers it awaited, and whether it wrote any of that call, or of a call its
  command made before it (`Serve.remote.overdue`). -/
  overdue : Option (String × Bool) := none
  /-- Of a host whose transport linger ended, whether it took the host's link as lost, the host's
  `serve` having written nothing for as long as `Serve.remote.deadMs` says while linger awaited its
  answer, rather than as one that gave no answer in time (`Serve.remote.deadSays`). -/
  dead : Bool := false

/-- **What a command finds and says of a host it gave up on**, whose transport linger ended, of
what the host told it and its name, `host`: of a host whose `serve` gave no answer in time to a
call of a method, of which linger wrote some or none, what `Serve.remote.overdue` finds, saying
what its transport wrote and so (`Serve.remote.overdueSays`), and of one whose link linger took as
lost (`Asked.dead`) the same finding, saying what its transport wrote, that the host wrote nothing
for that long, and whether it can tell what was done there (`Serve.remote.deadSays`); none of a
host linger did not give up on. -/
def Asked.gaveUp (asked : Asked) (host : String) : Option (Api.Found × List String) :=
  asked.overdue.map fun (method, written) =>
    let found := Linger.App.Serve.remote.overdue method written
    (found,
      if asked.dead then Linger.App.Serve.remote.deadSays host (found == .untold) asked.errors
      else Linger.App.Serve.remote.overdueSays host (found == .untold) asked.errors)

/-- The lines of what a transport wrote to its standard error, as clean text, empty ones left out.
-/
def errorLines (text : String) : List String :=
  ((text.splitOn "\n").map Linger.Target.Remote.scrub).filter fun line => !line.trimAscii.isEmpty

/-- A conversation with a host's `serve`: its transport's talk (`Command.Talk`), and the line linger
is reading of what the host writes, with the lines a read ended that linger has not yet taken, in
order, so that each read carries over to the next what it leaves of a line, at most `hostLineCap`
bytes of it (`Linger.App.Serve.remote`'s `hostFeed`). -/
private structure Talk where
  /-- The transport's talk. -/
  command : Command.Talk
  /-- The line being read, and the lines read and not yet taken. -/
  lines : IO.Ref (Linger.App.Serve.remote.H × List HostLine)

/-- The lines that tell why `cmd`, a transport's program, could not start, as the operating system
words it (`failure`). -/
private def unstarted (cmd : String) (failure : SpawnFailure) : List String :=
  errorLines s!"could not execute '{cmd}': {failure.why}"

/-- Start the host's `serve` through `transport`, sharing this process's terminal when `terminal`
lets it: the conversation, or the lines that tell why its transport could not start, none for a
transport of no words. -/
private def start (transport : Linger.Target.Remote.Transport) (terminal : Bool) :
    IO (Except (List String) Talk) := do
  match Linger.Target.Remote.argv transport with
  | cmd :: args =>
    match ← Command.talk cmd args.toArray (isolated := !terminal) with
    | .ok command =>
      return .ok { command, lines := ← IO.mkRef (Linger.App.Serve.remote.hostStart, []) }
    | .error failure =>
      return .error (unstarted cmd failure)
  | [] =>
    return .error []

/-- How long a host's `serve` may take to end once its input ended or its attach was let go before
its transport is stopped: the hang bound, past which it is taken as hung, since a loaded host slows
its end and never changes it. -/
def endMs : Nat := Os.hangMs

/-- How long a transport that shares this process's terminal has to end after SIGTERM, once linger
gave up on its host, before SIGKILL (`Command.Talk.endBy`). -/
def endGraceMs : Nat := 1000

/-- Write `text` to the host's `serve`, waiting while its transport takes nothing until its input
is closed (`Command.Talk.writeBy`): whether all of it was written. -/
private def Talk.say (t : Talk) (text : String) : IO Bool := do
  return (← t.command.writeBy text.toUTF8 none) matches .whole

/-- End the host's input (`Command.Talk.hangUp`). -/
private def Talk.hangUp (t : Talk) : IO Unit := t.command.hangUp

/-- End the host's input and wait for its transport to end, for `endMs` at most, after which it is
stopped: its exit status (`Command.Talk.finishBy`). -/
private def Talk.finish (t : Talk) : IO UInt32 := do
  t.command.finishBy ((← monotonicMs) + endMs)

/-- End the transport now (`Command.Talk.stop`). -/
private def Talk.stop (t : Talk) : IO Unit := t.command.stop

/-- The last lines the transport wrote to its standard error, once it ended it or `endMs` passed
(`Command.Talk.errorsBy`). -/
private def Talk.errors (t : Talk) : IO String := do
  t.command.errorsBy ((← monotonicMs) + endMs)

/-- What a read of the next line a host's `serve` writes came to, waiting until a deadline
(`Talk.lineBy`). -/
private inductive Came where
  /-- The line. -/
  | line (line : HostLine)
  /-- The end of the host's output, after which no line comes. -/
  | ended
  /-- No line, before the read gave up (`Talk.lineWith`). -/
  | late

/-- The next line the host's `serve` writes, as it comes, read up to `hostLineCap` by
`Linger.App.Serve.remote`'s `hostFeed`, as `one_request` states it reads a host's lines
(`Received.linesAt`): its bytes, its newline aside, or that it was longer, its bytes dropped as
they came; none once its output ends, the bytes after its last newline ending no line, as
`Received.lines` reads `serve`'s own input. The reader is taken out of its cell while it reads, so
that the bytes it holds have no other owner and each read extends them in place, when no other
thread shares the cell: Lean's runtime marks what a shared cell holds as shared, and extends no
shared bytes in place, so a task that reads the lines reads them from a cell of its own
(`relayDown`), where only its first read copies the line it took over, which stays shared. A read
takes the next bytes as `read` gives them (`Command.Talk.readBy`): `late` once it gave none, the
bytes of a line read so far kept for the next read. -/
private def Talk.lineWith (t : Talk) (read : IO Command.Got) : IO Came := do
  repeat
    let (reader, ready) ←
      t.lines.modifyGet fun held => (held, (Linger.App.Serve.remote.hostStart, []))
    match ready with
    | line :: rest =>
      t.lines.set (reader, rest)
      return .line line
    | [] =>
      match ← read with
      | .bytes chunk =>
        let (reader, ended) := Linger.App.Serve.remote.hostFeed reader chunk
        t.lines.set (reader, ended.toList)
      | .ended =>
        return .ended
      | .late =>
        t.lines.set (reader, [])
        return .late
  return .ended

/-- The next line the host's `serve` writes, as `Talk.lineWith` reads it, waiting for it until
`deadline`, when given (`Command.Talk.readBy`): `late` once it passed first. -/
private def Talk.lineBy (t : Talk) (deadline : Option Nat) : IO Came :=
  t.lineWith (t.command.readBy deadline)

/-- Whether the host's `serve` has written bytes linger has yet to read, or ended its output, as a
poll of its output that waits for nothing finds them, whatever the time; as `End.nextBy` takes a
poll that fails, or an output already closed, it has. -/
private def Talk.written (t : Talk) : IO Bool := do
  let ready ←
    try
      t.command.output.use fun fd => do
          let revents ← poll #[fd] #[POLLIN] 0
          return (revents[0]?.getD 0) != 0
    catch _ =>
      pure (some true)
  return ready != some false

/-- The next bytes the host's `serve` writes, as `Command.Talk.readBy` reads them, until `due`, when
given, and while the host writes something at least every `quiet` milliseconds, when given, from
`heard`, when it last did, which each read that takes bytes sets: `late` once `due` passed, or once
the host wrote nothing for `quiet` and has written nothing linger has yet to read
(`Talk.written`), so that what the host wrote while linger was not reading, as when linger was
stopped or descheduled past that time, keeps the link. -/
private def Talk.readHeard (t : Talk) (heard : IO.Ref Nat) (quiet due : Option Nat) :
    IO Command.Got := do
  let silent := quiet.map ((← heard.get) + ·)
  let got ←
    match ← t.command.readBy (silent.toList ++ due.toList).min? with
    | .late =>
      let now ← monotonicMs
      if due.any (· ≤ now) then
        pure .late
      else if ← t.written then
        t.command.readBy none
      else
        pure .late
    | got =>
      pure got
  if got matches .bytes _ then
    heard.set (← monotonicMs)
  return got

/-- The next line the host's `serve` writes, as `Talk.lineBy` reads it with no deadline: none once
its output ends. -/
private def Talk.line (t : Talk) : IO (Option HostLine) := do
  match ← t.lineBy none with
  | .line line =>
    return some line
  | _ =>
    return none

/-- A line a host's `serve` wrote, read as any JSON text, as ExactJSON reads it within
`Listing.depth` (`Value.reader`), as `serve` reads each line of its own input; a line that is no
JSON text, or longer than `hostLineCap`, is no message (`HostLine.read`, as
`Received.readAt hostLineCap` reads it). -/
private def readLine (line : HostLine) : Option ExactJSON.Value :=
  (HostLine.read (ExactJSON.Value.reader Linger.Display.Listing.depth).run line).toOption

/-- What linger keeps of the messages a host's `serve` writes until its output ends, after `kept`,
what it kept of those before (`Serve.Remote.keep`): the first response to the handshake and the
first to the call, each line read as JSON (`readLine`), which is all linger reads of them
(`Remote.heard_firsts`); and whether its output ended, which it waits for until `deadline`, when
given. -/
private def readAll (talk : Talk) (kept : List ExactJSON.Value) (deadline : Option Nat := none) :
    IO (List ExactJSON.Value × Bool) := do
  let mut kept := kept
  repeat
    match ← talk.lineBy deadline with
    | .ended =>
      break
    | .late =>
      return (kept, false)
    | .line line =>
      if let some message := readLine line then
        kept := Serve.Remote.keep kept message
  return (kept, true)

/-- **What linger keeps of what a host's `serve` writes on `command`'s output until it ends**: the
first response to the handshake and the first to the call (`Serve.Remote.firsts`), each line read
as JSON up to `hostLineCap` (`readLine`), all that linger reads of what a host wrote
(`Remote.heard_firsts`). -/
def kept (command : Command.Talk) : IO (List ExactJSON.Value) := do
  return (← readAll { command, lines := ← IO.mkRef (Linger.App.Serve.remote.hostStart, []) } []).1

/-- The response a host's `serve` writes next to the request with the number `n`, as JSON-RPC 2.0
writes one (`ExactJSON.RPC.response?`, `Serve.Remote.answers`), every other line before it skipped;
none once its output ends first, and an error once `deadline` passed first. A request gets one
response, so the first is its answer, as `Remote.answerOf` reads it. -/
private def answerTo (talk : Talk) (n : Int) (deadline : Option Nat) :
    IO (Except Unit (Option ExactJSON.Value)) := do
  repeat
    match ← talk.lineBy deadline with
    | .ended =>
      return .ok none
    | .late =>
      return .error ()
    | .line line =>
      if let some message := readLine line then
        if Serve.Remote.answers n message then
          return .ok (some message)
  return .ok none

/-- End the conversation: end the host's input, read what it still writes, keeping what linger
reads of it after `before`, the messages it wrote first (`readAll`), until its output ends or
`endMs` passed, when the transport is stopped, wait for its transport to end, and read what it told
linger. -/
private def finish (talk : Talk) (before : List ExactJSON.Value) : IO Asked := do
  talk.hangUp
  let (kept, ended) ← readAll talk (Serve.Remote.firsts before) (some ((← monotonicMs) + endMs))
  unless ended do
    talk.stop
  let status ← talk.finish
  return { heard := Linger.App.Serve.remote.heard kept status,
           errors := errorLines (← talk.errors) }

/-- Give up on a host whose `serve` gave no answer in time to a call of `method`, of which linger
wrote some (`written`) or none: end its transport (`Command.Talk.endBy`), and tell what the
transport wrote on standard error and that the host gave no answer in time (`Asked.overdue`). -/
private def overdue (talk : Talk) (method : String) (written : Bool) : IO Asked := do
  talk.command.endBy endGraceMs
  return { heard := .silent, errors := errorLines (← talk.errors),
           overdue := some (method, written) }

/-- What linger found as it awaited a host's answer of its call (`awaitAnswer`). -/
private inductive Awaited where
  /-- The answer came, or the host's output ended first: what linger kept of what it wrote. -/
  | answered (kept : List ExactJSON.Value)
  /-- The deadline of the answer passed first. -/
  | overdue
  /-- The host wrote nothing for as long as linger waits for it to write, and nothing it wrote was
  left to read once that passed. -/
  | silent

/-- Read what the host's `serve` writes, keeping of it what `readAll` keeps after `kept`, until it
answered the call, request 2, or its output ends, while the host writes something at least every
`silence` milliseconds, when given (`Talk.readHeard`), doing `pending` each time the host writes
that it still works on its requests (`Serve.Remote.pends`): what it kept; `overdue` once `due`, when
given, passed first; and `silent` once the host wrote nothing for that long and nothing it wrote is
left to read. -/
private def awaitAnswer (talk : Talk) (kept : List ExactJSON.Value) (due silence : Option Nat)
    (pending : IO Unit) : IO Awaited := do
  let mut kept := kept
  let heard ← IO.mkRef (← monotonicMs)
  while !kept.any (Serve.Remote.answers 2) do
    match ← talk.lineWith (talk.readHeard heard silence due) with
    | .ended =>
      return .answered kept
    | .late =>
      let now ← monotonicMs
      return if due.any (· ≤ now) then .overdue else .silent
    | .line line =>
      if let some message := readLine line then
        if Serve.Remote.pends message then
          pending
        kept := Serve.Remote.keep kept message
  return .answered kept

/-- **Shake hands with a host's `serve`** for the client `client`, before a call of `method`: write
the handshake and read the host's answer of it, waiting as long as `answerMs` says of `initialize`:
the welcome of a linger this one speaks with (`Serve.Remote.shook`); or, nothing written past the
handshake, what the host told linger, its transport ended. -/
private def greet (talk : Talk) (client method : String) (answerMs : String → Option Nat) :
    IO (Except Asked ExactJSON.Value) := do
  let welcomed := (answerMs "initialize").map ((← monotonicMs) + ·)
  if
      (← talk.command.writeBy (Linger.App.Serve.remote.handshake client).toUTF8 welcomed) matches
        .late _ then
    return .error (← overdue talk method false)
  match ← answerTo talk 1 welcomed with
  | .ok (some hello) =>
    if Serve.Remote.shook [hello] then
      return .ok hello
    return .error (← finish talk [hello])
  | .ok none =>
    return .error (← finish talk [])
  | .error () =>
    return .error (← overdue talk method false)

/-- **Ask a host's `serve`** of a call of the client `client`: shake hands with it (`greet`), write
the call, end its input, read what it writes until it ends, and read what it told linger
(`Serve.Remote.heard`). It waits for each answer as long as `answerMs` says of its method, from when
it begins to write it (`Serve.remote.answerMs`), and for the host to take the call as long as for
the handshake's; once one is overdue, it ends the transport and tells so (`overdue`). While it
awaits the call's, it waits for the host to write something as long as `deadMs` says of its method
(`Serve.remote.deadMs`), from when the host last did; once that passed and the host has written
nothing linger has yet to read, it takes the link as lost, ends the transport and tells so
(`Asked.dead`). It does `pending` each time the host writes that it still works on its requests.
Once the answer came, the transport has `endMs` to end before it is stopped. -/
def ask (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client method : String)
    (params : ExactJSON.Value) (answerMs deadMs : String → Option Nat)
    (pending : IO Unit := pure ()) : IO Asked := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return { heard := .silent, errors }
  try
    let hello ←
      match ← greet talk client method answerMs with
      | .ok hello =>
        pure hello
      | .error asked =>
        return asked
    let begun ← monotonicMs
    let call := (Linger.App.Serve.remote.request 2 method params).toUTF8
    let wrote ← talk.command.writeBy call ((answerMs "initialize").map (begun + ·))
    let written := 0 < wrote.count call.size
    if wrote matches .late _ then
      return ← overdue talk method written
    talk.hangUp
    match
      ← awaitAnswer talk [hello] ((answerMs method).map (begun + ·)) (deadMs method) pending with
    | .answered kept =>
      finish talk kept
    | .overdue =>
      overdue talk method written
    | .silent =>
      return { ← overdue talk method written with dead := true }
  catch err =>
    talk.stop
    throw err

/-- **Send standard input to a host's session as it comes**, for the client `client`: after the
handshake, each read of `read` until it ends as one `session/send` of the session `name`, request
2, each answered before the next is written, so that the session's program gets them in order;
what the host answered the last, or the first that was not `done`. It waits for the handshake's
answer and for each send's as long as `answerMs` says of `initialize` and of `session/send`, from
when it begins to write them; once one is overdue, it ends the transport and tells so (`overdue`),
of whether it wrote any of a send. -/
def stream (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client name : String)
    (read : IO (Option ByteArray)) (answerMs : String → Option Nat) : IO Asked := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return { heard := .silent, errors }
  try
    let hello ←
      match ← greet talk client "session/send" answerMs with
      | .ok hello =>
        pure hello
      | .error asked =>
        return asked
    let mut last : List ExactJSON.Value := [hello]
    let mut sent := false
    -- whether any of a send reached the transport, after which the host may have taken it
    let mut written := false
    repeat
      let chunk ← read
      if chunk.isNone && sent then
        break
      -- an input that ends at once is sent as no bytes, which the host answers as `send -` would
      let bytes := chunk.getD ByteArray.empty
      if bytes.isEmpty && chunk.isSome then
        continue
      sent := true
      let sending ← monotonicMs
      let due := (answerMs "session/send").map (sending + ·)
      let line :=
        (Linger.App.Serve.remote.request 2 "session/send"
            (Sending.json { data := Base64.encode bytes.toList, name })).toUTF8
      let wrote ← talk.command.writeBy line due
      written := written || 0 < wrote.count line.size
      if wrote matches .late _ then
        return ← overdue talk "session/send" written
      let answered ←
        match ← answerTo talk 2 due with
        | .ok (some answered) =>
          pure answered
        | .ok none =>
          return ← finish talk [hello]
        | .error () =>
          return ← overdue talk "session/send" written
      last := [hello, answered]
      unless Linger.App.Serve.remote.heard last 0 matches .answered .done _ do
        break
      if chunk.isNone then
        break
    finish talk last
  catch err =>
    talk.stop
    throw err

/-- A remote attach's bridge: the ends of the connection the attach client converses on and of the
line it types on, and how to wait for the bridge to end once the client has let both go, with what
the host answered of how the attach ended: its request's answer, where that refused the attach, or
how its stream closed, and nothing where neither ended the attach, as when the host let the attach
in and then was lost, answered out of turn or sent an update of a table that serve-table 2 does not
admit, since the answer that let the attach in says nothing of its end (`relayDown`). -/
structure Bridge where
  /-- The attach client's end of the connection, nonblocking. -/
  fd : UInt32
  /-- The attach client's end of the line it types on, nonblocking, as a line of its session's
  keyboard is (`Client.openLine`): the bridge reads it only as the host takes what it read. -/
  line : UInt32
  /-- Wait for the bridge to end, once the client has closed its ends: what the host answered, and
  how many bytes typed on the line the bridge did not write the host, those its relay counts
  (`Linger.App.Serve.relay`'s `unsent`) and those the line still held, which the relay never
  read. -/
  join : IO (Asked × Nat)

/-- The controls that the step of `serve`'s attach or table to a host's session forwards to the host
(`Effect.forward`), as the attach's or the table's bridge takes them, and how the host's answers
reach the step. -/
structure Asks where
  /-- A descriptor that can be read once the step forwarded a control `each` has yet to give. -/
  woken : UInt32
  /-- Give the function each control that waits, the oldest first: the request that awaits the
  host's answers, none for a notification, and what it hands the session, which waits until the
  function returns. -/
  each : (Option Id → List Handed → IO Unit) → IO Unit
  /-- Hand the step the host's answer of one of the messages of the control with this id
  (`Event.replied`). -/
  replied : Id → Except ExactJSON.RPC.Error ExactJSON.Value → IO Unit

/-- What a bridge tells its client when the host answered other than it asked: a response to no
request it awaits, or a line that is no JSON. -/
def astray : String := "linger serve on the host answered out of turn"

/-- What a bridge tells its client when the host's output ended before the attach did, as when its
transport ended. -/
def lost : String := "connection to the host lost"

/-- A request that a bridge wrote its host for a control of `serve`'s, whose answer it awaits. -/
private structure Asked.Control where
  /-- The number of the request, its id. -/
  number : Nat
  /-- The id of the control. -/
  asker : Id

/-- Write `messages` to the client's connection, `ours`, whole; a client that let its connection go
takes nothing. -/
private def tell (ours : UInt32) (messages : List Linger.Session.Wire.Msg) : IO Unit := do
  try
    writeAll ours (ByteArray.mk (messages.flatMap Linger.Session.wire.encode).toArray)
  catch _ =>
    pure ()

/-- Relay what the host's `serve` writes for the attach `id` to the client's connection, over
`ours`, as frames, those `down` gives of each line (`Serve.Remote.relay`,
`Serve.remote.tableRelay`), until the host's output ends; a stream that ends without ending the
attach tells the client its connection was lost (`lost`). It keeps in `final` what the host answered
of how the attach ended: what the line whose frames ended the attach holds of the host's answer, its
request's response or the `closed` of its updates, `updates`. It keeps nothing where that line holds
neither, as an update of a table that serve-table 2 does not admit and that carries no `closed`,
where the host answered out of turn and where its output ended first, since the response that let
the attach in says nothing of how it ended: the attach then answers as its client's end does, and a
client told so is refused, as one that lost its session here. Once the host let the
attach in, as its answer says, it writes one byte on `letIn`, which `relayUp` awaits, and it writes
no more there once the attach is over or the host's output ended, so that a relay that holds what
was typed for a host that will never let its attach in waits no longer. Each line is
read as JSON-RPC 2.0 writes a message, a response or a notification (`ExactJSON.RPC.response?`,
`ExactJSON.RPC.notification?`), and any other line is a fault of the host's. For an attach or a
table of `serve`, whose controls the step forwards to the host (`asks`), a response is the answer of
the control's request whose id it carries, wherever that stands among those the bridge awaits
(`awaited`), since a host answers its requests in any order, and goes to the step (`Asks.replied`);
a response to any other request but the attach's, a line that is no JSON, and a line that is neither
a response nor a notification, such as a request, which carries an id, a malformed message, even one
that names an awaited id, or a JSON array, end the bridge alike, telling the client the host
answered out of turn (`astray`), as a lost connection ends it, rather than leave a control waiting
on a host that broke the protocol, and nothing more the host writes is taken, so that no answer is
ever taken for a control it is not of: the client's attach ends, and every control the step awaits
is answered that the host gave no answer (`Link.settle`). A notification, of whatever method, is
never out of turn: what it relays is `down`'s. Without the step's controls, a line that is no JSON
or neither a response nor a notification is skipped, and relays nothing (`Remote.Relays`). -/
private def relayDown (talk : Talk) (ours letIn : UInt32) (id : Id) (updates : String)
    (down : ExactJSON.Value → IO (List Linger.Session.Wire.Msg))
    (final : IO.Ref (Option (Except ExactJSON.RPC.Error ExactJSON.Value))) (asks : Option Asks)
    (awaited : IO.Ref (List Asked.Control)) : IO Unit := do
  -- this task alone reads the host's lines from here on, from a cell made on its own thread: the
  -- cell the bridge's tasks share marks what it holds as shared, which each read would copy whole;
  -- the line taken over from it stays shared, so the first read copies it, once
  let talk :=
    { talk with lines := ← IO.mkRef (← talk.lines.swap (Linger.App.Serve.remote.hostStart, [])) }
  let mut ended := false
  -- whether the host answered other than the bridge asked, after which nothing it writes is taken
  let mut strayed := false
  -- no let-in comes any more: the attach is over, or the host's output ended
  let over : IO Unit := discard <| (shutWrite letIn).toBaseIO
  repeat
    let some line ← talk.line | break
    if strayed then
      continue
    -- a line that is no message of JSON-RPC's: no JSON, or JSON that is neither a response nor a
    -- notification
    let read :=
      (readLine line).bind fun message =>
        if
            (ExactJSON.RPC.response? message).isSome ||
              (ExactJSON.RPC.notification? message).isSome then
          some message
        else none
    let some message := read |
      if asks.isSome then
        strayed := true
        unless ended do
          tell ours [.err astray.toUTF8.toList]
          ended := true
          over
      continue
    let response := ExactJSON.RPC.response? message
    if let some asks := asks then
      if let some (answering, answer) := response then
        if answering != id then
          let taken ←
            awaited.modifyGet fun waiting =>
                let (answered, rest) := waiting.partition (answering == .integer ·.number)
                (answered.head?, rest)
          match taken with
          | some { asker, .. } =>
            asks.replied asker answer
          | none =>
            strayed := true
            unless ended do
              tell ours [.err astray.toUTF8.toList]
              ended := true
              over
          continue
    -- what the line holds of the host's answer of the attach: its request's response, or the
    -- `closed` of its updates
    let answer : Option (Except ExactJSON.RPC.Error ExactJSON.Value) :=
      match response with
      | some (answering, answer) => if answering == id then some answer else none
      | none =>
        (ExactJSON.RPC.notification? message).bind fun (method, params) =>
          if method == updates then (member? "closed" params).map Except.ok else none
    let frames ← down message
    if !frames.isEmpty && !ended then
      tell ours frames
      if frames.any Linger.Session.Wire.Msg.ends then
        -- the answer kept is the one the line that ended the attach holds, and none where it holds
        -- none, as an update of a table that serve-table 2 does not admit
        final.set answer
        ended := true
        over
    -- an answer that refuses the attach ended it
    if !ended && response.any (·.1 == id) then
      discard <| (writeAll letIn (ByteArray.mk #[1])).toBaseIO
  over
  unless ended do
    tell ours [.err lost.toUTF8.toList]

/-- Relay to the host's `serve`, as the attach `id`'s conversation, what the attach client sends on
its connection, `ours`, the lines `up` writes of each message (`Serve.Remote.up`,
`Serve.Remote.noted`), and what it types on its line, `keys`, as linger's relay says
(`Linger.App.Serve.relay`, of which `remote_typed_told` states what becomes of every byte typed),
whose state is `held`. It reads the line, at most `Wire.inputChunk` bytes a read, only while the
relay reads it, and tells the relay each read (`typed`); it writes the host the read the relay gives
next, as `session/input`, a notification (`Serve.Remote.forwarded`), and tells the relay that the
read went whole (`wrote`), or, once a line it writes does not go whole (`Talk.say`), that the
transport takes nothing more (`stopped`); and it tells the relay that the host let the attach in
(`admitted`), as a byte on `entry` says (`relayDown`), and that the client let the line go (`left`),
which a line it does not read tells by hanging up. Each line is written whole before anything more
is read, so that while the host takes nothing the relay holds the one read it has and reads no more
of the client's line, whose client then holds back its terminal (`Attach.room`). A host's `serve`
refuses what names an attach it has yet to answer, so nothing follows the attach's request until the
host let the attach in. In each round the line is read before the let-in is heard, so that what was
typed before it goes, in order, before the latest size of the client's terminal, without which its
session offers it no line that a resume has (`Offer.next`): a key pressed before anything showed
keeps that line from the prompt.

It goes on until the client let both its connection and its line go and the relay holds nothing
typed, and no longer than the transport takes what it writes or than a let-in can come, as `entry`
ends with no byte once none can; then it lets the attach go (`Serve.Remote.leave`), ends the host's
input, and tells the relay that it stopped, so that what it still held is counted in what it will
never write (`unsent`), which the bridge's `join` gives with what the line still holds; and it ends
the line for its client (`Os.Shell.shutWrite`), which so hears at once that the line takes no more,
as one whose session's holder closed its keyboard does, and counts what it holds as not taken rather
than give a line nobody reads its whole leaving. For an attach or a table of `serve`, each control
the step forwards (`asks`) is written once the host let the attach in, in the order it did, all of
them before the attach is let go, each thing it hands the session as a request, whose id is awaited
(`awaited`) before it is written, or, of a control that awaits no answer, as a notification
(`Serve.Remote.forwarded`). -/
private def relayUp (talk : Talk) (ours keys entry : UInt32) (id : Id)
    (up : Linger.Session.Wire.Msg → List String) (asks : Option Asks)
    (awaited : IO.Ref (List Asked.Control)) (held : IO.Ref Linger.App.Serve.relay.S) : IO Unit := do
  let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  let next ← IO.mkRef 3
  -- whether the transport took every line whole so far: once it did not, it takes nothing more
  let taking ← IO.mkRef true
  let say (line : String) : IO Bool := do
    let whole ← talk.say line
    unless whole do
      taking.set false
    return whole
  let feed (event : Relay.Event) : IO Unit := held.modify (Linger.App.Serve.relay.step · event)
  let forward (asker : Option Id) (handed : List Handed) : IO Unit := do
    for handed in handed do
      let number ← next.modifyGet fun n => (n, n + 1)
      if let some asker := asker then
        awaited.modify (· ++ [{ number, asker }])
      discard <| say (Linger.App.Serve.remote.forwarded id asker.isSome number handed)
  -- write the host each read that goes next, the oldest first, until none does
  let pump : IO Unit := do
    repeat
      let some bytes := Linger.App.Serve.relay.next (← held.get) | break
      let whole ← say (Linger.App.Serve.remote.forwarded id false (← next.get) (.type bytes))
      feed (if whole then .wrote else .stopped)
  try
    -- the size of the client's terminal that waits for the host to let the attach in, the latest
    let mut size : Option String := none
    -- whether the host let the attach in
    let mut entered := false
    -- whether the client still holds its connection, and its line
    let mut conversing := true
    let mut typing := true
    while
      (conversing || typing || Linger.App.Serve.relay.holds (← held.get) != 0) && (← taking.get) do
      let reads := Linger.App.Serve.relay.reads (← held.get)
      let line := if typing then keys else closedFd
      let typed := if reads then POLLIN else 0
      let awaits := if entered then (asks.map (·.woken)).getD closedFd else entry
      let revs ←
        poll #[if conversing then ours else closedFd, awaits, line] #[POLLIN, POLLIN, typed] (-1)
      -- the line first: what was typed before the host let the attach in goes before its size
      if typing && revs[2]! != 0 then
        -- a line the relay does not read tells only that its client let it go
        let bytes ←
          if reads then
            try
              read keys (USize.ofNat Linger.Session.Wire.inputChunk)
            catch _ =>
              pure none
          else
            pure none
        match bytes with
        | none =>
          typing := false
          feed .left
        | some bytes =>
          unless bytes.isEmpty do
            feed (.typed bytes.toList)
            pump
      if revs[1]! != 0 then
        if entered then
          if let some asks := asks then
            asks.each forward
        else
          -- a byte once the host let the attach in, and the end with none once it never will
          let came ←
            try
              read entry 1
            catch _ =>
              pure none
          if (came.getD .empty).isEmpty then
            break
          entered := true
          feed .admitted
          pump
          for line in size.toList do
            discard <| say line
          size := none
          if let some asks := asks then
            asks.each forward
      if revs[0]! != 0 then
        let bytes ←
          try
            read ours 65536
          catch _ =>
            pure none
        let (decoder, messages) := Linger.Session.wire.feed dec (bytes.getD .empty).toList
        dec := decoder
        -- a client that says what is no message of the wire's is let go, whatever it types
        if Linger.Session.wire.failed dec then
          break
        conversing := bytes.isSome
        for message in messages do
          let lines := up message
          -- the first line of an attach is its request, which waits for nothing
          let now := if entered then lines.length else if message matches .attach .. then 1 else 0
          for line in lines.take now do
            discard <| say line
          -- of the sizes that wait, the latest
          size := (lines.drop now).head? <|> size
    -- what the step forwarded before the client left goes before its leaving
    if entered then
      if let some asks := asks then
        asks.each forward
    discard <| say (Linger.App.Serve.remote.leave id (← next.get))
    talk.hangUp
  finally
    -- the relay ended: what it still holds will never be written, and nothing reads the line any
    -- more, which its client hears as the end of its line
    feed .stopped
    discard <| (shutWrite keys).toBaseIO

/-- Bridge a client to a host's `serve` as the attach `id`, request 2, for the client `client`: once
the host's `serve` has shaken hands, write it `opening`, then the ends of a connection on which the
client converses as with a daemon, whose frames `down` gives of what the host writes and whose
messages `up` writes to the host, and of a line on which the client types as on its session's
keyboard (`relayDown`, `relayUp`), the attach's updates being `updates`, with the controls `serve`'s
step forwards there (`asks`); or, when the host did not shake hands, what it told linger, nothing
written past the handshake. It throws, the transport stopped and every end of the connection and of
the line closed, when no thread can start for a relay (`Os.Shell.dedicated`): once the transport is
stopped and the client's ends closed, the relay down, which then ends, is joined. -/
private def bridgeWith (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client method : String) (opening : List String) (updates : String)
    (down : ExactJSON.Value → IO (List Linger.Session.Wire.Msg))
    (up : Linger.Session.Wire.Msg → List String) (asks : Option Asks)
    (answerMs : String → Option Nat) : IO (Except Asked Bridge) := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return .error { heard := .silent, errors }
  try
    let hello ←
      match ← greet talk client method answerMs with
      | .ok hello =>
        pure hello
      | .error asked =>
        return .error asked
    for line in opening do
      discard <| talk.say line
    -- the ends of the pairs of sockets made so far, which a failure to make them all closes
    let ends ← IO.mkRef ([] : List UInt32)
    let pair : IO (UInt32 × UInt32) := do
      let (one, other) ← socketPair
      ends.modify ([one, other] ++ ·)
      return (one, other)
    let (ours, theirs, keys, line, entry, letIn) ←
      try
        let (ours, theirs) ← pair
        let (keys, line) ← pair
        let (entry, letIn) ← pair
        -- the client's loop owns each wait on its connection and on its line
        setNonblock theirs
        setNonblock line
        pure (ours, theirs, keys, line, entry, letIn)
      catch err =>
        for fd in ← ends.get do
          close fd
        throw err
    let closes : IO Unit := do
      for fd in [ours, keys, entry, letIn] do
        close fd
    let leaves : IO Unit := do
      close theirs
      close line
    let id : Id := .integer 2
    let final ← IO.mkRef (none : Option (Except ExactJSON.RPC.Error ExactJSON.Value))
    let awaited ← IO.mkRef ([] : List Asked.Control)
    -- what the relay to the host holds of what its client types
    let held ← IO.mkRef Linger.App.Serve.relay.start
    let down ←
      try
        Os.Shell.dedicated "the relay from the host"
            (relayDown talk ours letIn id updates down final asks awaited)
      catch err =>
        closes
        leaves
        throw err
    let up ←
      try
        Os.Shell.dedicated "the relay to the host"
            (relayUp talk ours keys entry id up asks awaited held)
      catch err =>
        talk.stop
        leaves
        discard <| IO.wait down
        closes
        throw err
    let join : IO (Asked × Nat) := do
      -- the client let its ends go, which ends the relay up once it holds nothing typed, unless a
      -- write of its waits on a transport that takes nothing or the host has yet to let the attach
      -- in: once `endMs` passed, the transport is stopped, which ends that write within a slice
      -- (`Command.Talk.writeBy`) and the host's output, after which no let-in comes
      let letGo := (← monotonicMs) + endMs
      while !(← IO.hasFinished up) do
        unless ← nap letGo 20 do
          talk.stop
          break
      discard <| IO.wait up
      -- what the relay will never write the host, and what the line still holds, which the relay
      -- never read: its client let the line go, so a look that waits for nothing finds all of it
      let mut unsent := Linger.App.Serve.relay.unsent (← held.get)
      repeat
        let revs ← poll #[keys] #[POLLIN] 0
        if revs[0]! &&& POLLIN == 0 then
          break
        let some bytes := (← (read keys 65536).toBaseIO).toOption.join | break
        if bytes.isEmpty then
          break
        unsent := unsent + bytes.size
      -- the attach is let go and the host's input ended: its `serve` ends, unless it hangs
      let deadline := (← monotonicMs) + endMs
      while !(← IO.hasFinished down) do
        unless ← nap deadline 20 do
          talk.stop
          break
      discard <| IO.wait down
      closes
      let status ← talk.finish
      let answered :=
        match ← final.get with
        | some answer => [hello, ExactJSON.RPC.response id answer]
        | none => [hello]
      return ({ heard := Linger.App.Serve.remote.heard answered status,
                errors := errorLines (← talk.errors) },
          unsent)
    return .ok { fd := theirs, line, join }
  catch err =>
    talk.stop
    throw err

/-- **Bridge an attach client to a host's `session/attach`** of the session `name`, for the client
`client`, starting it with `command` when none holds the name, with the client as its starter:
once the host's `serve` has shaken hands, the client's end of a connection on which the client
converses as with a daemon, its first message the attach in its mode and size, which the bridge
calls `session/attach` with, and the host's stream relayed to it as frames (`Serve.Remote.relay`),
and of the line it types on, each read of which the bridge writes the host as `session/input`, with
the controls `serve`'s step forwards there (`asks`); or, when the host did not shake hands, what it
told linger. -/
def bridge (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client name : String)
    (command : List String) (asks : Option Asks) (answerMs : String → Option Nat) :
    IO (Except Asked Bridge) :=
  bridgeWith transport terminal client "session/attach" [] "session/output"
    (fun message => pure (Linger.App.Serve.remote.relay (.integer 2) message))
    (Linger.App.Serve.remote.up (.integer 2) name command) asks answerMs

/-- **Bridge a table to a host's `session/table`** of the session `name`, for the client `client`,
read-only on request: once the host's `serve` has shaken hands, it asks for the table
(`Serve.Remote.tabling`), and gives the ends of a connection and of a line on which the table
converses and types as an attach does, its size relayed as the table's `session/resize`
(`Serve.Remote.noted`) and what it types as its `session/input` (`Serve.Remote.forwarded`), while
each update of the host's table is applied to the grid its subscriber holds, the look of that grid
and of what passed as the update carries it, which `looks` takes, before what ends the attach, as
the update's `closed` says, is relayed (`Serve.remote.tableRelay`), with the controls `serve`'s step
forwards there (`asks`); or, when the host did not shake hands, what it told linger. -/
def tableBridge (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client name : String) (readOnly : Bool) (looks : Serve.Table.Look → IO Unit)
    (asks : Option Asks) (answerMs : String → Option Nat) : IO (Except Asked Bridge) := do
  let held ← IO.mkRef (none : Option Serve.Table.Grid)
  bridgeWith transport terminal client "session/table"
      [Linger.App.Serve.remote.tabling name readOnly] "session/table/changed"
      (fun message => do
        let (look, frames) := Linger.App.Serve.remote.tableRelay (.integer 2) (← held.get) message
        if let some look := look then
          held.set (some look.grid)
          looks look
        return frames)
      (Linger.App.Serve.remote.noted (.integer 2)) asks answerMs

end Linger.App.Remote
