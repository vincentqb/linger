module

public import Linger.App.CoreSpec
public import Linger.Target.CoreSpec
import Linger.App.CoreCode.Serve
import Linger.Target.CoreCode.Remote
public import Linger.Session.CoreCode.Wire -- shake: keep (the compiler unfolds `wire.D` publicly)
public import Os.WorldCode.Command
import Linger.App.CoreCode.RemoteClient

public section

/-! # Linger.App.Remote — a host's `serve`, through its transport

Every command on a remote session runs `linger serve` on the host through the host's transport
(`Remote.argv`), and nothing else, and talks to it as any client of `serve` does: it writes the
handshake and its call, one JSON-RPC message a line, on the transport's standard input, and reads
what the host's `serve` writes, a line at a time as it comes, on its standard output (`ask`,
`stream`): each line up to `hostLineCap` bytes, a longer one no message, and of the messages it
keeps the first response to the handshake and the first to its call (`Serve.Remote.firsts`), all it
reads of them. No word of the request reaches a shell. The transport shares this process's terminal
when the caller lets it, as ssh asking for a password needs, and otherwise leads a process group of
its own.

A remote attach is a bridge (`bridge`): once the host's `serve` has shaken hands, it hands the
attach client one end of a connected pair of sockets, on which the client converses as it does
with a daemon, relays the host's `session/attach` stream to it as the frames of the bytes it
carries (`Serve.Remote.relay`), and what the client sends as the attach's conversation, its keys,
its terminal's size and its leaving (`Serve.Remote.up`, `Serve.Remote.leave`). A remote table is
a bridge to the host's `session/table` (`tableBridge`): its updates are frames, which it applies
to the grid the table's subscriber holds and hands on as looks, with what passed as each frame
carries it, and the table converses on it as
an attach does, its keys and its size relayed as the table's (`Serve.Remote.noted`). A bridge of
`serve`'s hands its step a host's answers of keys as no confirmation when the host's welcome names
a build whose `serve` answers keys `done` whatever its session's daemon dropped
(`Serve.Remote.taken`), and a command keeps the host's welcome (`Asked.wrote`), so that a send's
answer of a host whose `send` answers so is no confirmation either (`Serve.Remote.sendUncounted`).
-/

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
  /-- Whether the host's `serve` answered `initialize` with a welcome this linger does not read
  (`Serve.Remote.unwelcomed`), as another build of linger does. -/
  unwelcomed : Bool := false
  /-- The build of the host's `serve`, one before `Serve.Remote.fencedBuild`, on which linger
  refused a writable attach or table of `serve`'s (`Serve.Remote.refusing`). -/
  stale : Option Nat := none
  /-- The messages linger kept of the host's `serve`, the first response to the handshake and the
  first to its call (`Serve.Remote.firsts`), among them its welcome, which names its build
  (`Serve.Remote.sendUncounted`). -/
  wrote : List ExactJSON.Value := []

/-- The lines of what a transport wrote to its standard error, as clean text, empty ones left out. -/
private def errorLines (text : String) : List String :=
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

/-- Write `text` to the host's `serve`: whether all of it was written (`Command.Talk.say`). -/
private def Talk.say (t : Talk) (text : String) : IO Bool := t.command.say text

/-- End the host's input (`Command.Talk.hangUp`). -/
private def Talk.hangUp (t : Talk) : IO Unit := t.command.hangUp

/-- End the host's input and wait for its transport to end: its exit status
(`Command.Talk.finish`). -/
private def Talk.finish (t : Talk) : IO UInt32 := t.command.finish

/-- End the transport now (`Command.Talk.stop`). -/
private def Talk.stop (t : Talk) : IO Unit := t.command.stop

/-- The last lines the transport wrote to its standard error (`Command.Talk.errors`). -/
private def Talk.errors (t : Talk) : IO String := t.command.errors

/-- The next line the host's `serve` writes, as it comes, read up to `hostLineCap` by
`Linger.App.Serve.remote`'s `hostFeed`, as `one_request` states it reads a host's lines
(`Received.linesAt`): its bytes, its newline aside, or that it was longer, its bytes dropped as
they came; none once its output ends, the bytes after its last newline ending no line, as
`Received.lines` reads `serve`'s own input. The reader is taken out of its cell while it reads, so
that the bytes it holds have no other owner and each read extends them in place, when no other
thread shares the cell: Lean's runtime marks what a shared cell holds as shared, and extends no
shared bytes in place, so a task that reads the lines reads them from a cell of its own
(`relayDown`), where only its first read copies the line it took over, which stays shared. -/
private def Talk.line (t : Talk) : IO (Option HostLine) := do
  repeat
    let (reader, ready) ←
      t.lines.modifyGet fun held => (held, (Linger.App.Serve.remote.hostStart, []))
    match ready with
    | line :: rest =>
      t.lines.set (reader, rest)
      return some line
    | [] =>
      let some chunk ← t.command.read | return none
      let (reader, ended) := Linger.App.Serve.remote.hostFeed reader chunk
      t.lines.set (reader, ended.toList)
  return none

/-- A line a host's `serve` wrote, read as any JSON text, as ExactJSON reads it within
`Listing.depth` (`Value.read`), as `serve` reads each line of its own input; a line that is no JSON
text, or longer than `hostLineCap`, is no message (`HostLine.read`, as
`Received.readAt hostLineCap` reads it). -/
private def readLine (line : HostLine) : Option ExactJSON.Value :=
  (HostLine.read (ExactJSON.Value.read Linger.Display.Listing.depth) line).toOption

/-- What linger keeps of the messages a host's `serve` writes until its output ends, after `kept`,
what it kept of those before (`Serve.Remote.keep`): the first response to the handshake and the
first to the call, each line read as JSON (`readLine`), which is all linger reads of them
(`Remote.heard_firsts`). -/
private def readAll (talk : Talk) (kept : List ExactJSON.Value) : IO (List ExactJSON.Value) := do
  let mut kept := kept
  repeat
    match ← talk.line with
    | none =>
      break
    | some line =>
      if let some message := readLine line then
        kept := Serve.Remote.keep kept message
  return kept

/-- **What linger keeps of what a host's `serve` writes on `command`'s output until it ends**: the
first response to the handshake and the first to the call (`Serve.Remote.firsts`), each line read
as JSON up to `hostLineCap` (`readLine`), all that linger reads of what a host wrote
(`Remote.heard_firsts`, `Remote.unwelcomed_firsts`). -/
def kept (command : Command.Talk) : IO (List ExactJSON.Value) := do
  readAll { command, lines := ← IO.mkRef (Linger.App.Serve.remote.hostStart, []) } []

/-- The response a host's `serve` writes next to the request with the number `n`, as JSON-RPC 2.0
writes one (`response?`, `Serve.Remote.answers`), every other line before it skipped; none once its
output ends first. A request gets one response, so the first is its answer, as `Remote.answerOf`
reads it. -/
private def answerTo (talk : Talk) (n : Int) : IO (Option ExactJSON.Value) := do
  repeat
    match ← talk.line with
    | none =>
      return none
    | some line =>
      if let some message := readLine line then
        if Serve.Remote.answers n message then
          return some message
  return none

/-- End the conversation: end the host's input, read what it still writes, keeping what linger
reads of it after `before`, the messages it wrote first (`readAll`), wait for its transport to end,
and read what it told linger. -/
private def finish (talk : Talk) (before : List ExactJSON.Value) : IO Asked := do
  talk.hangUp
  let kept ← readAll talk (Serve.Remote.firsts before)
  let status ← talk.finish
  return { heard := Linger.App.Serve.remote.heard kept status, errors := errorLines (← talk.errors),
           unwelcomed := Serve.Remote.unwelcomed kept, wrote := kept }

/-- **Ask a host's `serve`** of a call of the client `client`: write the handshake and the call
(`Serve.Remote.lines`), end its input, read what it writes until it ends, and read what it told
linger (`Serve.Remote.heard`). -/
def ask (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client method : String)
    (params : ExactJSON.Value) : IO Asked := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return { heard := .silent, errors }
  try
    discard <| talk.say (Linger.App.Serve.remote.lines client method params)
    finish talk []
  catch err =>
    talk.stop
    throw err

/-- **Send standard input to a host's session as it comes**, for the client `client`: after the
handshake, each read of `read` until it ends as one `session/send` of the session `name`, request
2, each answered before the next is written, so that the session's program gets them in order;
what the host answered the last, or the first that was not `done`. -/
def stream (transport : Linger.Target.Remote.Transport) (terminal : Bool) (client name : String)
    (read : IO (Option ByteArray)) : IO Asked := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return { heard := .silent, errors }
  try
    discard <| talk.say (Linger.App.Serve.remote.handshake client)
    let some hello ← answerTo talk 1 | finish talk []
    unless Serve.Remote.shook [hello] do
      return ← finish talk [hello]
    let mut last : List ExactJSON.Value := [hello]
    let mut sent := false
    repeat
      let chunk ← read
      if chunk.isNone && sent then
        break
      -- an input that ends at once is sent as no bytes, which the host answers as `send -` would
      let bytes := chunk.getD ByteArray.empty
      if bytes.isEmpty && chunk.isSome then
        continue
      sent := true
      discard <|
          talk.say
            (Linger.App.Serve.remote.request 2 "session/send"
              (Sending.json { data := Base64.encode bytes.toList, name }))
      let some answered ← answerTo talk 2 | return ← finish talk [hello]
      last := [hello, answered]
      unless Linger.App.Serve.remote.heard last 0 matches .answered .done _ do
        break
      if chunk.isNone then
        break
    let asked ← finish talk []
    if asked.heard matches .refused then
      return asked
    return { asked with
        heard := Linger.App.Serve.remote.heard last 0, wrote := last }
  catch err =>
    talk.stop
    throw err

/-- A remote attach's bridge: the end of the connection the attach client converses on, and how
to wait for the bridge to end once the client has let it go, with what the host answered of the
attach: its request's answer, or how its stream closed. -/
structure Bridge where
  /-- The attach client's end of the connection. -/
  fd : UInt32
  /-- Wait for the bridge to end, once the client has closed its end. -/
  join : IO Asked

/-- How long a host's `serve` may take to end once its attach is let go before its transport is
stopped: the hang bound, past which it is taken as hung, since a loaded host slows its end and
never changes it. -/
def endMs : Nat := Os.hangMs

/-- How a bridge of `serve`'s attach or table to a host's session, whose controls the step forwards
to the host (`Effect.forward`), speaks for the step: whether each message the step forwarded on it
is a request, whose answer its control awaits, or a notification, which awaits none, in the order
the step forwarded them (`kinds`), and how it hands the step the host's answer of the oldest
request it awaits (`replied`, `Event.replied`). -/
structure Asks where
  /-- Whether each message the step forwarded and the bridge has not yet written is a request, in
  order. -/
  kinds : IO.Ref (List Bool)
  /-- Hand the step the host's answer of the oldest request the bridge awaits. -/
  replied : Except ExactJSON.RPC.Error ExactJSON.Value → IO Unit

/-- What a bridge tells its client when the host answered other than it asked: a response to no
request it awaits, or a line that is no JSON. -/
def astray : String := "linger serve on the host answered out of turn"

/-- Write `messages` to the client's connection, `ours`, whole, one writer at a time (`lock`), so that
no two writes interleave their frames; a client that let its connection go takes nothing. -/
private def tell (lock : Std.Mutex Unit) (ours : UInt32) (messages : List Linger.Session.Wire.Msg) :
    IO Unit :=
  lock.atomically do
    try
      writeAll ours (ByteArray.mk (messages.flatMap Linger.Session.wire.encode).toArray)
    catch _ =>
      pure ()

/-- Relay what the host's `serve` writes for the attach `id` to the client's connection, over
`ours`, as frames, those `down` gives of each line (`Serve.Remote.relay`,
`Serve.remote.tableRelay`), keeping in `final` the host's answer of the attach, its request's
response and then the `closed` of its updates, `updates`, until the host's output ends; a stream
that ends without ending the attach tells the client its connection was lost. Each line is read as
JSON-RPC 2.0 writes a message, a response or a notification (`response?`, `notification?`), and
any other line is a fault of the host's. For an attach or a table of `serve`, whose controls the
step forwards to the host (`asks`), a response is the host's answer of a control's request only
when its id is the oldest request's the bridge awaits (`awaited`), which it hands the step as
`hear` takes it of whether the request carries keys (`Asks.replied`, `Serve.Remote.taken`); a
response to any other request but the attach's, a line that is no JSON, and a line that is neither
a response nor a notification, such as a request, which carries an id, a malformed message, even
one that names an awaited id, or a JSON array, end the bridge alike, telling the client the host
answered out of turn (`astray`), as a lost connection ends it, rather than leave a control waiting
on a host that broke the protocol, and nothing more the host writes is taken, so that no answer is
ever taken for a control it is not of: the client's attach ends, and every control the step awaits
is answered that the host gave no answer (`Link.settle`). A notification, of whatever method, is
never out of turn: what it relays is `down`'s. Without the step's controls, a line that is no JSON
or neither a response nor a notification is skipped, and relays nothing (`Remote.Relays`). -/
private def relayDown (talk : Talk) (lock : Std.Mutex Unit) (ours : UInt32) (id : Id)
    (updates : String) (down : ExactJSON.Value → IO (List Linger.Session.Wire.Msg))
    (final : IO.Ref (Option (Except ExactJSON.RPC.Error ExactJSON.Value))) (asks : Option Asks)
    (awaited : IO.Ref (List (Nat × Bool)))
    (hear :
      Bool →
        Except ExactJSON.RPC.Error ExactJSON.Value → Except ExactJSON.RPC.Error ExactJSON.Value) :
    IO Unit := do
  -- this task alone reads the host's lines from here on, from a cell made on its own thread: the
  -- cell the bridge's tasks share marks what it holds as shared, which each read would copy whole;
  -- the line taken over from it stays shared, so the first read copies it, once
  let talk :=
    { talk with lines := ← IO.mkRef (← talk.lines.swap (Linger.App.Serve.remote.hostStart, [])) }
  let mut ended := false
  -- whether the host answered other than the bridge asked, after which nothing it writes is taken
  let mut strayed := false
  repeat
    let some line ← talk.line | break
    if strayed then
      continue
    -- a line that is no message of JSON-RPC's: no JSON, or JSON that is neither a response nor a
    -- notification
    let read :=
      (readLine line).bind fun message =>
        if (response? message).isSome || (notification? message).isSome then some message else none
    let some message := read |
      if asks.isSome then
        strayed := true
        unless ended do
          tell lock ours [.err astray.toUTF8.toList]
          ended := true
      continue
    let response := response? message
    if let some asks := asks then
      if let some (answering, answer) := response then
        if answering != id then
          -- the answer of the oldest request the bridge awaits, or one out of turn
          let taken ←
            awaited.modifyGet fun waiting =>
                match waiting, answering with
                | (next, keys) :: rest, .integer n =>
                  if n = (next : Int) then (some (hear keys answer), rest) else (none, waiting)
                | _, _ => (none, waiting)
          match taken with
          | some answer =>
            asks.replied answer
          | none =>
            strayed := true
            unless ended do
              tell lock ours [.err astray.toUTF8.toList]
              ended := true
          continue
    if let some (answering, answer) := response then
      if answering == id then
        final.set (some answer)
    if let some (method, params) := notification? message then
      if method == updates then
        if let some closed := member? "closed" params then
          final.set (some (.ok closed))
    let frames ← down message
    if !frames.isEmpty && !ended then
      tell lock ours frames
      if frames.any Linger.Session.Wire.Msg.ends then
        ended := true
  unless ended do
    tell lock ours [.err "connection to the host lost".toUTF8.toList]

/-- Relay what the attach client sends on `ours` to the host's `serve` as the attach `id`'s
conversation, the lines `up` writes of each message, the id of the next request first
(`Serve.Remote.up`, `Serve.Remote.noted`), until the client lets its connection go, then let the
attach go (`Serve.Remote.leave`) and end the host's input. An `info` request, which a client sends
to be woken, as `serve` wakes an attach it closed, is answered at once, with no fields. For an
attach or a table of `serve`, whose controls the step forwards (`asks`), each key, size and key
events (`Serve.Remote.isControl`) is written as the step forwarded it, a request or a notification
(`Serve.Remote.forwarded`), taking the oldest kind the step gave, each request's id awaited
(`awaited`) before it is written, with whether it carries keys (`Serve.Remote.carriesKeys`). -/
private def relayUp (talk : Talk) (lock : Std.Mutex Unit) (ours : UInt32) (id : Id)
    (up : Nat → Linger.Session.Wire.Msg → List String) (asks : Option Asks)
    (awaited : IO.Ref (List (Nat × Bool))) : IO Unit := do
  let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  let mut next := 3
  repeat
    let _ ← poll #[ours] #[POLLIN] (-1)
    let some bytes ←
      (try
          read ours 65536
        catch _ =>
          pure none) | break
    if bytes.isEmpty then
      continue
    let (decoder, messages) := Linger.Session.wire.feed dec bytes.toList
    dec := decoder
    if Linger.Session.wire.failed dec then
      break
    for message in messages do
      if message == .info then
        tell lock ours [.infoReply [], .done]
      match asks.filter fun _ => Linger.App.Serve.Remote.isControl message with
      | some asks =>
        -- what the step forwarded: a request, whose answer its control awaits, or a notification
        let request ←
          asks.kinds.modifyGet fun
              | kind :: rest => (kind, rest)
              | [] => (false, [])
        if let some line := Linger.App.Serve.remote.forwarded id request next message then
          if request then
            awaited.modify (· ++ [(next, Linger.App.Serve.Remote.carriesKeys message)])
          discard <| talk.say line
          next := next + 1
      | none =>
        for line in up next message do
          discard <| talk.say line
          next := next + 1
  discard <| talk.say (Linger.App.Serve.remote.leave id next)
  talk.hangUp

/-- Bridge a client to a host's `serve`, the host `host`, as the attach `id`, request 2, for the
client `client`: once the host's `serve` has shaken hands, write it `opening`, then the end of a
connection on which the client converses as with a daemon, whose frames `down` gives of what the
host writes and whose messages `up` writes to the host as one of `Serve.Remote.fencedBuild` or
later or as an older one, as its welcome names its build (`Serve.Remote.fenced`) (`relayDown`,
`relayUp`), the attach's updates being `updates`, speaking for `serve`'s step as `asks` says, each
answer of the host's to a request of keys taken as no confirmation when its welcome names a build
whose `serve` answers keys `done` whatever its session's daemon dropped (`Serve.Remote.taken`,
`Serve.Remote.keysUncounted`); or, when the host did not shake hands, what it told linger, and
when `serve` asks for a writable attach or table (`readOnly` false) on a host whose `serve`
answers a control `done` once it wrote it, what it told linger and that host's build, nothing
written past the handshake (`Serve.Remote.refusing`). -/
private def bridgeWith (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client host : String) (opening : List String) (updates : String)
    (down : ExactJSON.Value → IO (List Linger.Session.Wire.Msg))
    (up : Bool → Nat → Linger.Session.Wire.Msg → List String) (readOnly : Bool)
    (asks : Option Asks) : IO (Except Asked Bridge) := do
  let talk ←
    match ← start transport terminal with
    | .ok talk =>
      pure talk
    | .error errors =>
      return .error { heard := .silent, errors }
  try
    discard <| talk.say (Linger.App.Serve.remote.handshake client)
    let some hello ← answerTo talk 1 | return .error (← finish talk [])
    unless Serve.Remote.shook [hello] do
      return .error (← finish talk [hello])
    -- `serve` relays a control's `done` as its own, which a host before the fence gives once it
    -- wrote the control (`one_request`)
    if asks.isSome then
      if let some build := Linger.App.Serve.remote.refusing readOnly [hello] then
        return .error { (← finish talk [hello]) with stale := some build }
    for line in opening do
      discard <| talk.say line
    let (ours, theirs) ← socketPair
    let id : Id := .integer 2
    let final ← IO.mkRef (none : Option (Except ExactJSON.RPC.Error ExactJSON.Value))
    let lock ← Std.Mutex.new ()
    -- the ids of the forwarded requests whose answers the bridge awaits, the oldest first, each
    -- with whether it carries keys
    let awaited ← IO.mkRef ([] : List (Nat × Bool))
    -- a host before `Serve.Remote.keyCountBuild` answers keys `done` whatever its daemon dropped
    let hear (keys : Bool) :=
      Serve.Remote.taken host (Linger.App.Serve.remote.keysUncounted keys [hello])
    let down ←
      IO.asTask (relayDown talk lock ours id updates down final asks awaited hear) .dedicated
    let up ←
      IO.asTask (relayUp talk lock ours id (up (Serve.Remote.fenced [hello])) asks awaited)
          .dedicated
    let join : IO Asked := do
      discard <| IO.wait up
      -- the attach is let go and the host's input ended: its `serve` ends, unless it hangs
      let deadline := (← monotonicMs) + endMs
      while !(← IO.hasFinished down) do
        unless ← nap deadline 20 do
          talk.stop
          break
      discard <| IO.wait down
      close ours
      let status ← talk.finish
      let answered :=
        match ← final.get with
        | some answer => [hello, ExactJSON.RPC.response id answer]
        | none => [hello]
      return { heard := Linger.App.Serve.remote.heard answered status,
               errors := errorLines (← talk.errors), wrote := answered }
    return .ok { fd := theirs, join }
  catch err =>
    talk.stop
    throw err

/-- **Bridge an attach client to a host's `session/attach`** of the session `name` of `host`, for
the client `client`, starting it with `command` when none holds the name, with the client as its
starter:
once the host's `serve` has shaken hands, the client's end of a connection on which the client
converses as with a daemon, its first message the attach in its mode and size, which the bridge
calls `session/attach` with, and the host's stream relayed to it as frames (`Serve.Remote.relay`),
speaking for `serve`'s step as `asks` says; or, when the host did not shake hands or `serve` opens
no attach, writable unless `readOnly`, on it (`Serve.Remote.refusing`), what it told linger. -/
def bridge (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client host name : String) (readOnly : Bool) (command : List String) (asks : Option Asks) :
    IO (Except Asked Bridge) :=
  bridgeWith transport terminal client host [] "session/output"
    (fun message => pure (Linger.App.Serve.remote.relay (.integer 2) message))
    (Linger.App.Serve.remote.up (.integer 2) name command) readOnly asks

/-- **Bridge a table to a host's `session/table`** of the session `name` of `host`, for the client
`client`, read-only on request: once the host's `serve` has shaken hands, it asks for the table
(`Serve.Remote.tabling`), and gives the end of a connection on which the table converses as an
attach does with a daemon, its keys and its size relayed as the table's `session/input` and
`session/resize` (`Serve.Remote.noted`), while each update of the host's table is applied to the
grid its subscriber holds, the look of that grid and of what passed as the update carries it, which
`looks` takes, before what ends the attach, as the update's `closed` says, is relayed
(`Serve.remote.tableRelay`), speaking for `serve`'s step as `asks` says;
or, when the host did not shake hands or `serve` opens no table, writable unless `readOnly`, on it
(`Serve.Remote.refusing`), what it told linger. -/
def tableBridge (transport : Linger.Target.Remote.Transport) (terminal : Bool)
    (client host name : String) (readOnly : Bool) (looks : Serve.Table.Look → IO Unit)
    (asks : Option Asks) : IO (Except Asked Bridge) := do
  let held ← IO.mkRef (none : Option Serve.Table.Grid)
  bridgeWith transport terminal client host [Linger.App.Serve.remote.tabling name readOnly]
      "session/table/changed"
      (fun message => do
        let (look, frames) := Linger.App.Serve.remote.tableRelay (.integer 2) (← held.get) message
        if let some look := look then
          held.set (some look.grid)
          looks look
        return frames)
      (Linger.App.Serve.remote.noted (.integer 2)) readOnly asks

end Linger.App.Remote
