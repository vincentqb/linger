module

public import Linger.App.WorldCode.Api
public import Linger.App.CoreCode.Serve -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.App.CoreCode.Json
public import Linger.App.CoreCode.Peer -- shake: keep (the compiler unfolds `peer.State` publicly)
import Terminal.CoreCode.Vt
import Terminal.CoreCode.Mediation
public import Std.Sync.Mutex
import Linger.App.CoreCode.Screener
import Linger.App.CoreCode.Cli
import Linger.Session.CoreCode.Offer
import Os.CoreCode.Write

public section

/-! # Linger.App.Serve.Shell — `linger serve`, the executor of a connection

`serve` reads standard input a line at a time (`Serve.Lines`), steps the connection's state with
each message (`Serve.step`) and performs what the step performs, each request on a thread of its
own, through `Api.perform` in the command line's namespace, the same path a command line takes. A
request's standard input is its `data` (`Api.Env.input`), never this process's, and what it says
goes into its result's `said`, the last `saidCap` lines of it (`Log.push`), never to a standard
stream. One writer thread writes every message, one line each, in the order the state machine
and the requests queued them, and, each time nothing else waits, the update whose turn is first,
first come, first served, the subscriber's or a watch's (`Machine.turns`, `Turn.event`). While a
subscription is open a sampler lists the sessions `sampleMs` after its last listing ended and hands
the step their records, which replace the latest it holds (`Event.sampled`), so a subscriber that
reads slowly holds back nothing but the writer, and gets the latest records when it reads; nor
does a watch whose session prints without end hold back another's update past its turn. It reads a
line only while the tickets and the listings its lines wait on (`awaiting`) and the messages and
relays waiting are fewer than `maxInFlight` together, so that each line it hears has room, as in a
run with room (`Roomy`): past them `serve` reads no more input until one has answered or been
written. It waits only for input, its requests, its writer, its clock, which ticks each time the
connection wrote nothing for `Patience.noticeMs` and then writes, while a line it read has yet to
be answered, that it still works on its requests (`ticker`, `pending_noticed`), and, while a
subscription is open, its sampler's deadline: once standard input ends (`Event.ended`), it ends its
watches and writes the response of every line it read, each once its requests answer, and the end
of every watch, then exits, finding `done`; only a failed or closed output ends it first, finding
`refused`, or one that takes nothing for `Client.replySilenceMs` once input ended or its writer
hung up (`emitBy`), and a client that reads slowly is never cut while its input is open. An input
that cannot be read ends as one that ended does, and `serve` then finds `refused`, saying why.

A watch, an attach or a table a line opens is followed as the watch the step opened is
(`Machine.watching`), the one its call opens (`Call.watch?`), never by its method's name. A watch of
a session's terminal, `session/screen` or `session/history`, attaches to the session read-only on a
thread of its own, as `attach --read-only` does once its daemon has said it speaks this version's
protocol (`Api.watch`), with no size of its own, so that the daemon restarts it at each size the
session's terminal takes, and keeps a mirror of the terminal with linger's own emulator, fed what
the daemon sends the watcher: each repaint, at the size the daemon says it shows, up to its closing
`Render.syncEnd`, then the output as it comes, with the history emptied as it goes, the lines that
leave the top kept for a history's log. Output is the event: after a read that brought some, the
watcher asks the daemon for its `info` on the same connection, whose answer comes after that output,
and once it comes, outside a repaint, hands the step the screen the mirror renders there and the
lines that left since (`Event.watched`). The writer sends each watch's update in its turn when
nothing else waits (`Event.flush`). A watch ends with its session, its connection or its
subscription: a descriptor each of its waits on its daemon polls wakes it when the step closes it,
and when standard input ends, so that it ends whatever its daemon does (`leaving`), and so do an
attach and a table.

An attach, `session/attach`, attaches to the session, writable unless asked to be read-only, on a
thread of its own, through `Api.perform`, as `attach` does, a saved session resumed, on a terminal
that is its subscriber (`Api.Tty`); the saved screen an attach shows, an ended session's or a
read-only attach's of a saved one, is the stream's first read, its repaint (`showOn`). It hands the
step each read of the daemon's connection, which decodes it as the attach client does and keeps
what the client would write for the writer to send (`Event.read`), and reads no further while
`attachHold` bytes wait, so that a subscriber that does not read holds back the daemon, which never
cuts the connection: past its own cap it drops the output it has not written and repaints the
session as it then stands, as it does for any client that falls behind. The keys and the size the
subscriber sends, the step relays (`Effect.relay`), followed by an `info` whose answer,
which the daemon sends once it stepped them, confirms them, or, when the daemon tells more of the
connection's keys dropped than at the answer before, answers those of keys that it dropped them
(`Link.heard`), and the attach's relayer
writes what the steps relay on its connection, in the order they relayed it (`relayer`); the attach
lets its connection go once its relayer wrote what waits for it. A remote session's attach or table
converses over a bridge to its host's `serve` (`Remote.bridge`, `Remote.tableBridge`), and the step
forwards its controls to the host (`Effect.forward`), written on the bridge as requests, or as
notifications for a notification, as a relay is written; the bridge hands the step a response of
the host's as its answer (`Event.replied`) only when its id is the oldest request's the bridge
awaits, and any other response, or a line that is no JSON, ends the bridge, every control it awaits
answered that its host gave no answer (`noAnswer`), so that no answer is taken for a control it is
not of. Input ends once every control that awaits its daemon's confirmation or its host's answer is
answered, or `Client.replySilenceMs` after input ended, when each still awaiting is answered that
none came (`Link.settle`).

A table, `session/table`, attaches to the session as an attach does, over a connection whose
output it reads and lets go and whose endings it reads as an attach client does, and on which the
step relays its keys and its size; its looks are a watch's, of a mirror over a connection of its
own, which attaches in the table's mode once the session's daemon let the table in, so that no watch
of the table's sees the session before the table does, and again where the session's size changed,
each the grid the mirror renders, drawn anew only in the rows the mirror holds otherwise than at the
last look, from the rows that look kept (`Table.look`), which is the grid `Table.render` draws
whole (`Table.look_exact`), with what passed since the last look, the history's edit and the
clipboard writes the mirror's mediator heard (`lookAt`), and whose frames the writer sends when it
is free. A remote session's table is its host's `session/table`, whose looks the bridge hands on
(`Remote.tableBridge`).

`serve-table` is serve-table 2's peer (`table`): it runs a connection's machine of its own, as
`serve` does, and speaks to the pane on standard input and output through the peer's state machine
(`Linger.App.Serve.peer`), which opens the session's table on the machine and writes each of its
updates as a frame.

Each thread `serve` starts, its writer, a request's, the sampler, a relayer, a mirror and the
silence timer, starts once one can (`Os.Shell.dedicated`), and one that cannot is told, never an
abort: a connection whose writer cannot start ends at once, which its command finds as linger's
own failure (`cli.noThread`); a request for which none can start finds that, saying why, as an
attach or a table whose relayer or mirror cannot start does; a sampler that cannot start is said
on standard error and tried again at a later answer; and when the silence timer cannot start, the
controls that await answers are answered at once that none came. -/

namespace Linger.App.Serve.Shell

open Os.Shell

/-- How many lines of what a request says its result keeps, the last ones. -/
def saidCap : Nat := 32

/-- How long after a subscription's listing ends the next one starts: the chooser's cadence. -/
def sampleMs : Nat := 1000

/-- What decides, with the tickets and the listings the lines wait on, whether there is room for
another line (`Shared.free`): the messages waiting to be written, in order, the messages the steps
relayed to an attach or a table, or forwarded on its bridge, which wait for its relayer
(`relayer`), and whether writing failed. It changes only as one of its transitions below gives it,
and only through `reroom`, which wakes every thread that waits on the connection. -/
private structure Room where
  /-- The messages waiting to be written, in order. -/
  outbox : List ExactJSON.Value := []
  /-- The messages the steps relayed to an attach or a table, or forwarded on its bridge, by the
  connection they go on, in the order the steps gave them, which its relayer writes
  (`relayer`). -/
  relays : List (UInt32 × List Linger.Session.Wire.Msg) := []
  /-- Whether writing failed. -/
  broken : Bool := false

/-- The room once a step queued the messages `sent` to be written and the relays `relayed`, each
after what waits. -/
private def Room.queue (r : Room) (sent : List ExactJSON.Value)
    (relayed : List (UInt32 × List Linger.Session.Wire.Msg)) : Room :=
  { r with
    outbox := r.outbox ++ sent, relays := r.relays ++ relayed }

/-- The room once the writer took the first message waiting, to write it. -/
private def Room.written (r : Room) : Room := { r with outbox := r.outbox.drop 1 }

/-- The messages of the first relay waiting for the connection `fd`. -/
private def Room.next (r : Room) (fd : UInt32) : Option (List Linger.Session.Wire.Msg) :=
  match r.relays.span (·.1 != fd) with
  | (_, (_, messages) :: _) => some messages
  | _ => none

/-- The room once the relayer of the connection `fd` took the first relay waiting for it
(`Room.next`), to write it. -/
private def Room.relayed (r : Room) (fd : UInt32) : Room :=
  match r.relays.span (·.1 != fd) with
  | (before, _ :: after) => { r with relays := before ++ after }
  | _ => r

/-- The room once a write on the connection `fd` failed: what waits for it is dropped. -/
private def Room.lost (r : Room) (fd : UInt32) : Room :=
  { r with relays := r.relays.filter (·.1 != fd) }

/-- The room once writing failed. -/
private def Room.failed (r : Room) : Room := { r with broken := true }

/-- A wake of a loop that polls: a pair of sockets, `woken`, which the loop polls, and `waking`,
which any thread writes a byte to without waiting, and whether the pair is open, which every wake
and the close read under one lock: a thread that wakes the loop once the pair has closed, as one the
loop started may when the loop ends by an error, writes to no descriptor, though the pair's numbers
may be other descriptors' by then. -/
structure Waker where
  /-- The end the loop polls, and reads when it goes on after a wake. -/
  woken : UInt32
  /-- The end a wake writes a byte to, nonblocking. -/
  waking : UInt32
  /-- Whether the pair is open, under the lock every wake and the close take. -/
  opened : Std.Mutex Bool

/-- A waker whose pair is open. -/
def Waker.new : IO Waker := do
  let (woken, waking) ← socketPair
  try
    setNonblock waking
  catch err =>
    Os.Shell.close woken
    Os.Shell.close waking
    throw err
  return { woken, waking, opened := ← Std.Mutex.new true }

/-- Wake the loop, while the pair is open: one attempt to write a byte, since a pair too full to
take one already holds a wake; once the pair has closed, nothing. -/
def Waker.wake (w : Waker) : IO Unit :=
  w.opened.atomically do
    if ← get then
      try
        discard <| write w.waking (ByteArray.mk #[1]) 0
      catch _ =>
        pure ()

/-- Close the pair, once: a wake that comes later writes nothing. -/
def Waker.close (w : Waker) : IO Unit :=
  w.opened.atomically do
    if ← get then
      set false
      Os.Shell.close w.woken
      Os.Shell.close w.waking

/-- What a connection's threads share: its state, what decides whether there is room for another
line (`Room`), whether a sampler runs, and how far its ending stands. -/
private structure Shared where
  /-- The connection's state. -/
  state : State := Linger.App.Serve.impl.init
  /-- What decides whether there is room for another line, which changes only through
  `reroom`. -/
  room : Room := {}
  /-- Whether a sampler runs. -/
  sampling : Bool := false
  /-- Whether the connection is ending: standard input ended and every line it read was answered
  (`Machine.finish`), so its watches end and its writer takes no turn. -/
  ended : Bool := false
  /-- Whether the connection drained once it was ending: it holds no watch, no follow runs and no
  message waits, so its writer stops. -/
  drained : Bool := false
  /-- Whether `Client.replySilenceMs` passed since input ended with controls awaiting answers. -/
  silent : Bool := false
  /-- The connections the watches attach over, by the watch's id, while its follow holds it
  (`holds`): the descriptor, and whether an `info` request on it waits for its answer. -/
  watchers : List (Id × UInt32 × Bool) := []
  /-- The connections the attaches and the tables converse over, by their id, while their follows
  hold them (`holds`), on which the step's relays are written. -/
  attached : List (Id × UInt32) := []
  /-- The attaches and the tables whose subscriber sent keys, or which typed the line a resume
  offered them, by their id, until they close (`converseOn`). -/
  typed : List Id := []
  /-- How many watches, attaches and tables are followed, each counted from the step that opened
  it (`Machine.hear`) to the end of its follow, which tells the step how it ended (`unfollow`). -/
  following : Nat := 0
  /-- How many tables' mirrors look (`tableOn`). -/
  mirrors : Nat := 0
  /-- The watches, the attaches and the tables followed, by their id, each from the step that
  opened it to the step that closed it: the number of its follow, and, for a bridge to a host,
  whether each message the step forwarded on it and the bridge has not yet written is a request
  (`Remote.Asks.kinds`). -/
  followed : List (Id × Nat × IO.Ref (List Bool)) := []
  /-- What wakes each follow, and each table's mirror, once its watch closed, by the number of the
  follow, while it runs (`leaving`). -/
  leaves : List (Nat × Waker) := []
  /-- How many watches, attaches and tables have been followed, the number of the next. -/
  follows : Nat := 0
  /-- Since when, on the monotonic clock, the connection wrote nothing: since it started, since
  its writer last wrote a message or since its clock last ticked (`ticker`). -/
  quiet : Nat := 0

/-- Whether there is room for another line, at the connection's shared state `s`: writing failed,
after which a line is dropped, or the tickets and the listings the state's lines wait on
(`awaiting`) and the messages and relays waiting are fewer than `maxInFlight` together, read under
the lock of the step that hears the line, so that a run hears each line with room (`Roomy`). A
watch's, an attach's or a table's request takes no room while its follow answers it: the state
holds at most `maxWatches` of them. -/
private def Shared.free (s : Shared) : Bool :=
  s.room.broken ||
    awaiting Linger.App.Serve.impl.lines Linger.App.Serve.impl.listings s.state +
        s.room.outbox.length +
        s.room.relays.length <
      maxInFlight

/-- Whether a sampler is to start, at the connection's shared state `s`: none runs, and a
subscription is open whose listing answered, while input has not ended and writing has not failed,
as at the subscription's answer, or at a later answer once a sampler could not start. -/
private def Shared.unsampled (s : Shared) : Bool :=
  !s.sampling && !s.ended && !s.room.broken &&
    (Linger.App.Serve.impl.subscription s.state).any fun id =>
      !(Linger.App.Serve.impl.listings s.state).contains id

/-- Change the connection's room as `change` gives it, and wake every thread that waits on its
condition, `wake`: the one way the room changes, so that a reader that waits for room
(`Shared.free`) hears each change that makes some, as a relayer's that took what waited, which no
other wake need follow, its daemon sending nothing back and no request answering. -/
private def reroom (wake : Std.Condvar) (change : Room → Room) : Std.AtomicT Shared IO Unit := do
  modify fun s => { s with room := change s.room }
  wake.notifyAll

/-- Ask the daemon of the watch under `key` for its `info`, on the watch's connection, unless a
request waits there for its answer already: the answer wakes the watcher, after the output that came
before it. -/
private def askWatcher (key : Id) : Std.AtomicT Shared IO Unit := do
  match (← get).watchers.lookup key with
  | some (fd, false) =>
    modify fun s =>
        { s with
          watchers :=
            s.watchers.map fun (entry : Id × UInt32 × Bool) =>
              if entry.1 = key then (key, fd, true) else entry }
    try
      Linger.Session.Shell.Client.sendMsg fd .info
    catch _ =>
      pure ()
  | _ =>
    pure ()

/-- Wake the follow that holds the watch under `key`, and its table's mirror, to let their
connections go (`leaving`). -/
private def wakeWatch (key : Id) : Std.AtomicT Shared IO Unit := do
  let s ← get
  if let some (number, _) := s.followed.lookup key then
    for (holder, waker) in s.leaves do
      if holder == number then
        waker.wake

/-- Step the connection with `ev`, queue what the step writes, wake what follows each watch the
step closed, and give back what it performs, each with the client it performs it as. What the step
relays or forwards to a host waits for the relayer of the connection its attach or its table
registered (`relayer`), each forwarded message's kind, a request or a notification, told to the
bridge before it is written (`Remote.Asks.kinds`). Each watch, attach or table the step opened is
followed under the next number, and one it closed is followed no more, nor are the connections its
follow registered its own (`Shared.followed`), so that nothing a follow that is ending hands the
step, nor a relay, reaches a later watch, attach or table with the same id (`holds`). -/
private def stepShared (wake : Std.Condvar) (ev : Event) :
    Std.AtomicT Shared IO (List (Asker × Api.Request × List UInt8 × String)) := do
  let shared ← get
  let (state, effects) := Linger.App.Serve.impl.step shared.state ev
  let sent : List ExactJSON.Value := effects.filterMap Effect.line?
  -- a relay goes on the connection its attach or its table registered, after what waits for it,
  -- and so does what the step forwards to a host, on its bridge
  let relayed : List (UInt32 × List Linger.Session.Wire.Msg) :=
    effects.filterMap fun (effect : Effect) =>
      match effect with
      | .relay key _ messages | .forward key _ messages =>
        (shared.attached.lookup key).map fun fd => (fd, messages)
      | _ => none
  for effect in effects do
    if let .forward key asker messages := effect then
      if let some (_, kinds) := shared.followed.lookup key then
        kinds.modify (· ++ messages.map fun _ => asker.isSome)
  let typed : List Id :=
    effects.filterMap fun (effect : Effect) =>
      match effect with
      | .relay key _ messages =>
        if Near.keyed messages && !shared.typed.contains key then some key else none
      | _ => none
  modify fun s =>
      { s with
        state, typed := s.typed ++ typed }
  reroom wake (·.queue sent relayed)
  for (key, _) in shared.state.watches do
    if (Linger.App.Serve.impl.watching state key).isNone then
      wakeWatch key
      modify fun s =>
          { s with
            followed :=
              s.followed.filter fun (entry : Id × Nat × IO.Ref (List Bool)) => entry.1 != key
            watchers := s.watchers.filter fun (entry : Id × UInt32 × Bool) => entry.1 != key
            attached := s.attached.filter fun (entry : Id × UInt32) => entry.1 != key
            typed := s.typed.filter (· != key) }
  for (key, _) in state.watches do
    if (Linger.App.Serve.impl.watching shared.state key).isNone then
      let kinds ← IO.mkRef ([] : List Bool)
      modify fun s =>
          { s with
            followed := s.followed ++ [(key, s.follows, kinds)], follows := s.follows + 1 }
  return effects.filterMap fun (effect : Effect) =>
      match effect with
      | .perform asker _ request bytes client => some (asker, request, bytes, client)
      | _ => none

/-- What a result shows of what a request shows, and of what it found and said, as a call's result
shows them (`foundShows`): a capture's bytes in base64, `data`; a listing's records, `records`,
each a session's record, its keys and text clean text; any other text; how the session ended,
`ending`; and the last lines it said, `said`, and how many before them it dropped. -/
private def shows (shown : Api.Shown) (found : Api.Found) (said : Log String) : Shows :=
  let base : Shows := foundShows found said
  match shown with
  | .nothing => base
  | .bytes bytes => { base with data? := some (Base64.encode bytes.toList) }
  | .rows _ rows => { base with records? := some (Linger.App.Serve.json.records rows) }
  | .text text => { base with text? := some (Serve.clean text) }

/-- The writer: write what waits, in order, each message through `emit`, and, when nothing else
waits, the update whose turn is first (`Machine.turns`), taken at its event (`Turn.event`), until
the connection drained once it was ending (`Machine.finish`) and nothing waits, or writing fails.
Once the connection is ending it takes no turn: each watch's end, which it writes, carries what the
watch's turn would have. -/
private def writer (emit : ExactJSON.Value → IO Unit) (conn : Std.Mutex Shared)
    (wake : Std.Condvar) : IO Unit := do
  let mut writing := true
  while writing do
    let next ←
      conn.atomicallyOnce wake
          (do
            let s ← get
            return !s.room.outbox.isEmpty ||
                !s.ended && !(Linger.App.Serve.impl.turns s.state).isEmpty ||
                s.drained ||
                s.room.broken)
          (do
            let s ← get
            match s.room.outbox with
            | out :: _ =>
              reroom wake (·.written)
              return some out
            | [] =>
              match (Linger.App.Serve.impl.turns s.state).head?.map Turn.event with
              | some ev =>
                if s.ended || s.room.broken then
                  return none
                else
                  let (state, effects) := Linger.App.Serve.impl.step s.state ev
                  modify fun s => { s with state }
                  return effects.findSome? Effect.line?
              | none =>
                return none)
    match next with
    | none =>
      if ← conn.atomically (return (← get).drained || (← get).room.broken) then
        writing := false
    | some out =>
      try
        emit out
        let wrote ← monotonicMs
        conn.atomically (modify fun s => { s with quiet := wrote })
      catch _ =>
        conn.atomically (reroom wake (·.failed))
        writing := false
      wake.notifyAll

/-- The sampler: while a subscription is open and input has not ended, list the sessions
`sampleMs` after the last listing ended, and hand the step their records. -/
private def sampler (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) : IO Unit := do
  let env := { env with say := fun _ => pure () }
  let mut next := (← monotonicMs) + sampleMs
  let mut sampling := true
  while sampling do
    if ← nap next sampleMs then
      continue
    let open? ←
      conn.atomically do
          let s ← get
          if (Linger.App.Serve.impl.subscription s.state).isNone || s.ended || s.room.broken then
            modify fun s => { s with sampling := false }
            return false
          return true
    if !open? then
      sampling := false
      wake.notifyAll
    else
      let reply ← Api.perform env (.list (.every true false))
      if let .rows _ rows := reply.shown then
        discard <| conn.atomically (stepShared wake (.sampled (Linger.App.Serve.json.records rows)))
        wake.notifyAll
      -- the listing tidies the state directory once its rows are handed on
      reply.after
      next := (← monotonicMs) + sampleMs

/-- The repaint a watcher reads, up to its closing `Render.syncEnd`, which no repaint holds inside
(`replay_synchronized`), and what follows it: of `bytes`, those of the repaint, those after it, and
how many bytes of `Render.syncEnd` it has matched, `matched` before them; all of it the repaint's
until it matches all of them. -/
private def splitRepaint (matched : Nat) (bytes : List UInt8) :
    List UInt8 × List UInt8 × Nat := go matched [] bytes
where
  /-- The repaint's bytes so far, last first, and the bytes still to read. -/
  go (matched : Nat) (paint : List UInt8) : List UInt8 → List UInt8 × List UInt8 × Nat
    | [] => (paint.reverse, [], matched)
    | b :: rest =>
      let next :=
        if Terminal.Render.syncEnd[matched]? = some b then matched + 1
        else if b = 0x1B then 1 else 0
      if next = Terminal.Render.syncEnd.length then ((b :: paint).reverse, rest, next)
      else go next (b :: paint) rest

/-- Whether the follow numbered `number` holds the watch under `id`: the step that opened the
watch numbered its follow so, and no step closed it since (`Shared.followed`). -/
private def holds (id : Id) (number : Nat) : Std.AtomicT Shared IO Bool := do
  return ((← get).followed.lookup id).map (fun (entry : Nat × IO.Ref (List Bool)) => entry.1) ==
      some number

/-- Whether the watch under `id` is closed for the follow numbered `number`: the follow holds it no
more (`holds`), or the connection is ending (`Shared.ended`) or writing failed. -/
private def watchClosed (id : Id) (number : Nat) : Std.AtomicT Shared IO Bool := do
  let s ← get
  return !(← holds id number) || s.ended || s.room.broken

/-- Run `act` for the follow numbered `number` of the watch under `id`, or for its table's mirror,
given a descriptor that can be read once the watch closed for that follow (`watchClosed`) and that
nothing reads, which each of its waits on a session's daemon polls beside the connection: a follow
ends as its watch does, whatever its session's daemon does, as one that a signal stopped answers
nobody. The step that closes the watch wakes it (`wakeWatch`), as the connection's ending does
(`Machine.finish`), and one that comes after either is woken at once. -/
private def leaving {α : Type} (conn : Std.Mutex Shared) (id : Id) (number : Nat)
    (act : UInt32 → IO α) : IO α := do
  let waker ← Waker.new
  try
    conn.atomically do
        modify fun s => { s with leaves := s.leaves ++ [(number, waker)] }
        if ← watchClosed id number then
          waker.wake
    act waker.woken
  finally
    conn.atomically
        (modify fun s =>
          { s with
            leaves := s.leaves.filter fun (entry : Nat × Waker) => entry.2.woken != waker.woken })
    waker.close

/-- Wait until the connection `fd` brings something, or the watch it serves closed, which `woken`
tells (`leaving`): whether the connection does, which is read first when both do. -/
private def heardFrom (fd woken : UInt32) : IO Bool := do
  let revents ← poll #[fd, woken] #[POLLIN, POLLIN] (-1)
  return (revents[0]?.getD 0) != 0

/-- Hand the step a watch's look, the screen the mirror renders and the lines that left it, while
the follow numbered `number` holds the watch (`holds`). -/
private def look (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (mirror : Terminal.Vt.Vt) (left : Log Line) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.watched id (Linger.App.Serve.screen.render mirror) left)
  wake.notifyAll

/-- What a follow's mirror keeps of its session's output: a screen's watch keeps none of the rows
that leave the screen, a history's the lines they are, for its looks, and a table's the history, as
a client's terminal does, and the clipboard writes its program asked for, as a mediator hears them
(`Terminal.Mediation.feed`). -/
private inductive Mirror where
  /-- A screen's watch. -/
  | screen
  /-- A history's watch. -/
  | history
  /-- A table. -/
  | table

/-- Follow the session of `watched` over the connection `fd`, whose `info` answer gave `fields`:
attach as the watch does (`Watched.mode`) with no size of its own, as a client that takes the
session's does, so that its daemon restarts it whenever the session's terminal changes size
(`Effect.restart`), mirror each repaint and the output that follows it as `kind` keeps them, laid
out at the size the daemon says the repaint shows (`Wire.Msg.sized`), and, after a read that brought
output, ask for `info` and take a look once its answer comes, which `onLook` hands the step: the
mirror, the lines that left it since the last look, for a history, the clipboard writes its program
asked for since, for a table, and whether the session ended, so that the look is the last, at the
screen the output before the ending left. Once the daemon tells it that it missed output
(`Wire.Msg.missed`), having fallen behind or seen the terminal change size, it takes the repaint
that follows as it takes the first, and a history's watch then keeps the rows the daemon said
entered the history meanwhile (`Screener.resumed`). What the watch found once it is over, and `done`
once it closed for that follow, which `woken` tells (`leaving`): the connection is the watch's while
the follow numbered `number` holds the watch (`holds`), it is registered only then, and one that
holds it no more leaves it closed. -/
private def followOn (conn : Std.Mutex Shared) (id : Id) (number : Nat) (kind : Mirror)
    (onLook : Terminal.Vt.Vt → Log Line → List (Option Terminal.Mediation.Clip) → Bool → IO Unit)
    (watched : Api.Watched) (woken fd : UInt32) (fields : List (String × String)) : IO Api.Found :=
  do
  let some cols := (fields.lookup "cols").bind String.toNat? | return .refused
  let some rows := (fields.lookup "rows").bind String.toNat? | return .refused
  let held ←
    conn.atomically do
        let held ← holds id number
        if held then
          modify fun s => { s with watchers := s.watchers.filter (·.1 != id) ++ [(id, fd, false)] }
        return held
  unless held do
    return .done
  Linger.Session.Shell.Client.sendMsg fd (.attach watched.mode 0 0)
  let mut mirror := Terminal.Vt.Vt.init cols rows
  let mut scan : Terminal.Mediation.Scan := .ground
  let mut told : List (Option Terminal.Mediation.Clip) := []
  let mut matched := 0
  let mut painting := true
  let mut dirty := false
  let mut left : Log Line := {}
  let mut ending : Option Api.Found := none
  let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
  -- a restart's mirror before its repaint and the counts its daemon told, and the repaint so far
  let mut restart : Option (Terminal.Vt.Vt × Nat × Nat) := none
  let mut repaint : Array UInt8 := #[]
  repeat
    unless ← heardFrom fd woken do
      if ← conn.atomically (watchClosed id number) then
        return .done
      continue
    let chunk ←
      try
        read fd 65536
      catch _ =>
        pure none
    let some bytes := chunk |
      do
        -- the daemon closed the connection: once it has said how the session ended, the last
        -- look is the screen the output before the ending left
        if let some found := ending then
          if !painting then
            onLook mirror left told true
          return found
        return .refused
    let (next, messages) := Linger.Session.wire.feed dec bytes.toList
    dec := next
    if Linger.Session.wire.failed dec then
      return .refused
    for message in messages do
      match message with
      | .output payload =>
        let (paint, live) ←
          if painting then
            let (paint, live, m) := splitRepaint matched payload
            matched := m
            if m = Terminal.Render.syncEnd.length then
              painting := false
              dirty := true
            pure (paint, live)
          else
            pure ([], payload)
        -- a history's watch keeps, once a restart's repaint ends, the rows its daemon said entered
        -- the history while the watch fell behind (`Screener.resumed`), before the output after it
        if let some (before, entered, kept) := restart then
          repaint := repaint ++ paint.toArray
          if !painting then
            if kind matches .history then
              left := Linger.App.Serve.screen.resumed before repaint.toList entered kept left
            restart := none
            repaint := #[]
        match kind with
        | .screen =>
          mirror := mirror.observe (paint ++ live)
        | .history =>
          mirror := mirror.observe paint
          let (fed, kept) := feedLeaving mirror live left
          mirror := fed
          left := kept
        | .table =>
          let heard := Terminal.Mediation.feed (mirror.feed paint) scan live
          mirror := heard.vt
          scan := heard.scan
          told := told ++ heard.clips
        if !live.isEmpty then
          dirty := true
      | .missed entered kept =>
        -- the daemon dropped the output this watch fell behind on, or that followed its terminal's
        -- change of size, and repaints its session's terminal as it stands, outside any string its
        -- program writes: the watch looks again once that repaint ends
        painting := true
        matched := 0
        scan := .ground
        restart := some (mirror, entered, kept)
        repaint := #[]
      -- the repaint that follows shows the session's terminal at this size: the mirror takes it
      -- first, and so does a restart's mirror before its repaint, which takes that repaint
      | .sized width height =>
        mirror := mirror.resize width.toNat height.toNat
        restart :=
          restart.map fun (before, entered, kept) =>
            (before.resize width.toNat height.toNat, entered, kept)
        painting := true
        matched := 0
        scan := .ground
      | .done =>
        let closed ←
          conn.atomically do
              modify fun s =>
                  { s with
                    watchers :=
                      s.watchers.map fun (entry : Id × UInt32 × Bool) =>
                        if entry.1 = id ∧ entry.2.1 = fd then (id, fd, false) else entry }
              watchClosed id number
        if closed then
          return .done
        if !painting then
          onLook mirror left told false
          left := {}
          told := []
      | .ended outcome =>
        ending := some (.ended (.program outcome))
      | .saved signal =>
        ending := some (.ended (.saved signal))
      | .err why =>
        watched.refused (Linger.Session.Shell.Client.replyText "watch refused" why)
        return .refused
      | _ =>
        pure ()
    if ← conn.atomically (watchClosed id number) then
      return .done
    if dirty && !painting && ending.isNone then
      conn.atomically do
          if ← holds id number then
            askWatcher id
      dirty := false
  return .refused

/-- Follow the session `watched` leads to, as the follow numbered `number`, over one connection,
which its daemon restarts whenever the session's terminal changes size, its mirror keeping its
output as `kind` says, each look as `onLook` hands it the step (`followOn`); what the watch found
once it is over, and `done` once it closed for that follow, though its daemon answers nothing
(`leaving`). -/
private def follow (conn : Std.Mutex Shared) (id : Id) (number : Nat) (kind : Mirror)
    (onLook : Terminal.Vt.Vt → Log Line → List (Option Terminal.Mediation.Clip) → Bool → IO Unit)
    (watched : Api.Watched) : IO Api.Found :=
  leaving conn id number fun woken => do
    let connected ← watched.connect woken
    let closed ← conn.atomically (watchClosed id number)
    let some (fd, fields) := connected | return if closed then .done else .refused
    try
      followOn conn id number kind onLook watched woken fd fields
    catch _ =>
      pure .refused
    finally
      conn.atomically
          (modify fun s =>
            { s with
              watchers :=
                s.watchers.filter fun (entry : Id × UInt32 × Bool) =>
                  entry.1 != id || entry.2.1 != fd })
      close fd

/-- End the follow numbered `number` of the watch, the attach or the table `id`, which found `found`
and said `said`: while the follow holds it (`holds`), tell the step how it ended
(`Event.unwatched`), and count the follow over, which `hear` counted at the step that opened it
(`Shared.following`). It steps the state and queues what the step writes, which the writer writes,
and throws nothing, so every follow that starts ends here. -/
private def unfollow (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (found : Api.Found) (said : Log String) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.unwatched id found said)
      modify fun s => { s with following := s.following - 1 }
  wake.notifyAll

/-- Follow a watch of a screen, or of a history when `history`, of the session its request names,
as the follow numbered `number`, as `attach --read-only` connects to it (`Api.watch`), with what it
says kept for its result, then end the follow (`unfollow`). -/
private def followWatch (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (history : Bool) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  let env :=
    { env with say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text) }
  let target :=
    match request with
    | .attach _ target _ => target
    | _ => ""
  let found ←
    try
      Api.watch env target
          (follow conn id number (if history then .history else .screen)
            (fun mirror left _ _ => look conn wake id number mirror left))
    catch _ =>
      pure .unknown
  unfollow conn wake id number found (← said.get)

/-- How many bytes may wait for an attach's subscriber before `serve` reads the attach's connection
no further (`State.holdsBack`): one read's worth, so that a subscriber that does not read holds back
the daemon, which never cuts the connection: past its own cap it drops the output it has not written
and repaints the session as it then stands, as it does for any client that falls behind. -/
def attachHold : Nat := 65536

/-- How a read's messages end an attach, as an attach client reads them: the first that ends it
(`Wire.Msg.ends`) says how the program ended, the status of an older daemon's report, that a
signal saved the session, or why the daemon refused it; none when none does. -/
private def endingIn (messages : List Linger.Session.Wire.Msg) :
    Option Linger.Session.Shell.Client.Outcome :=
  match messages.find? Linger.Session.Wire.Msg.ends with
  | some (.ended outcome) => some (.ended (.outcome outcome))
  | some (.exited status) => some (.ended (.status status))
  | some (.saved signal) => some (.ended (.saved signal))
  | some (.err msg) => some (.refused (Linger.Session.Shell.Client.replyText "attach refused" msg))
  | _ => none

/-- Write what the steps relay on the connection `fd` of the attach or the table `id`, in the order
they were queued (`Room.relays`), one message after another, until the connection is let go and
nothing waits for it. What it takes leaves room, which wakes a reader that waits for some
(`reroom`), so that it reads on though the daemon sends nothing back. Each write waits for the
daemon to take it with no deadline (`Client.relayMsg`), on this thread alone: a daemon that reads
nothing, as a stopped one, holds back what waits for its connection, which the room then holds back,
losing none of it. A write that fails, its daemon having closed the connection as the keys came,
loses them: what waits for the connection is dropped, and the attach or the table, while the
connection is still its own, parts, so that every control its link awaits is answered that its
daemon did not confirm it (`Link.settle`) and a later one is refused. -/
private def relayer (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (fd : UInt32) :
    IO Unit := do
  repeat
    let next ←
      conn.atomicallyOnce wake
          (do
            let s ← get
            return s.room.relays.any (·.1 == fd) || !s.attached.contains (id, fd))
          (do
            let some messages := (← get).room.next fd | return none
            reroom wake (·.relayed fd)
            return some messages)
    let some messages := next | break
    try
      for message in messages do
        Linger.Session.Shell.Client.relayMsg fd message
    catch _ =>
      conn.atomically do
          reroom wake (·.lost fd)
          if (← get).attached.contains (id, fd) then
            discard <| stepShared wake (.parted id none)
      wake.notifyAll

/-- Converse with a session's daemon over `fd`, as the attach or the table `id`: attach in `mode`
with no size of its own (`Msg.attach`, 0×0), as a terminal that has none yet does, until the
subscriber says its size, and hand the step each read of the connection, which decodes an attach's
and sends what an attach client writes of it to the subscriber, and answers the controls the daemon
confirmed (`Event.read`), reading no further while `attachHold` bytes wait for the subscriber; the
connection's relayer writes the attach, then the subscriber's keys and size the step relays, a
control's followed by an `info` when none is in flight (`Near.fence`), and the `info` that covers
the controls relayed while one was (`Link.heard`) (`relayer`), and the line a resume offers a
writable one (`Wire.Msg.offer`), typed as the subscriber's keys are unless they sent some before it
(`Offer.typed`), which a size is not (`Shared.typed`). The attach ends when the step holds
it no more, the attach's end or its subscriber's having closed it, which `woken` tells (`leaving`),
when a read ends it, as it ends an attach client (`endingIn`), or when the daemon closes the
connection, which is lost, or `unanswered` when it sent nothing first, as an ending daemon closes
the connections it has not let attach. The first read answers an attach's request. `onAttached` runs
once the connection is registered, its attach queued, and `onLetIn` once the daemon let the attach
in, at the first read that brings a message that does not end the attach, its repaint. Each read is
handed the step with what the request said by then, kept in `said` (`Event.read`), which a read that
ends the attach shows in its `closed`. The connection is the attach's or the table's while the
follow numbered `number` holds it (`holds`): it is registered only then, and a read, as its parting,
is handed the step only then, so that a connection a closed attach or table still holds open tells
nothing to a later one with the same id; one that holds it no more lets the connection go. When no
thread can start to relay on the connection (`Os.Shell.dedicated`), it parts and is let go at once,
and the attach throws the refusal, which its request finds. -/
private def converseOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (said : IO.Ref (Log String)) (woken fd : UInt32) (mode : Linger.Session.Mode)
    (onAttached : IO Unit) (onLetIn : IO Unit) : IO Linger.Session.Shell.Client.Outcome := do
  -- what converses writable from now on relays on the connection registered here, after the
  -- attach, and it is there before anything that follows the attach starts
  let held ←
    conn.atomically do
        let held ← holds id number
        if held then
          modify fun s => { s with attached := s.attached.filter (·.1 != id) ++ [(id, fd)] }
          reroom wake (·.queue [] [(fd, [.attach mode 0 0])])
        return held
  unless held do
    close fd
    return .detached
  let relaying ←
    match ← (Os.Shell.dedicated "serve's relayer" (relayer conn wake id fd)).toBaseIO with
    | .ok relaying =>
      pure relaying
    | .error err =>
      conn.atomically do
          if ← holds id number then
            discard <| stepShared wake (.parted id none)
          modify fun s => { s with attached := s.attached.filter (· != (id, fd)) }
          reroom wake (·.lost fd)
      wake.notifyAll
      close fd
      throw err
  try
    onAttached
    let mut dec : Linger.Session.Wire.Decoder := Linger.Session.wire.start
    -- whether the daemon sent anything, as one that closes first never let the attach in, and
    -- whether it let the attach in, which the first message that does not end the attach says
    let mut heard := false
    let mut letIn := false
    repeat
      let closed ←
        conn.atomicallyOnce wake
            (do
              let s ← get
              return (← watchClosed id number) || !s.state.holdsBack id attachHold)
            (watchClosed id number)
      if closed then
        return .detached
      unless ← heardFrom fd woken do
        continue
      let chunk ←
        try
          read fd 65536
        catch _ =>
          pure none
      let some bytes := chunk | return if heard then .lost "connection lost" else .unanswered
      heard := true
      conn.atomically do
          if ← holds id number then
            discard <| stepShared wake (.read id bytes.toList (← said.get))
      wake.notifyAll
      let (next, messages) := Linger.Session.wire.feed dec bytes.toList
      dec := next
      if Linger.Session.wire.failed dec then
        return .lost "invalid response from daemon"
      if let some outcome := endingIn messages then
        return outcome
      if mode == .writable then
        for message in messages do
          if let .offer bytes := message then
            conn.atomically do
                if ← holds id number then
                  let line := Linger.Session.offer.typed ((← get).typed.contains id) bytes
                  modify fun s => { s with typed := s.typed ++ [id] }
                  reroom wake (·.queue [] [(fd, Linger.Session.Wire.inputFrames line)])
      if !letIn && !messages.isEmpty then
        letIn := true
        onLetIn
    return .detached
  finally
    -- the attach or the table converses read-only once its connection parted, so nothing more is
    -- relayed on it, and the connection is let go once its relayer wrote what waits for it
    conn.atomically do
        if ← holds id number then
          discard <| stepShared wake (.parted id none)
        modify fun s => { s with attached := s.attached.filter (· != (id, fd)) }
    wake.notifyAll
    discard <| IO.wait relaying
    close fd

/-- The bytes of a saved terminal's repaint, as its daemon would send an attach of it: one
synchronized update of the screen, its title and its modes (`Replay.start`). -/
private def repaintOf (vt : Terminal.Vt.Vt) : IO (List UInt8) := do
  let mut plan := Terminal.Replay.start vt
  let mut bytes : Array UInt8 := #[]
  repeat
    match Terminal.Replay.next 65536 plan with
    | none =>
      break
    | some (chunk, next) =>
      bytes := bytes ++ chunk.toArray
      plan := next
  return bytes.toList

/-- Show a saved session's screen to the attach `id`'s subscriber as the attach's stream, its
first read (`Event.read`) the screen's repaint (`repaintOf`) as output frames (`paint`), as its
daemon would send them, with what the request said by then, kept in `said`, which answers the
attach's request; with `hold`, keep it shown until the step holds the attach no more, its
subscriber having let it go or input having ended; all of it while the follow numbered `number`
holds the attach (`holds`). -/
private def showOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (said : IO.Ref (Log String)) (vt : Terminal.Vt.Vt) (hold : Bool) :
    IO Linger.Session.Shell.Client.Outcome := do
  let shown := Linger.App.Serve.screen.paint (← repaintOf vt)
  -- nothing its subscriber sends reaches a saved screen: the attach parts as it is shown
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.read id shown (← said.get))
        discard <| stepShared wake (.parted id none)
  wake.notifyAll
  if hold then
    conn.atomicallyOnce wake (watchClosed id number) (pure ())
  return .detached

/-- Follow an attach or a table of the session its request names, as the follow numbered `number`,
as `attach` attaches to it (`Api.perform`), on the terminal `tty`, with what it says kept in `said`
for its result, then end the follow (`unfollow`). The terminal, and each wait of the attach's for
its session's daemon (`Api.Env.left`), are given the descriptor that tells them that the attach or
the table closed (`leaving`). A bridge to a host's session speaks for the step (`Api.Tty.asks`): it
reads the kinds of what the step forwards on it, `kinds`, and hands the step the host's answers
(`Event.replied`) while the follow holds the attach or the table, so that no answer of a bridge that
is ending is taken for a control of a later attach or table with the same id. -/
private def followWith (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (kinds : IO.Ref (List Bool)) (said : IO.Ref (Log String)) (request : Api.Request)
    (tty : UInt32 → Api.Tty) : IO Unit := do
  let asks : Linger.App.Remote.Asks :=
    { kinds
      replied := fun answer => do
        conn.atomically do
            if ← holds id number then
              discard <| stepShared wake (.replied id answer)
        wake.notifyAll }
  let env :=
    { env with say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text) }
  let found ←
    try
      leaving conn id number fun woken =>
          (·.found) <$>
            Api.perform
              { env with
                left := some woken, tty := some { tty woken with asks := some asks } }
              request
    catch _ =>
      pure .unknown
  unfollow conn wake id number found (← said.get)

/-- Follow an attach, `session/attach`, of the session its request names, as `attach` attaches to
it (`Api.perform`), on a terminal that is the attach's subscriber (`Api.Tty`, `converseOn`), with
what it says kept for its result and for each read of its stream, then tell the step how it ended
(`Event.unwatched`). -/
private def followAttach (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (kinds : IO.Ref (List Bool)) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  followWith env conn wake id number kinds said request fun woken =>
      { attach := fun _ fd mode _ =>
          converseOn conn wake id number said woken fd mode (pure ()) (pure ())
        view := fun _ vt hold => showOn conn wake id number said vt hold }

/-- A table's look at the terminal `v`, whose grid is `grid`, the look before at the terminal
`prev`, none at a table's first look and at a parting's, with the clipboard writes the mirror's
mediator told since, `told`: the grid, and what passed, the history's edit since `prev` and those
writes as a table keeps them, as `Serve.screen` does (`Screener.history`, `Screener.clips`). -/
private def lookAt (grid : Table.Grid) (prev : Option Terminal.Vt.Vt) (v : Terminal.Vt.Vt)
    (told : List (Option Terminal.Mediation.Clip)) : Table.Look :=
  { grid,
    passed :=
      { history := Linger.App.Serve.screen.history prev v,
        clips := Linger.App.Serve.screen.clips told } }

/-- Hand the step a table's look, the grid its subscriber is to hold and what passed since the look
before, while the follow numbered `number` holds the table (`holds`). -/
private def tableLook (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (look : Table.Look) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.tabled id look)
  wake.notifyAll

/-- Hand the step a table's parting, with the look at the screen its session left, when there is
one (`Event.parted`), while the follow numbered `number` holds the table (`holds`): the table
converses read-only from then on, and the look, when it is its first, answers the table's
request. -/
private def tablePart (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (last : Option Table.Look) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.parted id last)
  wake.notifyAll

/-- Converse with a session's daemon over `fd` as the table `id`, as an attach does (`converseOn`),
and, once the connection is registered, so that a writable table's keys and size reach it, take
the look a host's table held for it (`gate`), and, for a local session, which a watch reaches as
`mirror` says, once its daemon let the table in, follow its screen as a watch does (`follow`), over
a connection of its own, in the table's mode, so that a table that types has its screen however many
only look (`Linger.Session.Peer.excess`): one with no size, which takes no part in the session's,
and which its daemon restarts at each size the session's terminal takes. A daemon that refuses that
connection refuses the table, whose client is told why. So no watch of the table's sees the
session before the table: a session that ends before its daemon let the table in was seen by none,
so its daemon, unless another client saw the ending, keeps its checkpoint, which the table looks at
again (`Api.cmdAttach`), and a detach, which closes every attached client, closes the table's
connection with its watch's.
Each look is the grid the mirror renders, drawn anew only in the rows the mirror holds otherwise
than at the last look, from the rows that look kept (`Table.look`), which is the grid
`Table.render` draws whole (`Table.look_exact`), with what passed since the last look, the
history's edit since that look's terminal, the whole history at the first, and the clipboard writes
the mirror's mediator told (`lookAt`); the looks keep those rows in a reference made on their own
thread, so that the mirror's rows it keeps are not marked as shared between threads, as a reference
made before the thread starts would mark them. When the session ended, the mirror's last look comes
first, at the screen the output before the ending left, and then the table parts, before it hears
how the session ended, so the table's last frame is of that screen, whatever the disk that holds
its final screen does. Only a mirror that did not see the session end, as one that reached the
session's daemon too late, parts with a look at the screen its program left, the name's final
screen (`Watched.final`), with its whole history, when it ended by itself, a table not answered yet
answered by it; a kill leaves none. A mirror for which no thread
can start (`Os.Shell.dedicated`) looks at nothing, and the table throws the refusal, which its
request finds. -/
private def tableOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (gate : Std.Mutex (Bool × Option Table.Look)) (said : IO.Ref (Log String)) (woken fd : UInt32)
    (mode : Linger.Session.Mode) (mirror : Option Api.Watched) :
    IO Linger.Session.Shell.Client.Outcome := do
  let mirrored ← IO.mkRef (none : Option (Task (Except IO.Error Unit)))
  -- whether the mirror saw its session end, its last look at the screen the ending left
  let seen ← IO.mkRef false
  -- a host's looks wait for the connection the table's keys and size go on, since the first of
  -- them opens the table, and a local session's mirror for its daemon to let the table in: a
  -- table let in looks at the name no more, so its mirror starts once
  let onAttached : IO Unit :=
    gate.atomically do
      let (_, held) ← get
      set (true, (none : Option Table.Look))
      if let some look := held then
        tableLook conn wake id number look
  let refused (why : String) : IO Unit := do
    said.modify (Linger.App.Serve.screen.push saidCap · why)
    conn.atomically do
        if ← holds id number then
          discard <| stepShared wake (.unwatched id .refused (← said.get))
    wake.notifyAll
  let onLetIn : IO Unit := do
    if let some watched := mirror then
      conn.atomically (modify fun s => { s with mirrors := s.mirrors + 1 })
      let looks : IO Unit := do
        let drawn ← IO.mkRef ([] : Table.Drawn)
        let last ← IO.mkRef (none : Option Terminal.Vt.Vt)
        try
          discard <|
              follow conn id number .table
                (fun vt _ told over => do
                  let grid ←
                    drawn.modifyGet fun kept =>
                        let (next, grid) := Table.look kept vt
                        (grid, next)
                  let prev ← last.swap (some vt)
                  tableLook conn wake id number (lookAt grid prev vt told)
                  if over then
                    seen.set true)
                { watched with
                  mode, refused }
        finally
          conn.atomically (modify fun s => { s with mirrors := s.mirrors - 1 })
          wake.notifyAll
      match ← (Os.Shell.dedicated "serve's mirror" looks).toBaseIO with
      | .ok task =>
        mirrored.set (some task)
      | .error err =>
        conn.atomically (modify fun s => { s with mirrors := s.mirrors - 1 })
        wake.notifyAll
        throw err
  let outcome ← converseOn conn wake id number said woken fd mode onAttached onLetIn
  -- the daemon sends its last output to every client before it closes their connections: the
  -- mirror's last look is the screen the program left, which only a mirror that did not see the
  -- session end lacks
  if let .ended _ := outcome then
    if let some watched := mirror then
      if let some task← mirrored.get then
        discard <| IO.wait task
      let final ←
        if ← seen.get then
          pure none
        else
          watched.final
      tablePart conn wake id number
          (final.map fun vt => lookAt (Linger.App.Serve.screen.grid vt) none vt [])
  return outcome

/-- Show a saved session's screen to the table `id`'s subscriber as the table's parting, with the
look at it, the grid it renders (`Table.render`) and its whole history (`lookAt`), as an attach
shows it (`showOn`), which answers the table's request, read-only, since nothing its subscriber
sends reaches a saved screen; with `hold`, keep it shown until the step holds the table no more,
its subscriber having let it go or input having ended. -/
private def tableShow (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (vt : Terminal.Vt.Vt) (hold : Bool) : IO Linger.Session.Shell.Client.Outcome := do
  tablePart conn wake id number (some (lookAt (Linger.App.Serve.screen.grid vt) none vt []))
  if hold then
    conn.atomicallyOnce wake (watchClosed id number) (pure ())
  return .detached

/-- Follow a table, `session/table`, of the session its request names, as `attach` attaches to it
(`Api.perform`), on a terminal whose looks are grids and what passed (`tableOn`, `tableShow`), a
remote session's those its host's table gives (`Api.Tty.looks`), held until the connection its keys
go on is registered, the latest grid with what passed at every look held, joined
(`Table.Passed.join`), with what it says kept for its result, then tell the step how it ended
(`Event.unwatched`). -/
private def followTable (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (kinds : IO.Ref (List Bool)) (request : Api.Request) : IO Unit := do
  -- whether the table's connection is registered, and the latest look a host gave before it was,
  -- with what passed at every look before it
  let gate ← Std.Mutex.new (false, (none : Option Table.Look))
  let said ← IO.mkRef ({} : Log String)
  followWith env conn wake id number kinds said request fun woken =>
      { attach := fun _ fd mode mirror => tableOn conn wake id number gate said woken fd mode mirror
        view := fun _ vt hold => tableShow conn wake id number vt hold
        looks :=
          some fun look =>
            gate.atomically do
              let (registered, held) ← get
              if registered then
                tableLook conn wake id number look
              else
                let passed := held.elim look.passed fun before => before.passed.join look.passed
                set (false, some { look with passed }) }

/-- What follows a request in place of its performance, which the follow answers: a watch of a
screen, or of a history when `history` (`followWatch`), an attach (`followAttach`) or a table
(`followTable`). -/
private inductive Follow where
  /-- A watch of a screen, or of a history. -/
  | watch (history : Bool)
  /-- An attach. -/
  | attach
  /-- A table. -/
  | table

/-- What follows the request of a watch the step opened while it has not answered it
(`Watch.Unanswered`): a screen's or a history's watch, an attach or a table; nothing follows that of
any other watch. -/
private def Follow.of? : Watch Session.wire.D → Option Follow
  | .asked history => some (.watch history)
  | .attaching .. => some .attach
  | .tabling .. => some .table
  | _ => none

/-- Perform a request as the command line does but as the client `client`, whose name a session it
starts records as its starter (`Api.Env.client`), with `bytes` for its standard input and what it
says kept for its result, and hand the step its result, for what `asker` names: the answer it found,
what it shows, how a session it found ended, and what it said. A watch's and an attach's requests,
and a table's, are followed instead, as the watch the step opened is (`followed`: its id, the
number the step that opened it gave its follow, the kinds of what it forwards and what follows it,
`Shared.followed`, `Follow.of?`), their subscriptions answering them, and each follow ends counted
over (`unfollow`). A `sessions/subscribe`'s listing is the table its subscriber first holds, and
starts the sampler when none runs (`Shared.unsampled`); a sampler for which no thread can start
(`Os.Shell.dedicated`) is said on `env`'s standard error, and a later answer starts it again. -/
private def answer (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (asker : Asker)
    (request : Api.Request) (bytes : List UInt8) (client : String)
    (followed : Option (Id × Nat × IO.Ref (List Bool) × Follow)) : IO Unit := do
  let env := { env with client }
  let tell := env.say
  if let some (id, number, kinds, follow) := followed then
    match follow with
    | .watch history =>
      followWatch env conn wake id number history request
    | .attach =>
      followAttach env conn wake id number kinds request
    | .table =>
      followTable env conn wake id number kinds request
    return
  let said ← IO.mkRef ({} : Log String)
  let env :=
    { env with
      say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text)
      input := some (ByteArray.mk bytes.toArray) }
  let reply ← Api.perform env request
  let members := shows reply.shown reply.found (← said.get)
  let start ←
    conn.atomically do
        discard <| stepShared wake (.answered asker reply.found members)
        if let .stream id := asker then
          if let .rows _ rows := reply.shown then
            discard <| stepShared wake (.opened id (Linger.App.Serve.json.records rows))
        if (← get).unsampled then
          modify fun s => { s with sampling := true }
          return true
        return false
  wake.notifyAll
  -- a listing of every session tidies the state directory once its rows are handed on
  reply.after
  if start then
    if let .error err← (Os.Shell.dedicated "serve's sampler" (sampler env conn wake)).toBaseIO then
      conn.atomically (modify fun s => { s with sampling := false })
      wake.notifyAll
      tell { text := err.toString }

/-- A connection's machine: what its threads share, the condition that wakes them, and its
writer. -/
private structure Machine where
  /-- What the connection's threads share. -/
  conn : Std.Mutex Shared
  /-- The condition that wakes them. -/
  wake : Std.Condvar
  /-- The writer. -/
  writing : Task (Except IO.Error Unit)

/-- Start a connection's machine, whose writer writes each message through `emit`, quiet since
now, on a thread of its own once one can start, and otherwise throw the refusal
(`Os.Shell.dedicated`). -/
private def Machine.start (emit : ExactJSON.Value → IO Unit) : IO Machine := do
  let conn ← Std.Mutex.new ({ quiet := ← monotonicMs } : Shared)
  let wake ← Std.Condvar.new
  let writing ← Os.Shell.dedicated "serve's writer" (writer emit conn wake)
  return { conn, wake, writing }

/-- Answer the request `asker` names as one that found what a request finds when no thread can
start for it, linger's own failure (`cli.noThread`), saying why, `err`: of a watch, an attach or a
table, `followed`, the follow counted for it ends so (`unfollow`). -/
private def Machine.unanswered (m : Machine) (asker : Asker)
    (followed : Option (Id × Nat × IO.Ref (List Bool) × Follow)) (err : IO.Error) : BaseIO Unit :=
  do
  let said := Linger.App.Serve.screen.push saidCap ({} : Log String) err.toString
  let found := Linger.App.cli.noThread
  let ending : IO Unit :=
    match followed with
    | some (id, number, _, _) => unfollow m.conn m.wake id number found said
    | none => do
      m.conn.atomically do
          discard <| stepShared m.wake (.answered asker found (shows .nothing found said))
      m.wake.notifyAll
  discard <| ending.toBaseIO

/-- Whether the daemon at the other end of a connection hung up on it, as one does once its session
ended: nothing written on it reaches the session any more. -/
private def hungUp (fd : UInt32) : IO Bool := do
  let revents ← poll #[fd] #[POLLIN] 0
  return (revents[0]?.getD 0) &&& (POLLHUP ||| POLLERR) != 0

/-- How many bytes of a message's line one write takes at most: what a pipe takes whole once a poll
says it has room, `PIPE_BUF`, 4096 bytes on Linux and 512 on macOS, so that no write of standard
output, which blocks as the client left it, waits. -/
private def pieceCap : Nat := if System.Platform.isOSX then 512 else 4096

/-- Write one message, its line (`Serve.line`): JSON text, which holds no C0 control, DEL, C1
control, U+2028 or U+2029 as itself (`render_no_control`), then a newline, a piece at a time
(`pieceCap`), each once standard output has room for it, attempt after attempt as `Os.Write.next`
decides: a client that reads slowly holds the writer back, never cut, however long it takes. Once
`gone` says that the client's input ended or hung up, an output that takes nothing for
`Client.replySilenceMs` fails, as a closed output fails, so that no client that went holds the
connection for ever. -/
private def emitBy (gone : IO Bool) (out : ExactJSON.Value) : IO Unit := do
  let bytes := (Serve.line out).toUTF8
  let silence := Linger.Session.Shell.Client.replySilenceMs.toNatClampNeg
  let mut off := 0
  -- since when the output took nothing once the client went
  let mut stalled : Option Nat := none
  while off < bytes.size do
    let revents ← poll #[stdoutFd] #[POLLOUT] 200
    let ready := revents[0]?.getD 0
    if ready &&& (POLLERR ||| POLLHUP ||| POLLNVAL) != 0 then
      throw (IO.userError "standard output closed")
    let piece := bytes.extract off (off + pieceCap)
    let mut next : Os.Write.Next := .await
    if ready &&& POLLOUT != 0 then
      next := Os.Write.next piece.size 0 (← write stdoutFd piece 0)
    match next with
    | .done =>
      off := off + piece.size
      stalled := none
    | .write to =>
      off := off + to
      stalled := none
    | .gone =>
      throw (IO.userError "standard output closed")
    | .await =>
      if ← gone then
        let now ← monotonicMs
        match stalled with
        | none =>
          stalled := some now
        | some since =>
          if since + silence ≤ now then
            throw (IO.userError s!"standard output took nothing for {silence} ms once input ended")

/-- Hand the machine a line, read as `read`, once there is room for what it asks: perform each
request it performs on a thread of its own, in `env`'s namespace, a watch, an attach or a table it
opened followed, and counted as followed from the step that hears the line (`Shared.following`):
from that step to the threads' start nothing can throw, which `BaseIO` holds, so each follow
counted starts, and ends counted over (`unfollow`), but for one for which no thread can start
(`Os.Shell.dedicated`), which, as every request for which none can, is answered at once that
linger failed (`Machine.unanswered`). The keys and sizes it relays wait for the
relayers of the connections their attaches keep open for them (`relayer`). An attach or a table
whose connection its daemon hung up on parts before the line is stepped (`Event.parted`), so that a
control the line sends it is refused as nothing reaches its session any more. -/
private def Machine.hear (env : Api.Env) (m : Machine)
    (read : Except ExactJSON.ReadError ExactJSON.Value) : IO Unit := do
  -- room for what the line asks: the tickets and the listings the lines wait on, and the messages
  -- and relays waiting, below their cap together, read under the lock of the step that hears the
  -- line; an attach whose daemon hung up on its connection, as one does on a client that does not
  -- read, takes no more controls: it parts before the line is stepped
  let performs ←
    m.conn.atomicallyOnce m.wake (return (← get).free)
        (do
          if (← get).room.broken then
            return []
          for (key, fd) in (← get).attached do
            if ← hungUp fd then
              discard <| stepShared m.wake (.parted key none)
          let performs ← stepShared m.wake (.received read)
          -- a watch, an attach or a table the line opened, which the step has not answered, is
          -- followed under the number the step gave its follow, as the watch it opened is, and
          -- counted as followed from this step to its follow's end (`unfollow`)
          let s ← get
          let performs :=
            performs.map fun (asker, request, bytes, client) =>
              (asker, request, bytes, client,
                match asker with
                | .stream id =>
                  match s.followed.lookup id,
                    (Linger.App.Serve.impl.watching s.state id).bind Follow.of? with
                  | some (number, kinds), some follow => some (id, number, kinds, follow)
                  | _, _ => none
                | .call _ => none)
          modify fun s =>
              { s with
                following :=
                  s.following + performs.countP fun (_, _, _, _, follow) => follow.isSome }
          return performs)
  let spawn : BaseIO Unit := do
    m.wake.notifyAll
    for (asker, request, bytes, client, follow) in performs do
      let answering := answer env m.conn m.wake asker request bytes client follow
      if let .error err← (Os.Shell.dedicated "serve's answer" answering).toBaseIO then
        m.unanswered asker follow err
  spawn

/-- Whether the machine's writing failed. -/
private def Machine.broken (m : Machine) : IO Bool := m.conn.atomically (return (← get).room.broken)

/-- Whether an attach or a table awaits its daemon's confirmation of a control, or its host's
answer to one (`Link.settle`). -/
private def awaits (s : State) : Bool := s.watches.any fun (_, w) => w.link?.any (!·.settle.isEmpty)

/-- Whether a watch, an attach or a table the connection holds waits for the answer of its request,
which its follow gives (`Follow.of?`, `Watch.Unanswered`). -/
private def asking (s : State) : Bool := s.watches.any fun (_, w) => (Follow.of? w).isSome

/-- End the machine once its input ended, which the step hears first (`Event.ended`). Once every
line it read was answered, its lines waiting on no ticket and no listing (`awaiting`), every watch,
attach and table it holds answered (`asking`) and every control that awaits its daemon's
confirmation or its host's answer answered, or `Client.replySilenceMs` after input ended, when each
attach and table that still awaits one parts, which answers it that none came (`Link.settle`), it is
ending: it wakes each follow and each table's mirror to let its connections go (`leaving`), and each
follow tells the step how it ended, which writes its end (`unfollow`). Once it holds no watch, no
follow runs and no message waits, it has drained, and the writer, which wrote every message, stops;
then it waits for the sampler, the follows and the tables' mirrors: `done`, or `refused` when its
output failed or closed first, which ends the waits for the answers and for the drain. When no
thread can start to time the silence (`Os.Shell.dedicated`), it passed at once, which it says on
`env`'s standard error. -/
private def Machine.finish (m : Machine) (env : Api.Env) : IO Api.Found := do
  discard <| m.conn.atomically (stepShared m.wake .ended)
  if ← m.conn.atomically (return awaits (← get).state) then
    let silence := Linger.Session.Shell.Client.replySilenceMs.toNatClampNeg
    let deadline := (← monotonicMs) + silence
    let silenced : IO Unit := do
      m.conn.atomically (modify fun s => { s with silent := true })
      m.wake.notifyAll
    let timer : IO Unit := do
      discard <| nap deadline silence
      silenced
    if let .error err← (Os.Shell.dedicated "serve's silence timer" timer).toBaseIO then
      silenced
      env.say { text := err.toString }
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        return awaiting Linger.App.Serve.impl.lines Linger.App.Serve.impl.listings s.state == 0 &&
              !asking s.state &&
              (!awaits s.state || s.silent) ||
            s.room.broken)
      (do
        for (key, w) in (← get).state.watches do
          if w.link?.any (!·.settle.isEmpty) then
            discard <| stepShared m.wake (.parted key none)
        modify fun s => { s with ended := true }
        for (_, waker) in (← get).leaves do
          waker.wake)
  m.wake.notifyAll
  -- once every watch ended, its end queued, and every follow is over, the connection drained: the
  -- writer writes what waits and stops, as it does once writing failed
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        return s.state.watches.isEmpty && s.following == 0 && s.room.outbox.isEmpty ||
            s.room.broken)
      (modify fun s => { s with drained := true })
  m.wake.notifyAll
  discard <| IO.wait m.writing
  m.conn.atomicallyOnce m.wake
      (return !(← get).sampling && (← get).following == 0 && (← get).mirrors == 0) (pure ())
  return if (← m.conn.atomically get).room.broken then .refused else .done

/-- Read standard input a line at a time, handing each line, as read, to `hear`, until it ends,
`true`, or `stop` says to, once `woken`, when given, or standard input can be read. -/
private def readLines (woken : Option UInt32) (stop : IO Bool)
    (hear : Except ExactJSON.ReadError ExactJSON.Value → IO Unit) : IO Bool := do
  let fds := #[stdinFd] ++ woken.toList.toArray
  let mut lines := Linger.App.Serve.json.start
  repeat
    let _ ← poll fds (fds.map fun _ => POLLIN) (-1)
    if ← stop then
      return false
    match ← read stdinFd 65536 with
    | none =>
      return true
    | some chunk =>
      let (next, ended) := Linger.App.Serve.json.feed lines chunk.toList
      lines := next
      for line in ended do
        hear (Received.read Linger.App.Serve.json.readLine line)
  return false

/-- The connection's clock: each time the connection wrote nothing for `noticeMs`, since it
started, since its writer last wrote a message or since the clock last ticked, the step hears the
clock's tick (`Event.ticked`), which writes, while a line the connection read has yet to be
answered, that it still works on its requests (`pending_noticed`), unless a message waits to be
written already, so that a client that reads nothing is owed no notice that piles up. The clock
ends once the connection drained or its writing failed, or once `stop` wakes it. -/
private def ticker (noticeMs : Nat) (conn : Std.Mutex Shared) (wake : Std.Condvar) (stop : Waker) :
    IO Unit := do
  let mut ticking := true
  while ticking do
    let now ← monotonicMs
    let left? ←
      conn.atomically do
          let s ← get
          if s.drained || s.room.broken then
            return none
          if s.quiet + noticeMs ≤ now then
            if s.room.outbox.isEmpty then
              discard <| stepShared wake .ticked
            modify fun s => { s with quiet := now }
            return some noticeMs
          return some (s.quiet + noticeMs - now)
    match left? with
    | none =>
      ticking := false
    | some left =>
      let revents ← poll #[stop.woken] #[POLLIN] (Int32.ofNat left)
      if (revents[0]?.getD 0) != 0 then
        ticking := false

/-- **Serve one connection** on standard input and output until standard input ends, performing
its requests in `env`'s namespace: once input ends, it ends its watches and writes the response of
every line it read, each once its requests answer, and the end of every watch, then exits, `done`;
only a failed or closed output ends it first, `refused`, or one that takes nothing for
`Client.replySilenceMs` once input ended or hung up (`emitBy`). An input that cannot be read ends
as one that ended does, and the connection then finds `refused`, saying why. While a line it read
has yet to be answered, its clock writes, each time it wrote nothing for `noticeMs`, the
production's `impl.noticeMs` unless a check gives its own, that it still works on its requests
(`ticker`), until it ends. When no thread can start for its writer or its clock
(`Os.Shell.dedicated`), it reads no line: it finishes the machine it started, if any, and throws
the refusal, which the command answers as linger's own failure (`Api.perform`), since a client
that hears no notice judges the link lost. -/
def run (env : Api.Env) (noticeMs : Nat := Linger.App.Serve.impl.noticeMs) : IO Api.Found := do
  let ended ← IO.mkRef false
  let m ← Machine.start (emitBy (return (← ended.get) || (← hungUp stdinFd)))
  let stop ← Waker.new
  let ticking ←
    match ← (Os.Shell.dedicated "serve's clock" (ticker noticeMs m.conn m.wake stop)).toBaseIO with
    | .ok ticking =>
      pure ticking
    | .error err =>
      stop.close
      discard <| m.finish env
      throw err
  try
    let read ← (readLines none m.broken (m.hear env)).toBaseIO
    ended.set true
    let found ← m.finish env
    match read with
    | .error err =>
      env.say { text := s!"standard input could not be read: {err}" }
      return .refused
    | .ok _ =>
      return found
  finally
    stop.wake
    discard <| IO.wait ticking
    stop.close

/-- **serve-table 2's peer**, `serve-table`, for the session `target`, read-only on request: write
the hello, then run a connection's machine of its own, as `serve` does, and speak between the pane,
on standard input and output, and the machine through the peer's state machine
(`Linger.App.Serve.peer`), under one lock, which also writes the pane's lines: the peer opens the
session's table on the machine, writes each of its updates as a frame, and answers each control of
the pane's once the machine answered the table's `session/input` or `session/resize` it handed it.
The pane's lines are read once the table is open, so that a control the pane sends at once reaches
the session, and no more once the table ended, the peer writing nothing after its last frame, or the
pane's output was lost, which the poll of standard output notices, as the failure of a write does.
Once the table ends, it ends with the answer an attach gives of how the session ended, saying on
standard error what the table's request said; when the pane's input ends first, or cannot be read,
or its output is lost, the table lets the session go, which runs on, and it ends as `serve` does,
`done`, or `refused` when its output was lost or its input could not be read, saying why. Once the
pane's loop is over, or the pane's input hung up, an output that takes nothing for
`Client.replySilenceMs` is lost (`emitBy`). -/
def table (env : Api.Env) (target : String) (readOnly : Bool) : IO Api.Found := do
  let (state, started) := Linger.App.Serve.peer.start target readOnly
  let peer ← Std.Mutex.new state
  let lost ← IO.mkRef false
  -- whether the pane's loop is over, after which an output that takes nothing fails (`emitBy`)
  let finishing ← IO.mkRef false
  -- the table's opening and its end, and a lost output, wake the pane's loop; a writer the table
  -- started that wakes it once the table has ended writes nothing (`Waker`)
  let waker ← Waker.new
  let woken := waker.woken
  try
    let wakeLoop : IO Unit := waker.wake
    let emit := emitBy (return (← finishing.get) || (← hungUp stdinFd))
    let tell (effects : List Table.Peer.Effect) : Std.AtomicT Table.Peer.State IO Unit := do
      for line in Table.Peer.writes effects do
        if !(← lost.get) then
          try
            emit line
          catch _ =>
            lost.set true
            wakeLoop
    peer.atomically (tell started)
    let m ←
      Machine.start fun out => do
          let wakes ←
            peer.atomically do
                let before ← get
                let (next, effects) := Linger.App.Serve.peer.step before (.serve out)
                set next
                tell effects
                return next.opened != before.opened ||
                    Linger.App.Serve.peer.ended next != Linger.App.Serve.peer.ended before
          if wakes then
            wakeLoop
    for line in Table.Peer.asks started do
      m.hear env (.ok line)
    let mut lines := Linger.App.Serve.json.start
    let mut unreadable : Option IO.Error := none
    repeat
      let now ← peer.atomically get
      if Linger.App.Serve.peer.ended now || (← lost.get) || (← m.broken) then
        break
      -- the pane's output, polled for no event, reports its reader gone
      let fds := if now.opened then #[woken, stdoutFd, stdinFd] else #[woken, stdoutFd]
      let revents ← poll fds (if now.opened then #[POLLIN, 0, POLLIN] else #[POLLIN, 0]) (-1)
      if (revents[0]?.getD 0) != 0 then
        discard <| read woken 64
      if (revents[1]?.getD 0) &&& (POLLERR ||| POLLHUP) != 0 then
        lost.set true
        break
      if now.opened && (revents[2]?.getD 0) != 0 then
        match ← (read stdinFd 65536).toBaseIO with
        | .error err =>
          unreadable := some err
          break
        | .ok none =>
          break
        | .ok (some chunk) =>
          let (next, ended) := Linger.App.Serve.json.feed lines chunk.toList
          lines := next
          for line in ended do
            let asks ←
              peer.atomically do
                  let (next, effects) :=
                    Linger.App.Serve.peer.step (← get)
                      (.pane (Received.read Linger.App.Serve.json.readLine line))
                  set next
                  tell effects
                  return Table.Peer.asks effects
            for ask in asks do
              m.hear env (.ok ask)
    finishing.set true
    let last ← peer.atomically get
    if !Linger.App.Serve.peer.ended last then
      -- the pane went, its input or its output: the table lets the session go, which runs on
      m.hear env
          (.ok
            (ExactJSON.RPC.request (.integer (last.handed + 2)) "session/detach"
              (ExactJSON.toValue ({ subscription := Table.Peer.table } : Subscription))))
    let found ← m.finish env
    if ← lost.get then
      return .refused
    if let some err := unreadable then
      env.say { text := s!"standard input could not be read: {err}" }
      return .refused
    match (← peer.atomically get).ending with
    | some ending =>
      for line in ending.said do
        env.say { text := line }
      return (answerNamed ending.answer ending.code).elim .unknown .heard
    | none =>
      return found
  finally
    waker.close

end Linger.App.Serve.Shell
