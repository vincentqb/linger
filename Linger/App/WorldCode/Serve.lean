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
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Here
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
line only while what its earlier lines wait on is less than `maxInFlight` (`Shared.free`), so that
each line it hears has room, as in a run with room (`Roomy`): past that `serve` reads no more input
until some of it is done. It waits only for input, its requests, its writer, its clock, which ticks
each time the connection wrote nothing for `Patience.noticeMs` and then writes, while a line it read
has yet to be answered, that it still works on its requests (`ticker`, `pending_noticed`), and,
while a subscription is open, its sampler's deadline: once standard input ends (`Event.ended`), it
ends its watches and writes the response of every line it read, each once its requests answer, and
the end of every watch, then exits, finding `done`; only a failed or closed output ends it first,
finding `refused`, or one that takes nothing for `Client.replySilenceMs` once input ended or its
writer hung up (`emitBy`), and a client that reads slowly is never cut while its input is open. An
input that cannot be read ends as one that ended does, and `serve` then finds `refused`, saying why.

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
nothing else waits (`Event.flush`). The watcher is the person of a client of its session, which runs
the loop an attach runs (`Client.run`, `followOn`), so that a screen's watch goes on whatever
becomes of its session's worker: its client connects again, and the mirror, the same terminal, takes
the new worker's repaint. A history's watch ends with that worker, whose successor's repaint does
not say how many rows entered the history. A watch ends with its session or its subscription: a
descriptor each of its waits on its daemon polls wakes it when the step closes it, and when standard
input ends, so that it ends whatever its daemon does (`leaving`), and so do an attach and a table.

An attach, `session/attach`, is a client of its session as the command line's is, on a thread of its
own, through `Api.perform`, as `attach` does, writable unless asked to be read-only, a saved session
resumed: it runs the same loop (`Client.run`, `converseOn`), for a person that is its subscriber, so
that it goes on whatever becomes of its session's worker. What the client tells its person goes to
the step as the bytes an attach client writes of it (`Event.read`), where they wait for the writer,
whose taking them is the person's (`Attach.Event.showed`): the client reads its session no further
while `Attach.showCap` of them wait, as its machine says (`Attach.Wants.hears`), so that a
subscriber that does not read holds back the daemon, which never cuts the connection: it drops the
output it has not written and repaints the session as it then stands, as it does for any client that
falls behind. The saved screen an attach shows, an ended session's or a read-only attach's of a
saved one, is the stream's first read, its repaint (`showOn`).

What the subscriber sends, the step hands the session (`Effect.forward`), and the client does as a
person's doing (`Here.becomes`): a size it says on its connection, answered once the session took
it, and what is typed goes to the attach's typist (`typist`), a thread that types it on the
session's keyboard as `send` does, one control after another, each answered as `send` answers
(`Here.answers`, `Event.replied`). So a worker that is slow, stopped or gone holds up no key, and a
program that reads nothing holds up only what is typed after it. Key events are read under the modes
and the size the session's terminal had at its last whole repaint and since (`Terminal.told`), which
alone they wait for, and only until the first.

A remote session's attach or table converses over a bridge to its host's `serve` (`Remote.bridge`,
`Remote.tableBridge`), which takes the controls the step forwards (`Remote.Asks`), writes the host
each as requests, or as notifications for a notification, and hands the step the host's answer of
each, in whatever order they come; any other response, or a line that is no JSON, ends the bridge,
every control it awaits answered that its host gave no answer (`noAnswer`), so that no answer is
taken for a control it is not of. Input ends once every control is answered and all that was typed
reached its session, or `Client.replySilenceMs` after input ended, when each control still awaiting
is answered that none came (`Link.settle`).

A table, `session/table`, is a client of its session as an attach is, whose output it lets go; its
looks are a watch's, of a mirror over a connection of its own, which attaches in the table's mode
once the session's daemon let the table in, so that no watch of the table's sees the session before
the table does, and again where the session's size changed, each the grid the mirror renders, drawn
anew only in the rows the mirror holds otherwise than at the last look, from the rows that look kept
(`Table.look`), which is the grid `Table.render` draws whole (`Table.look_exact`), with what passed
since the last look, the history's edit and the clipboard writes the mirror's mediator heard
(`lookAt`), and whose frames the writer sends when it is free. A table goes on whatever becomes of
its session's worker, as its mirror does, each over connections of its own, and while both go on: a
mirror that gave its session up ends the table as an attach that lost its session ends, and one a
stopped worker tells nothing holds a table's ending for the hang bound at most (`tableOn`). A remote
session's table is its host's `session/table`, whose looks the bridge hands on
(`Remote.tableBridge`).

`serve-table` is serve-table 2's peer (`table`): it runs a connection's machine of its own, as
`serve` does, and speaks to the pane on standard input and output through the peer's state machine
(`Linger.App.Serve.peer`), which opens the session's table on the machine and writes each of its
updates as a frame.

Each thread `serve` starts, its writer, a request's, the sampler, a typist, a mirror and the
silence timer, starts once one can (`Os.Shell.dedicated`), and one that cannot is told, never an
abort: a connection whose writer cannot start ends at once, which its command finds as linger's
own failure (`cli.noThread`); a request for which none can start finds that, saying why, as an
attach or a table whose typist or mirror cannot start does; a sampler that cannot start is said
on standard error and tried again at a later answer; and when the silence timer cannot start, the
controls that await answers are answered at once that none came. Every thread is over when `serve`
returns, since the process ends only once each is: what still waits then, as a typist for a program
that reads nothing, is woken to end (`Shared.quit`). -/

namespace Linger.App.Serve.Shell

open Os.Shell

/-- How many lines of what a request says its result keeps, the last ones. -/
def saidCap : Nat := 32

/-- How long after a subscription's listing ends the next one starts: the chooser's cadence. -/
def sampleMs : Nat := 1000

/-- A control that the step handed the session of an attach or a table (`Effect.forward`), as it
waits for whoever says it to the session: the attach's or the table's own loop for a session of this
host (`converseOn`), and its bridge for a host's (`Remote.Asks`). -/
private structure Control where
  /-- The number of the follow it is for (`Shared.followed`). -/
  number : Nat
  /-- The request that awaits its session's answers; none for a notification. -/
  asker : Option Id
  /-- What it hands its session, in order. -/
  handed : List Handed

/-- Bytes that wait for a session's keyboard, as the typist of an attach or a table types them. -/
private structure Typing where
  /-- The number of the follow they are for (`Shared.followed`). -/
  number : Nat
  /-- The control that typed them, which awaits what becomes of them; none for a notification's, and
  for the line a resume offers. -/
  asker : Option Id
  /-- The bytes. -/
  bytes : List UInt8

/-- What decides, with the tickets and the listings the lines wait on, whether there is room for
another line (`Shared.free`): the messages waiting to be written, what waits for the sessions of
attaches and tables, and whether writing failed. It changes only as one of its transitions below
gives it, and only through `reroom`, which wakes every thread that waits on the connection. A
control leaves only once it was said, and what is to be typed once it was typed, so that nothing a
session is owed is out of sight before it is there. -/
private structure Room where
  /-- The messages waiting to be written, in order. -/
  outbox : List ExactJSON.Value := []
  /-- The controls the steps handed sessions and that wait to be said there, in order. -/
  controls : List Control := []
  /-- What waits to be typed, in order. -/
  typing : List Typing := []
  /-- Whether writing failed. -/
  broken : Bool := false

/-- The room once a step queued the messages `sent` to be written and handed sessions `controls`,
each after what waits. -/
private def Room.queue (r : Room) (sent : List ExactJSON.Value) (controls : List Control) : Room :=
  { r with
    outbox := r.outbox ++ sent, controls := r.controls ++ controls }

/-- The room once the writer took the first message waiting, to write it. -/
private def Room.written (r : Room) : Room := { r with outbox := r.outbox.drop 1 }

/-- The room once the first control waiting for the follow `number` was said to its session. -/
private def Room.said (r : Room) (number : Nat) : Room :=
  { r with controls := r.controls.eraseP (·.number == number) }

/-- The room once the follow `number` is over, for which no control waits any more. -/
private def Room.parted (r : Room) (number : Nat) : Room :=
  { r with controls := r.controls.filter (·.number != number) }

/-- The room once `typing` waits for its session's keyboard, after what waits. -/
private def Room.types (r : Room) (typing : Typing) : Room :=
  { r with typing := r.typing ++ [typing] }

/-- The room once the first of what waits to be typed for the follow `number` was. -/
private def Room.typed (r : Room) (number : Nat) : Room :=
  { r with typing := r.typing.eraseP (·.number == number) }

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

/-- Take the wakes that came, so that the loop's next poll waits for another. -/
def Waker.take (w : Waker) : IO Unit := do
  let revents ← poll #[w.woken] #[POLLIN] 0
  if (revents[0]?.getD 0) != 0 then
    discard <| read w.woken 65536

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
  /-- How many watches, attaches and tables are followed, each counted from the step that opened
  it (`Machine.hear`) to the end of its follow, which tells the step how it ended (`unfollow`). -/
  following : Nat := 0
  /-- How many tables' mirrors look (`tableOn`). -/
  mirrors : Nat := 0
  /-- The watches, the attaches and the tables followed, by their id, each from the step that
  opened it to the step that closed it: the number of its follow. -/
  followed : List (Id × Nat) := []
  /-- What wakes each follow, and each table's mirror, once its watch closed, by the number of the
  follow, while it runs (`leaving`). -/
  leaves : List (Nat × Waker) := []
  /-- What wakes whoever says an attach's or a table's controls to its session once the step hands
  it one (`Room.controls`), by the number of the follow. -/
  takers : List (Nat × Waker) := []
  /-- What wakes the loop of each attach whose client waits for the writer to take what waits for
  its subscriber (`State.waits`), once it took it, by the attach's id. -/
  heldBack : List (Id × Waker) := []
  /-- The typists that run (`typist`), by the number of the follow, and whether more may yet come
  for each to type. -/
  typists : List (Nat × Bool) := []
  /-- What wakes, once the connection drained, the threads that still wait: a typist for its program
  and the silence timer. Nothing reads it. -/
  quit : Waker
  /-- How many watches, attaches and tables have been followed, the number of the next. -/
  follows : Nat := 0
  /-- Since when, on the monotonic clock, the connection wrote nothing: since it started, since
  its writer last wrote a message or since its clock last ticked (`ticker`). -/
  quiet : Nat := 0

/-- Whether there is room for another line, at the connection's shared state `s`: writing failed,
after which a line is dropped, or fewer than `maxInFlight` wait together of the tickets and the
listings the state's lines wait on (`awaiting`), the messages to be written, what no request awaits
of an attach's or a table's controls and the typists of those that are over, read under the lock of
the step that hears the line, so that a run hears each line with room (`Roomy`). A control that a
request awaits takes none, its link awaiting at most `awaitCap`, so that a session that takes
nothing holds back only its own; nor does a watch's, an attach's or a table's request while its
follow answers it, the state holding at most `maxWatches` of them. -/
private def Shared.free (s : Shared) : Bool :=
  let followed (number : Nat) : Bool := s.followed.any (·.2 == number)
  let unasked :=
    s.room.controls.countP (fun c => c.asker.isNone && followed c.number) +
      s.room.typing.countP fun t => t.asker.isNone && followed t.number
  s.room.broken ||
    awaiting Linger.App.Serve.impl.lines Linger.App.Serve.impl.listings s.state +
        s.room.outbox.length +
        unasked +
        s.typists.countP (!followed ·.1) <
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
(`Shared.free`) hears each change that makes some, as a typist's that typed what waited, which no
other wake need follow. -/
private def reroom (wake : Std.Condvar) (change : Room → Room) : Std.AtomicT Shared IO Unit := do
  modify fun s => { s with room := change s.room }
  wake.notifyAll

/-- Wake the follow that holds the watch under `key`, and its table's mirror, to let their
connections go (`leaving`). -/
private def wakeWatch (key : Id) : Std.AtomicT Shared IO Unit := do
  let s ← get
  if let some number := s.followed.lookup key then
    for (holder, waker) in s.leaves do
      if holder == number then
        waker.wake

/-- Step the connection with `ev`, queue what the step writes, wake what follows each watch the
step closed, and give back what it performs, each with the client it performs it as. A control the
step hands the session of an attach or a table waits for whoever says it there (`Room.controls`),
which it wakes. Each watch, attach or table the step opened is followed under the next number, and
one it closed is followed no more (`Shared.followed`), so that nothing a follow that is ending hands
the step reaches a later watch, attach or table with the same id (`holds`). -/
private def stepShared (wake : Std.Condvar) (ev : Event) :
    Std.AtomicT Shared IO (List (Asker × Api.Request × List UInt8 × String)) := do
  let shared ← get
  let (state, effects) := Linger.App.Serve.impl.step shared.state ev
  let sent : List ExactJSON.Value := effects.filterMap Effect.line?
  let controls : List Control :=
    effects.filterMap fun (effect : Effect) =>
      match effect with
      | .forward key asker handed =>
        (shared.followed.lookup key).map fun number => { number, asker, handed }
      | _ => none
  modify fun s => { s with state }
  reroom wake (·.queue sent controls)
  for control in controls do
    if let some taker := shared.takers.lookup control.number then
      taker.wake
  for (key, _) in shared.state.watches do
    if (Linger.App.Serve.impl.watching state key).isNone then
      wakeWatch key
      modify fun s => { s with followed := s.followed.filter (·.1 != key) }
  for (key, _) in state.watches do
    if (Linger.App.Serve.impl.watching shared.state key).isNone then
      modify fun s =>
          { s with
            followed := s.followed ++ [(key, s.follows)], follows := s.follows + 1 }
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
waits, the update whose turn is first (`Machine.turns`), taken at its event (`Turn.event`), which
wakes an attach whose client waited for it to take what waited for its subscriber
(`Shared.heldBack`), until the connection drained once it was ending (`Machine.finish`) and nothing
waits, or writing fails. Once the connection is ending it takes no turn: each watch's end, which it
writes, carries what the watch's turn would have. -/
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
                  let (heldBack, freed) := s.heldBack.partition fun (key, _) => state.waits key != 0
                  modify fun s =>
                      { s with
                        state, heldBack }
                  for (_, waker) in freed do
                    waker.wake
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
`sampleMs` after the last listing ended, and hand the step their records. It leaves the state
directory as it is, which the listing that opened the subscription tidied, so that a client that
waits for a change costs what its sessions do, however many ended ones the directory keeps. -/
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
  return (← get).followed.lookup id == some number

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

/-- What a follow keeps of its session's terminal between the calls of its client's loop
(`followOn`). -/
private structure Following where
  /-- The mirror of the session's terminal. -/
  mirror : Terminal.Vt.Vt
  /-- Where a table's mediator stands in what the session's program writes. -/
  scan : Terminal.Mediation.Scan := .ground
  /-- The clipboard writes a table's mediator told since the last look. -/
  told : List (Option Terminal.Mediation.Clip) := []
  /-- The lines that left a history's mirror since the last look. -/
  left : Log Line := {}
  /-- Whether a repaint is under way: from the start of each connection, and from each size or loss
  its daemon tells, to the repaint's closing `Render.syncEnd`. -/
  painting : Bool := true
  /-- How many bytes of `Render.syncEnd` the repaint under way matched last (`splitRepaint`). -/
  matched : Nat := 0
  /-- A restart's mirror before its repaint, and the counts its daemon told (`Wire.Msg.missed`),
  until that repaint ends. -/
  restart : Option (Terminal.Vt.Vt × Nat × Nat) := none
  /-- A restart's repaint so far. -/
  repaint : Array UInt8 := #[]
  /-- Whether output came since the follow last asked its session for a look. -/
  dirty : Bool := false
  /-- Whether the follow asked for a look that its session has yet to answer. -/
  asking : Bool := false

/-- A follow once its client told it that its session said `message`. Output goes to the mirror as
`kind` keeps it: a repaint up to its closing `Render.syncEnd`, then what follows it, laid out at the
size the daemon says the repaint shows (`Wire.Msg.sized`). Once the daemon tells the follow that it
missed output (`Wire.Msg.missed`), having fallen behind or seen the terminal change size, the
repaint that follows is taken as a connection's first is, and a history's follow then keeps the rows
the daemon said entered the history meanwhile (`Screener.resumed`). Output takes each part of `f`
out of it first, so that the mirror is fed in place. -/
private def Following.hear (kind : Mirror) (f : Following) : Linger.Session.Wire.Msg → Following
  | .output payload =>
    let { mirror, scan, told, left, painting, matched, restart, repaint, dirty, asking } := f
    let (paint, live, matched) :=
      if painting then splitRepaint matched payload else ([], payload, matched)
    -- whether the repaint ends in this output
    let whole := painting && matched == Terminal.Render.syncEnd.length
    let painting := painting && !whole
    -- a history's watch keeps, once a restart's repaint ends, the rows its daemon said entered the
    -- history while the watch fell behind (`Screener.resumed`), before the output after it
    let (left, restart, repaint) :=
      match restart with
      | some (before, entered, kept) =>
        let repaint := repaint ++ paint.toArray
        if painting then (left, some (before, entered, kept), repaint)
        else
          (if kind matches .history then
              Linger.App.Serve.screen.resumed before repaint.toList entered kept left
            else left,
            none, #[])
      | none => (left, none, repaint)
    let dirty := dirty || whole || !live.isEmpty
    match kind with
    | .screen =>
      { mirror := mirror.observe (paint ++ live), scan, told, left, painting, matched, restart,
        repaint, dirty, asking }
    | .history =>
      let (mirror, left) := feedLeaving (mirror.observe paint) live left
      { mirror, scan, told, left, painting, matched, restart, repaint, dirty, asking }
    | .table =>
      let heard := Terminal.Mediation.feed (mirror.feed paint) scan live
      { mirror := heard.vt, scan := heard.scan, told := told ++ heard.clips, left, painting,
        matched, restart, repaint, dirty, asking }
  -- the daemon dropped the output this watch fell behind on, or that followed its terminal's
  -- change of size, and repaints its session's terminal as it stands, outside any string its
  -- program writes: the watch looks again once that repaint ends
  | .missed entered kept =>
    { f with
      painting := true, matched := 0, scan := .ground, restart := some (f.mirror, entered, kept),
      repaint := #[] }
  -- the repaint that follows shows the session's terminal at this size: the mirror takes it
  -- first, and so does a restart's mirror before its repaint, which takes that repaint
  | .sized width height =>
    { f with
      mirror := f.mirror.resize width.toNat height.toNat
      restart :=
        f.restart.map fun (before, entered, kept) =>
          (before.resize width.toNat height.toNat, entered, kept)
      painting := true, matched := 0, scan := .ground }
  | _ => f

/-- Follow the session of `watched`, whose daemon admitted the watch with an `info` answer of
`fields`, as the person of a client of that session (`Client.run`): the client attaches as the watch
does (`Watched.mode`) over the connections `connect` gives, with no size of its own, as one that
takes the session's does, so that its daemon restarts it whenever the session's terminal changes
size (`Effect.restart`), and connects again each time its connection ends. The mirror is one
terminal throughout, which takes what the client tells of the session (`Following.hear`): on each
connection a repaint, after the CAN the client tells once the connection before ended inside a
sequence. After a read that brought output, outside a repaint, the follow asks for `info`, unless
an ask waits already, which the client asks again on a new connection, and once the answer comes,
outside a repaint, takes a look, which `onLook` hands the step: the mirror, the lines that left it
since the last look, for a history, the clipboard writes its program asked for since, for a table,
and whether the session ended, so that the look is the last, at the screen the output before the
ending left. The follow leaves once the watch closed for the follow numbered `number`, which
`woken` tells (`leaving`), and one that holds the watch no more attaches to nothing (`holds`). What
the watch found once it is over is what an attach finds of why its client ended
(`Client.Policy.attachFound`), `done` once the watch closed, but that a watch its daemon detached,
or told an exit status alone, finds `refused`, as it does when its daemon refuses it, which
`Watched.refused` says. -/
private def followOn (conn : Std.Mutex Shared) (id : Id) (number : Nat) (kind : Mirror)
    (onLook : Terminal.Vt.Vt → Log Line → List (Option Terminal.Mediation.Clip) → Bool → IO Unit)
    (watched : Api.Watched) (woken : UInt32) (fields : List (String × String))
    (connect : IO (Except Os.Connect.Failure UInt32)) : IO Api.Found := do
  let some cols := (fields.lookup "cols").bind String.toNat? | return .refused
  let some rows := (fields.lookup "rows").bind String.toNat? | return .refused
  unless ← conn.atomically (holds id number) do
    return .done
  let following ← IO.mkRef ({ mirror := Terminal.Vt.Vt.init cols rows } : Following)
  let look (over : Bool) : IO Unit := do
    let f ← following.get
    unless f.painting do
      onLook f.mirror f.left f.told over
      following.modify
          ({ · with
            left := {}, told := [] })
  let person : Linger.Session.Shell.Client.Person :=
    { connect := do
        let connected ← connect
        if connected.toOption.isSome then
          -- a connection begins with a repaint, outside any string the session's program writes
          following.modify
              ({ · with
                painting := true, matched := 0, scan := .ground, restart := none, repaint := #[] })
        return connected
      awaits := fun _ => do
        let f ← following.get
        return { fds := #[(woken, POLLIN)], ms := if f.dirty && !f.painting then some 0 else none }
      did := fun _ say => do
        if ← conn.atomically (watchClosed id number) then
          say .left
        else
          -- the answer to an ask that waits comes after the output that came since
          let asks ←
            following.modifyGet fun f =>
                if f.dirty && !f.painting then
                  (!f.asking,
                    { f with
                      dirty := false, asking := true })
                else (false, f)
          if asks then
            say .asked
      -- a watch types nothing: it says no size, so that its session offers it no line
      type := fun bytes => pure bytes.length
      -- the mirror takes all the session shows as it comes
      tell := fun messages _ => do
        for message in messages do
          if message == .done then
            following.modify ({ · with asking := false })
            unless ← conn.atomically (watchClosed id number) do
              look false
          else
            following.modify (·.hear kind message)
        return (Linger.Session.Wire.shown messages).length }
  let why ← Linger.Session.Shell.Client.run watched.mode 0 0 person
  match why with
  -- the daemon sends its last output before it tells the ending: the last look is at the screen
  -- that output left
  | .ended _ =>
    look true
  | .refused text =>
    watched.refused (Linger.Session.Shell.Client.replyText "watch refused" text)
  | _ =>
    pure ()
  return match why with
    | .detached => .refused
    | _ => Linger.App.client.attachFound why

/-- Follow the session `watched` leads to, as the follow numbered `number`, its mirror keeping its
output as `kind` says, each look as `onLook` hands it the step (`followOn`): over the connection its
daemon admitted the watch on, and then, each time one ends, over another (`Watched.again`), so that
the watch goes on whatever becomes of its session's worker. A history's watch ends with that worker,
finding `refused`: a new worker's repaint does not say how many rows entered the history, so the
watch could not report each once. What the watch found once it is over, and `done` once it closed
for that follow, though its daemon answers nothing (`leaving`). -/
private def follow (conn : Std.Mutex Shared) (id : Id) (number : Nat) (kind : Mirror)
    (onLook : Terminal.Vt.Vt → Log Line → List (Option Terminal.Mediation.Clip) → Bool → IO Unit)
    (watched : Api.Watched) : IO Api.Found :=
  leaving conn id number fun woken => do
    let connected ← watched.connect woken
    let closed ← conn.atomically (watchClosed id number)
    let some (fd, fields) := connected | return if closed then .done else .refused
    -- a connect that fails so is taken for the end of the session (`Client.queued`)
    let again : IO (Except Os.Connect.Failure UInt32) :=
      if kind matches .history then pure (.error .missing) else watched.again
    try
      Linger.Session.Shell.Client.beginningWith fd again
          (followOn conn id number kind onLook watched woken fields)
    catch _ =>
      pure .refused

/-- End the follow numbered `number` of the watch, the attach or the table `id`, which found `found`
and said `said`: while the follow holds it (`holds`), tell the step how it ended
(`Event.unwatched`), and count the follow over, which `hear` counted at the step that opened it
(`Shared.following`), with the controls that still wait for its session, which its end answered. It
steps the state and queues what the step writes, which the writer writes, and throws nothing, so
every follow that starts ends here. -/
private def unfollow (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (found : Api.Found) (said : Log String) : IO Unit := do
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.unwatched id found said)
      modify fun s => { s with following := s.following - 1 }
      reroom wake (·.parted number)
  wake.notifyAll

/-- The session a watch's, an attach's or a table's request names. -/
private def targetOf : Api.Request → String
  | .attach _ target _ => target
  | _ => ""

/-- Follow a watch of a screen, or of a history when `history`, of the session its request names,
as the follow numbered `number`, as `attach --read-only` connects to it (`Api.watch`), with what it
says kept for its result, then end the follow (`unfollow`). -/
private def followWatch (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (history : Bool) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  let env :=
    { env with say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text) }
  let found ←
    try
      Api.watch env (targetOf request)
          (follow conn id number (if history then .history else .screen)
            (fun mirror left _ _ => look conn wake id number mirror left))
    catch _ =>
      pure .unknown
  unfollow conn wake id number found (← said.get)

/-- The terminal of an attach's or a table's session, as far as its subscriber's key events are read
under it (`Here.becomes`). -/
private structure KeyTerminal where
  /-- Its modes; none before the session's first repaint was whole. -/
  modes : Option Terminal.Vt.Modes := none
  /-- Its size, its columns and then its rows. -/
  size : Nat × Nat := (0, 0)
  /-- The repaint that comes in, which changes neither of them before it is whole: the size it shows
  and how much of its end it matched (`splitRepaint`); none while none comes in. -/
  repaint : Option ((Nat × Nat) × Nat) := some ((0, 0), 0)

/-- The terminal once the session told its client `messages`, after which its parser is
`parser`. -/
private def KeyTerminal.told (t : KeyTerminal) (messages : List Linger.Session.Wire.Msg)
    (parser : Terminal.Vt.Parser) : KeyTerminal :=
  let t :=
    messages.foldl (init := t) fun t message =>
      match message, t.repaint with
      | .sized cols rows, _ => { t with repaint := some ((cols.toNat, rows.toNat), 0) }
      | .output bytes, some (size, matched) =>
        let (_, _, matched) := splitRepaint matched bytes
        if matched = Terminal.Render.syncEnd.length then
          { t with
            size, repaint := none }
        else { t with repaint := some (size, matched) }
      | _, _ => t
  if t.repaint.isNone then { t with modes := some parser.keyModes } else t

/-- **The typist of an attach or a table**, `id`, of the session `name`: type what waits for its
session's keyboard (`Room.typing`), one after another, as `send` types it (`types`), and answer each
control that awaits it as `send` is answered (`Here.answers`), while the follow numbered `number`
holds the attach or the table (`holds`). It waits for the session's program for as long as that
takes, and is over once it typed all and no more comes (`Shared.typists`), or once the connection
drained. -/
private def typist (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (name : String) (types : Api.Types) : IO Unit := do
  repeat
    let next ←
      conn.atomicallyOnce wake
          (do
            let s ← get
            return s.room.typing.any (·.number == number) || s.drained ||
                !s.typists.contains (number, true))
          (do
            let s ← get
            return if s.drained then none else s.room.typing.find? (·.number == number))
    let some { asker, bytes, .. } := next | break
    let quit := (← conn.atomically get).quit
    let (total, heard) ←
      try
        types quit.woken bytes
      catch err =>
        pure (bytes.length, .refused err.toString)
    let answer := Linger.App.Serve.here.answers name total heard
    conn.atomically do
        reroom wake (·.typed number)
        if let some asker := asker then
          if ← holds id number then
            discard <| stepShared wake (.replied id asker answer)
    wake.notifyAll
  conn.atomically (modify fun s => { s with typists := s.typists.filter (·.1 != number) })
  wake.notifyAll

/-- **Attach to the session `name` as its client** (`Client.run`), in `mode`, for the subscriber of
the attach or the table `id`, the follow numbered `number`, over the connections `connect` gives,
with no size of its own until the subscriber says one: why the attach ended. `told` hears what the
client tells its person, who has yet to take of it what waits for the connection's writer
(`State.waits`), none of a table's: the client hears that they took the rest as the writer takes its
turn (`Attach.Event.showed`), which wakes the loop while the client reads its session no further for
it (`Attach.Wants.hears`, `Shared.heldBack`). What is typed the typist's queue takes at once. Once
the client is over it holds nothing of either: the attach's end carries what still waits for the
subscriber (`Event.unwatched`), and its typist types on.

Of a session of this host, whose keyboard `types` types on, the loop does what each control the step
handed the session becomes (`Room.controls`, `Here.becomes`), in order, before it leaves: it answers
a size once the session took it, and what is typed, a control's or the line a resume offers, goes to
the attach's typist (`typist`), which answers it. Key events wait for the terminal they are read
under (`KeyTerminal`). A host's controls are its bridge's to say.

The attach is over once the step holds it no more, which `woken` tells (`leaving`), or once its
session ends it. When the session ended, or let nobody in, it waits for its typist, which then ends
soon, so that each control that the session's end overtook is answered as `send` would be, and
before the attach's end is told; else what was typed is typed on without it. It then parts, which
answers the controls that are left that their session did not (`Link.settle`), unless the session
let nobody in, when it may attach again (`Api.cmdAttach`). It throws the refusal when no thread can
start to type (`Os.Shell.dedicated`), having attached to nothing. -/
private def converseOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (woken : UInt32) (name : String) (connect : IO (Except Os.Connect.Failure UInt32))
    (mode : Linger.Session.Mode) (types : Option Api.Types)
    (told : List Linger.Session.Wire.Msg → IO Unit) : IO Linger.Session.Attach.End := do
  let waker ← Waker.new
  let terminal ← IO.mkRef ({} : KeyTerminal)
  -- the sizes that the session has yet to take, in order, each with the control that awaits it
  let sizes ← IO.mkRef ([] : List (Id × Nat × Nat))
  -- the request that awaits the control being said, if one does; the line a resume offers comes
  -- while none is said
  let saying ← IO.mkRef (none : Option Id)
  -- how many bytes the client showed its person that it has yet to hear they took
  let owed ← IO.mkRef 0
  -- how many of them still wait for the writer: none once the watch closed, whose end carries them
  let waiting : Std.AtomicT Shared IO Nat := do
    if ← watchClosed id number then
      return 0
    return min ((← get).state.waits id) (← owed.get)
  -- how many of them the writer took since the client last heard
  let took : Std.AtomicT Shared IO Nat := do
    let left ← waiting
    owed.modifyGet fun owes => (owes - left, left)
  let type (bytes : List UInt8) : IO Nat := do
    let asker ← saying.get
    conn.atomically (reroom wake (·.types { number, asker, bytes }))
    return bytes.length
  let done (asker : Id) : IO Unit := do
    conn.atomically do
        if ← holds id number then
          discard <| stepShared wake (.replied id asker (.ok (result .done {})))
    wake.notifyAll
  -- the first control that waits and can be said
  let next : Std.AtomicT Shared IO (Option Control) := do
    if types.isNone then
      return none
    let typable := (← terminal.get).modes.isSome
    return ((← get).room.controls.find? (·.number == number)).filter fun control =>
        typable || !control.handed.any (· matches .keys _)
  let hand (control : Control) (say : Linger.Session.Attach.Event → IO Unit) : IO Unit := do
    saying.set control.asker
    for handed in control.handed do
      let { modes, size, .. } ← terminal.get
      let events := Linger.App.Serve.here.becomes (modes.getD {}) size handed
      for event in events do
        -- a size that no request awaits asks for no word of it
        unless control.asker.isNone && event == .asked do
          say event
      match handed, control.asker with
      | .size cols rows, some asker =>
        sizes.modify (· ++ [(asker, cols.toNat, rows.toNat)])
      | .size cols rows, none =>
        terminal.modify ({ · with size := (cols.toNat, rows.toNat) })
      | _, asker =>
        -- key events that the terminal's modes give no bytes type nothing
        if events.all (· == .typed []) then
          asker.forM done
    saying.set none
    conn.atomically (reroom wake (·.said number))
  let person : Linger.Session.Shell.Client.Person :=
    { connect
      awaits := fun wants =>
        conn.atomically do
          -- a client that reads its session no further waits for the writer, which wakes it, unless
          -- the writer took some already, which the round then tells
          let owes ← owed.get
          let taken := decide ((← waiting) < owes)
          if !wants.hears && !taken && owes != 0 then
            modify fun s =>
                { s with heldBack := s.heldBack.filter (·.2.woken != waker.woken) ++ [(id, waker)] }
          return { fds := #[(woken, POLLIN), (waker.woken, POLLIN)],
                   ms := if !wants.hears && taken || (← next).isSome then some 0 else none }
      did := fun _ say => do
        waker.take
        let taken ← conn.atomically took
        if taken != 0 then
          say (.showed taken)
        repeat
          let (control, closed) ←
            conn.atomically do
                return (← next, ← watchClosed id number)
          if let some control := control then
            hand control say
          else
            if closed then
              say .left
            break
      type
      tell := fun messages parser => do
        terminal.modify (·.told messages parser)
        told messages
        for _ in messages.filter (· == .done) do
          if let (asker, size) :: rest← sizes.get then
            sizes.set rest
            terminal.modify ({ · with size })
            done asker
        owed.modify (· + (Linger.Session.Wire.shown messages).length)
        conn.atomically took
      settle := fun _ say => do
        let held ← owed.modifyGet fun owes => (owes, 0)
        if held != 0 then
          say (.showed held)
        return {} }
  -- no more comes for the typist
  let last : IO Unit := do
    conn.atomically
        (modify fun s =>
          { s with typists := s.typists.map fun (n, more) => (n, more && n != number) })
    wake.notifyAll
  try
    if let some types := types then
      conn.atomically
          (modify fun s =>
            { s with
              typists := s.typists ++ [(number, true)], takers := s.takers ++ [(number, waker)] })
      let typing := typist conn wake id number name types
      if let .error err← (Os.Shell.dedicated "serve's typist" typing).toBaseIO then
        conn.atomically (modify fun s => { s with typists := s.typists.filter (·.1 != number) })
        throw err
    let why ← Linger.Session.Shell.Client.run mode 0 0 person
    let ended := why matches .ended _
    if ended then
      repeat
        let some control ← conn.atomically next | break
        hand control fun
            | .typed bytes =>
              unless bytes.isEmpty do
                discard <| type bytes
            | _ => pure ()
    last
    if ended || why == .unanswered then
      conn.atomicallyOnce wake
          (return !(← get).typists.any (·.1 == number) || (← watchClosed id number)) (pure ())
    unless why == .unanswered do
      conn.atomically do
          if ← holds id number then
            discard <| stepShared wake (.parted id none)
      wake.notifyAll
    return why
  finally
    conn.atomically
        (modify fun s =>
          { s with
            takers := s.takers.filter (·.2.woken != waker.woken)
            heldBack := s.heldBack.filter (·.2.woken != waker.woken) })
    last
    waker.close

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
first read (`Event.read`) the screen's repaint (`repaintOf`), as its daemon would send it, which
answers the attach's request, read-only from then on (`Event.parted`), since nothing its subscriber
sends reaches a saved screen; with `hold`, keep it shown until the step holds the attach no more,
its subscriber having let it go or input having ended; all of it while the follow numbered `number`
holds the attach (`holds`). -/
private def showOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (vt : Terminal.Vt.Vt) (hold : Bool) : IO Unit := do
  let shown ← repaintOf vt
  conn.atomically do
      if ← holds id number then
        discard <| stepShared wake (.read id shown)
        discard <| stepShared wake (.parted id none)
  wake.notifyAll
  if hold then
    conn.atomicallyOnce wake (watchClosed id number) (pure ())

/-- Follow an attach or a table of the session its request names, as the follow numbered `number`,
as `attach` attaches to it (`Api.perform`), on the terminal `tty`, with what it says kept in `said`
for its result, then end the follow (`unfollow`). The terminal, and each wait of the attach's for
its session's daemon (`Api.Env.left`), are given the descriptor that tells them that the attach or
the table closed (`leaving`). A bridge to a host's session takes the controls the step hands that
session (`Api.Tty.asks`), and hands the step the host's answers (`Event.replied`) while the follow
holds the attach or the table, so that no answer of a bridge that is ending is taken for a control
of a later attach or table with the same id. -/
private def followWith (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (said : IO.Ref (Log String)) (request : Api.Request) (tty : UInt32 → Api.Tty) :
    IO Unit := do
  let env :=
    { env with say := fun s => said.modify (Linger.App.Serve.screen.push saidCap · s.text) }
  let found ←
    try
      leaving conn id number fun woken => do
          let waker ← Waker.new
          let asks : Linger.App.Remote.Asks :=
            { woken := waker.woken
              each := fun write => do
                waker.take
                repeat
                  let waits ←
                    conn.atomically (return (← get).room.controls.find? (·.number == number))
                  let some control := waits | break
                  write control.asker control.handed
                  conn.atomically (reroom wake (·.said number))
              replied := fun asker answer => do
                conn.atomically do
                    if ← holds id number then
                      discard <| stepShared wake (.replied id asker answer)
                wake.notifyAll }
          try
            let far := (targetHost (targetOf request)).isSome
            if far then
              conn.atomically (modify fun s => { s with takers := s.takers ++ [(number, waker)] })
            (·.found) <$>
                Api.perform
                  { env with
                    left := some woken,
                    tty := some { tty woken with asks := if far then some asks else none } }
                  request
          finally
            conn.atomically
                (modify fun s => { s with takers := s.takers.filter (·.2.woken != waker.woken) })
            waker.close
    catch _ =>
      pure .unknown
  unfollow conn wake id number found (← said.get)

/-- Follow an attach, `session/attach`, of the session its request names, as `attach` attaches to
it (`Api.perform`), on a terminal that is the attach's subscriber (`Api.Tty`), whose stream is what
an attach client writes of what its session tells it (`converseOn`, `Event.read`), with what it says
kept for its result, then tell the step how it ended (`Event.unwatched`). -/
private def followAttach (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  let told (messages : List Linger.Session.Wire.Msg) : IO Unit := do
    let shown := Linger.Session.Wire.shown messages
    unless shown.isEmpty do
      conn.atomically do
          if ← holds id number then
            discard <| stepShared wake (.read id shown)
      wake.notifyAll
  followWith env conn wake id number said request fun woken =>
      { attach := fun name reaches mode types _ =>
          converseOn conn wake id number woken name reaches.view mode types told
        view := fun _ vt hold => showOn conn wake id number vt hold }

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

/-- Wait until one of `fds` can be read, as the end a waker's loop polls can once it woke
(`Waker.wake`), for the hang bound at most (`Os.hangMs`): whether one could. -/
private def wokenWithin (fds : Array UInt32) : IO Bool := do
  let deadline := (← monotonicMs) + Os.hangMs
  repeat
    let now ← monotonicMs
    if deadline ≤ now then
      break
    let revents ← poll fds (fds.map fun _ => POLLIN) (Int32.ofNat (deadline - now))
    if revents.any (· != 0) then
      return true
  return false

/-- Attach to the session `name` as the client of the table `id`'s subscriber, as an attach does
(`converseOn`), and, for a local session, which a watch reaches as `mirror` says, once its daemon
let the table in, follow its screen as a watch does (`follow`), over a connection of its own, in the
table's mode, so that a table that types has its screen however many only look
(`Linger.Session.Peer.excess`): one with no size, which takes no part in the session's, and which
its daemon restarts at each size the session's terminal takes. A daemon that refuses that connection
refuses the table, whose client is told why. So no watch of the table's sees the session before the
table: a session that ends before its daemon let the table in was seen by none, so its daemon,
unless another client saw the ending, keeps its checkpoint, which the table looks at again
(`Api.cmdAttach`), and a detach, which closes every attached client, closes the table's connection
with its watch's. The table's client and its mirror each connect again when their connection ends,
so that the table goes on whatever becomes of its session's worker, a look waiting for the repaint
on the mirror's own connection. A table is its client and its mirror, and goes on while both do: a
mirror that is over while the table goes on, having given its session up as a client does
(`Attach.Ledger.ends`), and neither seen it end nor been refused, ends the table, refused, which
says what an attach that lost its session says (`Api.endSays`), as a daemon's refusal of the mirror
ends it, so that no table shows a screen that nothing watches. A mirror that had no connection when
its session ended gives it up so too, a connect that finds nothing being its session's end to it,
while the table's client is about to hear how the session ended: so the mirror first waits for the
table's conversation to end or its watch to close, for the hang bound at most (`wokenWithin`), woken
at once by either, after which it ends nothing. Each look is the
grid the mirror renders, drawn anew only in the rows the mirror holds otherwise than at the last
look, from the rows that look kept (`Table.look`), which is the grid `Table.render` draws whole
(`Table.look_exact`), with what passed since the last look, the history's edit since that look's
terminal, the whole history at the first, and the clipboard writes the mirror's mediator told
(`lookAt`); the looks keep those rows in a reference made on their own thread, so that the mirror's
rows it keeps are not marked as shared between threads, as a reference made before the thread starts
would mark them. When the session ended, the mirror's last look comes first, at the screen the
output before the ending left, and then the table parts, before it hears how the session ended, so
the table's last frame is of that screen, whatever the disk that holds its final screen does. The
table waits for that look until its mirror is over: one that has a connection hears the ending its
daemon tells every client, and one that has none is over once its next connect, within
`Client.askAgainMs`, finds nothing, so only a mirror whose connection a worker holds and tells
nothing, as a worker that a signal stopped right at the ending does, would keep the table from
parting; the table waits for the hang bound at most, and takes no look of its mirror after. Only a
mirror that did not see the session end, as one that reached the session's daemon too late, parts
with a look at the screen its program left, the name's final screen (`Watched.final`), with its
whole history, when it ended by itself, a table not answered yet answered by it; a kill leaves none.
A mirror for which no thread can start (`Os.Shell.dedicated`), or no wake be made (`Waker.new`),
looks at nothing, and the table throws the refusal, which its request finds. -/
private def tableOn (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (said : IO.Ref (Log String)) (woken : UInt32) (name : String)
    (reaches : Linger.Session.Shell.Client.Reaches) (mode : Linger.Session.Mode)
    (types : Option Api.Types) (mirror : Option Api.Watched) : IO Linger.Session.Attach.End := do
  -- the mirror's wakes, once it started: the one that tells it that the table's conversation is
  -- over, which it closes, and the one it tells that it is over itself, which the table closes
  let mirrored ← IO.mkRef (none : Option (Waker × Waker))
  -- whether the mirror saw its session end, its last look at the screen the ending left
  let seen ← IO.mkRef false
  -- whether the table's conversation is over, and whether the table takes no look of its mirror
  -- any more, each set under the connection's lock
  let conversed ← IO.mkRef false
  let parted ← IO.mkRef false
  let refuse (why : String) : Std.AtomicT Shared IO Unit := do
    said.modify (Linger.App.Serve.screen.push saidCap · why)
    if ← holds id number then
      discard <| stepShared wake (.unwatched id .refused (← said.get))
  let refused (why : String) : IO Unit := do
    conn.atomically (refuse why)
    wake.notifyAll
  -- a mirror that is over, having neither seen its session end nor been refused, ends its table,
  -- unless the table's conversation ends or its watch closes within the hang bound; a wait that
  -- cannot be made counts as one that passed
  let alone (over : Waker) : IO Unit := do
    unless ← seen.get do
      let ended ←
        try
          leaving conn id number fun closed => wokenWithin #[closed, over.woken]
        catch _ =>
          pure false
      unless ended do
        conn.atomically do
            unless (← conversed.get) || (← watchClosed id number) do
              refuse (Api.endSays name .lost)
        wake.notifyAll
  let watch (watched : Api.Watched) : IO Unit := do
    let over ← Waker.new
    let done ←
      try
        Waker.new
      catch err =>
        over.close
        throw err
    conn.atomically (modify fun s => { s with mirrors := s.mirrors + 1 })
    let looks : IO Unit := do
      let drawn ← IO.mkRef ([] : Table.Drawn)
      let last ← IO.mkRef (none : Option Terminal.Vt.Vt)
      try
        try
          discard <|
              follow conn id number .table
                (fun vt _ told ending => do
                  let grid ←
                    drawn.modifyGet fun kept =>
                        let (next, grid) := Table.look kept vt
                        (grid, next)
                  let prev ← last.swap (some vt)
                  -- a table that parted takes no look of its mirror, which then has not seen the
                  -- session end
                  conn.atomically do
                      unless ← parted.get do
                        if ← holds id number then
                          discard <| stepShared wake (.tabled id (lookAt grid prev vt told))
                        if ending then
                          seen.set true
                  wake.notifyAll)
                { watched with
                  mode, refused }
        catch _ =>
          pure ()
        alone over
      finally
        done.wake
        over.close
        conn.atomically (modify fun s => { s with mirrors := s.mirrors - 1 })
        wake.notifyAll
    match ← (Os.Shell.dedicated "serve's mirror" looks).toBaseIO with
    | .ok _ =>
      mirrored.set (some (over, done))
    | .error err =>
      over.close
      done.close
      conn.atomically (modify fun s => { s with mirrors := s.mirrors - 1 })
      wake.notifyAll
      throw err
  -- the first the session says lets the table in, which starts its mirror, once
  let told (_ : List Linger.Session.Wire.Msg) : IO Unit := do
    if let some watched := mirror then
      if (← mirrored.get).isNone then
        watch watched
  try
    let why ←
      try
        converseOn conn wake id number woken name reaches.view mode types told
      finally
        conn.atomically (conversed.set true)
        if let some (over, _)← mirrored.get then
          over.wake
    -- the daemon sends its last output to every client before it closes their connections: the
    -- mirror's last look is the screen the program left, which only a mirror that did not see the
    -- session end lacks
    if why matches .ended _ then
      if let some watched := mirror then
        if let some (_, done)← mirrored.get then
          discard <| wokenWithin #[done.woken]
        conn.atomically (parted.set true)
        let final ←
          if ← seen.get then
            pure none
          else
            watched.final
        tablePart conn wake id number
            (final.map fun vt => lookAt (Linger.App.Serve.screen.grid vt) none vt [])
    return why
  finally
    if let some (_, done)← mirrored.get then
      done.close

/-- Show a saved session's screen to the table `id`'s subscriber as the table's parting, with the
look at it, the grid it renders (`Table.render`) and its whole history (`lookAt`), as an attach
shows it (`showOn`), which answers the table's request, read-only, since nothing its subscriber
sends reaches a saved screen; with `hold`, keep it shown until the step holds the table no more,
its subscriber having let it go or input having ended. -/
private def tableShow (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id) (number : Nat)
    (vt : Terminal.Vt.Vt) (hold : Bool) : IO Unit := do
  tablePart conn wake id number (some (lookAt (Linger.App.Serve.screen.grid vt) none vt []))
  if hold then
    conn.atomicallyOnce wake (watchClosed id number) (pure ())

/-- Follow a table, `session/table`, of the session its request names, as `attach` attaches to it
(`Api.perform`), on a terminal whose looks are grids and what passed (`tableOn`, `tableShow`), a
remote session's those its host's table gives (`Api.Tty.looks`), with what it says kept for its
result, then tell the step how it ended (`Event.unwatched`). -/
private def followTable (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (id : Id)
    (number : Nat) (request : Api.Request) : IO Unit := do
  let said ← IO.mkRef ({} : Log String)
  followWith env conn wake id number said request fun woken =>
      { attach := fun name reaches mode types mirror =>
          tableOn conn wake id number said woken name reaches mode types mirror
        view := fun _ vt hold => tableShow conn wake id number vt hold
        looks := some (tableLook conn wake id number) }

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
private def Follow.of? : Watch → Option Follow
  | .asked history => some (.watch history)
  | .attaching .. => some .attach
  | .tabling .. => some .table
  | _ => none

/-- Perform a request as the command line does but as the client `client`, whose name a session it
starts records as its starter (`Api.Env.client`), with `bytes` for its standard input and what it
says kept for its result, and hand the step its result, for what `asker` names: the answer it found,
what it shows, how a session it found ended, and what it said. A watch's and an attach's requests,
and a table's, are followed instead, as the watch the step opened is (`followed`: its id, the
number the step that opened it gave its follow and what follows it, `Shared.followed`,
`Follow.of?`), their subscriptions answering them, and each follow ends counted over (`unfollow`). A
`sessions/subscribe`'s listing is the table its subscriber first holds, and starts the sampler when
none runs (`Shared.unsampled`); a sampler for which no thread can start (`Os.Shell.dedicated`) is
said on `env`'s standard error, and a later answer starts it again. -/
private def answer (env : Api.Env) (conn : Std.Mutex Shared) (wake : Std.Condvar) (asker : Asker)
    (request : Api.Request) (bytes : List UInt8) (client : String)
    (followed : Option (Id × Nat × Follow)) : IO Unit := do
  let env := { env with client }
  let tell := env.say
  if let some (id, number, follow) := followed then
    match follow with
    | .watch history =>
      followWatch env conn wake id number history request
    | .attach =>
      followAttach env conn wake id number request
    | .table =>
      followTable env conn wake id number request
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
  let quit ← Waker.new
  let conn ← Std.Mutex.new ({ quiet := ← monotonicMs, quit } : Shared)
  let wake ← Std.Condvar.new
  match ← (Os.Shell.dedicated "serve's writer" (writer emit conn wake)).toBaseIO with
  | .ok writing =>
    return { conn, wake, writing }
  | .error err =>
    quit.close
    throw err

/-- Answer the request `asker` names as one that found what a request finds when no thread can
start for it, linger's own failure (`cli.noThread`), saying why, `err`: of a watch, an attach or a
table, `followed`, the follow counted for it ends so (`unfollow`). -/
private def Machine.unanswered (m : Machine) (asker : Asker) (followed : Option (Id × Nat × Follow))
    (err : IO.Error) : BaseIO Unit := do
  let said := Linger.App.Serve.screen.push saidCap ({} : Log String) err.toString
  let found := Linger.App.cli.noThread
  let ending : IO Unit :=
    match followed with
    | some (id, number, _) => unfollow m.conn m.wake id number found said
    | none => do
      m.conn.atomically do
          discard <| stepShared m.wake (.answered asker found (shows .nothing found said))
      m.wake.notifyAll
  discard <| ending.toBaseIO

/-- Whether whoever writes what `fd` reads hung up, as a client of `serve`'s that is gone does. -/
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
linger failed (`Machine.unanswered`). -/
private def Machine.hear (env : Api.Env) (m : Machine)
    (read : Except ExactJSON.ReadError ExactJSON.Value) : IO Unit := do
  -- the room is read under the lock of the step that hears the line
  let performs ←
    m.conn.atomicallyOnce m.wake (return (← get).free)
        (do
          if (← get).room.broken then
            return []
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
                  | some number, some follow => some (id, number, follow)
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

/-- Whether an attach or a table awaits its session's answer to a control (`Link.settle`). -/
private def awaits (s : State) : Bool := s.watches.any fun (_, w) => w.link?.any (!·.settle.isEmpty)

/-- Whether a watch, an attach or a table the connection holds waits for the answer of its request,
which its follow gives (`Follow.of?`, `Watch.Unanswered`). -/
private def asking (s : State) : Bool := s.watches.any fun (_, w) => (Follow.of? w).isSome

/-- End the machine once its input ended, which the step hears first (`Event.ended`). Once every
line it read was answered, its lines waiting on no ticket and no listing (`awaiting`), every watch,
attach and table it holds answered (`asking`), every control answered, and what each says or types
in its session said and typed (`Room.controls`, `Room.typing`), or `Client.replySilenceMs` after
input ended, when each attach and table that still awaits an answer parts, which answers it that
none came (`Link.settle`), it is ending: it wakes each follow and each table's mirror to let its
connections go (`leaving`), and each follow tells the step how it ended, which writes its end
(`unfollow`). Once it holds no watch, no follow runs, nothing waits to be typed, or the silence
passed, and no message waits, it has drained, and the writer, which wrote every message, stops, as
does what still waits, a typist for its program or the silence timer (`Shared.quit`); then it waits
for every thread it started: `done`, or `refused` when its output failed or closed first, which ends
the waits for the answers and for the drain. When no thread can start to time the silence
(`Os.Shell.dedicated`), it passed at once, which it says on `env`'s standard error. -/
private def Machine.finish (m : Machine) (env : Api.Env) : IO Api.Found := do
  discard <| m.conn.atomically (stepShared m.wake .ended)
  let { quit, following, room, .. } ← m.conn.atomically get
  -- every watch the connection holds is followed, and every control waits for one that is
  let timing : Option (Task (Except IO.Error Unit)) ←
    if following == 0 && room.typing.isEmpty then
      pure none
    else
      let silenced : IO Unit := do
        m.conn.atomically (modify fun s => { s with silent := true })
        m.wake.notifyAll
      let timer : IO Unit := do
        discard <| poll #[quit.woken] #[POLLIN] Linger.Session.Shell.Client.replySilenceMs
        silenced
      match ← (Os.Shell.dedicated "serve's silence timer" timer).toBaseIO with
      | .ok timing =>
        pure (some timing)
      | .error err =>
        silenced
        env.say { text := err.toString }
        pure none
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        let answered :=
          awaiting Linger.App.Serve.impl.lines Linger.App.Serve.impl.listings s.state == 0 &&
            !asking s.state
        let settled := s.room.broken || !awaits s.state
        return (s.room.broken || answered) &&
            (s.silent || settled && s.room.controls.isEmpty && s.room.typing.isEmpty))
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
        return s.following == 0 && (s.silent || s.room.typing.isEmpty) &&
            (s.room.broken || s.state.watches.isEmpty && s.room.outbox.isEmpty))
      (modify fun s => { s with drained := true })
  m.wake.notifyAll
  quit.wake
  discard <| IO.wait m.writing
  m.conn.atomicallyOnce m.wake
      (do
        let s ← get
        return !s.sampling && s.following == 0 && s.mirrors == 0 && s.typists.isEmpty)
      (pure ())
  if let some timing := timing then
    discard <| IO.wait timing
  quit.close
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
