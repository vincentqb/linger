module

import Os.CoreCode.Write
import Os.WorldCode
import Std.Sync.Mutex
public import Linger.Session.CoreCode.Attach -- shake: keep (compiling `run` unfolds `attach.S`)
import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreCode.Wire -- shake: keep (the compiler unfolds `wire.D` publicly)
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Vt
import Linger.Os.CoreCode.Env
import Terminal.CoreCode.Replay
import Terminal.CoreCode.Title
import Terminal.CoreCode.Render
import Linger.Target.CoreCode.Remote
import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.Status
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Paths

public section

/-! # Linger.Session.Shell.Client — attach and one-shot conversations

What a session's client does, `Linger.Session.attach` says: what it types and tells whoever
attached, what goes on its connection to the session's worker, and when it connects again, so that
it goes on whatever becomes of that worker (`attach_goes_on`). `run` is the loop that does it, for
a `Person`, whoever attached, and `attach` runs it for the one at this process's terminal: raw mode,
the bytes of stdin (watching for the detach key), the session's `output` on stdout, the terminal's
size (checked each round), and a report that tells detach, the program's end, a saved session, a
refusal, a lost connection and a signal that ended it apart. What they type goes, as it is, on a
line of the client's own to the session's keyboard, whose holder gives it to the program, so that no
worker stands between them. SIGTERM, SIGHUP and SIGINT (`Os.Shell.handbackSignals`) end it as a
detach does, handing the terminal back first, and it reports which of them came.

The loop waits for nothing its person has yet to take. What it shows them waits in the client and
goes to their terminal as that takes it, so that a terminal that takes nothing holds up nothing they
type, and what it reads next is its machine's to say (`Session.attach.wants`): what they type, while
the session's keyboard has taken enough of it, and its connection, while they have taken enough of
what it showed them. Once it is over it gives the keyboard the machine's `patience` to take what it
holds, and ends; where the session ended it gives their terminal as long, to take the last of what
the session showed, and where they left, or the attach ended otherwise, it drops what they have yet
to take (`Attach.End.shows`).

Detach key: `ctrl-\`, as a terminal sends it by default (0x1C), with xterm's `modifyOtherKeys`
(`CSI 27;5;92~`) or under the kitty keyboard protocol (`CSI 92;5u`, pressed or repeated); set
`LINGER_NO_DETACH_KEY` to disable it for writable attach.
-/

namespace Linger.Session.Shell.Client

open Os.Shell
open Linger.Session.Wire (Msg Decoder)
open Linger.Session.Buf (Buf)

/-- Connect once to the socket at `path`, one of a session's (`Paths`), nonblocking: the connected
descriptor, which stays nonblocking, its caller owning each wait on it, or why none connected
(`Os.Connect.Failure`), which the attempt reports at once while a live listener's queue of
connections is full, so a caller reads a failure as the process reads a look whose connect failed
(`Process.unreached`), never as proof of absence. -/
private def connectTo (path : String) : IO (Except Os.Connect.Failure UInt32) := do
  let connected ← unixConnect path true
  if let .ok fd := connected then
    try
      Paths.checkSpelling path
    catch err =>
      close fd
      throw err
  return connected

/-- Connect once to the socket of the session with ID `id` (`connectTo`), where its worker answers.
-/
def reach (id : String) : IO (Except Os.Connect.Failure UInt32) := do
  connectTo (← Paths.socketPath id)

/-- Open a line on the keyboard of the session with ID `id` (`connectTo`): its holder gives the
program what is written there, as it is. -/
def openLine (id : String) : IO (Except Os.Connect.Failure UInt32) := do
  connectTo (← Paths.keysPath id)

/-- Whether a connect that failed so is tried again, the session's queue of connections being full
(`Process.again`), and else nothing there takes one. -/
def queued (failure : Os.Connect.Failure) : Bool :=
  Linger.Session.process.again (Linger.Session.process.unreached failure)

/-- **Knock at a session's keyboard**: open a line there as `opening` does, one try, and close it at
once, with nothing typed. The session's holder, which takes it, asks a worker that owes it nothing
for a round and ends one that hangs (`Hold.nudge`). A knock neither fails nor waits: a keyboard that
is full, one that is not there and a path that cannot be built are nothing. -/
def knock (opening : IO (Except Os.Connect.Failure UInt32)) : IO Unit := do
  if let .ok (.ok fd)← opening.toBaseIO then
    discard <| (close fd).toBaseIO

/-- The knocks of whoever begins at the time `now` to hear nothing of a session's worker: how many
came since, none, and when the first is due, as the process's `knocks` says. -/
def unknocked (now : Nat) : Nat × Nat := (0, now + Linger.Session.process.knocks 0)

/-- Knock with `opening` (`knock`) once the knock that `knocks` holds is due at the time `now`, the
next then due as the process's `knocks` says of how many came before it. -/
def knockDue (knocks : IO.Ref (Nat × Nat)) (now : Nat)
    (opening : IO (Except Os.Connect.Failure UInt32)) : IO Unit := do
  let (knocked, due) ← knocks.get
  if due ≤ now then
    knocks.set (knocked + 1, now + Linger.Session.process.knocks (knocked + 1))
    knock opening

/-- **How a command waits for its session's daemon.** A wait has no time of its own, since a loaded
host slows a daemon's answer and never changes it (`Start.asksAgain`): it lasts until the daemon
answers or goes. It tells whoever waits, once, that the daemon says nothing, it knocks at the
session's keyboard while the daemon does (`knock`), so that a worker that hangs keeps it no longer
than its holder waits for one, and it ends before the daemon says anything only when its caller
bounds it or whoever asked has left. -/
structure Waiting where
  /-- When it tells that the daemon says nothing, on the monotonic clock: none once it told, and for
  a wait that tells nothing. -/
  due : IO.Ref (Option Nat)
  /-- How long, in milliseconds, the daemon says nothing before the wait tells it. -/
  quiet : Nat := 0
  /-- Tell whoever waits that the daemon says nothing. -/
  tell : IO Unit := pure ()
  /-- When the wait ends though the daemon said nothing, on the monotonic clock, for one its caller
  bounds. -/
  stopAt : Option Nat := none
  /-- A descriptor that can be read once whoever asked has left, which ends the wait and which
  nothing reads: `serve`'s of a watch that closed. -/
  left : Option UInt32 := none
  /-- The ID of the session whose daemon it waits for, at whose keyboard it knocks: none for a wait
  that knocks nowhere, as one for no session of this host. -/
  id : Option String := none
  /-- How many times it knocked since the daemon last said something, and when it knocks next, on
  the monotonic clock (`unknocked`, `knockDue`). -/
  knocks : IO.Ref (Nat × Nat)

/-- A wait that tells nothing, until `stopAt` when that is given and else for as long as it takes,
which knocks at the keyboard of the session with ID `id` when one is given. -/
def Waiting.quietly (stopAt : Option Nat) (id : Option String := none) : IO Waiting := do
  return { due := ← IO.mkRef none, stopAt, id, knocks := ← IO.mkRef (unknocked (← monotonicMs)) }

/-- Count from now how long the daemon says nothing, as when a wait begins and each time the daemon
said something: a wait that has not told what it tells tells it `quiet` from now, and it knocks as
one that begins now. -/
def Waiting.renew (w : Waiting) : IO Unit := do
  let now ← monotonicMs
  w.due.modify (·.map fun _ => now + w.quiet)
  w.knocks.set (unknocked now)

/-- Tell what `w` tells when it is due, knock when that is due and `w` has not ended (`knockDue`),
and then how long, in milliseconds, until `w` is due to tell, to knock or to end: none for a wait
that the daemon alone ends. -/
private def Waiting.next (w : Waiting) : IO (Option Nat) := do
  let now ← monotonicMs
  if (← w.due.get).any (· ≤ now) then
    w.due.set none
    w.tell
  let mut knocksAt := none
  if let some id := w.id then
    if w.stopAt.all (now < ·) then
      knockDue w.knocks now (openLine id)
    knocksAt := some (← w.knocks.get).2
  return ((← w.due.get).toList ++ w.stopAt.toList ++ knocksAt.toList).min?.map (· - now)

/-- Wait until `event` is ready on the connection `fd`, or its peer closed it: whether it is, looked
at once more as the wait ends, `false` when `w` ended first. -/
def Waiting.ready (w : Waiting) (fd event : UInt32) : IO Bool := do
  let fds := #[fd] ++ w.left.toArray
  let events := #[event] ++ w.left.toArray.map fun _ => POLLIN
  repeat
    let left := (← w.next).map fun ms => Int32.ofNat (min ms 0x7FFFFFFF)
    let revs ← poll fds events (left.getD (-1))
    if (revs[0]?.getD 0) != 0 then
      return true
    if (revs[1]?.getD 0) != 0 || w.stopAt.any (· ≤ (← monotonicMs)) then
      return false
  return false

/-- How long, in milliseconds, before a daemon that a look told nothing of is asked again
(`Process.again`), by a command that waits for it (`Waiting.again`) and by a listing: a cadence,
which decides nothing. -/
def askAgainMs : Nat := 20

/-- Pause for `askAgainMs` before a daemon that a look told nothing of is asked again: whether to
ask it, `false` once `w` ended. -/
def Waiting.again (w : Waiting) : IO Bool := do
  let left := min askAgainMs ((← w.next).getD askAgainMs)
  let gone ← poll w.left.toArray (w.left.toArray.map fun _ => POLLIN) (Int32.ofNat left)
  return gone.all (· == 0) && w.stopAt.all ((← monotonicMs) < ·)

/-- How a session ended, as its daemon reported it. -/
inductive Ending where
  /-- The daemon said how the program ended. -/
  | outcome (outcome : Linger.Session.Outcome)
  /-- The daemon said that this signal stopped it and that it saved the session. -/
  | saved (signal : UInt8)
  deriving Repr, Inhabited

/-- The ending in words: the exit status, the signal that killed the program, that linger did
not see how it ended, or the signal that stopped the daemon, which saved the session. -/
def Ending.describe : Ending → String
  | .outcome (.exited code) => s!"status {code}"
  | .outcome (.signaled signal) => s!"killed by signal {signal}"
  | .outcome .unknown => "outcome unknown"
  | .saved signal => s!"saved: signal {signal} stopped its daemon"

/-- How a request/reply conversation ended. Messages stay data until the CLI
chooses an exit status and diagnostic; a refusal or transport loss cannot collapse
into ordinary completion. -/
inductive Drained where
  /-- The daemon completed the request with `done`. -/
  | done
  /-- The session's program ended this way. -/
  | exited (ending : Ending)
  /-- The daemon refused the request; `why` is its reason, made safe for stderr. -/
  | refused (why : String)
  /-- The socket closed or its framing became invalid before an outcome. -/
  | lost (why : String)
  /-- The wait ended before the daemon said it all: its caller's deadline passed, or whoever asked
  has left (`Waiting`). -/
  | silent

/-- Untrusted daemon text made safe for stderr. -/
def replyText (fallback : String) (bytes : List UInt8) : String :=
  Linger.Target.Remote.scrub (String.fromUTF8? (ByteArray.mk bytes.toArray) |>.getD fallback)

/-- How long `serve`, its client gone, gives an output that takes nothing, and what its follows
await once its input ended: the process's `replyMs`, the hang bound (`patient`). -/
def replySilenceMs : Int32 := Int32.ofNat Linger.Session.process.replyMs

/-- Read frames until the daemon closes or, with `untilDone`, says `done`, waiting for each as
`waiting` waits, `silent` once it ended first. Output payloads stream to `sink` as they come
(`capture` is such a stream), and each read of a reply that keeps coming renews the wait, which
tells only that a daemon says nothing. -/
private def drainReplies (fd : UInt32) (untilDone : Bool) (sink : ByteArray → IO Unit)
    (waiting : Waiting) : IO Drained := do
  let mut dec : Decoder := Linger.Session.wire.start
  waiting.renew
  repeat
    unless ← waiting.ready fd POLLIN do
      return .silent
    -- a daemon that stopped accepting resets the connection rather than closing it
    let received ←
      try
        read fd 65536
      catch _ =>
        pure none
    match received with
    | none =>
      return .lost "connection lost"
    | some bs =>
      if bs.isEmpty then
        continue
      waiting.renew
      let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
      dec := dec'
      if Linger.Session.wire.failed dec then
        return .lost "invalid response from daemon"
      for m in msgs do
        match m with
        | .output payload | .infoReply payload =>
          sink (ByteArray.mk payload.toArray)
        | .ended outcome =>
          return .exited (.outcome outcome)
        | .saved signal =>
          return .exited (.saved signal)
        | .done =>
          if untilDone then
            return .done
        | .err msg =>
          return .refused (replyText "request refused" msg)
        | _ =>
          pure ()

/-- Write `bytes` on the nonblocking connection `fd`, attempt after attempt as `Os.Write.next`
decides after each, waiting as `waiting` waits each time the connection is full, as a stopped
daemon's is once its buffer is: `none` once every byte is written, and otherwise how the
conversation ended, `.lost` once its reader is gone and `.silent` once the wait ended first. -/
private def writeWithin (fd : UInt32) (bytes : ByteArray) (waiting : Waiting) :
    IO (Option Drained) := do
  let mut off : Nat := 0
  waiting.renew
  repeat
    -- a daemon that stopped accepting resets the connection, so the bytes cannot be sent
    let wrote ←
      try
        write fd bytes (USize.ofNat off)
      catch _ =>
        pure .gone
    match Os.Write.next bytes.size off wrote with
    | .write to =>
      off := to
      waiting.renew
    | .await =>
      unless ← waiting.ready fd POLLOUT do
        return some .silent
    | .done =>
      return none
    | .gone =>
      return some (.lost "connection lost")
  return none

/-- Write `m`'s complete frame on the nonblocking connection `fd` as `writeWithin` writes it, for at
most the process's `replyMs`: a frame that begins a conversation, whose connection has room for it.
Throws when the peer is gone, when it did not take the frame in that time and when the write fails.
-/
def sendMsg (fd : UInt32) (m : Msg) : IO Unit := do
  let waiting ← Waiting.quietly (some ((← monotonicMs) + Linger.Session.process.replyMs))
  let frame := ByteArray.mk (Linger.Session.wire.encode m).toArray
  if let some ended← writeWithin fd frame waiting then
    match ended with
    | .lost why =>
      throw (IO.userError why)
    | _ =>
      throw (IO.userError "the daemon took nothing written to it in time")

/-- What the holder says on the line `fd` of its session's keyboard as it closes it, how many of the
bytes typed there the program was given, waiting for it as `waiting` waits: none of a line that ended
before it said so. -/
private def lineCount (fd : UInt32) (waiting : Waiting) : IO (Option Nat) := do
  let mut said := ByteArray.empty
  waiting.renew
  repeat
    unless ← waiting.ready fd POLLIN do
      return none
    let some more := (← (read fd 64).toBaseIO).toOption.join | return none
    said := said ++ more
    if let some count := Session.talk.answered said then
      return some count
  return none

/-- **Type on the line `fd` of a session's keyboard**, which its opener closes, `text`, or, with none,
standard input as it comes, as the line takes it, and then no more (`Os.Shell.shutWrite`): how many
bytes that was, and how many of them the holder says that the program was given, none of a line that
ended before it said so. It waits for the holder to take the bytes and to say that as `waiting`
waits, and for standard input with no timeout, reading it only once the line took what came before.

A line that closes earlier is one whose program ended, or, with no count, whose holder did: one on
which every byte that came was typed leaves the verdict to what standard input does next, whose end
leaves the program given all that came, and one more byte does not. -/
def typeOn (fd : UInt32) (text : Option ByteArray) (waiting : Waiting) : IO (Nat × Option Nat) := do
  -- what the holder said of a line that closed, once it did
  let type (bytes : ByteArray) : IO (Option (Option Nat)) := do
    if (← writeWithin fd bytes waiting).isNone then
      return none
    return some (← lineCount fd waiting)
  let mut total := 0
  let mut closed : Option (Option Nat) := none
  if let some bytes := text then
    total := bytes.size
    closed ← type bytes
  else
    while closed.all (· == some total) do
      let line := if closed.isNone then fd else closedFd
      let revs ← poll #[stdinFd, line] #[POLLIN, POLLIN] (-1)
      if revs[1]! != 0 then
        closed := some (← lineCount fd waiting)
      else if revs[0]! != 0 then
        let some bytes ← read stdinFd 65536 | break
        total := total + bytes.size
        if closed.isNone then
          closed ← type bytes
  if let some count := closed then
    return (total, count)
  -- a line that closed meanwhile takes no end, as macOS says, and has its count to read
  discard <| (shutWrite fd).toBaseIO
  return (total, ← lineCount fd waiting)

/-- Send `m` on the nonblocking connection `fd`, on which its daemon answered `info`
(`Inventory.meet`), and read its replies, the output they carry going to `sink`, waiting for the
daemon as `waiting` waits (`writeWithin`, `drainReplies`): how the conversation ended. The caller
keeps the connection and closes it. -/
def oneShotOn (fd : UInt32) (m : Msg) (sink : ByteArray → IO Unit) (waiting : Waiting)
    (untilDone : Bool := true) : IO Drained := do
  let frame := ByteArray.mk (Linger.Session.wire.encode m).toArray
  if let some ended← writeWithin fd frame waiting then
    return ended
  drainReplies fd untilDone sink waiting

/-- Wait, as `waiting` waits, until the daemon closes the connection `fd`, passing over what it
still says there, or until the wait ends: a daemon closes each connection it still has as it gives
its session's name up. -/
def awaitClosed (fd : UInt32) (waiting : Waiting) : IO Unit := do
  repeat
    unless ← waiting.ready fd POLLIN do
      return
    -- a daemon that ends with bytes of the connection unread resets it rather than closing it
    match ← (read fd 65536).toBaseIO with
    | .ok (some _) =>
      continue
    | _ =>
      return

/-! ## A session's client

Whoever attaches to a session is one client, and `run` is its one loop, which does what
`Linger.Session.attach` says (`attach_goes_on`). The loop knows nothing of a terminal: whoever it
serves is a `Person`, the one at this process's terminal (`attach`) or another. -/

/-- What `rest` has yet to give its descriptor once `bytes` follow, none of which it drops. -/
private def owing (rest : Buf) (bytes : ByteArray) : Buf :=
  (Session.queue.offer (Session.queue.owed rest + bytes.size) rest bytes).1

/-- Write what the nonblocking `fd` takes of `rest` at once, attempt after attempt, each from where
the last one stopped, as `Os.Write.next` decides after each: what it has yet to take, and whether
its reader is gone. -/
private def writeSome (fd : UInt32) (rest : Buf) : IO (Buf × Bool) := do
  let bytes := Session.queue.pending rest
  let mut taken := 0
  repeat
    -- a daemon that stopped accepting resets the connection, so the bytes cannot be sent
    let wrote ←
      try
        write fd bytes (USize.ofNat taken)
      catch _ =>
        pure .gone
    match Os.Write.next bytes.size taken wrote with
    | .write to =>
      taken := to
    | .done =>
      return (Session.queue.empty, false)
    | .await =>
      return (Session.queue.advance rest taken, false)
    | .gone =>
      return (Session.queue.advance rest taken, true)
  return (rest, false)

/-- What whoever attached waits for in a round of their client's loop, beside its connection
(`Person.awaits`, `Person.settle`). -/
structure Awaits where
  /-- Descriptors, each with the events it waits for there (`Os.Shell.poll`). -/
  fds : Array (UInt32 × UInt32) := #[]
  /-- At most how long, in milliseconds: none for as long as it takes. -/
  ms : Option Nat := none

/-- **Whoever attaches to a session**, as their client's loop meets them (`run`). The loop calls
these one at a time, on its own thread, and does nothing else until each returns, so that none of
them waits for anything: not for the session, and not for what they take of what the client types
and shows, which each of them takes as it comes or holds and says once it is taken. -/
structure Person where
  /-- Connect to the session's worker, one try: the connection, nonblocking, which the loop then
  owns, or why there is none, which the loop tries again when it is `queued`, once what `awaits`
  waits for came or after `askAgainMs`, and else takes for the end of the session. -/
  connect : IO (Except Os.Connect.Failure UInt32)
  /-- What they wait for next, given what the client waits for (`Session.attach.wants`): of what
  they type they give it `keys` bytes at most at once, and none of it at 0. -/
  awaits : Attach.Wants → IO Awaits
  /-- Say what they did, each event of it done before the call that says it returns: what they
  typed, the size of their terminal, that they ask or that they left, and what the session's
  keyboard and they took since of what the client typed and showed (`Event.keyed`, `Event.unkeyed`,
  `Event.showed`). The array is what a look found of the descriptors `awaits` gave last, in their
  order (`Os.Shell.poll`). -/
  did : Array UInt32 → (Attach.Event → IO Unit) → IO Unit
  /-- Type these bytes on the session's keyboard, after those before them, none of which the loop
  keeps: how many of them the keyboard took at once. -/
  type : List UInt8 → IO Nat
  /-- Tell them these messages of the session's, in order, given what their terminal's parser came
  to once it was told them (`Session.attach.seen`): how many of the bytes these show
  (`Wire.shown`) they took at once. -/
  tell : List Msg → Terminal.Vt.Parser → IO Nat
  /-- Drop what they have yet to take of what they were told: the client is over for a reason that
  shows them no more of it (`Attach.End.shows`), and its leaving waits for none of it. Nothing for
  one whose `settle` holds none of it once the client is over, as a mirror, which takes all it is
  told as it comes, and `serve`'s subscriber, for whom its connection keeps what it has yet to
  write. -/
  drop : IO Unit := pure ()
  /-- Once the client is over and holds what the session's keyboard or they have yet to take: say
  what they took since, given what a look found of the descriptors this gave last, none at first,
  and what they wait for to take more. -/
  settle : Array UInt32 → (Attach.Event → IO Unit) → IO Awaits := fun _ _ => pure {}

/-- **The loop of a session's client**: attach for `person`, in `mode`, from a terminal of `cols`
columns and `rows` rows, and do what `Linger.Session.attach` says at all that becomes of the attach,
until it is over and holds nothing more for anyone, or its leaving is late: why it is over.

In each round it connects, while it has no connection; gives its connection what it takes of what
the client has to say there; waits for what `person` waits for and, while the client reads it
(`Attach.Wants.hears`), for the connection; and tells the machine what `person` did before what the
connection brought, so that the line a resume offers is typed only where nothing was typed before it
came. What the machine has it type or tell goes to `person` at once, who never waits, and what the
keyboard and they took of it at once the machine hears then, so that no connection, no worker that
stopped or ended at the other end of one and no terminal that takes nothing holds up what they type
on the session's keyboard.

It closes its connection once the client is over, has `person` drop what they have yet to take
unless the session ended (`Attach.End.shows`, `Person.drop`), and goes on while the client stays
(`Attach.Wants.stays`), for what the keyboard and, where the session ended, `person` take of what it
holds (`Person.settle`), until the machine's `patience` after it was over, when it tells the machine
that its leaving is late, which ends it. -/
def run (mode : Linger.Session.Mode) (cols rows : UInt32) (person : Person) : IO Attach.End := do
  let client ← IO.mkRef (Session.attach.start mode cols rows)
  let over ← IO.mkRef (none : Option Attach.End)
  let connection ← IO.mkRef (none : Option UInt32)
  -- what the connection has yet to take of the frame it took a part of, which nothing goes before
  let begun ← IO.mkRef (none : Option Buf)
  let step (e : Attach.Event) : IO Unit := do
    let effects ← client.modifyGet fun c => (Session.attach.step c e).swap
    let told :=
      effects.filterMap fun
        | .tell m => some m
        | _ => none
    let mut showed := 0
    unless told.isEmpty do
      showed ← person.tell told (Session.attach.seen (← client.get))
    let mut keyed := 0
    for effect in effects do
      match effect with
      | .type bytes =>
        keyed := keyed + (← person.type bytes)
      | .over why =>
        over.set (some why)
        -- the session hears at once that its client is gone, however long its leaving takes
        if let some fd← connection.modifyGet (·, none) then
          close fd
        -- only a session's end still shows them what they have yet to take
        unless why.shows do
          person.drop
      -- the round after connects, since the client has no connection then
      | .tell _ | .connect =>
        pure ()
    -- what they and the keyboard took at once of what the event had the client show and type
    if showed != 0 then
      client.modify fun c => (Session.attach.step c (.showed showed)).1
    if keyed != 0 then
      client.modify fun c => (Session.attach.step c (.keyed keyed)).1
  -- give the connection `fd` what it takes of what waits for it: itself while some waits yet
  let push (fd : UInt32) : IO (Option UInt32) := do
    repeat
      let part ← begun.get
      let waits := Session.attach.waits (← client.get)
      let says := if part.isSome then none else waits.head?
      let frame (m : Msg) := owing Session.queue.empty (Linger.Session.wire.encode m).toByteArray
      let some next := part <|> says.map frame | return none
      let (rest, gone) ← writeSome fd next
      let left := Session.queue.owed rest
      if left < Session.queue.owed next then
        if says.isSome then
          step .took
        begun.set (if left > 0 then some rest else none)
      -- reading the connection finds its end
      if gone then
        return none
      if left > 0 then
        return some fd
    return none
  try
    while (← over.get).isNone do
      if (← connection.get).isNone then
        match ← person.connect with
        | .ok fd =>
          connection.set (some fd)
          step .joined
        | .error failure =>
          unless queued failure do
            step .gone
            continue
      let fd ← connection.get
      let waits ← fd.bindM push
      let wants := Session.attach.wants (← client.get)
      let reads := wants.hears
      let { fds := theirs, ms } ← person.awaits wants
      let ms := (ms.toList ++ if fd.isNone then [askAgainMs] else []).min?
      let timeout := (ms.map fun ms => Int32.ofNat (min ms 0x7FFFFFFF)).getD (-1)
      let events := (if reads then POLLIN else 0) ||| (if waits.isSome then POLLOUT else 0)
      let ours := if events == 0 then closedFd else fd.getD closedFd
      let fds := theirs.map (·.1)
      let evts := theirs.map (·.2)
      let revs ← poll (fds.push ours) (evts.push events) timeout
      let brought : Option (Option ByteArray) ←
        if reads && revs.back! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          -- a daemon that stopped accepting resets the connection rather than closing it
          pure (some (← (read (fd.getD closedFd) 65536).toBaseIO).toOption.join)
        else
          pure none
      let mut done := revs.pop
      -- all they did before the connection brought that is told before it
      if brought.isSome then
        done ← poll fds evts 0
      person.did done step
      match brought with
      | none =>
        pure ()
      | some (some bytes) =>
        unless bytes.isEmpty do
          step (.heard bytes.toList)
      | some none =>
        if let some fd← connection.modifyGet (·, none) then
          close fd
        -- the next connection takes nothing of a frame that this one took a part of
        begun.set none
        step .parted
    -- over, it goes on only for what it holds to be taken, and no longer than its leaving may take
    let late := (← monotonicMs) + Session.attach.patience
    let mut found : Array UInt32 := #[]
    while (Session.attach.wants (← client.get)).stays do
      let { fds, ms } ← person.settle found step
      unless (Session.attach.wants (← client.get)).stays do
        break
      let now ← monotonicMs
      if late ≤ now then
        step .late
      else
        let wait := min (late - now) (ms.getD (late - now))
        found ← poll (fds.map (·.1)) (fds.map (·.2)) (Int32.ofNat (min wait 0x7FFFFFFF))
    return (← over.get).getD .lost
  finally
    if let some fd← connection.get then
      close fd

/-- Run `go` given a connect that gives the connection `first`, which its caller opened, and each
time after it connects as `again` does. It owns `first`, and closes one that `go` never took. -/
def beginningWith {α : Type} (first : UInt32) (again : IO (Except Os.Connect.Failure UInt32))
    (go : IO (Except Os.Connect.Failure UInt32) → IO α) : IO α := do
  let left ← IO.mkRef (some first)
  try
    go do
        if let some fd← left.modifyGet (·, none) then
          return .ok fd
        again
  finally
    if let some fd← left.get then
      close fd

/-- Run `go` given how a client opens a line on the keyboard of the session with ID `id`, none when
the session has none: the line that told so is the first it opens (`beginningWith`). -/
def onKeyboard {α : Type} (id : String)
    (go : Option (IO (Except Os.Connect.Failure UInt32)) → IO α) : IO α := do
  match ← openLine id with
  | .ok fd =>
    beginningWith fd (openLine id) fun line => go (some line)
  | .error failure =>
    go (if queued failure then some (openLine id) else none)

/-! ## An attach on this process's terminal -/

/-- The forms a terminal sends the detach key, Ctrl-\, in: the byte 0x1C, as it sends it by
default; `CSI 27 ; 5 ; 92 ~`, as xterm sends it with `modifyOtherKeys` at 2; and `CSI 92 ; 5 u`, as
a terminal sends it under the kitty keyboard protocol, also with the event type of a press, `:1`,
or a repeat, `:2`, and never with a release's, `:3`, which ends no keystroke. -/
private def detachKeys : List (List UInt8) :=
  [[0x1C], "\x1b[27;5;92~".toUTF8.toList, "\x1b[92;5u".toUTF8.toList, "\x1b[92;5:1u".toUTF8.toList,
    "\x1b[92;5:2u".toUTF8.toList]

/-- Where the first detach key in `l` begins, in any of its forms (`detachKeys`), counting from
`i`. -/
private def detachAt : List UInt8 → Nat → Option Nat
  | [], _ => none
  | l@(_ :: rest), i => if detachKeys.any (·.isPrefixOf l) then some i else detachAt rest (i + 1)

/-- Split stdin bytes at the detach key, in any of its forms (`detachKeys`). Returns
(bytes-to-send, detach?). Bytes after the key are dropped — we're leaving. A form split across two
reads of stdin is not seen, and nothing promises it: a terminal writes a key's sequence in one
write, and holding a prefix for the next read would delay the keys a person types. -/
private def splitDetach (bs : ByteArray) (enabled : Bool) : ByteArray × Bool :=
  if !enabled then (bs, false)
  else
    match detachAt bs.toList 0 with
    | none => (bs, false)
    | some i => (ByteArray.mk (bs.toList.take i).toArray, true)

/-- What one attention sample tells an attached client: the summary its title shows, each local
session's attention, which the next sample counts for a daemon that does not answer it, when the
latest ask the client knows of each session began, from which the next sample tells what is news,
and the desktop notifications to write to its terminal (`Display.Alert.announce`). -/
structure Sample where
  /-- The attention summary over every local session. -/
  summary : String
  /-- Each local session's name and attention. -/
  statuses : List (String × Linger.Display.Status.Attention)
  /-- Each local session's name and when the latest ask of it the client knows of began, in
  milliseconds of the host's monotonic clock (`Display.Alert.known`). -/
  known : List (String × Nat)
  /-- The notifications of the sessions whose ask began after the client attached and after
  every ask of theirs it knew of. -/
  alerts : List (List UInt8)

/-- The most notifications a client holds while its terminal is inside a sequence of the program's
own, which a notification must not interrupt: one sample's worth of sessions is rarely more. -/
def alertCap : Nat := 16

/-- What an attach asked of its sampler and what the sampler gave: the sample asked for and not yet
begun, of since when the attach is, the attention the last sample read and when the latest ask of
each session the client knows of began; the result of the last sample made, until the attach takes
it; whether the sampler makes a sample; and whether the attach is over, which ends the sampler. -/
private structure Sampling where
  /-- The sample asked for and not yet begun. -/
  asked :
    Option (Nat × Option (List (String × Linger.Display.Status.Attention)) × List (String × Nat)) :=
    none
  /-- The result of the last sample made, until the attach takes it. -/
  given : Option (Except IO.Error Sample) := none
  /-- Whether the sampler makes a sample, which it began and has yet to give. -/
  busy : Bool := false
  /-- Whether the attach is over. -/
  done : Bool := false

/-- An attach's sampler: one thread, started before the attach makes its terminal raw, that makes
each sample the attach asks for, one at a time, so that the attach starts no thread once its
terminal is raw, where a thread that cannot start would end the process and leave the terminal
raw. The thread ends once the attach is over and the sample it makes then, if any, is made. -/
private structure Sampler where
  /-- What the attach asked and what the sampler gave. -/
  state : Std.Mutex Sampling
  /-- Wakes the sampler once the attach asked for a sample or is over. -/
  wake : Std.Condvar

/-- Start a sampler that makes each sample with `sample`, on a thread of its own, once one can
start (`Os.Shell.dedicated`): `none` when none can, and the attach then shows no sample. -/
private def Sampler.start
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) →
        List (String × Nat) → IO Sample) :
    IO (Option Sampler) := do
  let state ← Std.Mutex.new ({} : Sampling)
  let wake ← Std.Condvar.new
  let loop : IO Unit := do
    repeat
      let asked ←
        state.atomicallyOnce wake
            (do
              return (← get).done || (← get).asked.isSome)
            do
            let now ← get
            let asked := if now.done then none else now.asked
            set
                { now with
                  asked := none, busy := asked.isSome }
            return asked
      let some (since, previous, known) := asked | return
      let made ← (sample since previous known).toBaseIO
      state.atomically
          (modify fun now =>
            { now with
              given := some made, busy := false })
  match ← (Os.Shell.dedicated "the attach's sampler" loop).toBaseIO with
  | .ok _ =>
    return some { state, wake }
  | .error _ =>
    return none

/-- Ask `s` for a sample of since when the attach is, the attention the last sample read and when
the latest ask of each session the client knows of began. -/
private def Sampler.ask (s : Sampler) (since : Nat)
    (previous : Option (List (String × Linger.Display.Status.Attention)))
    (known : List (String × Nat)) : IO Unit := do
  s.state.atomically (modify fun now => { now with asked := some (since, previous, known) })
  s.wake.notifyAll

/-- The sample `s` made since the attach last took one, without waiting for one. -/
private def Sampler.take (s : Sampler) : IO (Option (Except IO.Error Sample)) :=
  s.state.atomically (modifyGet fun now => (now.given, { now with given := none }))

/-- Tell `s` that the attach is over, and wait for nothing: whether it makes a sample still. That
one it makes to its end and gives to nobody, so its thread goes on doing what the attach's `sample`
does, and nothing else, until then, and then ends, as one that makes none does at once. -/
private def Sampler.stop (s : Sampler) : IO Bool := do
  let busy ←
    s.state.atomically do
        modify fun now => { now with done := true }
        return (← get).busy
  s.wake.notifyAll
  return busy

/-- Whether an attach of this process ended while its sampler made a sample (`Sampler.stop`). -/
private initialize left : IO.Ref Bool ←
  IO.mkRef false

/-- Whether an attach of this process ended while its sampler made a sample, which it did not wait
for (`attach`): a process that ends after one ends without that thread (`IO.Process.exit`), which a
return from `main` waits for, and for good where a disk holds its read up. -/
def sampling : BaseIO Bool := left.get

/-- Read what the terminal on `fd`, an attach's, raw, still holds, until it has held nothing for
100 ms, as the kernel hands a reader what waits behind a full terminal a moment after it read the
rest, it hung up or failed, or the time `deadline` passed, as a terminal that never stops writing
would not let it: how many bytes it held. A read follows only a look that found a byte waiting, and
one that then finds none, another reader having taken it, ends it. -/
private def drained (fd : UInt32) (deadline : Nat) : IO Nat := do
  let mut count := 0
  repeat
    if deadline ≤ (← monotonicMs) then
      break
    let ready ← poll #[fd] #[POLLIN] 100
    if ready[0]! &&& POLLIN == 0 then
      break
    match ← (read fd 65536).toBaseIO with
    | .ok (some bytes) =>
      if bytes.isEmpty then
        break
      count := count + bytes.size
    | _ =>
      break
  return count

/-- How an attach on this process's terminal reaches its session (`attach`). -/
structure Reaches where
  /-- A connection to its worker, one try, as a client's loop takes one (`Person.connect`). -/
  view : IO (Except Os.Connect.Failure UInt32)
  /-- A descriptor that can be read once a `view` that is to be tried again has another answer: none
  where only another try tells. -/
  ready : IO (Option UInt32) := pure none
  /-- A line on its keyboard (`openLine`), one try: none for an attach that types nothing, as one
  that only looks. -/
  line : Option (IO (Except Os.Connect.Failure UInt32)) := none

/-- An attach's line on its session's keyboard, and what was typed for it. -/
private structure Line where
  /-- The line, while it is open. -/
  fd : Option UInt32 := none
  /-- What was typed that it has yet to take. -/
  keys : Buf := Session.queue.empty
  /-- Whether what is typed goes nowhere, the attach having no line, the holder having closed it, as
  it does once the program ended, or nothing taking one: how many bytes typed before then it had not
  taken. -/
  over : Option Nat := none

/-- Type nothing more on the line that `line` holds, and close it, once: its holder closes it, or no
other can be opened. -/
private def Line.close (line : IO.Ref Line) : IO Unit := do
  let { fd, keys, over } ← line.get
  if over.isNone then
    line.set { over := some (Session.queue.owed keys) }
  if let some fd := fd then
    Os.Shell.close fd

/-- Open the line that `line` holds with `opening` where it is not open yet, one try, and type on it
what waits for it as it takes it: how many bytes it took. A look at a line that is gone finds its
end. -/
private def Line.push (line : IO.Ref Line) (opening : IO (Except Os.Connect.Failure UInt32)) :
    IO Nat := do
  if (← line.get).fd.isNone && (← line.get).over.isNone then
    match ← opening with
    | .ok fd =>
      line.modify ({ · with fd := some fd })
    | .error failure =>
      unless queued failure do
        Line.close line
  let { fd := some fd, keys := held, .. } ← line.get | return 0
  if Session.queue.owed held == 0 then
    return 0
  let (keys, _) ← writeSome fd held
  line.modify ({ · with keys })
  return Session.queue.owed held - Session.queue.owed keys

/-- A terminal of this process's as an attach reads and writes it: through an open file description
of the attach's own wherever it can open one (`ttyOpenAgain`), which is nonblocking, so that no read
or write of the attach's waits for the terminal, whatever another process that holds the terminal
reads or writes there, and the description this process was started with, which the shell that
started it shares, keeps its flags; and else through that one, which may block. -/
private structure Tty where
  /-- The descriptor the attach reads and writes it through. -/
  fd : UInt32
  /-- Whether the open file description behind `fd` is the attach's own. -/
  own : Bool

/-- The terminal on `fd`, a descriptor this process was started with (`Tty`). -/
private def Tty.of (fd : UInt32) : IO Tty := do
  match ← ttyOpenAgain fd with
  | some again =>
    return { fd := again, own := true }
  | none =>
    return { fd, own := false }

/-- Close the description of `t` that is the attach's own, and none that it shares. -/
private def Tty.close (t : Tty) : IO Unit := do
  if t.own then
    Os.Shell.close t.fd

/-- The most an attach writes at once, while its terminal is raw, through a description of the
terminal that it shares and that may block (`Tty`): 512 bytes, the least POSIX lets `PIPE_BUF` be.
Of Linux's, a pty that is raw and that the attach alone writes takes as many whole once a look found
room, and so does a pipe, so that the write does not wait. Where another process writes there too,
it may take that room first, and the write then waits for it. -/
private def pieceCap : Nat := 512

/-- Write to the terminal `t` what it takes of the first `stop` bytes of `bytes`, each write once a
look found room: how many it took, all of them or those before a look that found no room. Through a
description of the attach's own a write is of all that is left, of which it tells how much the
terminal took, and waits for nothing; through one it shares, of a piece of at most `piece` bytes,
which waits where the terminal has no room for all of it (`pieceCap`). A look waits for room until
the time `late`, and not at all with none, nor once that time passed; and where a write finds none
of the room a look found, another writer having taken it, or a newline needing room for the carriage
return a terminal that is not raw writes before it, the next look comes `askAgainMs` after, and with
no `late` not at all. Throws once the terminal is gone, as a write to it tells. -/
private def writeOut (t : Tty) (bytes : ByteArray) (stop piece : Nat) (late : Option Nat) :
    IO Nat := do
  let mut sent := 0
  while sent < stop do
    let wait ←
      if let some late := late then
        (late - ·) <$> monotonicMs
      else
        pure 0
    let found ← poll #[t.fd] #[POLLOUT] (Int32.ofNat (min wait 0x7FFFFFFF))
    if found[0]! == 0 then
      if wait == 0 then
        break
      continue
    let most := if t.own then stop - sent else min piece (stop - sent)
    match ← writePiece t.fd bytes sent most with
    | .wrote count =>
      if count == 0 then
        break
      sent := sent + count
    | .full =>
      let some late := late | break
      unless ← nap late askAgainMs do
        break
    | .gone =>
      throw (IO.userError s!"the terminal is gone (fd {t.fd})")
  return sent

/-- Until when, on the monotonic clock, the terminal that the attach this process ran last, or its
view of a saved session (`viewSaved`), handed back is given to take what is written to it, its
handback and what is said there after: none while that attach's client, or that view, is not over,
and before any. -/
private initialize leaving : IO.Ref (Option Nat) ←
  IO.mkRef none

/-- Say `text` on standard error's terminal, which an attach of this process's holds or has just
handed back, or on whatever else standard error is: what it takes of it (`writeOut`) until the time
the attach gave its terminal to take its handback (`converse`), or, while its client is not over,
for the client's `patience` from now. The terminal is written through a description of this call's
own, where it can open one (`Tty`), so that the write waits for nothing; and else a byte at a time,
each once a look found room, since a terminal that is handed back is raw no more: there the write
of a newline waits where the terminal has room for one byte and not for the carriage return it
writes before it, and any write where another process writes the terminal too. A terminal that
takes nothing is told none of it, and one that takes some of it, as much. Throws once the terminal
is gone, as a write to it tells. -/
def sayBack (text : String) : IO Unit := do
  let bytes := text.toUTF8
  let limit := (← leaving.get).getD ((← monotonicMs) + Session.attach.patience)
  let errors ← Tty.of stderrFd
  try
    discard <| writeOut errors bytes bytes.size 1 (some limit)
  finally
    errors.close

/-- What an attach wrote its terminal that the terminal has yet to take, in order: what its client
showed its person of the session, and, among it, a title and notifications, which are the attach's
own and of which the client counts none. -/
private structure Screen where
  /-- The bytes the terminal has yet to take. -/
  bytes : Buf := Session.queue.empty
  /-- How many of the session's bytes it has yet to take before the attach's own. -/
  before : Nat := 0
  /-- How many bytes of the attach's own follow those. -/
  extra : Nat := 0
  /-- Whether the attach dropped any of them, which the terminal never took, so that the terminal
  may stand inside a sequence or a character of what it did take. -/
  cut : Bool := false

/-- How many bytes the terminal has yet to take of `s`. -/
private def Screen.owed (s : Screen) : Nat := Session.queue.owed s.bytes

/-- What an attach waits for of its terminal's output, on `fd`: room, while the terminal has yet to
take some of `s`, and else nothing. -/
private def Screen.waits (s : Screen) (fd : UInt32) : UInt32 × UInt32 :=
  (if s.owed == 0 then closedFd else fd, POLLOUT)

/-- `s` once `more` follows what it holds: the session's, or, with `own`, the attach's, which `s`
takes while it holds none of the attach's own. -/
private def Screen.offer (s : Screen) (more : ByteArray) (own : Bool) : Screen :=
  if own then
    { s with
      bytes := owing s.bytes more, before := s.owed, extra := more.size }
  else { s with bytes := owing s.bytes more }

/-- `s` once the terminal took the first `count` of its bytes, and how many of them were the
session's. -/
private def Screen.took (s : Screen) (count : Nat) : Screen × Nat :=
  let first := min count s.before
  let own := min (count - first) s.extra
  ({ s with
      bytes := Session.queue.advance s.bytes count, before := s.before - first,
      extra := s.extra - own },
    count - own)

/-- `s` once the attach drops what the terminal has yet to take of it: nothing more for the
terminal, which it leaves cut where it held any. -/
private def Screen.drop (s : Screen) : Screen := { cut := s.cut || s.owed != 0 }

/-- Write the terminal `out` what it takes at once of what `screen` holds for it, a read's worth at
most (`Attach.readCap`), so that the loop turns to what is typed between: how many bytes of the
session's it took. -/
private def Screen.push (screen : IO.Ref Screen) (out : Tty) : IO Nat := do
  let s ← screen.get
  if s.owed == 0 then
    return 0
  let sent ← writeOut out (Session.queue.pending s.bytes) (min s.owed Attach.readCap) pieceCap none
  if sent == 0 then
    return 0
  screen.modifyGet fun s => (s.took sent).swap

/-- What an attach's terminal shows beside the session's own output: a title, and notifications of
other sessions. -/
private structure Shows where
  /-- What the terminal's parser came to of what the session said. -/
  seen : Terminal.Vt.Parser := .of (Terminal.Vt.Vt.init 1 1)
  /-- Whether the session showed anything yet. -/
  drew : Bool := false
  /-- Whether the title is to be written, as after any output, even where the application repeats
  the title it had. -/
  stale : Bool := false
  /-- What the daemon last told of its session's saves, whether the last failed and whether the one
  that runs is late (`Wire.Msg.saving`), which the title shows (`saves_shown`). -/
  saves : Bool × Bool := (false, false)
  /-- The attention summary the title shows. -/
  summary : String := ""
  /-- The notifications to write. -/
  alerts : List (List UInt8) := []
  /-- Each session's attention as the last sample read it. -/
  previous : Option (List (String × Linger.Display.Status.Attention)) := none
  /-- When the latest ask of each session that the attach knows of began. -/
  known : List (String × Nat) := []
  /-- When the next sample is due: none while the sampler makes one. -/
  due : Option Nat := some 0

/-- `s` once the terminal was told `messages`, which showed it `shown`, and its parser came to
`seen`: the last they tell of the session's saves stands. -/
private def Shows.told (s : Shows) (messages : List Msg) (shown : List UInt8)
    (seen : Terminal.Vt.Parser) : Shows :=
  let flags :=
    messages.filterMap fun
      | .saving failed late => some (failed, late)
      | _ => none
  let saves := flags.getLast?.getD s.saves
  { s with
    seen, saves, drew := s.drew || !shown.isEmpty,
    stale := s.stale || !shown.isEmpty || saves != s.saves }

/-- `s` once the sampler made a sample, or failed to, and the next is due at `due`. -/
private def Shows.sampled (s : Shows) (made : Except IO.Error Sample) (due : Nat) : Shows :=
  let (s, summary) :=
    match made with
    | .ok made =>
      ({ s with
          previous := some made.statuses, known := made.known,
          alerts := (s.alerts ++ made.alerts).take alertCap },
        made.summary)
    | .error _ => (s, String.singleton (Linger.Display.status.icon .unknown))
  { s with
    summary, stale := s.stale || summary != s.summary, due := some due }

/-- Take the sample that `sampler` made for the attach since `since`, if any, and ask it for the
next once it is due, a second after the last. -/
private def Shows.sample (shows : IO.Ref Shows) (sampler : Sampler) (since : Nat) : IO Unit := do
  if (← shows.get).due.isNone then
    if let some made← sampler.take then
      let due := (← monotonicMs) + 1000
      shows.modify (·.sampled made due)
  let now ← shows.get
  if now.due.any (· ≤ (← monotonicMs)) then
    sampler.ask since now.previous now.known
    shows.modify ({ · with due := none })

/-- Give `screen` the title of the attach to the session `name`, once the session showed something
and where the title is to be written, and the notifications that wait, each only between two of the
program's sequences and characters, after all the session showed: once the terminal took the title
and the notifications before them, so that one that takes nothing is owed no more of them. -/
private def Shows.dress (shows : IO.Ref Shows) (name : String) (screen : IO.Ref Screen) : IO Unit :=
  do
  if (← screen.get).extra != 0 then
    return
  let now ← shows.get
  let title :=
    if now.drew && now.stale then
      Terminal.Title.update now.seen
        (Linger.Display.listing.compose name now.seen.windowTitle
          (Linger.Display.listing.attention now.summary now.saves.1 now.saves.2)
          Terminal.Title.maxChars)
    else []
  let alerts := if now.seen.atBoundary then now.alerts else []
  let own := title ++ alerts.flatten
  unless own.isEmpty do
    shows.modify fun s =>
        { s with
          stale := s.stale && title.isEmpty, alerts := if alerts.isEmpty then s.alerts else [] }
    screen.modify (·.offer own.toByteArray true)

/-- One attach on this process's terminal, which the client's loop runs (`run`) for the person at
it: what they type and the terminal's size go to the session, and the session's output, its title
and other sessions' notifications to the terminal. It ends as the loop does, at the detach key
(`splitDetach`), the end of the terminal's input and a signal of `handbackSignals` as its person
leaves, and hands the terminal back.

What is typed goes on a line to the session's keyboard (`Line.push`), which the attach opens as it
begins, whatever its connection to the session's worker does. It holds what the line has not taken,
writing it as the line takes it, and reads of its terminal what its client says
(`Attach.Wants.keys`, `Attach.room`), so that a program that reads nothing holds the terminal back
and loses nothing of it. It reads and writes its terminal through descriptions of its own wherever
it can open them, which never wait (`Tty`), so that nothing another process reads or writes there
holds it up. What the client shows goes to the terminal as it takes it (`Screen.push`), so that no
write waits for a terminal that takes nothing, and the attach's own title and notifications among
it. The client hears what the line and the terminal took as they take it, and that the line takes no
more once its holder closed it. Once the client is over for any reason but the session's end, the
attach drops what its terminal has yet to take (`Person.drop`), so that its leaving waits for the
line alone to take what was typed; where the session ended, it goes on, reading nothing more of its
terminal, until the terminal took the last of what the session showed as well; and either way no
longer than until its leaving is late (`Person.settle`).

It then hands the terminal back, having dropped what the terminal had yet to take, in time of the
handback's own, the client's `patience` from when its loop ended, however much of its leaving what
it held took: it writes the handback, after CAN where it dropped anything, as the terminal takes it,
until it took all of it or that time passed. So a terminal that takes the handback in that time,
however little it took before, is handed back whole, and the handback of one that takes nothing is
over within twice the client's `patience` of its end, or within once where its person left it
holding nothing typed. It then reads what its terminal still holds while it is raw, for at most
`replyMs`, when it held it back, so that the shell that ran the attach reads nothing typed for the
session, puts back the settings it found, which a terminal has to take nothing for, and tells
`unsent` how many bytes of both the line did not take, once the terminal is handed back, when there
are any. What is said on that terminal after goes by the handback's time (`sayBack`). A signal that
ended it is its error. -/
private def converse (name : String) (reaches : Reaches) (sampler : Option Sampler)
    (readOnly : Bool) (unsent : Nat → IO Unit) : IO (Except UInt8 Attach.End) :=
  watching handbackSignals Except.error fun stops => do
    let detachEnabled := Linger.Os.Env.detachEnabled readOnly (← IO.getEnv "LINGER_NO_DETACH_KEY")
    -- the rights travel as the mode, and the size, 0×0 for a terminal that has none yet, as itself:
    -- a writable client types whatever its size
    let mode : Linger.Session.Mode := if readOnly then .readOnly else .writable
    let (cols, rows) ← winsizeGet stdinFd
    -- the width the client last read of its terminal, read-only or not, for the handback's tab
    -- stops
    let width ← IO.mkRef cols.toNat
    let shows ← IO.mkRef ({} : Shows)
    let screen ← IO.mkRef ({} : Screen)
    let line ← IO.mkRef ({ over := if reaches.line.isSome then none else some 0 } : Line)
    -- whether the client heard that its line takes no more
    let unkeyed ← IO.mkRef false
    -- how many times it knocked since it last connected or its line closed, and when it knocks next
    let knocks ← IO.mkRef (unknocked 0)
    -- how much it reads of its terminal next, and whether it ever held it back
    let room ← IO.mkRef 0
    let heldBack ← IO.mkRef false
    let untaken ← IO.mkRef 0
    -- until its loop ended, what it says has the client's patience from when it is said (`sayBack`)
    leaving.set none
    let saved ← termRaw stdinFd
    -- what is typed and what is shown, each through a description of the attach's own where it can
    -- open one, so that neither waits for the terminal
    let input ← Tty.of stdinFd
    let output ← Tty.of stdoutFd
    let why ←
      try
        -- only once the terminal is raw: a key typed once the daemon lists this client, ctrl-C or
        -- the detach key among them, is a byte it reads, never the signal of a cooked terminal; and
        -- an ask that began before the client asks, however late its record says it, is no news,
        -- its daemon having dated it by the clock this process reads (`before_attach_untold`, over
        -- the world claim `Clock.Shared`)
        let since ← monotonicMs
        let push : IO Nat := (reaches.line.map (Line.push line)).getD (pure 0)
        -- what the line and the terminal take now, as the client hears it, `found` being what a look
        -- found of the line: the holder says something there, how much of what was typed it gave
        -- the program, only as it closes it
        let takes (found : UInt32) (say : Attach.Event → IO Unit) : IO Unit := do
          if found &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
            Line.close line
          else
            let count ← push
            if count != 0 then
              say (.keyed count)
          if (← line.get).over.isSome && !(← unkeyed.get) then
            unkeyed.set true
            knocks.set (unknocked (← monotonicMs))
            say .unkeyed
          let count ← Screen.push screen output
          if count != 0 then
            say (.showed count)
        -- the line opens before anything is typed
        discard push
        let why ←
          run mode cols rows
              { connect := do
                  knocks.set (unknocked (← monotonicMs))
                  reaches.view
                awaits := fun wants => do
                  if let some s := sampler then
                    Shows.sample shows s since
                  Shows.dress shows name screen
                  room.set wants.keys
                  if wants.keys == 0 then
                    heldBack.set true
                  let { fd, keys, over } ← line.get
                  let typed := if wants.keys == 0 then 0 else POLLIN
                  let taken := if Session.queue.owed keys == 0 then POLLIN else POLLIN ||| POLLOUT
                  let ready := (← reaches.ready).getD closedFd
                  let opening := reaches.line.isSome && fd.isNone && over.isNone
                  let roundMs := 200
                  return {
                      fds :=
                        #[(input.fd, typed), (fd.getD closedFd, taken),
                          (← screen.get).waits output.fd, (ready, POLLIN)],
                      ms := some (if opening then askAgainMs else roundMs) }
                did := fun found say => do
                  if (← stops.came).isSome then
                    say .left
                    return
                  let size ← winsizeGet stdinFd
                  width.set size.1.toNat
                  say (.sized size.1 size.2)
                  if found[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
                    -- with no room, only a terminal that hung up is told; a read that finds nothing,
                    -- another reader having taken what the look found, is no end
                    let bytes ←
                      if (← room.get) == 0 then
                        pure none
                      else
                        read input.fd (USize.ofNat (← room.get))
                    let (typed, leaves) :=
                      (bytes.map (splitDetach · detachEnabled)).getD (.empty, true)
                    unless typed.isEmpty do
                      say (.typed typed.toList)
                    if leaves then
                      say .left
                  takes found[1]! say
                  -- a client whose line its holder closed, as at the program's end, and that has
                  -- yet to hear how the session ended, knocks, and types on no line again
                  if let some opening := reaches.line then
                    if ← unkeyed.get then
                      knockDue knocks (← monotonicMs) opening
                type := fun bytes => do
                  line.modify fun l =>
                      if l.over.isSome then l else { l with keys := owing l.keys bytes.toByteArray }
                  push
                tell := fun messages seen => do
                  -- what a `serve` attach streams of them too (`subscriptions_exact`)
                  let shown := Linger.Session.Wire.shown messages
                  shows.modify (·.told messages shown seen)
                  if shown.isEmpty then
                    return 0
                  screen.modify (·.offer (ByteArray.mk shown.toArray) false)
                  Screen.push screen output
                drop := screen.modify Screen.drop
                settle := fun found say => do
                  takes (found[0]?.getD 0) say
                  let { fd, keys, over } ← line.get
                  let held := Session.queue.owed keys != 0
                  let opening := held && reaches.line.isSome && fd.isNone && over.isNone
                  return {
                      fds :=
                        #[(if held then fd.getD closedFd else closedFd, POLLIN ||| POLLOUT),
                          (← screen.get).waits output.fd],
                      ms := if opening then some askAgainMs else none } }
        let { keys, over, .. } ← line.get
        untaken.set (over.getD (Session.queue.owed keys))
        pure why
      finally
        -- These cleanups are nested, not sequential: a broken stdout must not prevent termios
        -- restoration, and neither failure may leak the line.
        try
          -- the handback has time of its own, from when the loop ended, whatever of its leaving
          -- what the client held took, and what is said on the terminal after goes by it (`sayBack`)
          let limit := (← monotonicMs) + Session.attach.patience
          leaving.set (some limit)
          -- what the screen has yet to take is dropped; a terminal that took all it was written
          -- stands where its parser does
          let cut ← screen.modifyGet fun s => (s.drop.cut, s.drop)
          let leave :=
            (Terminal.Render.leaveFrom (!cut && (← shows.get).seen.atBoundary)
                (← width.get)).toByteArray
          discard <| writeOut output leave leave.size pieceCap (some limit)
        finally
          try
            if ← heldBack.get then
              let held ← drained input.fd ((← monotonicMs) + Linger.Session.process.replyMs)
              untaken.modify (· + held)
          finally
            if let some fd := (← line.get).fd then
              close fd
            input.close
            output.close
            termRestore stdinFd saved
    let told ← untaken.get
    if told > 0 then
      unsent told
    return .ok why

/-- Interactive attach to the session `name`, reached as `reaches` says, on this process's terminal
(`converse`). `readOnly` attaches read-only: output mirrors, keyboard is not forwarded, detach key
still works. The title appends `sample`'s attention summary, and the terminal hears its
notifications: each sample is made on the attach's one sampler, a thread started before the terminal
is raw (`Sampler.start`), so that the attach starts no thread while it is, and an attach whose
process can start none shows no sample. An attach that ends tells its sampler so and waits for no
sample: one the sampler makes then is left to it (`Sampler.stop`), and `sampling` says so from then
on. Once the terminal is handed back, `unsent` hears how many bytes typed for the session it did not
take, when it did not take some. It gives how the attach ended, or the signal of `handbackSignals`
that ended it. -/
def attach (name : String) (reaches : Reaches)
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) → List (String × Nat) → IO Sample)
    (readOnly : Bool := false) (unsent : Nat → IO Unit := fun _ => pure ()) :
    IO (Except UInt8 Attach.End) := do
  let sampler ← Sampler.start sample
  try
    converse name reaches sampler readOnly unsent
  finally
    if let some s := sampler then
      if ← s.stop then
        left.set true

/-- A view of the saved session `name` from its checkpoint `snapshot`, titled with the glyph of
`status`'s state and redrawn at each size its terminal takes, until the detach key or a signal of
`handbackSignals`, which is its error. It writes its terminal as an attach does, through a
description of its own where it can open one (`Tty`) and as the terminal takes it (`Screen.push`),
so that it hears the key and the signal whatever the terminal has yet to take. It draws the view at
a new size once the terminal took the one before whole, so that it holds one at most and cuts none
short but the last: the handback drops what the terminal had yet to take, after CAN where it had
any, and has the client's `patience`, by which what is said on the terminal after goes too
(`sayBack`). -/
def viewSaved (name : String) (snapshot : Terminal.Vt.Vt) (status : Linger.Display.Status.Status) :
    IO (Except UInt8 Unit) :=
  watching handbackSignals Except.error fun stops => do
    let lastWidth ← IO.mkRef 0
    let screen ← IO.mkRef ({} : Screen)
    leaving.set none
    let saved ← termRaw stdinFd
    let output ← Tty.of stdoutFd
    let sizes ← resizes
    try
      -- each resize SIGWINCH tells redraws the view at the size the terminal has once it took the
      -- view before, one that ended at the size it began at too; where SIGWINCH is not heard, a
      -- change of the terminal's size does
      let mut lastSize : Option (UInt32 × UInt32) := none
      let mut due := true
      while true do
        let resized ← sizes.came
        let size ← winsizeGet stdinFd
        lastWidth.set size.1.toNat
        if resized || !sizes.heard && lastSize != some size then
          due := true
        discard <| Screen.push screen output
        if due && (← screen.get).owed == 0 then
          let cols := if size.1 == 0 then snapshot.colCount else size.1.toNat
          let rows := if size.2 == 0 then snapshot.rowCount else size.2.toNat
          let view :=
            if snapshot.colCount == cols && snapshot.rowCount == rows then snapshot
            else snapshot.resize cols rows
          let mut repaint := Terminal.Replay.start view
          repeat
            match Terminal.Replay.next 65536 repaint with
            | none =>
              break
            | some (bytes, next) =>
              if !bytes.isEmpty then
                screen.modify (·.offer bytes.toByteArray false)
              repaint := next
          let title :=
            Linger.Display.listing.compose name view.windowTitle
              (String.singleton (Linger.Display.status.icon status.state)) Terminal.Title.maxChars
          screen.modify (·.offer (Terminal.Title.update (.of view) title).toByteArray false)
          lastSize := some size
          due := false
          discard <| Screen.push screen output
        let (room, events) := (← screen.get).waits output.fd
        let ready ← poll #[stdinFd, room] #[POLLIN, events] 200
        if let some signal← stops.came then
          return .error signal
        if ready[0]! &&& POLLNVAL != 0 then
          throw (IO.userError "viewer input descriptor became invalid")
        if ready[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          match ← read stdinFd 65536 with
          | none =>
            return .ok ()
          | some bytes =>
            if (splitDetach bytes true).2 then
              return .ok ()
      return .ok ()
    finally
      sizes.stop
      try
        -- the handback has time of its own, from when the view ended, and what is said on the
        -- terminal after goes by it (`sayBack`); what the terminal had yet to take is dropped
        let limit := (← monotonicMs) + Session.attach.patience
        leaving.set (some limit)
        let cut ← screen.modifyGet fun s => (s.drop.cut, s.drop)
        let leave := (Terminal.Render.leaveFrom (!cut) (← lastWidth.get)).toByteArray
        discard <| writeOut output leave leave.size pieceCap (some limit)
      finally
        output.close
        termRestore stdinFd saved

end Linger.Session.Shell.Client
