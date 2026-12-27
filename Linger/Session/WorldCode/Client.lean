module

import Os.CoreCode.Write
import Os.WorldCode
import Std.Sync.Mutex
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
import Linger.Session.CoreCode.Offer
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Paths

public section

/-! # Linger.Session.Shell.Client — attach and one-shot conversations

The attach client is deliberately dumb: raw mode, forward stdin bytes (watching for the detach
key), write `output` frames to stdout, resize on terminal size change (checked each poll round), and
report detach, child exit, a saved session, daemon refusal, transport loss, or a signal that
ended it distinctly. What a person types goes, as it is, on a line of the client's own to the
session's keyboard, whose holder gives it to the program, so that no worker stands between them.
What they see comes on a connection to the session's worker; when that ends, as the worker's end
ends it, the client connects again and shows the session as it then stands. SIGTERM, SIGHUP and
SIGINT (`Os.Shell.handbackSignals`) end it as a detach does, handing the terminal back first, and it
reports which of them came.

Detach key: `ctrl-\`, as a terminal sends it by default (0x1C), with xterm's `modifyOtherKeys`
(`CSI 27;5;92~`) or under the kitty keyboard protocol (`CSI 92;5u`, pressed or repeated); set
`LINGER_NO_DETACH_KEY` to disable it for writable attach.
-/

namespace Linger.Session.Shell.Client

open Os.Shell
open Linger.Session.Wire (Msg Decoder)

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

/-- How an attach that has a connection to its session connects to it once more, each try once. -/
structure Reaches where
  /-- To its worker (`reach`), once the connection it had ended. -/
  view : IO (Except Os.Connect.Failure UInt32)
  /-- To its keyboard (`openLine`), once the session let the attach in. -/
  line : IO (Except Os.Connect.Failure UInt32)

/-- How an attach connects once more to the session of this host with ID `id`. -/
def Reaches.of (id : String) : Reaches := { view := reach id, line := openLine id }

/-- For an attach whose one connection is all there is, as one through a bridge: what is typed goes
on it, and the attach ends with it. -/
def Reaches.never : Reaches := { view := pure (.error .missing), line := pure (.error .missing) }

/-- **How a command waits for its session's daemon.** A wait has no time of its own, since a loaded
host slows a daemon's answer and never changes it (`Start.asksAgain`): it lasts until the daemon
answers or goes. It tells whoever waits, once, that the daemon says nothing, and it ends before the
daemon says anything only when its caller bounds it or whoever asked has left. -/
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

/-- A wait that tells nothing, until `stopAt` when that is given and else for as long as it takes.
-/
def Waiting.quietly (stopAt : Option Nat) : IO Waiting := do
  return { due := ← IO.mkRef none, stopAt }

/-- Count from now how long the daemon says nothing, as when a wait begins and each time the daemon
said something: a wait that has not told what it tells tells it `quiet` from now. -/
def Waiting.renew (w : Waiting) : IO Unit := do
  let now ← monotonicMs
  w.due.modify (·.map fun _ => now + w.quiet)

/-- Tell what `w` tells when it is due, and then how long, in milliseconds, until `w` is due to tell
or to end: none for a wait that the daemon alone ends. -/
private def Waiting.next (w : Waiting) : IO (Option Nat) := do
  let now ← monotonicMs
  if (← w.due.get).any (· ≤ now) then
    w.due.set none
    w.tell
  return ((← w.due.get).toList ++ w.stopAt.toList).min?.map (· - now)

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
  /-- The daemon said how the program ended, as daemons at `Wire.protocol` 2 and later do. -/
  | outcome (outcome : Linger.Session.Outcome)
  /-- An older daemon reported only the exit status a shell would show. -/
  | status (status : UInt32)
  /-- The daemon said that this signal stopped it and that it saved the session, as daemons at
  `Wire.protocol` 4 and later do. -/
  | saved (signal : UInt8)
  deriving Repr, Inhabited

/-- The ending in words: the exit status, the signal that killed the program, that linger did
not see how it ended, or the signal that stopped the daemon, which saved the session. -/
def Ending.describe : Ending → String
  | .outcome (.exited code) => s!"status {code}"
  | .outcome (.signaled signal) => s!"killed by signal {signal}"
  | .outcome .unknown => "outcome unknown"
  | .status reported => s!"status {reported}"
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

/-- How long an attach client that leaves gives its daemon to take what it holds, and `serve`, its
client gone, an output that takes nothing: the process's `replyMs`, the hang bound (`patient`). -/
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
        -- a daemon that says how its program ended says so before `exited`
        | .ended outcome =>
          return .exited (.outcome outcome)
        | .exited status =>
          return .exited (.status status)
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

/-- Write `m`'s complete frame to `fd` with `writeAll`, which waits while a nonblocking `fd` is
full with no deadline, as a blocking write waits for its reader: the backpressure of a writer on a
thread of its own, whose wait holds up nothing but what it writes, as `serve`'s relayer of an
attach's keys is, which drops none of them. Throws when the peer is gone or when the write fails. -/
def relayMsg (fd : UInt32) (m : Msg) : IO Unit :=
  writeAll fd (ByteArray.mk (Linger.Session.wire.encode m).toArray)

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

/-- How an interactive attach ended. Each constructor carries exactly the facts
its case has, so a refusal or lost daemon cannot be reported as a detach. -/
inductive Outcome where
  /-- The session's program ended this way. -/
  | ended (ending : Ending)
  /-- The viewer left without ending a session. -/
  | detached
  /-- The daemon refused the attach and said why. -/
  | refused (msg : String)
  /-- The socket closed or its framing became invalid before an outcome. -/
  | lost (why : String)
  /-- The daemon closed the socket before it sent anything, so it never let the attach in, as an
  ending daemon closes the connections it has not let attach, telling them nothing. -/
  | unanswered
  /-- The signal with this number ended the client, which handed the terminal back first. -/
  | stopped (signal : UInt8)
  deriving Repr, Inhabited

/-- A view of the saved session `name` from its checkpoint `snapshot`, titled with the glyph of
`status`'s state and redrawn at each size its terminal takes, until the detach key or a signal of
`handbackSignals`, which it answers with `detached` or `stopped`. -/
def viewSaved (name : String) (snapshot : Terminal.Vt.Vt) (status : Linger.Display.Status.Status) :
    IO Outcome :=
  watching handbackSignals Outcome.stopped fun stops => do
    let lastWidth ← IO.mkRef 0
    let saved ← termRaw stdinFd
    let sizes ← resizes
    try
      let fds := #[stdinFd]
      let events := #[POLLIN]
      -- each resize SIGWINCH tells redraws the view at the size the terminal has by then, one that
      -- ended at the size it began at too; where SIGWINCH is not heard, a change of the terminal's
      -- size does
      let mut lastSize : Option (UInt32 × UInt32) := none
      while true do
        let resized ← sizes.came
        let size ← winsizeGet stdinFd
        lastWidth.set size.1.toNat
        if lastSize.isNone || resized || !sizes.heard && lastSize != some size then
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
                writeAll stdoutFd (ByteArray.mk bytes.toArray)
              repaint := next
          let title :=
            Linger.Display.listing.compose name view.windowTitle
              (String.singleton (Linger.Display.status.icon status.state)) Terminal.Title.maxChars
          writeAll stdoutFd (ByteArray.mk (Terminal.Title.update (.of view) title).toArray)
          lastSize := some size
        let ready ← poll fds events 200
        if let some signal← stops.came then
          return .stopped signal
        if ready[0]! &&& POLLNVAL != 0 then
          throw (IO.userError "viewer input descriptor became invalid")
        if ready[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          match ← read stdinFd 65536 with
          | none =>
            return .detached
          | some bytes =>
            if (splitDetach bytes true).2 then
              return .detached
      return .detached
    finally
      sizes.stop
      try
        writeAll stdoutFd (ByteArray.mk (Terminal.Render.leaveFrom true (← lastWidth.get)).toArray)
      finally
        termRestore stdinFd saved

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
it; and whether the attach is over, which ends the sampler. -/
private structure Sampling where
  /-- The sample asked for and not yet begun. -/
  asked :
    Option (Nat × Option (List (String × Linger.Display.Status.Attention)) × List (String × Nat)) :=
    none
  /-- The result of the last sample made, until the attach takes it. -/
  given : Option (Except IO.Error Sample) := none
  /-- Whether the attach is over. -/
  done : Bool := false

/-- An attach's sampler: one thread, started before the attach makes its terminal raw, that makes
each sample the attach asks for, one at a time, so that the attach starts no thread once its
terminal is raw, where a thread that cannot start would end the process and leave the terminal
raw. -/
private structure Sampler where
  /-- What the attach asked and what the sampler gave. -/
  state : Std.Mutex Sampling
  /-- Wakes the sampler once the attach asked for a sample or is over. -/
  wake : Std.Condvar
  /-- The sampler's thread, which ends once the attach is over. -/
  thread : Task (Except IO.Error Unit)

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
            set { now with asked := none }
            return if now.done then none else now.asked
      let some (since, previous, known) := asked | return
      let made ← (sample since previous known).toBaseIO
      state.atomically (modify fun now => { now with given := some made })
  match ← (Os.Shell.dedicated "the attach's sampler" loop).toBaseIO with
  | .ok thread =>
    return some { state, wake, thread }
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

/-- End `s`, once the sample it makes, if any, is made: the attach is over. -/
private def Sampler.stop (s : Sampler) : IO Unit := do
  s.state.atomically (modify fun now => { now with done := true })
  s.wake.notifyAll
  discard <| IO.wait s.thread

/-- What an attach client is to write on one of its connections that the connection has not yet
taken, in the order the client made it: frames, or bytes typed for the session as they are, each
with how many bytes typed for the session it carries, and how many bytes of the first the
connection took. -/
private structure Outbox where
  /-- The frames, each whole, with the bytes typed for the session each carries. -/
  frames : List (ByteArray × Nat) := []
  /-- How many bytes of the first frame the connection took. -/
  taken : Nat := 0

/-- How many bytes of `o`'s frames the connection has not taken: what the client holds
(`Attach.room`). -/
private def Outbox.held (o : Outbox) : Nat :=
  o.frames.foldl (fun n frame => n + frame.1.size) 0 - o.taken

/-- How many bytes typed for the session `o`'s frames carry, none of which reached the daemon in a
whole frame. -/
private def Outbox.typed (o : Outbox) : Nat := o.frames.foldl (fun n frame => n + frame.2) 0

/-- `o` with `m`'s frame after its others, carrying `typed` bytes typed for the session. -/
private def Outbox.add (o : Outbox) (m : Msg) (typed : Nat := 0) : Outbox :=
  { o with frames := o.frames ++ [(ByteArray.mk (Linger.Session.wire.encode m).toArray, typed)] }

/-- `o` with `bytes`, typed for the session, after its others, as they are. -/
private def Outbox.type (o : Outbox) (bytes : ByteArray) : Outbox :=
  { o with frames := o.frames ++ [(bytes, bytes.size)] }

/-- `o` with what `typed` holds, bytes typed for the session, after its others, in the frames that
carry them to a worker. -/
private def Outbox.frame (o typed : Outbox) : Outbox :=
  typed.frames.foldl (fun o (bytes, n) => o.add (.input bytes.toList) n) o

/-- Write what of `o` the nonblocking connection `fd` takes at once, frame after frame, each from
where the last attempt stopped, as `Os.Write.next` decides after each, never waiting: what `o`
holds then, and whether the connection's reader is gone. -/
private def Outbox.push (o : Outbox) (fd : UInt32) : IO (Outbox × Bool) := do
  let mut frames := o.frames
  let mut taken := o.taken
  repeat
    match frames with
    | [] =>
      return ({}, false)
    | (bytes, _) :: rest =>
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
        frames := rest
        taken := 0
      | .await =>
        return ({ frames, taken }, false)
      | .gone =>
        return ({ frames, taken }, true)
  return ({ frames, taken }, false)

/-- Write what `o` holds as the nonblocking connection `fd` takes it (`Outbox.push`), waiting at
most `replySilenceMs` each time the connection is full: what `o` still holds once the connection
took nothing for that long, as a stopped daemon's takes nothing, or its reader is gone, and nothing
once it took every frame. -/
private def Outbox.flush (o : Outbox) (fd : UInt32) : IO Outbox := do
  let mut left := o
  repeat
    let (rest, gone) ← left.push fd
    left := rest
    if gone || left.frames.isEmpty then
      break
    let revs ← poll #[fd] #[POLLOUT] replySilenceMs
    if revs[0]! == 0 then
      break
  return left

/-- Read what the terminal on standard input, raw, still holds, until it has held nothing for
100 ms, as the kernel hands a reader what waits behind a full terminal a moment after it read the
rest, it hung up or failed, or the time `deadline` passed, as a terminal that never stops writing
would not let it: how many bytes it held. A read follows only a look that found a byte waiting, so
that no read waits, and the terminal stays blocking, as the shell that shares it reads it. -/
private def drained (deadline : Nat) : IO Nat := do
  let mut count := 0
  repeat
    if deadline ≤ (← monotonicMs) then
      break
    let ready ← poll #[stdinFd] #[POLLIN] 100
    if ready[0]! &&& POLLIN == 0 then
      break
    match ← (read stdinFd 65536).toBaseIO with
    | .ok (some bytes) =>
      if bytes.isEmpty then
        break
      count := count + bytes.size
    | _ =>
      break
  return count

/-- Where what a person types for the session of an attach goes. -/
private inductive Typing where
  /-- Nowhere yet: the client holds it until the session lets it in. -/
  | waits
  /-- To the program, on this line to the session's keyboard, of which the holder said `said`. -/
  | line (fd : UInt32) (said : ByteArray)
  /-- To the session's worker, in frames on the client's connection: the session has no keyboard, as
  one an older linger's daemon holds has none, or a bridge reaches it. -/
  | frames
  /-- Nowhere: the holder closed the line, as it does once the program ended. -/
  | over

/-- The client's line, while it has one. -/
private def Typing.fd : Typing → Option UInt32
  | .line fd _ => some fd
  | _ => none

/-- Where what is typed goes, once it may go: on a line, which it opens, or in frames where there is
no keyboard; none while the keyboard's queue of connections is full, for another try after
`askAgainMs`. -/
private def Reaches.typing (again : Reaches) : IO (Option Typing) := do
  match ← again.line with
  | .ok fd =>
    return some (.line fd .empty)
  | .error failure =>
    return if queued failure then none else some .frames

/-- How many connections in a row may end before the session's repaint on them was whole and get
another: a client whose repaint ends every worker of its session would else end one after another
for good, and every other client's connection with each. -/
def futileCap : Nat := 3

/-- One attach, which begins on the connection `first`: the terminal's keys and size go to the
session, and the session's output, its title and other sessions' notifications to the terminal. It
ends at a detach, by its key or by another command, the session's end, the loss of the session or a
signal of `handbackSignals`, and hands the terminal back. It owns its connections.

What is typed goes on a line to the session's keyboard, which the client opens once the session let
it in, holding till then what is typed, so that the program reads it after the session took the
terminal's size; where there is no keyboard it goes on the client's connection, in frames. A client
that types on its line says so on its connection, with an empty `input`, at which the session takes
its size, as it does of the client that typed last. The line a resume offers it (`Msg.offer`) it
types as it types what its person does, once it looked at the terminal again after the offer came,
unless they typed anything since the attach began (`Offer.typed`). When its connection ends, the
client connects once more (`Reaches.view`) and attaches at the size its terminal has by then, the
session's repaint going on from what the terminal shows, unless nothing takes another connection,
`futileCap` in a row ended before the session's repaint on them was whole, which its saves' flags
follow (`Msg.saving`), or what is typed goes on the connection, where some of it may be lost: the
attach then ends, its connection lost.

It holds what its connection and its line have not taken, writing it as they take it, and reads its
terminal only while what it holds leaves room (`Attach.room`), so that a program that reads nothing
holds the terminal back and loses nothing of it; leaving, it gives them `replySilenceMs` of silence
to take what is typed, reads what its terminal still holds while it is raw, for at most `replyMs`,
when it held it back, so that the shell that ran the attach reads nothing typed for the session, and
tells `unsent` how many bytes of both they did not take, once the terminal is handed back, when
there are any. -/
private def converse (name : String) (first : UInt32) (again : Reaches) (sampler : Option Sampler)
    (readOnly : Bool) (unsent : Nat → IO Unit) : IO Outcome := do
  -- the connections it has open, which it closes as it ends
  let opened ← IO.mkRef [first]
  let release (fd : UInt32) : IO Unit := do
    opened.modify (·.erase fd)
    close fd
  try
    watching handbackSignals Outcome.stopped fun stops => do
        let detachEnabled :=
          Linger.Os.Env.detachEnabled readOnly (← IO.getEnv "LINGER_NO_DETACH_KEY")
        -- the rights travel as the mode, and the size, 0×0 for a terminal that has none yet, as
        -- itself: a writable client types whatever its size
        let mode : Linger.Session.Mode := if readOnly then .readOnly else .writable
        let (cols, rows) ← winsizeGet stdinFd
        -- the width the client last read of its terminal, read-only or not, for the handback's
        -- tab stops
        let lastWidth ← IO.mkRef cols.toNat
        let saved ← termRaw stdinFd
        let mut lastSize := (cols, rows)
        let mut result : Outcome := .detached
        let mut leaving := false
        -- the client's connection, none between two; what it decoded of it and has yet to write
        -- there; whether the session's repaint on it is whole, and how many before it, in a row,
        -- ended before theirs was
        let mut view := some first
        let mut dec : Decoder := Linger.Session.wire.start
        let mut outbox := Outbox.add {} (.attach mode cols rows)
        let mut whole := false
        let mut futile := 0
        -- where what is typed goes, and what has yet to go there; whether the session has yet to
        -- hear that this client typed; and how many bytes the line that closed had not taken
        let mut typing := Typing.waits
        let mut keys : Outbox := {}
        let mut typed := false
        let mut late := 0
        -- the bytes of the line the session offered, until the client looked at its terminal once
        -- more, and whether anything was typed for the session since the attach began
        let mut offered : List UInt8 := []
        let mut touched := false
        let mut nextSummary : Nat := 0
        -- whether the sampler was asked for a sample the client has not yet taken
        let mut outstanding := false
        let mut summary := ""
        let mut observer := Terminal.Vt.Parser.of (Terminal.Vt.Vt.init 1 1)
        let mut receivedOutput := false
        -- whether the session said anything: one that closes the first connection before it does
        -- never let the attach in
        let mut letIn := false
        let mut titleDirty := false
        -- what the daemon last told of its session's saves, whether the last failed and whether
        -- the one that runs is late (`Wire.Msg.saving`), which the title shows (`saves_shown`)
        let mut saves : Bool × Bool := (false, false)
        let mut previous : Option (List (String × Linger.Display.Status.Attention)) := none
        let mut known : List (String × Nat) := []
        let mut alerts : List (List UInt8) := []
        -- whether the client held its terminal back, its hold full, and how many bytes typed for
        -- the session it could not pass on, for the leave, which a `finally` ends
        let heldBack ← IO.mkRef false
        let untaken ← IO.mkRef 0
        -- whether the terminal sits between the program's sequences and characters, as the
        -- observer last saw it, for the handback, which a `finally` writes and which sees no
        -- `let mut` the loop changes (`leave_titles_last`)
        let atEdge ← IO.mkRef true
        try
          -- only once the terminal is raw: a key typed once the daemon lists this client, ctrl-C
          -- or the detach key among them, is a byte it reads, never the signal of a cooked
          -- terminal; and an ask that began before the client asks, however late its record says
          -- it, is no news, its daemon having dated it by the clock this process reads
          -- (`before_attach_untold`, over the world claim `Clock.Shared`)
          let since ← monotonicMs
          while !leaving do
            if let some s := sampler then
              if outstanding then
                if let some made← s.take then
                  outstanding := false
                  let fresh ←
                    match made with
                    | .ok sampled =>
                      previous := some sampled.statuses
                      known := sampled.known
                      alerts := (alerts ++ sampled.alerts).take alertCap
                      pure sampled.summary
                    | .error _ =>
                      pure (String.singleton (Linger.Display.status.icon .unknown))
                  titleDirty := titleDirty || fresh != summary
                  summary := fresh
                  nextSummary := (← monotonicMs) + 1000
              if !outstanding && (← monotonicMs) ≥ nextSummary then
                s.ask since previous known
                outstanding := true
            if view.isNone then
              match ← again.view with
              | .ok fd =>
                opened.modify (fd :: ·)
                view := some fd
                lastSize ← winsizeGet stdinFd
                dec := Linger.Session.wire.start
                outbox := Outbox.add {} (.attach mode lastSize.1 lastSize.2)
                whole := false
              | .error failure =>
                unless queued failure do
                  result := .lost "connection lost"
                  break
            let room := Linger.Session.process.attachRoom (outbox.held + keys.held)
            if room == 0 then
              heldBack.set true
            let reads := if room == 0 then 0 else POLLIN
            let events (o : Outbox) := if o.frames.isEmpty then POLLIN else POLLIN ||| POLLOUT
            -- it looks again soon while it has no connection or no line yet, or an offer to type
            let trying :=
              view.isNone || !offered.isEmpty || letIn && !readOnly && typing matches .waits
            let fds := #[stdinFd, view.getD closedFd, typing.fd.getD closedFd]
            let evts := #[reads, events outbox, events keys]
            let revs ← poll fds evts (if trying then Int32.ofNat askAgainMs else 200)
            if let some signal← stops.came then
              result := .stopped signal
              leaving := true
              continue
            let size ← winsizeGet stdinFd
            lastWidth.set size.1.toNat
            if size != lastSize && !readOnly && room != 0 && view.isSome then
              lastSize := size
              outbox := outbox.add (.resize size.1 size.2)
            let mut out := ByteArray.empty
            if room == 0 && revs[0]! &&& (POLLHUP ||| POLLERR) != 0 then
              leaving := true
            else if room != 0 && revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
              match ← read stdinFd (USize.ofNat room) with
              | none =>
                leaving := true
              | some bs =>
                let (person, detach) := splitDetach bs detachEnabled
                out := person
                if detach then
                  leaving := true
            -- an offer that comes after the person typed something, or with it, is not typed
            out := out ++ (Session.offer.typed (touched || !out.isEmpty) offered).toByteArray
            offered := []
            if !out.isEmpty && !readOnly then
              touched := true
              match typing with
              | .waits | .line .. =>
                keys := keys.type out
                typed := true
              | .frames =>
                outbox := outbox.add (.input out.toList) out.size
              | .over =>
                pure ()
            if let some fd := typing.fd then
              keys := (← keys.push fd).1
              if typed && outbox.frames.isEmpty then
                outbox := outbox.add (.input [])
                typed := false
            if let some fd := view then
              outbox := (← outbox.push fd).1
            -- the holder says how much of what was typed it gave the program as it closes the line
            if let .line fd said := typing then
              if revs[2]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
                let more := (← (read fd 64).toBaseIO).toOption.join
                let said := said ++ more.getD .empty
                if more.isNone || (Session.talk.answered said).isSome then
                  release fd
                  typing := .over
                  late := keys.held
                  keys := {}
                else
                  typing := .line fd said
            if let some fd := view then
              if revs[1]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
                -- a daemon that stopped accepting resets the connection rather than closing it
                match (← (read fd 65536).toBaseIO).toOption.join with
                | none =>
                  release fd
                  view := none
                  futile := if whole then 0 else futile + 1
                  if leaving then
                    pure ()
                  else if !letIn then
                    result := .unanswered
                    leaving := true
                  else if typing matches .frames || futileCap ≤ futile then
                    result := .lost "connection lost"
                    leaving := true
                  else if !observer.atBoundary then
                    -- the connection ended inside a sequence or a character of the program's, which
                    -- CAN ends, and which the next one's repaint does not go on with
                    writeAll stdoutFd (ByteArray.mk #[0x18])
                    observer := observer.feed [0x18]
                    atEdge.set observer.atBoundary
                | some bs =>
                  let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
                  dec := dec'
                  if Linger.Session.wire.failed dec then
                    result := .lost "invalid response from daemon"
                    leaving := true
                  else if !leaving && !msgs.isEmpty then
                    letIn := true
                    -- what the client writes of a read's messages, `Wire.shown`, is what a
                    -- `serve` attach streams (`subscriptions_exact`)
                    let shown := Linger.Session.Wire.shown msgs
                    if !shown.isEmpty then
                      writeAll stdoutFd (ByteArray.mk shown.toArray)
                      observer := observer.feed shown
                      atEdge.set observer.atBoundary
                      receivedOutput := true
                      -- Reassert even if the application repeats the same OSC title.
                      titleDirty := true
                    -- the last a read tells of the session's saves stands
                    let told :=
                      msgs.filterMap fun
                        | .saving failed late => some (failed, late)
                        | _ => none
                    if let some flags := told.getLast? then
                      whole := true
                      titleDirty := titleDirty || flags != saves
                      saves := flags
                    offered :=
                      (msgs.findSome? fun
                            | .offer bytes => some bytes
                            | _ => none).getD
                        offered
                    match msgs.find? Linger.Session.Wire.Msg.ends with
                    | some (.ended outcome) =>
                      result := .ended (.outcome outcome)
                      leaving := true
                    | some (.exited status) =>
                      result := .ended (.status status)
                      leaving := true
                    | some (.saved signal) =>
                      result := .ended (.saved signal)
                      leaving := true
                    | some (.err msg) =>
                      result := .refused (replyText "attach refused" msg)
                      leaving := true
                    | _ =>
                      leaving := msgs.contains Msg.detached
            -- once the session let the client in, or as it leaves having typed before that
            if !readOnly && typing matches .waits && (letIn || leaving && !keys.frames.isEmpty) then
              if let some way← again.typing then
                typing := way
                if let some fd := way.fd then
                  opened.modify (fd :: ·)
                else
                  outbox := outbox.frame keys
                  keys := {}
            if receivedOutput && titleDirty && !leaving then
              let title :=
                Linger.Display.listing.compose name observer.windowTitle
                  (Linger.Display.listing.attention summary saves.1 saves.2) Terminal.Title.maxChars
              let bytes := Terminal.Title.update observer title
              if !bytes.isEmpty then
                writeAll stdoutFd (ByteArray.mk bytes.toArray)
                titleDirty := false
            if !alerts.isEmpty && observer.atBoundary && !leaving then
              for alert in alerts do
                writeAll stdoutFd (ByteArray.mk alert.toArray)
              alerts := []
          -- a client that leaves holding what was typed gives its line, or its connection, a
          -- `replySilenceMs` of silence to take it, unless the session ended, refused the attach or
          -- is gone
          if result matches .detached | .stopped _ then
            if let some fd := typing.fd then
              keys ← keys.flush fd
            else if let some fd := view.filter fun _ => outbox.typed > 0 then
              outbox ← outbox.flush fd
          untaken.set (late + keys.held + outbox.typed)
        finally
          -- These cleanups are nested, not sequential: a broken stdout must not
          -- prevent termios restoration, and neither failure may leak the socket.
          try
            let leave := Terminal.Render.leaveFrom (← atEdge.get) (← lastWidth.get)
            writeAll stdoutFd (ByteArray.mk leave.toArray)
          finally
            try
              if ← heldBack.get then
                let held ← drained ((← monotonicMs) + Linger.Session.process.replyMs)
                untaken.modify (· + held)
            finally
              termRestore stdinFd saved
        let told ← untaken.get
        if told > 0 then
          unsent told
        return result
  finally
    for fd in ← opened.get do
      close fd

/-- Interactive attach to the session `name` on the connection `fd`, which it owns, and on those it
then makes `again` (`converse`). `readOnly` attaches read-only: output mirrors, keyboard is not
forwarded, detach key still works. The title appends
`sample`'s attention summary, and the terminal hears its notifications: each sample is made on the
attach's one sampler, a thread started before the terminal is raw (`Sampler.start`), so that the
attach starts no thread while it is, and an attach whose process can start none shows no sample.
The sampler is joined after the socket closes, so the daemon sees a detach at once and no sample
outlives the attachment. Once the terminal is handed back, `unsent` hears how many bytes typed for
the session it did not take, when it did not take some. -/
def attach (name : String) (fd : UInt32) (again : Reaches)
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) → List (String × Nat) → IO Sample)
    (readOnly : Bool := false) (unsent : Nat → IO Unit := fun _ => pure ()) : IO Outcome := do
  let sampler ← Sampler.start sample
  try
    converse name fd again sampler readOnly unsent
  finally
    if let some s := sampler then
      s.stop

end Linger.Session.Shell.Client
