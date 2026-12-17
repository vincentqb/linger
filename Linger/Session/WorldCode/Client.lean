module

import Os.CoreCode.Write
import Os.WorldCode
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
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Paths

public section

/-! # Linger.Session.Shell.Client — attach and one-shot conversations

The attach client is deliberately dumb: raw mode, forward stdin bytes
as `input` frames (watching for the detach key), write `output` frames
to stdout, resize on terminal size change (checked each poll round), and
report detach, child exit, a saved session, daemon refusal, transport loss, or a signal that
ended it distinctly. SIGTERM, SIGHUP and SIGINT (`Os.Shell.handbackSignals`) end it as a detach
does, handing the terminal back first, and it reports which of them came.

Detach key: `ctrl-\`, as a terminal sends it by default (0x1C), with xterm's `modifyOtherKeys`
(`CSI 27;5;92~`) or under the kitty keyboard protocol (`CSI 92;5u`, pressed or repeated); set
`LINGER_NO_DETACH_KEY` to disable it for writable attach.
-/

namespace Linger.Session.Shell.Client

open Os.Shell
open Linger.Session.Wire (Msg Decoder)

/-- Connect to a session socket. A nonblocking attempt can fail while a live
listener is busy, so callers must not treat that failure as proof of absence. -/
def connect (name : String) (nonblocking : Bool := false) : IO (Option UInt32) := do
  let path ← Paths.socketPath name
  let r ← unixConnect path nonblocking
  if r ≥ 0 then
    let fd := r.toUInt64.toUInt32
    try
      Paths.checkSpelling path
      return some fd
    catch err =>
      close fd
      throw err
  return none

/-- Write `m`'s complete frame to `fd` with `writeAll`, which waits while a nonblocking `fd` is
full. Throws when the peer is gone or when the write fails. -/
def sendMsg (fd : UInt32) (m : Msg) : IO Unit :=
  writeAll fd (ByteArray.mk (Linger.Session.wire.encode m).toArray)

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
  /-- Nothing arrived within the silence budget of a timed drain. -/
  | silent

/-- Untrusted daemon text made safe for stderr. -/
def replyText (fallback : String) (bytes : List UInt8) : String :=
  Linger.Target.Remote.scrub (String.fromUTF8? (ByteArray.mk bytes.toArray) |>.getD fallback)

/-- The silence budget of every one-shot request: past it the request reports that no reply came,
instead of waiting on a daemon that never answers, as one from before a verb existed or a stopped
one. The process's `replyMs`, the hang bound (`patient`), because a daemon rendering a long
history on a loaded host is silent while it works. -/
def replySilenceMs : Int32 := Int32.ofNat Linger.Session.process.replyMs

/-- Read frames until the daemon closes or the requested terminator arrives, the `dones`th
`done` when it awaits several, decoding on from `dec`, what the conversation decoded before, and
hand `told` each count of the connection's input the daemon says that it dropped
(`Wire.Msg.dropped`). A nonnegative `silenceMs` gives up after that much *silence*: a daemon that
never answers, as a pre-upgrade daemon that drops a verb it does not know without a trace, or a
stopped one, would hang the untimed drain forever, so the deadline has to be owned here. Output
payloads stream to `sink` as they come (`capture` is such a stream); the timeout is per poll round,
so a long reply that keeps arriving never trips it. -/
private def drainReplies (fd : UInt32) (untilDone : Bool) (sink : ByteArray → IO Unit)
    (silenceMs : Int32 := -1) (dec : Decoder := Linger.Session.wire.start) (dones : Nat := 1)
    (told : UInt32 → IO Unit := fun _ => pure ()) : IO Drained := do
  let mut dec : Decoder := dec
  let mut left := dones
  repeat
    let revs ← poll #[fd] #[POLLIN] silenceMs
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      if silenceMs < 0 then
        continue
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
            left := left - 1
            if left == 0 then
              return .done
        | .err msg =>
          return .refused (replyText "request refused" msg)
        | .dropped bytes =>
          told bytes
        | _ =>
          pure ()

/-- Write `bytes` on the nonblocking connection `fd`, attempt after attempt as `Os.Write.next`
decides after each, waiting at most `silenceMs` each time the connection is full: `none` once every
byte is written, and otherwise how the connection ended, `.lost` once its reader is gone and
`.silent` once the reader took no byte for `silenceMs`, as a stopped daemon takes none once the
connection's buffer is full, and whether a byte of `bytes` was written before. -/
def writeWithin (fd : UInt32) (bytes : ByteArray) (silenceMs : Int32 := replySilenceMs) :
    IO (Option (Drained × Bool)) := do
  let mut off : Nat := 0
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
    | .await =>
      let revs ← poll #[fd] #[POLLOUT] silenceMs
      if revs[0]! == 0 then
        return some (.silent, off > 0)
    | .done =>
      return none
    | .gone =>
      return some (.lost "connection lost", off > 0)
  return none

/-- The frames of `ms` and then their fence, an `info` request, as one run of bytes: a daemon
answers the `info`, ending its answer with `done`, only once it stepped every frame before it, as
its framing releases a connection's messages in order (`framing_exact`). Written at once, the
frames and their fence reach a daemon in one read when they fit one write of the connection, and
the daemon steps them in one round, so that the `done` comes before any ending of the session the
frames bring about. -/
def fenced (ms : List Msg) : ByteArray :=
  ByteArray.mk ((ms ++ [Msg.info]).flatMap Linger.Session.wire.encode).toArray

/-- Await the `done` of each of `fences` fences written on `fd` whose answer has not come
(`fenced`), decoding on from `dec`, what the connection decoded before, within `silenceMs` of
silence: how the conversation ended, `.done` once the last came, which confirms every frame written
before its fence, and the most bytes of the connection's input the daemon said that it dropped
(`Wire.Msg.dropped`), the count it tells being of all the connection's input, or `dropped`, the
most it said before, when it said no more. -/
def confirmed (fd : UInt32) (dec : Decoder) (fences : Nat) (silenceMs : Int32 := replySilenceMs)
    (dropped : Nat := 0) : IO (Drained × Nat) := do
  if fences == 0 then
    return (.done, dropped)
  let told ← IO.mkRef dropped
  let ended ←
    drainReplies fd true (fun _ => pure ()) silenceMs dec fences fun bytes =>
        told.modify (max · bytes.toNat)
  return (ended, ← told.get)

/-- Send `m` on the connection `fd` and read its replies, given up after `silenceMs` of silence,
the output a reply carries going to `sink`: how the conversation ended. The caller keeps the
connection and closes it. -/
def oneShotOn (fd : UInt32) (m : Msg) (sink : ByteArray → IO Unit) (untilDone : Bool := true)
    (silenceMs : Int32 := replySilenceMs) : IO Drained := do
  -- a daemon that stopped accepting resets the connection, so the request cannot be sent
  try
    sendMsg fd m
  catch _ =>
    return .lost "connection lost"
  drainReplies fd untilDone sink silenceMs

/-- One-shot request/reply, given up after `silenceMs` of silence (`replySilenceMs` unless the
caller passes a negative budget, as a wait for a program's end does), the output a reply carries
going to `sink`. `none` means no live daemon; every connected conversation preserves its actual
outcome. -/
def oneShot (name : String) (m : Msg) (sink : ByteArray → IO Unit) (untilDone : Bool := true)
    (silenceMs : Int32 := replySilenceMs) : IO (Option Drained) := do
  match ← connect name with
  | none =>
    return none
  | some fd =>
    try
      return some (← oneShotOn fd m sink untilDone silenceMs)
    finally
      close fd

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

/-- A fixed checkpoint view. Redraw from the original snapshot on each resize SIGWINCH tells, one
that ended at the size it began at too, or, where SIGWINCH is not heard, on a change of the
terminal's size (`Os.Shell.Resizes`); discard input except the detach key. The title shows the
glyph of `status`'s state, the saved session's.
Ownership was released after loading, so this viewer cannot block another process from
resuming the session. A signal of `handbackSignals` ends it as the detach key does, and it answers
`stopped` with the first that came, even during the handback (`watching`). It writes whole repaints,
each of which leaves the terminal between sequences and characters (`replay_restores`), and whole
titles, so its handback is `Terminal.Render.leaveFrom true`, with no CAN, its tab stops for the
width the viewer last read of its terminal, 0 before it reads one (`lastWidth`). -/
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
          writeAll stdoutFd (ByteArray.mk (Terminal.Title.update view title).toArray)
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

/-- One attach conversation; it owns the socket. It asks to attach only once its terminal is raw,
where ctrl-C and the detach key are bytes it reads, so that the daemon lists no client whose keys a
cooked terminal would turn into signals, and a request that fails still hands the terminal back.
`sample` computes the title's
attention summary on its own task, one second after the previous sample completed, from when the
client asked to attach, by the host's monotonic clock, and the statuses and the asks known of the
previous successful sample, `none` and none for the first; a failed sample shows the unknown
icon. The notifications a sample brings are written whole, once the terminal is between
the program's sequences, as a title is (`Terminal.Title.update`), at most `alertCap` held. A signal of `handbackSignals` ends it as a detach does,
the terminal handed back on the same path, and it answers `stopped` with the first that came,
even during the handback (`watching`). The handback begins with CAN when the program's output left
the terminal inside a sequence or a character, as the observer saw it, so that no prefix of it
changes the title (`Terminal.Render.leaveFrom`, `leave_titles_last`), and its tab stops are for
the width the client last read of its terminal. -/
private def converse (name : String) (fd : UInt32)
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) → List (String × Nat) → IO Sample)
    (readOnly : Bool) (pending : IO.Ref (Option (Task (Except IO.Error Sample)))) : IO Outcome := do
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
        let mut dec : Decoder := Linger.Session.wire.start
        let mut result : Outcome := .detached
        let mut leaving := false
        let mut nextSummary : Nat := 0
        let mut summary := ""
        let mut observer := Terminal.Vt.Vt.init 1 1
        let mut receivedOutput := false
        -- whether the daemon sent anything: one that closes first never let the attach in
        let mut heard := false
        let mut titleDirty := false
        let mut previous : Option (List (String × Linger.Display.Status.Attention)) := none
        let mut known : List (String × Nat) := []
        let mut alerts : List (List UInt8) := []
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
          sendMsg fd (.attach mode cols rows)
          while !leaving do
            if let some task← pending.get then
              if ← IO.hasFinished task then
                pending.set none
                let fresh ←
                  match ← IO.wait task with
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
            if (← pending.get).isNone && (← monotonicMs) ≥ nextSummary then
              pending.set (some (← IO.asTask (sample since previous known) Task.Priority.dedicated))
            let revs ← poll #[stdinFd, fd] #[POLLIN, POLLIN] 200
            if let some signal← stops.came then
              result := .stopped signal
              leaving := true
              continue
            let size ← winsizeGet stdinFd
            lastWidth.set size.1.toNat
            if size != lastSize && !readOnly then
              lastSize := size
              sendMsg fd (.resize size.1 size.2)
            if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
              match ← read stdinFd 65536 with
              | none =>
                leaving := true
              | some bs =>
                if !bs.isEmpty then
                  let (out, detach) := splitDetach bs detachEnabled
                  if !out.isEmpty && !readOnly then
                    sendMsg fd (.input out.toList)
                  if detach then
                    leaving := true
            if revs[1]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
              match ← read fd 65536 with
              | none =>
                result := if heard then .lost "connection lost" else .unanswered
                leaving := true
              | some bs =>
                if !bs.isEmpty then
                  heard := true
                  let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
                  dec := dec'
                  if Linger.Session.wire.failed dec then
                    result := .lost "invalid response from daemon"
                    leaving := true
                  else if !leaving then
                    -- what the client writes of a read's messages, `Wire.shown`, is what a
                    -- `serve` attach streams (`subscriptions_exact`)
                    let shown := Linger.Session.Wire.shown msgs
                    if !shown.isEmpty then
                      writeAll stdoutFd (ByteArray.mk shown.toArray)
                      observer := observer.observe shown
                      atEdge.set observer.atBoundary
                      receivedOutput := true
                      -- Reassert even if the application repeats the same OSC title.
                      titleDirty := true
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
                      pure ()
            if receivedOutput && titleDirty && !leaving then
              let title :=
                Linger.Display.listing.compose name observer.windowTitle summary
                  Terminal.Title.maxChars
              let bytes := Terminal.Title.update observer title
              if !bytes.isEmpty then
                writeAll stdoutFd (ByteArray.mk bytes.toArray)
                titleDirty := false
            if !alerts.isEmpty && observer.atBoundary && !leaving then
              for alert in alerts do
                writeAll stdoutFd (ByteArray.mk alert.toArray)
              alerts := []
        finally
          -- These cleanups are nested, not sequential: a broken stdout must not
          -- prevent termios restoration, and neither failure may leak the socket.
          try
            let leave := Terminal.Render.leaveFrom (← atEdge.get) (← lastWidth.get)
            writeAll stdoutFd (ByteArray.mk leave.toArray)
          finally
            termRestore stdinFd saved
        return result
  finally
    close fd

/-- Interactive attach. `readOnly` attaches read-only: output mirrors, keyboard is not
forwarded, detach key still works. The title appends
`sample`'s attention summary, and the terminal hears its notifications. An outstanding sample is
joined after the socket closes, so the daemon sees a detach at once and no sample outlives the
attachment. -/
def attach (name : String) (fd : UInt32)
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) → List (String × Nat) → IO Sample)
    (readOnly : Bool := false) : IO Outcome := do
  let pending ← IO.mkRef (none : Option (Task (Except IO.Error Sample)))
  try
    converse name fd sample readOnly pending
  finally
    if let some task← pending.get then
      discard <| IO.wait task

end Linger.Session.Shell.Client
