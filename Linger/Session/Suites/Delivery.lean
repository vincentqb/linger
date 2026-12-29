module

public import Verify.Harness
public import Linger.Session.WorldCode.Daemon.Hold
public import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.Suites.Worker
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Machine
import Linger.Session.Tests.Delivery
import Linger.Session.Tests.Reads

public section

/-! # Linger.Session.Suites.Delivery — replay, framing and close deadlines through the real effect interpreter -/

namespace Linger.Session.Suites.Delivery

open Verify.Harness
open Os.Shell
open Terminal
open Linger.Session.Shell.Daemon
open Linger.Session.Suites.Worker

/-- What a peer has decoded from the real wire stream so far. -/
structure Received where
  /-- The frame decoder's state between reads. -/
  decoder : Wire.Decoder := {}
  /-- Output bytes, in arrival order. -/
  bytes : ByteArray := .empty
  /-- Each ending frame: the count of output bytes before it, and the ending it reports. -/
  endings : List (Nat × Outcome) := []
  /-- Each error frame's message. -/
  errors : List (List UInt8) := []
  /-- Whether every frame stayed within the decoder's bound. -/
  bounded : Bool := true
  /-- Whether the peer reached end of file. -/
  eof : Bool := false
  /-- How many `done`s came, each the end of an answer. -/
  dones : Nat := 0
  /-- Each notice that the daemon dropped output it owed (`Wire.Msg.missed`): the count of output
  bytes before it, and the rows it says entered the history meanwhile and how many of them the
  repaint after it still holds. -/
  missed : List (Nat × Nat × Nat) := []
  /-- Each size the daemon told of the screen the repaint after it shows (`Wire.Msg.sized`): the
  count of output bytes before it, and the screen's columns and rows. -/
  sizes : List (Nat × UInt32 × UInt32) := []
  /-- The bytes of `info` answers' text that came (`Wire.Msg.infoReply`). -/
  answered : Nat := 0
  /-- Each telling of the session's saves (`Wire.Msg.saving`): the count of output bytes before it,
  and whether it says the last save failed and whether it says the one that runs is late. -/
  saving : List (Nat × Bool × Bool) := []

/-- Decode the real wire stream, recording the ending's position among output bytes: all that the
peer's socket holds, or at most `most` bytes of it, as a client that reads slowly takes them. -/
def receive (peer : UInt32) (r : Received) (most : Option Nat := none) : IO Received := do
  let mut r := r
  let mut left := most
  while !r.eof && left != some 0 do
    match ← read peer (USize.ofNat (min 65536 (left.getD 65536))) with
    | none =>
      r := { r with eof := true }
    | some chunk =>
      if chunk.isEmpty then
        break
      left := left.map (· - chunk.size)
      let (decoder, msgs) := r.decoder.feed chunk.toList
      r := { r with decoder }
      for msg in msgs do
        match msg with
        | .output bytes =>
          r :=
            { r with
              bytes := r.bytes ++ ByteArray.mk bytes.toArray
              bounded := r.bounded && bytes.length ≤ Session.outputChunk }
        | .ended outcome =>
          r := { r with endings := r.endings ++ [(r.bytes.size, outcome)] }
        | .err bytes =>
          r := { r with errors := r.errors ++ [bytes] }
        | .done =>
          r := { r with dones := r.dones + 1 }
        | .infoReply bytes =>
          r := { r with answered := r.answered + bytes.length }
        | .missed entered kept =>
          r := { r with missed := r.missed ++ [(r.bytes.size, entered, kept)] }
        | .sized cols rows =>
          r := { r with sizes := r.sizes ++ [(r.bytes.size, cols, rows)] }
        | .saving failed late =>
          r := { r with saving := r.saving ++ [(r.bytes.size, failed, late)] }
        | _ =>
          r := { r with bounded := false }
  return r

/-- What came for the client at `fd` since `got`, a connection its daemon reset read as one that
ended. -/
private def taken (fd : UInt32) (got : Received) : IO Received := do
  try
    receive fd got
  catch _ =>
    pure { got with eof := true }

/-- Fill the actual kernel send buffer without reading the peer. No sleep-based
assumption about socket buffer sizes; writable readiness decides when to stop. -/
def stall (rt : Rt Session.impl) (fd : UInt32) : IO (Rt Session.impl) := do
  let mut rt := rt
  for _ in [:512] do
    let some c := rt.conn? fd | break
    let ready ← poll #[fd] #[POLLOUT] 0
    if ready[0]! &&& POLLOUT == 0 then
      break
    match ← flushConn rt.paint (← monotonicMs) rt.standing c with
    | none =>
      rt ← rt.closeConn fd
      break
    | some c =>
      rt := rt.setConn c
  return rt

/-- What a connection's bytes do, read as the daemon reads them, through linger's framing
(`Linger.Session.framer`): the connection's framer takes them, then gives one release a round, each
pumped through the effect interpreter, until it holds nothing or the connection closes, which drops
what it holds; a round's end then writes what the connection is owed (`turn`). A closing connection
reads nothing, and one the runtime holds no transport for, which a check planted in the session
only, reads through a framer of its own. -/
def deliver (rt : Rt Session.impl) (fd : UInt32) (bytes : List UInt8) : IO (Rt Session.impl) := do
  let owned : Option Conn := rt.conn? fd
  if owned.any (·.closing) then
    return rt
  let mut f : Session.Framer :=
    Session.framer.take (owned.elim Session.framer.start (·.framer)) bytes
  let mut rt := rt
  for _ in [:f.held.length + 1] do
    if !Session.framer.holds f then
      break
    let (rest, released) := Session.framer.release f fd.toNat
    f := rest
    if let some c := rt.conn? fd then
      rt := rt.setConn { c with framer := rest }
    rt ← pump rt released
    if owned.isSome && !(rt.conn? fd).any (!·.closing) then
      break
  return rt

/-- Once the peer resumes, drive production polling and effect execution until
the expected stream arrives, or EOF makes an incomplete stream fail; a stream that never comes
is reported as the hang guard's (`hung`). -/
def collect (rt : Rt Session.impl) (peer : UInt32) (size : Nat) (wantEof : Bool := false) :
    IO (Rt Session.impl × Received) := do
  let mut rt := rt
  let mut r : Received := {}
  let deadline := (← IO.monoMsNow) + hangMs
  let mut came := false
  while (← IO.monoMsNow) < deadline do
    r ← receive peer r
    if r.eof || (!wantEof && r.bytes.size ≥ size) then
      came := true
      break
    if rt.conns.isEmpty then
      IO.sleep 1
    else
      rt ← oneRound rt
  unless came do
    hung s!"{size} bytes{if wantEof then " and their end" else ""} to reach the peer"
  return (rt, r)

/-- One round of the worker's loop as the daemon runs it (`Daemon.run`), its poll sleeping `limitMs`
at most, with the events it stepped: a round that heard nothing, with no tick of the session due,
steps nothing, and its end writes what its clients are owed (`settle`). -/
private def loopEvents (rt : Rt Session.impl) (limitMs : Nat) : IO (Rt Session.impl × List Event) :=
  do
  let (rt, heard) ← pollRound rt (some limitMs)
  let now ← monotonicMs
  if heard.isEmpty && (Session.impl.wake rt.st).all (now < ·) then
    return (← settle rt, [])
  else
    let events := heard ++ [.tick now]
    return (← turn rt events, events)

/-- The worker after one round of its loop as the daemon runs it (`loopEvents`). -/
private def loopRound (rt : Rt Session.impl) (limitMs : Nat) : IO (Rt Session.impl) :=
  return (← loopEvents rt limitMs).1

/-- How long a round of the worker's loop that waits for a client may sleep, in milliseconds. -/
private def restRoundMs : Nat := 100

/-- The worker `rt` after the rounds of its loop in which its client, at `peer`, read all that came
as it came, after `got`, until `enough` said that it had read what the check waits for, `what`, or
its connection ended, under the hang guard; and what the client had read then. -/
private def readsOn (rt : Rt Session.impl) (peer : UInt32) (got : Received) (what : String)
    (enough : Received → IO Bool) : IO (Rt Session.impl × Received) := do
  let mut rt := rt
  let mut got := got
  let mut over := false
  let deadline := (← IO.monoMsNow) + hangMs
  while !over && (← IO.monoMsNow) < deadline do
    -- a cut with bytes unread resets the connection, which ends it as the end of file does
    got ← taken peer got
    over := (← enough got) || got.eof
    unless over do
      rt ← loopRound rt restRoundMs
  unless over do
    hung what
  return (rt, got)

/-- A look whether a client's terminal, 80 columns by 24 rows, shows what the session's terminal
`vt` shows, of what the client read so far: each look writes the terminal what came since the last,
so that a client looked at as it reads costs what writing it once does. -/
private def showsScreen (vt : Vt.Vt) : IO (Received → IO Bool) := do
  let screen := Render.screenText vt
  let client ← IO.mkRef (Vt.Vt.init 80 24, 0)
  return fun got => do
    client.modify fun (v, fed) =>
        (v.feed (got.bytes.extract fed got.bytes.size).toList, got.bytes.size)
    return Render.screenText (← client.get).1 == screen

/-- What the worker `rt` owes its client `fd`, in bytes (`Outbox.owed`). -/
private def owes (rt : Rt Session.impl) (fd : UInt32) : Nat :=
  (rt.conn? fd).elim 0 fun c => Session.Outbox.owed Session.outbox c.box

/-- Whether the worker `rt` is to draw its client `fd` anew: the client's outbox holds a restart. -/
private def redraws (rt : Rt Session.impl) (fd : UInt32) : Bool :=
  (rt.conn? fd).any fun c => (Session.outbox.held c.box).any (·.restarts)

/-- Whether the worker `rt` still serves its client `fd`, whose peer read `got`: the client was
neither cut nor told of an ending or an error, and every frame it read was whole and bounded. -/
private def serves (rt : Rt Session.impl) (fd : UInt32) (got : Received) : Bool :=
  (rt.conn? fd).any (!·.closing) && !got.eof && got.endings.isEmpty && got.errors.isEmpty &&
    !got.decoder.errored &&
    got.bounded

/-- Run `f` over a worker of a session of one connection, over a socket pair: the client's end,
`peer`, and the daemon's, `fd`. The cleanup closes the daemon's ends the runtime's record of its
open transports still holds (`Rt.owned`), whatever `f` did or raised, and the client's end unless
`f` closed it itself (`closesPeer`): the checks run beside each other (`together`), and a descriptor
closed twice may close another check's, which the kernel gave the freed number meanwhile. -/
private def withPair (dir tag : String) (vt : Terminal.Vt.Vt)
    (f : Rt Session.impl → UInt32 → UInt32 → IO Unit) (closesPeer : Bool := false) : IO Unit := do
  let path := s!"{dir}/{tag}.sock"
  let listener ← unixListen path
  let idle ← unixListen s!"{path}.idle"
  try
    let peer ← connectedOr "the delivery socket pair's peer" (← unixConnect path)
    let accepted ← accept listener
    if accepted < 0 then
      throw (IO.userError "delivery socket pair was not accepted")
    let fd := accepted.toUInt64.toUInt32
    let owned ← IO.mkRef [fd]
    try
      setNonblock listener
      setNonblock idle
      setNonblock peer
      setNonblock fd
      let st := (Session.step (.boot vt [] []) (.connected fd.toNat)).1
      withChannel fun channel => do
          -- an independent idle listener stands for the terminal, which no round reads
          let rt ← runtime channel st listener idle [{ fd }]
          f { rt with owned } peer fd
    finally
      unless closesPeer do
        close peer
      for own in ← owned.modifyGet fun fds => (fds, []) do
        close own
  finally
    close listener
    close idle
    IO.FS.removeFile path
    IO.FS.removeFile s!"{path}.idle"

private def largeReplay (dir : String) (marks : Bool) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedScreen marks
    | throw (IO.userError "large delivery fixture is not an accepted checkpoint")
  let label := if marks then "marks" else "colours"
  let repaint := ByteArray.mk (Render.synced vt).toArray
  let live := "\r\nlive-after-replay!".toUTF8
  let expected := repaint ++ live
  withPair dir label vt fun rt peer fd => do
      expect (repaint.size > outbufCap) s!"delivery/{label}/exceeds-cap"
      let request := Wire.encode (.attach .readOnly 0 0)
      writeAll peer (ByteArray.mk request.toArray)
      let rt ← oneRound rt
      let rt ← stall rt fd
      let ready ←
        if (rt.conn? fd).isSome then
          poll #[fd] #[POLLOUT] 0
        else
          pure #[0]
      expect ((rt.conn? fd).isSome && ready[0]! &&& POLLOUT == 0)
          s!"delivery/{label}/stalled-client-retained"
      let rt ← turn rt [.ptyOut live.toList]
      let began ← IO.monoMsNow
      let (rt, got) ← collect rt peer expected.size
      IO.println
          s!"delivery/{label}: received {got.bytes.size} / {expected.size} output bytes \
      in {(← IO.monoMsNow) - began} ms; pending={(rt.conn? fd).any (·.pending)}"
      expect (got.bytes == expected) s!"delivery/{label}/exact-replay-then-live"
      -- the attach is told its size before the repaint, and the session's saves once, after the
      -- repaint and before the output that follows it (`saves_shown`)
      expect
          (!got.eof && !got.decoder.errored && got.bounded &&
            got.sizes == [(0, UInt32.ofNat vt.colCount, UInt32.ofNat vt.rowCount)] &&
            got.saving == [(repaint.size, false, false)])
          s!"delivery/{label}/live-framing"

private def exitTail (dir : String) : IO Unit :=
  withPair dir "exit" (Terminal.Vt.Vt.init 20 5) fun rt peer fd => do
    let st := (Tests.Reads.run rt.st [.bytes fd.toNat (Wire.encode (.attach .writable 20 5))]).1
    let mut rt := { rt with st }
    let mut expected := ByteArray.empty
    for i in [:16] do
      let bytes := List.replicate Session.outputChunk (UInt8.ofNat (0x41 + i))
      expected := expected ++ ByteArray.mk bytes.toArray
      let (rt', feedback) ← runEffect rt (.send fd.toNat (.output bytes))
      rt ← turn rt' feedback
    rt ← stall rt fd
    expect ((rt.conn? fd).any (·.pending)) "delivery/exit/actually-stalled"
    rt ← turn rt [.childExited (.signaled 9)]
    let (_, got) ← collect rt peer expected.size true
    IO.println s!"delivery/exit: received {got.bytes.size} / {expected.size} output bytes"
    expect (got.bytes == expected) "delivery/exit/exact-tail"
    expect (got.endings == [(expected.size, .signaled 9)]) "delivery/exit/ending-follows-tail"
    expect (got.eof && !got.decoder.errored && got.decoder.buf.isEmpty) "delivery/exit/clean-eof"

/-- An attach and a resize in one read: the framer releases the attach in one round and the
resize in the next, so the peer is painted the screen the attach found, and the session then
takes the resize. -/
def snapshotOrder (dir : String) : IO Unit := do
  let vt := (Terminal.Vt.Vt.init 20 5).feed "snapshot".toUTF8.toList
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "snapshot" vt fun rt peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .writable 20 5) ++ Wire.encode (.resize 21 6))
      let (_, got) ← collect rt peer expected.size
      expect (got.bytes == expected && rt.st.vt.colCount == 21 && rt.st.vt.rowCount == 6)
          "delivery/snapshot/attach-event-point"

/-- A correct-looking repaint must leave the next glyph on the same row as
uninterrupted output. Drive the captured replay and following bytes through
real sockets, covering each cursor slot and a marked wide margin cell. The attach is told the
session's saves once, between the repaint and the output (`saves_shown`). -/
def pendingWrap (dir : String) : IO Unit := do
  for (glyph, text) in [("narrow", "abcd"), ("wide", "ab漢\u0301")] do
    for (slot, before, after) in
      [("active", "", "X"), ("saved", "\x1b7\r", "\x1b8X"),
        ("stash", "\x1b[?1049h", "\x1b[?1049lX")] do
      let vt := (Vt.Vt.init 4 2).feed (text ++ before).toUTF8.toList
      let live := after.toUTF8
      let repaint := ByteArray.mk (Render.synced vt).toArray
      let expected := repaint ++ live
      withPair dir s!"pending-{slot}-{glyph}" vt fun rt peer fd => do
          let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
          let rt ← turn rt [.ptyOut live.toList]
          let (_, got) ← collect rt peer expected.size
          let received := (Vt.Vt.init 4 2).feed got.bytes.toList
          let continued := vt.feed live.toList
          expect
              (got.bytes == expected && !got.eof && !got.decoder.errored && got.bounded &&
                got.saving == [(repaint.size, false, false)] &&
                Render.screenText received == Render.screenText continued &&
                Render.screenText continued == (text ++ "\nX\n").toUTF8.toList)
              s!"delivery/pending/{slot}-{glyph}"

private def repeatedAttach (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "repeat" vt fun rt peer fd => do
      let request := Wire.encode (.attach .writable 20 5)
      let rt ← deliver rt fd (request ++ request)
      -- An error is behind the repaint, so collect until the connection has
      -- produced both responses rather than stopping at the first frame.
      let rt ← stall rt fd
      let got ← receive peer {}
      expect
          (got.bytes == expected && got.errors == ["already attached".toUTF8.toList] &&
            (rt.conn? fd).isSome)
          "delivery/repeat/one-replay-per-connection"

/-- A repaint asked of a connection that was repainted already follows the first: the outbox
holds it after what it owes (`Outbox.Held.place`), and the connection stays, its peer shown both
whole and in order. Ordinary repeated attach never asks for it. The session's saves are told once,
by the attach after its repaint, and the repaint asked again tells nothing of them
(`saves_shown`). -/
def duplicateEffect (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "duplicate-effect" vt fun rt peer fd => do
      -- the attach's round ends, which begins its repaint: one that has not begun gives way
      let rt ← turn (← deliver rt fd (Wire.encode (.attach .readOnly 0 0))) []
      let (rt, feedback) ← runEffect rt (.replay fd.toNat (Replay.start vt))
      let (rt, got) ← collect rt peer (2 * expected.size)
      expect
          (feedback.isEmpty && (rt.conn? fd).isSome && got.bytes == expected ++ expected &&
            !got.decoder.errored &&
            got.bounded &&
            got.saving == [(expected.size, false, false)])
          "delivery/repeat/second-replay-follows"

/-- A queued reply may precede the attach message; its short-write remainder
must precede the captured replay, just as later PTY output must follow it. The replies end with the
first the socket cuts short, so that the client is owed less, as it attaches, than one is drawn anew
for, however long it takes to read it (`Outbox.limits`). -/
def prefixOrder (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  withPair dir "prefix" vt fun rt peer fd => do
      let mut rt := rt
      let mut preceding := ByteArray.empty
      while !(rt.conn? fd).any (·.pending) && preceding.size < outbufCap do
        let (rt', events) ←
          runEffect rt (.send fd.toNat (.output (List.replicate Session.outputChunk 0x41)))
        rt ← turn rt' events
        preceding := preceding ++ ByteArray.mk (Array.replicate Session.outputChunk 0x41)
      let short := (rt.conn? fd).any (·.pending)
      rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      rt ← turn rt [.ptyOut [0x5A]]
      let expected := preceding ++ ByteArray.mk (Render.synced vt).toArray ++ "Z".toUTF8
      let (_, got) ← collect rt peer expected.size
      expect (short && got.bytes == expected && !got.eof && !got.decoder.errored)
          "delivery/prefix/queued-reply-replay-live"

/-- A title a program sets of more bytes than a terminal keeps, which it cuts between glyphs to
`Vt.Ref.titleCap` bytes, with four-byte characters and a newline in it, fits one slice of replay,
and replay must sanitize it as the renderer does. The check also holds the title kept to a newline,
which replay must sanitize, and a four-byte character, which it must encode, as the renderer does.
The attach is told the session's saves once, after the repaint (`saves_shown`). -/
def titleChunks (dir : String) : IO Unit := do
  let set := String.ofList (List.replicate 5 '𝄞' ++ ['\n'] ++ List.replicate 4095 'α')
  let vt := (Terminal.Vt.Vt.init 20 5).feed s!"\x1b]2;{set}\x07".toUTF8.toList
  let title := vt.windowTitle.toList
  let kept := title.contains '\n' && title.any (·.toNat > 0xFFFF)
  withPair dir "title" vt fun rt peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      let expected := ByteArray.mk (Render.synced vt).toArray
      let (_, got) ← collect rt peer expected.size
      expect
          (kept && got.bytes == expected && !got.decoder.errored && got.bounded &&
            got.saving == [(expected.size, false, false)])
          (if kept then "delivery/title/exact-sanitized-chunks"
          else "delivery/title: the title the terminal kept lacks '\\n' or a four-byte character")

/-- A repaint weighs nothing against the cap, and live output past it restarts a client that does
not read rather than cutting it: at the end of every round, its outbox owes at most `outbufCap`
and the one output frame of the round, and once it passed the cap it holds a restart, which drops
the output after it. Check what it owes after every round, through the restart, which only the cap
gives it before what it owes is `Outbox.limits.staleMs` old: a play that takes longer than that to
pass the cap checks nothing of it, and is played again (`inTime`). -/
def liveBound (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedScreen false
    | throw (IO.userError "large delivery fixture was refused")
  let chunk := List.replicate Session.outputChunk 0x42
  let frame := (Session.wire.encode (.output chunk)).length
  inTime fun play tell =>
      withPair dir s!"bound-{play}" vt fun rt _peer fd => do
        let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
        rt ← stall rt fd
        let began ← monotonicMs
        let mut bounded := true
        let mut restarted : Option Nat := none
        for _ in [:outbufCap / Session.outputChunk + 2] do
          bounded := bounded && owes rt fd ≤ outbufCap + frame
          if restarted.isNone && redraws rt fd then
            restarted := some ((← monotonicMs) - began)
          let (rt', feedback) ← runEffect rt (.send fd.toNat (.output chunk))
          rt ← turn rt' feedback
        tell (restarted.all (· < Session.Outbox.limits.staleMs))
            (bounded && restarted.isSome && (rt.conn? fd).isSome)
            (expect · "delivery/bound/live-restarts")

/-- The lines `stall`'s program prints, each of 63 `x`s and a newline: 6 MiB of them, half as
much again as a client's cap, `outbufCap`. -/
private def floodLines : Nat := 6 * 1024 * 1024 / 64

/-- What `stall`'s program prints last, which its screen then shows. -/
private def floodMark : String := "stall-marker"

/-- The worker told what the terminal `master` holds, as its holder tells it what it reads: each
read an item, at most sixteen, once the worker took those before, waiting for the first 100 ms at
most. -/
private def readAs (rt : Rt Session.impl) (master : UInt32) : IO (Rt Session.impl) := do
  unless rt.items.size == 0 do
    return rt
  discard <| poll #[master] #[POLLIN] 100
  let mut rt := rt
  for _ in [:16] do
    match ← (read master 65536).toBaseIO with
    | .ok (some bytes) =>
      if bytes.isEmpty then
        break
      rt := told rt [.ptyOut bytes.toList]
    | _ =>
      break
  return rt

/-- `stallFlood`'s rounds, of the worker `rt`, whose client `fd`, at the other end `peer`, reads
nothing while the program at the terminal `master` prints, once `trigger` exists. -/
private def stallRounds (rt : Rt Session.impl) (peer fd master : UInt32) (trigger : String) :
    IO Unit := do
  let boot := rt.st.vt
  let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
  let marked (v : Vt.Vt) : Bool :=
    has ((String.fromUTF8? (ByteArray.mk (Render.screenText v).toArray)).getD "") floodMark
  -- the client reads nothing while the program prints
  IO.FS.writeFile trigger ""
  let mut largest := 0
  let mut total := 0
  let printedBy := (← IO.monoMsNow) + hangMs
  while !marked rt.st.vt && (← IO.monoMsNow) < printedBy do
    let (next, events) ← pollRound (← readAs rt master) (limitMs := some 0)
    let read :=
      events.foldl
        (fun n event =>
          match event with
          | .ptyOut bytes => n + bytes.length
          | _ => n)
        0
    largest := max largest read
    total := total + read
    rt ← turn next events
  unless marked rt.st.vt do
    hung "the daemon to read the stall's last line"
  let kept := (rt.conn? fd).any (!·.closing)
  -- the client reads again, until it shows what the session shows
  let shows ← showsScreen rt.st.vt
  let (rt', got) ← readsOn rt peer {} "the stalled client to show the session's screen" shows
  rt := rt'
  let same := marked rt.st.vt && (← shows got)
  IO.println
      s!"delivery/stall: the program printed {total} bytes, at most {largest} in one round; \
      the client read {got.bytes.size} bytes of output and {got.missed.length} notices of \
      output dropped"
  expect (total > outbufCap) s!"delivery/stall/past-cap ({total} bytes)"
  expect (kept && serves rt fd got) "delivery/stall/still-attached"
  expect same "delivery/stall/current-screen"
  expect (!got.missed.isEmpty && got.saving == [((Render.synced boot).length, false, false)])
      "delivery/stall/told-dropped"

/-- A client that stops reading while its session's program prints far past its cap, `outbufCap`, is
never cut: once it reads again it is still attached and shows the session's screen, its daemon
having dropped output it owed it, as its cap or the age of that output had it (`Outbox.limits`),
said so (`Wire.Msg.missed`) and repainted the session as it then stood. It was told the session's
saves once, as it attached, after the repaint of the screen it attached to, and not again at the
restart, which changes none of them (`saves_shown`).
The program, `floodProbe`, prints under a real terminal, which the check reads as the session's
holder does (`readAs`), and the rounds, driven by hand, report the most output one round took, which
is the most a client is owed past its cap between two of its daemon's looks at it. -/
def stallFlood (dir : String) : IO Unit := do
  let trigger := s!"{dir}/stall.go"
  let stop := s!"{dir}/stall.stop"
  withPair dir "stall" (Vt.Vt.init 80 24) fun rt peer fd => do
      let (pid, master) ←
        spawnPty 80 24 "" (← IO.appPath).toString #["--delivery-flood", trigger, stop]
      try
        setNonblock master
        stallRounds rt peer fd master trigger
      finally
        IO.FS.writeFile stop ""
        unless ← waitFor hangMs (return (← peekNohang pid) != .running) do
          discard <| signalChild pid 9
          discard <| await "the stall's program to end" (return (← peekNohang pid) != .running)
        discard (reapNohang pid)
        close master

/-- The `n`th `Session.outputChunk` bytes a program prints in the checks of a client a second
behind: numbered lines of 64 bytes, no two alike, each a row of an 80-column screen. -/
private def numbered (n : Nat) : List UInt8 :=
  let lines := Session.outputChunk / 64
  (List.range lines).flatMap fun i =>
    let number := toString (n * lines + i)
    (number.pushn 'x' (62 - number.length) ++ "\r\n").toUTF8.toList

/-- The worker `rt` once its client `fd` attached, with no size of its own, and read at `peer` the
repaint it is shown; and what it read. -/
private def attached (rt : Rt Session.impl) (peer fd : UInt32) : IO (Rt Session.impl × Received) :=
  do
  let repaint := Render.synced rt.st.vt
  collect (← deliver rt fd (Wire.encode (.attach .readOnly 0 0))) peer repaint.length

/-- The worker `rt` once its session's program printed for as long as its client `fd`, which reads
none of it, is owed at most `most` bytes and is not to be drawn anew: the chunks `numbered` gives, a
round each; and how many. -/
private def printsPast (rt : Rt Session.impl) (fd : UInt32) (most : Nat) :
    IO (Rt Session.impl × Nat) := do
  let mut rt := rt
  let mut printed := 0
  while owes rt fd ≤ most && !redraws rt fd && printed * Session.outputChunk ≤ outbufCap do
    rt ← turn rt [.ptyOut (numbered printed)]
    printed := printed + 1
  return (rt, printed)

/-- Whether a client that read `got`, `boot` bytes of it before its session's program printed
`printed` chunks (`numbered`), was told once that it missed output, and exactly how much: of the
lines the program printed, those it was sent before it was told, and those it was told entered the
history since. -/
private def toldMissed (got : Received) (boot printed : Nat) : Bool :=
  match got.missed with
  | [(since, entered, _)] => since - boot + 64 * entered == printed * Session.outputChunk
  | _ => false

/-- A client that takes nothing is drawn anew once some of what it is owed is a second old, and no
sooner, though that is far less than its cap: its program prints until it is owed twice what a
client is drawn anew for (`Outbox.limits.redraw`), and goes quiet; the worker's rounds, which then
step nothing, leave it a restart `Outbox.limits.staleMs` after that began at the soonest. Once it
reads again it is told once that it missed output, and how much (`toldMissed`), shows the session's
screen and stays attached. -/
def staleClient (dir : String) : IO Unit :=
  withPair dir "stale" (Vt.Vt.init 80 24) fun rt peer fd => do
    let (rt, got) ← attached rt peer fd
    let boot := got.bytes.size
    let began ← monotonicMs
    let (behind, printed) ← printsPast rt fd (2 * Session.Outbox.limits.redraw)
    let mut rt := behind
    let deadline := began + hangMs
    while !redraws rt fd && (← monotonicMs) < deadline do
      rt ← loopRound rt restRoundMs
    let took := (← monotonicMs) - began
    unless redraws rt fd do
      hung "the client that takes nothing to be left a restart"
    expect
        (redraws rt fd && printed * Session.outputChunk < outbufCap &&
          Session.Outbox.limits.staleMs ≤ took)
        s!"delivery/stale/in-time ({printed * Session.outputChunk} bytes printed, a restart after \
          {took} ms)"
    let shows ← showsScreen rt.st.vt
    let (current, got) ←
      readsOn rt peer got "the client drawn anew to show the session's screen" fun got => do
          return (← shows got) && !got.missed.isEmpty
    expect ((← shows got) && toldMissed got boot printed && serves current fd got)
        s!"delivery/stale/drawn-anew ({got.bytes.size - boot} bytes read)"

/-- A client that stops reading for less than a second is sent every byte once it reads again, owed
as much as the one `staleClient` sees drawn anew, and is not drawn anew. A host under load may take
that second by itself, which says nothing of the client: it is then played again (`inTime`). -/
def briefStop (dir : String) : IO Unit :=
  inTime fun play tell =>
    withPair dir s!"brief-{play}" (Vt.Vt.init 80 24) fun rt peer fd => do
      let (rt, got) ← attached rt peer fd
      let began ← monotonicMs
      let (rt, printed) ← printsPast rt fd (2 * Session.Outbox.limits.redraw)
      let fell := 2 * Session.Outbox.limits.redraw < owes rt fd
      let expected := got.bytes ++ ByteArray.mk ((List.range printed).flatMap numbered).toArray
      let (rt, got) ←
        readsOn rt peer got "the client that stopped for a moment to read every byte" fun got =>
            return got.bytes.size ≥ expected.size || !got.missed.isEmpty
      let took := (← monotonicMs) - began
      let soon := took < Session.Outbox.limits.staleMs
      tell soon (!soon || fell && got.bytes == expected && got.missed.isEmpty && serves rt fd got)
          (expect ·
            s!"delivery/brief/every-byte ({printed * Session.outputChunk} bytes in {took} ms)")

/-- A client owed no more than one is drawn anew for (`Outbox.limits.redraw`) is owed it however old
it is: its program prints until one chunk more would pass that, the client reads nothing for longer
than `Outbox.limits.staleMs`, and is sent every byte once it reads again. -/
def smallDebt (dir : String) : IO Unit :=
  withPair dir "small" (Vt.Vt.init 80 24) fun rt peer fd => do
    let (rt, got) ← attached rt peer fd
    let frame := (Session.wire.encode (.output (numbered 0))).length
    let (behind, printed) ← printsPast rt fd (Session.Outbox.limits.redraw - frame)
    let mut rt := behind
    let owed := owes rt fd
    -- kept, a claim about time: that no age draws the client anew, which only time passing shows
    let stale := (← monotonicMs) + Session.Outbox.limits.staleMs
    while (← monotonicMs) < stale do
      rt ← loopRound rt restRoundMs
    rt ← loopRound rt 0
    let kept := owed ≤ Session.Outbox.limits.redraw && 0 < owes rt fd && !redraws rt fd
    let expected := got.bytes ++ ByteArray.mk ((List.range printed).flatMap numbered).toArray
    let (current, got) ←
      readsOn rt peer got "the client owed little to read every byte" fun got =>
          return got.bytes.size ≥ expected.size || !got.missed.isEmpty
    expect (kept && got.bytes == expected && got.missed.isEmpty && serves current fd got)
        s!"delivery/small/every-byte ({owed} bytes owed for a second)"

/-- How many bytes a millisecond the client of `slowClient` reads: half a megabyte a second. -/
private def slowPace : Nat := 512

/-- How many chunks (`numbered`) the program of `slowClient` prints: 2 MiB, which take its client
four seconds. -/
private def slowChunks : Nat := 8 * Session.Outbox.limits.redraw / Session.outputChunk

/-- A client that reads slowly and never stops, of a program that printed 2 MiB and went quiet, is
drawn anew in a round that only writes: with no output of the program left to step, what wakes the
worker is the client's socket, which takes more as the client reads (`slowPace`), and such a round,
which steps nothing, leaves the client the restart. It is told once that it missed output, and how
much (`toldMissed`), shows the session's screen having read less than the program printed, and stays
attached. A host under load may take a second to print, whose rounds then leave the restart: the
check is then played again (`inTime`). -/
def slowClient (dir : String) : IO Unit :=
  inTime fun play tell =>
    withPair dir s!"slow-client-{play}" (Vt.Vt.init 80 24) fun rt peer fd => do
      -- the session's first save is over before, so that no round after the program's last steps a
      -- tick or that save's end
      let (rt, saved) ←
        collectSave (← turn rt [.ptyOut "before\r\n".toUTF8.toList, .tick (← monotonicMs)]) true
      let (rt', got') ← attached (← turn rt saved) peer fd
      let mut rt := rt'
      let mut got := got'
      let boot := got.bytes.size
      let printed := slowChunks * Session.outputChunk
      let began ← monotonicMs
      let reads (got : Received) : IO Received := do
        let due := boot + ((← monotonicMs) - began) * slowPace
        receive peer got (some (due - got.bytes.size))
      for n in [:slowChunks] do
        rt ← turn rt [.ptyOut (numbered n)]
        got ← reads got
      let soon := (← monotonicMs) - began < Session.Outbox.limits.staleMs
      -- the program is quiet: the worker's poll wakes for the client's socket alone
      let shows ← showsScreen rt.st.vt
      let mut stepped : Option Nat := none
      let mut same := false
      let deadline := (← monotonicMs) + hangMs
      while
        !same && !got.eof && (!got.missed.isEmpty || got.bytes.size < boot + printed) &&
          (← monotonicMs) < deadline do
        let asks := if (rt.conn? fd).any (·.ready rt.standing) then POLLOUT else 0
        if (← poll #[fd] #[asks] 10)[0]! != 0 then
          let (next, events) ← loopEvents rt 0
          if stepped.isNone && redraws next fd then
            stepped := some events.length
          rt := next
        got ← reads got
        same := (← shows got) && !got.missed.isEmpty
      let read := got.bytes.size - boot
      let took := (← monotonicMs) - began
      tell soon
          (!soon ||
            stepped == some 0 && same && toldMissed got boot slowChunks && read < printed &&
              serves rt fd got)
          (expect ·
            s!"delivery/slow-client/drawn-anew ({read} bytes read of {printed} printed, in {took} \
              ms)")

/-- The start of a string a program writes that passes through to its clients, a graphics
command's, which the session's scanner then passes (`Output.passes`) until `stringEnd`. -/
private def stringStart : List UInt8 := "\x1b_Gabc".toUTF8.toList

/-- The end of the string `stringStart` begins. -/
private def stringEnd : List UInt8 := "\x1b\\".toUTF8.toList

/-- What a program prints once it ended its string, on a row of its own. -/
private def stringMark : String := "after-the-string"

/-- How many chunks of output, each of `Session.outputChunk` bytes, a client that falls behind is
sent while it reads nothing: half as much again as its cap, `outbufCap`, of which its socket takes
little. -/
private def behindChunks : Nat := 3 * outbufCap / (2 * Session.outputChunk)

/-- The worker `rt` once its client `fd` attached with no size of its own, as one that follows the
session's, the program began a string that passes through (`stringStart`), and the client was left
a restart: when `resized`, as a client that sizes the session attached at another size, which the
check plants in the session only, and else as the output it was sent (`behindChunks`), which it does
not read, passed its cap or was a second old before that (`Outbox.limits`). -/
private def restartIn (rt : Rt Session.impl) (fd : UInt32) (resized : Bool) :
    IO (Rt Session.impl) := do
  let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
  rt ← turn rt [.ptyOut stringStart]
  if resized then
    let sizer := fd.toNat + 1
    rt ← turn rt [.connected sizer, .msg sizer (.attach .writable 100 30)]
  else
    let chunk := List.replicate Session.outputChunk 0x42
    for _ in [:behindChunks] do
      let (rt', feedback) ← runEffect rt (.send fd.toNat (.output chunk))
      rt ← turn rt' feedback
  return rt

/-- Whether a restart that waits for the end of a string is all the worker's connection `fd` is
owed: its outbox holds one and owes (`Conn.pending`), and a write gets it nowhere (`Conn.ready`). -/
private def restartWaits (rt : Rt Session.impl) (fd : UInt32) : Bool :=
  (rt.conn? fd).any fun c =>
    c.pending && !c.ready rt.standing && (Session.outbox.held c.box).any (·.restarts)

/-- Read the client's end `peer` while the worker's rounds write what its connection `fd` is owed
ahead of the restart it holds, until that restart is all it is owed (`restartWaits`), under the hang
guard; then what the socket still held. -/
private def readUp (rt : Rt Session.impl) (peer fd : UInt32) : IO (Rt Session.impl × Received) := do
  let mut rt := rt
  let mut got : Received := {}
  let deadline := (← IO.monoMsNow) + hangMs
  while !restartWaits rt fd && !got.eof && (← IO.monoMsNow) < deadline do
    got ← receive peer got
    rt ← loopRound rt 0
  unless restartWaits rt fd do
    hung "the client to read up to the restart it is owed"
  return (rt, ← receive peer got)

/-- How long the checks of a restart that waits watch the worker's rounds, in milliseconds. -/
private def restMs : Nat := 600

/-- The most rounds the worker makes in `restMs` while the restart waits: five times what its
sleeps come to, `restMs / restRoundMs`, which leaves room for the rounds a save's end or a tick
wakes. A loop that asks the client's socket whether it takes bytes makes thousands. -/
private def restRounds : Nat := 30

/-- A client that is owed only a restart that waits for the end of a string costs its daemon no
round: the worker asks its socket for nothing, so its loop sleeps until an event or a deadline,
though the socket would take bytes, since a write gets the outbox nowhere while the session passes
the string (`Outbox.ready`, `outbox_exact`). The restart is the one a client that falls behind is
left (`Outbox.limits`), or, when `resized`, the one a client that follows the session's size is left
as that size changes. Once the string ends, the round that steps its end writes the restart:
the client is told once that it missed output, then the size, and is repainted the session's
terminal as it then stands, where what the program printed after the string shows. -/
def waitingRestart (dir : String) (resized : Bool) : IO Unit := do
  let tag := if resized then "resized-restart" else "behind-restart"
  withPair dir tag (Vt.Vt.init 80 24) fun rt peer fd => do
      let (rt, got) ← readUp (← restartIn rt fd resized) peer fd
      expect
          (restartWaits rt fd && rt.standing.isNone && got.missed.isEmpty && !got.eof &&
            (resized || got.bytes.size < behindChunks * Session.outputChunk))
          s!"delivery/{tag}/held"
      let mut rt := rt
      let mut got := got
      let read := got.bytes.size
      let began ← IO.monoMsNow
      let mut rounds := 0
      while (← IO.monoMsNow) < began + restMs && rounds ≤ 100 * restRounds do
        rt ← loopRound rt restRoundMs
        got ← receive peer got
        rounds := rounds + 1
      expect
          (rounds ≤ restRounds && restartWaits rt fd && got.bytes.size == read &&
            got.missed.isEmpty)
          s!"delivery/{tag}/sleeps ({rounds} rounds in {(← IO.monoMsNow) - began} ms)"
      -- the program ends its string: the round that steps the end writes the restart
      rt ← turn rt [.ptyOut (stringEnd ++ ("\r\n" ++ stringMark).toUTF8.toList)]
      let repaint := ByteArray.mk (Render.synced rt.st.vt).toArray
      let shown (r : Received) : Bool :=
        r.missed.any fun (since, _, _) => r.bytes.size ≥ since + repaint.size
      let deadline := (← IO.monoMsNow) + hangMs
      while !shown got && !got.eof && (← IO.monoMsNow) < deadline do
        got ← receive peer got
        unless shown got do
          rt ← loopRound rt restRoundMs
      unless shown got do
        hung "the restart's repaint to reach the client"
      rt ← loopRound rt 0
      let size := (UInt32.ofNat rt.st.vt.colCount, UInt32.ofNat rt.st.vt.rowCount)
      let exact :=
        match got.missed with
        | [(since, _, _)] =>
          got.bytes.extract since got.bytes.size == repaint &&
            got.sizes.getLast? == some (since, size.1, size.2)
        | _ => false
      expect
          (exact && hasText repaint stringMark &&
            size == (if resized then (100, 30) else (80, 24)) &&
            !got.eof &&
            !got.decoder.errored &&
            got.bounded &&
            !(rt.conn? fd).any (·.pending))
          s!"delivery/{tag}/repainted"

/-- The most rounds the worker makes while a connection that closed waits out its time to read a
restart that waits: four times the one a second its sleeps come to until `closeBy`,
`drainTimeoutMs` away. -/
private def closeRounds : Nat := 4 * (drainTimeoutMs / 1000)

/-- A connection that closes while it is owed only a restart that waits for the end of a string
still closes once its time to read what it is owed is over (`Conn.closeBy`), no sooner, and costs
its daemon no round meanwhile: the worker asks its socket for nothing and sleeps until that
deadline. -/
def closingRestart (dir : String) : IO Unit :=
  withPair dir "closing-restart" (Vt.Vt.init 80 24) fun rt peer fd => do
    let (rt, got) ← readUp (← restartIn rt fd true) peer fd
    let held := restartWaits rt fd && rt.standing.isNone && got.missed.isEmpty && !got.eof
    let (rt', feedback) ← runEffect rt (.close fd.toNat)
    let mut rt ← turn rt' feedback
    expect (held && (rt.conn? fd).any fun c => c.closing && c.pending)
        "delivery/closing-restart/held"
    let began ← IO.monoMsNow
    let mut rounds := 0
    while
      (rt.conn? fd).isSome && rounds ≤ 100 * closeRounds &&
        (← IO.monoMsNow) - began < drainTimeoutMs + hangMs do
      rt ← loopRound rt 1000
      rounds := rounds + 1
    let took := (← IO.monoMsNow) - began
    if (rt.conn? fd).isSome && rounds ≤ 100 * closeRounds then
      hung "the connection that closed to be let go" (drainTimeoutMs + hangMs)
    expect ((rt.conn? fd).isNone && rounds ≤ closeRounds && took + 1000 ≥ drainTimeoutMs)
        s!"delivery/closing-restart/closes-at-deadline ({rounds} rounds in {took} ms)"

/-- The most rounds the worker makes until it lets go of a connection whose client hung up behind
one request: the round that reads the request and steps it and the one that reads the connection's
end, with room for the rounds a save's end or a tick wakes. A loop the hang-up wakes for nothing
makes thousands. -/
private def leaveRounds : Nat := 8

/-- A client that hangs up while its daemon reads none of what it writes is let go all the same, and
what it wrote before it went is stepped: a peer that hung up is owed nothing more, so what it was
owed keeps the round from none of it, and the connection closes at its end. The client is owed a
restart that waits for the end of a string, so that no write finds it gone, and behind the restart
more answers than its cap, `outbufCap`, so that its daemon reads it no more (`Conn.reads`); it then
writes an `info` and hangs up, which every poll reports though the round asks its socket for
nothing. -/
def hungUpUnread (dir : String) : IO Unit :=
  withPair dir "hung-up-unread" (Vt.Vt.init 80 24) (closesPeer := true) fun rt peer fd => do
    let mut rt := rt
    let mut held := false
    try
      let (next, got) ← readUp (← restartIn rt fd true) peer fd
      rt := next
      let answer := List.replicate Session.outputChunk 0x42
      for _ in [:outbufCap / Session.outputChunk + 1] do
        let (rt', feedback) ← runEffect rt (.send fd.toNat (.infoReply answer))
        rt ← turn rt' feedback
      held := restartWaits rt fd && rt.standing.isNone && !got.eof && (rt.conn? fd).any (!·.reads)
      writeAll peer (ByteArray.mk (Wire.encode .info).toArray)
    finally
      close peer
    expect held "delivery/hung-up-unread/held"
    let mut rounds := 0
    let mut stepped := 0
    while (rt.conn? fd).isSome && rounds ≤ 100 * leaveRounds do
      let (next, events) ← loopEvents rt restRoundMs
      rt := next
      stepped := stepped + (events.filter fun event => event matches .msg _ .info).length
      rounds := rounds + 1
    expect
        ((rt.conn? fd).isNone && (rt.st.client? fd.toNat).isNone && !rt.exiting && stepped == 1 &&
          rounds ≤ leaveRounds)
        s!"delivery/hung-up-unread/let-go ({rounds} rounds, {stepped} of its requests stepped)"

/-- A client that writes requests and reads none of their answers is never cut: once the answers
it is owed pass its cap, `outbufCap`, its daemon reads no more of what it writes, and once it
reads again it gets the answer of every request it wrote, each ending `done`, over a connection
still open. The client writes `info`s whose answers, as the session gives them, come to twice its
cap. -/
def infoFlood (dir : String) : IO Unit :=
  withPair dir "info-flood" (Terminal.Vt.Vt.init 20 5) fun rt peer fd => do
    let request := Wire.encode .info
    let answer :=
      (Session.step rt.st (.msg fd.toNat .info)).2.foldl
        (fun n effect =>
          match effect with
          | .send _ m => n + (Wire.encode m).length
          | _ => n)
        0
    let target := (2 * outbufCap / max answer 1 + 1) * request.length
    let batch := ByteArray.mk (List.replicate 4096 request).flatten.toArray
    let mut rt := rt
    let mut written := 0
    let mut stepped := 0
    let mut idle := 0
    let mut gone := false
    -- until the session stepped them all, or 64 rounds in a row neither took what the client wrote
    -- nor stepped one
    while stepped < target / request.length && idle < 64 && !gone do
      let mut wrote := 0
      if written < target then
        let left := min (target - written) (batch.size - written % batch.size)
        let result ←
          write peer (batch.extract 0 (written % batch.size + left))
              (USize.ofNat (written % batch.size))
        wrote :=
          match result with
          | .wrote n => n
          | _ => 0
        gone := gone || result matches .gone
      written := written + wrote
      let (next, events) ← pollRound rt (limitMs := some 0)
      rt ← turn next events
      let steps := (events.filter fun event => event matches .msg _ .info).length
      stepped := stepped + steps
      idle := if wrote > 0 || steps > 0 then 0 else idle + 1
      gone := gone || !(rt.conn? fd).any (!·.closing)
    let requests := written / request.length
    -- the client reads again: each answer it gets puts off the hang guard
    let mut got : Received := {}
    let mut lastAt := ← IO.monoMsNow
    let mut answered := 0
    while !got.eof && got.dones < requests && (← IO.monoMsNow) < lastAt + hangMs do
      -- a cut with bytes unread resets the connection, which ends it as the end of file does
      got ←
        try
          receive peer got
        catch _ =>
          pure { got with eof := true }
      if got.dones > answered then
        answered := got.dones
        lastAt ← IO.monoMsNow
      if !got.eof && got.dones < requests then
        rt ← oneRound rt
    unless got.eof || got.dones ≥ requests do
      hung s!"the answers of {requests} infos"
    IO.println
        s!"delivery/info-flood: {requests} infos written of {target / request.length}, {stepped} \
        stepped before the client read, {got.dones} answered, with {got.answered} bytes of text"
    expect (got.answered > outbufCap) s!"delivery/info-flood/past-cap ({got.answered} bytes)"
    expect (!gone && !got.eof && (rt.conn? fd).any (!·.closing)) "delivery/info-flood/kept"
    expect
        (written == target && got.dones == requests && got.errors.isEmpty && !got.decoder.errored &&
          got.bounded)
        "delivery/info-flood/every-answer"

/-- A deferred logical close cannot retain a nonreading transport forever. -/
def closeGrace (dir : String) (shutdown : Bool) : IO Unit := do
  let tag := if shutdown then "shutdown-grace" else "close-grace"
  withPair dir tag (Terminal.Vt.Vt.init 20 5) fun rt _peer fd => do
      let mut rt := rt
      for _ in [:16] do
        let (rt', feedback) ←
          runEffect rt (.send fd.toNat (.output (List.replicate Session.outputChunk 0x41)))
        rt ← turn rt' feedback
      let (rt', feedback) ← runEffect rt (.close fd.toNat)
      rt ← turn rt' feedback
      -- The peer never reads, so a close that kept it would keep it past any ceiling: the
      -- release is the outcome, and `hangMs` past the drain deadline only stops a hang.
      let began ← IO.monoMsNow
      if shutdown then
        let drained ← IO.asTask (drain rt) Task.Priority.dedicated
        if ← waitFor (drainTimeoutMs + hangMs) (IO.hasFinished drained) then
          rt ← IO.ofExcept (← IO.wait drained)
        else
          hung "the drain to let the nonreading client go" (drainTimeoutMs + hangMs)
      else
        while (rt.conn? fd).isSome && (← IO.monoMsNow) - began < drainTimeoutMs + hangMs do
          rt ← oneRound rt
        if (rt.conn? fd).isSome then
          hung "the nonreading client to be released" (drainTimeoutMs + hangMs)
      expect (rt.conn? fd).isNone
          s!"delivery/{tag}/nonreader-released ({(← IO.monoMsNow) - began} ms)"

/-- A client a loaded host slows gets what it is owed: the final drain serves a client that reads
nothing for half the hang bound, longer than the three seconds the drain once gave it, every byte
it is owed once it reads, and then closes it. -/
def slowReader (dir : String) : IO Unit := do
  withPair dir "slow-reader" (Terminal.Vt.Vt.init 20 5) fun rt peer fd => do
      let mut rt := rt
      let owed := 16 * Session.outputChunk
      for _ in [:16] do
        let (rt', feedback) ←
          runEffect rt (.send fd.toNat (.output (List.replicate Session.outputChunk 0x41)))
        rt ← turn rt' feedback
      let reader ←
        IO.asTask
            (do
              -- pacing: the reader a loaded host slows, which takes nothing for half the bound
              IO.sleep (Os.hangMs / 2).toUInt32
              drainUntilEnd peer)
            Task.Priority.dedicated
      rt ← drain rt
      let (bytes, ended) ← IO.ofExcept (← IO.wait reader)
      unless ended do
        hung "the slow reader's end of file"
      let (_, msgs) := ({} : Wire.Decoder).feed bytes.toList
      let served :=
        msgs.foldl
          (fun n msg =>
            match msg with
            | .output payload => n + payload.length
            | _ => n)
          0
      expect ((rt.conn? fd).isNone && served == owed)
          s!"delivery/slow-reader/served ({served} of {owed} bytes)"

/-- Removing a client from the pure roster must not permit unbounded retired
socket plans. Exercise actual accepts while earlier clients stay stalled. -/
def closingBound (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedScreen false
    | throw (IO.userError "large delivery fixture was refused")
  withPair dir "closing-bound" vt fun rt _peer fd => do
      let peers ← IO.mkRef ([] : List UInt32)
      try
        let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
        rt ← stall rt fd
        let (rt', more) ← runEffect rt (.close fd.toNat)
        rt ← turn rt' more
        let mut peak := rt.conns.length
        for _ in [:Session.maxClients + 2] do
          let peer ← connectedOr "closing-bound" (← unixConnect s!"{dir}/closing-bound.sock")
          peers.modify (peer :: ·)
          let old := rt.conns.map (·.fd)
          rt ← oneRound rt
          let added := rt.conns.filter (fun c => !old.contains c.fd)
          for c in added do
            rt ← deliver rt c.fd (Wire.encode (.attach .readOnly 0 0))
            rt ← stall rt c.fd
            let (rt', more) ← runEffect rt (.close c.fd.toNat)
            rt ← turn rt' more
          peak := max peak rt.conns.length
        expect (peak ≤ Session.maxClients) "delivery/bound/retired-connections"
      finally
        for peer in ← peers.get do
          close peer

/-- How many chunks `childProbe` prints, each of `Session.outputChunk` bytes: more than a socket
holds, and once it holds some of them no more than a client is owed whatever their age
(`Outbox.limits.redraw`), so that one that reads none of them is still sent them all. -/
private def tailChunks : Nat := Session.Outbox.limits.redraw / Session.outputChunk

/-- Child under the daemon's real PTY. File handshake lets the parent stop
reading the socket before output starts; no guessed scheduling delay. The parent writes the
trigger once its own wait for the repaint, under the hang guard, has ended, which began after this
child did, so the child waits for it up to `outlastMs`: a slow parent is then the hang it reports
(`hung`), never a tail this child gave up on. -/
def childProbe (trigger : String) : IO UInt32 := do
  if !(← waitFor outlastMs (System.FilePath.pathExists trigger)) then
    return 2
  let stdout ← IO.getStdout
  for _ in [:tailChunks] do
    stdout.write (ByteArray.mk (Array.replicate Session.outputChunk (0x51 : UInt8)))
  stdout.flush
  return 7

/-- The program of `stall`'s session, under the daemon's real terminal: once `trigger` exists,
`floodLines` lines, then `floodMark`, and then it waits for `stop` to exist. Its parent is slow
only when it hangs, so it waits up to `outlastMs` for each, as `childProbe` does. Its status: 0
once `stop` came, 2 when `trigger` never came, 3 when `stop` never came. -/
def floodProbe (trigger stop : String) : IO UInt32 := do
  if !(← waitFor outlastMs (System.FilePath.pathExists trigger)) then
    return 2
  let stdout ← IO.getStdout
  let lines :=
    ByteArray.mk (List.replicate 1024 (List.replicate 63 (0x78 : UInt8) ++ [0x0A])).flatten.toArray
  for _ in [:floodLines / 1024] do
    stdout.write lines
  stdout.write floodMark.toUTF8
  stdout.flush
  if !(← waitFor outlastMs (System.FilePath.pathExists stop)) then
    return 3
  return 0

/-- An attached client of a real session that reads nothing as its program prints and ends gets the
program's output whole once it reads, then its exit status, then its end of file, and the session's
daemon then ends: the program, `childProbe`, prints more than the socket holds once `go` exists, but
no more than its daemon owes a client however long it reads nothing (`tailChunks`), and the
session's end record says how it ended while the client reads no byte. -/
private def serveTail (e : Env) : IO Unit := do
  let e ← e.apart "serve"
  let go := s!"{e.dir}/go"
  let peer ← IO.mkRef (none : Option UInt32)
  try
    let (began, _, why) ← e.cli #["start", "tail", (← IO.appPath).toString, "--delivery-child", go]
    if began != 0 then
      throw (IO.userError s!"delivery: the served session did not start: {why}")
    let daemon ← e.holder "tail"
    let fd ← connectedOr "the served session's client" (← unixConnect s!"{e.dir}/tail.sock")
    peer.set (some fd)
    setNonblock fd
    writeAll fd (ByteArray.mk (Wire.encode (.attach .readOnly 0 0)).toArray)
    let repaint := ByteArray.mk (Render.synced (Terminal.Vt.Vt.init 80 24)).toArray
    let mut got : Received := {}
    let attachedBy := (← IO.monoMsNow) + hangMs
    while !got.eof && got.bytes.size < repaint.size && (← IO.monoMsNow) < attachedBy do
      got ← receive fd got
      if got.bytes.size < repaint.size then
        IO.sleep 1
    if got.bytes.size < repaint.size then
      if !got.eof then
        hung "the served session's initial repaint"
      throw (IO.userError "the served session did not finish its attach")
    -- The child's output exceeds the kernel send buffer, but its daemon owes it however old it is.
    -- Wait for the daemon to hear its end while the client reads no bytes.
    IO.FS.writeFile go ""
    let ended : IO Bool := do
      let .ok record ← (IO.FS.readBinFile s!"{e.dir}/tail.end").toBaseIO | return false
      return Session.Record.decode record.toList == some (.ended (.exited 7))
    expect (← await "the served session's end record to say how it ended" ended)
        "delivery/serve/child-exit-observed"
    let deadline := (← IO.monoMsNow) + hangMs
    while !got.eof && (← IO.monoMsNow) < deadline do
      got ← receive fd got
      if !got.eof then
        IO.sleep 1
    unless got.eof do
      hung "the served session's stream to end"
    let expected :=
      repaint ++ ByteArray.mk (Array.replicate (tailChunks * Session.outputChunk) 0x51)
    expect (got.bytes == expected) "delivery/serve/exact-tail"
    expect
        (got.endings == [(expected.size, .exited 7)] && got.eof && !got.decoder.errored &&
          got.decoder.buf.isEmpty)
        "delivery/serve/ending-then-eof"
    match daemon with
    | some daemon =>
      expect (← await "the served session's daemon to end" (return !(← daemon.alive)))
          "delivery/serve/process-drained"
      daemon.close
    | none =>
      expect false "delivery/serve/process-drained"
  finally
    if let some fd := ← peer.get then
      close fd
    e.killAll #["tail"]

/-- A client of the session `name` over a connection of its own, which `peers` keeps for the
check's cleanup: it attaches in `mode` at `cols` by `rows` and reads until it is told the session's
saves, the last an attach is told (`saves_shown`), under the hang guard. The connection, and what
came. -/
private def attachAs (e : Env) (name : String) (peers : IO.Ref (List UInt32)) (mode : Session.Mode)
    (cols rows : UInt32) : IO (UInt32 × IO.Ref Received) := do
  let fd ← connectedOr s!"a client of '{name}'" (← unixConnect s!"{e.dir}/{name}.sock")
  peers.modify (fd :: ·)
  setNonblock fd
  writeAll fd (ByteArray.mk (Wire.encode (.attach mode cols rows)).toArray)
  let got ← IO.mkRef ({} : Received)
  discard <|
      await s!"the attach of a client of '{name}' to end" do
        let r ← taken fd (← got.get)
        got.set r
        return r.eof || !r.saving.isEmpty
  return (fd, got)

/-- Whether the output a client was sent ends with the start of the string (`stringStart`). -/
private def endsInString (r : Received) : Bool :=
  r.bytes.size ≥ stringStart.length &&
    (r.bytes.extract (r.bytes.size - stringStart.length) r.bytes.size).toList == stringStart

/-- How long a window of a worker's CPU time is, in milliseconds, in the checks of a restart that
waits in a real session. -/
private def restWindowMs : Nat := 3000

/-- The most CPU time a worker may use in such a window, in milliseconds: a tenth of it, where a
loop that spins uses a core's worth, all of it. -/
private def restCpuMs : Nat := restWindowMs / 10

/-- What the program prints once its flood is over, which a capture of its screen then shows. -/
private def floodOver : String := "flood-over"

/-- A real session's worker sleeps while a client of it is owed only a restart that waits for the
end of a string its program is within, and writes the restart once the string ends
(`waitingRestart`, of the daemon's processes and a program on its terminal). The client attaches
over a socket with no size of its own. Either it then reads nothing while the program prints half
as much again as its cap, `outbufCap`, so that its outbox holds a restart, and reads again once the
program began the string (`stringStart`), which a second client that read all along shows; or, when
`resized`, it reads all along, and once it was sent the string's start a client that sizes the
session attaches at another size, which the terminal takes. The client is then sent nothing, and
its daemon's worker uses at most `restCpuMs` of CPU time in some `restWindowMs` of that, under the
hang guard, as `/proc` tells (`processUsage`): where there is none, that check says SKIP. Once the
program ends the string and prints `stringMark`, the client is told once that it missed output and
the size the repaint shows, and what follows shows the mark. -/
private def stringRestart (e : Env) (resized : Bool) : IO Unit := do
  let name := if resized then "resized-string" else "behind-string"
  let e ← e.apart name
  let file (what : String) := s!"{e.home}/{name}.{what}"
  let flood := if resized then 0 else 3 * outbufCap / 2
  let script :=
    s!"{untilExists e.home (file "go")}; head -c {flood} /dev/zero | tr '\\0' x; \
      printf '\\r\\n{floodOver}\\r\\n'; {untilExists e.home (file "mid")}; printf '\\033_Gabc'; \
      {untilExists e.home (file "fin")}; printf '\\033\\\\'; printf '\\r\\n{stringMark}'; \
      {untilExists e.home (file "stop")}"
  let peers ← IO.mkRef ([] : List UInt32)
  try
    let (began, _, why) ← e.cli #["start", name, "/bin/sh", "-c", script]
    if began != 0 then
      throw (IO.userError s!"delivery: the session '{name}' did not start: {why}")
    let some worker ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
    try
      let (client, got) ← attachAs e name peers .readOnly 0 0
      IO.FS.writeFile (file "go") ""
      let printed ←
        await s!"a capture of {name} to show {floodOver}"
            (return has (← e.out #["capture", name]) floodOver)
      -- the session passes the string, as a client that reads shows, and the client is left a
      -- restart: the one that fell behind then reads again
      let (other, seen, inside) ←
        if resized then
          do
            IO.FS.writeFile (file "mid") ""
            let inside ←
              await s!"the client of {name} to be sent the string's start" do
                  let r ← taken client (← got.get)
                  got.set r
                  return r.eof || endsInString r
            let (other, seen) ← attachAs e name peers .writable 100 30
            pure (other, seen, inside && (← seen.get).sizes == [(0, 100, 30)])
        else
          do
            let (other, seen) ← attachAs e name peers .readOnly 0 0
            IO.FS.writeFile (file "mid") ""
            let inside ←
              await s!"a client of {name} that reads to be sent the string's start" do
                  let r ← taken other (← seen.get)
                  seen.set r
                  return r.eof || endsInString r
            pure (other, seen, inside)
      -- a window in which the client is sent nothing and the worker sleeps
      let mut cpu : Option Nat := none
      let mut quiet := false
      let mut rested := false
      let restBy := (← IO.monoMsNow) + hangMs
      while !rested && !(← got.get).eof && (← IO.monoMsNow) < restBy do
        got.set (← taken client (← got.get))
        let had := (← got.get).bytes.size
        let before ← processUsage worker.pid
        -- kept, a claim about time: that the worker sleeps, which only time passing shows
        discard <|
            waitFor restWindowMs do
              got.set (← taken client (← got.get))
              seen.set (← taken other (← seen.get))
              return false
        let after ← processUsage worker.pid
        cpu :=
          match before, after with
          | some (start, _, _), some (finish, _, _) => some (finish - start)
          | _, _ => none
        quiet := (← got.get).bytes.size == had
        rested := quiet && cpu.all (· ≤ restCpuMs)
      unless rested do
        hung s!"{restWindowMs} ms in which the worker of {name} sleeps"
      let waited ← got.get
      IO.println
          s!"delivery/{name}: the worker used {cpu.getD 0} ms of CPU in {restWindowMs} ms \
          while its client, sent {waited.bytes.size} bytes of output, was owed a restart"
      expect
          (printed && inside && quiet && waited.missed.isEmpty && !waited.eof &&
            (resized || waited.bytes.size < flood))
          s!"delivery/{name}/held"
      expectMeasured cpu.isSome (quiet && cpu.all (· ≤ restCpuMs))
          s!"delivery/{name}/sleeps ({cpu.getD 0} ms of CPU in {restWindowMs} ms)"
      -- the program ends its string and prints on
      IO.FS.writeFile (file "fin") ""
      let shown (r : Received) : Bool :=
        r.missed.any fun (since, _, _) => hasText (r.bytes.extract since r.bytes.size) stringMark
      let came ←
        await s!"the client of {name} to be repainted what its program printed after its string" do
            let r ← taken client (← got.get)
            got.set r
            return r.eof || shown r
      let last ← got.get
      let size : UInt32 × UInt32 := if resized then (100, 30) else (80, 24)
      let told :=
        match last.missed with
        | [(since, _, _)] => last.sizes.getLast? == some (since, size.1, size.2)
        | _ => false
      expect (came && told && shown last && !last.eof && !last.decoder.errored)
          s!"delivery/{name}/repainted"
    finally
      worker.close
  finally
    for fd in ← peers.get do
      close fd
    e.killAll #[name]

/-- A retained transport is already logically closed. Exercise a request behind the close in the
same read, which the framer drops with what it holds, a later read, which the daemon never makes
of a closing connection, and a close another connection asks for. -/
def closeOrder (dir : String) : IO Unit := do
  for variant in ["packet", "queued", "other-client"] do
    withPair dir s!"close-order-{variant}" (Vt.Vt.init 20 5) fun rt _ fd => do
        let id := fd.toNat
        let control := id + 1
        let attached := (Tests.Reads.run rt.st [.bytes id (Wire.encode (.attach .writable 20 5))]).1
        let dirty := (Session.step attached (.ptyOut [0x41])).1
        let st :=
          if variant == "other-client" then (Session.step dirty (.connected control)).1 else dirty
        let saved ← IO.mkRef ([] : List (List (String × String)))
        let rt : Rt Session.impl :=
          { rt with
            st
            conns :=
              [{ fd,
                 box :=
                   Session.outbox.repaint (Session.outbox.owing .empty false)
                     (Replay.start st.vt) }]
            saveCkpt := fun s _ => saved.modify (· ++ [s.fields]) }
        let detach := Wire.encode .detachAll
        let later := Wire.encode (.resize 33 7)
        let rt ←
          if variant == "packet" then
            deliver rt fd (detach ++ later)
          else
            do
              let rt ←
                deliver rt (if variant == "other-client" then UInt32.ofNat control else fd) detach
              deliver rt fd later
        -- saves run on their own thread; wait for them as the daemon does before exiting
        let rt ← finishSaves rt
        expect
            (rt.st.fields.isEmpty && rt.st.vt.colCount == 20 && (← saved.get) == [[]] &&
              (rt.st.client? id).isNone &&
              (rt.conn? fd).any (·.closing))
            s!"delivery/close-order/{variant}"

/-- Exercise the compiled monadic driver with a batch large enough to expose
stack growth, and observe a real command, which the connection's framer released, at the end of
that batch. -/
def largeBatch (dir : String) : IO Unit :=
  withPair dir "large-batch" (Vt.Vt.init 20 5) fun rt _ fd => do
    let some c := rt.conn? fd | throw (IO.userError "delivery/large-batch: no connection")
    let (framer, released) :=
      Session.framer.release (Session.framer.take c.framer (Wire.encode (.resize 30 6))) fd.toNat
    let rt ← pump (rt.setConn { c with framer }) (List.replicate 100000 (.tick 0) ++ released)
    expect
        (!rt.exiting && rt.st.vt.colCount == 30 && rt.st.vt.rowCount == 6 && (rt.conn? fd).isSome)
        "delivery/large-batch/reaches-final-command"

/-- A client that left is owed nothing more once a write to it fails, and what it sent before it
left is stepped all the same: a resize the same round read behind the output that failed, then one
its socket still held, which the next round reads. The round after that finds its end, closes it,
and settles the failure of the save its leaving asks, leaving persistence eligible to retry. -/
def failureFeedback (dir : String) : IO Unit :=
  withPair dir "failure-feedback" (Vt.Vt.init 20 5) (closesPeer := true) fun rt peer fd => do
    let st := (Tests.Reads.run rt.st [.bytes fd.toNat (Wire.encode (.attach .writable 20 5))]).1
    let saved ← IO.mkRef ([] : List (List (String × String)))
    let rt : Rt Session.impl :=
      { rt with
        st,
        saveCkpt := fun st _ => do
          saved.modify (· ++ [Session.infoFields st])
          throw (IO.userError "injected feedback save failure") }
    writeAll peer (ByteArray.mk (Wire.encode (.resize 32 7)).toArray)
    close peer
    -- the round reads the program's output, then the connection's resize, which its framer
    -- releases: its end writes the output, which finds the client gone
    let some c := rt.conn? fd | throw (IO.userError "delivery/feedback: no connection")
    let (framer, last) :=
      Session.framer.release (Session.framer.take c.framer (Wire.encode (.resize 31 6))) fd.toNat
    let rt ← turn (rt.setConn { c with framer }) (.ptyOut [0x41] :: last)
    let left :=
      (rt.conn? fd).any (!·.pending) && rt.failed.isEmpty && (rt.st.client? fd.toNat).isSome &&
        rt.st.vt.colCount == 31
    let rt ← oneRound rt
    let heard := (rt.st.client? fd.toNat).isSome && rt.st.vt.colCount == 32
    let rt ← oneRound rt
    -- the save runs on its own thread, and its failure comes back as the next round's event
    let (rt, failed) ← collectSave rt true
    let rt ← turn rt failed
    let first ← saved.get
    let correctState := fun fields : List (String × String) =>
      fields.contains ("clients", "0") && fields.contains ("outseq", "1")
    expect
        (left && heard && !rt.exiting && rt.conns.isEmpty && (rt.st.client? fd.toNat).isNone &&
          rt.st.fields.isEmpty &&
          rt.st.vt.colCount == 32 &&
          first.length == 1 &&
          first.all correctState &&
          (match failed with
          | [.checkpointFailed] => true
          | _ => false))
        "delivery/feedback/disconnect-and-save-failure-settle"
    let rt ← turn rt [.tick Session.ckptIntervalMs]
    let (rt, _) ← collectSave rt true
    let retry ← saved.get
    expect (!rt.exiting && retry.length == 2 && retry.all correctState)
        "delivery/feedback/retry-at-later-cadence"

/-- A write that fails for a reason other than its peer leaving loses that client, and nothing more:
a client attaches over a descriptor every write refuses, a listener,
and the round's end finds its repaint fail, which the next round's session hears as a disconnect,
instead of an error raised out of the daemon's loop. The other client keeps its connection, and the
listener refuses connections afterwards: the failed write, and no other path, retired it. -/
def unwritable (dir : String) : IO Unit :=
  withPair dir "unwritable" (Vt.Vt.init 20 5) fun rt _peer fd => do
    let path := s!"{dir}/unwritable-client.sock"
    let bad ← unixListen path
    let id := bad.toNat
    let rt ← rt.admit { fd := bad }
    let rt ← pump rt [.connected id]
    let rt ← deliver rt bad (Wire.encode (.attach .readOnly 0 0))
    let rt ← oneRound (← turn rt [])
    let probe ← unixConnect path
    let retired := probe matches .error _
    if let .ok probed := probe then
      close probed
    expect
        (!rt.exiting && retired && (rt.conn? bad).isNone && (rt.st.client? id).isNone &&
          (rt.conn? fd).isSome &&
          (rt.st.client? fd.toNat).isSome)
        "delivery/unwritable/client-lost"
    IO.FS.removeFile path

/-- A worker of a session of two connections over socket pairs: a control connection, `fd`, whose
peer is `peer`, and one that waits for the session's end (`.wait`), whose peer is `watch`, as
`linger wait` does. A check then has its holder tell it that the program ended (`endedNow`), which a
holder tells once, after the program's last output, and the round that takes it raises the session's
ending. `onSave` hears each save of the final screen the daemon asks, with whether it is flushed, in
order. The cleanup closes the daemon's ends the runtime's record of its open transports still holds,
as `withPair`'s does. -/
private def withWaiter (dir tag : String) (f : Rt Session.impl → UInt32 → UInt32 → UInt32 → IO Unit)
    (onSave : Bool → IO Unit := fun _ => pure ()) : IO Unit := do
  let path := s!"{dir}/{tag}.sock"
  let listener ← unixListen path
  let idle ← unixListen s!"{path}.idle"
  try
    let pair : IO (UInt32 × UInt32) := do
      let peer ← connectedOr "the delivery socket pair's peer" (← unixConnect path)
      let accepted ← accept listener
      if accepted < 0 then
        throw (IO.userError "delivery socket pair was not accepted")
      let fd := accepted.toUInt64.toUInt32
      setNonblock peer
      setNonblock fd
      return (peer, fd)
    let (peer, fd) ← pair
    let (watch, waiter) ← pair
    let owned ← IO.mkRef [fd, waiter]
    try
      setNonblock listener
      setNonblock idle
      let st := (Session.step (.boot (Vt.Vt.init 20 5) [] []) (.connected fd.toNat)).1
      let st := (Session.step st (.connected waiter.toNat)).1
      withChannel fun channel => do
          let rt ← runtime channel st listener idle [{ fd }, { fd := waiter }]
          let rt : Rt Session.impl :=
            { rt with
              owned, saveFinal := fun flush _ => onSave flush }
          f (← deliver rt waiter (Wire.encode .wait)) peer fd watch
    finally
      close peer
      close watch
      for own in ← owned.modifyGet fun fds => (fds, []) do
        close own
  finally
    close listener
    close idle
    IO.FS.removeFile path
    IO.FS.removeFile s!"{path}.idle"

/-- The worker once its holder told it that the session's program was ended by a signal. -/
private def endedNow (rt : Rt Session.impl) : Rt Session.impl :=
  told rt [.childExited (.signaled 9)]

/-- Step `events`, those of the round that heard of the program's end, as the daemon's pump does,
the events before that end first: the runtime once it stepped them all, and what `peer` and `watch`
had received before the session heard of its program's end, which is when it tells how it ended. -/
private def pumpEnding (rt : Rt Session.impl) (events : List Event) (peer watch : UInt32) :
    IO (Rt Session.impl × Received × Received) := do
  let (before, ending) :=
    events.span fun
      | .childExited _ => false
      | _ => true
  let rt ← turn rt before
  let heard ← receive peer {}
  let told ← receive watch {}
  return (← turn rt ending, heard, told)

/-- The session's ending answers the fences a connection's framer holds: three `info`s in one
read, to a session whose program has ended, are each answered, though a round releases one
request, and before the ending notifies the waiter and records how the session ended. -/
def endingHeld (dir : String) : IO Unit :=
  withWaiter dir "ending-held" fun rt peer _ watch => do
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .info, .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound (endedNow rt) (limitMs := some 100)
    let (rt, heard, told) ← pumpEnding rt events peer watch
    let told' ← receive watch told
    IO.println s!"delivery/ending-held: {heard.dones} of 3 fences answered before the ending"
    expect (rt.exiting && rt.final.isSome && told'.endings.length == 1) "delivery/ending-held/ended"
    expect (heard.dones == 3 && told.endings.isEmpty) "delivery/ending-held/every-fence-first"

/-- The session's ending tells how it ended before any save of its final screen is asked, though
this daemon, which started no writer, makes each call itself: its round notifies the waiter and
asks none, and the one giving the name up waits for, flushed to the device (`flushes_follow`), is
asked as the release begins (`Rt.askDue`), once, however often the release asks what is due. -/
def endingSaves (dir : String) : IO Unit := do
  let flags ← IO.mkRef ([] : List Bool)
  withWaiter dir "ending-saves"
      (fun rt _ _ watch => do
        let rt ← oneRound (endedNow rt)
        let told ← receive watch {}
        -- the saves the ending's round asked, the waiter told
        let round ← flags.get
        let rt ← collectFinal (← rt.askDue) (block := true)
        let rt ← collectFinal (← rt.askDue) (block := true)
        expect (rt.exiting && told.endings.length == 1 && round.isEmpty && (← flags.get) == [true])
            "delivery/ending-saves/told-then-saved")
      (onSave := fun flush => flags.modify (· ++ [flush]))

/-- The session's ending reads a connection's socket once more for the fences it holds: two `info`s
in one read, a round that answers the first, a third that the socket holds while the framer holds
the second, so that no round reads it, and the program's end: the round that hears the end answers
the second, reads the third and answers it too, before the ending notifies the waiter and records
how the session ended. -/
def endingSocket (dir : String) : IO Unit :=
  withWaiter dir "ending-socket" fun rt peer _ watch => do
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .info].flatMap Wire.encode).toArray)
    let rt ← oneRound rt
    writeAll peer (ByteArray.mk (Wire.encode .info).toArray)
    let (rt, events) ← pollRound (endedNow rt) (limitMs := some 100)
    let (rt, heard, told) ← pumpEnding rt events peer watch
    let told' ← receive watch told
    IO.println s!"delivery/ending-socket: {heard.dones} of 3 fences answered before the ending"
    expect
        (rt.exiting && rt.final.isSome && heard.dones == 3 && told.endings.isEmpty &&
          told'.endings.length == 1)
        "delivery/ending-socket/every-fence-first"

/-- The session's ending answers no fence behind a message it did not step: an `info`, a resize and
an `info` in one read, to a session whose program has ended, get the first answered, and the resize,
which sizes no program's terminal, is not stepped, so that the second, which would say it was, goes
unanswered. -/
def endingResize (dir : String) : IO Unit :=
  withWaiter dir "ending-resize" fun rt peer _ watch => do
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .resize 30 9, .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound (endedNow rt) (limitMs := some 100)
    let (rt, before, _) ← pumpEnding rt events peer watch
    let heard ← receive peer before
    IO.println s!"delivery/ending-resize: {heard.dones} of 2 fences answered"
    expect (rt.exiting && heard.dones == 1) "delivery/ending-resize/stops-at-resize"

/-- The session's ending reads a connection once, whatever it keeps writing: a socket that holds
more `info`s than two reads take, to a session whose program has ended, gives the round that hears
the end its read and the ending's one more, and no further, and the ending comes in that round. -/
def endingBound (dir : String) : IO Unit :=
  withWaiter dir "ending-bound" fun rt peer fd _ => do
    let fences := ByteArray.mk ((List.replicate 60000 Wire.Msg.info).flatMap Wire.encode).toArray
    let mut written := 0
    repeat
      match ← write peer fences (USize.ofNat written) with
      | .wrote n =>
        written := written + n
        if n == 0 || written ≥ fences.size then
          break
      | _ =>
        break
    let (rt, events) ← pollRound (endedNow rt) (limitMs := some 100)
    let infos :=
      events.countP fun
        | .msg id .info => id == fd.toNat
        | _ => false
    let ends :=
      events.any fun
        | .childExited _ => true
        | _ => false
    let rt ← turn rt events
    let twoReads := min written (2 * 65536)
    IO.println
        s!"delivery/ending-bound: {written} bytes of fences written, {infos} released in the \
      round that heard the end"
    expect (ends && infos * 5 ≤ twoReads + 8 && twoReads ≤ infos * 5 + 10)
        "delivery/ending-bound/one-more-read"
    expect rt.exiting "delivery/ending-bound/ended"

/-- The holder's round that reads the end of its program's terminal asks after the program's end,
though the signal pipe carried nothing: a program that alone held a terminal of its own, a shell
that exits at once, ends, unreaped, and a descriptor that never carries a byte, an idle listener,
stands in the signal pipe's place; the rounds driven by hand, of a holder that has no worker, then
read the terminal's end, and the round that reads it finds how the program ended (`Session.asksOf`).
-/
def terminalClose (dir : String) : IO Unit := do
  let silent ← unixListen s!"{dir}/terminal-close.signals"
  try
    setNonblock silent
    let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "exit 0"]
    try
      setNonblock master
      discard <|
          await "the program that alone held its terminal to end" do
            return (← peekNohang pid) != .running
      let mut h : Holding :=
        { id := "terminal-close", own := "/bin/false", kept := Session.holder.begin "" true .empty,
          ptyFd := master, program := pid, signals := some silent, handed := #[] }
      let mut closing : Option Bool := none
      -- the program's end, or its terminal's, is there from the first round on, so none sleeps
      for _ in [:64] do
        if closing.isSome then
          break
        let next ← h.round
        if h.ptyOpen && !next.ptyOpen then
          closing := some next.ending.isSome
        h := next
      IO.println
          s!"delivery/terminal-close: the round that read the terminal's end \
          {if closing == some true then "found" else "did not ask after"} the program's end"
      expect closing.isSome "delivery/terminal-close/read-the-end"
      expect (closing == some true && h.ending == some (.exited 0)) "delivery/terminal-close/asks"
    finally
      discard (reapNohang pid)
      close master
  finally
    close silent
    IO.FS.removeFile s!"{dir}/terminal-close.signals"

/-- Open lock files under `dir`, `tag` naming them, until one takes the number `fd` had, keeping
each that takes a lower number open, which the caller closes (`spares`): the kernel gives the lowest
free number, so a lock file that takes a higher one finds `fd`'s taken by another descriptor. -/
private def takeNumber (dir tag : String) (fd : UInt32) (landed : IO.Ref (Option (UInt32 × String)))
    (spares : IO.Ref (List UInt32)) : IO Unit := do
  for i in [:64] do
    let path := s!"{dir}/{tag}-{i}.lock"
    let got ← flock 0o600 path
    if got < 0 then
      return
    let lock := got.toUInt64.toUInt32
    if lock == fd then
      landed.set (some (lock, path))
      return
    if lock > fd then
      close lock
      return
    spares.modify (lock :: ·)

/-- The worker closes each of its connections once, whatever number the kernel gives another
descriptor since: a client writes bytes its framer cannot read, and its connection closes; the
session's program then ended, and the save of its final screen, which this daemon, having started no
writer, makes itself as it gives the name up, opens lock files until one takes the closed
connection's number; and the lock file's descriptor stays open once the loop (`Daemon.run`) has
ended, whose last act closes what connections it still owns. That takes another attempt, at most 8,
when a descriptor another check opened meanwhile took the number. -/
def closedOnce (dir : String) : IO Unit := do
  let mut verdict := none
  for attempt in [:8] do
    let landed ← IO.mkRef (none : Option (UInt32 × String))
    let spares ← IO.mkRef ([] : List UInt32)
    let judged ← IO.mkRef (none : Option Bool)
    let tag := s!"closed-once-{attempt}"
    withPair dir tag (Vt.Vt.init 20 5) fun rt peer fd => do
        -- a frame longer than any message, which the framer cannot read
        writeAll peer
            (ByteArray.mk
              ((0 : UInt8) :: Wire.writeU32 (UInt32.ofNat (Wire.maxPayload + 1))).toArray)
        let rt : Rt Session.impl :=
          { rt with saveFinal := fun _ _ => takeNumber dir tag fd landed spares }
        Linger.Session.Shell.Daemon.run tag (endedNow rt)
        let some (lock, path) ← landed.get | return
        let held ←
          try
            namesHeld lock path
          catch _ =>
            pure false
        judged.set (some held)
        if held then
          close lock
    for spare in ← spares.get do
      close spare
    if let some held← judged.get then
      verdict := some held
      break
  let some held := verdict
    | throw (IO.userError "delivery/closed-once: no lock file took the closed connection's number")
  expect held "delivery/closed-once"

/-- A holder whose rounds fail goes on, telling each (`Holding.after`) and napping after it, in a
round that rests (`Holding.round`): one whose terminal every read and write refuses, a listener that
a client waits on, so that each round finds it readable, hears its worker all the same, which the
check plays at the other end of its channel. It tells the worker where to start, keeps the input it
could not write, asks the program, which runs as the leader of a session of its own, to end once the
worker asks it, and tells the worker that it did. -/
def failedRound (dir : String) : IO Unit := do
  let child ← startKept "sleep" #["300"] true
  let path := s!"{dir}/failed-round.term"
  let term ← unixListen path
  let waiter ← connectedOr "the failed round's waiter" (← unixConnect path)
  let (ours, theirs) ← socketPair
  let typed := "typed".toUTF8
  let say (word : Session.Hold.Said) : IO Unit := do
    for chunk in Session.talk.say word do
      writeAll theirs chunk
  try
    setNonblock ours
    setNonblock theirs
    let mut h : Holding :=
      { id := "failed-round", own := "/bin/false",
        kept := Session.holder.begin "" true "base".toUTF8, ptyFd := term, program := child.pid,
        handed := #[], chan := some ours }
    say (.here "worker")
    say (.round { input := typed })
    let mut words : List Session.Hold.Told := []
    let mut part := ByteArray.empty
    let mut asked := false
    let mut rounds := 0
    let mut failed := 0
    let deadline := (← IO.monoMsNow) + hangMs
    let ending (w : Session.Hold.Told) : Bool :=
      match w with
      | .item note => (Session.eventNotes.events note).any (·.any (·.ends true |>.isSome))
      | _ => false
    while !words.any ending && (← IO.monoMsNow) < deadline do
      h ← h.round
      -- the round after one that failed rests, and reads nothing
      unless h.rested do
        rounds := rounds + 1
        if h.rounds.failure.isSome then
          failed := failed + 1
      h ← h.after
      if let some bytes← read theirs 65536 then
        let some (more, rest) := Session.talk.told (part ++ bytes)
          | throw (IO.userError "delivery/failed-round: the holder told what is no word")
        words := words ++ more
        part := rest
      if !asked && !words.isEmpty then
        say (.round { asks := [.stop] })
        asked := true
    unless words.any ending do
      hung "the failed round's program to end"
    expect
        (failed == rounds && h.rounds.streak.any (·.count == rounds) &&
          Session.queue.owed h.input == typed.size)
        "delivery/failed-round/every-round-failed"
    let started :=
      match words.head? with
      | some (.start s) => s.base == "base".toUTF8 && s.notes.isEmpty && !s.ended
      | _ => false
    expect (started && h.killed && words.length == 2) "delivery/failed-round/served"
  finally
    close ours
    close theirs
    close waiter
    close term
    IO.FS.removeFile path
    retireKept child

/-- A holder whose workers end as they start goes on trying, and waits longer before each try, as a
loop does whose rounds fail (`Failures.nap`): it starts the second at once, and each after it no
sooner than its nap after the one before. Its rounds are driven by hand here, over a listener no
client calls in its terminal's place, and each of its workers is a program that ends at once. -/
def failedWorkers (dir : String) : IO Unit := do
  let child ← startKept "sleep" #["300"] true
  let path := s!"{dir}/failed-workers.term"
  let term ← unixListen path
  let nap := Linger.Session.Failures.nap Linger.Session.process
  let naps := [nap none, nap (some (nap none)), nap (some (nap (some (nap none))))]
  try
    let mut h : Holding :=
      { id := "failed-workers", own := "/bin/false",
        kept := Session.holder.begin "/bin/false" true .empty, ptyFd := term, program := child.pid,
        handed := #[], due := some (none, 0) }
    let mut starts : List Nat := []
    let deadline := (← IO.monoMsNow) + hangMs
    let mut over := false
    while !over && (← IO.monoMsNow) < deadline do
      let next ← h.round
      if next.worker != h.worker then
        starts := starts ++ [next.startedAt]
      h := next
      -- the last of them has ended and is reaped, and the next is yet to start
      over := starts.length ≥ naps.length + 2 && h.chan.isNone && h.gone.isEmpty
    unless over do
      hung "the holder's workers to end"
    let gaps := (starts.zip (starts.drop 1)).map fun (one, next) => next - one
    IO.println s!"delivery/failed-workers: {starts.length} workers, {gaps} ms from one to the next"
    expect ((naps.zip (gaps.drop 1)).all fun (nap, gap) => nap ≤ gap)
        "delivery/failed-workers/naps-between"
  finally
    close term
    IO.FS.removeFile path
    retireKept child

/-- A holder that naps after a failed round reads what is typed all the same: the nap is a deadline
of its poll, in a round that rests (`Holding.round`), which a line that a client opens at the
keyboard ends, and what is typed on a line, and no sleep. The holder's rounds fail as
`failedRound`'s do, over a listener that a client waits on in its terminal's place, each followed by
a round that rests, until it naps for as long as it ever does (`Failures.napCapMs`), which it does
while nothing is typed; then a client opens a line, and the holder's nap is over at once, and the
round after it takes the line; and the client types, which ends the next nap as soon, and the round
after it reads what was typed, which the holder keeps for the program, whose terminal took none of
it. A host under load may take as long over a round as a nap lasts, which says nothing of the nap:
the check is then played again (`inTime`). -/
def failedNap (dir : String) : IO Unit :=
  inTime fun play tell => do
    let child ← startKept "sleep" #["300"] true
    let termPath := s!"{dir}/failed-nap-{play}.term"
    let keysPath := s!"{dir}/failed-nap-{play}.keys"
    let term ← unixListen termPath
    let waiter ← connectedOr "the failed nap's waiter" (← unixConnect termPath)
    let keys ← unixListen keysPath
    let cap := Linger.Session.Failures.napCapMs
    let typed := "typed".toUTF8
    let line ← IO.mkRef (none : Option UInt32)
    try
      setNonblock keys
      let mut h : Holding :=
        { id := "failed-nap", own := "/bin/false", kept := Session.holder.begin "" true .empty,
          ptyFd := term, program := child.pid, handed := #[], keysFd := some keys }
      -- how long the round after each round that failed took, while nothing was typed
      let mut naps : List Nat := []
      let mut failed := true
      -- whether the last of them, and each of the two after it that is timed, rested
      let mut rested := false
      let deadline := (← monotonicMs) + hangMs
      while !h.rounds.streak.any (·.napped == cap) && (← monotonicMs) < deadline do
        h ← h.round
        failed := failed && h.rounds.failure.isSome
        h ← h.after
        let began ← monotonicMs
        h ← h.round
        naps := naps ++ [(← monotonicMs) - began]
        rested := h.rested
        h ← h.after
      let capped := h.rounds.streak.any (·.napped == cap)
      -- a client opens a line once a round failed, and types once the next did
      h ← h.round
      failed := failed && h.rounds.failure.isSome
      h ← h.after
      let opened ← connectedOr "the failed nap's client" (← unixConnect keysPath)
      line.set (some opened)
      let began ← monotonicMs
      h ← h.round
      let openedMs := (← monotonicMs) - began
      rested := rested && h.rested
      h ← h.after
      h ← h.round
      failed := failed && h.rounds.failure.isSome
      let took := h.lines.length
      h ← h.after
      writeAll opened typed
      let began ← monotonicMs
      h ← h.round
      let typedMs := (← monotonicMs) - began
      rested := rested && h.rested
      h ← h.after
      h ← h.round
      failed := failed && h.rounds.failure.isSome
      for fd in h.lines do
        close fd
      IO.println
          s!"delivery/failed-nap: naps of {naps} ms while nothing was typed, of {openedMs} ms once a \
            line opened and of {typedMs} ms once it was typed on"
      let napped := capped && failed && rested && naps.getLast?.any (cap ≤ ·)
      let opens := capped && rested && took == 1
      let types := capped && rested && Session.queue.owed h.input == typed.size
      tell (openedMs < cap / 2 && typedMs < cap / 2) (napped && opens && types) fun _ => do
          expect napped "delivery/failed-nap/naps"
          expect (opens && openedMs < cap / 2) "delivery/failed-nap/a-line-ends-it"
          expect (types && typedMs < cap / 2) "delivery/failed-nap/typing-ends-it"
    finally
      if let some fd← line.get then
        close fd
      close keys
      close waiter
      close term
      IO.FS.removeFile termPath
      IO.FS.removeFile keysPath
      retireKept child

/-- A worker of `stalledWorkers`, run with the words `args`, that gets nowhere: it says nothing to
its holder, unless the file at `goes` was there as it started, when it says that it is here and
then takes each item as it is told it, as a worker that gets somewhere does. It ends once its
holder's end of its channel closes. -/
def stalledWorker (goes : String) (args : List String) : IO UInt32 := do
  let some (_, chan, _) := Session.talk.begun (args.dropWhile (· != "__work")) | return 2
  let chan := UInt32.ofNat chan
  let goes ← System.FilePath.pathExists goes
  let say (word : Session.Hold.Said) : IO Unit := do
    for chunk in Session.talk.say word do
      writeAll chan chunk
  if goes then
    say (.here "worker")
  let mut part := ByteArray.empty
  repeat
    let some bytes ← read chan 65536 | return 0
    let some (told, rest) := Session.talk.told (part ++ bytes) | return 1
    part := rest
    let items := (told.filter (· matches .item _)).length
    if goes && items != 0 then
      say (.round { took := items })
  return 0

/-- A holder ends a worker that gets nowhere once its wait for it is over, waits twice as long for
each that follows one, up to `stallMs * 2 ^ stallDoublings`, and as long as for the first again
once one got somewhere (`no_worker_keeps`). Its rounds are driven by hand here: its program writes a
byte before each, so that none sleeps, and each of its workers is a process of this suite's that
says nothing (`stalledWorker`), `stallDoublings + 2` of them, and then one that takes what it is
told. The holder counts its wait in steps of `heldMs` at most, of the time it ran itself: before
each round the check sets when it last counted to the clock's beginning, as a holder finds it that
was stopped since, or whose host froze, so that each round counts a whole step and no more, and a
wait of `ms` milliseconds is over after `ms / heldMs` rounds, which no worker waits out otherwise.
It counts nothing before a worker's start. -/
def stalledWorkers (dir : String) : IO Unit := do
  let goes := s!"{dir}/stalled-workers.goes"
  let exe := (← IO.appPath).toString
  let child ← startKept "sleep" #["300"] true
  let (term, program) ← socketPair
  let stallMs := Session.Hold.stallMs
  let heldMs := Session.Hold.heldMs
  let silent := Session.Hold.stallDoublings + 2
  -- the worker that runs, and the holder's end of its channel
  let last ← IO.mkRef (none : Option (UInt32 × UInt32))
  try
    for fd in [term, program] do
      setNonblock fd
    let mut h : Holding :=
      { id := "stalled-workers", own := exe, kept := Session.holder.begin exe true .empty,
        ptyFd := term, program := child.pid, handed := #[], childArgs := ["--stalled-worker", goes],
        due := some (none, 0) }
    let writes : IO Unit := discard <| write program (ByteArray.mk #[46]) 0
    let deadline := (← monotonicMs) + 3 * hangMs
    -- each worker's pid, how long the holder's wait for it was, how many rounds it lasted, whether
    -- the holder had counted nothing as each began, and what the first round counted of the first
    let mut pids : List UInt32 := []
    let mut waits : List Nat := []
    let mut rounds : List Nat := []
    let mut fresh := true
    let mut step : Option (Nat × Bool) := none
    for nth in [0:silent] do
      while h.chan.isNone && (← monotonicMs) < deadline do
        -- the round that starts the worker sleeps no more than those after it
        let now ← monotonicMs
        if h.due.all (·.2 ≤ now) then
          writes
        h ← { h with silence := { h.silence with seen := 0 } }.round
      let some chan := h.chan
        | throw (IO.userError "delivery/stalled-workers: the holder's next worker did not start")
      last.set (some (h.worker, chan))
      pids := pids ++ [h.worker]
      fresh := fresh && h.silence.ms == 0
      waits := waits ++ [((Session.holder.awaits h.kept).map (·.ms)).getD 0]
      let mut lasted := 0
      while h.chan.isSome && (← monotonicMs) < deadline do
        writes
        h ← { h with silence := { h.silence with seen := 0 } }.round
        lasted := lasted + 1
        if nth == 0 && lasted == 1 then
          step := some (h.silence.ms, h.chan.isSome)
      if h.chan.isSome then
        throw (IO.userError "delivery/stalled-workers: a worker that got nowhere was not ended")
      last.set none
      rounds := rounds ++ [lasted]
    -- the next worker gets somewhere: it takes all that the program wrote, and then one byte more,
    -- which the holder awaits no longer than it did the first
    IO.FS.writeFile goes ""
    let mut served := false
    while !served && (← monotonicMs) < deadline do
      h ← h.round
      last.set (h.chan.map ((h.worker, ·)))
      served := h.chan.isSome && (Session.holder.awaits h.kept).isNone
    let mut back : Option Nat := none
    if served then
      writes
      while back.isNone && (← monotonicMs) < deadline do
        h ← h.round
        back := (Session.holder.awaits h.kept).map (·.ms)
    let doubled := (List.range silent).map fun n => stallMs * 2 ^ min n Session.Hold.stallDoublings
    IO.println
        s!"delivery/stalled-workers: {pids.length} workers got nowhere, awaited {waits} ms, each for \
          {rounds} rounds, and the wait after one that got somewhere is {back} ms"
    expect (pids.eraseDups.length == silent && h.gone.isEmpty && served)
        "delivery/stalled-workers/each-ended"
    expect (waits == doubled && rounds == doubled.map (· / heldMs))
        "delivery/stalled-workers/doubles"
    expect (fresh && step == some (heldMs, true)) "delivery/stalled-workers/steps"
    expect (served && back == some stallMs) "delivery/stalled-workers/back"
  finally
    -- the worker that still runs, whose channel its holder would close
    if let some (pid, chan)← last.get then
      close chan
      discard <| signalChild pid 9
      discard <| waitFor hangMs (return (← reapNohang pid) != .running)
    for fd in [term, program] do
      close fd
    retireKept child

/-- A holder judges its worker silent only once it heard what the worker's channel held
(`Holding.round`). Its rounds are driven by hand here, and the check plays its worker at the other
end of its channel: the program writes a byte, which the holder tells the worker; the check then sets
what the holder counted of its wait for the worker's round to all that the wait lasts, as the clock
of a holder that did not run would have it, with the worker's round in the channel already, and the
round that follows hears it and ends no worker. With the next byte told and counted so, and no word
in the channel, the round ends the worker, as one that got nowhere. -/
def heardFirst (_ : String) : IO Unit := do
  let child ← startKept "sleep" #["300"] true
  let stand ← startKept "sleep" #["300"] true
  let (term, program) ← socketPair
  let (ours, theirs) ← socketPair
  let say (word : Session.Hold.Said) : IO Unit := do
    for chunk in Session.talk.say word do
      writeAll theirs chunk
  try
    for fd in [term, program, ours, theirs] do
      setNonblock fd
    let mut h : Holding :=
      { id := "heard-first", own := "/bin/false", kept := Session.holder.begin "" true .empty,
        ptyFd := term, program := child.pid, handed := #[], chan := some ours, worker := stand.pid }
    say (.here "worker")
    let mut part := ByteArray.empty
    -- whether the worker was not ended with its round in the channel, and was with none there
    let mut verdicts : List Bool := []
    for answers in [true, false] do
      -- a holder that ended the worker it heard has no channel to tell the next byte on
      if h.chan.isNone then
        break
      discard <| write program (ByteArray.mk #[46]) 0
      let mut told := false
      let deadline := (← monotonicMs) + hangMs
      while !told && (← monotonicMs) < deadline do
        h ← h.round
        if let some bytes← read theirs 65536 then
          let some (more, rest) := Session.talk.told (part ++ bytes)
            | throw (IO.userError "delivery/heard-first: the holder told what is no word")
          part := rest
          told := more.any (· matches .item _)
      let some wait := Session.holder.awaits h.kept
        | throw (IO.userError "delivery/heard-first: the holder awaits no round for what it told")
      if answers then
        say (.round { took := 1 })
      h ← { h with silence := { wait := some wait, ms := wait.ms, seen := 0 } }.round
      verdicts := verdicts ++ [h.chan.isSome && h.gone.isEmpty]
    let silent :=
      match verdicts with
      | [_, false] => "was ended"
      | [_, true] => "stayed"
      | _ => "was not tried"
    IO.println
        s!"delivery/heard-first: of a wait counted to its end, the worker whose round was in the \
          channel {if verdicts.head? == some true then "stayed" else "was ended"}, and the one that \
          said nothing {silent}"
    -- the worker it ended is gone, reaped by that round or yet to be
    let ended ← waitFor hangMs (return (← peekNohang stand.pid) != .running)
    expect (verdicts.head? == some true) "delivery/heard-first/heard"
    expect (verdicts == [true, false] && ended) "delivery/heard-first/silent"
  finally
    for fd in [term, program, theirs] do
      close fd
    retireKept stand
    retireKept child

/-- A holder leaves its program's output unread while its worker is behind, for no longer at once
than it has patience for (`Session.holder.patience`), and loses none of it while less of it waits
than a late worker loses (`lateAhead`). The check plays the program, which writes all that its
terminal takes, and the worker, which takes what it was told a while after it is as far behind as
the holder reads ahead, four times, together longer than that patience, and then takes nothing
while the program writes a quarter of what a late worker loses. The holder reads on once the worker
took it, and no sooner but once its patience ran out, as it does at last: it then reads all that
the program writes and tells the worker, which is behind, none of it. Once the worker takes what it
was told, the holder tells it the rest, all that the program wrote. -/
def behindWorker : IO Unit := do
  let waits := [300, 300, 300, 300]
  let child ← startKept "sleep" #["300"] true
  let (term, program) ← socketPair
  let (ours, theirs) ← socketPair
  -- the output the worker was told, how much of it its rounds took, how many bytes its items are
  -- that it has yet to take, how many rounds it said, and whether it takes all it is told from now
  let told ← IO.mkRef ByteArray.empty
  let took ← IO.mkRef 0
  let behind ← IO.mkRef 0
  let said ← IO.mkRef 0
  let takes ← IO.mkRef false
  let worker : IO Unit := do
    let say (word : Session.Hold.Said) : IO Unit := do
      for chunk in Session.talk.say word do
        writeAll theirs chunk
    say (.here "worker")
    let mut waits := waits
    let mut items := 0
    let mut part := ByteArray.empty
    repeat
      if (← poll #[theirs] #[POLLIN] 20)[0]! == 0 then
        -- it was told no more: the worker takes what it was told, once it takes all
        if (← takes.get) && items != 0 then
          behind.set 0
          took.set (← told.get).size
          say (.round { took := items })
          items := 0
        continue
      let some bytes ← read theirs 65536 | return
      let some (words, rest) := Session.talk.told (part ++ bytes)
        | throw (IO.userError "delivery/behind: the holder told what is no word")
      part := rest
      for word in words do
        if let .item note := word then
          items := items + 1
          behind.modify (· + note.size)
          for event in (Session.eventNotes.events note).getD [] do
            if let .ptyOut output := event then
              told.modify (· ++ ByteArray.mk output.toArray)
      if Session.Hold.readAhead ≤ (← behind.get) then
        if let ms :: later := waits then
          discard <| nap ((← monotonicMs) + ms) ms
          said.modify (· + 1)
          behind.set 0
          took.set (← told.get).size
          say (.round { took := items })
          items := 0
          waits := later
  try
    let hears ← IO.asTask worker .dedicated
    let (written, holds, sooner, on, untold, whole) ←
      try
        for fd in [term, program, ours] do
          setNonblock fd
        let mut h : Holding :=
          { id := "behind", own := "/bin/false", kept := Session.holder.begin "" true .empty,
            ptyFd := term, program := child.pid, handed := #[], chan := some ours }
        let output := ByteArray.mk ((Array.range 65536).map fun i => UInt8.ofNat (i % 251))
        let mut written := ByteArray.empty
        -- for how many milliseconds the holder stopped reading, each time it did, and whether it
        -- ever read on before its patience ran out with no round of the worker's to let it
        let mut holds : List Nat := []
        let mut since : Option Nat := none
        let mut sooner := false
        let mut on := false
        let deadline := (← monotonicMs) + hangMs
        while !on && (← monotonicMs) < deadline do
          -- far less than a late worker loses, however slow the host is
          if written.size < (← took.get) + Session.Hold.lateAhead / 4 then
            if let .wrote n← write program output 0 then
              written := written ++ output.extract 0 n
          if since.isNone && !Session.holder.reads h.kept then
            since := some (← monotonicMs)
          h ← h.round
          if let some began := since then
            if Session.holder.reads h.kept then
              holds := holds ++ [(← monotonicMs) - began]
              since := none
              sooner := sooner || (← said.get) < (holds.filter (· < Session.holder.patience)).length
          -- the worker took nothing since its last round, and the holder read all the program wrote
          -- since, a quarter of what a late worker loses
          on :=
            (← said.get) == waits.length &&
              (← took.get) + Session.Hold.lateAhead / 4 ≤ written.size &&
              (← poll #[term] #[POLLIN] 0)[0]! == 0
        unless on do
          hung "the holder to read on past a worker that takes nothing"
        -- of all that, the worker was told no more than the holder reads ahead of it, and an item
        let untold := decide ((← behind.get) < 3 * Session.Hold.readAhead)
        takes.set true
        while (← told.get).size < written.size && (← monotonicMs) < deadline do
          h ← h.round
        pure (written, holds, sooner, on, untold, (← told.get) == written)
      finally
        close ours
    -- the holder's end, closed with a word of the worker's unread, resets the worker's
    if let .error err← IO.wait hears then
      IO.println s!"delivery/behind: the worker read no more: {err}"
    IO.println
        s!"delivery/behind: {written.size} bytes written, and the holder stopped reading for \
          {holds} ms"
    expect on "delivery/behind/reads-on"
    expect (!holds.isEmpty && !sooner) "delivery/behind/no-sooner"
    expect untold "delivery/behind/untold"
    expect whole "delivery/behind/whole"
  finally
    for fd in [term, program, theirs] do
      close fd
    retireKept child

/-- The probe of `signal-after`, in a process of its own, since a process makes its signal pipe once
(`Os.Shell.signalPipe`): a worker's loop that has ended, then a signal. It makes its signal pipe and
runs the loop (`Daemon.run`) over a session whose program has ended and which has no connection, so
that the loop ends at once; then lock files under `dir` take the lowest free numbers, as descriptors
the process opens next would, up to the number of the pipe's write end, and it sends itself SIGTERM,
whose handler writes the signal's number to the pipe. Its status: 0 when the pipe carried the number
and no lock file changed, 3 when a lock file took a byte, 4 when neither heard the signal within the
hang bound. -/
def signalProbe (dir : String) : IO UInt32 := do
  let (sigRead, sigWrite) ← signalPipe
  let path := s!"{dir}/signal.sock"
  let listener ← unixListen path
  let term ← unixListen s!"{path}.term"
  withChannel fun channel => do
      let rt ← runtime channel (Session.State.boot (Vt.Vt.init 20 5) [] []) listener term
      Linger.Session.Shell.Daemon.run "signal"
          { rt with
            ended := true, exiting := true, signals := some sigRead, signalWrite := some sigWrite }
  close listener
  close term
  let mut locks : List (UInt32 × String) := []
  for i in [:64] do
    let lockPath := s!"{dir}/signal-{i}.lock"
    let got ← flock 0o600 lockPath
    if got < 0 then
      break
    let fd := got.toUInt64.toUInt32
    locks := locks ++ [(fd, lockPath)]
    if fd ≥ sigWrite then
      break
  -- the read end is the pipe's, unless a lock file took its number
  let piped := !locks.any (·.1 == sigRead)
  let changed : IO Bool :=
    locks.anyM fun (_, lockPath) => do
      return (← System.FilePath.metadata lockPath).byteSize != 0
  let heard ← IO.mkRef ([] : List UInt8)
  kill (← getpid) 15
  let came ←
    waitFor hangMs do
        if ← changed then
          return true
        if piped && (← poll #[sigRead] #[POLLIN] 0)[0]! &&& POLLIN != 0 then
          if let some bytes← read sigRead 64 then
            heard.modify (· ++ bytes.toList)
        return (← heard.get).contains 15
  if ← changed then
    return 3
  return if came then 0 else 4

/-- A signal that comes once the daemon's loop has ended reaches its signal pipe and no other
descriptor: the loop's cleanup leaves the pipe open until the process exits, since its handlers
stay and the number of a pipe it closed may be another descriptor's by then (`signalProbe`, in a
process of its own, which reports that the pipe heard the signal, or that a lock file that took the
pipe's number got its byte). -/
def signalAfter (dir : String) : IO Unit := do
  let dir := s!"{dir}/signal-after"
  IO.FS.createDirAll dir
  let probe ←
    IO.Process.spawn
        { cmd := (← IO.appPath).toString, args := #["--delivery-signals", dir], stdin := .null,
          stdout := .null, stderr := .inherit }
  let status ← awaitProcess probe "the signal probe to end"
  expect (status == some 0 || status == some 3) "delivery/signal-after/heard"
  expect (status == some 0) "delivery/signal-after/pipe-only"

/-- The checks of the delivery suite that wait out a grace, a slow reader, an ending, naps, a
holder's patience, a client's second behind or a window of a worker's CPU time, which run beside the
rest (`together`): each runs its own daemon at a socket of its own. -/
private def waiting : List String :=
  ["close-grace", "shutdown-grace", "slow-reader", "ending-bound", "failed-workers", "failed-nap",
    "stalled-workers", "behind", "serve", "closing-restart", "behind-string", "resized-string",
    "stale", "small", "slow-client"]

/-- The delivery suite, or only the check named `only`. -/
def run (only : Option String := none) : IO UInt32 := do
  let checks : List (String × (Env → IO Unit)) :=
    ([("colours", fun dir => largeReplay dir false), ("marks", fun dir => largeReplay dir true),
            ("exit", exitTail), ("snapshot", snapshotOrder), ("pending-wrap", pendingWrap),
            ("repeat", repeatedAttach), ("duplicate", duplicateEffect), ("prefix", prefixOrder),
            ("title", titleChunks), ("live-bound", liveBound), ("stall", stallFlood),
            ("stale", staleClient), ("brief", briefStop), ("small", smallDebt),
            ("slow-client", slowClient), ("behind-restart", fun dir => waitingRestart dir false),
            ("resized-restart", fun dir => waitingRestart dir true),
            ("closing-restart", closingRestart), ("hung-up-unread", hungUpUnread),
            ("info-flood", infoFlood), ("close-grace", fun dir => closeGrace dir false),
            ("shutdown-grace", fun dir => closeGrace dir true), ("slow-reader", slowReader),
            ("closing-bound", closingBound), ("close-order", closeOrder),
            ("large-batch", largeBatch), ("failure-feedback", failureFeedback),
            ("unwritable", unwritable), ("ending-held", endingHeld), ("ending-saves", endingSaves),
            ("ending-socket", endingSocket), ("ending-resize", endingResize),
            ("ending-bound", endingBound), ("terminal-close", terminalClose),
            ("closed-once", closedOnce), ("failed-round", failedRound),
            ("failed-workers", failedWorkers), ("failed-nap", failedNap),
            ("stalled-workers", stalledWorkers), ("heard-first", heardFirst),
            ("behind", fun _ => behindWorker), ("signal-after", signalAfter)] :
          List (String × (String → IO Unit))).map
      fun (name, check) => (name, fun e => check e.dir)
  let checks :=
    checks ++
      [("serve", serveTail), ("behind-string", fun e => stringRestart e false),
        ("resized-string", fun e => stringRestart e true)]
  if let some name := only then
    if !(checks.any (·.1 == name)) then
      throw (IO.userError s!"unknown delivery check '{name}'")
  -- `Env.make` puts the state directory under `socketRoot`, so Unix socket paths depend
  -- on neither the checkout's length nor `TMPDIR`.
  Env.suite "delivery" fun e => do
      let chosen := checks.filter fun (name, _) => only.isNone || only == some name
      let (waits, rest) := chosen.partition fun (name, _) => waiting.contains name
      together
          (waits.map (·.2 e) ++
            [do
              for (_, check) in rest do
                check e])

end Linger.Session.Suites.Delivery
