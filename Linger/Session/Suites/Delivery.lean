module

import Verify.Harness
public import Linger.Session.WorldCode.Daemon
public import Linger.Session.WorldCode.Daemon.Loop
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

/-- What a peer has decoded from the real wire stream so far. -/
structure Received where
  /-- The frame decoder's state between reads. -/
  decoder : Wire.Decoder := {}
  /-- Output bytes, in arrival order. -/
  bytes : ByteArray := .empty
  /-- Each exit frame: the count of output bytes before it, and its status. -/
  exits : List (Nat × UInt32) := []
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

/-- Decode the real wire stream, recording exit's position among output bytes. -/
def receive (peer : UInt32) (r : Received) : IO Received := do
  let mut r := r
  while !r.eof do
    match ← read peer 65536 with
    | none =>
      r := { r with eof := true }
    | some chunk =>
      if chunk.isEmpty then
        break
      let (decoder, msgs) := r.decoder.feed chunk.toList
      r := { r with decoder }
      for msg in msgs do
        match msg with
        | .output bytes =>
          r :=
            { r with
              bytes := r.bytes ++ ByteArray.mk bytes.toArray
              bounded := r.bounded && bytes.length ≤ Session.outputChunk }
        | .exited status =>
          r := { r with exits := r.exits ++ [(r.bytes.size, status)] }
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

/-- Fill the actual kernel send buffer without reading the peer. No sleep-based
assumption about socket buffer sizes; writable readiness decides when to stop. -/
def stall (rt : Rt Session.impl) (fd : UInt32) : IO (Rt Session.impl) := do
  let mut rt := rt
  for _ in [:512] do
    let some c := rt.conn? fd | break
    let ready ← poll #[fd] #[POLLOUT] 0
    if ready[0]! &&& POLLOUT == 0 then
      break
    match ← flushConn rt.paint rt.standing c with
    | none =>
      rt ← rt.closeConn fd
      break
    | some c =>
      rt := rt.setConn c
  return rt

/-- What a connection's bytes do, read as the daemon reads them, through linger's framing
(`Linger.Session.framer`): the connection's framer takes them, then gives one release a round,
each pumped through the effect interpreter, until it holds nothing or the connection closes, which
drops what it holds. A closing connection reads nothing, and one the runtime holds no transport
for, which a check planted in the session only, reads through a framer of its own. -/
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
      let (rt', events) ← pollRound rt (limitMs := some 100)
      rt ← pump rt' events
  unless came do
    hung s!"{size} bytes{if wantEof then " and their end" else ""} to reach the peer"
  return (rt, r)

/-- Run `f` over a session of one connection, over a socket pair: the client's end, `peer`, and the
daemon's, `fd`. The cleanup closes the daemon's ends the runtime's record of its open transports
still holds (`Rt.owned`), whatever `f` did or raised, and the client's end unless `f` closed it
itself (`closesPeer`): the checks run beside each other (`together`), and a descriptor closed twice
may close another check's, which the kernel gave the freed number meanwhile. -/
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
      -- An independent idle listener fills the unused pty poll slot. New
      -- clients may connect to `listener` without making this slot readable.
      -- No program runs: its ending is settled, so no round reaps one.
      let rt : Rt Session.impl :=
        { st, listenFd := listener, ptyFd := idle, childPid := 0, ending := some .unknown,
          conns := [{ fd }], owned, saveCkpt := fun _ _ => pure (), dropCkpt := pure () }
      f rt peer fd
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
      let (rt, events) ← pollRound rt (limitMs := some 100)
      let rt ← pump rt events
      let rt ← stall rt fd
      let ready ←
        if (rt.conn? fd).isSome then
          poll #[fd] #[POLLOUT] 0
        else
          pure #[0]
      expect ((rt.conn? fd).isSome && ready[0]! &&& POLLOUT == 0)
          s!"delivery/{label}/stalled-client-retained"
      let rt ← pump rt [.ptyOut live.toList]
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
      rt ← pump rt' feedback
    rt ← stall rt fd
    expect ((rt.conn? fd).any (·.pending)) "delivery/exit/actually-stalled"
    rt ← pump rt [.childExited (.signaled 9)]
    let (_, got) ← collect rt peer expected.size true
    IO.println s!"delivery/exit: received {got.bytes.size} / {expected.size} output bytes"
    expect (got.bytes == expected) "delivery/exit/exact-tail"
    expect (got.endings == [(expected.size, .signaled 9)] && got.exits == [(expected.size, 137)])
        "delivery/exit/ending-follows-tail"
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
          let rt ← pump rt [.ptyOut live.toList]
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
      let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      let (rt, feedback) ← runEffect rt (.replay fd.toNat (Replay.start vt))
      let (rt, got) ← collect rt peer (2 * expected.size)
      expect
          (feedback.isEmpty && (rt.conn? fd).isSome && got.bytes == expected ++ expected &&
            !got.decoder.errored &&
            got.bounded &&
            got.saving == [(expected.size, false, false)])
          "delivery/repeat/second-replay-follows"

/-- A queued reply may precede the attach message; its short-write remainder
must precede the captured replay, just as later PTY output must follow it. -/
def prefixOrder (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  withPair dir "prefix" vt fun rt peer fd => do
      let mut rt := rt
      let preceding := ByteArray.mk (Array.replicate (8 * Session.outputChunk) 0x41)
      for _ in [:8] do
        let (rt', events) ←
          runEffect rt (.send fd.toNat (.output (List.replicate Session.outputChunk 0x41)))
        rt ← pump rt' events
      rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      rt ← pump rt [.ptyOut [0x5A]]
      let expected := preceding ++ ByteArray.mk (Render.synced vt).toArray ++ "Z".toUTF8
      let (_, got) ← collect rt peer expected.size
      expect (got.bytes == expected && !got.eof && !got.decoder.errored)
          "delivery/prefix/queued-reply-replay-live"

/-- A title the door cuts between glyphs to `Vt.Ref.titleCap` bytes, with four-byte characters and
a newline in it, fits one slice of replay, as a title a session holds does, and replay must
sanitize it as the renderer does. The check also holds the fixture to a newline, which replay must
sanitize, and a four-byte character, which it must encode, as the renderer does. The attach is told
the session's saves once, after the repaint (`saves_shown`). -/
def titleChunks (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedTitle
    | throw (IO.userError "delivery title fixture was refused")
  let kept := Linger.Session.Tests.Delivery.keepsNewlineAndFourByte vt
  withPair dir "title" vt fun rt peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      let expected := ByteArray.mk (Render.synced vt).toArray
      let (_, got) ← collect rt peer expected.size
      expect
          (kept && got.bytes == expected && !got.decoder.errored && got.bounded &&
            got.saving == [(expected.size, false, false)])
          (if kept then "delivery/title/exact-sanitized-chunks"
          else "delivery/title: the fixture's loaded title lacks '\\n' or a four-byte character")

/-- A repaint weighs nothing against the cap, and live output past it restarts a client that does
not read rather than cutting it: at the end of every pump, its outbox owes at most `outbufCap`
and the one output frame of the pump, and once it passed the cap it holds a restart, which drops
the output after it. Check what it owes after every pump, through the restart. -/
def liveBound (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedScreen false
    | throw (IO.userError "large delivery fixture was refused")
  withPair dir "bound" vt fun rt _peer fd => do
      let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      rt ← stall rt fd
      let chunk := List.replicate Session.outputChunk 0x42
      let frame := (Session.wire.encode (.output chunk)).length
      let mut bounded := true
      let mut restarted := false
      for _ in [:outbufCap / Session.outputChunk + 2] do
        let some c := rt.conn? fd | break
        bounded := bounded && Session.Outbox.owed Session.outbox c.box ≤ outbufCap + frame
        restarted := restarted || (Session.outbox.held c.box).any (·.restarts)
        let (rt', feedback) ← runEffect rt (.send fd.toNat (.output chunk))
        rt ← pump rt' feedback
      expect (bounded && restarted && (rt.conn? fd).isSome) "delivery/bound/live-restarts"

/-- The lines `stall`'s program prints, each of 63 `x`s and a newline: 6 MiB of them, half as
much again as a client's cap, `outbufCap`. -/
private def floodLines : Nat := 6 * 1024 * 1024 / 64

/-- What `stall`'s program prints last, which its screen then shows. -/
private def floodMark : String := "stall-marker"

/-- A client that stops reading while its session's program prints far past its cap,
`outbufCap`, is never cut: once it reads again it is still attached and shows the session's
screen, its daemon having dropped the output it owed it past its cap, said so
(`Wire.Msg.missed`) and repainted the session as it then stood. It was told the session's saves
once, as it attached, after the repaint of the screen it attached to, and not again at the restart,
which changes none of them (`saves_shown`). The program, `floodProbe`, prints under the daemon's
real terminal, and the rounds, driven by hand, report the most output one round read, which is the
most a client is owed past its cap between two of its daemon's looks at it. -/
def stallFlood (dir : String) : IO Unit := do
  let path := s!"{dir}/stall.sock"
  let listener ← unixListen path
  let silent ← unixListen s!"{path}.signals"
  let trigger := s!"{dir}/stall.go"
  let stop := s!"{dir}/stall.stop"
  try
    setNonblock listener
    setNonblock silent
    let peer ← connectedOr "the stalled client" (← unixConnect path)
    let owned ← IO.mkRef ([] : List UInt32)
    try
      let accepted ← accept listener
      if accepted < 0 then
        throw (IO.userError "the stalled client was not accepted")
      let fd := accepted.toUInt64.toUInt32
      owned.set [fd]
      setNonblock peer
      setNonblock fd
      let (pid, master) ←
        spawnPty 80 24 "" (← IO.appPath).toString #["--delivery-flood", trigger, stop]
      try
        let boot := Vt.Vt.init 80 24
        let st := (Session.step (.boot boot [] []) (.connected fd.toNat)).1
        let mut rt : Rt Session.impl :=
          { st, listenFd := listener, ptyFd := master, childPid := pid, signals := some silent,
            conns := [{ fd }], owned, saveCkpt := fun _ _ => pure (), dropCkpt := pure () }
        rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
        let marked (v : Vt.Vt) : Bool :=
          has ((String.fromUTF8? (ByteArray.mk (Render.screenText v).toArray)).getD "") floodMark
        -- the client reads nothing while the program prints
        IO.FS.writeFile trigger ""
        let mut largest := 0
        let mut total := 0
        let printedBy := (← IO.monoMsNow) + hangMs
        while !marked rt.st.vt && (← IO.monoMsNow) < printedBy do
          let (next, events) ← pollRound rt (limitMs := some 100)
          let read :=
            events.foldl
              (fun n event =>
                match event with
                | .ptyOut bytes => n + bytes.length
                | _ => n)
              0
          largest := max largest read
          total := total + read
          rt ← pump next events
        unless marked rt.st.vt do
          hung "the daemon to read the stall's last line"
        let kept := (rt.conn? fd).any (!·.closing)
        -- the client reads again, until it shows what the session shows
        let mut got : Received := {}
        let mut client := Vt.Vt.init 80 24
        let mut same := false
        let readBy := (← IO.monoMsNow) + hangMs
        while !got.eof && !same && (← IO.monoMsNow) < readBy do
          let fed := got.bytes.size
          -- a cut with bytes unread resets the connection, which ends it as the end of file does
          got ←
            try
              receive peer got
            catch _ =>
              pure { got with eof := true }
          client := client.feed (got.bytes.extract fed got.bytes.size).toList
          same := marked rt.st.vt && Render.screenText client == Render.screenText rt.st.vt
          if !same && !got.eof then
            let (next, events) ← pollRound rt (limitMs := some 100)
            rt ← pump next events
        unless same || got.eof do
          hung "the stalled client to show the session's screen"
        IO.println
            s!"delivery/stall: the program printed {total} bytes, at most {largest} in one round; \
            the client read {got.bytes.size} bytes of output and {got.missed.length} notices of \
            output dropped"
        expect (total > outbufCap) s!"delivery/stall/past-cap ({total} bytes)"
        expect
            (kept && (rt.conn? fd).any (!·.closing) && !got.eof && got.endings.isEmpty &&
              got.errors.isEmpty)
            "delivery/stall/still-attached"
        expect same "delivery/stall/current-screen"
        expect
            (!got.missed.isEmpty && !got.decoder.errored && got.bounded &&
              got.saving == [((Render.synced boot).length, false, false)])
            "delivery/stall/told-dropped"
      finally
        IO.FS.writeFile stop ""
        unless ← waitFor hangMs (return (← peekNohang pid) != .running) do
          discard <| signalChild pid 9
          discard <| await "the stall's program to end" (return (← peekNohang pid) != .running)
        discard (reapNohang pid)
        close master
    finally
      close peer
      for own in ← owned.modifyGet fun fds => (fds, []) do
        close own
  finally
    close listener
    close silent
    IO.FS.removeFile path
    IO.FS.removeFile s!"{path}.signals"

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
      rt ← pump next events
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
        let (next, events) ← pollRound rt (limitMs := some 100)
        rt ← pump next events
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
        rt ← pump rt' feedback
      let (rt', feedback) ← runEffect rt (.close fd.toNat)
      rt ← pump rt' feedback
      -- The peer never reads, so a close that kept it would keep it past any ceiling: the
      -- release is the outcome, and `hangMs` past the drain deadline only stops a hang.
      let began ← IO.monoMsNow
      if shutdown then
        rt ← drainConns rt
      else
        while (rt.conn? fd).isSome && (← IO.monoMsNow) - began < drainTimeoutMs + hangMs do
          let (rt', events) ← pollRound rt (limitMs := some 100)
          rt ← pump rt' events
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
        rt ← pump rt' feedback
      let reader ←
        IO.asTask
            (do
              -- pacing: the reader a loaded host slows, which takes nothing for half the bound
              IO.sleep (Os.hangMs / 2).toUInt32
              drainUntilEnd peer)
            Task.Priority.dedicated
      rt ← drainConns rt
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
        rt ← pump rt' more
        let mut peak := rt.conns.length
        for _ in [:Session.maxClients + 2] do
          let peer ← connectedOr "closing-bound" (← unixConnect s!"{dir}/closing-bound.sock")
          peers.modify (peer :: ·)
          let old := rt.conns.map (·.fd)
          let (rt', events) ← pollRound rt (limitMs := some 100)
          rt ← pump rt' events
          let added := rt.conns.filter (fun c => !old.contains c.fd)
          for c in added do
            rt ← deliver rt c.fd (Wire.encode (.attach .readOnly 0 0))
            rt ← stall rt c.fd
            let (rt', more) ← runEffect rt (.close c.fd.toNat)
            rt ← pump rt' more
          peak := max peak rt.conns.length
        expect (peak ≤ Session.maxClients) "delivery/bound/retired-connections"
      finally
        for peer in ← peers.get do
          close peer

/-- Child under the daemon's real PTY. File handshake lets the parent stop
reading the socket before output starts; no guessed scheduling delay. The parent writes the
trigger once its own wait for the repaint, under the hang guard, has ended, which began after this
child did, so the child waits for it up to `outlastMs`: a slow parent is then the hang it reports
(`hung`), never a tail this child gave up on. -/
def childProbe (trigger : String) : IO UInt32 := do
  if !(← waitFor outlastMs (System.FilePath.pathExists trigger)) then
    return 2
  let stdout ← IO.getStdout
  for _ in [:16] do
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

/-- Run the actual serving loop in a separate process with a private state dir.
The checkpoint hook signals child exit when it deletes the ended session's checkpoint, which the
attached reader saw end, before normal transport cleanup. -/
def serveProbe (dir : String) : IO UInt32 := do
  let bin ← IO.appPath
  let saveEnded := fun (st : Session.State) => do
    if ((Session.infoFields st).lookup "exit").isSome then
      IO.FS.writeFile s!"{dir}/saved" ""
  serve Session.impl "tail" "tail" dir [bin.toString, "--delivery-child", s!"{dir}/go"]
      (fun _ st _ => saveEnded st) (IO.FS.writeFile s!"{dir}/exited" "")
      (fun _ => pure (.ok (some (Terminal.Vt.Vt.init 20 5, dir, []))))
      { load := pure none, save := fun _ => pure (), writeIf := fun _ _ _ => pure (),
        restore := fun _ => pure (), loadFinal := pure none, saveFinal := fun _ _ => pure (),
        restoreFinal := fun _ => pure (), dropFinalIf := fun _ => pure () }
      "delivery-probe"
  return 0

private def serveTail (dir : String) : IO Unit := do
  let dir := s!"{dir}/serve"
  makeClosed dir
  let bin ← IO.appPath
  let server ←
    spawnGuarded
        { cmd := bin.toString, args := #["--delivery-server", dir]
          env := #[("LINGER_DIR", some dir)]
          stdin := .null, stdout := .null, stderr := .inherit }
  let peer ← IO.mkRef (none : Option UInt32)
  try
    if !(← awaitPath s!"{dir}/tail.sock") then
      throw (IO.userError "delivery server did not create its socket")
    let fd ← connectedOr "the delivery server's client" (← unixConnect s!"{dir}/tail.sock")
    peer.set (some fd)
    setNonblock fd
    writeAll fd (ByteArray.mk (Wire.encode (.attach .readOnly 0 0)).toArray)
    let repaint := ByteArray.mk (Render.synced (Terminal.Vt.Vt.init 20 5)).toArray
    let mut got : Received := {}
    let attachedBy := (← IO.monoMsNow) + hangMs
    while !got.eof && got.bytes.size < repaint.size && (← IO.monoMsNow) < attachedBy do
      got ← receive fd got
      if got.bytes.size < repaint.size then
        IO.sleep 1
    if got.bytes.size < repaint.size then
      if !got.eof then
        hung "the delivery server's initial repaint"
      throw (IO.userError "delivery server did not finish initial attach")
    -- The child's output fits the cap, but exceeds the kernel send buffer.
    -- Wait for the daemon to observe EOF while the client reads no bytes.
    IO.FS.writeFile s!"{dir}/go" ""
    let exited ← awaitPath s!"{dir}/exited"
    expect (exited && !(← System.FilePath.pathExists s!"{dir}/saved"))
        "delivery/serve/child-exit-observed"
    let deadline := (← IO.monoMsNow) + hangMs
    while !got.eof && (← IO.monoMsNow) < deadline do
      got ← receive fd got
      if !got.eof then
        IO.sleep 1
    unless got.eof do
      hung "the delivery server's stream to end"
    let expected := repaint ++ ByteArray.mk (Array.replicate (16 * Session.outputChunk) 0x51)
    expect (got.bytes == expected) "delivery/serve/exact-tail"
    expect
        (got.exits == [(expected.size, 7)] && got.eof && !got.decoder.errored &&
          got.decoder.buf.isEmpty)
        "delivery/serve/status-then-eof"
    let status ← awaitProcess server "the delivery server to end"
    expect (status == some 0) "delivery/serve/process-drained"
  finally
    if let some fd := ← peer.get then
      close fd
    reapOrKill server 0
    IO.FS.removeDirAll dir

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

/-- A failed send causes logical disconnect; failure of the resulting save
must settle before stale client input, leaving persistence eligible to retry. -/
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
    close peer
    -- the round reads the program's output, then the connection's resize, which its framer
    -- releases: stale once the output's send has lost the connection
    let some c := rt.conn? fd | throw (IO.userError "delivery/feedback: no connection")
    let (framer, stale) :=
      Session.framer.release (Session.framer.take c.framer (Wire.encode (.resize 31 6))) fd.toNat
    let rt ← pump (rt.setConn { c with framer }) (.ptyOut [0x41] :: stale)
    -- the save runs on its own thread, and its failure comes back as the next round's event
    let (rt, failed) ← collectSave rt true
    let rt ← pump rt failed
    let first ← saved.get
    let correctState := fun fields : List (String × String) =>
      fields.contains ("clients", "0") && fields.contains ("outseq", "1")
    expect
        (!rt.exiting && rt.conns.isEmpty && (rt.st.client? fd.toNat).isNone &&
          rt.st.fields.isEmpty &&
          rt.st.vt.colCount == 20 &&
          first.length == 1 &&
          first.all correctState &&
          (match failed with
          | [.checkpointFailed] => true
          | _ => false))
        "delivery/feedback/disconnect-and-save-failure-settle"
    let rt ← pump rt [.tick Session.ckptIntervalMs]
    let (rt, _) ← collectSave rt true
    let retry ← saved.get
    expect (!rt.exiting && retry.length == 2 && retry.all correctState)
        "delivery/feedback/retry-at-later-cadence"

/-- A write that fails for a reason other than its peer leaving loses that client, as a peer that
left does, and nothing more (`Driver.Responds`): a client attaches over a descriptor every write
refuses, a listener, and the driver hears its repaint fail as a disconnect instead of an error
raised out of the daemon's loop. The other client keeps its connection, and the listener refuses
connections afterwards: the failed write, and no other path, retired it. -/
def unwritable (dir : String) : IO Unit :=
  withPair dir "unwritable" (Vt.Vt.init 20 5) fun rt _peer fd => do
    let path := s!"{dir}/unwritable-client.sock"
    let bad ← unixListen path
    let id := bad.toNat
    let rt ← rt.admit { fd := bad }
    let rt ← pump rt [.connected id]
    let rt ← deliver rt bad (Wire.encode (.attach .readOnly 0 0))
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

/-- A session of two connections over socket pairs, beside a program that runs as the leader of a
session of its own: a control connection, `fd`, whose peer is `peer`, and one that waits for the
session's end (`.wait`), whose peer is `watch`, as `linger wait` does. `stop` ends the program and
waits until it has ended, unreaped, so that the next round finds its end, as the daemon's round
finds its program's, and raises the session's ending: with no signal pipe every round asks after
it, and with the terminal closed its end reads no last output. When the ending places the final
screen, once it stopped the program and before it notifies the waiter and records how the session
ended, `atEnd` takes what each peer has received by then, and nothing when a peer's connection was
cut, which its peer reads as reset; `onSave` hears each save of the final screen the ending asks,
with whether it is flushed, in order. The cleanup closes the daemon's ends the runtime's record of
its open transports still holds, as `withPair`'s does. -/
private def withProgram (dir tag : String)
    (f :
      Rt Session.impl →
        UInt32 → UInt32 → UInt32 → IO.Ref (Option (Received × Received)) → IO Unit → IO Unit)
    (onSave : Bool → IO Unit := fun _ => pure ()) : IO Unit := do
  let child ← startKept "sleep" #["300"] true
  try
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
        let atEnd ← IO.mkRef (none : Option (Received × Received))
        let st := (Session.step (.boot (Vt.Vt.init 20 5) [] []) (.connected fd.toNat)).1
        let st := (Session.step st (.connected waiter.toNat)).1
        let rt : Rt Session.impl :=
          { st, listenFd := listener, ptyFd := idle, childPid := child.pid, ptyOpen := false,
            conns := [{ fd }, { fd := waiter }], owned, saveCkpt := fun _ _ => pure (),
            dropCkpt := pure (),
            -- the save the ending waits for before it tells, which flushes nothing; the flushed
            -- one that follows what it told takes nothing
            saveFinal := fun flush _ => do
              onSave flush
              unless flush do
                try
                  atEnd.set (some (← receive peer {}, ← receive watch {}))
                catch _ =>
                  pure () }
        let rt ← deliver rt waiter (Wire.encode .wait)
        let stop : IO Unit := do
          discard <| Os.Shell.signalChild child.pid 9
          discard <|
              await "the session's program to end" do
                return (← peekNohang child.pid) != .running
        f rt peer fd watch atEnd stop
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
  finally
    retireKept child

/-- The session's ending answers the fences a connection's framer holds: three `info`s in one
read, to a session whose program has ended, are each answered, though a round releases one
request, and before the ending notifies the waiter and records how the session ended. -/
def endingHeld (dir : String) : IO Unit :=
  withProgram dir "ending-held" fun rt peer _ watch atEnd stop => do
    stop
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .info, .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound rt (limitMs := some 100)
    let rt ← pump rt events
    let saved ← atEnd.get
    let (heard, told) := saved.getD ({}, {})
    let told' ← receive watch told
    IO.println s!"delivery/ending-held: {heard.dones} of 3 fences answered before the ending"
    expect (rt.exiting && rt.final.isSome && saved.isSome && told'.endings.length == 1)
        "delivery/ending-held/ended"
    expect (heard.dones == 3 && told.endings.isEmpty) "delivery/ending-held/every-fence-first"

/-- The session's ending saves its final screen as the session's process says each fence's save
is (`flushes_follow`): its round asks the one its telling waits for, which flushes nothing, before
it notifies the waiter, and no other, though this daemon, which started no writer, makes each call
itself; the flushed one, which giving the name up waits for, is asked as the release begins
(`Rt.askDue`), once, however often the release asks what is due. -/
def endingSaves (dir : String) : IO Unit := do
  let flags ← IO.mkRef ([] : List Bool)
  withProgram dir "ending-saves"
      (fun rt _ _ watch atEnd stop => do
        stop
        let (rt, events) ← pollRound rt (limitMs := some 100)
        let rt ← pump rt events
        let saved ← atEnd.get
        let told := (saved.map (·.2)).getD {}
        let told' ← receive watch told
        -- the saves the ending's round asked, the waiter told
        let round ← flags.get
        let rt ← collectFinal (← rt.askDue) (block := true)
        let rt ← collectFinal (← rt.askDue) (block := true)
        expect
            (rt.exiting && saved.isSome && told.endings.isEmpty && told'.endings.length == 1 &&
              round == [false] &&
              (← flags.get) == [false, true])
            "delivery/ending-saves/placed-then-flushed")
      (onSave := fun flush => flags.modify (· ++ [flush]))

/-- The session's ending reads a connection's socket once more for the fences it holds: two
`info`s in one read, a round that answers the first, a third that the socket holds while the
framer holds the second, so that no round reads it, and the program's end: the round that finds
the end answers the second, reads the third and answers it too, before the ending notifies the
waiter and records how the session ended. -/
def endingSocket (dir : String) : IO Unit :=
  withProgram dir "ending-socket" fun rt peer _ watch atEnd stop => do
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound rt (limitMs := some 100)
    let rt ← pump rt events
    writeAll peer (ByteArray.mk (Wire.encode .info).toArray)
    stop
    let (rt, events) ← pollRound rt (limitMs := some 100)
    let rt ← pump rt events
    let saved ← atEnd.get
    let (heard, told) := saved.getD ({}, {})
    let told' ← receive watch told
    IO.println s!"delivery/ending-socket: {heard.dones} of 3 fences answered before the ending"
    expect
        (rt.exiting && rt.final.isSome && saved.isSome && heard.dones == 3 &&
          told.endings.isEmpty &&
          told'.endings.length == 1)
        "delivery/ending-socket/every-fence-first"

/-- The session's ending answers no fence behind a message it did not step: an `info`, input and
an `info` in one read, to a session whose program has ended, get the first answered, and the
input, which no program reads, never reaches the terminal, so that the second, which would say it
did, goes unanswered. -/
def endingInput (dir : String) : IO Unit :=
  withProgram dir "ending-input" fun rt peer _ _ atEnd stop => do
    stop
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .input [0x78], .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound rt (limitMs := some 100)
    let rt ← pump rt events
    let heard ← receive peer ((← atEnd.get).elim {} (·.1))
    IO.println s!"delivery/ending-input: {heard.dones} of 2 fences answered"
    expect (rt.exiting && heard.dones == 1 && Session.queue.owed rt.ptyIn == 0)
        "delivery/ending-input/stops-at-input"

/-- The session's ending reads a connection once, whatever it keeps writing: a socket that holds
more `info`s than two reads take, to a session whose program has ended, gives the round that finds
the end its read and the ending's one more, and no further, and the ending comes in that round. -/
def endingBound (dir : String) : IO Unit :=
  withProgram dir "ending-bound" fun rt peer fd _ _ stop => do
    stop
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
    let (rt, events) ← pollRound rt (limitMs := some 100)
    let infos :=
      events.countP fun
        | .msg id .info => id == fd.toNat
        | _ => false
    let ends :=
      events.any fun
        | .childExited _ => true
        | _ => false
    let rt ← pump rt events
    let twoReads := min written (2 * 65536)
    IO.println
        s!"delivery/ending-bound: {written} bytes of fences written, {infos} released in the \
      round that found the end"
    expect (ends && infos * 5 ≤ twoReads + 8 && twoReads ≤ infos * 5 + 10)
        "delivery/ending-bound/one-more-read"
    expect rt.exiting "delivery/ending-bound/ended"

/-- The round that reads the end of its program's terminal asks after the program's end, though
the signal pipe carried nothing: a program that alone held a terminal of its own, a shell that
exits at once, ends, unreaped, as one does whose SIGCHLD an upgrade's exec held, and a descriptor
that never carries a byte, an idle listener, stands in the signal pipe's place, as the pipe such a
SIGCHLD leaves does; the rounds driven by hand then read the terminal's end, and the round that
reads it finds how the program ended (`Session.asksOf`). -/
def terminalClose (dir : String) : IO Unit := do
  let path := s!"{dir}/terminal-close.sock"
  let listener ← unixListen path
  let silent ← unixListen s!"{path}.signals"
  try
    setNonblock listener
    setNonblock silent
    let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "exit 0"]
    try
      discard <|
          await "the program that alone held its terminal to end" do
            return (← peekNohang pid) != .running
      let mut rt : Rt Session.impl :=
        { st := Session.State.boot (Vt.Vt.init 20 5) [] [], listenFd := listener, ptyFd := master,
          childPid := pid, signals := some silent, owned := ← IO.mkRef [],
          saveCkpt := fun _ _ => pure (), dropCkpt := pure () }
      let mut closing : Option (List Event) := none
      let deadline := (← IO.monoMsNow) + hangMs
      while closing.isNone && (← IO.monoMsNow) < deadline do
        let (next, events) ← pollRound rt (limitMs := some 100)
        if rt.ptyOpen && !next.ptyOpen then
          closing := some events
        rt := next
      let ended :=
        (closing.getD []).any fun
          | .childExited _ => true
          | _ => false
      IO.println
          s!"delivery/terminal-close: the round that read the terminal's end \
          {if ended then "found" else "did not ask after"} the program's end"
      expect closing.isSome "delivery/terminal-close/read-the-end"
      expect ended "delivery/terminal-close/asks"
    finally
      discard (reapNohang pid)
      close master
  finally
    close listener
    close silent
    IO.FS.removeFile path
    IO.FS.removeFile s!"{path}.signals"

/-- Run the daemon's loop (`Daemon.run`) over a session of one connection, as `withPair` makes
one, its client's end `peer` and the daemon's `fd`, beside a program that runs as the leader of a
session of its own and whose terminal is a listener of its own at `path`'s `.term`, which no write
reaches and no read reads, and which `run` closes as it closes a terminal. `prepare` gives the
runtime the loop starts from, and `judge` sees the runtime the loop's cleanup read, whether the
loop raised, and the client's end, once the loop has ended; the cleanup then closes what of the
session's connections the runtime's record still holds, none once the loop has ended. -/
private def withRun (dir tag : String)
    (prepare : Rt Session.impl → String → UInt32 → UInt32 → IO (Rt Session.impl))
    (judge : Rt Session.impl → Bool → String → UInt32 → UInt32 → IO Unit) : IO Unit := do
  let child ← startKept "sleep" #["300"] true
  try
    let path := s!"{dir}/{tag}.sock"
    let listener ← unixListen path
    let term ← unixListen s!"{path}.term"
    let ran ← IO.mkRef false
    try
      let peer ← connectedOr "the delivery socket pair's peer" (← unixConnect path)
      let accepted ← accept listener
      if accepted < 0 then
        throw (IO.userError "delivery socket pair was not accepted")
      let fd := accepted.toUInt64.toUInt32
      let owned ← IO.mkRef [fd]
      try
        setNonblock listener
        setNonblock peer
        setNonblock fd
        let st := (Session.step (.boot (Vt.Vt.init 20 5) [] []) (.connected fd.toNat)).1
        let rt : Rt Session.impl :=
          { st, listenFd := listener, ptyFd := term, childPid := child.pid, ptyOpen := false,
            conns := [{ fd }], owned, saveCkpt := fun _ _ => pure (), dropCkpt := pure () }
        let latest ← IO.mkRef (← prepare rt path peer fd)
        ran.set true
        let raised ←
          try
            Linger.Session.Shell.Daemon.run tag false latest
            pure false
          catch _ =>
            pure true
        judge (← latest.get) raised path peer fd
      finally
        close peer
        for own in ← owned.modifyGet fun fds => (fds, []) do
          close own
    finally
      unless ← ran.get do
        close term
      close listener
      IO.FS.removeFile path
      IO.FS.removeFile s!"{path}.term"
  finally
    -- the loop's cleanup reaps the program it stopped
    retireKept child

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

/-- A round that fails goes on with what it did, and the loop naps after it and tells it
(`Rt.afterRound`); a loop that an error it has no answer for ends saves the session to resume
(`Daemon.run`). A client writes bytes its framer cannot read, and its connection closes; the
program, which ended before the round, ends the session in the same round, after the client, and
the session's process waits at the tell fence for the program's final screen (`late_disk_told`),
whose write, off the loop as every write is, opens lock files until one takes the closed
connection's number; and the round's write to the program then fails, its terminal refusing it.
The fence holds the round until that write is over, so the lock file takes the number before the
round fails. The round fails, and the loop, which does not raise, ends with the session, the input
it did not write still queued, and closes each connection once: the lock file's descriptor stays
open. That takes another attempt, at most 8, when a descriptor another check opened meanwhile took
the number. A round that admits a client and then fails to read the program's terminal, which a
client waits on, keeps the client it admitted: every round fails to read the terminal, and the
client's question is answered all the same, and its kill ends the session. A loop whose start
fails, its terminal no descriptor, ends before its session asked for its end record: its cleanup
saves a last checkpoint, writes no end record and closes the client's connection. -/
def failedRound (dir : String) : IO Unit := do
  let typed := "typed".toUTF8
  let mut verdict := none
  for attempt in [:8] do
    let landed ← IO.mkRef (none : Option (UInt32 × String))
    let spares ← IO.mkRef ([] : List UInt32)
    let judged ← IO.mkRef (none : Option (Bool × Bool))
    let tag := s!"failed-closed-{attempt}"
    withRun dir tag
        (fun rt _ peer fd => do
          -- a frame longer than any message, which the framer cannot read
          writeAll peer
              (ByteArray.mk
                ((0 : UInt8) :: Wire.writeU32 (UInt32.ofNat (Wire.maxPayload + 1))).toArray)
          -- the program ends before the loop's first round, which hears its end after the frame
          discard <| signalChild rt.childPid 9
          unless ← waitFor hangMs (return (← peekNohang rt.childPid) != .running) do
            throw (IO.userError "delivery/failed-round: the program did not end")
          let ptyIn := (Session.queue.offer ptyInCap Session.queue.empty typed).1
          -- the save the tell fence waits for, which flushes nothing
          return { rt with
              ptyIn,
              saveFinal := fun flush _ =>
                unless flush do
                  takeNumber dir tag fd landed spares })
        (fun after raised _ peer fd => do
          let some (lock, path) ← landed.get | return
          let got ← receive peer {}
          let held ←
            try
              namesHeld lock path
            catch _ =>
              pure false
          -- the round that ended the session failed, and no round after it
          let failed := after.streak.any (·.count == 1)
          let kept := Session.queue.owed after.ptyIn == typed.size
          judged.set (some (!raised && failed && kept && (after.conn? fd).isNone && got.eof, held))
          if held then
            close lock)
    for spare in ← spares.get do
      close spare
    if let some judged← judged.get then
      verdict := some judged
      break
  let some (reached, held) := verdict
    | throw (IO.userError "delivery/failed-round: no lock file took the closed connection's number")
  expect reached "delivery/failed-round/closed-reached"
  expect held "delivery/failed-round/closed-once"
  let late ← IO.mkRef (none : Option UInt32)
  let waiter ← IO.mkRef (none : Option UInt32)
  try
    withRun dir "failed-admitted"
        (fun rt path _ _ => do
          let w ← connectedOr "the failed round's waiter" (← unixConnect s!"{path}.term")
          let c ← connectedOr "the failed round's late client" (← unixConnect path)
          waiter.set (some w)
          late.set (some c)
          setNonblock c
          -- a question, which the session answers, then a kill, which ends it
          writeAll c (ByteArray.mk ([Wire.Msg.info, .kill].flatMap Wire.encode).toArray)
          return { rt with ptyOpen := true })
        (fun after raised _ _ _ => do
          let some c ← late.get | return
          let taken ← accept after.listenFd
          if taken ≥ 0 then
            close taken.toUInt64.toUInt32
          -- the rounds still failed as the loop ended, and the first took the late client
          expect (!raised && after.streak.isSome && after.conns.isEmpty && taken < 0)
              "delivery/failed-round/admitted-reached"
          -- a connection the daemon closed with the client's question unread resets
          let got ←
            try
              receive c {}
            catch _ =>
              pure {}
          expect (got.answered > 0 && got.dones == 1 && got.eof)
              "delivery/failed-round/admitted-served")
  finally
    if let some c← late.get then
      close c
    if let some w← waiter.get then
      close w
  let saved ← IO.mkRef false
  let records ← IO.mkRef ([] : List Linger.Session.Record)
  let term ← IO.mkRef (none : Option UInt32)
  try
    withRun dir "failed-start"
        (fun rt _ _ _ => do
          term.set (some rt.ptyFd)
          -- no descriptor, which the loop's start fails to make nonblocking
          return { rt with
              ptyFd := 0xFFFFFFFF, saveCkpt := fun _ _ => saved.set true,
              saveRecord := fun record => records.modify (· ++ [record]) })
        (fun _ raised _ peer _ => do
          let got ← receive peer {}
          expect (raised && got.eof) "delivery/failed-round/start-reached"
          expect ((← saved.get) && (← records.get).isEmpty) "delivery/failed-round/start-saved")
  finally
    if let some t← term.get then
      close t

/-- The probe of `signal-after`, in a process of its own, since a process makes its signal pipe
once (`Os.Shell.signalPipe`): a daemon's loop that has ended, then a signal. It makes its signal
pipe, lets a program of its own end, unreaped, and runs the loop (`Daemon.run`) over a session
whose program has ended and which has no connection, so that the loop ends at once and its cleanup
runs; then lock files under `dir` take the lowest free numbers, as descriptors the process opens
next would, up to the number of the pipe's write end, and it sends itself SIGTERM, whose handler
writes the signal's number to the pipe. Its status: 0 when the pipe carried the number and no lock
file changed, 3 when a lock file took a byte, 4 when neither heard the signal within the hang
bound. -/
def signalProbe (dir : String) : IO UInt32 := do
  let (sigRead, sigWrite) ← signalPipe
  let child ← startKept "true" #[] true
  close child.output
  close child.errors
  unless ← waitFor hangMs (return (← peekNohang child.pid) != .running) do
    return 4
  let path := s!"{dir}/signal.sock"
  let listener ← unixListen path
  let term ← unixListen s!"{path}.term"
  let rt : Rt Session.impl :=
    { st := Session.State.boot (Vt.Vt.init 20 5) [] [], listenFd := listener, ptyFd := term,
      childPid := child.pid, ptyOpen := false, ending := some (.exited 0), exiting := true,
      owned := ← IO.mkRef [], signals := some sigRead, signalWrite := some sigWrite,
      saveCkpt := fun _ _ => pure (), dropCkpt := pure () }
  Linger.Session.Shell.Daemon.run "signal" false (← IO.mkRef rt)
  close listener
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

/-- The checks of the delivery suite that wait out a grace, a slow reader or an ending, which run
beside the rest (`together`): each runs its own daemon at a socket of its own. -/
private def waiting : List String :=
  ["close-grace", "shutdown-grace", "slow-reader", "ending-bound", "serve"]

/-- The delivery suite, or only the check named `only`. -/
def run (only : Option String := none) : IO UInt32 := do
  let checks : List (String × (String → IO Unit)) :=
    [("colours", fun dir => largeReplay dir false), ("marks", fun dir => largeReplay dir true),
      ("exit", exitTail), ("snapshot", snapshotOrder), ("pending-wrap", pendingWrap),
      ("repeat", repeatedAttach), ("duplicate", duplicateEffect), ("prefix", prefixOrder),
      ("title", titleChunks), ("live-bound", liveBound), ("stall", stallFlood),
      ("info-flood", infoFlood), ("close-grace", fun dir => closeGrace dir false),
      ("shutdown-grace", fun dir => closeGrace dir true), ("slow-reader", slowReader),
      ("closing-bound", closingBound), ("close-order", closeOrder), ("large-batch", largeBatch),
      ("failure-feedback", failureFeedback), ("unwritable", unwritable),
      ("ending-held", endingHeld), ("ending-saves", endingSaves), ("ending-socket", endingSocket),
      ("ending-input", endingInput), ("ending-bound", endingBound),
      ("terminal-close", terminalClose), ("failed-round", failedRound),
      ("signal-after", signalAfter), ("serve", serveTail)]
  if let some name := only then
    if !(checks.any (·.1 == name)) then
      throw (IO.userError s!"unknown delivery check '{name}'")
  -- `Env.make` puts the state directory under `socketRoot`, so Unix socket paths depend
  -- on neither the checkout's length nor `TMPDIR`.
  Env.suite "delivery" fun e => do
      let chosen := checks.filter fun (name, _) => only.isNone || only == some name
      let (waits, rest) := chosen.partition fun (name, _) => waiting.contains name
      together
          (waits.map (·.2 e.dir) ++
            [do
              for (_, check) in rest do
                check e.dir])

end Linger.Session.Suites.Delivery
