module

import Verify.Harness
public import Linger.Session.WorldCode.Daemon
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
open Linger.Session.Buf (owedLen)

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
        | .infoReply _ =>
          pure ()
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
    match ← flushConn c with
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
daemon's, `fd`. `f` gives back the runtime as it leaves it, and the cleanup closes the daemon's end
only if that runtime still holds it, and the client's end unless `f` closed it itself
(`closesPeer`): the checks run beside each other (`together`), and a descriptor closed twice may
close another check's, which the kernel gave the freed number meanwhile. A check that throws leaves
the daemon's end open rather than risk that. -/
private def withPair (dir tag : String) (vt : Terminal.Vt.Vt)
    (f : Rt Session.impl → UInt32 → UInt32 → IO (Rt Session.impl)) (closesPeer : Bool := false) :
    IO Unit := do
  let path := s!"{dir}/{tag}.sock"
  let listener ← unixListen path
  let idle ← unixListen s!"{path}.idle"
  try
    let connected ← unixConnect path
    let accepted ← accept listener
    if connected < 0 || accepted < 0 then
      throw (IO.userError "delivery socket pair was not accepted")
    let peer := connected.toUInt64.toUInt32
    let fd := accepted.toUInt64.toUInt32
    let held ← IO.mkRef false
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
          conns := [{ fd }], saveCkpt := fun _ => pure (), dropCkpt := pure () }
      let rt ← f rt peer fd
      held.set (rt.conn? fd).isSome
    finally
      unless closesPeer do
        close peer
      if ← held.get then
        close fd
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
      expect (!got.eof && !got.decoder.errored && got.bounded) s!"delivery/{label}/live-framing"
      return rt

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
    expect ((rt.conn? fd).any (fun c => owedLen c.out > 0)) "delivery/exit/actually-stalled"
    rt ← pump rt [.childExited (.signaled 9)]
    let (after, got) ← collect rt peer expected.size true
    IO.println s!"delivery/exit: received {got.bytes.size} / {expected.size} output bytes"
    expect (got.bytes == expected) "delivery/exit/exact-tail"
    expect (got.endings == [(expected.size, .signaled 9)] && got.exits == [(expected.size, 137)])
        "delivery/exit/ending-follows-tail"
    expect (got.eof && !got.decoder.errored && got.decoder.buf.isEmpty) "delivery/exit/clean-eof"
    return after

/-- An attach and a resize in one read: the framer releases the attach in one round and the
resize in the next, so the peer is painted the screen the attach found, and the session then
takes the resize. -/
def snapshotOrder (dir : String) : IO Unit := do
  let vt := (Terminal.Vt.Vt.init 20 5).feed "snapshot".toUTF8.toList
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "snapshot" vt fun rt peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .writable 20 5) ++ Wire.encode (.resize 21 6))
      let (after, got) ← collect rt peer expected.size
      expect (got.bytes == expected && rt.st.vt.colCount == 21 && rt.st.vt.rowCount == 6)
          "delivery/snapshot/attach-event-point"
      return after

/-- A correct-looking repaint must leave the next glyph on the same row as
uninterrupted output. Drive the captured replay and following bytes through
real sockets, covering each cursor slot and a marked wide margin cell. -/
def pendingWrap (dir : String) : IO Unit := do
  for (glyph, text) in [("narrow", "abcd"), ("wide", "ab漢\u0301")] do
    for (slot, before, after) in
      [("active", "", "X"), ("saved", "\x1b7\r", "\x1b8X"),
        ("stash", "\x1b[?1049h", "\x1b[?1049lX")] do
      let vt := (Vt.Vt.init 4 2).feed (text ++ before).toUTF8.toList
      let live := after.toUTF8
      let expected := ByteArray.mk (Render.synced vt).toArray ++ live
      withPair dir s!"pending-{slot}-{glyph}" vt fun rt peer fd => do
          let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
          let rt ← pump rt [.ptyOut live.toList]
          let (rt, got) ← collect rt peer expected.size
          let received := (Vt.Vt.init 4 2).feed got.bytes.toList
          let continued := vt.feed live.toList
          expect
              (got.bytes == expected && !got.eof && !got.decoder.errored && got.bounded &&
                Render.screenText received == Render.screenText continued &&
                Render.screenText continued == (text ++ "\nX\n").toUTF8.toList)
              s!"delivery/pending/{slot}-{glyph}"
          return rt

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
      return rt

/-- Even an invalid effect sequence is confined to its peer, rather than
throwing out of the serving loop. Ordinary repeated attach never emits it. -/
def duplicateEffect (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  withPair dir "duplicate-effect" vt fun rt _peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      -- an effect that throws may have closed the connection already: the cleanup then leaves it
      -- open rather than close it twice
      let (cleaned, rt) ←
        try
          let (rt, feedback) ← runEffect rt (.replay fd.toNat (Replay.start vt))
          let closed :=
            match feedback with
            | [.closed id] => id == fd.toNat
            | _ => false
          pure ((rt.conn? fd).isNone && closed, rt)
        catch _ =>
          pure (false, { rt with conns := [] })
      expect cleaned "delivery/repeat/invalid-effect-closes-peer"
      return rt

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
      let (after, got) ← collect rt peer expected.size
      expect (got.bytes == expected && !got.eof && !got.decoder.errored)
          "delivery/prefix/queued-reply-replay-live"
      return after

/-- Long accepted titles cross the scalar slice boundary at a control, and
contain four-byte Unicode. Replay must retain the renderer's sanitization. -/
def titleChunks (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedTitle
    | throw (IO.userError "delivery title fixture was refused")
  withPair dir "title" vt fun rt peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      let expected := ByteArray.mk (Render.synced vt).toArray
      let (rt, got) ← collect rt peer expected.size
      expect (got.bytes == expected && !got.decoder.errored && got.bounded)
          "delivery/title/exact-sanitized-chunks"
      return rt

/-- Replay is exempt from the live backlog cut, but following live bytes
are not. Check retained debt on every offer, through the eventual real cut. -/
def liveBound (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedScreen false
    | throw (IO.userError "large delivery fixture was refused")
  withPair dir "bound" vt fun rt _peer fd => do
      let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
      rt ← stall rt fd
      let mut bounded := true
      let mut queued := false
      for _ in [:outbufCap / Session.outputChunk + 2] do
        let some c := rt.conn? fd | break
        bounded := bounded && owedLen c.out + owedLen c.after ≤ outbufCap
        queued := queued || owedLen c.after > 0
        let (rt', feedback) ←
          runEffect rt (.send fd.toNat (.output (List.replicate Session.outputChunk 0x42)))
        rt ← pump rt' feedback
      expect (bounded && queued && (rt.conn? fd).isNone) "delivery/bound/live-still-cuts"
      return rt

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
      return rt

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
      return rt

/-- Removing a client from the pure roster must not permit unbounded retired
socket plans. Exercise actual accepts while earlier clients stay stalled. -/
def closingBound (dir : String) : IO Unit := do
  let some vt := Linger.Session.Tests.Delivery.acceptedScreen false
    | throw (IO.userError "large delivery fixture was refused")
  withPair dir "closing-bound" vt fun rt _peer fd => do
      let peers ← IO.mkRef ([] : List UInt32)
      let latest ← IO.mkRef rt
      try
        let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
        rt ← stall rt fd
        let (rt', more) ← runEffect rt (.close fd.toNat)
        rt ← pump rt' more
        let mut peak := rt.conns.length
        for _ in [:Session.maxClients + 2] do
          let peer ← unixConnect s!"{dir}/closing-bound.sock"
          if peer < 0 then
            throw (IO.userError "closing-bound connect failed")
          peers.modify (peer.toUInt64.toUInt32 :: ·)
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
          latest.set rt
        expect (peak ≤ Session.maxClients) "delivery/bound/retired-connections"
        return rt
      finally
        for c in (← latest.get).conns do
          if c.fd != fd then
            close c.fd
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

/-- Run the actual serving loop in a separate process with a private state dir.
The checkpoint hook signals child exit when it deletes the ended session's checkpoint, which the
attached reader saw end, before normal transport cleanup. -/
def serveProbe (dir : String) : IO UInt32 := do
  let bin ← IO.appPath
  let saveEnded := fun (st : Session.State) => do
    if ((Session.infoFields st).lookup "exit").isSome then
      IO.FS.writeFile s!"{dir}/saved" ""
  serve Session.impl "tail" "tail" dir [bin.toString, "--delivery-child", s!"{dir}/go"] saveEnded
      (IO.FS.writeFile s!"{dir}/exited" "")
      (fun _ => pure (.ok (some (Terminal.Vt.Vt.init 20 5, dir, []))))
      { load := pure none, save := fun _ => pure (), restore := fun _ => pure (),
        loadFinal := pure none, saveFinal := fun _ => pure (), restoreFinal := fun _ => pure () }
      "delivery-probe"
  return 0

private def serveTail (dir : String) : IO Unit := do
  let dir := s!"{dir}/serve"
  IO.FS.createDirAll dir
  let bin ← IO.appPath
  let server ←
    IO.Process.spawn
        { cmd := bin.toString, args := #["--delivery-server", dir]
          env := #[("LINGER_DIR", some dir)]
          stdin := .null, stdout := .null, stderr := .inherit }
  let peer ← IO.mkRef (none : Option UInt32)
  try
    if !(← awaitPath s!"{dir}/tail.sock") then
      throw (IO.userError "delivery server did not create its socket")
    let fd ← unixConnect s!"{dir}/tail.sock"
    if fd < 0 then
      throw (IO.userError "delivery server connect failed")
    let fd := fd.toUInt64.toUInt32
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
            conns := [{ fd, replay := some (Replay.start st.vt) }]
            saveCkpt := fun s => saved.modify (· ++ [s.fields]) }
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
        return rt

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
    return rt

/-- A failed send causes logical disconnect; failure of the resulting save
must settle before stale client input, leaving persistence eligible to retry. -/
def failureFeedback (dir : String) : IO Unit :=
  withPair dir "failure-feedback" (Vt.Vt.init 20 5) (closesPeer := true) fun rt peer fd => do
    let st := (Tests.Reads.run rt.st [.bytes fd.toNat (Wire.encode (.attach .writable 20 5))]).1
    let saved ← IO.mkRef ([] : List (List (String × String)))
    let rt : Rt Session.impl :=
      { rt with
        st,
        saveCkpt := fun st => do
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
    return rt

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
    let rt := { rt with conns := rt.conns ++ [{ fd := bad }] }
    let rt ← pump rt [.connected id]
    let rt ← deliver rt bad (Wire.encode (.attach .readOnly 0 0))
    let probe ← unixConnect path
    let retired := probe < 0
    unless retired do
      close probe.toUInt64.toUInt32
      close bad
    expect
        (!rt.exiting && retired && (rt.conn? bad).isNone && (rt.st.client? id).isNone &&
          (rt.conn? fd).isSome &&
          (rt.st.client? fd.toNat).isSome)
        "delivery/unwritable/client-lost"
    IO.FS.removeFile path
    return rt

/-- A session of two connections over socket pairs, beside a program that runs as the leader of a
session of its own: a control connection, `fd`, whose peer is `peer`, and one that waits for the
session's end (`.wait`), whose peer is `watch`, as `linger wait` does. `stop` ends the program and
waits until it has ended, unreaped, so that the next round finds its end, as the daemon's round
finds its program's, and raises the session's ending: with no signal pipe every round asks after
it, and with the terminal closed its end reads no last output. When the ending saves the final
screen, once it stopped the program and before it notifies the waiter and records how the session
ended, `atEnd` takes what each peer has received by then, and nothing when a peer's connection was
cut, which its peer reads as reset. `f` gives back the runtime as it leaves it, and the cleanup
closes the daemon's ends only if that runtime still holds them, as `withPair` does. -/
private def withProgram (dir tag : String)
    (f :
      Rt Session.impl →
        UInt32 →
        UInt32 → UInt32 → IO.Ref (Option (Received × Received)) → IO Unit → IO (Rt Session.impl)) :
    IO Unit := do
  let child ←
    IO.Process.spawn
        { cmd := "sleep", args := #["300"], setsid := true, stdin := .null, stdout := .null,
          stderr := .null }
  try
    let path := s!"{dir}/{tag}.sock"
    let listener ← unixListen path
    let idle ← unixListen s!"{path}.idle"
    try
      let pair : IO (UInt32 × UInt32) := do
        let connected ← unixConnect path
        let accepted ← accept listener
        if connected < 0 || accepted < 0 then
          throw (IO.userError "delivery socket pair was not accepted")
        let peer := connected.toUInt64.toUInt32
        let fd := accepted.toUInt64.toUInt32
        setNonblock peer
        setNonblock fd
        return (peer, fd)
      let (peer, fd) ← pair
      let (watch, waiter) ← pair
      let held ← IO.mkRef ([] : List UInt32)
      try
        setNonblock listener
        setNonblock idle
        let atEnd ← IO.mkRef (none : Option (Received × Received))
        let st := (Session.step (.boot (Vt.Vt.init 20 5) [] []) (.connected fd.toNat)).1
        let st := (Session.step st (.connected waiter.toNat)).1
        let rt : Rt Session.impl :=
          { st, listenFd := listener, ptyFd := idle, childPid := child.pid, ptyOpen := false,
            conns := [{ fd }, { fd := waiter }], saveCkpt := fun _ => pure (), dropCkpt := pure (),
            saveFinal := fun _ => do
              try
                atEnd.set (some (← receive peer {}, ← receive watch {}))
              catch _ =>
                pure () }
        let rt ← deliver rt waiter (Wire.encode .wait)
        let stop : IO Unit := do
          kill child.pid 9
          discard <|
              await "the session's program to end" do
                return (← peekNohang child.pid) != .running
        let rt ← f rt peer fd watch atEnd stop
        held.set ([fd, waiter].filter fun own => (rt.conn? own).isSome)
      finally
        close peer
        close watch
        for own in ← held.get do
          close own
    finally
      close listener
      close idle
      IO.FS.removeFile path
      IO.FS.removeFile s!"{path}.idle"
  finally
    if (← peekNohang child.pid) == .running then
      kill child.pid 9
    discard child.wait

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
    return rt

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
    return rt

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
    return rt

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
    return rt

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
      ("title", titleChunks), ("live-bound", liveBound),
      ("close-grace", fun dir => closeGrace dir false),
      ("shutdown-grace", fun dir => closeGrace dir true), ("slow-reader", slowReader),
      ("closing-bound", closingBound), ("close-order", closeOrder), ("large-batch", largeBatch),
      ("failure-feedback", failureFeedback), ("unwritable", unwritable),
      ("ending-held", endingHeld), ("ending-socket", endingSocket), ("ending-input", endingInput),
      ("ending-bound", endingBound), ("serve", serveTail)]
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
