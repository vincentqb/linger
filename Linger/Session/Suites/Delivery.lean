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

namespace Linger.Session.Suites.Delivery

open Verify.Harness
open Os.Shell
open Terminal
open Linger.Session.Shell.Daemon
open Linger.Session.Suites.Worker

structure Received where
  decoder : Wire.Decoder := {}
  bytes : ByteArray := .empty
  endings : List (Nat × Outcome) := []
  errors : List (List UInt8) := []
  bounded : Bool := true
  eof : Bool := false
  dones : Nat := 0
  missed : List (Nat × Nat × Nat) := []
  sizes : List (Nat × UInt32 × UInt32) := []
  answered : Nat := 0
  saving : List (Nat × Bool) := []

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
        | .saving failed =>
          r := { r with saving := r.saving ++ [(r.bytes.size, failed)] }
        | _ =>
          r := { r with bounded := false }
  return r

private def taken (fd : UInt32) (got : Received) : IO Received := do
  try
    receive fd got
  catch _ =>
    pure { got with eof := true }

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

private def loopEvents (rt : Rt Session.impl) (limitMs : Nat) : IO (Rt Session.impl × List Event) :=
  do
  let (rt, heard) ← pollRound rt (some limitMs)
  let now ← monotonicMs
  if heard.isEmpty && (Session.impl.wake rt.st).all (now < ·) then
    return (← settle rt, [])
  else
    let events := heard ++ [.tick now]
    return (← turn rt events, events)

private def loopRound (rt : Rt Session.impl) (limitMs : Nat) : IO (Rt Session.impl) :=
  return (← loopEvents rt limitMs).1

private def restRoundMs : Nat := 100

private def readsOn (rt : Rt Session.impl) (peer : UInt32) (got : Received) (what : String)
    (enough : Received → IO Bool) : IO (Rt Session.impl × Received) := do
  let mut rt := rt
  let mut got := got
  let mut over := false
  let deadline := (← IO.monoMsNow) + hangMs
  while !over && (← IO.monoMsNow) < deadline do
    got ← taken peer got
    over := (← enough got) || got.eof
    unless over do
      rt ← loopRound rt restRoundMs
  unless over do
    hung what
  return (rt, got)

private def showsScreen (vt : Vt.Vt) : IO (Received → IO Bool) := do
  let screen := Render.screenText vt
  let client ← IO.mkRef (Vt.Vt.init 80 24, 0)
  return fun got => do
    client.modify fun (v, fed) =>
        (v.feed (got.bytes.extract fed got.bytes.size).toList, got.bytes.size)
    return Render.screenText (← client.get).1 == screen

private def owes (rt : Rt Session.impl) (fd : UInt32) : Nat :=
  (rt.conn? fd).elim 0 fun c => Session.Outbox.owed Session.outbox c.box

private def redraws (rt : Rt Session.impl) (fd : UInt32) : Bool :=
  (rt.conn? fd).any fun c => (Session.outbox.held c.box).any (·.restarts)

private def serves (rt : Rt Session.impl) (fd : UInt32) (got : Received) : Bool :=
  (rt.conn? fd).any (!·.closing) && !got.eof && got.endings.isEmpty && got.errors.isEmpty &&
    !got.decoder.errored &&
    got.bounded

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
      expect
          (!got.eof && !got.decoder.errored && got.bounded &&
            got.sizes == [(0, UInt32.ofNat vt.colCount, UInt32.ofNat vt.rowCount)] &&
            got.saving == [(repaint.size, false)])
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

def snapshotOrder (dir : String) : IO Unit := do
  let vt := (Terminal.Vt.Vt.init 20 5).feed "snapshot".toUTF8.toList
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "snapshot" vt fun rt peer fd => do
      let rt ← deliver rt fd (Wire.encode (.attach .writable 20 5) ++ Wire.encode (.resize 21 6))
      let (_, got) ← collect rt peer expected.size
      expect (got.bytes == expected && rt.st.vt.colCount == 21 && rt.st.vt.rowCount == 6)
          "delivery/snapshot/attach-event-point"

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
                got.saving == [(repaint.size, false)] &&
                Render.screenText received == Render.screenText continued &&
                Render.screenText continued == (text ++ "\nX\n").toUTF8.toList)
              s!"delivery/pending/{slot}-{glyph}"

private def repeatedAttach (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "repeat" vt fun rt peer fd => do
      let request := Wire.encode (.attach .writable 20 5)
      let rt ← deliver rt fd (request ++ request)
      let rt ← stall rt fd
      let got ← receive peer {}
      expect
          (got.bytes == expected && got.errors == ["already attached".toUTF8.toList] &&
            (rt.conn? fd).isSome)
          "delivery/repeat/one-replay-per-connection"

def duplicateEffect (dir : String) : IO Unit := do
  let vt := Terminal.Vt.Vt.init 20 5
  let expected := ByteArray.mk (Render.synced vt).toArray
  withPair dir "duplicate-effect" vt fun rt peer fd => do
      let rt ← turn (← deliver rt fd (Wire.encode (.attach .readOnly 0 0))) []
      let (rt, feedback) ← runEffect rt (.replay fd.toNat (Replay.start vt))
      let (rt, got) ← collect rt peer (2 * expected.size)
      expect
          (feedback.isEmpty && (rt.conn? fd).isSome && got.bytes == expected ++ expected &&
            !got.decoder.errored &&
            got.bounded &&
            got.saving == [(expected.size, false)])
          "delivery/repeat/second-replay-follows"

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
            got.saving == [(expected.size, false)])
          (if kept then "delivery/title/exact-sanitized-chunks"
          else "delivery/title: the title the terminal kept lacks '\\n' or a four-byte character")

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

private def floodLines : Nat := 6 * 1024 * 1024 / 64

private def floodMark : String := "stall-marker"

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

private def stallRounds (rt : Rt Session.impl) (peer fd master : UInt32) (trigger : String) :
    IO Unit := do
  let boot := rt.st.vt
  let mut rt ← deliver rt fd (Wire.encode (.attach .readOnly 0 0))
  let marked (v : Vt.Vt) : Bool :=
    has ((String.fromUTF8? (ByteArray.mk (Render.screenText v).toArray)).getD "") floodMark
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
  expect (!got.missed.isEmpty && got.saving == [((Render.synced boot).length, false)])
      "delivery/stall/told-dropped"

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

private def numbered (n : Nat) : List UInt8 :=
  let lines := Session.outputChunk / 64
  (List.range lines).flatMap fun i =>
    let number := toString (n * lines + i)
    (number.pushn 'x' (62 - number.length) ++ "\r\n").toUTF8.toList

private def attached (rt : Rt Session.impl) (peer fd : UInt32) : IO (Rt Session.impl × Received) :=
  do
  let repaint := Render.synced rt.st.vt
  collect (← deliver rt fd (Wire.encode (.attach .readOnly 0 0))) peer repaint.length

private def printsPast (rt : Rt Session.impl) (fd : UInt32) (most : Nat) :
    IO (Rt Session.impl × Nat) := do
  let mut rt := rt
  let mut printed := 0
  while owes rt fd ≤ most && !redraws rt fd && printed * Session.outputChunk ≤ outbufCap do
    rt ← turn rt [.ptyOut (numbered printed)]
    printed := printed + 1
  return (rt, printed)

private def toldMissed (got : Received) (boot printed : Nat) : Bool :=
  match got.missed with
  | [(since, entered, _)] => since - boot + 64 * entered == printed * Session.outputChunk
  | _ => false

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

def smallDebt (dir : String) : IO Unit :=
  withPair dir "small" (Vt.Vt.init 80 24) fun rt peer fd => do
    let (rt, got) ← attached rt peer fd
    let frame := (Session.wire.encode (.output (numbered 0))).length
    let (behind, printed) ← printsPast rt fd (Session.Outbox.limits.redraw - frame)
    let mut rt := behind
    let owed := owes rt fd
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

private def slowPace : Nat := 512

private def slowChunks : Nat := 8 * Session.Outbox.limits.redraw / Session.outputChunk

def slowClient (dir : String) : IO Unit :=
  inTime fun play tell =>
    withPair dir s!"slow-client-{play}" (Vt.Vt.init 80 24) fun rt peer fd => do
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

private def stringStart : List UInt8 := "\x1b_Gabc".toUTF8.toList

private def stringEnd : List UInt8 := "\x1b\\".toUTF8.toList

private def stringMark : String := "after-the-string"

private def behindChunks : Nat := 3 * outbufCap / (2 * Session.outputChunk)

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

private def restartWaits (rt : Rt Session.impl) (fd : UInt32) : Bool :=
  (rt.conn? fd).any fun c =>
    c.pending && !c.ready rt.standing && (Session.outbox.held c.box).any (·.restarts)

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

private def restMs : Nat := 600

private def restRounds : Nat := 30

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

private def closeRounds : Nat := 4 * (drainTimeoutMs / 1000)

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
    let measured ← procfs
    expectMeasured measured
        ((rt.conn? fd).isNone && (!measured || rounds ≤ closeRounds) &&
          took + 1000 ≥ drainTimeoutMs)
        s!"delivery/closing-restart/closes-at-deadline ({rounds} rounds in {took} ms)"

private def leaveRounds : Nat := 8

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
    let mut got : Received := {}
    let mut lastAt := ← IO.monoMsNow
    let mut answered := 0
    while !got.eof && got.dones < requests && (← IO.monoMsNow) < lastAt + hangMs do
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

private def tailChunks : Nat := Session.Outbox.limits.redraw / Session.outputChunk

def childProbe (trigger : String) : IO UInt32 := do
  if !(← waitFor outlastMs (System.FilePath.pathExists trigger)) then
    return 2
  let stdout ← IO.getStdout
  for _ in [:tailChunks] do
    stdout.write (ByteArray.mk (Array.replicate Session.outputChunk (0x51 : UInt8)))
  stdout.flush
  return 7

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

private def endsInString (r : Received) : Bool :=
  r.bytes.size ≥ stringStart.length &&
    (r.bytes.extract (r.bytes.size - stringStart.length) r.bytes.size).toList == stringStart

private def restWindowMs : Nat := 3000

private def restCpuMs : Nat := restWindowMs / 10

private def floodOver : String := "flood-over"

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
      let mut cpu : Option Nat := none
      let mut quiet := false
      let mut rested := false
      let restBy := (← IO.monoMsNow) + hangMs
      while !rested && !(← got.get).eof && (← IO.monoMsNow) < restBy do
        got.set (← taken client (← got.get))
        let had := (← got.get).bytes.size
        let before ← processUsage worker.pid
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
        let rt ← finishSaves rt
        expect
            (rt.st.fields.isEmpty && rt.st.vt.colCount == 20 && (← saved.get) == [[]] &&
              (rt.st.client? id).isNone &&
              (rt.conn? fd).any (·.closing))
            s!"delivery/close-order/{variant}"

def largeBatch (dir : String) : IO Unit :=
  withPair dir "large-batch" (Vt.Vt.init 20 5) fun rt _ fd => do
    let some c := rt.conn? fd | throw (IO.userError "delivery/large-batch: no connection")
    let (framer, released) :=
      Session.framer.release (Session.framer.take c.framer (Wire.encode (.resize 30 6))) fd.toNat
    let rt ← pump (rt.setConn { c with framer }) (List.replicate 100000 (.tick 0) ++ released)
    expect
        (!rt.exiting && rt.st.vt.colCount == 30 && rt.st.vt.rowCount == 6 && (rt.conn? fd).isSome)
        "delivery/large-batch/reaches-final-command"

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

private def endedNow (rt : Rt Session.impl) : Rt Session.impl :=
  told rt [.childExited (.signaled 9)]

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

def endingHeld (dir : String) : IO Unit :=
  withWaiter dir "ending-held" fun rt peer _ watch => do
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .info, .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound (endedNow rt) (limitMs := some 100)
    let (rt, heard, told) ← pumpEnding rt events peer watch
    let told' ← receive watch told
    IO.println s!"delivery/ending-held: {heard.dones} of 3 fences answered before the ending"
    expect (rt.exiting && rt.final.isSome && told'.endings.length == 1) "delivery/ending-held/ended"
    expect (heard.dones == 3 && told.endings.isEmpty) "delivery/ending-held/every-fence-first"

def endingSaves (dir : String) : IO Unit := do
  let flags ← IO.mkRef ([] : List Bool)
  withWaiter dir "ending-saves"
      (fun rt _ _ watch => do
        let rt ← oneRound (endedNow rt)
        let told ← receive watch {}
        let round ← flags.get
        let rt ← collectFinal (← rt.askDue) (block := true)
        let rt ← collectFinal (← rt.askDue) (block := true)
        expect (rt.exiting && told.endings.length == 1 && round.isEmpty && (← flags.get) == [true])
            "delivery/ending-saves/told-then-saved")
      (onSave := fun flush => flags.modify (· ++ [flush]))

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

def endingResize (dir : String) : IO Unit :=
  withWaiter dir "ending-resize" fun rt peer _ watch => do
    writeAll peer (ByteArray.mk ([Wire.Msg.info, .resize 30 9, .info].flatMap Wire.encode).toArray)
    let (rt, events) ← pollRound (endedNow rt) (limitMs := some 100)
    let (rt, before, _) ← pumpEnding rt events peer watch
    let heard ← receive peer before
    IO.println s!"delivery/ending-resize: {heard.dones} of 2 fences answered"
    expect (rt.exiting && heard.dones == 1) "delivery/ending-resize/stops-at-resize"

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

def closedOnce (dir : String) : IO Unit := do
  let mut verdict := none
  for attempt in [:8] do
    let landed ← IO.mkRef (none : Option (UInt32 × String))
    let spares ← IO.mkRef ([] : List UInt32)
    let judged ← IO.mkRef (none : Option Bool)
    let tag := s!"closed-once-{attempt}"
    withPair dir tag (Vt.Vt.init 20 5) fun rt peer fd => do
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
      let mut naps : List Nat := []
      let mut failed := true
      let mut capped := false
      let deadline := (← monotonicMs) + hangMs
      let mut failedAt ← monotonicMs
      while !capped && (← monotonicMs) < deadline do
        h ← h.round
        let now ← monotonicMs
        if h.rested then
          naps := naps ++ [now - failedAt]
          capped := h.rounds.streak.any (·.napped == cap)
        else
          failed := failed && h.rounds.failure.isSome
          failedAt := now
        h ← h.after
      h ← h.round
      failed := failed && h.rounds.failure.isSome
      h ← h.after
      let opened ← connectedOr "the failed nap's client" (← unixConnect keysPath)
      line.set (some opened)
      let began ← monotonicMs
      h ← h.round
      let openedMs := (← monotonicMs) - began
      let mut rested := h.rested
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
      let napped := capped && failed && naps.getLast?.any (cap ≤ ·)
      let opens := capped && rested && took == 1
      let types := capped && rested && Session.queue.owed h.input == typed.size
      let soon := rested && openedMs < cap / 2 && typedMs < cap / 2
      tell soon (capped && (!rested || napped && opens && types)) fun _ => do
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

def stalledWorkers (dir : String) : IO Unit := do
  let goes := s!"{dir}/stalled-workers.goes"
  let exe := (← IO.appPath).toString
  let child ← startKept "sleep" #["300"] true
  let (term, program) ← socketPair
  let stallMs := Session.Hold.stallMs
  let heldMs := Session.Hold.heldMs
  let silent := Session.Hold.stallDoublings + 2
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
    let mut pids : List UInt32 := []
    let mut waits : List Nat := []
    let mut rounds : List Nat := []
    let mut fresh := true
    let mut step : Option (Nat × Bool) := none
    for nth in [0:silent] do
      while h.chan.isNone && (← monotonicMs) < deadline do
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
    if let some (pid, chan)← last.get then
      close chan
      discard <| signalChild pid 9
      discard <| waitFor hangMs (return (← reapNohang pid) != .running)
    for fd in [term, program] do
      close fd
    retireKept child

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
    let mut verdicts : List Bool := []
    for answers in [true, false] do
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
    let ended ← waitFor hangMs (return (← peekNohang stand.pid) != .running)
    expect (verdicts.head? == some true) "delivery/heard-first/heard"
    expect (verdicts == [true, false] && ended) "delivery/heard-first/silent"
  finally
    for fd in [term, program, theirs] do
      close fd
    retireKept stand
    retireKept child

def behindWorker : IO Unit := do
  let ahead := Session.Hold.lateAhead / 4
  let child ← startKept "sleep" #["300"] true
  let (term, program) ← socketPair
  let (ours, theirs) ← socketPair
  let told ← IO.mkRef ByteArray.empty
  let took ← IO.mkRef 0
  let behind ← IO.mkRef 0
  let said ← IO.mkRef 0
  let takes ← IO.mkRef false
  let worker : IO Unit := do
    let say (word : Session.Hold.Said) : IO Unit := do
      for chunk in Session.talk.say word do
        writeAll theirs chunk
    let take (items : Nat) : IO Unit := do
      said.modify (· + 1)
      behind.set 0
      took.set (← told.get).size
      say (.round { took := items })
    say (.here "worker")
    let mut naps := 4
    let mut items := 0
    let mut part := ByteArray.empty
    repeat
      if (← poll #[theirs] #[POLLIN] 20)[0]! == 0 then
        if (← takes.get) && items != 0 then
          take items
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
      if naps != 0 && Session.Hold.readAhead ≤ (← behind.get) then
        discard <| nap ((← monotonicMs) + 300) 300
        take items
        items := 0
        naps := naps - 1
        takes.set (naps == 0)
  let since ← IO.mkRef (none : Option Nat)
  let holds ← IO.mkRef ([] : List Nat)
  let sooner ← IO.mkRef false
  let round (h : Holding) : IO Holding := do
    if (← since.get).isNone && !Session.holder.reads h.kept then
      since.set (some (← monotonicMs))
    let h ← h.round
    if let some began := ← since.get then
      if Session.holder.reads h.kept then
        since.set none
        holds.modify (· ++ [(← monotonicMs) - began])
        if (← said.get) < ((← holds.get).filter (· < Session.holder.patience)).length then
          sooner.set true
    return h
  let output := ByteArray.mk ((Array.range 65536).map fun i => UInt8.ofNat (i % 251))
  let print (written : ByteArray) (upTo : Nat) : IO ByteArray := do
    if written.size < upTo then
      if let .wrote n← write program output 0 then
        return written ++ output.extract 0 n
    return written
  try
    let hears ← IO.asTask worker .dedicated
    let (written, napped, on, untold, whole) ←
      try
        for fd in [term, program, ours] do
          setNonblock fd
        let mut h : Holding :=
          { id := "behind", own := "/bin/false", kept := Session.holder.begin "" true .empty,
            ptyFd := term, program := child.pid, handed := #[], chan := some ours }
        let mut written := ByteArray.empty
        let deadline := (← monotonicMs) + hangMs
        let going : IO Bool := return (← monotonicMs) < deadline
        while !(← takes.get) && (← going) do
          written ← print written ((← took.get) + ahead)
          h ← round h
        while
          ((Session.holder.awaits h.kept).isSome || (← poll #[term] #[POLLIN] 0)[0]! != 0) &&
            (← going) do
          h ← round h
        let napped ← holds.swap []
        takes.set false
        said.set 0
        let upTo := written.size + ahead
        while
          (written.size < upTo || !h.out.isEmpty ||
              (← poll #[term, theirs] #[POLLIN, POLLIN] 0).any (· != 0)) &&
            (← going) do
          written ← print written upTo
          h ← round h
        let on ← going
        unless on do
          hung "the holder to read on past a worker that takes nothing"
        let untold := decide ((← behind.get) < 3 * Session.Hold.readAhead)
        takes.set true
        while (← told.get).size < written.size && (← going) do
          h ← h.round
        pure (written, napped, on, untold, (← told.get) == written)
      finally
        close ours
    if let .error err← IO.wait hears then
      IO.println s!"delivery/behind: the worker read no more: {err}"
    let held ← holds.get
    IO.println
        s!"delivery/behind: {written.size} bytes written, and the holder stopped reading for \
          {napped} ms while the worker took it, and for {held} ms once it took nothing"
    expect on "delivery/behind/reads-on"
    expect (!napped.isEmpty && !held.isEmpty && !(← sooner.get)) "delivery/behind/no-sooner"
    expect untold "delivery/behind/untold"
    expect whole "delivery/behind/whole"
  finally
    for fd in [term, program, theirs] do
      close fd
    retireKept child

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

private def waiting : List String :=
  ["close-grace", "shutdown-grace", "slow-reader", "ending-bound", "failed-workers", "failed-nap",
    "stalled-workers", "behind", "serve", "closing-restart", "behind-string", "resized-string",
    "stale", "small", "slow-client"]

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
  Env.suite "delivery" fun e => do
      let chosen := checks.filter fun (name, _) => only.isNone || only == some name
      let (waits, rest) := chosen.partition fun (name, _) => waiting.contains name
      together
          (waits.map (·.2 e) ++
            [do
              for (_, check) in rest do
                check e])

end Linger.Session.Suites.Delivery
