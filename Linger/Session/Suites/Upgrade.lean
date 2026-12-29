module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Build
public import Linger.Session.CoreCode.Machine -- shake: keep
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Wire -- shake: keep
import Linger.Session.WorldCode.Daemon.Loop

public section

namespace Linger.Session.Suites.Upgrade

open Verify.Harness
open Os.Shell

def ticker : String :=
  s!"i=0; while :; do i=$((i+1)); echo \"tick:$i:{procWords "$$" "PPid" "ppid"}:$(tty)\"; " ++
    "sleep 0.1; done"

def ticks (text : String) : List (Nat × String × String) :=
  (text.splitOn "tick:").drop 1 |>.filterMap fun piece =>
    match
      (piece.takeWhile (fun c => c != '\r' && c != '\n' && c != '\x1b')).toString.splitOn ":" with
    | [n, parent, tty] =>
      if piece.contains '\n' || piece.contains '\r' then
        n.toNat?.map fun n => (n, parent, tty.trimAscii.toString)
      else none
    | _ => none

def consecutive : List Nat → Bool
  | a :: b :: rest => b == a + 1 && consecutive (b :: rest)
  | _ => true

def runAs (e : Env) (bin : String) (args : Array String) : IO (Option (UInt32 × String × String)) :=
  do
  let child ←
    launch
        (spawnGuarded
          { cmd := bin, args, env := e.procEnv, stdin := .null, stdout := .piped,
            stderr := .piped })
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  match ← waitProcess child commandMs with
  | none =>
    hung s!"{bin} {" ".intercalate args.toList} to end" commandMs
    reapOrKill child 0
    return none
  | some code =>
    let text (t : Task (Except IO.Error String)) : IO String := do
      match ← IO.wait t with
      | .ok s =>
        return s
      | .error _ =>
        return ""
    return some (code, ← text out, ← text err)

def imageOf (pid : UInt32) : IO (Option String) := do
  unless ← System.FilePath.pathExists "/proc/self/exe" do
    return none
  try
    return some (← IO.FS.realPath s!"/proc/{pid}/exe").toString
  catch _ =>
    return some ""

def askUpgrade (socket target : String) (ms : Nat := hangMs) : IO (Option String) := do
  let .ok fd ← unixConnect socket | return some "no daemon answers"
  try
    writeAll fd (ByteArray.mk (Linger.Session.Wire.encode (.upgrade target.toUTF8.toList)).toArray)
    let deadline := (← monotonicMs) + ms
    let mut decoder : Linger.Session.Wire.Decoder := {}
    while (← monotonicMs) < deadline do
      let revs ← poll #[fd] #[POLLIN] 100
      if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
        continue
      let some bytes ← read fd 65536 | return some "the connection closed"
      let (next, msgs) := decoder.feed bytes.toList
      decoder := next
      for m in msgs do
        match m with
        | .done =>
          return none
        | .err why =>
          return some (String.fromUTF8? (ByteArray.mk why.toArray) |>.getD "?")
        | _ =>
          pure ()
    hung s!"the daemon behind {socket} to answer the upgrade" ms
    return some ""
  finally
    close fd

private def olderConnection (fd : UInt32) (asked : IO.Ref (List Linger.Session.Wire.Msg))
    (info : String) (ending : List Linger.Session.Wire.Msg) : IO Unit := do
  try
    let deadline := (← monotonicMs) + hangMs
    let mut decoder : Linger.Session.Wire.Decoder := {}
    while (← monotonicMs) < deadline do
      let revs ← poll #[fd] #[POLLIN] 100
      if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
        continue
      let received ←
        try
          read fd 65536
        catch _ =>
          pure none
      let some bytes := received | return
      let (next, msgs) := decoder.feed bytes.toList
      decoder := next
      for m in msgs do
        let ended := !ending.isEmpty && (← asked.get).any (· matches .upgrade _)
        if m != .info || ended then
          asked.modify (· ++ [m])
        let replies : List Linger.Session.Wire.Msg :=
          match m with
          | .info => [.infoReply (info ++ if ended then "exit\t3\n" else "").toUTF8.toList, .done]
          | .upgrade _ => ending
          | _ => []
        try
          for reply in replies do
            writeAll fd (ByteArray.mk (Linger.Session.Wire.encode reply).toArray)
        catch _ =>
          pure ()
        if m == .kill then
          return
  finally
    close fd

private def olderDaemon (lfd : UInt32) (stop : IO.Ref Bool)
    (asked : IO.Ref (List Linger.Session.Wire.Msg)) (info := "pid\t1\nwire\t4\nversion\t0.1\n")
    (ending : List Linger.Session.Wire.Msg := []) : IO Unit := do
  let deadline := (← monotonicMs) + outlastMs
  let mut served : List (Task (Except IO.Error Unit)) := []
  while !(← stop.get) && (← monotonicMs) < deadline do
    match ← acceptWithin lfd 100 with
    | some fd =>
      served :=
        (← IO.asTask (olderConnection fd asked info ending) Task.Priority.dedicated) :: served
    | none =>
      pure ()
  for task in served do
    discard <| IO.wait task

def indexOf (hay needle : ByteArray) (start : Nat := 0) : Option Nat :=
  Id.run do
    for i in [start:hay.size + 1 - needle.size] do
      if (List.range needle.size).all fun j => hay.get! (i + j) == needle.get! j then
        return some i
    return none

def stampsIn (bytes : ByteArray) : List (Nat × Nat) :=
  Id.run do
    let marker := "linger-build:".toUTF8
    let mut found : List (Nat × Nat) := []
    let mut pos := 0
    for _ in [0:8] do
      let some i := indexOf bytes marker pos | break
      let start := i + marker.size
      let mut len := 0
      for k in [start:bytes.size] do
        let c := bytes.get! k
        if c < 48 || c > 57 then
          break
        len := len + 1
      found := found ++ [(start, len)]
      pos := start + len
    return found

def copyAsBuild (src dst : String) (build : Nat) : IO Bool := do
  let bytes ← IO.FS.readBinFile src
  let places := stampsIn bytes
  let digits := (toString build).toUTF8
  if places.isEmpty || places.any (·.2 < digits.size) then
    return false
  let mut out := bytes
  for (start, len) in places do
    for j in [0:len] do
      let k := j + digits.size
      out := out.set! (start + j) (if k < len then 48 else digits.get! (k - len))
  IO.FS.writeBinFile dst out
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", dst] }
  if System.Platform.isOSX then
    discard <| IO.Process.output { cmd := "codesign", args := #["--force", "--sign", "-", dst] }
  settle
  return true

def spawnAs (e : Env) (bin : String) (args : Array String) : IO Client := do
  let env ← e.ptyEnvWith
  let (pid, fd) ← launch (spawnPtyGuarded 80 24 e.home bin args (env := some env))
  return { pid, fd }

private structure Heard where
  decoder : Linger.Session.Wire.Decoder := {}
  dones : Nat := 0
  infos : Nat := 0
  refusals : List String := []
  ended : Bool := false

private def hearUntil (fd : UInt32) (h : Heard) (dones deadline : Nat) : IO Heard := do
  let mut h := h
  while h.dones < dones && h.refusals.isEmpty && !h.ended do
    let now ← monotonicMs
    if now ≥ deadline then
      break
    let revs ← poll #[fd] #[POLLIN] (Int32.ofNat (min 100 (deadline - now)))
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    match
      ←
        (try
            read fd 65536
          catch _ =>
            pure none) with
    | none =>
      h := { h with ended := true }
    | some bytes =>
      if bytes.isEmpty then
        h := { h with ended := true }
      else
        let (decoder, msgs) := Linger.Session.wire.feed h.decoder bytes.toList
        h := { h with decoder }
        for m in msgs do
          match m with
          | .done =>
            h := { h with dones := h.dones + 1 }
          | .infoReply _ =>
            h := { h with infos := h.infos + 1 }
          | .err why =>
            h :=
              { h with
                refusals :=
                  h.refusals ++ [String.fromUTF8? (ByteArray.mk why.toArray) |>.getD "?"] }
          | _ =>
            pure ()
  return h

private def answerOf (fd : UInt32) (deadline : Nat) : IO (Option ByteArray) := do
  let mut decoder : Linger.Session.Wire.Decoder := {}
  let mut text := ByteArray.empty
  repeat
    let now ← monotonicMs
    if now ≥ deadline then
      return none
    let revs ← poll #[fd] #[POLLIN] (Int32.ofNat (min 100 (deadline - now)))
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    let some bytes ← read fd 65536 | return none
    if bytes.isEmpty then
      return none
    let (next, msgs) := Linger.Session.wire.feed decoder bytes.toList
    decoder := next
    for m in msgs do
      match m with
      | .output part =>
        text := text ++ ByteArray.mk part.toArray
      | .done =>
        return some text
      | _ =>
        pure ()
  return none

def stoppedHandover (e : Env) : IO Unit := do
  let name := "slow-up"
  let renamed := "slow-upped"
  try
    let older := s!"{e.dir}/linger-older"
    let stamped ← copyAsBuild e.bin older 0
    let started ← runAs e older #["start", name, "/bin/cat"]
    let some held ←
      e.whileDaemonStopped name stopMs
          (e.cli #["rename", name, renamed]) | expect false s!"no daemon answered for {name}"
    let (rc, _, err) := held.result
    let built := toString Linger.Session.Build.number
    let handed ←
      await s!"{renamed}'s daemon to report build {built}" do
          return (← e.info renamed "build") == some built
    expect
        (stamped && started.any (·.1 == 0) && held.taken && held.released && held.outlasted &&
          rc == 0 &&
          handed)
        s!"a rename by a higher build waits for a session whose daemon is stopped for a while, and \
          hands it over and renames it once its daemon answers ({held.taken} {held.released} \
          {held.outlasted} {rc}: {err.trimAscii}; {← e.info renamed "build"})"
  finally
    e.killAll #[name, renamed]

private def upgradeChecks (e : Env) (next : String) : IO Unit := do
  let (startRc, _, _) ←
    e.cli #["start", "u", "/bin/sh", "-c", "printf '\\033]2;carried over\\007'; " ++ ticker]
  let (catRc, _, _) ← e.cli #["start", "c", "/bin/cat"]
  let labelRc : UInt32 := 0
  let pidBefore ← e.info "u" "pid"
  let holderBefore ← e.holderPid "u"
  let daemonBefore ← e.daemonPid "u"
  let catDaemon ← e.daemonPid "c"
  let client ← e.spawn #["attach", "u"]
  let seen ← IO.mkRef ByteArray.empty
  let started ← client.awaitText seen (fun b => (ticks (String.fromUTF8? b |>.getD "")).length ≥ 3)
  let waiter ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["wait", "u"], env := e.procEnv, stdin := .null, stdout := .null,
            stderr := .piped })
  let (sendRc, _, _) ← e.cli #["send", "c", "before\n"]
  discard <|
      await "capture of c to show before" do
        return has (← e.out #["capture", "c"]) "before"
  let uAnswer ← askUpgrade s!"{e.dir}/u.sock" next
  let cAnswer ← askUpgrade s!"{e.dir}/c.sock" next
  let lastAt := ((ticks (String.fromUTF8? (← seen.get) |>.getD "")).getLast?.map (·.1)).getD 0
  let after ←
    client.awaitText seen (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ lastAt + 20)
  expect (startRc == 0 && catRc == 0 && labelRc == 0 && started && uAnswer.isNone && cAnswer.isNone)
      s!"a daemon asked to upgrade to a binary moves its session onto that binary, each of them \
          ({uAnswer}, {cAnswer})"
  let shown := ticks (String.fromUTF8? (← seen.get) |>.getD "")
  let counters := shown.map (·.1)
  expect (after && consecutive counters && (counters.getLast?.getD 0) ≥ lastAt + 20)
      s!"the attached client receives every line of the program's output once, in order, \
          across the upgrade (upgraded after {lastAt}: {counters})"
  let parents := (shown.map (·.2.1)).eraseDups
  expect
      (holderBefore.isSome && parents == [toString (holderBefore.getD 0)] &&
        (← e.holderPid "u") == holderBefore &&
        daemonBefore.isSome &&
        (← e.daemonPid "u") == daemonBefore &&
        (← e.info "u" "pid") == pidBefore)
      s!"the program keeps its pid and its parent, the session's holder, and the worker that \
          serves the session keeps its own pid ({parents})"
  let terminals := (shown.map (·.2.2)).eraseDups
  expect (terminals.length == 1 && terminals.all (·.startsWith "/dev/"))
      s!"the program keeps its terminal ({terminals})"
  let image ← imageOf (daemonBefore.getD 0)
  let holderImage ← imageOf (holderBefore.getD 0)
  let built := (← IO.FS.realPath e.bin).toString
  expectMeasured image.isSome (image.all (· == next) && holderImage.all (· == built))
      s!"the worker runs the binary named, and the holder the one it began with ({image}, \
          {holderImage})"
  expect ((← e.info "u" "title") == some "carried over") "the session's title is carried over"
  let starter ← e.info "u" "started_by"
  expect (starter == some "cli")
      s!"the session's starter is carried over: started_by is still cli, the command line ({starter})"
  let (sendAfterRc, _, _) ← e.cli #["send", "c", "after\n"]
  let echoed ←
    await "capture of c to show after" do
        return has (← e.out #["capture", "c"]) "after"
  expect (sendRc == 0 && sendAfterRc == 0 && echoed && (← e.daemonPid "c") == catDaemon)
      "keystrokes reach the program after the upgrade as before"
  expect
      ((← client.ending 0).isNone && !hasText (← seen.get) "ended" && !hasText (← seen.get) "lost")
      "the attached client is not told the session ended, and stays attached"
  expect ((← waitProcess waiter 0).isNone) "a waiter keeps waiting across the upgrade"
  let refuses := s!"{e.dir}/refuses"
  writeProgram refuses "#!/bin/sh\necho 99\n"
  let fails := s!"{e.dir}/fails"
  writeProgram fails "#!/bin/sh\nexit 1\n"
  let socket := s!"{e.dir}/u.sock"
  let mut refusals : List (Option String) := []
  for target in [refuses, fails, s!"{e.dir}/missing"] do
    refusals := refusals ++ [← askUpgrade socket target]
  let before := (ticks (String.fromUTF8? (← seen.get) |>.getD "")).getLast?.map (·.1)
  let kept ←
    client.awaitText seen (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ (before.getD 0) + 5)
  let imageAfter ← imageOf (daemonBefore.getD 0)
  expect
      (refusals.all (·.any (fun why => has why "keeps running")) && kept &&
        consecutive ((ticks (String.fromUTF8? (← seen.get) |>.getD "")).map (·.1)) &&
        (← e.daemonPid "u") == daemonBefore &&
        imageAfter.all (· == next))
      s!"a target that names no format this one writes, fails or cannot be run is refused, \
          and the daemon serves on as it was ({refusals})"
  let heldBy := s!"{e.dir}/holds.child"
  let holds := s!"{e.dir}/holds"
  writeProgram holds
      ("#!/bin/sh\ncase \" $* \" in\n" ++
        s!"*' __handoff-formats '*) '{next}' __handoff-formats; " ++
        s!"sleep 600 & echo $! > '{heldBy}' ;;\n*) exit 1 ;;\nesac\n")
  let probeMs := Linger.Session.process.probeMs
  let askedAt ← monotonicMs
  let held ← askUpgrade socket holds (probeMs + hangMs)
  let tookMs := (← monotonicMs) - askedAt
  let child := (← readText heldBy).trimAscii.toString.toNat?
  let childEnded ←
    match child with
    | some pid =>
      let ended ← await "the probe's child to end" (return !(← alive (UInt32.ofNat pid)))
      unless ended do
        discard <| e.signalOwn (UInt32.ofNat pid) 9
      pure ended
    | none =>
      pure false
  let since := (ticks (String.fromUTF8? (← seen.get) |>.getD "")).getLast?.map (·.1)
  let runsOn ←
    client.awaitText seen (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ (since.getD 0) + 5)
  expect
      (held.any
          (fun why => has why s!"did not answer within {probeMs} ms" && has why "keeps running") &&
        childEnded &&
        runsOn &&
        consecutive ((ticks (String.fromUTF8? (← seen.get) |>.getD "")).map (·.1)) &&
        (← e.info "u" "pid") == pidBefore &&
        (← e.daemonPid "u") == daemonBefore &&
        (← imageOf (daemonBefore.getD 0)).all (· == next))
      s!"a target that names this format but leaves a child holding its output is refused once \
          its probe's time has passed, the child ending with it, and the program runs on ({held}, \
          after {tookMs} ms; child {child})"
  let cap := Linger.Session.process.answerCap
  let floodChild := s!"{e.dir}/floods.child"
  let floods := s!"{e.dir}/floods"
  writeProgram floods
      ("#!/bin/sh\ncase \" $* \" in\n" ++
        s!"*' __handoff-formats '*) sleep 600 & echo $! > '{floodChild}'; " ++
        s!"yes 4 | head -c {8 * cap}; wait ;;\n*) exit 1 ;;\nesac\n")
  let askedAt ← monotonicMs
  let flooded ← askUpgrade socket floods (probeMs + hangMs)
  let tookMs := (← monotonicMs) - askedAt
  let child := (← readText floodChild).trimAscii.toString.toNat?
  let childEnded ←
    match child with
    | some pid =>
      let ended ← await "the flooding probe's child to end" (return !(← alive (UInt32.ofNat pid)))
      unless ended do
        discard <| e.signalOwn (UInt32.ofNat pid) 9
      pure ended
    | none =>
      pure false
  let since := (ticks (String.fromUTF8? (← seen.get) |>.getD "")).getLast?.map (·.1)
  let runsOn ←
    client.awaitText seen (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ (since.getD 0) + 5)
  expect
      (flooded.any (has · s!"printed more than {cap} bytes, so the session keeps running") &&
        tookMs < probeMs &&
        childEnded &&
        runsOn &&
        consecutive ((ticks (String.fromUTF8? (← seen.get) |>.getD "")).map (·.1)) &&
        (← e.info "u" "pid") == pidBefore &&
        (← e.daemonPid "u") == daemonBefore &&
        (← imageOf (daemonBefore.getD 0)).all (· == next))
      s!"a target whose probe prints more than an answer holds is refused as soon as its output \
          passes the cap and killed with its group, the child ending with it, and the program runs \
          on ({flooded}, after {tookMs} ms; child {child})"
  let (qRc, _, _) ← e.cli #["start", "q", "/bin/cat"]
  let qPid ← e.info "q" "pid"
  let qDaemon ← e.daemonPid "q"
  let qSocket := s!"{e.dir}/q.sock"
  let requests := 2000
  let raw ← unixConnect qSocket
  let mut flood : Heard := { ended := raw matches .error _ }
  let mut answer : Except IO.Error (Option String) := .ok (some "not asked")
  if let .ok fd := raw then
    let frame := ByteArray.mk (Linger.Session.Wire.encode .info).toArray
    let writer ←
      IO.asTask
          (do
            for _ in List.range requests do
              writeAll fd frame)
          Task.Priority.dedicated
    let deadline := (← monotonicMs) + hangMs
    flood ← hearUntil fd {} 100 deadline
    let asked ← IO.asTask (askUpgrade qSocket next) Task.Priority.dedicated
    flood ← hearUntil fd flood requests deadline
    answer ← IO.wait asked
    if flood.dones < requests then
      e.killAll #["q"]
    discard <| IO.wait writer
    close fd
  let qImage ← imageOf (qDaemon.getD 0)
  let said :=
    match answer with
    | .ok none => "done"
    | .ok (some why) => why
    | .error err => toString err
  expect
      (qRc == 0 && answer matches .ok none && flood.dones == requests && flood.infos == requests &&
        flood.refusals.isEmpty &&
        (← e.info "q" "pid") == qPid &&
        (← e.daemonPid "q") == qDaemon &&
        qImage.all (· == next))
      s!"an upgrade asked while another connection's framer holds its requests waits for them: \
          every request is answered, the upgrade is not refused, and the program runs on in the \
          same daemon, which runs the target ({flood.dones} of {requests} done, {flood.infos} \
          info, refused {flood.refusals.take 1}; upgrade {said}; image {qImage})"
  e.killAll #["q"]
  let (pRc, _, _) ← e.cli #["start", "p", "/bin/cat"]
  let pDaemon ← e.daemonPid "p"
  let pSocket := s!"{e.dir}/p.sock"
  let pImage ← imageOf (pDaemon.getD 0)
  let request := Linger.Session.Wire.encode .info
  let pRaw ← unixConnect pSocket
  let mut part : Heard := { ended := pRaw matches .error _ }
  let mut partAnswer : Option String := some "not asked"
  if let .ok fd := pRaw then
    writeAll fd (ByteArray.mk (request ++ request.take 2).toArray)
    let deadline := (← monotonicMs) + hangMs
    part ← hearUntil fd {} 1 deadline
    partAnswer ← askUpgrade pSocket next
    writeAll fd (ByteArray.mk (request.drop 2).toArray)
    part ← hearUntil fd part 2 deadline
    close fd
  let pImageAfter ← imageOf (pDaemon.getD 0)
  expect
      (pRc == 0 && partAnswer == some "a connection's request is on its way; try again" &&
        part.dones == 2 &&
        part.infos == 2 &&
        part.refusals.isEmpty &&
        !part.ended &&
        (← e.daemonPid "p") == pDaemon &&
        pImageAfter == pImage)
      s!"an upgrade asked while a connection has sent part of a frame is refused, and the daemon \
          keeps its image and the part, which the rest of the frame completes ({partAnswer}; \
          {part.dones} done, {part.infos} info; image {pImage} then {pImageAfter})"
  e.killAll #["p"]
  let oldSocket := s!"{e.dir}/old.sock"
  let oldListener ← unixListen oldSocket
  setNonblock oldListener
  let stopOld ← IO.mkRef false
  let oldAsked ← IO.mkRef ([] : List Linger.Session.Wire.Msg)
  let older ← IO.asTask (olderDaemon oldListener stopOld oldAsked) Task.Priority.dedicated
  let mut refused : List (Option (UInt32 × String × String)) := []
  for args in [#["send", "old", "x"], #["send", "old", "-"]] do
    refused := refused ++ [← runAs e next args]
  let mut attaches : List (Int64 × ByteArray) := []
  for options in [#[], #["--read-only"]] do
    let attach ← spawnAs e next (#["attach"] ++ options ++ #["old"])
    try
      let output ← drain attach.fd hangMs
      attaches := attaches ++ [(← attach.awaitExit "the attach of old to exit", output)]
    finally
      attach.bye
  let reach ← e.info "old" "reach"
  let listed ← runAs e next #["ls"]
  let asked ← oldAsked.get
  let killed ← runAs e next #["kill", "old"]
  stopOld.set true
  discard <| IO.wait older
  close oldListener
  IO.FS.removeFile oldSocket
  let refusal := Linger.App.client.refusal "old" [("wire", "4")]
  let said := Linger.App.cli.render { text := refusal }
  expect
      (asked.isEmpty && refused.length == 2 &&
        (refused.all fun ran =>
          ran.any fun (rc, _, err) => rc == 1 && (err.splitOn said).length == 2) &&
        attaches.length == 2 &&
        attaches.all fun (code, output) => code == 1 && hasText output refusal)
      s!"a daemon an older linger started, which cannot hand its session over, is refused by a send \
          of text or of standard input and by an attach in either mode, each saying so on one \
          line and asking it nothing but what it is ({refused}, {attaches.map (·.1)}, {repr asked})"
  expect
      (reach == some Linger.App.Handover.Reach.older.word &&
        listed.any fun (rc, out, _) =>
          rc == 0 && has out (Linger.Display.Listing.reachText [("reach", "older")]))
      s!"a listing says that this linger does not reach a daemon an older linger started: its \
          record's reach is older, and its row says so ({reach}, {listed})"
  let ending ← oldAsked.get
  expect (killed.any (·.1 == 0) && ending == [.kill])
      s!"a kill ends a daemon an older linger started, asking it nothing else ({killed}, \
          {repr ending})"
  let (killRc, _, _) ← e.cli #["kill", "u"]
  let waited ← waitProcess waiter hangMs
  expect (killRc == 0 && waited == some 129 && (← client.awaitEnding).isSome)
      s!"the waiter and the client hear the session's real ending, once it ends ({waited})"
  client.bye false
  reapOrKill waiter 0
  e.killAll #["c"]

private def handoverChecks (e : Env) : IO Unit := do
  let older := s!"{e.dir}/linger-older"
  let stamped ← copyAsBuild e.bin older 0
  let built := toString Linger.Session.Build.number
  let builtImage := (← IO.FS.realPath e.bin).toString
  let olderImage ←
    if stamped then
      pure (← IO.FS.realPath older).toString
    else
      pure ""
  let aStart ← runAs e older #["start", "a", "/bin/sh", "-c", ticker]
  let aHolder ← e.holderPid "a"
  let aDaemon ← e.daemonPid "a"
  let aPid ← e.info "a" "pid"
  let aBuild ← e.info "a" "build"
  let aImage ← imageOf (aDaemon.getD 0)
  expect (stamped && aStart.any (·.1 == 0) && aBuild == some "0" && aImage == some olderImage)
      s!"a copy whose stamp says build 0 reports build 0, and its session's daemon runs it \
          ({aBuild}, {aImage})"
  let watcher ← spawnAs e older #["attach", "a"]
  let watched ← IO.mkRef ByteArray.empty
  let watching ←
    watcher.awaitText watched (fun b => (ticks (String.fromUTF8? b |>.getD "")).length ≥ 3)
  let typist ← e.spawn #["attach", "a"]
  let typed ← IO.mkRef ByteArray.empty
  let attached ←
    typist.awaitText typed (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).length ≥ 2
  let handed ←
    await s!"a's daemon to report build {built}" do
        return (← e.info "a" "build") == some built
  let lastAt := ((ticks (String.fromUTF8? (← watched.get) |>.getD "")).getLast?.map (·.1)).getD 0
  let carried ←
    watcher.awaitText watched (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ lastAt + 10)
  let shown := ticks (String.fromUTF8? (← watched.get) |>.getD "")
  expect
      (watching && attached && handed && (← imageOf (aDaemon.getD 0)) == some builtImage &&
        (← e.daemonPid "a") == aDaemon)
      s!"a writable attach by a higher build hands the daemon over to its own binary first: the \
          daemon, in the same process, runs that binary and reports its build \
          ({← e.info "a" "build"}, {← imageOf (aDaemon.getD 0)})"
  expect
      (carried && consecutive (shown.map (·.1)) && (← e.info "a" "pid") == aPid &&
        (shown.map (·.2.1)).eraseDups == [toString (aHolder.getD 0)])
      s!"the program keeps its pid and its parent, and a client attached across the hand-over \
          receives every line once, in order ({shown.map (·.1)})"
  expect (!hasText (← typed.get) "kept the older daemon")
      "a hand-over the daemon takes says nothing"
  typist.bye
  watcher.bye
  let same := s!"{e.dir}/linger-same"
  discard <| IO.Process.output { cmd := "cp", args := #[e.bin, same] }
  let mut leftAsIs := true
  for bin in [same, older] do
    let viewer ← spawnAs e bin #["attach", "a"]
    let seen ← IO.mkRef ByteArray.empty
    let looked ← viewer.awaitText seen fun b => (ticks (String.fromUTF8? b |>.getD "")).length ≥ 2
    viewer.bye
    leftAsIs := leftAsIs && looked && !hasText (← seen.get) "kept the older daemon"
  expect
      (leftAsIs && (← imageOf (aDaemon.getD 0)) == some builtImage &&
        (← e.info "a" "build") == some built)
      s!"an attach by an equal build or a lower one leaves the daemon as it is, and says nothing \
          ({← imageOf (aDaemon.getD 0)})"
  let wStart ← runAs e older #["start", "w", "/bin/cat"]
  let wDaemon ← e.daemonPid "w"
  let (lsRc, _, _) ← e.cli #["ls"]
  let (captureRc, _, _) ← e.cli #["capture", "w"]
  let (detachRc, _, _) ← e.cli #["detach", "w"]
  let (resizeRc, _, _) ← e.cli #["resize", "w", "81", "25"]
  let (textRc, _, _) ← e.cli #["send", "w", "typed\n"]
  let (inputRc, _, _) ← e.cli #["send", "w", "-"]
  let typed ← e.awaitCapture "w" "typed"
  expect
      (wStart.any (·.1 == 0) && lsRc == 0 && captureRc == 0 && detachRc == 0 && resizeRc == 0 &&
        textRc == 0 &&
        inputRc == 0 &&
        typed &&
        (← e.info "w" "build") == some "0" &&
        (← imageOf (wDaemon.getD 0)) == some olderImage)
      s!"`ls`, `capture`, `detach`, `resize` and `send` by a higher build leave the daemon as it is \
          ({lsRc} {captureRc} {detachRc} {resizeRc} {textRc} {inputRc}, typed {typed}: \
          {← e.info "w" "build"})"
  let reader ← e.spawn #["attach", "--read-only", "w"]
  let reading ←
    await "w to count 1 client" do
        return (← e.info "w" "clients") == some "1"
  let watched ←
    await s!"w's daemon to report build {built}" do
        return (← e.info "w" "build") == some built
  reader.bye
  expect
      (reading && watched && (← imageOf (wDaemon.getD 0)) == some builtImage &&
        (← e.daemonPid "w") == wDaemon)
      s!"a read-only attach by a higher build hands the daemon over to its own binary first, and \
          watches it ({← e.info "w" "build"}, {← imageOf (wDaemon.getD 0)})"
  let nStart ← runAs e older #["start", "n", "/bin/cat"]
  let nDaemon ← e.daemonPid "n"
  let (renameRc, _, renameErr) ← e.cli #["rename", "n", "m"]
  expect
      (nStart.any (·.1 == 0) && renameRc == 0 && (← e.info "m" "build") == some built &&
        (← e.daemonPid "m") == nDaemon)
      s!"a rename by a higher build hands the daemon over to its own binary first, and renames the \
          session ({renameRc}: {renameErr.trimAscii}; {← e.info "m" "build"})"
  let rStart ← runAs e older #["start", "r", "/bin/sh", "-c", "printf 'r-ready'; exec sleep 600"]
  let rDaemon ← e.daemonPid "r"
  let request := Linger.Session.Wire.encode .info
  let rRaw ← unixConnect s!"{e.dir}/r.sock"
  let rParted ←
    match rRaw with
    | .ok fd =>
      writeAll fd (ByteArray.mk (request ++ request.take 2).toArray)
      pure (← hearUntil fd {} 1 ((← monotonicMs) + hangMs)).infos
    | .error _ =>
      pure 0
  let refusing ← e.spawn #["attach", "r"]
  let rSeen ← IO.mkRef ByteArray.empty
  let rShown ← refusing.awaitText rSeen (ms := hangMs) fun b => hasText b "r-ready"
  let rText := String.fromUTF8? (← rSeen.get) |>.getD ""
  let told := (rText.splitOn "kept the older daemon: ").length - 1
  refusing.bye
  expect
      (rStart.any (·.1 == 0) && rParted == 1 && rShown && told == 1 &&
        has rText "a connection's request is on its way")
      s!"a hand-over the daemon refuses says why on one line, and the attach goes on ({told})"
  expect ((← e.info "r" "build") == some "0" && (← imageOf (rDaemon.getD 0)) == some olderImage)
      "the daemon that refused the hand-over serves on as it was"
  let mut quiet := true
  let mut quietRcs : List UInt32 := []
  for args in [#["ls"], #["capture", "r"], #["detach", "r"], #["kill", "r"]] do
    let (rc, _, err) ← e.cli args
    quietRcs := quietRcs ++ [rc]
    quiet := quiet && rc == 0 && !has err "kept the older daemon"
  if let .ok fd := rRaw then
    close fd
  expect quiet
      s!"`ls`, `capture`, `detach` and `kill` by a higher build ask no daemon to hand over: of one \
          that refuses, none says why ({quietRcs})"
  e.killAll #["a", "w", "m"]

private def metEnding (e : Env) (name : String) (options : Array String)
    (ending : List Linger.Session.Wire.Msg) : IO (Int64 × String) := do
  discard <| e.cli #["start", name, "/bin/sh", "-c", "echo last-words; exit 3"]
  let (hold, release) ← nameHold e.dir name
  discard hold
  let socket := s!"{e.dir}/{name}.sock"
  let listener ← unixListen socket
  setNonblock listener
  let keys := s!"{e.dir}/{name}.keys"
  let keyboard ← unixListen keys
  let stop ← IO.mkRef false
  let asked ← IO.mkRef ([] : List Linger.Session.Wire.Msg)
  let info :=
    s!"pid\t1\nwire\t{Linger.Session.Wire.protocol - 1}\nversion\t0.1\n\
      build\t{Linger.Session.Build.number - 1}\nhandoff\t{Linger.Session.Handoff.version}\n"
  let older ← IO.asTask (olderDaemon listener stop asked info ending) Task.Priority.dedicated
  let attach ← e.spawn (#["attach"] ++ options ++ #[name])
  try
    discard <|
        await s!"the attach of {name} to ask again what its daemon is"
          (return (← asked.get).contains .info)
    stop.set true
    discard <| IO.wait older
    for (fd, path) in [(listener, socket), (keyboard, keys)] do
      closeEverywhere fd
      IO.FS.removeFile path
    discard release
    let shown ← IO.mkRef ByteArray.empty
    discard <| attach.awaitText shown (hasText · "last-words")
    attach.detach
    let rest ← drain attach.fd hangMs
    let code ← attach.awaitExit s!"the attach of {name} to exit"
    return (code, (String.fromUTF8? ((← shown.get) ++ rest)).getD "")
  finally
    attach.bye (sendDetach := false)

private def endedHandover (e : Env) : IO Unit := do
  let typed ← metEnding e "ended" #[] [.ended (.exited 3)]
  let watched ← metEnding e "ending" #["--read-only"] [.err "the session is ending".toUTF8.toList]
  expect
      ([typed, watched].all fun (code, told) =>
        code == 3 && has told "last-words" && has told "ended (status 3)" && !has told "older")
      s!"an attach that meets a daemon an older linger started as its session ends shows the last \
        screen, tells how the program ended and exits as it did, and says nothing of the daemon \
        ({typed.1}: {typed.2.trimAscii}; {watched.1}: {watched.2.trimAscii})"

private def cutParts : List (List UInt8) :=
  ["m1 \x1B[3".toUTF8.toList, "1mred\x1B[0m m2 caf".toUTF8.toList ++ [0xC3],
    0xA9 :: " m3 \x1B]2;half a".toUTF8.toList, " title\x07m4 \x1B_Gi=1;AAAA".toUTF8.toList,
    "BBBB\x1B\\m5".toUTF8.toList]

private def printfOf (part : List UInt8) : String :=
  let octal (b : UInt8) : String :=
    let n := b.toNat
    s!"\\{n / 64}{n / 8 % 8}{n % 8}"
  s!"printf '{String.join (part.map octal)}'"

def keepStart (kept next : String) (args : List String) : IO UInt32 := do
  let talk := Linger.Session.talk
  if let some (_, chan, _) := talk.begun (args.dropWhile (· != "__work")) then
    let chan := UInt32.ofNat chan
    for word in [Linger.Session.Hold.Said.here next, .pause] do
      for chunk in talk.say word do
        writeAll chan chunk
    let mut told : List Linger.Session.Hold.Told := []
    let mut part := ByteArray.empty
    while !told.contains .mark do
      let some bytes ← read chan 65536 | return 1
      let some (words, rest) := talk.told (part ++ bytes) | return 1
      told := told ++ words
      part := rest
    if let some (.start s) := told.head? then
      IO.FS.writeBinFile s!"{kept}.part" ((talk.tell (.start s)).foldl (· ++ ·) .empty)
      IO.FS.rename s!"{kept}.part" kept
  execImage next args.toArray #[]
  return 1

private def keeping (e : Env) (name next kept : String) : IO String := do
  let target := s!"{e.dir}/{name}"
  writeProgram target s!"#!/bin/sh\nexec '{(← IO.appPath)}' --keeping '{kept}' '{next}' \"$@\"\n"
  return target

private def handed (kept : String) : IO (Option Linger.Session.State) := do
  let bytes ← (IO.FS.readBinFile kept).toBaseIO
  match bytes.toOption.bind Linger.Session.talk.told with
  | some (.start s :: _, _) =>
    return (Linger.Session.Hold.resume Linger.Session.impl s).map (·.st)
  | _ =>
    return none

private def rowsOf (n : Nat) (v : Terminal.Vt.Vt) : List Terminal.Vt.Row :=
  (List.range n).map v.getRow

private def cutUpgrade (e : Env) (next : String) : IO Unit := do
  let kept := s!"{e.dir}/cut.handoff"
  let target ← keeping e "keeping-cut" next kept
  let script :=
    "stty -echo; " ++ "; read -r line; ".intercalate (cutParts.map printfOf) ++ "; exec sleep 600"
  try
    let (startRc, _, _) ← e.cli #["start", "cut", "/bin/sh", "-c", script]
    let pid ← e.info "cut" "pid"
    let daemon ← e.daemonPid "cut"
    let refused ← IO.mkRef ([] : List String)
    let upgrade : IO Bool := do
      let answer ← askUpgrade s!"{e.dir}/cut.sock" target
      if let some why := answer then
        refused.modify (· ++ [why])
      return answer.isNone
    let client ← e.spawn #["attach", "cut"]
    let seen ← IO.mkRef ByteArray.empty
    let mut cuts := 0
    for i in [1, 2, 3, 4] do
      discard <| client.awaitText seen (hasText · s!"m{i}")
      let within ←
        await s!"the daemon of cut to hand its session over within what follows m{i}" do
            if ← upgrade then
              return (← handed kept).any (·.vt.begun != {})
            return true
      if within && (← refused.get).isEmpty then
        cuts := cuts + 1
      if i < 4 then
        discard <| e.cli #["send", "cut", "\n"]
    let late ← e.spawn #["attach", "cut"]
    let lateSeen ← IO.mkRef ByteArray.empty
    discard <| late.awaitText lateSeen (hasText · "m4")
    let again ← upgrade
    let joined := (← handed kept).any fun s => s.clients.any (·.joined)
    discard <| e.cli #["send", "cut", "\n"]
    let ended ← client.awaitText seen (hasText · "m5")
    let lateEnded ← late.awaitText lateSeen (hasText · "m5")
    let last ← upgrade
    expect
        (startRc == 0 && (← refused.get).isEmpty && cuts == 4 && again && joined && ended &&
          lateEnded &&
          last &&
          daemon.isSome &&
          (← e.daemonPid "cut") == daemon &&
          (← imageOf (daemon.getD 0)).all (· == next) &&
          (← e.info "cut" "pid") == pid)
        s!"a daemon hands its session over within a control sequence, a character, a title and a \
          string that goes to clients ({cuts} of 4 upgrades; {← refused.get}; joined {joined})"
    let whole := (Terminal.Vt.Vt.init 80 24).feed cutParts.flatten
    let shownBy (out : ByteArray) := rowsOf 24 ((Terminal.Vt.Vt.init 80 24).feed out.toList)
    let session ← handed kept
    expect
        (session.any fun s =>
          rowsOf 24 s.vt == rowsOf 24 whole && s.vt.windowTitle == whole.windowTitle &&
            s.vt.begun == {})
        s!"the session then shows what a terminal the whole was written to shows, its title \
          included ({session.map (·.vt.windowTitle)})"
    expect (shownBy (← seen.get) == rowsOf 24 whole)
        "and so does the client attached across every upgrade"
    expect (shownBy (← lateSeen.get) == rowsOf 24 whole)
        "and so does the client that attached within the string, which is shown none of its rest"
    expect ((indexOf (← seen.get) "\x1B_Gi=1;AAAABBBB\x1B\\".toUTF8).isSome)
        "the string reaches the client attached before it in one piece"
    client.bye
    late.bye
  finally
    e.killAll #["cut"]

private def repaintUpgrade (e : Env) (next : String) : IO Unit := do
  let kept := s!"{e.dir}/string.handoff"
  let target ← keeping e "keeping-string" next kept
  let socket := s!"{e.dir}/string.sock"
  let script :=
    "stty -echo; printf 'n1 \\033_Gi=1;AAAA'; read -r line; printf 'BBBB\\033\\\\n2'; exec sleep 600"
  try
    let (startRc, _, _) ← e.cli #["start", "string", "/bin/sh", "-c", script]
    let within ←
      await "the daemon of string to hand its session over within the string" do
          return (← askUpgrade socket target).isNone && (← handed kept).any (·.vt.begun != {})
    let .ok fd ← unixConnect socket | throw (IO.userError "no connection to the session string")
    try
      let decoder ← IO.mkRef ({} : Linger.Session.Wire.Decoder)
      let shown ← IO.mkRef (Terminal.Vt.Vt.init 80 24)
      let watch (ready : Terminal.Vt.Vt → Bool) : IO Bool := do
        let deadline := (← monotonicMs) + hangMs
        while !ready (← shown.get) && (← monotonicMs) < deadline do
          let revs ← poll #[fd] #[POLLIN] 100
          if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
            continue
          let some bytes ← read fd 65536 | break
          let (next, msgs) := Linger.Session.wire.feed (← decoder.get) bytes.toList
          decoder.set next
          for m in msgs do
            match m with
            | .output part =>
              shown.modify (·.feed part)
            | .sized cols rows =>
              shown.modify (·.resize cols.toNat rows.toNat)
            | _ =>
              pure ()
        return ready (← shown.get)
      let holds (mark : String) (v : Terminal.Vt.Vt) : Bool :=
        hasText (ByteArray.mk (Terminal.Render.screenText v).toArray) mark
      writeAll fd (ByteArray.mk (Linger.Session.Wire.encode (.attach .readOnly 0 0)).toArray)
      let attached ← watch (holds "n1")
      let (resizeRc, _, resizeErr) ← e.cli #["resize", "string", "60", "10"]
      let refused ← askUpgrade socket target
      discard <| e.cli #["send", "string", "\n"]
      let ended ← watch (holds "n2")
      let answer ← askUpgrade socket target
      let session ← handed kept
      let watched ← shown.get
      let same := session.any fun s => rowsOf 10 s.vt == rowsOf 10 watched
      expect
          (startRc == 0 && within && attached && resizeRc == 0 &&
            refused == some "a client's repaint waits for the program to end a string; try again")
          s!"an upgrade asked while a client's repaint waits for the program to end a string is \
            refused, and says so ({refused}; {resizeErr})"
      expect (ended && answer.isNone && same)
          s!"once the string has ended the upgrade goes, and the client shows what the session \
            shows ({answer})"
    finally
      close fd
  finally
    e.killAll #["string"]

private def endOf (e : Env) (name : String) : IO (Option Linger.Session.Record) := do
  return ((← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO).toOption.map (·.toList)).bind
      Linger.Session.Record.decode

private def endedBy (pid : Option UInt32) (what : String) : IO Bool := do
  match pid with
  | some p =>
    await what (return !(← alive p))
  | none =>
    return false

private def before (e : Env) (name next verb before : String) : IO String := do
  let script := s!"{e.dir}/{name}"
  writeProgram script
      ("#!/bin/bash\ncase \" $* \" in\n" ++ s!"*' {verb} '*) {before} ;;\nesac\n" ++
        s!"exec '{next}' \"$@\"\n")
  return script

private def closePipes : String :=
  "for f in /dev/fd/*; do n=${f##*/}; " ++
    "if [ \"$n\" -gt 2 ] && [ -p \"$f\" ]; then eval \"exec $n>&-\"; fi; done"

private def stopPipes : String :=
  "for f in /dev/fd/*; do n=${f##*/}; " ++
    "if [ \"$n\" -gt 2 ] && [ -p \"$f\" ]; then printf '\\017' >&\"$n\"; fi; done 2> /dev/null"

private def endFirst (pid : String) : String :=
  s!"pid={pid}; " ++
    ("kill -9 \"$pid\"; n=0; " ++
      "while [ \"$n\" -lt 500 ] && ps -o stat= -p \"$pid\" | grep -qv Z; do " ++
      "n=$((n + 1)); sleep 0.01; done")

def unpipedUpgrade (e : Env) (next : String) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "unpiped", "/bin/cat"]
    let daemon ← e.daemon "unpiped"
    let (asked, gone) ←
      try
        let target ← before e "unpiping" next "__work" closePipes
        let asked ← askUpgrade s!"{e.dir}/unpiped.sock" target
        let gone ←
          match daemon with
          | some held =>
            signalEnds held 15 "the daemon of unpiped to end"
          | none =>
            pure false
        pure (asked, gone)
      finally
        if let some held := daemon then
          held.close
    let record ← endOf e "unpiped"
    expect (startRc == 0 && asked.isNone && gone && record == some (.saved 15))
        s!"an image whose target closed the signal pipe it was handed hears a stop signal on a \
          pipe of its own, which saves the session ({asked}, {gone}, {repr record})"
    let (stoppedRc, _, _) ← e.cli #["start", "stopped", "/bin/cat"]
    let stoppedDaemon ← e.daemonPid "stopped"
    let stopper ← before e "stopping" next "__work" stopPipes
    let stoppedAsked ← askUpgrade s!"{e.dir}/stopped.sock" stopper
    let stoppedGone ← endedBy stoppedDaemon "the daemon of stopped to end"
    let stopped ← endOf e "stopped"
    expect (stoppedRc == 0 && stoppedAsked.isNone && stoppedGone && stopped == some (.saved 15))
        s!"a stop signal that the image before an upgrade's heard, and that waits in its signal \
          pipe, reaches the new image, which saves the session ({stoppedAsked}, {stoppedGone}, \
          {repr stopped})"
    let (endedRc, _, _) ← e.cli #["start", "ended", "/bin/cat"]
    let endedDaemon ← e.daemonPid "ended"
    let program := ((← e.info "ended" "pid").bind String.toNat?).getD 0
    let ender ← before e "ending" next "__work" (endFirst (toString program))
    let endedAsked ← askUpgrade s!"{e.dir}/ended.sock" ender
    let endedGone ← endedBy endedDaemon "the daemon of ended to end"
    let ended ← endOf e "ended"
    expect
        (endedRc == 0 && 1 < program && endedAsked.isNone && endedGone &&
          ended == some (.ended (.signaled 9)))
        s!"a program that ends while an upgrade replaces its session's worker ends the session, \
          which tells how ({endedAsked}, {endedGone}, {repr ended})"
  finally
    e.killAll #["unpiped", "stopped", "ended"]

private def failedImage (e : Env) (next : String) : IO Unit := do
  let name := "failed"
  try
    let target := s!"{e.dir}/exits"
    writeProgram target
        ("#!/bin/sh\ncase \" $* \" in\n*' __work '*) exit 1 ;;\n*) held=; n=3; " ++
          "while [ \"$n\" -le 64 ]; do " ++
          "if [ -e \"/dev/fd/$n\" ]; then held=\"$held $n\"; fi; n=$((n + 1)); done; " ++
          s!"echo \"held:$held\" >> '{target}.held' ;;\nesac\n" ++
          s!"exec '{next}' \"$@\"\n")
    let script := "n=0; while read -r l; do n=$((n + 1)); echo \"got-$n-$l\"; done"
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let (oneRc, _, _) ← e.cli #["send", name, "one\n"]
    let one ← e.awaitCapture name "got-1-one"
    let program ← e.info name "pid"
    let holder ← e.holderPid name
    let worker ← e.daemonPid name
    let answer ← askUpgrade s!"{e.dir}/{name}.sock" target
    let (twoRc, _, twoErr) ← e.cli #["send", name, "two\n"]
    let two ← e.awaitCapture name "got-2-two"
    let kept := has (← e.out #["capture", name]) "got-1-one"
    let after ← e.daemonPid name
    let image ← imageOf (after.getD 0)
    let told ← e.awaitLog name "its worker ended; another goes on from there"
    expect
        (startRc == 0 && oneRc == 0 && one && answer == some "the connection closed" &&
          twoRc == 0 &&
          two &&
          kept &&
          program.isSome &&
          (← e.info name "pid") == program &&
          holder.isSome &&
          (← e.holderPid name) == holder &&
          after.isSome &&
          after != worker &&
          image.all (· == (← IO.FS.realPath e.bin).toString) &&
          told)
        s!"a target that names the format and ends as it is run as the new image costs the \
          connections alone: another worker, of the binary before it, goes on with the session \
          ({answer}; send {twoRc} {twoErr.trimAscii}; got both {one} {two} {kept}; worker {worker} \
          then {after}, {image}; told {told})"
    let held := (← (IO.FS.readFile s!"{target}.held").toBaseIO).toOption.getD "nothing"
    expect (held == "held:\n")
        s!"a binary that a worker asks which formats it takes holds none of the worker's descriptors \
          ({held.trimAscii})"
  finally
    e.killAll #[name]

private def keptChecks (e : Env) (next : String) : IO Unit := do
  try
    let (logsRc, _, _) ← e.cli #["start", "logs", "/bin/cat"]
    let logsDaemon ← e.daemonPid "logs"
    let logs := s!"{e.dir}/logs"
    let logsAside := s!"{e.dir}/logs.aside"
    IO.FS.rename logs logsAside
    let answer ←
      try
        discard <| IO.Process.output { cmd := "ln", args := #["-s", logsAside, logs] }
        askUpgrade s!"{e.dir}/logs.sock" next
      finally
        discard <| (IO.FS.removeFile logs).toBaseIO
        IO.FS.rename logsAside logs
    let (logsSendRc, _, _) ← e.cli #["send", "logs", "kept\n"]
    let logsEchoed ← e.awaitCapture "logs" "kept"
    let logsImage ← imageOf (logsDaemon.getD 0)
    expect
        (logsRc == 0 && answer.isNone && logsSendRc == 0 && logsEchoed && logsDaemon.isSome &&
          (← e.daemonPid "logs") == logsDaemon &&
          logsImage.all (· == next))
        s!"an upgrade needs no file: one goes while linger refuses the session's logs directory \
          ({answer}, {logsImage})"
    let (openedRc, _, _) ← e.cli #["start", "opened", "/bin/cat"]
    let openedDaemon ← e.daemonPid "opened"
    let openedProgram ← e.program "opened"
    let opens ← before e "opens" next "__work" s!"chmod 755 '{e.dir}'"
    let opened ←
      try
        askUpgrade s!"{e.dir}/opened.sock" opens
      finally
        chmod e.dir 0o700
    let (openedSendRc, _, _) ← e.cli #["send", "opened", "served\n"]
    let openedServes ← e.awaitCapture "opened" "served"
    let sameDaemon := openedDaemon.isSome && (← e.daemonPid "opened") == openedDaemon
    if let some held := openedProgram then
      discard <| held.signal 9
      held.close
    let openedGone ← endedBy openedDaemon "the daemon of opened to end"
    let freed ←
      await "the holder of opened to remove its sockets' files" do
          return (←
                ["sock", "keys", "notify"].filterM fun suffix =>
                    System.FilePath.pathExists s!"{e.dir}/opened.{suffix}").isEmpty
    let openedEnded ← endOf e "opened"
    expect
        (openedRc == 0 && opened.isNone && openedSendRc == 0 && openedServes && sameDaemon &&
          openedGone &&
          openedEnded matches some (.ended _) &&
          freed)
        s!"a new image derives the session's paths with no second look at a directory that changed \
          since and serves the session, whose sockets' files go as it ends ({opened}, \
          {repr openedEnded})"
  finally
    e.killAll #["logs", "opened"]

private def probedEnd (e : Env) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "probed", "/bin/sh", "-c", "read line; exit 3"]
    let daemon ← e.daemonPid "probed"
    let fails := s!"{e.dir}/fails"
    writeProgram fails "#!/bin/sh\nexit 1\n"
    let refused ← askUpgrade s!"{e.dir}/probed.sock" fails
    let (sendRc, _, _) ← e.cli #["send", "probed", "end\n"]
    let gone ← endedBy daemon "the daemon of probed to end"
    let ended ← endOf e "probed"
    expect
        (startRc == 0 && daemon.isSome && refused.any (has · "keeps running") && sendRc == 0 &&
          gone &&
          ended == some (.ended (.exited 3)) &&
          (← e.state "probed") == .exitedBad &&
          (← e.field "probed" "exit") == some "3")
        s!"a daemon that ran an upgrade's probe still hears its program end, and its end record and \
          ls tell how it ended ({refused}, {repr ended})"
  finally
    e.killAll #["probed"]

private def timesOf (path : String) : IO (Option (Int × Int)) := do
  try
    let info ← System.FilePath.metadata path
    return some (info.accessed.sec, info.modified.sec)
  catch _ =>
    return none

private def refreshChecks (e : Env) (next : String) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "refresh", "/bin/cat"]
    let files := Linger.Session.process.refreshed e.dir e.dir "refresh"
    let dayAgo := (← realtimeS).toNat - 86400
    let ago : Int := dayAgo
    let backdated ←
      await "the files' times to stay a day back" do
          let set ← files.allM (setTimes · (some dayAgo.toInt64))
          return set && (← files.allM fun path => return (← timesOf path) == some (ago, ago))
    let before : Int := (← realtimeS).toNat
    let answer ← askUpgrade s!"{e.dir}/refresh.sock" next
    let fresh ←
      await "the new image to refresh its files' times" do
          files.allM fun path => do
              return (← timesOf path).any fun (accessed, modified) =>
                  accessed ≥ before && modified ≥ before
    expect (startRc == 0 && files.length == 6 && backdated && answer.isNone && fresh)
        s!"a new image refreshes the times of its daemon's sockets and locks, set a day back, in its \
          first round ({files}, {answer})"
  finally
    e.killAll #["refresh"]

private def unreadUpgrade (e : Env) (next : String) : IO Unit := do
  let keys := s!"{e.dir}/unread.typed"
  let socket := s!"{e.dir}/unread.sock"
  let script :=
    "i=0; while [ $i -lt 1200 ]; do echo \"line $i of the history each request reads back\"; " ++
      "i=$((i+1)); done; exec cat > \"$1\""
  try
    let (startRc, _, _) ← e.cli #["start", "unread", "/bin/sh", "-c", script, "sh", keys]
    let pid ← e.info "unread" "pid"
    let daemon ← e.daemonPid "unread"
    let image ← imageOf (daemon.getD 0)
    let request := Linger.Session.Wire.encode .history
    let raw ← unixConnect socket
    let mut size := 0
    let mut asks := 0
    let mut answer : Option String := some "not asked"
    let mut tookMs := 0
    let mut sendRc : UInt32 := 1
    let mut typed := false
    let mut heard : Heard := { ended := raw matches .error _ }
    if let .ok fd := raw then
      let deadline := (← monotonicMs) + hangMs
      let mut whole := false
      while !whole && (← monotonicMs) < deadline do
        writeAll fd (ByteArray.mk request.toArray)
        let some text ← answerOf fd deadline | break
        size := text.size
        whole := has (String.fromUTF8? text |>.getD "") "line 1199 "
      asks := 2 * Linger.Session.Shell.Daemon.outbufCap / max size 1 + 1
      writeAll fd (ByteArray.mk (List.replicate asks request).flatten.toArray)
      let askedAt ← monotonicMs
      answer ← askUpgrade socket next
      tookMs := (← monotonicMs) - askedAt
      let (rc, _, _) ← e.cli #["send", "unread", "typed once the upgrade was answered\n"]
      sendRc := rc
      typed ←
        await "the keys an ordinary client sent to reach the program" do
            return has
                (←
                  (try
                      IO.FS.readFile keys
                    catch _ =>
                      pure ""))
                "typed once"
      heard ← hearUntil fd {} asks ((← monotonicMs) + hangMs)
      close fd
    let said :=
      match answer with
      | none => "done"
      | some why => why
    expect
        (startRc == 0 && size > 0 &&
          answer == some "a connection's requests are still being answered; try again" &&
          tookMs < hangMs &&
          sendRc == 0 &&
          typed &&
          heard.dones == asks &&
          heard.refusals.isEmpty &&
          !heard.ended &&
          (← e.info "unread" "pid") == pid &&
          daemon.isSome &&
          (← e.daemonPid "unread") == daemon &&
          (← imageOf (daemon.getD 0)) == image)
        s!"an upgrade asked while a connection that reads none of its answers holds requests is \
          refused, an ordinary client's keys then reach the program, and once the connection \
          reads it hears every answer, from the same daemon on the same image ({said}, after \
          {tookMs} ms; keys {typed}; {heard.dones} of {asks} answers of {size} bytes)"
  finally
    e.killAll #["unread"]

def titleOf (out : ByteArray) : String := ((Terminal.Vt.Vt.init 80 24).feed out.toList).windowTitle

private def savesShown (e : Env) (next : String) : IO Unit := do
  let name := "saves"
  let socket := s!"{e.dir}/{name}.sock"
  let tmp := s!"{e.dir}/{name}.ckpt.tmp"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  let daemon ← e.daemonPid name
  let client ← e.spawn #["attach", name]
  let seen ← IO.mkRef ByteArray.empty
  let titled (text what : String) : IO Bool :=
    client.awaitText seen (fun out => has (titleOf out) text) (what := what)
  let untitled (what : String) : IO Bool :=
    client.awaitText seen (fun out => !has (titleOf out) "(save") (what := what)
  let title : IO String := do
    return (titleOf (← seen.get)).quote
  try
    let drawn ←
      client.awaitText seen (hasBytes · Terminal.Render.syncEnd) (what :=
          s!"the attach of {name} to draw")
    let saved ← e.awaitFirstSave name
    let made ←
      await s!"a directory to take the place of {tmp}" do
          match ← (IO.FS.createDir tmp).toBaseIO with
          | .ok () =>
            return true
          | .error _ =>
            return false
    let unsaved ← askUpgrade socket next
    let failed ← titled "(save failed)" s!"the title of {name} to say that its save failed"
    expect (startRc == 0 && daemon.isSome && drawn && saved && made && unsaved.isNone && failed)
        s!"an upgrade goes though the session's saves fail, and an attached client's title then says \
          that the last one failed ({unsaved}; title {(← title)})"
    let joiner ← e.spawn #["attach", name]
    let joined ← IO.mkRef ByteArray.empty
    let told ←
      try
        joiner.awaitText joined (fun out => has (titleOf out) "(save failed)") (what :=
            s!"the title of a client that attached to {name} to say that its save failed")
      finally
        joiner.bye
    expect told
        s!"a client that attaches once the session's last save failed says so, told as it \
          attaches (title {(titleOf (← joined.get)).quote})"
    let removed ←
      match ← (IO.FS.removeDir tmp).toBaseIO with
      | .ok () =>
        pure true
      | .error _ =>
        pure false
    let upgraded ← askUpgrade socket next
    let image ← imageOf (daemon.getD 0)
    let kept ← e.daemonPid name
    let clear ←
      if failed then
        untitled s!"the title of {name} to say nothing of saves once one landed"
      else
        pure false
    expect (removed && upgraded.isNone && image.all (· == next) && kept == daemon && clear)
        s!"once a new image's save lands, it tells the attached client, whose title says nothing of \
          saves ({upgraded}; title {(← title)})"
    let fifoMade ← plantFifo tmp
    let held ← askUpgrade socket next
    let late ← titled "(save late)" s!"the title of {name} to say that its save is late"
    expect (fifoMade && held.isNone && late)
        s!"while the disk holds up the save of an upgrade's new image, an attached client's title \
          says that the save is late ({held}; title {(← title)})"
    let writes := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
    let read ← readFifo tmp "/dev/null"
    let landed ←
      if late then
        untitled s!"the title of {name} to say nothing of saves once the late one landed"
      else
        pure false
    expect (writes && read == some 0 && landed)
        s!"once the late save lands, the attached client's title says nothing of saves \
          (in its open={writes}, {read}; title {(← title)})"
  finally
    client.bye
    freeFifo tmp
    discard <| (IO.FS.removeDir tmp).toBaseIO
    e.killAll #[name]

private def telling (e : Env) (name next : String) : IO (String × String) := do
  let target := s!"{e.dir}/{name}-linger"
  let probed := s!"{e.dir}/{name}.probed"
  writeProgram target
      ("#!/bin/bash\ncase \" $* \" in\n" ++
        s!"*' __handoff-formats '*) {shellQuote next} \"$@\" && echo answered >> {shellQuote probed}; exit ;;\n" ++
        s!"esac\nexec {shellQuote next} \"$@\"\n")
  return (target, probed)

private def unsavedUpgrade (e : Env) (next : String) : IO Unit := do
  let name := "unsaved"
  let socket := s!"{e.dir}/{name}.sock"
  let tmp := s!"{e.dir}/{name}.ckpt.tmp"
  try
    let (target, probed) ← telling e name next
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let first ← awaitPath s!"{e.dir}/{name}.ckpt"
    let planted ← plantFifo tmp
    let (typedRc, _, _) ← e.cli #["send", name, "typed\n"]
    let client ← e.spawn #["attach", name]
    let attached ← e.awaitClients name 1
    client.detach
    client.bye (sendDetach := false)
    let detached ← e.awaitClients name 0
    let before ← e.daemonPid name
    let image ← imageOf (before.getD 0)
    let asked ← IO.asTask (askUpgrade socket target) Task.Priority.dedicated
    let answered ←
      await s!"{target} to answer its probe" (return has (← readText probed) "answered")
    let mut sent := true
    for i in [0:12] do
      let (rc, _, _) ← e.cli #["send", name, s!"line {i}\n"]
      sent := sent && rc == 0
    let shown ← e.awaitCapture name "line 11"
    let writes := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
    let waited := !(← IO.hasFinished asked)
    let during ← imageOf ((← e.daemonPid name).getD 0)
    let read ← readFifo tmp "/dev/null"
    let answer ← IO.ofExcept (← IO.wait asked)
    let after ← e.daemonPid name
    let served ← e.awaitCapture name "line 11"
    expect
        (startRc == 0 && first && planted && typedRc == 0 && attached && detached &&
          before.isSome &&
          answered &&
          sent &&
          shown &&
          writes &&
          waited &&
          during == image &&
          read == some 0 &&
          answer.isNone &&
          after == before &&
          served &&
          (← imageOf (after.getD 0)).all (· == next))
        s!"an upgrade asked while the disk holds the session's save up waits for that save, and the \
          session serves on meanwhile (in its open={writes}, waited={waited}, {during}, {read}, \
          {answer})"
  finally
    freeFifo tmp
    e.killAll #[name]

private def unrecordedUpgrade (e : Env) (next : String) : IO Unit := do
  let name := "unrecorded"
  let tmp := s!"{e.dir}/{name}.end.tmp"
  try
    let (target, probed) ← telling e name next
    let began ← monotonicMs
    let (startRc, _, _) ←
      e.cli #["start", name, "/bin/sh", "-c", "read x; printf '\\007'; exec sleep 1000"]
    let first ← awaitPath s!"{e.dir}/{name}.ckpt"
    let planted ← plantFifo tmp
    let (sentRc, _, _) ← e.cli #["send", name, "go\n"]
    let rung ←
      await s!"the daemon of {name} to say that it saw the bell"
          (return (← e.info name "asks") == some "true")
    let asked ← IO.asTask (askUpgrade s!"{e.dir}/{name}.sock" target) Task.Priority.dedicated
    let answered ←
      await s!"{target} to answer its probe" (return has (← readText probed) "answered")
    let served ← (List.range 5).mapM fun _ => return (← e.info name "asks") == some "true"
    let writes := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
    let waited := !(← IO.hasFinished asked)
    let read ← readFifo tmp tmp
    let answer ← IO.ofExcept (← IO.wait asked)
    let answeredMs := (← monotonicMs) - began
    let soon : Bool := answeredMs < Linger.Session.ckptIntervalMs
    let after ← e.daemonPid name
    expect
        (startRc == 0 && first && planted && sentRc == 0 && rung && answered && served.all id &&
          writes &&
          waited &&
          read == some 0 &&
          answer.isNone &&
          soon &&
          (← imageOf (after.getD 0)).all (· == next))
        s!"an upgrade asked while the disk holds the session's record up goes on as that write \
          ends, though nothing else wakes the daemon (in its open={writes}, waited={waited}, \
          {read}, {answer}, before its next save={soon}, {answeredMs} ms after its start began)"
  finally
    freeFifo tmp
    e.killAll #[name]

private def killedChecks (e : Env) (next : String) : IO Unit := do
  let name := "killed"
  let set := s!"{e.home}/{name}.set"
  let (startRc, _, _) ←
    e.cli #["start", name, "/bin/sh", "-c", s!"trap '' HUP; : > {set}; {whileExists set}"]
  let trapped ← awaitPath set
  let kill ← e.beside #["kill", name]
  let waits ← kill.says (killWaits name)
  let answer ← askUpgrade s!"{e.dir}/{name}.sock" next
  let forced ← e.endByForce name
  let (code, _) ← kill.finish s!"the first kill of {name} to end"
  expect
      (startRc == 0 && trapped && waits && answer.isNone && forced.first == some 0 &&
        !forced.waited &&
        code == some 0)
      s!"a kill that waits for a program goes on waiting across an upgrade, and the next kill ends \
        the program by force (waits={waits}, upgrade {answer}, kills {code} and {forced.first})"

def run : IO UInt32 :=
  Env.suite "upgrade" fun e => do
    let next := s!"{e.dir}/linger-next"
    discard <| IO.Process.output { cmd := "cp", args := #[e.bin, next] }
    together
        [upgradeChecks e next, handoverChecks (← e.apart "handover"),
          stoppedHandover (← e.apart "stopped"), endedHandover (← e.apart "ended"),
          unpipedUpgrade (← e.apart "unpiped") next, failedImage (← e.apart "failed") next,
          cutUpgrade (← e.apart "cut") next, repaintUpgrade (← e.apart "string") next,
          keptChecks (← e.apart "kept") next, refreshChecks (← e.apart "refresh") next,
          unreadUpgrade (← e.apart "unread") next, probedEnd (← e.apart "probed"),
          savesShown (← e.apart "saves") next, unsavedUpgrade (← e.apart "unsaved") next,
          unrecordedUpgrade (← e.apart "unrecorded") next, killedChecks (← e.apart "killed") next]

end Linger.Session.Suites.Upgrade
