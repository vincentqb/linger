module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Build
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Wire -- shake: keep (the compiler unfolds `wire.D` publicly)
import Linger.Session.WorldCode.Daemon.Loop

public section

/-! # Linger.Session.Suites.Upgrade — a session moves onto a new binary, its program running on

A daemon asked to upgrade (`Wire.Msg.upgrade`), as a command that hands it over asks it, replaces
the image of its worker with the binary named, in place, by an exec that keeps the worker's process
and its descriptors (`Os.Exec.Keeps`), and the new image takes the session up from the session's
holder (`upgrade_continues`), which keeps the program, its terminal and its own image. The program
sees nothing: the suite's program reports, every tenth of a second, a counter, its parent and its
terminal, and the client attached across the upgrade receives every line once, in order, from the
same parent on the same terminal; a waiter keeps waiting and hears the real ending; keystrokes reach
a program after it as before. The upgrade's target is a second copy of the built binary, so the
worker's image is seen to change. A target that names no format this version writes, cannot be run,
or fails leaves the daemon serving, as it was, as does one that names it but leaves a child in the
background holding its output, which ends with it once its probe's time has passed (`probeMs`), and
one whose probe prints more than an answer holds (`Upgrade.answerCap`), which is killed with its
group as soon as its output passes the cap; an upgrade asked while another connection's framer holds
requests it read waits, without refusing, until the rounds have released them, and every request is
answered, by the image that read it or by the one after it; one asked while a connection that reads
none of its answers holds requests past its cap, which the rounds do not release, is refused, an
ordinary client's keys reaching the program then, and that connection, once it reads, hears every
answer; and one asked while a connection has sent part of a frame, which its framer holds and the
packed session does not carry, is refused, and the daemon keeps its image and the part, which the
rest of the frame completes.

An upgrade needs nothing of the disk and loses no session: it goes while linger refuses the
session's logs directory, as a full disk would refuse a file, and while the session's saves fail or
are late, which its new image then tells the attached clients; the new image derives the session's
paths with no second look at a directory that changed since; a target that names the format and then
ends as it is run as the new image costs the connections the worker held, and the holder starts
another worker of the image before it, the program and all it was typed kept; and a `kill` that
waits for a program goes on waiting across an upgrade, the next one ending the program by force. A
daemon hands its session over between any two bytes its program writes: within a control sequence, a
character, a title and a string that goes to clients as it comes, each of which the program ends
once the new image serves it, and the session and its clients show what they would of one no upgrade
moved. Only a client's repaint that waits for the program to end a string keeps it, until the string
has ended.

A daemon of a linger up to step 606, which `--handing-daemon` stands in for, serves its session in
one process and hands it over in a file (`Handoff`): the image it becomes holds the session, whose
program stays its child, and starts a worker. That image takes over the signal pipe it was handed,
or says so and makes one of its own; takes the daemon lock it was handed, or says so and serves
without; removes the handoff and a final screen an earlier session left; and keeps to resume a
session whose handoff does not load.

A command that must speak a session's wire (`Api.Act.needsWire`), by a binary of a higher build,
hands the daemon over to that binary first (`upgrade_continues`): an attach in either mode, a rename
and a send to a session that has no keyboard, as one of a daemon of a linger up to step 606. The
suite makes a binary of build 0 by rewriting the digits of the built binary's stamp in a copy
(`copyAsBuild`), and that copy starts the sessions: an attach by the built binary hands its daemon
over, in the same process, the program keeping its pid and a client attached across it every line,
and so do a read-only attach and a rename, even of a daemon stopped for a while; an attach by an
equal build or a lower one, `ls`, `capture`, `detach`, `resize`, `kill` and a send, which types at
the session's keyboard, leave the daemon as it is; and a daemon that refuses, here because a
connection has sent it part of a request, serves on as it was, while the attach says why on one line
and attaches. A daemon whose `info` names an older wire level and no handoff format is refused by
every command that must speak its wire, each saying so on one line (`Handover.Refusal.says`), and
never asked to hand over, and a listing says that this linger does not reach it (`Handover.Reach`).
-/

namespace Linger.Session.Suites.Upgrade

open Verify.Harness
open Os.Shell

/-- The program the session runs: one line `tick:<n>:<parent>:<terminal>` every tenth of a
second, with no blank in it, so the client's repaint of a row shows it as written. -/
def ticker : String :=
  s!"i=0; while :; do i=$((i+1)); echo \"tick:$i:{procWords "$$" "PPid" "ppid"}:$(tty)\"; " ++
    "sleep 0.1; done"

/-- The ticks a client's output shows, in order: each counter with the parent and terminal its
line named, less the blanks a repaint draws after it. A line cut short by the end of the output
is left out. -/
def ticks (text : String) : List (Nat × String × String) :=
  (text.splitOn "tick:").drop 1 |>.filterMap fun piece =>
    match
      (piece.takeWhile (fun c => c != '\r' && c != '\n' && c != '\x1b')).toString.splitOn ":" with
    | [n, parent, tty] =>
      if piece.contains '\n' || piece.contains '\r' then
        n.toNat?.map fun n => (n, parent, tty.trimAscii.toString)
      else none
    | _ => none

/-- Whether each counter is one more than the one before it. -/
def consecutive : List Nat → Bool
  | a :: b :: rest => b == a + 1 && consecutive (b :: rest)
  | _ => true

/-- `linger <args>` run as the binary at `bin`, in the suite's state directory, within the guard
of a one-shot command, `commandMs`, which outlasts the longest a command waits for its daemon, as
a handover's answer, `upgradeWaitMs`: its status, standard output and standard error, `none` when
it did not end. It spawns under the launch lock (`launch`). -/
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

/-- The binary the process `pid` runs, from `/proc`; `none` where there is none. -/
def imageOf (pid : UInt32) : IO (Option String) := do
  unless ← System.FilePath.pathExists "/proc/self/exe" do
    return none
  try
    return some (← IO.FS.realPath s!"/proc/{pid}/exe").toString
  catch _ =>
    return some ""

/-- Ask the daemon behind `socket` for an upgrade to `target` over the wire, as a command that hands
the daemon over asks it: `some why` for a refusal, `none` for `done`, once `done` ran on the
connection, and `some ""` for no answer within `ms`, the hang guard unless the daemon is to take
longer. -/
def askUpgrade (socket target : String) (ms : Nat := hangMs)
    (done : UInt32 → IO Unit := fun _ => pure ()) : IO (Option String) := do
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
          done fd
          return none
        | .err why =>
          return some (String.fromUTF8? (ByteArray.mk why.toArray) |>.getD "?")
        | _ =>
          pure ()
    hung s!"the daemon behind {socket} to answer the upgrade" ms
    return some ""
  finally
    close fd

/-- One connection to a daemon an older linger started, as far as a command asks it: each `info`
is answered with the fields of a level-4 daemon, which name no handoff format, and every other
message, as an upgrade request would be, is recorded in `asked` and answered with nothing, until
the client leaves or the hang guard expires. -/
private def olderConnection (fd : UInt32) (asked : IO.Ref (List Linger.Session.Wire.Msg)) :
    IO Unit := do
  try
    let reply := "pid\t1\nprotocol\t4\nversion\t0.1\n".toUTF8.toList
    let deadline := (← monotonicMs) + hangMs
    let mut decoder : Linger.Session.Wire.Decoder := {}
    while (← monotonicMs) < deadline do
      let revs ← poll #[fd] #[POLLIN] 100
      if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
        continue
      -- a client that left closes the connection or resets it
      let received ←
        try
          read fd 65536
        catch _ =>
          pure none
      let some bytes := received | return
      let (next, msgs) := decoder.feed bytes.toList
      decoder := next
      for m in msgs do
        match m with
        | .info =>
          -- a client that has its answer may close before the last write
          try
            writeAll fd (ByteArray.mk (Linger.Session.Wire.encode (.infoReply reply)).toArray)
            writeAll fd (ByteArray.mk (Linger.Session.Wire.encode .done).toArray)
          catch _ =>
            pure ()
        | other =>
          asked.modify (· ++ [other])
  finally
    close fd

/-- A daemon an older linger started, listening on `lfd` until `stop` holds or a fixture's
patience, `outlastMs`, runs out: it serves every connection as `olderConnection` does, each on a
thread of its own, as a daemon serves every client that connects. Every connection is served,
since another client may look first: an attached client samples every session's attention,
`old`'s too, and a fixture that served one connection was once taken by that look and left the
command it was there for with no daemon to ask. -/
private def olderDaemon (lfd : UInt32) (stop : IO.Ref Bool)
    (asked : IO.Ref (List Linger.Session.Wire.Msg)) : IO Unit := do
  let deadline := (← monotonicMs) + outlastMs
  let mut served : List (Task (Except IO.Error Unit)) := []
  while !(← stop.get) && (← monotonicMs) < deadline do
    match ← acceptWithin lfd 100 with
    | some fd =>
      served := (← IO.asTask (olderConnection fd asked) Task.Priority.dedicated) :: served
    | none =>
      pure ()
  for task in served do
    discard <| IO.wait task

/-- Where `needle` first begins in `hay`, at `start` or later. -/
def indexOf (hay needle : ByteArray) (start : Nat := 0) : Option Nat :=
  Id.run do
    for i in [start:hay.size + 1 - needle.size] do
      if (List.range needle.size).all fun j => hay.get! (i + j) == needle.get! j then
        return some i
    return none

/-- The places a binary's bytes hold the stamp `Linger.Session.Build.stamp`: where each run of
its digits begins, and how many digits it has. -/
def stampsIn (bytes : ByteArray) : List (Nat × Nat) :=
  Id.run do
    let marker := "linger-build:".toUTF8
    let mut found : List (Nat × Nat) := []
    let mut pos := 0
    -- a binary holds its stamp once, or a few times where the compiler copies a literal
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

/-- Write to `dst` a copy of the linger binary at `src` that is build `build`: each run of its
stamp's digits rewritten as `build`'s, zeros before them to as many as there were, which
`Linger.Session.Build.number` reads as `build` when the copy runs. macOS refuses to run a binary
whose bytes no longer match its signature, so there the copy is signed again, ad hoc, as the
linker signed it. The copy is a program a daemon then runs, so this returns once no process holds
it open to write (`settle`). Whether `src` held a stamp with room for `build`'s digits. -/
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

/-- `linger <args>` run as the binary at `bin` on a pty of 80 by 24, in the home, on the
environment `Env.spawn` runs the built binary on, under the launch lock (`launch`). -/
def spawnAs (e : Env) (bin : String) (args : Array String) : IO Client := do
  let env ← e.ptyEnvWith
  let (pid, fd) ← launch (spawnPtyGuarded 80 24 e.home bin args (env := some env))
  return { pid, fd }

/-- What a connection that asked many requests heard: its decoder, the `done` replies and the `info`
answers it read, its refusals, and whether it ended. -/
private structure Heard where
  /-- The decoder of what the connection reads. -/
  decoder : Linger.Session.Wire.Decoder := {}
  /-- The `done` replies it read. -/
  dones : Nat := 0
  /-- The `info` answers it read. -/
  infos : Nat := 0
  /-- What each refusal it read said. -/
  refusals : List String := []
  /-- Whether the connection ended. -/
  ended : Bool := false

/-- Read what `fd` says, after what `h` heard, until `dones` replies in all are `done`, one is a
refusal, the connection ends, or the monotonic clock passes `deadline`. -/
private def hearUntil (fd : UInt32) (h : Heard) (dones deadline : Nat) : IO Heard := do
  let mut h := h
  while h.dones < dones && h.refusals.isEmpty && !h.ended do
    let now ← monotonicMs
    if now ≥ deadline then
      break
    let revs ← poll #[fd] #[POLLIN] (Int32.ofNat (min 100 (deadline - now)))
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    -- a connection the daemon reset has ended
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

/-- The text of the `output` frames of the next answer `fd` reads, up to its `done`, before the
monotonic clock passes `deadline`: none once the connection ends or the deadline passes first. -/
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

/-- A rename by a higher build of a session whose daemon is stopped for longer than a listing's
provisional window, and well within the hang bound, hands the session over and renames it once its
daemon answers again: a command waits for a silent daemon's `info` answer and for its handover up
to the hang bound or longer (`patient`), and refuses only one that does not answer by then. A copy
of build 0 starts the session (`copyAsBuild`). -/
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

/-- An upgrade of each session of this directory to `next`, a second copy of the built binary, and
one asked with each target whose probe refuses it. -/
private def upgradeChecks (e : Env) (next : String) : IO Unit := do
  -- the program titles its window, which the session keeps across the upgrade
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
  -- every live session, the ticker and the cat, moves onto the second copy, its daemon asked as a
  -- command that hands it over asks it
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
  -- targets that do not name this format leave the daemon serving, as it was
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
  -- a target that names this format but leaves a child in the background holding its output,
  -- which a probe's answer ends only once its output does, is refused once its probe's time
  -- (`probeMs`) has passed, the child ending with it, and the program runs on: the daemon waits
  -- for its probe that long, and as long again to reap it, so its refusal comes within the hang
  -- guard after that time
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
  -- a target whose probe prints more than an answer holds (`Upgrade.answerCap`), here eight times
  -- as much of an answer well formed but for its length, which a child in the background holds
  -- open, is refused as soon as its output passes the cap, long before its probe's time has passed,
  -- and killed with its group, the child ending with it; the program runs on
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
  -- a claim about time: a refusal that waited out the probe's time comes `probeMs` after the
  -- probe began, after the request that `tookMs` runs from, so the bound catches it under any
  -- load, and fails only a host that takes as long over the whole request as the daemon waits
  -- for one probe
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
  -- an upgrade asked while another connection's framer holds requests waits for them, and is
  -- not refused: that connection writes 2,000 `info` requests, one a write, as fast as the
  -- daemon reads them, which holds those of a read and releases one a round, and the upgrade
  -- comes once 100 are answered; every request is answered, by the image that read it or by
  -- the one after it, which reads the rest from the same socket, and the program runs on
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
    -- a writer the daemon stopped reading ends once the session does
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
  -- an upgrade asked while a connection has sent part of a frame is refused: its framer holds the
  -- part in front of the session, and the packed session carries no part of a frame; the connection
  -- writes a whole `info` request and the first two bytes of another in one write, and once the
  -- first is answered the upgrade is asked, then the rest of the second is written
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
  -- a daemon an older linger started, which names no handoff format, is refused by every command
  -- that must speak its wire, each saying so on one line, and is never asked to hand over: it
  -- listens before they run, and answers every connection, the attached client's looks among
  -- them; a listing says that this linger does not reach it
  let oldSocket := s!"{e.dir}/old.sock"
  let oldListener ← unixListen oldSocket
  setNonblock oldListener
  let stopOld ← IO.mkRef false
  let oldAsked ← IO.mkRef ([] : List Linger.Session.Wire.Msg)
  let older ← IO.asTask (olderDaemon oldListener stopOld oldAsked) Task.Priority.dedicated
  let mut refused : List (Option (UInt32 × String × String)) := []
  for args in [#["send", "old", "x"], #["send", "old", "-"]] do
    refused := refused ++ [← runAs e next args]
  -- an attach runs on a terminal, which shows each line it writes ending in a carriage return
  let mut attaches : List (Int64 × ByteArray) := []
  for options in [#[], #["--read-only"]] do
    let attach ← spawnAs e next (#["attach"] ++ options ++ #["old"])
    try
      -- refused, the attach exits, so this reads to its end of file
      let output ← drain attach.fd hangMs
      attaches := attaches ++ [(← attach.awaitExit "the attach of old to exit", output)]
    finally
      attach.bye
  let reach ← e.info "old" "reach"
  let listed ← runAs e next #["ls"]
  stopOld.set true
  discard <| IO.wait older
  close oldListener
  IO.FS.removeFile oldSocket
  let upgradesAsked :=
    (← oldAsked.get).filter fun m =>
      match m with
      | .upgrade _ => true
      | _ => false
  let refusal := Linger.App.client.refusal "old" [("wire", "4")]
  let said := Linger.App.cli.render { text := refusal }
  expect
      (upgradesAsked.isEmpty && refused.length == 2 &&
        (refused.all fun ran =>
          ran.any fun (rc, _, err) => rc == 1 && (err.splitOn said).length == 2) &&
        attaches.length == 2 &&
        attaches.all fun (code, output) => code == 1 && hasText output refusal)
      s!"a daemon an older linger started, which cannot hand its session over, is refused by a send \
          of text or of standard input and by an attach in either mode, each saying so on one \
          line, and is never asked to hand over ({refused}, {attaches.map (·.1)}, \
          {upgradesAsked.length} upgrade requests)"
  expect
      (reach == some Linger.App.Handover.Reach.older.word &&
        listed.any fun (rc, out, _) =>
          rc == 0 && has out (Linger.Display.Listing.reachText [("reach", "older")]))
      s!"a listing says that this linger does not reach a daemon an older linger started: its \
          record's reach is older, and its row says so ({reach}, {listed})"
  -- the session's real ending reaches the client and the waiter
  let (killRc, _, _) ← e.cli #["kill", "u"]
  let waited ← waitProcess waiter hangMs
  expect (killRc == 0 && waited == some 129 && (← client.awaitEnding).isSome)
      s!"the waiter and the client hear the session's real ending, once it ends ({waited})"
  client.bye false
  reapOrKill waiter 0
  e.killAll #["c"]

/-- A command that must speak a session's wire, by a binary of a higher build, hands the session's
daemon over to that binary first, and nothing else does: an attach in either mode and a rename hand
it over; an attach by an equal or a lower build, `ls`, `capture`, `detach`, `resize`, `kill` and a
send, of text or of standard input, leave the daemon as it is; and a hand-over the daemon refuses
says why on one line. -/
private def handoverChecks (e : Env) : IO Unit := do
  -- a copy of build 0 starts the ticker, and a client of its own build watches it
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
  -- an attach by an equal build or a lower one hands nothing over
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
  -- `ls`, `capture`, `detach`, `resize` and `send` by a higher build ask for nothing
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
  -- a read-only attach and a rename by a higher build hand the daemon over to their own binary
  -- first, each in the same process, and then go on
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
  -- a hand-over the daemon refuses, here because a connection has sent it part of a request, says
  -- why on one line, and the attach goes on
  let rStart ← runAs e older #["start", "r", "/bin/sh", "-c", "printf 'r-ready'; exec sleep 600"]
  let rDaemon ← e.daemonPid "r"
  let request := Linger.Session.Wire.encode .info
  let rRaw ← unixConnect s!"{e.dir}/r.sock"
  -- once the whole request before the part is answered, the daemon has read the part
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
  -- `ls`, `capture`, `detach` and `kill` by a higher build ask no daemon to hand over: of one that
  -- refuses, each would say why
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

/-- What the program of `cutUpgrade` writes, a part at a time: each part but the last begins with a
mark, `m1` to `m4`, and ends within a control sequence, a character, a title or a string that goes
to clients as it comes (`Mediation.Scan.strPass`), which the next part ends, and the last ends with
the mark `m5`. -/
private def cutParts : List (List UInt8) :=
  ["m1 \x1B[3".toUTF8.toList, "1mred\x1B[0m m2 caf".toUTF8.toList ++ [0xC3],
    0xA9 :: " m3 \x1B]2;half a".toUTF8.toList, " title\x07m4 \x1B_Gi=1;AAAA".toUTF8.toList,
    "BBBB\x1B\\m5".toUTF8.toList]

/-- The shell's `printf` of the bytes `part`, each spelled in octal. -/
private def printfOf (part : List UInt8) : String :=
  let octal (b : UInt8) : String :=
    let n := b.toNat
    s!"\\{n / 64}{n / 8 % 8}{n % 8}"
  s!"printf '{String.join (part.map octal)}'"

/-- The image an upgrade starts in a worker's place to look at what the worker handed over
(`--keeping`), run with the words `args`: it says to the session's holder that it is here and then
that it pauses, as a worker does, keeps at `kept` where the holder tells it to start, and becomes
the binary `next`, run with the same words, which the holder tells all of it again. Run with no
worker's words, as an upgrade's probe is, it becomes `next` at once. -/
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

/-- A target for an upgrade, `name` in the suite's directory, that keeps at `kept` what it is handed
and runs `next` (`keepStart`). -/
private def keeping (e : Env) (name next kept : String) : IO String := do
  let target := s!"{e.dir}/{name}"
  writeProgram target s!"#!/bin/sh\nexec '{(← IO.appPath)}' --keeping '{kept}' '{next}' \"$@\"\n"
  return target

/-- The session the last new image was handed (`keepStart`), none before the first. -/
private def handed (kept : String) : IO (Option Linger.Session.State) := do
  let bytes ← (IO.FS.readBinFile kept).toBaseIO
  match bytes.toOption.bind Linger.Session.talk.told with
  | some (.start s :: _, _) =>
    return (Linger.Session.Hold.resume Linger.Session.impl s).map (·.st)
  | _ =>
    return none

/-- The first `n` rows of the terminal `v`. -/
private def rowsOf (n : Nat) (v : Terminal.Vt.Vt) : List Terminal.Vt.Row :=
  (List.range n).map v.getRow

/-- A daemon hands its session over between any two bytes its program writes: the program writes
each part of `cutParts` and waits for a line before the next, and in between its daemon upgrades, to
a target that keeps the session it is handed (`keeping`), whose terminal is within the sequence. The
session, a client attached across every upgrade and one that attached within the string, which is
shown none of it, then show what a terminal the whole was written to shows, and the string reached
the first client in one piece. -/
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
      -- the end of a part may reach the daemon a read after its mark: ask until the terminal the
      -- target was handed is within the sequence
      let within ←
        await s!"the daemon of cut to hand its session over within what follows m{i}" do
            if ← upgrade then
              return (← handed kept).any (·.vt.begun != {})
            return true
      if within && (← refused.get).isEmpty then
        cuts := cuts + 1
      if i < 4 then
        discard <| e.cli #["send", "cut", "\n"]
    -- now within the string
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

/-- An upgrade asked while a client's repaint waits for the program to end a string: a watch, which
follows the session's size, is repainted as that size changes, once the string the program is within
has ended (`Rt.standing`), and no packed session carries a repaint that is still to come, so the
daemon refuses, saying so, and serves on. Once the program ended the string, the upgrade goes, and
the watch shows what the session shows. -/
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
      -- what the watch shows of what it is sent, until `ready` holds of it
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

/-- The end record of the session `name` of this directory, decoded, if it decodes. -/
private def endOf (e : Env) (name : String) : IO (Option Linger.Session.Record) := do
  return ((← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO).toOption.map (·.toList)).bind
      Linger.Session.Record.decode

/-- Whether the process `pid`, when there is one, ended within the hang guard. -/
private def endedBy (pid : Option UInt32) (what : String) : IO Bool := do
  match pid with
  | some p =>
    await what (return !(← alive p))
  | none =>
    return false

/-- A target for an upgrade, `name` in the suite's directory, that runs `next` with the words it was
given, and, as the image the upgrade starts, which is run with the word `verb`, first runs `before`.
-/
private def before (e : Env) (name next verb before : String) : IO String := do
  let script := s!"{e.dir}/{name}"
  writeProgram script
      ("#!/bin/bash\ncase \" $* \" in\n" ++ s!"*' {verb} '*) {before} ;;\nesac\n" ++
        s!"exec '{next}' \"$@\"\n")
  return script

/-- The bash commands that close every pipe past the standard three, a daemon's signal pipe among
them, of a target the daemon's image is replaced with. -/
private def closePipes : String :=
  "for f in /dev/fd/*; do n=${f##*/}; " ++
    "if [ \"$n\" -gt 2 ] && [ -p \"$f\" ]; then eval \"exec $n>&-\"; fi; done"

/-- The bash commands that end the session's program, the process `pid`, by force, and wait until it
has ended: its parent, the session's holder or the image an older daemon became, has yet to reap it,
so its pid is still its own. -/
private def endFirst (pid : String) : String :=
  s!"pid={pid}; " ++
    ("kill -9 \"$pid\"; n=0; " ++
      "while [ \"$n\" -lt 500 ] && ps -o stat= -p \"$pid\" | grep -qv Z; do " ++
      "n=$((n + 1)); sleep 0.01; done")

/-- An upgrade into an image that cannot take over the signal pipe it was handed, here because its
target closed the pipe before it ran linger: the image says so and hears signals on a pipe of its
own, so a stop signal to the session's worker then saves the session. And a program that ended while
no image of the worker ran, here because the target ended it, ends the session, since its holder
hears that. Each target runs `next`, a second copy of the built binary. -/
def unpipedUpgrade (e : Env) (next : String) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "unpiped", "/bin/cat"]
    -- the pin reaches the worker across the upgrade, which execs its new image in place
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
    let told := has (← e.log "unpiped") "could not be taken over"
    expect (startRc == 0 && asked.isNone && told && gone && record == some (.saved 15))
        s!"an image that cannot take over the signal pipe it was handed says so and hears a stop \
          signal on a pipe of its own, which saves the session ({asked}, {told}, {gone}, \
          {repr record})"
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
    e.killAll #["unpiped", "ended"]

/-- An upgrade to a target that names this format and then ends as it is run as the new image costs
the connections the worker held and nothing else: the one that asked closes, unanswered, and the
session's holder, the same process, starts another worker, of the binary that served before, whose
session holds all that was typed and written before the upgrade and takes what is typed after it,
its program the same. The log says that the worker ended. And the target, as the worker asks which
formats it takes, holds none of the worker's descriptors, the session's locks among them, so that
one that hangs there holds no name. -/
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
    let told := has (← e.log name) "its worker ended; another goes on from there"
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

/-- An upgrade needs nothing of the disk (`upgrade_continues`), each upgrade's target running
`next`, a second copy of the built binary: one goes while linger refuses the session's logs
directory, here a link, as a full disk would refuse a file there; and the new image derives the
session's paths as the image it replaced spelled them, so a state directory opened to others since,
which linger refuses as it starts, keeps it from nothing, and the session's sockets' files go as the
session ends. -/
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
    -- the new image derives its paths with no second look at the directory, opened to others since
    -- the replaced image looked at it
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

/-! ## A daemon of a linger up to step 606 -/

/-- A daemon of a linger up to step 606, as far as an upgrade takes it (`--handing-daemon`): it
serves the session `id` of the state directory `dir` in this one process. It holds the session's
three locks, makes its signal pipe, runs `/bin/cat` on a terminal of its own as its child, saves the
session, says in its end record that it runs, and listens; names its program's pid in the session's
`.ready` file; and serves one connection, which may ask what it is, which it answers with its wire
level and the format of its handoff, and asks it to upgrade: it writes the handoff of its session,
which says that it owes its program the line `owed`, in the logs directory, as such a daemon does,
and becomes the binary asked for, run as `__upgraded` with the session's ID, the handoff's path and
its program's pid. It returns only when it did not: 2 when it cannot hold its locks, and 3 when
nobody asked in time. -/
def handingDaemon (dir id : String) : IO UInt32 := do
  let M := Linger.Session.impl
  let P := Linger.Session.process
  let locks ←
    [s!"{dir}/{id}.lock", s!"{dir}/.locks/{id}.lock", s!"{dir}/.locks/{id}.daemon"].mapM
        (holdLock 0o600)
  unless locks.all (· ≥ 0) do
    return 2
  let (sigRead, sigWrite) ← signalPipe
  let (program, master) ← spawnPty 80 24 "" "/bin/cat" #[]
  setNonblock master
  let fields := P.started "cli"
  let st := M.boot (M.bootVt none) fields (P.metadata id (toString program) "0" "/bin/cat" dir none)
  IO.FS.writeBinFile s!"{dir}/{id}.ckpt"
      (Linger.Session.store.save { vt := M.bootVt none, cwd := dir, fields })
  IO.FS.writeBinFile s!"{dir}/{id}.end" (Linger.Session.Record.encode (.running none)).toByteArray
  let listener ← unixListen s!"{dir}/{id}.sock"
  setNonblock listener
  IO.FS.writeFile s!"{dir}/{id}.ready.part" (toString program)
  IO.FS.rename s!"{dir}/{id}.ready.part" s!"{dir}/{id}.ready"
  let some asker ← acceptWithin listener hangMs | return 3
  let mut decoder : Linger.Session.Wire.Decoder := {}
  repeat
    let some bytes ← read asker 65536 | return 3
    let (next, msgs) := Linger.Session.wire.feed decoder bytes.toList
    decoder := next
    if msgs.any (· matches .info) then
      let fields :=
        s!"wire\t{Linger.Session.Wire.protocol}\nhandoff\t{Linger.Session.Handoff.version}\n"
      for m in [Linger.Session.Wire.Msg.infoReply fields.toUTF8.toList, .done] do
        writeAll asker (ByteArray.mk (Linger.Session.Wire.encode m).toArray)
    let asked : Linger.Session.Wire.Msg → Option (List UInt8)
      | .upgrade exe => some exe
      | _ => none
    let some exe := msgs.findSome? asked | continue
    let (st, _) := M.step st (.connected asker.toNat)
    let (st, _) := M.step st (.msg asker.toNat (.upgrade exe))
    let world : Linger.Session.Handoff.World :=
      { listenFd := listener.toNat, ptyFd := master.toNat, childPid := program.toNat,
        signals := (sigRead.toNat, sigWrite.toNat), locks := locks.map (·.toUInt64.toNat),
        conns := [{ fd := asker.toNat, owed := [], closeBy := none }],
        ptyIn := "owed\n".toUTF8.toList, login := false, asker := asker.toNat }
    let some handoff := M.save st world | return 3
    let path := s!"{dir}/logs/{id}.handoff"
    IO.FS.writeBinFile path handoff.toByteArray
    execImage (String.fromUTF8! exe.toByteArray) #["__upgraded", id, path, toString program]
        ((P.kept world).map UInt32.ofNat).toArray
  return 3

/-- Send a daemon, on the connection `fd`, bytes that begin no frame, their length one no payload
has, for which it closes the connection, and say whether the connection then closed: every process
that holds the daemon's end of it has let go of it. -/
private def closesOn (fd : UInt32) : IO Bool := do
  writeAll fd (ByteArray.mk (Array.replicate 5 0xFF))
  await "the connection that sent what is no frame to close" do
      if (← poll #[fd] #[POLLIN] 0)[0]! == 0 then
        return false
      match ← (read fd 65536).toBaseIO with
      | .ok (some _) =>
        return false
      | _ =>
        return true

/-- What a check has of a daemon of a linger up to step 606 (`handingDaemon`), once it was asked to
upgrade. -/
private structure Handing where
  /-- The pid of the daemon, and of each image it becomes. -/
  daemon : UInt32
  /-- Its program's pid. -/
  program : UInt32
  /-- What the connection that asked heard, as `askUpgrade` gives it. -/
  answer : Option String
  /-- Whether that connection, once told that the upgrade is done, closes as the session closes it
  (`closesOn`). -/
  closes : Bool
  /-- The daemon's exit status, waited for under the hang guard. -/
  ended : IO (Option UInt32)

/-- Run `f` beside the daemon of the session `name`, one of a linger up to step 606
(`handingDaemon`), its log its session's, with its pid, its program's and a wait for its end under
the hang guard, and then end the session and the daemon. -/
private def besideFormer {α : Type} (e : Env) (name : String)
    (f : UInt32 → UInt32 → IO (Option UInt32) → IO α) : IO α := do
  for sub in ["logs", ".locks"] do
    makeClosed s!"{e.dir}/{sub}"
  let ready := s!"{e.dir}/{name}.ready"
  let server ←
    launch
        (spawnGuarded
          { cmd := "/bin/sh",
            args :=
              #["-c", "log=$1; shift; exec \"$@\" 2>> \"$log\"", "sh", s!"{e.dir}/logs/{name}.log",
                (← IO.appPath).toString, "--handing-daemon", e.dir, name],
            env := e.procEnv, stdin := .null, stdout := .null, stderr := .null })
  try
    unless ← await s!"{ready} to name a program" (System.FilePath.pathExists ready) do
      throw (IO.userError s!"the older daemon of {name} did not become ready")
    let some program :=
      (←
          readText
              ready).trimAscii.toString.toNat? | throw (IO.userError s!"{ready} names no program")
    f server.pid (UInt32.ofNat program) (awaitProcess server s!"the older daemon of {name} to end")
  finally
    e.killAll #[name]
    reapOrKill server 0

/-- Run `f` once the daemon of the session `name`, one of a linger up to step 606 (`besideFormer`),
was asked to upgrade to `target`. -/
private def besideHanding {α : Type} (e : Env) (name target : String) (f : Handing → IO α) : IO α :=
  besideFormer e name fun daemon program ended => do
    let closes ← IO.mkRef false
    let answer ←
      askUpgrade s!"{e.dir}/{name}.sock" target (done := fun fd => do
          closes.set (← closesOn fd))
    f { daemon, program, answer, closes := ← closes.get, ended }

/-- A daemon of a linger up to step 606 hands its session over to this one (`handingDaemon`): the
image it becomes, the same process, holds the session, its program its child and the same process,
gives the program what the daemon still owed it and what is typed at the session's keyboard, which
the image makes, and starts a worker that serves the session, which
answers the connection that asked and closes it when the session does, which the image holds no
more; the handoff goes, and so does the final screen an earlier session left under its ID, which an
older linger that began the session did not remove. A kill then ends the program, the session and
the daemon. -/
private def handedOver (e : Env) (next : String) : IO Unit := do
  let name := "handed"
  let earlier := s!"{e.dir}/{name}.final"
  IO.FS.writeFile earlier "an earlier session's final screen"
  besideHanding e name next fun older => do
      let holder ← e.holderPid name
      let worker ← e.daemonPid name
      let images := (← imageOf older.daemon, ← imageOf (worker.getD 0))
      let (sendRc, _, _) ← e.cli #["send", name, "carried\n"]
      let line ← e.line name
      writeAll line "typed\n".toUTF8
      close line
      let shown ← ["owed", "carried", "typed"].allM (e.awaitCapture name)
      let left ←
        [s!"{e.dir}/logs/{name}.handoff", earlier].filterM fun (path : String) =>
            System.FilePath.pathExists path
      expect
          (older.answer.isNone && older.closes && holder == some older.daemon && worker.isSome &&
            worker != holder &&
            images.1.all (· == next) &&
            images.2.all (· == next) &&
            (← e.info name "pid") == some (toString older.program) &&
            (← e.info name "build") == some (toString Linger.Session.Build.number) &&
            sendRc == 0 &&
            shown &&
            left.isEmpty)
          s!"a daemon of a linger up to step 606 hands its session over: the image it becomes holds \
            the session's program, its child, gives it the input still owed to it and what is \
            typed at its keyboard, and starts a worker that serves the session, which alone holds \
            the connection that asked, and the handoff and an earlier session's final screen go \
            ({older.answer}, closed \
            {older.closes}; daemon {older.daemon}, holder {holder}, worker {worker}, {images}; send \
            {sendRc}, shown {shown}, left {left})"
      let (killRc, _, _) ← e.cli #["kill", name]
      let programGone ← await s!"the program of {name} to end" (hasEnded older.program)
      let ended ← older.ended
      expect (killRc == 0 && programGone && ended == some 0)
          s!"a kill then ends the program, the session and the daemon ({killRc}, {programGone}, \
            {ended})"

/-- A send to a session that has no keyboard, as one of a daemon of a linger up to step 606 has none,
hands that daemon over to its own binary, which makes one, and types there. -/
private def handedToSend (e : Env) : IO Unit := do
  let name := "handed-sent"
  besideFormer e name fun daemon program _ => do
      let keyless := !(← System.FilePath.pathExists s!"{e.dir}/{name}.keys")
      let (sendRc, _, sendErr) ← e.cli #["send", name, "sent\n"]
      let shown ← ["owed", "sent"].allM (e.awaitCapture name)
      expect
          (keyless && sendRc == 0 && shown && (← e.holderPid name) == some daemon &&
            (← e.info name "pid") == some (toString program) &&
            (← e.info name "build") == some (toString Linger.Session.Build.number))
          s!"a send to a session of a daemon of a linger up to step 606, which has no keyboard, \
            hands the daemon over to its own binary, which makes one, and types there ({sendRc}: \
            {sendErr.trimAscii}; {← e.info name "build"})"

/-- An image that cannot take over the signal pipe a daemon of a linger up to step 606 handed it,
here because its target closed the pipe before it ran linger, says so and hears signals on a pipe of
its own: a stop signal then saves the session, and a program that ended during the upgrade, before
the image installed its handlers, ends the session, though the shell that is the target may have
reaped it, and with it how it ended. -/
private def handedUnpiped (e : Env) (next : String) : IO Unit := do
  let target ← before e "unpiping" next "__upgraded" closePipes
  besideHanding e "stopped" target fun older => do
      let sent ← signalChild older.daemon 15
      let ended ← older.ended
      let record ← endOf e "stopped"
      let told := has (← e.log "stopped") "could not be taken over"
      expect (older.answer.isNone && told && sent && ended == some 0 && record == some (.saved 15))
          s!"an image that cannot take over the signal pipe an older daemon handed it says so and \
            hears a stop signal on a pipe of its own, which saves the session ({older.answer}, \
            {told}, {ended}, {repr record})"
  let target ←
    before e "unpiping-ending" next "__upgraded"
        (closePipes ++ "; for a; do pid=$a; done; " ++ endFirst "\"$pid\"")
  besideHanding e "ended" target fun older => do
      let ended ← older.ended
      let record ← endOf e "ended"
      let told := has (← e.log "ended") "could not be taken over"
      expect (told && ended == some 0 && record matches some (.ended _))
          s!"an image that cannot take over that signal pipe asks at once whether its program ended, \
            so a program that ended during the upgrade ends the session ({older.answer}, {told}, \
            {ended}, {repr record})"

/-- A handoff of a daemon of a linger up to step 606 that does not load, here emptied as the image
starts, stops the session's program and keeps the session to resume, saying so of a session whose
name cannot be read, as when the names table is behind a link: its record says that it runs, never
that it ended, its sockets' files are gone and its checkpoint kept, so that it lists as resumable.
-/
private def handedUnloaded (e : Env) (next : String) : IO Unit := do
  let name := "unloaded"
  let names := s!"{e.dir}/names"
  let namesAside := s!"{e.dir}/names.aside"
  let target ←
    before e "empties" next "__upgraded"
        (": > \"$3\"; " ++
          s!"mkdir -p '{names}' && mv '{names}' '{namesAside}' && ln -s '{namesAside}' '{names}'")
  let (answer, program, ended) ←
    try
      besideHanding e name target fun older => do
          return (older.answer, older.program, ← older.ended)
    finally
      if ← System.FilePath.pathExists namesAside then
        discard <| (IO.FS.removeFile names).toBaseIO
        IO.FS.rename namesAside names
  let programGone ← await s!"the program of {name} to end" (hasEnded program)
  let record ← endOf e name
  let sockets ←
    ["sock", "keys", "notify"].map (s!"{e.dir}/{name}.{·}") |>.filterM fun (path : String) =>
        System.FilePath.pathExists path
  let told := has (← e.log name) "session '?': the handoff"
  expect
      (answer == some "the connection closed" && ended == some 0 && programGone &&
        record matches some (.running _) &&
        sockets.isEmpty &&
        told &&
        (← System.FilePath.pathExists s!"{e.dir}/{name}.ckpt") &&
        (← e.state name) == .resumable)
      s!"a handoff that does not load stops the session's program and keeps the session to resume, \
        though its name cannot be read, its record saying that it runs, its sockets' files gone and \
        its checkpoint kept ({answer}, {ended}, {repr record}, left {sockets}, told {told})"

/-- An image that cannot take the daemon lock of a session a daemon of a linger up to step 606
handed it, here a directory where its file was, serves without it, saying so, and a stop signal then
saves the session as it saves any. -/
private def handedLockless (e : Env) (next : String) : IO Unit := do
  let name := "lockless"
  let lock := s!"{e.dir}/.locks/{name}.daemon"
  let target ← before e "blocks" next "__upgraded" s!"rm -f '{lock}'; mkdir '{lock}'"
  besideHanding e name target fun older => do
      discard <| (IO.FS.removeDir lock).toBaseIO
      let (sendRc, _, _) ← e.cli #["send", name, "unlocked\n"]
      let shown ← e.awaitCapture name "unlocked"
      let told := has (← e.log name) "taking the daemon lock"
      let sent ← signalChild older.daemon 15
      let ended ← older.ended
      let record ← endOf e name
      expect
          (older.answer.isNone && sendRc == 0 && shown && told && sent && ended == some 0 &&
            record == some (.saved 15))
          s!"an image that cannot take the daemon lock serves without it, saying so, and a stop \
            signal then saves the session ({older.answer}, send {sendRc}, shown {shown}, told \
            {told}, {ended}, {repr record})"

/-- A daemon that ran an upgrade's probe still hears its program end, which it hears through its
signal pipe alone (`Os.Shell.signalPipe`), its terminal's end of file ending nothing: a target that
answers its probe with a failure is refused and the daemon serves on, and once the program then
exits 3, the daemon ends, and the end record and `ls` say how the program ended. -/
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

/-- The access and modification times of the entry at `path`, in whole seconds, or `none` when it
names nothing. -/
private def timesOf (path : String) : IO (Option (Int × Int)) := do
  try
    let info ← System.FilePath.metadata path
    return some (info.accessed.sec, info.modified.sec)
  catch _ =>
    return none

/-- A new image refreshes the times of the files its daemon keeps where a cleaner may clean, its
sockets and its locks, in its first poll round (`files_outlast_cleaners`): the suite sets the times
of each of the six files the session's process lists a day back, and reads them so, and once the
session's daemon has moved onto `next`, each file's times are the upgrade's or later. -/
private def refreshChecks (e : Env) (next : String) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "refresh", "/bin/cat"]
    let files := Linger.Session.process.refreshed e.dir e.dir "refresh"
    let dayAgo := (← realtimeS).toNat - 86400
    let ago : Int := dayAgo
    let mut backdated := files.length == 6
    for path in files do
      let set ← setTimes path (some dayAgo)
      backdated := backdated && set && (← timesOf path) == some (ago, ago)
    let before : Int := (← realtimeS).toNat
    let answer ← askUpgrade s!"{e.dir}/refresh.sock" next
    let fresh ←
      await "the new image to refresh its files' times" do
          files.allM fun path => do
              return (← timesOf path).any fun (accessed, modified) =>
                  accessed ≥ before && modified ≥ before
    expect (startRc == 0 && backdated && answer.isNone && fresh)
        s!"a new image refreshes the times of its daemon's sockets and locks, set a day back, in its \
          first round ({files}, {answer})"
  finally
    e.killAll #["refresh"]

/-- An upgrade asked while a connection that reads none of its answers holds requests is refused,
not left to wait: the daemon releases nothing of a connection while the replies and notices its
outbox holds pass `outbufCap` (`Outbox.reads`), and the packed session carries no message a framer
holds (`upgradeBlocked`). The connection writes, in one write, `history` requests whose answers come
to twice the cap, and reads none until the upgrade is answered; an ordinary client's keys, sent
then, reach the program, which writes them to a file; and once the connection reads it hears every
answer, from the same daemon on the same image, its program running on. -/
private def unreadUpgrade (e : Env) (next : String) : IO Unit := do
  let keys := s!"{e.dir}/unread.typed"
  let socket := s!"{e.dir}/unread.sock"
  -- each answer holds the whole history, some fifty kilobytes of it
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
      -- the program has printed its history once an answer holds its last line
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

/-- The window title a terminal shows once it has been written `out`: the last one set in it. -/
def titleOf (out : ByteArray) : String := ((Terminal.Vt.Vt.init 80 24).feed out.toList).windowTitle

/-- The frames `bytes` holds from its start, each its tag and its bytes, as the wire lays a frame
out (`Wire.encode`): the tag, the length of the payload in four bytes, least significant first, and
the payload. A frame that the end of `bytes` cuts short is left out. -/
private def framesOf (bytes : ByteArray) : List (UInt8 × ByteArray) :=
  Id.run do
    let mut frames : List (UInt8 × ByteArray) := []
    let mut pos := 0
    -- a frame takes five bytes at least
    for _ in [0:bytes.size / 5] do
      if bytes.size < pos + 5 then
        break
      let len := (List.range 4).foldr (fun k n => n * 256 + (bytes.get! (pos + 1 + k)).toNat) 0
      if bytes.size < pos + 5 + len then
        break
      frames := frames ++ [(bytes.get! pos, bytes.extract pos (pos + 5 + len))]
      pos := pos + 5 + len
    return frames

/-- Whether a client of protocol level 8 that read the frames `frames` was shown output that holds
`text` after its session told that its last save failed and then that none failed and none is
late: such a client knows no tag of level 9, so it skips each frame of the tag of `Wire.Msg.saving`
whole, by its length, as it skips any frame of a tag it does not know (`Wire.Msg.unknown`), and
decodes each other frame as this version decodes it. What each skipped frame told is the check's
reading, which the client does not make. -/
private def shownAsLevel8 (frames : List (UInt8 × ByteArray)) (text : String) : Bool :=
  let skipped := (Linger.Session.Wire.encode (.saving false false)).head!
  let (_, _, after) :=
    frames.foldl (init := (false, false, ByteArray.empty))
      fun (failed, cleared, after) (tag, raw) =>
      match tag == skipped, cleared, (({} : Linger.Session.Wire.Decoder).feed raw.toList).2 with
      | true, _, [.saving f l] => (failed || f, cleared || (failed && !f && !l), after)
      | false, true, [.output bytes] => (failed, cleared, after ++ ByteArray.mk bytes.toArray)
      | _, _, _ => (failed, cleared, after)
  hasText after text

/-- An attached client's title tells what its session tells of its saves, across an upgrade too
(`saves_shown`): each new image saves the session it takes up, and an upgrade waits for no save but
one under way (`unsavedUpgrade`). While the session's checkpoint's temporary file is a directory,
which the save's write cannot open, an upgrade goes and its image's save fails: the attached
client's title says `(save failed)`, and so does that of a client that attaches then, told as it
attaches. Once the directory is gone, the next image's save lands, and it tells each attached client
that the session's saves keep up: the client's title says nothing of saves, and a client of protocol
level 8, which knows no tag of level 9, skips the frame that tells it whole and stays attached,
shown the session's output after it (`shownAsLevel8`). Then the next image's save goes into a FIFO
that nothing reads, as into a disk that holds it up: the title says `(save late)` until the save,
which waits in its open of the FIFO by then (`awaitOpen`), lands, once the FIFO is read
(`readFifo`), and then nothing of saves. -/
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
  -- the client of level 8: attached as a client attaches, read-only and with no size
  let older ←
    match ← unixConnect socket with
    | .ok fd =>
      pure (some fd)
    | .error _ =>
      pure none
  let heard ← IO.mkRef ByteArray.empty
  let cut ← IO.mkRef false
  let pull : IO Unit := do
    let some fd := older | cut.set true
    try
      let (bytes, ended) ← drainUntilEnd fd 200
      heard.modify (· ++ bytes)
      if ended then
        cut.set true
    catch _ =>
      cut.set true
  try
    let drawn ←
      client.awaitText seen (hasBytes · Terminal.Render.syncEnd) (what :=
          s!"the attach of {name} to draw")
    if let some fd := older then
      writeAll fd (ByteArray.mk (Linger.Session.Wire.encode (.attach .readOnly 0 0)).toArray)
    let olderIn ←
      await s!"a client of level 8 to be told the saves of {name} as it attaches" do
          pull
          return (← cut.get) ||
              (framesOf (← heard.get)).any fun (tag, _) =>
                tag == (Linger.Session.Wire.encode (.saving false false)).head!
    let made ←
      await s!"a directory to take the place of {tmp}" do
          match ← (IO.FS.createDir tmp).toBaseIO with
          | .ok () =>
            return true
          | .error _ =>
            return false
    let unsaved ← askUpgrade socket next
    let failed ← titled "(save failed)" s!"the title of {name} to say that its save failed"
    expect
        (startRc == 0 && daemon.isSome && drawn && older.isSome && olderIn && made &&
          unsaved.isNone &&
          failed)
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
    -- a title that never said so has nothing to stop saying
    let clear ←
      if failed then
        untitled s!"the title of {name} to say nothing of saves once one landed"
      else
        pure false
    expect (removed && upgraded.isNone && image.all (· == next) && kept == daemon && clear)
        s!"once a new image's save lands, it tells the attached client, whose title says nothing of \
          saves ({upgraded}; title {(← title)})"
    let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
    let shown ←
      await s!"a client of level 8 to be shown the output after the save that landed" do
          pull
          return (← cut.get) || shownAsLevel8 (framesOf (← heard.get)) "go"
    let frames := framesOf (← heard.get)
    expect (sendRc == 0 && shown && !(← cut.get))
        s!"a client of protocol level 8 attached across the upgrade skips the frame that tells \
          it the session's saves keep up, whose tag it does not know, and stays attached, shown \
          the output after it ({frames.length} frames, tags {(frames.map (·.1)).eraseDups}, \
          cut={← cut.get})"
    let fifoMade ←
      await s!"a FIFO to take the place of {tmp}" do
          return (← IO.Process.output { cmd := "mkfifo", args := #[tmp] }).exitCode == 0
    let held ← askUpgrade socket next
    let late ← titled "(save late)" s!"the title of {name} to say that its save is late"
    expect (fifoMade && held.isNone && late)
        s!"while the disk holds up the save of an upgrade's new image, an attached client's title \
          says that the save is late ({held}; title {(← title)})"
    -- a save that has yet to open the FIFO would open a file in its place once it is moved aside,
    -- and the reader would wait for good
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
    if let some fd := older then
      close fd
    freeFifo tmp
    discard <| (IO.FS.removeDir tmp).toBaseIO
    e.killAll #[name]

/-- A target for an upgrade of the session `name` that runs `next`, and the file it writes to once
`next` answered which formats it reads. -/
private def telling (e : Env) (name next : String) : IO (String × String) := do
  let target := s!"{e.dir}/{name}-linger"
  let probed := s!"{e.dir}/{name}.probed"
  writeProgram target
      ("#!/bin/bash\ncase \" $* \" in\n" ++
        s!"*' __handoff-formats '*) {shellQuote next} \"$@\" && echo answered >> {shellQuote probed}; exit ;;\n" ++
        s!"esac\nexec {shellQuote next} \"$@\"\n")
  return (target, probed)

/-- An upgrade waits for a write of the session's under way: the exec that replaces an image ends
each of its threads first, and one that waits on a disk ends only once its write does. The save the
last detach asks goes into a FIFO that nothing reads, as into a disk that holds it up. An upgrade
asked then goes once the FIFO is read, and until it does the image that ran serves the session on,
however often it is asked for something once the new binary answered which formats it reads. -/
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
    -- a save that has yet to open the FIFO would open a file in its place once it is moved aside,
    -- and the reader would wait for good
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

/-- An upgrade that waited for a write goes on as soon as that write ends, however quiet the session
is and though the write's end tells the session nothing: the record the program's bell asks goes
into a FIFO that nothing reads (`plantFifo`), and once it is read the upgrade is answered before
the session's next save, the one thing left to wake its daemon (`State.nextTick`), falls due: that
is `ckptIntervalMs` after the session asked its last, which it did after the check began it, so the
answer comes sooner than `ckptIntervalMs` after the check began the session. The checkpoint's time
does not tell: the image the upgrade starts saves as it takes the session up, before it answers,
and that save may land before a check looks. -/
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
    -- the daemon hears of the answer before the write ends
    let served ← (List.range 5).mapM fun _ => return (← e.info name "asks") == some "true"
    -- a write that has yet to open the FIFO would open a file in its place once it is moved aside,
    -- and the reader would wait for good
    let writes := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
    let waited := !(← IO.hasFinished asked)
    let read ← readFifo tmp tmp
    let answer ← IO.ofExcept (← IO.wait asked)
    -- the session's next save falls due `ckptIntervalMs` after it asked its last, after `began`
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

/-- A kill that waits for its session's program, here one that ignores the hang-up, goes on waiting
across an upgrade: the session's holder counts what kills asked, so the next kill ends the program
by force (`stops_exactly`), and both answer that it is done. -/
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

/-- The upgrade suite. Every group but the upgrades of the suite's directory runs in a directory of
its own (`Env.apart`), since a listing there asks every session of its directory, beside the others
(`together`): the hand-overs, one of them of a stopped daemon, which waits out a daemon stopped for
a while; the upgrades that change their directory, their target or their program beneath a daemon;
and those of a daemon of a linger up to step 606. -/
def run : IO UInt32 :=
  Env.suite "upgrade" fun e => do
    let next := s!"{e.dir}/linger-next"
    discard <| IO.Process.output { cmd := "cp", args := #[e.bin, next] }
    together
        [upgradeChecks e next, handoverChecks (← e.apart "handover"),
          stoppedHandover (← e.apart "stopped"), unpipedUpgrade (← e.apart "unpiped") next,
          failedImage (← e.apart "failed") next, cutUpgrade (← e.apart "cut") next,
          repaintUpgrade (← e.apart "string") next, keptChecks (← e.apart "kept") next,
          refreshChecks (← e.apart "refresh") next, unreadUpgrade (← e.apart "unread") next,
          probedEnd (← e.apart "probed"), savesShown (← e.apart "saves") next,
          unsavedUpgrade (← e.apart "unsaved") next,
          unrecordedUpgrade (← e.apart "unrecorded") next, killedChecks (← e.apart "killed") next,
          handedOver (← e.apart "handed") next, handedToSend (← e.apart "handed-sent"),
          handedUnpiped (← e.apart "handed-unpiped") next,
          handedUnloaded (← e.apart "handed-unloaded") next,
          handedLockless (← e.apart "handed-lockless") next]

end Linger.Session.Suites.Upgrade
