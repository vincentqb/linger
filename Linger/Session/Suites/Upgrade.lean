module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Build
import Linger.Session.CoreCode.Handoff
import Linger.Session.CoreCode.Process
import Linger.Session.CoreCode.Wire
import Linger.Session.WorldCode.Daemon.Loop

public section

/-! # Linger.Session.Suites.Upgrade — a session moves onto a new binary, its program running on

A daemon asked to upgrade (`Wire.Msg.upgrade`), as a command that hands it over asks it, replaces
its own image with the binary named, in place, by an exec that keeps the daemon's process, its
program and its descriptors (`Os.Exec.Keeps`), and the new image resumes from the handoff
(`upgrade_continues`). The program sees nothing: the suite's program reports, every tenth of a
second, a counter, its parent and its terminal, and the client attached across the upgrade
receives every line once, in order, from the same parent on the same terminal; a waiter keeps
waiting and hears the real ending; keystrokes reach a program after it as before. The upgrade's
target is a second copy of the built binary, so the daemon's image is seen to change. A target
that names no format this version writes, cannot be run, or fails leaves the daemon serving, as it
was (`upgrade_continues`), as does one that names it but, asked before the exec whether it takes
the handoff written for it, does not answer yes, though the suite's would end the program if it
ran, as does one that names it but leaves a child in the background holding its output, which ends
with it once its probe's time has passed (`probeMs`), and as does one whose probe prints more than
an answer holds (`Upgrade.answerCap`), asked which formats it reads or whether it takes the
handoff, which is killed with its group as soon as its output passes the cap; an upgrade asked
while another connection's framer holds requests it read waits, without refusing, until the
rounds have released them, and every request is answered, by the image that read it or by the one
after it; one asked while a connection that reads none of its answers holds requests past its cap,
which the rounds do not release, is refused, an ordinary client's keys reaching the program then,
and that connection, once it reads, hears every answer; and one asked while a connection has sent
part of a frame, which its framer holds and the handoff does not carry, is refused, and the daemon
keeps its image and the part, which the rest of the frame completes.

An upgrade loses no session to what linger looks at once its exec is near or past: a handoff that
cannot be written, in a logs directory linger refuses as it would a full disk, is refused, and the
daemon serves on; an upgraded image derives the session's paths with no second look at a directory
that changed since, serves the session and removes its sockets' files as it ends; a handoff that
does not load stops the session's program and keeps the session to resume, though the session's name
cannot be read; and an image that cannot take the daemon lock serves without it, and a stop signal
then saves the session. A daemon hands its session over between any two bytes its program writes:
within a control sequence, a character, a title and a string that goes to clients as it comes, each
of which the program ends once the new image serves it, and the session and its clients show what
they would of one no upgrade moved. Only a client's repaint that waits for the program to end a
string keeps it, until the string has ended. An upgrade whose handoff the disk holds up past the
replace fence's wait is refused once that wait has passed, and the daemon serves on, refusing every
upgrade until the handoff lands, which it then removes. An attached client's title says when the
session's last save failed and when the one that runs is late, a client that attaches then says so
too, and a new image tells each attached client what the save it landed changed, which a client of
protocol level 8 skips and stays attached.

A command that must speak a session's wire (`Api.Act.needsWire`), by a binary of a higher build,
hands the daemon over to that binary first (`upgrade_continues`): an attach in either mode, a send
of text or of standard input, and a rename. The suite makes a binary of build 0 by rewriting the
digits of the built binary's stamp in a copy (`copyAsBuild`), and that copy starts the sessions: an
attach by the built binary hands its daemon over, in the same process, the program keeping its pid
and a client attached across it every line, and so do a read-only attach, a send and a rename, even
of a daemon stopped for a while; an attach by an equal build or a lower one, `ls`, `capture`,
`detach`, `resize` and `kill` leave the daemon as it is; and a daemon that refuses, here because its
program reads none of what it was sent, serves on as it was, while the attach says why on one line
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
  "i=0; while :; do i=$((i+1)); echo \"tick:$i:$(ps -o ppid= -p $$ | tr -d ' '):$(tty)\"; " ++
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
the daemon over asks it: `some why` for a refusal, `none` for `done`, and `some ""` for no answer
within `ms`, the hang guard unless the daemon is to take longer. -/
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
linker signed it. Whether `src` held a stamp with room for `build`'s digits. -/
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

/-- A send by a higher build to a session whose daemon is stopped for longer than a listing's
provisional window, and well within the hang bound, hands the session over and delivers once its
daemon answers again: a command waits for a silent daemon's `info` answer and for its handover up
to the hang bound or longer (`patient`), and refuses only one that does not answer by then. A copy
of build 0 starts the session (`copyAsBuild`). -/
def stoppedHandover (e : Env) : IO Unit := do
  let name := "slow-up"
  try
    let older := s!"{e.dir}/linger-older"
    let stamped ← copyAsBuild e.bin older 0
    let started ← runAs e older #["start", name, "/bin/cat"]
    let some held ←
      e.whileDaemonStopped name stopMs
          (e.cli #["send", name, "carried\n"]) | expect false s!"no daemon answered for {name}"
    let (rc, _, err) := held.result
    let built := toString Linger.Session.Build.number
    let handed ←
      await s!"{name}'s daemon to report build {built}" do
          return (← e.info name "build") == some built
    let delivered ←
      await s!"capture of {name} to show what was sent" do
          return has (← e.out #["capture", name]) "carried"
    expect
        (stamped && started.any (·.1 == 0) && held.taken && held.released && held.outlasted &&
          rc == 0 &&
          handed &&
          delivered)
        s!"a send by a higher build waits for a session whose daemon is stopped for a while, and \
          hands it over and delivers once its daemon answers ({held.taken} {held.released} \
          {held.outlasted} {rc}: {err.trimAscii}; {← e.info name "build"})"
  finally
    e.killAll #[name]

/-- An upgrade of each session of this directory, and one asked with each target that does not take
the handoff, whose target is `next`, a second copy of the built binary. -/
private def upgradeChecks (e : Env) (next : String) : IO Unit := do
  -- the program titles its window, which the session keeps across the upgrade
  let (startRc, _, _) ←
    e.cli #["start", "u", "/bin/sh", "-c", "printf '\\033]2;carried over\\007'; " ++ ticker]
  let (catRc, _, _) ← e.cli #["start", "c", "/bin/cat"]
  let labelRc : UInt32 := 0
  let pidBefore ← e.info "u" "pid"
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
  -- a final screen under c's ID is an earlier session's, which an older linger that started
  -- c did not remove
  let earlierFinal := s!"{e.dir}/c.final"
  IO.FS.writeFile earlierFinal "an earlier session's final screen"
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
      (daemonBefore.isSome && parents == [toString (daemonBefore.getD 0)] &&
        (← e.daemonPid "u") == daemonBefore &&
        (← e.info "u" "pid") == pidBefore)
      s!"the program keeps its pid and its parent, the daemon, whose pid stays its own \
          ({parents})"
  let terminals := (shown.map (·.2.2)).eraseDups
  expect (terminals.length == 1 && terminals.all (·.startsWith "/dev/"))
      s!"the program keeps its terminal ({terminals})"
  let image ← imageOf (daemonBefore.getD 0)
  expectMeasured image.isSome (image.all (· == next)) s!"the daemon runs the binary named ({image})"
  expect (!(← System.FilePath.pathExists s!"{e.dir}/logs/u.handoff"))
      "the new image removes the handoff it took"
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
  let removed ←
    await "the daemon of c to remove the final screen an earlier session left" do
        return !(← System.FilePath.pathExists earlierFinal)
  expect removed
      "a daemon that takes an upgraded session over removes the final screen an earlier \
          session left under its ID"
  expect
      ((← client.ending 0).isNone && !hasText (← seen.get) "ended" && !hasText (← seen.get) "lost")
      "the attached client is not told the session ended, and stays attached"
  expect ((← waitProcess waiter 0).isNone) "a waiter keeps waiting across the upgrade"
  -- targets that do not take the handoff leave the daemon serving, as it was
  let refuses := s!"{e.dir}/refuses"
  IO.FS.writeFile refuses "#!/bin/sh\necho 99\n"
  let fails := s!"{e.dir}/fails"
  IO.FS.writeFile fails "#!/bin/sh\nexit 1\n"
  for script in [refuses, fails] do
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", script] }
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
  -- a target that names this format but does not take the handoff written for it, or does not
  -- know the question, as an older linger does not, is refused before the exec: run as the
  -- upgraded image, each would end the program
  let takeless (answer : String) : String :=
    "#!/bin/sh\ncase \" $* \" in\n" ++ s!"*' __handoff-takes '*) {answer} ;;\n" ++
      "*' __upgraded '*) for a; do pid=$a; done; kill -9 \"$pid\" ;;\n" ++
      s!"*) exec '{next}' \"$@\" ;;\nesac\n"
  let declines := s!"{e.dir}/declines"
  IO.FS.writeFile declines (takeless "echo no")
  let unasked := s!"{e.dir}/unasked"
  IO.FS.writeFile unasked (takeless "echo 'linger: unknown command' >&2; exit 2")
  let mut declined : List (Option String) := []
  for script in [declines, unasked] do
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", script] }
    declined := declined ++ [← askUpgrade socket script]
  let since := (ticks (String.fromUTF8? (← seen.get) |>.getD "")).getLast?.map (·.1)
  let running ←
    client.awaitText seen (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ (since.getD 0) + 5)
  expect
      (declined.all (·.any (fun why => has why "take" && has why "keeps running")) && running &&
        consecutive ((ticks (String.fromUTF8? (← seen.get) |>.getD "")).map (·.1)) &&
        (← e.info "u" "pid") == pidBefore &&
        (← e.daemonPid "u") == daemonBefore &&
        (← imageOf (daemonBefore.getD 0)).all (· == next) &&
        !(← System.FilePath.pathExists s!"{e.dir}/logs/u.handoff"))
      s!"a target that names this format but does not answer that it takes the handoff is \
          refused before the exec, its handoff removed, and the program runs on ({declined})"
  -- a target that names this format but leaves a child in the background holding its output,
  -- which a probe's answer ends only once its output does, is refused once its probe's time
  -- (`probeMs`) has passed, the child ending with it, and the program runs on: the daemon waits
  -- for its probe that long, and as long again to reap it, so its refusal comes within the hang
  -- guard after that time
  let heldBy := s!"{e.dir}/holds.child"
  let holds := s!"{e.dir}/holds"
  IO.FS.writeFile holds
      ("#!/bin/sh\ncase \" $* \" in\n" ++
        s!"*' __handoff-formats '*) '{next}' __handoff-formats; " ++
        s!"sleep 600 & echo $! > '{heldBy}' ;;\n" ++
        "*' __handoff-takes '*) echo no ;;\n" ++
        "*' __upgraded '*) for a; do pid=$a; done; kill -9 \"$pid\" ;;\n" ++
        s!"*) exec '{next}' \"$@\" ;;\nesac\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", holds] }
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
        (← imageOf (daemonBefore.getD 0)).all (· == next) &&
        !(← System.FilePath.pathExists s!"{e.dir}/logs/u.handoff"))
      s!"a target that names this format but leaves a child holding its output is refused once \
          its probe's time has passed, the child ending with it, and the program runs on ({held}, \
          after {tookMs} ms; child {child})"
  -- a target whose probe prints more than an answer holds (`Upgrade.answerCap`), here eight
  -- times as much of an answer well formed but for its length, which a child in the background
  -- holds open, is refused as soon as its output passes the cap, long before its probe's time
  -- has passed, and killed with its group, the child ending with it, whether it is asked which
  -- formats it reads or, naming this one, whether it takes the handoff, which the daemon then
  -- removes; the program runs on
  let cap := Linger.Session.process.answerCap
  let floods (formats takes : String) : String :=
    "#!/bin/sh\ncase \" $* \" in\n" ++ s!"*' __handoff-formats '*) {formats} ;;\n" ++
      s!"*' __handoff-takes '*) {takes} ;;\n" ++
      "*' __upgraded '*) for a; do pid=$a; done; kill -9 \"$pid\" ;;\n" ++
      s!"*) exec '{next}' \"$@\" ;;\nesac\n"
  let flood (line heldBy : String) : String :=
    s!"sleep 600 & echo $! > '{heldBy}'; yes {line} | head -c {8 * cap}; wait"
  let formatsChild := s!"{e.dir}/floods-formats.child"
  let floodsFormats := s!"{e.dir}/floods-formats"
  IO.FS.writeFile floodsFormats (floods (flood "4" formatsChild) "echo no")
  let takesChild := s!"{e.dir}/floods-takes.child"
  let floodsTakes := s!"{e.dir}/floods-takes"
  IO.FS.writeFile floodsTakes (floods s!"exec '{next}' __handoff-formats" (flood "yes" takesChild))
  let mut flooded : List (Option String × Nat × Option Nat × Bool) := []
  for (script, heldBy) in [(floodsFormats, formatsChild), (floodsTakes, takesChild)] do
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", script] }
    let askedAt ← monotonicMs
    let why ← askUpgrade socket script (probeMs + hangMs)
    let tookMs := (← monotonicMs) - askedAt
    let child := (← readText heldBy).trimAscii.toString.toNat?
    let ended ←
      match child with
      | some pid =>
        let ended ← await "the flooding probe's child to end" (return !(← alive (UInt32.ofNat pid)))
        unless ended do
          discard <| e.signalOwn (UInt32.ofNat pid) 9
        pure ended
      | none =>
        pure false
    flooded := flooded ++ [(why, tookMs, child, ended)]
  let since := (ticks (String.fromUTF8? (← seen.get) |>.getD "")).getLast?.map (·.1)
  let runsOn ←
    client.awaitText seen (ms := hangMs) fun b =>
        (ticks (String.fromUTF8? b |>.getD "")).any (·.1 ≥ (since.getD 0) + 5)
  let pastCap :=
    ["", " when asked whether it takes the session's handoff"].map fun question =>
      s!"printed more than {cap} bytes{question}, so the session keeps running"
  -- a claim about time: a refusal that waited out the probe's time comes `probeMs` after the
  -- probe began, after the request that `tookMs` runs from, so the bound catches it under any
  -- load, and fails only a host that takes as long over the whole request as the daemon waits
  -- for one probe
  expect
      ((flooded.zip pastCap).all
          (fun ((why, tookMs, _, ended), refusal) =>
            why.any (has · refusal) && tookMs < probeMs && ended) &&
        flooded.length == pastCap.length &&
        runsOn &&
        consecutive ((ticks (String.fromUTF8? (← seen.get) |>.getD "")).map (·.1)) &&
        (← e.info "u" "pid") == pidBefore &&
        (← e.daemonPid "u") == daemonBefore &&
        (← imageOf (daemonBefore.getD 0)).all (· == next) &&
        !(← System.FilePath.pathExists s!"{e.dir}/logs/u.handoff"))
      s!"a target whose probe prints more than an answer holds is refused as soon as its output \
          passes the cap and killed with its group, the child ending with it, asked which formats \
          it reads or whether it takes the handoff, and the program runs on ({flooded})"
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
  -- an upgrade asked while a connection has sent part of a frame is refused: its framer holds
  -- the part in front of the session, and the handoff carries no part of a frame; the
  -- connection writes a whole `info` request and the first two bytes of another in one write,
  -- and once the first is answered the upgrade is asked, then the rest of the second is written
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
      (pRc == 0 && partAnswer == some "the program has input on its way; try again" &&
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
daemon over to that binary first, and nothing else does: an attach in either mode, a send of text
or of standard input and a rename hand it over; an attach by an equal or a lower build, `ls`,
`capture`, `detach`, `resize` and `kill` leave the daemon as it is; and a hand-over the daemon
refuses says why on one line. -/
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
        (shown.map (·.2.1)).eraseDups == [toString (aDaemon.getD 0)])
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
  -- `ls`, `capture`, `detach` and `resize` by a higher build ask for nothing
  let wStart ← runAs e older #["start", "w", "/bin/cat"]
  let wDaemon ← e.daemonPid "w"
  let (lsRc, _, _) ← e.cli #["ls"]
  let (captureRc, _, _) ← e.cli #["capture", "w"]
  let (detachRc, _, _) ← e.cli #["detach", "w"]
  let (resizeRc, _, _) ← e.cli #["resize", "w", "81", "25"]
  expect
      (wStart.any (·.1 == 0) && lsRc == 0 && captureRc == 0 && detachRc == 0 && resizeRc == 0 &&
        (← e.info "w" "build") == some "0" &&
        (← imageOf (wDaemon.getD 0)) == some olderImage)
      s!"`ls`, `capture`, `detach` and `resize` by a higher build leave the daemon as it is \
          ({lsRc} {captureRc} {detachRc} {resizeRc}: {← e.info "w" "build"})"
  -- a read-only attach, a send of text or of standard input and a rename by a higher build hand
  -- the daemon over to their own binary first, each in the same process, and then go on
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
  let sStart ← runAs e older #["start", "s", "/bin/cat"]
  let sDaemon ← e.daemonPid "s"
  let (sendRc, _, sendErr) ← e.cli #["send", "s", "handed\n"]
  let delivered ←
    await "capture of s to show what was sent" do
        return has (← e.out #["capture", "s"]) "handed"
  expect
      (sStart.any (·.1 == 0) && sendRc == 0 && delivered && (← e.info "s" "build") == some built &&
        (← imageOf (sDaemon.getD 0)) == some builtImage &&
        (← e.daemonPid "s") == sDaemon)
      s!"a send by a higher build hands the daemon over to its own binary first, and delivers \
          ({sendRc}: {sendErr.trimAscii}; {← e.info "s" "build"})"
  let pStart ← runAs e older #["start", "p", "/bin/cat"]
  let (pipeRc, _, pipeErr) ← e.cli #["send", "p", "-"]
  expect (pStart.any (·.1 == 0) && pipeRc == 0 && (← e.info "p" "build") == some built)
      s!"a send of standard input by a higher build hands the daemon over to its own binary first \
          ({pipeRc}: {pipeErr.trimAscii}; {← e.info "p" "build"})"
  let nStart ← runAs e older #["start", "n", "/bin/cat"]
  let nDaemon ← e.daemonPid "n"
  let (renameRc, _, renameErr) ← e.cli #["rename", "n", "m"]
  expect
      (nStart.any (·.1 == 0) && renameRc == 0 && (← e.info "m" "build") == some built &&
        (← e.daemonPid "m") == nDaemon)
      s!"a rename by a higher build hands the daemon over to its own binary first, and renames the \
          session ({renameRc}: {renameErr.trimAscii}; {← e.info "m" "build"})"
  -- a hand-over the daemon refuses, here because its program reads none of what it was sent, more
  -- than its terminal holds, says why on one line, and the attach goes on
  let rStart ←
    runAs e older
        #["start", "r", "/bin/sh", "-c", "stty raw -echo; printf 'r-ready'; exec sleep 600"]
  let rDaemon ← e.daemonPid "r"
  let rReady ←
    await "capture of r to show r-ready" do
        return has (← e.out #["capture", "r"]) "r-ready"
  let rSent ← runAs e older #["send", "r", String.ofList (List.replicate 120000 'x')]
  let refusing ← e.spawn #["attach", "r"]
  let rSeen ← IO.mkRef ByteArray.empty
  let rShown ← refusing.awaitText rSeen (ms := hangMs) fun b => hasText b "r-ready"
  let rText := String.fromUTF8? (← rSeen.get) |>.getD ""
  let told := (rText.splitOn "kept the older daemon: ").length - 1
  refusing.bye
  expect
      (rStart.any (·.1 == 0) && rReady && rSent.any (·.1 == 0) && rShown && told == 1 &&
        has rText "the program has input on its way")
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
  expect quiet
      s!"`ls`, `capture`, `detach` and `kill` by a higher build ask no daemon to hand over: of one \
          that refuses, none says why ({quietRcs})"
  e.killAll #["a", "w", "s", "p", "m"]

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

/-- A target for an upgrade, `name` in the suite's directory, that runs `next` with the words it was
given and first, asked whether it takes a handoff, copies it to `kept`. -/
private def keeping (e : Env) (name next kept : String) : IO String := do
  let target := s!"{e.dir}/{name}"
  IO.FS.writeFile target
      ("#!/bin/sh\ncase \" $* \" in *' __handoff-takes '*) for p; do :; done; " ++
        s!"cp \"$p\" '{kept}' ;; esac\nexec '{next}' \"$@\"\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", target] }
  return target

/-- The session of the last handoff copied to `kept` (`keeping`), none before the first. -/
private def handed (kept : String) : IO (Option Linger.Session.State) := do
  let bytes ← (IO.FS.readBinFile kept).toBaseIO
  return (bytes.toOption.bind fun b => Linger.Session.Handoff.load b.toList).map (·.1)

/-- The first `n` rows of the terminal `v`. -/
private def rowsOf (n : Nat) (v : Terminal.Vt.Vt) : List Terminal.Vt.Row :=
  (List.range n).map v.getRow

/-- A daemon hands its session over between any two bytes its program writes: the program writes
each part of `cutParts` and waits for a line before the next, and in between its daemon upgrades, to
a target that keeps the handoff it is asked about (`keeping`), which holds a terminal within the
sequence. The session, a client attached across every upgrade and one that attached within the
string, which is shown none of it, then show what a terminal the whole was written to shows, and the
string reached the first client in one piece. -/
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
has ended (`Rt.standing`), and no handoff carries a repaint that is still to come, so the daemon
refuses, saying so, and serves on. Once the program ended the string, the upgrade goes, and the
watch shows what the session shows. -/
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

/-- A target for an upgrade, `name` in the suite's directory, that runs `next` with the words it
was given, and, as the image the upgrade starts, first closes every pipe it was handed past the
standard three, the session's signal pipe among them, and then runs `before`. -/
private def unpiping (e : Env) (name next before : String) : IO String := do
  let script := s!"{e.dir}/{name}"
  IO.FS.writeFile script
      ("#!/bin/bash\ncase \" $* \" in\n" ++
        "*' __upgraded '*) for f in /dev/fd/*; do n=${f##*/}; " ++
        "if [ \"$n\" -gt 2 ] && [ -p \"$f\" ]; then eval \"exec $n>&-\"; fi; done; " ++
        s!"{before} ;;\nesac\nexec '{next}' \"$@\"\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", script] }
  return script

/-- An upgrade into an image that cannot take over the signal pipe it was handed, here because its
target closed the pipe before it ran linger: the image says so and hears signals on a pipe of its
own, so a stop signal then saves the session as it saves any daemon's, and a program that ended
during the upgrade, before the image installed its handlers, ends the session. The upgrade's
target runs `next`, a second copy of the built binary. -/
def unpipedUpgrade (e : Env) (next : String) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "unpiped", "/bin/cat"]
    -- the pin reaches the daemon across the upgrade, which execs its new image in place
    let daemon ← e.daemon "unpiped"
    let (asked, gone) ←
      try
        let asked ← askUpgrade s!"{e.dir}/unpiped.sock" (← unpiping e "unpiping" next ":")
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
    let record := (← (IO.FS.readBinFile s!"{e.dir}/unpiped.end").toBaseIO).toOption.map (·.toList)
    let told := has (← e.log "unpiped") "could not be taken over"
    expect
        (startRc == 0 && asked.isNone && told && gone &&
          record == some (Linger.Session.Record.encode (.saved 15)))
        s!"an image that cannot take over the signal pipe it was handed says so and hears a stop \
          signal on a pipe of its own, which saves the session ({asked}, {told}, {gone}, \
          {record})"
    -- the target ends the program, the last of the words the image is given, and waits until it
    -- has ended
    let (endedRc, _, _) ← e.cli #["start", "unpiped-ended", "/bin/cat"]
    let endedDaemon ← e.daemonPid "unpiped-ended"
    let ender ←
      unpiping e "unpiping-ended" next
          ("for a; do pid=$a; done; kill -9 \"$pid\"; n=0; " ++
            "while [ \"$n\" -lt 500 ] && ps -o stat= -p \"$pid\" | grep -qv Z; do " ++
            "n=$((n + 1)); sleep 0.01; done")
    let endedAsked ← askUpgrade s!"{e.dir}/unpiped-ended.sock" ender
    let endedGone ←
      await "the daemon of unpiped-ended to end" do
          match endedDaemon with
          | some pid =>
            return !(← alive pid)
          | none =>
            return false
    let ended :=
      ((← (IO.FS.readBinFile s!"{e.dir}/unpiped-ended.end").toBaseIO).toOption.map (·.toList)).bind
        Linger.Session.Record.decode
    let endedTold := has (← e.log "unpiped-ended") "could not be taken over"
    expect
        (endedRc == 0 && endedAsked.isNone && endedTold && endedGone &&
          ended matches some (.ended _))
        s!"an image that cannot take over the signal pipe it was handed asks at once whether its \
          program ended, so a program that ended during the upgrade ends the session \
          ({endedAsked}, {endedTold}, {endedGone}, {repr ended})"
  finally
    e.killAll #["unpiped", "unpiped-ended"]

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

/-- An upgrade loses no session to what linger looks at once the exec is near or past
(`upgrade_continues`), each upgrade's target running `next`, a second copy of the built binary: a
handoff that cannot be written, in a logs directory linger refuses as it would a full disk, is
refused, and the daemon serves on; an upgraded image derives the session's paths as the image it
replaced spelled them, so a state directory opened to others since, which linger refuses as it
starts, keeps it from nothing, and the paths it derived are the session's, whose socket's file it
removes as the session ends; a handoff that does not load, here emptied, stops the session's
program and keeps the session to resume, saying so of a session whose name cannot be read, as when
the names table is behind a link, its record saying that it runs, never that it ended, its sockets'
files gone and its checkpoint kept, so that it lists as resumable; and an image that cannot take
the daemon lock, here a directory where its file
was, serves without it, saying so, and a stop signal then saves the session as it saves any. -/
private def keptChecks (e : Env) (next : String) : IO Unit := do
  try
    -- a logs directory linger refuses, a link, keeps the handoff from being written
    let (logsRc, _, _) ← e.cli #["start", "logs", "/bin/cat"]
    let logsDaemon ← e.daemonPid "logs"
    let logs := s!"{e.dir}/logs"
    let logsAside := s!"{e.dir}/logs.aside"
    IO.FS.rename logs logsAside
    let refused ←
      try
        discard <| IO.Process.output { cmd := "ln", args := #["-s", logsAside, logs] }
        askUpgrade s!"{e.dir}/logs.sock" next
      finally
        discard <| (IO.FS.removeFile logs).toBaseIO
        IO.FS.rename logsAside logs
    let (logsSendRc, _, _) ← e.cli #["send", "logs", "kept\n"]
    let logsEchoed ←
      await "capture of logs to show kept" do
          return has (← e.out #["capture", "logs"]) "kept"
    let refusedWhy := refused.getD ""
    expect
        (logsRc == 0 && has refusedWhy "writing the handoff failed" &&
          has refusedWhy "keeps running" &&
          logsSendRc == 0 &&
          logsEchoed &&
          logsDaemon.isSome &&
          (← e.daemonPid "logs") == logsDaemon)
        s!"a daemon whose handoff cannot be written, in a logs directory linger refuses, refuses \
          the upgrade and serves on ({refused})"
    -- the upgraded image derives its paths with no second look at the directory, opened to others
    -- since the replaced image looked at it
    let (openedRc, _, _) ← e.cli #["start", "opened", "/bin/cat"]
    let openedDaemon ← e.daemonPid "opened"
    let openedProgram ← e.program "opened"
    let opens := s!"{e.dir}/opens"
    IO.FS.writeFile opens
        ("#!/bin/sh\ncase \" $* \" in\n" ++ s!"*' __upgraded '*) chmod 755 '{e.dir}' ;;\nesac\n" ++
          s!"exec '{next}' \"$@\"\n")
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", opens] }
    let opened ←
      try
        askUpgrade s!"{e.dir}/opened.sock" opens
      finally
        chmod e.dir 0o700
    let (openedSendRc, _, _) ← e.cli #["send", "opened", "served\n"]
    let openedServes ←
      await "capture of opened to show served" do
          return has (← e.out #["capture", "opened"]) "served"
    let sameDaemon := openedDaemon.isSome && (← e.daemonPid "opened") == openedDaemon
    if let some held := openedProgram then
      discard <| held.signal 9
      held.close
    let openedGone ← endedBy openedDaemon "the daemon of opened to end"
    let openedEnded ← endOf e "opened"
    expect
        (openedRc == 0 && opened.isNone && openedSendRc == 0 && openedServes && sameDaemon &&
          openedGone &&
          openedEnded matches some (.ended _) &&
          !(← System.FilePath.pathExists s!"{e.dir}/opened.sock") &&
          !(← System.FilePath.pathExists s!"{e.dir}/opened.notify"))
        s!"an upgraded image derives the session's paths with no second look at a directory that \
          changed since, serves the session, and removes its sockets' files as it ends \
          ({opened}, {repr openedEnded})"
    -- a handoff that does not load, emptied as the image starts, of a session whose name cannot be
    -- read, the names table behind a link
    let (unloadedRc, _, _) ← e.cli #["start", "unloaded", "/bin/cat"]
    let unloadedDaemon ← e.daemonPid "unloaded"
    let unloadedProgram := ((← e.info "unloaded" "pid").bind String.toNat?).map UInt32.ofNat
    let names := s!"{e.dir}/names"
    let namesAside := s!"{e.dir}/names.aside"
    let empties := s!"{e.dir}/empties"
    IO.FS.writeFile empties
        ("#!/bin/sh\ncase \" $* \" in\n" ++
          "*' __upgraded '*) n=0; for a; do if [ \"$n\" -gt 0 ]; then n=$((n + 1)); " ++
          "[ \"$n\" -eq 3 ] && : > \"$a\"; fi; [ \"$a\" = __upgraded ] && n=1; done; " ++
          s!"mkdir -p '{names}' && mv '{names}' '{namesAside}' && " ++
          s!"ln -s '{namesAside}' '{names}' ;;\nesac\n" ++
          s!"exec '{next}' \"$@\"\n")
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", empties] }
    let (unloaded, unloadedGone, unloadedEnded, socketsGone, told) ←
      try
        let unloaded ← askUpgrade s!"{e.dir}/unloaded.sock" empties
        let unloadedGone ← endedBy unloadedDaemon "the daemon of unloaded to end"
        let socketsGone :=
          !(← System.FilePath.pathExists s!"{e.dir}/unloaded.sock") &&
            !(← System.FilePath.pathExists s!"{e.dir}/unloaded.notify")
        let told := has (← e.log "unloaded") "session '?': the handoff"
        pure (unloaded, unloadedGone, ← endOf e "unloaded", socketsGone, told)
      finally
        if ← System.FilePath.pathExists namesAside then
          discard <| (IO.FS.removeFile names).toBaseIO
          IO.FS.rename namesAside names
    let programStopped ←
      match unloadedProgram with
      | some pid =>
        await "the program of unloaded to end" (hasEnded pid)
      | none =>
        pure false
    expect
        (unloadedRc == 0 && unloadedGone && unloadedEnded matches some (.running _) &&
          socketsGone &&
          told &&
          programStopped &&
          (← System.FilePath.pathExists s!"{e.dir}/unloaded.ckpt") &&
          (← e.state "unloaded") == .resumable)
        s!"a handoff that does not load stops the session's program and keeps the session to \
          resume, though its name cannot be read, its record saying that it runs, its sockets' \
          files gone and its checkpoint kept ({unloaded}, {repr unloadedEnded})"
    -- an image that cannot take the daemon lock, a directory where its file was, serves without
    let (locklessRc, _, _) ← e.cli #["start", "lockless", "/bin/cat"]
    let locklessDaemon ← e.daemon "lockless"
    let daemonLock := s!"{e.dir}/.locks/lockless.daemon"
    let blocks := s!"{e.dir}/blocks"
    IO.FS.writeFile blocks
        ("#!/bin/sh\ncase \" $* \" in\n" ++
          s!"*' __upgraded '*) rm -f '{daemonLock}'; mkdir '{daemonLock}' ;;\nesac\n" ++
          s!"exec '{next}' \"$@\"\n")
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", blocks] }
    let blocked ←
      try
        askUpgrade s!"{e.dir}/lockless.sock" blocks
      finally
        discard <| (IO.FS.removeDir daemonLock).toBaseIO
    let (locklessSendRc, _, _) ← e.cli #["send", "lockless", "unlocked\n"]
    let locklessServes ←
      await "capture of lockless to show unlocked" do
          return has (← e.out #["capture", "lockless"]) "unlocked"
    let lockTold := has (← e.log "lockless") "taking the daemon lock"
    let locklessGone ←
      match locklessDaemon with
      | some held =>
        try
          signalEnds held 15 "the daemon of lockless to end"
        finally
          held.close
      | none =>
        pure false
    let locklessEnded ← endOf e "lockless"
    expect
        (locklessRc == 0 && blocked.isNone && locklessSendRc == 0 && locklessServes && lockTold &&
          locklessGone &&
          locklessEnded == some (.saved 15))
        s!"an upgraded image that cannot take the daemon lock serves without it, saying so, and a \
          stop signal then saves the session ({blocked}, {repr locklessEnded})"
  finally
    e.killAll #["logs", "opened", "unloaded", "lockless"]

/-- A daemon that ran an upgrade's probe still hears its program end, which it hears through its
signal pipe alone (`Os.Shell.signalPipe`), its terminal's end of file ending nothing: a target that
answers its probe with a failure is refused and the daemon serves on, and once the program then
exits 3, the daemon ends, and the end record and `ls` say how the program ended. -/
private def probedEnd (e : Env) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "probed", "/bin/sh", "-c", "read line; exit 3"]
    let daemon ← e.daemonPid "probed"
    let fails := s!"{e.dir}/fails"
    IO.FS.writeFile fails "#!/bin/sh\nexit 1\n"
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", fails] }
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

/-- Let the write blocked in its open of the FIFO `fifo` go on, as a disk that at last takes it:
read the FIFO where it is to its end, so that the write gives it its bytes and lands. The reader's
status, `none` when it did not end within the hang guard. -/
private def readInPlace (fifo : String) : IO (Option UInt32) := do
  let reader ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > /dev/null", "sh", fifo],
            stdin := .null, stdout := .null, stderr := .null }
  awaitProcess reader s!"a write to give the FIFO {fifo} its bytes"

/-- An upgrade whose handoff the disk holds up past the replace fence's wait
(`Session.Disk.stillMs`), here because a FIFO that nothing reads is where the handoff goes, so that
its write blocks in its open: the daemon refuses it once that wait has passed, saying so
(`disk_waits_bounded`), and serves on meanwhile, its image kept; while the handoff is on its way it
refuses every upgrade at once, saying why (`Process.bars`); and once the FIFO is read, so that the
write lands, it removes the handoff (`refused_leaves_nothing`), after which an upgrade goes through,
its target `next`. -/
private def lateHandoff (e : Env) (next : String) : IO Unit := do
  let handoff := s!"{e.dir}/logs/late.handoff"
  let socket := s!"{e.dir}/late.sock"
  try
    let (startRc, _, _) ← e.cli #["start", "late", "/bin/cat"]
    let daemon ← e.daemonPid "late"
    let image ← imageOf (daemon.getD 0)
    let made := (← IO.Process.output { cmd := "mkfifo", args := #[handoff] }).exitCode == 0
    let waitMs := Linger.Session.process.stillMs
    let askedAt ← monotonicMs
    let late ← askUpgrade socket next (waitMs + hangMs)
    let tookMs := (← monotonicMs) - askedAt
    let (sendRc, _, _) ← e.cli #["send", "late", "served\n"]
    let served ←
      await "capture of late to show served" do
          return has (← e.out #["capture", "late"]) "served"
    let barred ← askUpgrade socket next
    expect
        (startRc == 0 && made &&
          late.any (fun why => has why "did not reach the disk" && has why "keeps running") &&
          tookMs ≥ waitMs &&
          sendRc == 0 &&
          served &&
          barred.any (has · "still on their way") &&
          daemon.isSome &&
          (← e.daemonPid "late") == daemon &&
          (← imageOf (daemon.getD 0)) == image)
        s!"an upgrade whose handoff the disk holds up past the replace fence's wait is refused \
          once it has passed, saying so, and the daemon serves on meanwhile, its image kept, \
          refusing every upgrade while the handoff is on its way ({late}, after {tookMs} ms; \
          {barred})"
    let read ← readInPlace handoff
    let removed ←
      await "the daemon to remove the late handoff" do
          return !(← System.FilePath.pathExists handoff)
    let upgraded ← askUpgrade socket next
    expect (read == some 0 && removed && upgraded.isNone && (← e.daemonPid "late") == daemon)
        s!"once a late handoff lands the daemon removes it, and an upgrade then goes through \
          ({read}, {upgraded})"
  finally
    e.killAll #["late"]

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
of each of the five files the session's process lists a day back, and reads them so, and once the
session's daemon has moved onto `next`, each file's times are the upgrade's or later. -/
private def refreshChecks (e : Env) (next : String) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "refresh", "/bin/cat"]
    let files := Linger.Session.process.refreshed e.dir e.dir "refresh"
    let dayAgo := (← realtimeS).toNat - 86400
    let ago : Int := dayAgo
    let mut backdated := files.length == 5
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
outbox holds pass `outbufCap` (`Outbox.reads`), and the handoff carries no message a framer holds
(`upgradeBlocked`). The connection writes, in one write, `history` requests whose answers come to
twice the cap, and reads none until the upgrade is answered; an ordinary client's keys, sent then,
reach the program, which writes them to a file; and once the connection reads it hears every
answer, from the same daemon on the same image, its program running on. -/
private def unreadUpgrade (e : Env) (next : String) : IO Unit := do
  let keys := s!"{e.dir}/unread.keys"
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

/-- Ask the daemon behind `socket` for an upgrade to `target` as `askUpgrade` does, and again while
it answers that the writes of an earlier upgrade are still on their way to the disk, under the hang
guard (`await`): its last answer. -/
private def askTaken (socket target : String) : IO (Option String) := do
  let answer ← IO.mkRef (none : Option String)
  discard <|
      await "an ask of the upgrade that no earlier upgrade's writes refuse" do
        let asked ← askUpgrade socket target
        answer.set asked
        return !asked.any (has · "still on their way")
  answer.get

/-- An attached client's title tells what its session tells of its saves, across an upgrade too
(`saves_shown`); the upgrades the check asks over the wire (`askUpgrade`), as a command that hands a
daemon over asks them, ask the saves, since with a client attached a session saves on its own only
at its cadence. While the session's checkpoint's temporary file is a directory, which the save's
write cannot open, an upgrade's save fails and the upgrade is refused: the attached client's title
says `(save failed)`, and so does that of a client that attaches then, told as it attaches. Once the
directory is gone, the next upgrade's save lands and the daemon moves onto `next`, its new image
telling each attached client that the session's saves keep up: the client's title says nothing of
saves, and a client of protocol level 8, which knows no tag of level 9, skips the frame that tells
it whole and stays attached, shown the session's output after it (`shownAsLevel8`). Then a write of
the session's end record the disk holds up, here in a FIFO that nothing reads, which an OSC 133 `C`
asks for, holds the next upgrade's save behind it: the upgrade is refused once the replace fence's
wait has passed, and the title says `(save late)` until the save lands, once the record's write goes
on (`readFifo`), and then nothing of saves. -/
private def savesShown (e : Env) (next : String) : IO Unit := do
  let name := "saves"
  let socket := s!"{e.dir}/{name}.sock"
  let tmp := s!"{e.dir}/{name}.ckpt.tmp"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let (startRc, _, _) ←
    e.cli #["start", name, "/bin/sh", "-c", "read x; printf '\\033]133;C\\007'; exec cat"]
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
          unsaved.any (fun why => has why "checkpoint failed" && has why "keeps running") &&
          failed)
        s!"an upgrade whose save fails is refused, and an attached client's title says that the \
          session's last save failed ({unsaved}; title {(← title)})"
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
    let upgraded ← askTaken socket next
    let image ← imageOf (daemon.getD 0)
    let kept ← e.daemonPid name
    -- a title that never said so has nothing to stop saying
    let clear ←
      if failed then
        untitled s!"the title of {name} to say nothing of saves once one landed"
      else
        pure false
    expect (removed && upgraded.isNone && image.all (· == next) && kept == daemon && clear)
        s!"once the save of an upgrade lands, the new image tells the attached client, whose \
          title says nothing of saves ({upgraded}; title {(← title)})"
    let fifoMade ←
      await s!"a FIFO to take the place of {fifo}" do
          return (← IO.Process.output { cmd := "mkfifo", args := #[fifo] }).exitCode == 0
    let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
    let marked ←
      await s!"the daemon of {name} to say that a command runs" do
          return (← e.info name "running") == some "true"
    let shown ←
      await s!"a client of level 8 to be shown the output after the save that landed" do
          pull
          return (← cut.get) || shownAsLevel8 (framesOf (← heard.get)) "go"
    let frames := framesOf (← heard.get)
    expect (shown && !(← cut.get))
        s!"a client of protocol level 8 attached across the upgrade skips the frame that tells \
          it the session's saves keep up, whose tag it does not know, and stays attached, shown \
          the output after it ({frames.length} frames, tags {(frames.map (·.1)).eraseDups}, \
          cut={← cut.get})"
    let waitMs := Linger.Session.process.stillMs
    let askedAt ← monotonicMs
    let held ← askUpgrade socket next (waitMs + hangMs)
    let tookMs := (← monotonicMs) - askedAt
    let late ← titled "(save late)" s!"the title of {name} to say that its save is late"
    expect
        (fifoMade && sendRc == 0 && marked &&
          held.any (fun why => has why "did not reach the disk" && has why "keeps running") &&
          tookMs ≥ waitMs &&
          late)
        s!"an upgrade whose save a write of the session's end record holds up is refused once \
          the replace fence's wait has passed, and an attached client's title says that the save \
          is late ({held}, after {tookMs} ms; title {(← title)})"
    let read ← readFifo fifo "/dev/null"
    let landed ←
      if late then
        untitled s!"the title of {name} to say nothing of saves once the late one landed"
      else
        pure false
    expect (read == some 0 && landed)
        s!"once the late save lands, the attached client's title says nothing of saves \
          ({read}; title {(← title)})"
  finally
    client.bye
    if let some fd := older then
      close fd
    freeFifo fifo
    discard <| (IO.FS.removeDir tmp).toBaseIO
    e.killAll #[name]

/-- A session a kill asked to end is handed to no other image, since its program is ending
(`stops_exactly`): while the kill waits for a program that ignores the hang-up, an upgrade is
refused, saying so, and the next kill then ends the program by force, as the daemon it asks still
counts the first. -/
private def killedChecks (e : Env) (next : String) : IO Unit := do
  let name := "killed"
  let set := s!"{e.home}/{name}.set"
  let (startRc, _, _) ←
    e.cli #["start", name, "/bin/sh", "-c", s!"trap '' HUP; : > {set}; {whileExists set}"]
  let trapped ← awaitPath set
  let kill ← e.beside #["kill", name]
  let waits ← kill.says (killWaits name)
  let refused ← askUpgrade s!"{e.dir}/{name}.sock" next
  let forced ← e.endByForce name
  let (code, _) ← kill.finish s!"the first kill of {name} to end"
  expect
      (startRc == 0 && trapped && waits && (refused.any (has · "the session is ending")) &&
        forced.first == some 0 &&
        !forced.waited &&
        code == some 0)
      s!"an upgrade of a session a kill asked to end is refused, and the next kill ends its program \
        by force (waits={waits}, refused {refused}, kills {code} and {forced.first})"

/-- The upgrade suite. The hand-overs and the hand-over of a stopped daemon, which wait out a daemon
stopped for a while, run beside the upgrades of the suite's directory (`together`), each in a
directory of its own (`Env.apart`), since a listing there asks every session of its directory, as do
the upgrades into an image that cannot take over its signal pipe, the upgrades that lose no session
to what they look at, which change their directory beneath its daemons, the upgrade whose handoff is
late, which waits out the replace fence, the upgrade whose new image refreshes its files' times,
which sets them back first, the upgrade asked while a connection reads none of its answers, whose
daemon refuses it, the upgrades within a sequence, with a client's repaint waiting for its end too,
the upgrades whose saves an attached client's title tells, which hold up a write of their session's
end record, and the upgrade of a session a kill asked to end. -/
def run : IO UInt32 :=
  Env.suite "upgrade" fun e => do
    let next := s!"{e.dir}/linger-next"
    discard <| IO.Process.output { cmd := "cp", args := #[e.bin, next] }
    together
        [upgradeChecks e next, handoverChecks (← e.apart "handover"),
          stoppedHandover (← e.apart "stopped"), unpipedUpgrade (← e.apart "unpiped") next,
          cutUpgrade (← e.apart "cut") next, repaintUpgrade (← e.apart "string") next,
          keptChecks (← e.apart "kept") next, lateHandoff (← e.apart "late") next,
          refreshChecks (← e.apart "refresh") next, unreadUpgrade (← e.apart "unread") next,
          probedEnd (← e.apart "probed"), savesShown (← e.apart "saves") next,
          killedChecks (← e.apart "killed") next]

end Linger.Session.Suites.Upgrade
