module

public import Verify.Harness
import Linger.App.WorldCode.Api
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Checkpoint
import Linger.Display.CoreCode.Listing
import Linger.Session.WorldCode.Daemon
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Client
public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Suites.Robust — runtime boundaries under adverse timing

The suite covers busy-daemon listing, name ownership, bounded child input,
lock-aware stale cleanup, absolute info deadlines, bounded accept rounds, the
slow-client output cut, a daemon starting while its locks are held or with
its locks free, a capture whose reader does not read, which holds no lock,
one into a nonblocking pipe, which waits for its reader, and two requests in one write, which
are both answered. Two premises are not optional:

* **SIGSTOP and SIGCONT are sent by NAME, not by number.** On Linux SIGSTOP is 19
  and SIGCONT is 18; on macOS/BSD SIGSTOP is **17**, SIGCONT is **19** and 18 is
  SIGTSTP — so a hardcoded `kill dpid 19` would send SIGCONT to a running daemon
  (check 1 fails, nothing was ever stopped) and a hardcoded `18` would then send
  SIGTSTP and wedge the rest of the suite. AGENTS.md's rule to avoid numeric errno
  values in Lean guards the same kind of platform split, so these numbers stay out
  of Lean too: `kill -s STOP` / `kill -s CONT` through `/bin/sh`
  (`Verify.Harness.signalByName`), the same "one command, both platforms" move
  `Env.daemonPid` makes with `ps -o ppid=`.
  `Env.crashDaemon`'s `kill dpid 9` needs no such care — 9 is fixed by POSIX;
* **crash simulation leaves the socket behind.** A SIGKILLed daemon cannot
  unlink it; `Env.crashDaemon` preserves that premise so listing and ownership
  tests exercise production cleanup rather than test-harness cleanup.

WHAT COULD NOT BE MADE STRUCTURAL: counting daemons needs a process enumeration,
and `Env.daemonPid` cannot do it — it asks over `<LINGER_DIR>/<name>.sock`, so it
returns at most one pid by construction and counting its answers would be vacuous.
This suite instead makes the session NAME unique to the run (`claim-<pid>`), so a
`ps` scan for the daemons of `claim-<pid>` cannot see a real session of the developer's
own — no `/proc`, no `lsof`, no platform split. -/

namespace Linger.Session.Suites.Robust

open Linger.Session.Shell
open Verify.Harness
open Linger.Display.Status (Status)
open Linger.Display.Listing (terminalListing rowFields rowStatus statusFields)
open Linger.Session (maxClients)
open Linger.Session.Shell.Daemon (outbufCap ptyInCap claimWaitLine)

/-- `ps -eo pid,ppid,args` as (pid, ppid, whole-line) triples.

`-ww` because the daemon's argv begins with an absolute binary path (~49 bytes
here) and the session name lands past column 60: macOS `ps` truncates to 80
columns even into a pipe, which would cut the name off the end of the line. If a
`ps` did reject `-ww` the table comes back empty and the counts below FAIL rather
than pass — fail-closed. -/
def psTable : IO (List (Nat × Nat × String)) := do
  let out ← IO.Process.output { cmd := "ps", args := #["-e", "-ww", "-o", "pid,ppid,args"] }
  return (out.stdout.splitOn "\n").filterMap fun l =>
      match (l.split Char.isWhitespace).toStringList.filter (· != "") with
      | p :: pp :: _ =>
        match p.toNat?, pp.toNat? with
        | some pid, some ppid => some (pid, ppid, l)
        | _, _ => none
      | _ => none

/-- The daemon's backpressure line, as a marker rather than a regex (Lean has no
regex engine, and this needs none):

  `linger: pty input buffer full (<pending> B, cap <cap>); the child is not
   reading — dropping input until it does` -/
def fullMarker : String := "pty input buffer full ("

/-- `(pending, cap)` from the first occurrence. -/
def parseFull (log : String) : Option (Nat × Nat) :=
  match log.splitOn fullMarker with
  | _ :: after :: _ =>
    match after.splitOn " B, cap " with
    | pend :: tail :: _ =>
      match tail.splitOn ")" with
      | cap :: _ =>
        match pend.toNat?, cap.toNat? with
        | some p, some c => some (p, c)
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

/-- How many times the daemon logged the transition. -/
def countFull (log : String) : Nat := (log.splitOn fullMarker).length - 1

/-- Fake daemon that continuously emits valid info fragments without a terminator,
until its peer is gone. A silence timeout never fires; an absolute request deadline
must. The stream outlasts the check's `hangMs` ceiling, so a request that waited for
silence would outlast it too, however fast the host. -/
def streamInfoServer (socketPath readyPath : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  IO.FS.writeFile readyPath "ready"
  match ← acceptWithin lfd hangMs with
  | none =>
    Os.Shell.close lfd
    return 1
  | some fd =>
    let frame :=
      ByteArray.mk
        (Linger.Session.Wire.encode (.infoReply "pid\t1\ncmd\tstreaming\n".toUTF8.toList)).toArray
    -- A write to a peer that is gone throws, which ends the stream.
    let deadline := (← Os.Shell.monotonicMs) + 2 * hangMs
    try
      while (← Os.Shell.monotonicMs) < deadline do
        Os.Shell.writeAll fd frame
        -- pacing only: a loaded host can stretch a gap past a silence timeout, and a request
        -- that waited for silence then ends under the hang guard, a miss, never a failure
        IO.sleep 5
    catch _ =>
      pure ()
    Os.Shell.close fd
    Os.Shell.close lfd
    try
      IO.FS.removeFile socketPath
    catch _ =>
      pure ()
    return 0

/-- What the process `pid` holds open, from `/proc`: how many descriptors, and the number and path of
each one on a file or a directory; the rest are connections, pipes, devices and the runtime's
events, which name no path. A descriptor that closes while this reads is not counted, and one whose
path cannot be read gives the empty path. -/
def heldFiles (pid : UInt32) : IO (Nat × List (String × String)) := do
  let mut count := 0
  let mut files := []
  for fd in ← System.FilePath.readDir s!"/proc/{pid}/fd" do
    -- `metadata` follows the link to what it names, a connection as well as a file
    let some held := (← fd.path.metadata.toBaseIO).toOption | continue
    count := count + 1
    if held.type != .other then
      let path := (← (IO.FS.realPath fd.path).toBaseIO).toOption.map (·.toString)
      files := (fd.fileName, path.getD "") :: files
  return (count, files)

/-- Exhaust only the daemon's descriptors, leaving its existing client and pty usable: the
daemon reports the pressure once while it lasts and keeps serving. The actual accept error
establishes the pressure on each platform. That it lasts is what `/proc` shows: before the flood
the daemon holds no descriptor on its state directory or on a file being written, so what it holds
then it holds for its life, and once every descriptor it may hold is taken, each by one of those
or by a connection, an open fails and nothing it holds lets go while the clients stay. A write
that held a descriptor into the flood can let it go first and a client take it, which ends the
pressure and starts it again, as the daemon then truly reports. Where nothing shows what the
daemon holds, that the pressure was reported only once says SKIP (`expectMeasured`). -/
def admissionPressure (e : Env) : IO Unit := do
  let pressure : Env := { e with dir := s!"{e.dir}/admission" }
  IO.FS.createDirAll pressure.dir
  let socketPath := s!"{pressure.dir}/pressure.sock"
  let logPath := s!"{pressure.dir}/daemon.log"
  let marker := s!"{pressure.dir}/alive"
  -- how many descriptors the daemon may hold
  let limit := 24
  -- the request's ticket, which the daemon takes before its session starts, as an attach makes it
  IO.FS.writeFile s!"{pressure.dir}/pressure.report.ticket" ""
  let server ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c",
                s!"ulimit -n {limit} || exit; pressure_log=$1; shift; exec \"$@\" 2>\"$pressure_log\"",
                "sh", logPath, e.bin, "__daemon", s!"{pressure.dir}/pressure.report", "pressure",
                "pressure", pressure.dir, "cli", "/bin/sh"],
            env := pressure.procEnv, stdin := .null, stdout := .null, stderr := .null }
  let owned ← IO.mkRef (#[] : Array UInt32)
  let child ← IO.mkRef (none : Option UInt32)
  try
    -- the socket's path is there once the daemon binds it, before it listens: a connection is
    -- what says it listens
    let listen : IO Bool := do
      let raw ← Os.Shell.unixConnect socketPath
      if raw ≥ 0 then
        owned.modify (·.push raw.toUInt64.toUInt32)
      return raw ≥ 0
    unless ← await "the descriptor-pressure daemon to listen" listen do
      throw (IO.userError "descriptor-pressure daemon did not listen")
    let control := (← owned.get)[0]!
    -- an answer on the control connection comes from a round of the daemon's loop that began
    -- after the request was sent
    let answered : IO Nat := do
      let _ ←
        Linger.Session.Shell.Inventory.readInfo control (some ((← Os.Shell.monotonicMs) + hangMs))
      Os.Shell.monotonicMs
    let initial ←
      Linger.Session.Shell.Inventory.readInfo control (some ((← Os.Shell.monotonicMs) + hangMs))
    let some pidText :=
      initial.find? (·.1 == "pid") |>.map
        (·.2) | throw (IO.userError "descriptor-pressure daemon did not report its child")
    let some pid := pidText.toNat? | throw (IO.userError "invalid child pid")
    child.set (some pid.toUInt32)
    let measured ← System.FilePath.pathExists "/proc/self/fd"
    let stateDir := (← IO.FS.realPath pressure.dir).toString
    -- what a write holds: `Os.Shell.replaceFile` writes a temporary file beside the one it
    -- replaces, then flushes their directory; a file whose path cannot be read may be either
    let writing (path : String) : Bool := path.isEmpty || path == stateDir || path.endsWith ".tmp"
    let before ← IO.mkRef ([] : List (String × String))
    -- The daemon's own first writes, its first checkpoint and the record of what its shell's first
    -- output shows, a prompt that declares nothing and adds no line, have reached their files, and it holds no
    -- descriptor on its state directory or on a file being written.
    let settled ←
      await "the pressure daemon to settle its first writes" do
          let record ← (IO.FS.readBinFile s!"{pressure.dir}/pressure.end").toBaseIO
          let stale :=
            record.toOption.any fun bytes =>
              Linger.Session.Record.decode bytes.toList matches
                some (.running (some ⟨none, false, false, false, none⟩))
          let written :=
            stale && (← System.FilePath.pathExists s!"{pressure.dir}/pressure.ckpt") &&
              !(← System.FilePath.pathExists s!"{pressure.dir}/pressure.ckpt.tmp")
          unless written && measured do
            return written
          let (_, files) ← heldFiles server.pid
          before.set files
          return !files.any (writing ·.2)
    unless settled do
      throw (IO.userError "descriptor-pressure daemon did not settle its first writes")
    for _ in List.range maxClients do
      let peer ← Os.Shell.unixConnect socketPath true
      if peer ≥ 0 then
        owned.modify (·.push peer.toUInt64.toUInt32)
    let exhausted ←
      await "the pressure daemon's log to show its accept failing" do
          let log ← IO.FS.readFile logPath
          return has log "accept:"
    expect exhausted "descriptor pressure reaches the daemon's accept syscall"
    let held ← before.get
    let alone ←
      if exhausted && measured then
        await "the pressure daemon to hold exactly its own files at the limit" do
            let (count, files) ← heldFiles server.pid
            return count == limit && files.all held.contains
      else
        pure false
    let reports : IO Nat := do
      return ((← IO.FS.readFile logPath).splitOn "client admission paused").length - 1
    -- Admission is retried at the first round that begins `acceptRetryMs` after the last try, while
    -- a connection waits, and a round begins after each answer: two answers to requests sent
    -- `acceptRetryMs` after `since` follow the try that was due by then, so two such waits in a
    -- row follow a try begun after `since`.
    let retried (since : Nat) : IO Nat := do
      let now ← Os.Shell.monotonicMs
      if now < since + Linger.Session.Shell.Daemon.acceptRetryMs then
        IO.sleep (UInt32.ofNat (since + Linger.Session.Shell.Daemon.acceptRetryMs - now))
      let _ ← answered
      answered
    -- the reports once the pressure was the clients' alone, and after two more tries
    let counted ←
      try
        if exhausted then
          let _ ← answered
          let once ← reports
          let _ ← retried (← Os.Shell.monotonicMs) >>= retried
          pure (some (once, ← reports))
        else
          pure none
      catch _ =>
        pure none
    let shown :=
      match counted with
      | some (once, after) => s!"{once} reported, {after} after two more tries"
      | none => "not counted"
    expectMeasured measured
        (counted.any (fun (once, after) => once ≥ 1 && (!measured || alone && after == once)) &&
          (← server.tryWait).isNone)
        s!"sustained descriptor pressure reports once and preserves the daemon ({shown})"
    let usable ←
      try
        let current ←
          Linger.Session.Shell.Inventory.readInfo control (some ((← Os.Shell.monotonicMs) + hangMs))
        Linger.Session.Shell.Client.sendMsg control
            (.input s!"printf alive > {shellQuote marker}\n".toUTF8.toList)
        let ran ← await s!"{marker} to exist" (System.FilePath.pathExists marker)
        pure (ran && current.contains ("pid", pidText) && (← server.tryWait).isNone)
      catch _ =>
        pure false
    expect usable "descriptor exhaustion preserves the same responsive daemon and shell"
    -- Release the accepted idle clients and the kernel backlog before probing
    -- admission again; the original control client remains connected.
    for peer in (← owned.get).drop 1 do
      Os.Shell.close peer
    owned.set #[control]
    let recovered ←
      await "a new connection to list the pressure session" do
          let reply ← pressure.cliTimeout #["ls", "--porcelain", "pressure"]
          return reply.any fun (rc, text, _) => rc == 0 && (records text).contains ("pid", pidText)
    expect recovered "new connections recover after descriptor pressure clears"
  finally
    for fd in ← owned.get do
      Os.Shell.close fd
    let _ ← pressure.cliTimeout #["kill", "pressure"] 3000
    discard (waitOrKill server 3000)
    if let some pid← child.get then
      if ← Os.Shell.alive pid then
        Os.Shell.kill pid 9

/-- The daemon's peak resident set after `hostileRun`'s input, in KiB: about five times the
89 MB measured when it was set. Memory does not grow with the host's load. -/
def hostileBudgetKb : Nat := 450000

/-- What `hostileRun` saw: whether the daemon kept up, how long it took and what it held. -/
structure Hostile where
  /-- Whether the screen showed the marker written after the hostile counts. -/
  written : Bool
  /-- Whether the daemon answered an info request on a connection of its own after the history
  flood. -/
  answered : Bool
  /-- Milliseconds from typing the counted CSI write to the marker on the screen. -/
  writeMs : Nat
  /-- Milliseconds that answer took after the flood. -/
  infoMs : Nat
  /-- The daemon's peak resident set in KiB, where `/proc` reports it. -/
  peak : Option Nat

/-- One write carries the largest count for every CSI that repeats by it, at
1000×1000, and one write carries 1,000 history requests, each of which renders the whole screen.
The theorems bound the iterations (`repeatAtMost_eq_repeat`), the replies per request
(`step_msg_one_reply`) and the requests a connection's framer releases a round, one
(`Framer.release_shape`), so that a round steps at most one of them before another connection's
request; the robust suite checks that the running daemon keeps up and
`Linger.Session.Suites.Perf` reports what that costs. The write also carries 200 CHT/CBT
pairs of 999 steps each; a tab step that scans every column would make each pair O(cols²).
Every wait is `hangMs`, which only a hang outlasts. -/
def hostileRun (e : Env) : IO Hostile := do
  let name := "hostile"
  try
    let _ ← e.typeIn name #["true"]
    let _ ← e.cli #["resize", name, "1000", "1000"]
    let counts :=
      String.join (["S", "T", "I", "Z", "@", "L", "M", "P", "X"].map (s!"\\033[65535{·}"))
    let tabs := s!"{e.dir}/hostile-tabs"
    IO.FS.writeFile tabs (String.join (List.replicate 200 "\x1b[999I\x1b[999Z"))
    let start ← Os.Shell.monotonicMs
    let _ ← e.typeIn name #[s!"printf '{counts}'; cat {tabs}; echo HOSTILE-$((40+2))"]
    let written ←
      await s!"a capture of {name} to show HOSTILE-42"
          (return has (← e.out #["capture", name]) "HOSTILE-42")
    let writeMs := (← Os.Shell.monotonicMs) - start
    let raw ← Os.Shell.unixConnect s!"{e.dir}/{name}.sock"
    unless raw ≥ 0 do
      throw (IO.userError "history flood could not connect")
    let fd := raw.toUInt64.toUInt32
    let (answered, infoMs) ←
      try
        let flood := (List.replicate 1000 (Linger.Session.Wire.encode .history)).flatten
        Os.Shell.writeAll fd (ByteArray.mk flood.toArray)
        let start ← Os.Shell.monotonicMs
        -- an info conversation of its own under the hang guard, not a listing under its answer
        -- window, so that only a daemon that stopped answering fails it
        let asked ← Os.Shell.unixConnect s!"{e.dir}/{name}.sock"
        unless asked ≥ 0 do
          throw (IO.userError "the info after the history flood could not connect")
        let other := asked.toUInt64.toUInt32
        let info ←
          try
            awaitBy s!"{name} to answer info after the history flood" fun deadline =>
                Linger.Session.Shell.Inventory.readInfo other (some deadline)
          finally
            Os.Shell.close other
        pure (info.any fun fields => (fields.lookup "pid").isSome, (← Os.Shell.monotonicMs) - start)
      finally
        Os.Shell.close fd
    -- A daemon that did not answer cannot be measured; the check fails on `answered`.
    let peak ←
      if answered then
        e.daemonPeakKb name
      else
        pure none
    return { written, answered, writeMs, infoMs, peak }
  finally
    e.killAll #[name]

/-- What `hostileRun` produced, whatever it cost: a daemon that wrote the input and answered
after the flood, within its memory budget where `/proc` reports it. -/
private def hostileInput (e : Env) : IO Unit := do
  let h ← hostileRun e
  expect (h.written && h.answered)
      "hostile counts and a history flood at 1000x1000 leave the daemon writing and answering"
  expectMeasured h.peak.isSome (h.answered && h.peak.all (· ≤ hostileBudgetKb))
      s!"after hostile input at 1000x1000 the daemon's peak resident set stays within {hostileBudgetKb} KiB ({h.peak} KiB)"

/-- Bound on the daemon's write(2) calls during `burstRun`'s eight reads, where `/proc` counts
them: 15 to 21 when it was set, with the pty queue flushed once per poll round. A write
per input frame would make about 87,000. -/
def inputBurstWriteBudget : Nat := 1000

/-- What `burstRun` saw: whether the daemon answered, how long it took and how often it wrote. -/
structure Burst where
  /-- Whether the session's program was reading its input before the burst. -/
  reading : Bool
  /-- Whether the daemon answered the `info` sent after the burst on the same connection. -/
  answered : Bool
  /-- Milliseconds from the burst's first byte to that answer. -/
  burstMs : Nat
  /-- The daemon's write(2) calls meanwhile, where `/proc` counts them. -/
  writes : Option Nat

/-- Eight reads' worth of one-byte input frames: each 64 KiB read holds 10,922, which
the connection's framer releases in one round, all of them input, each a `.msg` event
the session steps. An `info` sent after the burst on the same connection is answered
after every frame before it, and the daemon makes fewer than
`inputBurstWriteBudget` write(2) calls meanwhile. The answer's deadline is `hangMs`,
which only a hang outlasts; `Linger.Session.Suites.Perf` reports how long it took. -/
def burstRun (e : Env) : IO Burst := do
  let name := "input-burst"
  try
    let _ ← e.typeIn name #["stty raw -echo; echo BURST-$((40+2)); exec cat > /dev/null"]
    let reading ←
      await s!"capture of {name} to show BURST-42"
          (return has (← e.out #["capture", name]) "BURST-42")
    let raw ← Os.Shell.unixConnect s!"{e.dir}/{name}.sock"
    unless raw ≥ 0 do
      throw (IO.userError "input burst could not connect")
    let fd := raw.toUInt64.toUInt32
    let before ← e.daemonWrites name
    let frame := Linger.Session.Wire.encode (.input [0x61])
    -- The daemon reads a connection 64 KiB at a time.
    let burst := ByteArray.mk (List.replicate (8 * (65536 / frame.length)) frame).flatten.toArray
    let (answered, burstMs) ←
      try
        let start ← Os.Shell.monotonicMs
        Os.Shell.writeAll fd burst
        let answered ←
          awaitBy s!"{name} to answer info after the burst" fun deadline =>
              Linger.Session.Shell.Inventory.readInfo fd (some deadline)
        pure (answered.isSome, (← Os.Shell.monotonicMs) - start)
      finally
        Os.Shell.close fd
    let after ← e.daemonWrites name
    return { reading, answered, burstMs, writes := before.bind fun b => after.map (· - b) }
  finally
    e.killAll #[name]

/-- What `burstRun` produced, whatever it cost: an answer after every frame, with fewer than
`inputBurstWriteBudget` write(2) calls where `/proc` counts them. -/
private def inputBurst (e : Env) : IO Unit := do
  let b ← burstRun e
  expect (b.reading && b.answered)
      "an info sent after eight reads of 10,922 input frames each is answered after them"
  expectMeasured b.writes.isSome (b.answered && b.writes.all (· < inputBurstWriteBudget))
      s!"eight reads of 10,922 input frames each cost the daemon fewer than {inputBurstWriteBudget} writes ({b.writes} writes)"

/-- The messages a connection reads on `fd`, decoded as they come, until `dones` of them are
`done`, one refuses (`err`) or the connection ends; reading past `deadline`, in monotonic ms,
throws, which the hang guard reports. -/
private def repliesUntil (fd : UInt32) (dones deadline : Nat) : IO (List Linger.Session.Wire.Msg) :=
  do
  let mut dec : Linger.Session.Wire.Decoder := {}
  let mut got : List Linger.Session.Wire.Msg := []
  while
    (got.filter (· == .done)).length < dones &&
      got.all
        (fun
          | .err _ => false
          | _ => true) do
    let now ← Os.Shell.monotonicMs
    if now ≥ deadline then
      throw (IO.userError "the replies did not come")
    let revs ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (Int32.ofNat (min 100 (deadline - now)))
    if revs[0]! == 0 then
      continue
    match ← Os.Shell.read fd 65536 with
    | none =>
      return got
    | some bs =>
      if bs.isEmpty then
        return got
      let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
      dec := dec'
      got := got ++ msgs
  return got

/-- Two requests in one write, an `info` and a `screen`, are both answered, each by its reply and
the `done` that ends it, and neither is refused, however the operating system cuts a client's
bytes: the framer reads them as two messages, and the session answers every request. -/
private def pipelined (e : Env) : IO Unit := do
  let name := "pipelined"
  try
    let _ ← e.typeIn name #["echo PIPELINED-$((40+2))"]
    let _ ←
      await s!"a capture of {name} to show PIPELINED-42"
          (return has (← e.out #["capture", name]) "PIPELINED-42")
    let raw ← Os.Shell.unixConnect s!"{e.dir}/{name}.sock"
    unless raw ≥ 0 do
      throw (IO.userError "the pipelined requests could not connect")
    let fd := raw.toUInt64.toUInt32
    let got ←
      try
        Os.Shell.writeAll fd
            (ByteArray.mk
              (Linger.Session.Wire.encode .info ++ Linger.Session.Wire.encode .screen).toArray)
        awaitBy s!"{name} to answer two requests written at once" (repliesUntil fd 2)
      finally
        Os.Shell.close fd
    let msgs := got.getD []
    let infos :=
      msgs.filter fun
        | .infoReply _ => true
        | _ => false
    let outputs :=
      msgs.filter fun
        | .output _ => true
        | _ => false
    let refused :=
      msgs.filter fun
        | .err _ => true
        | _ => false
    let screen :=
      String.fromUTF8?
        (ByteArray.mk
          (outputs.flatMap fun
              | .output b => b
              | _ => []).toArray)
    expect
        ((msgs.filter (· == .done)).length == 2 && refused.isEmpty && !infos.isEmpty &&
          screen.any (has · "PIPELINED-42"))
        s!"two requests in one write, info and screen, are both answered ({infos.length} info frames, {outputs.length} screen frames, {(msgs.filter (· == .done)).length} done, refused {refused.map fun | .err b => String.fromUTF8? (ByteArray.mk b.toArray) | _ => none})"
  finally
    e.killAll #[name]

/-- Diagnostic output can fail along with the operation it reports, such as
when checkpoints and logs share a full filesystem. Exercise each recovery path. -/
def failedDiagnostics : IO Unit := do
  let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { st := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] [], listenFd := 0, ptyFd := 0,
      childPid := 0, owned := ← IO.mkRef [],
      saveCkpt := fun _ => throw (IO.userError "injected checkpoint save failure"),
      dropCkpt := throw (IO.userError "injected checkpoint delete failure") }
  let full :=
    (Linger.Session.Buf.bufOffer ptyInCap .empty (ByteArray.mk (Array.replicate ptyInCap 0))).1
  let cases : List (String × IO Bool) :=
    [("checkpoint save", do
        -- the save runs on its own thread; its failure is reported when the daemon collects it
        let (started, now) ← Linger.Session.Shell.Daemon.runEffect rt .checkpoint
        let (_, later) ← Linger.Session.Shell.Daemon.collectSave started true
        pure
            (now.isEmpty &&
              match later with
              | [.checkpointFailed] => true
              | _ => false)),
      ("checkpoint delete", do
        let (_, feedback) ← Linger.Session.Shell.Daemon.runEffect rt .dropCheckpoint
        pure feedback.isEmpty),
      ("input backpressure", do
        let (next, dropped) ← Linger.Session.Shell.Daemon.queuePty { rt with ptyIn := full } [0]
        pure (dropped && next.ptyInFull && Linger.Session.Buf.owedLen next.ptyIn == ptyInCap))]
  let stderr ← IO.getStderr
  for (label, check) in cases do
    let attempts ← IO.mkRef (0 : Nat)
    let broken : IO.FS.Stream :=
      { stderr with
        putStr := fun _ => do
          attempts.modify (· + 1)
          throw (IO.userError "injected diagnostic write failure") }
    let recovered ←
      IO.withStderr broken do
          try
            check
          catch _ =>
            pure false
    expect (recovered && (← attempts.get) == 1)
        s!"{label} recovery survives a failed diagnostic write"

/-- A checkpoint save the disk holds up delays no answer (theorem 10: required work never waits
on optional work). The session starts saved, its first save on disk before `start` answers, and
then its temporary file becomes a FIFO with no reader, once no save holds that file, so that the
next save blocks writing it until this check opens it: the one the session's first tick asks for,
when it comes after the FIFO, or else the one of the detach of a client attached at a size the
session did not have, which leaves it changed. Meanwhile the daemon must still answer `info`,
which a save on its loop would hold up for as long as the save is stuck: past any ceiling, since
only this check ends it. The answer timed is one of a round after the detach, and what the check
then reads from the FIFO is the session's checkpoint: the save was there, stuck, all along. -/
def slowSave (e : Env) : IO Unit := do
  let name := "slow-save"
  let tmp := s!"{e.dir}/{name}.ckpt.tmp"
  let sink := s!"{e.dir}/{name}.read"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
    -- a save that holds the temporary file renames it away once it is written
    let made ←
      await s!"a FIFO to take the place of {name}'s temporary checkpoint" do
          return (← IO.Process.output { cmd := "mkfifo", args := #[tmp] }).exitCode == 0
    let client ← e.spawn #["attach", name] 100 30
    let detached ←
      try
        let attached ← e.awaitClients name 1
        client.detach
        pure attached
      finally
        client.bye (sendDetach := false)
    let left ← e.awaitClients name 0
    let up ← await s!"{name}'s daemon to answer info" (return (← e.info name "pid").isSome)
    let began ← Os.Shell.monotonicMs
    let answered ←
      await s!"{name}'s stuck daemon to answer info" (return (← e.info name "pid").isSome)
    let answerMs := (← Os.Shell.monotonicMs) - began
    let reader ←
      launch <|
          IO.Process.spawn
            { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > \"$2\"", "sh", tmp, sink],
              stdin := .null, stdout := .null, stderr := .null }
    let read ← awaitProcess reader s!"a save of {name} to give the FIFO its bytes"
    let saved ←
      match ← (IO.FS.readBinFile sink).toBaseIO with
      | .ok bytes =>
        pure (Linger.Session.Checkpoint.loadBytes bytes).isSome
      | .error _ =>
        pure false
    expect (startRc == 0 && made && detached && left && up && answered && read == some 0 && saved)
        s!"a daemon whose save is stuck on the disk still answers ({answerMs} ms, read={read}, \
          saved={saved})"
  finally
    -- a reader lets a save still stuck finish, so the session can end
    let reader ←
      launch <|
          IO.Process.spawn
            { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > /dev/null", "sh", tmp],
              stdin := .null, stdout := .null, stderr := .null }
    e.killAll #[name]
    reapOrKill reader 2000

/-- A saved terminal whose history is longer than any pipe holds: 4000 rows of 69 characters and
a line break, about 280 KB, where a pipe holds at most 64 KiB. A function, so that only a check
that saves it computes it, and not every start of this binary, as its probes start it. -/
def longHistory (_ : Unit) : Terminal.Vt.Vt :=
  let rows := (List.range 4000).map fun i => s!"row {i} {String.ofList (List.replicate 60 'x')}"
  (Terminal.Vt.Vt.init 80 24).feedBytes (String.intercalate "\r\n" rows).toUTF8

/-- Save `vt` as the checkpoint of the session `name`, in this directory, as a detach does. -/
def saveSession (e : Env) (name : String) (vt : Terminal.Vt.Vt) : IO Unit :=
  IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt" (Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, []⟩)

/-- An offline reader holds both of a name's locks while it loads the name's checkpoint, and the
daemon a `resume` starts meanwhile waits for them, up to the hang bound (`patient`), rather than
exit; its log says that it found them held. This check holds them itself, as such a reader does,
until the log says so and for a while after (`whileHeld`), longer than the second a daemon waited
for them before it waited for the hang bound. -/
def heldClaim (e : Env) : IO Unit := do
  let name := "offline-reader"
  try
    saveSession e name (longHistory ())
    IO.FS.createDirAll s!"{e.dir}/.locks"
    let locks ←
      [s!"{e.dir}/{name}.lock", s!"{e.dir}/.locks/{name}.lock"].mapM (Os.Shell.flock 0o600)
    let released ← IO.mkRef false
    let release : IO Unit := do
      unless ← released.get do
        released.set true
        for fd in locks do
          if fd ≥ 0 then
            Os.Shell.close fd.toUInt64.toUInt32
    let held ←
      try
        let starter ←
          launch <|
              IO.Process.spawn
                { cmd := e.bin, args := #["resume", name], env := e.procEnv, stdin := .null,
                  stdout := .null, stderr := .null }
        whileHeld
            (await s!"the log of {name} to show the resume waiting for its claim"
              (return has (← e.log name) (claimWaitLine name)))
            (do
              release
              return true)
            stopMs (waitOrKill starter hangMs)
      finally
        release
    let startCode := held.result
    let (sendCode, _, _) ← e.cli #["send", name, "echo resumed-$((40+2))\n"]
    let resumed ←
      await s!"capture of {name} to show resumed-42"
          (return has (← e.out #["capture", name]) "resumed-42")
    expect
        (locks.all (· ≥ 0) && held.taken && held.released && held.outlasted &&
          startCode == some 0 &&
          sendCode == 0 &&
          resumed)
        s!"a daemon started while another process holds the name's locks waits for them, past \
          a second, and resumes (resume exit {startCode}, {held.taken} {held.released} \
          {held.outlasted})"
  finally
    e.killAll #[name]

/-- A command that finds a name another process holds while no daemon answers for it, as an
offline reader holds it while it reads, looks again for up to the hang bound (`patient`), and then
answers as it would have, had nothing held the name: this check holds the name's locks itself, as
such a reader does, for longer than one attempt takes (`whileHeld`), while `ls` lists a name whose
daemon crashed before any save held its session, a read-only and a writable attach visit a session
whose program ended, a viewer leaves one and discards it, and `kill` discards a saved session. -/
def heldReads (e : Env) : IO Unit := do
  let crash := "held-crash"
  let viewed := [("held-view", #["--read-only"]), ("held-attach", #[])]
  let saved := "held-saved"
  let seen := "held-seen"
  try
    -- a crashed daemon's name, whose record says it runs and whose session no save holds, as a
    -- daemon that crashed before its boot's save landed leaves it: once a listing removed its
    -- dead socket, no daemon answers for it
    let (startRc, _, _) ← e.cli #["start", crash, "/bin/cat"]
    let crashed ← e.crashDaemon crash
    let ckpt := s!"{e.dir}/{crash}.ckpt"
    if ← System.FilePath.pathExists ckpt then
      IO.FS.removeFile ckpt
    let _ ← e.cli #["ls"]
    let unlistened := !(← System.FilePath.pathExists s!"{e.dir}/{crash}.sock")
    let (hold, release) ← nameHold e.dir crash
    let listed ← whileHeld hold release stopMs (e.cli #["ls", "--porcelain", crash])
    let (listRc, listOut, listErr) := listed.result
    expect
        (startRc == 0 && crashed && unlistened && listed.taken && listed.released &&
          listed.outlasted &&
          listRc == 0 &&
          (records listOut).contains ("name", crash))
        s!"ls of a crashed daemon's name another process holds waits for the name and lists how \
          its session ended ({listed.taken} {listed.released} {listed.outlasted} {listRc}: \
          {listErr.trimAscii})"
    -- a session whose program ended: either attach shows its screen and, once its viewer
    -- leaves, says how it ended and discards it, and a writable one never runs it again
    for (name, options) in viewed do
      let _ ← e.typeIn name #["echo held-$((6*7)); exec sh -c 'exit 5'"]
      let ended ← await s!"{name} to be listed as ended" (return (← e.state name) == .exitedBad)
      let (hold, release) ← nameHold e.dir name
      let visit ←
        whileHeld hold release stopMs do
            let client ← e.spawn (#["attach"] ++ options ++ #[name]) 80 24
            try
              let shown ← client.awaitNeedle "held-42"
              client.detach
              return (shown, ← drainStr client.fd hangMs)
            finally
              client.bye (sendDetach := false)
      let (shown, told) := visit.result
      expect
          (ended && visit.taken && visit.released && visit.outlasted && shown &&
            has told "ended (status 5)" &&
            !(← System.FilePath.pathExists s!"{e.dir}/{name}.ckpt") &&
            (← e.info name "pid").isNone)
          s!"an attach {options} of an ended session another process holds waits for the name, \
            then tells how its program ended and discards it ({visit.taken} {visit.released} \
            {visit.outlasted} {shown}: {told.trimAscii})"
    -- a session whose program ended, seen: the discard once its viewer leaves waits for the
    -- name, which another process took while it was shown
    let _ ← e.typeIn seen #["echo held-$((6*7)); exec sh -c 'exit 5'"]
    let ended ← await s!"{seen} to be listed as ended" (return (← e.state seen) == .exitedBad)
    let client ← e.spawn #["attach", "--read-only", seen] 80 24
    let (shown, left) ←
      try
        let shown ← client.awaitNeedle "held-42"
        let (hold, release) ← nameHold e.dir seen
        let left ←
          whileHeld hold release stopMs do
              client.detach
              drainStr client.fd hangMs
        pure (shown, left)
      finally
        client.bye (sendDetach := false)
    expect
        (ended && shown && left.taken && left.released && left.outlasted &&
          has left.result "ended (status 5)" &&
          !(← System.FilePath.pathExists s!"{e.dir}/{seen}.ckpt"))
        s!"a viewer that leaves an ended session another process took meanwhile waits for the \
          name and discards the session ({left.taken} {left.released} {left.outlasted} {shown}: \
          {left.result.trimAscii})"
    -- a saved session: `kill` discards it once the name is let go
    saveSession e saved (longHistory ())
    let (hold, release) ← nameHold e.dir saved
    let killed ← whileHeld hold release stopMs (e.cli #["kill", saved])
    let (killRc, _, killErr) := killed.result
    expect
        (killed.taken && killed.released && killed.outlasted && killRc == 0 &&
          !(← System.FilePath.pathExists s!"{e.dir}/{saved}.ckpt"))
        s!"kill of a saved session another process holds waits for the name and discards it \
          ({killed.taken} {killed.released} {killed.outlasted} {killRc}: {killErr.trimAscii})"
  finally
    e.killAll (#[crash, saved, seen] ++ (viewed.map (·.1)).toArray)

/-- Work a request needs never waits on optional work (`bounded`):
`capture --history` of a saved session into a pipe nobody reads waits on its write for as long
as nobody reads, and it lets the name's locks go before it writes, so a resume meanwhile comes
up instead of giving up on the locks after its claim wait. The capture's first byte means it has
loaded and rendered the history, which the pipe cannot hold. -/
def unreadCapture (e : Env) : IO Unit := do
  let name := "unread-capture"
  saveSession e name (longHistory ())
  let capture ←
    launch <|
        IO.Process.spawn
          { cmd := e.bin, args := #["capture", "--history", name], env := e.procEnv, stdin := .null,
            stdout := .piped, stderr := .null }
  try
    let first ← IO.asTask (capture.stdout.read 1) Task.Priority.dedicated
    let writing ←
      if ← await "the capture's first byte" (IO.hasFinished first) then
        pure ((← IO.wait first).toOption.any (·.size == 1))
      else
        pure false
    let resumed ← e.cliTimeout #["resume", name] hangMs
    let up ← await s!"{name} to run its program" (return (← e.info name "pid").isSome)
    expect (writing && resumed.any (·.1 == 0) && up)
        s!"a capture whose reader does not read holds no lock: a resume meanwhile comes up \
          (resume exit {resumed.map (·.1)}, {resumed.map (·.2.2)})"
  finally
    reapOrKill capture 0
    e.killAll #[name]

/-- Run `cmd` with `args` on this process's standard output, made nonblocking first, as another
program may leave a descriptor it hands on, and answer the command's exit status. The flag
belongs to the pipe's open file, which the command shares. Once the pipe takes no more while the
command runs, this creates the file `full`, which a reader that reads nothing waits for. -/
def nonblockingStdout (full cmd : String) (args : List String) : IO UInt32 := do
  Os.Shell.setNonblock Os.Shell.stdoutFd
  let child ← launch <| IO.Process.spawn { cmd, args := args.toArray, stdin := .null }
  let ended ← IO.mkRef (none : Option UInt32)
  let _ ←
    waitFor hangMs do
        if let some code← child.tryWait then
          ended.set (some code)
          return true
        let revs ← Os.Shell.poll #[Os.Shell.stdoutFd] #[Os.Shell.POLLOUT] 0
        if revs[0]! &&& Os.Shell.POLLOUT != 0 then
          return false
        IO.FS.writeFile full ""
        return true
  match ← ended.get with
  | some code =>
    return code
  | none =>
    child.wait

/-- A write that finds its descriptor full waits for the reader and goes on, and never takes it
for a reader that is gone (`Os.write_full_waits`): `capture --history` of a saved session into a
pipe another program left nonblocking, whose reader reads nothing until the capture has filled
the pipe, as that program sees, or has ended, delivers the whole history. -/
def nonblockingReader (e : Env) : IO Unit := do
  let name := "slow-reader"
  saveSession e name (longHistory ())
  let expected :=
    ((Linger.Session.Checkpoint.loadBytes (← IO.FS.readBinFile s!"{e.dir}/{name}.ckpt")).map
          (Terminal.Render.history ·.vt)).getD
      []
  let full := s!"{e.dir}/{name}.full"
  let helper ←
    launch <|
        IO.Process.spawn
          { cmd := (← IO.appPath).toString,
            args := #["--nonblocking-stdout", full, e.bin, "capture", "--history", name],
            env := e.procEnv, stdin := .null, stdout := .piped, stderr := .piped }
  -- the slow reader: nothing is read until the history has filled the pipe or the capture ended
  let ended ← IO.mkRef (none : Option UInt32)
  let _ ←
    await "the capture to fill its pipe, or end" do
        if let some code← helper.tryWait then
          ended.set (some code)
          return true
        System.FilePath.pathExists full
  let filled ← System.FilePath.pathExists full
  let out ← IO.asTask helper.stdout.readBinToEnd Task.Priority.dedicated
  let err ← IO.asTask helper.stderr.readToEnd Task.Priority.dedicated
  let code ←
    match ← ended.get with
    | some code =>
      pure (some code)
    | none =>
      awaitProcess helper "the capture into a full pipe to end"
  let got := ((← IO.wait out).toOption.map (·.toList)).getD []
  let said := ((← IO.wait err).toOption.getD "").trimAscii.toString
  expect (filled && code == some 0 && !expected.isEmpty && got == expected)
      s!"a capture into a nonblocking pipe its reader drains late delivers the whole history \
        (exit {code}, {got.length} of {expected.length} bytes, pipe filled {filled}, '{said}')"

/-- The exit status and standard error of a send that heard `heard` of the daemon of the session
`name`, of the `total` bytes it sent, as linger's client answers and says it
(`Linger.App.client.send`, `Linger.App.client.sendSays`), each line as the command line renders
it. -/
private def sendAnswer (name : String) (total : Nat) (heard : Linger.App.Send.Heard) :
    UInt32 × String :=
  (Linger.App.cli.code (Linger.App.cli.answer (Linger.App.client.send heard)),
    String.join
      ((Linger.App.client.sendSays name total heard).map fun text =>
        Linger.App.cli.render { text }))

/-- `linger send name -` with `payload` on its standard input, which closes once written, so that
the sender reads its end, under the hang guard: its exit status and what it said on standard
error, `none` when it outlived the guard. -/
private def sendPiped (e : Env) (name payload : String) : IO (Option (UInt32 × String)) := do
  let sender0 ←
    launch <|
        IO.Process.spawn
          { cmd := e.bin, args := #["send", name, "-"], env := e.procEnv, stdin := .piped,
            stdout := .null, stderr := .piped }
  let sender ←
    do
      let (input, child) ← sender0.takeStdin
      input.putStr payload
      input.flush
      pure child
  let err ← IO.asTask sender.stderr.readToEnd Task.Priority.dedicated
  let some code ← awaitProcess sender s!"linger send {name} - to end" | return none
  return some (code, ← IO.ofExcept (← IO.wait err))

/-- What a send of text and one of standard input, run at once to the session `name` while its
daemon is stopped, answered: each exit status and what it said on standard error, `none` for one
that outlived the hang guard. -/
private structure Stopped where
  /-- The send of text's. -/
  text : Option (UInt32 × String)
  /-- The send of standard input's. -/
  piped : Option (UInt32 × String)

/-- The command `send` types into the session while its daemon is stopped, given as text, and the
line its shell prints when it runs it, which the command's own echo does not hold. -/
private def stoppedText : String × String := ("echo text-$((20+1))\n", "text-21")

/-- The command `send -` types into the session while its daemon is stopped, and the line its
shell prints when it runs it. -/
private def stoppedPiped : String × String := ("echo piped-$((40+2))\n", "piped-42")

/-- Send `stoppedText` and `stoppedPiped` to the session `name`, whose daemon a SIGSTOP stopped,
both at once: what each answered. -/
private def sendStopped (e : Env) (name : String) : IO Stopped := do
  let text ←
    IO.asTask
        ((·.map fun (code, _, err) => (code, err)) <$> e.cliTimeout #["send", name, stoppedText.1])
        Task.Priority.dedicated
  let piped ← IO.asTask (sendPiped e name stoppedPiped.1) Task.Priority.dedicated
  return { text := ← IO.ofExcept (← IO.wait text), piped := ← IO.ofExcept (← IO.wait piped) }

/-- The command a send types into the session once its daemon runs again, after the sends to it
while it was stopped, and the line its shell prints when it runs it. -/
private def stoppedAfter : String × String := ("echo after-$((30+3))\n", "after-33")

/-- A send to a daemon that cannot answer, as a SIGSTOP stopped one, of text and of standard input:
each asks the daemon's wire level, an `info` request, before it writes anything, which the daemon
does not answer while it is stopped, and so answers late once nothing came for
`Client.replySilenceMs`, saying that nothing was sent, as linger's client answers and says it
(`sendAnswer`); once the daemon runs again, nothing either typed reaches its program, and a send
then does. -/
private def stoppedAnswers (e : Env) (name : String) (stopped : Stopped) : IO Unit := do
  let (late, said) := sendAnswer name 0 .unanswered
  for (form, answer) in [("text", stopped.text), ("standard input", stopped.piped)] do
    expect (answer.any fun (code, err) => code == late && err == said)
        s!"a send of {form} to a stopped daemon answers late once its reply budget passed, \
          saying that nothing was sent \
          ({answer.map fun (code, err) => (code, err.trimAscii.toString)})"
  let (afterCode, _, _) ← e.cli #["send", name, stoppedAfter.1]
  let after ←
    await s!"a capture of {name} to show {stoppedAfter.2}"
        (return has (← e.out #["capture", name]) stoppedAfter.2)
  let screen ← e.out #["capture", name]
  expect (afterCode == 0 && after && !has screen stoppedText.2 && !has screen stoppedPiped.2)
      s!"nothing sent to a stopped daemon reaches its program once it runs again, and a send then \
        does (exit {afterCode})"

/-- A busy daemon, one stopped, lists under its name, marked unknown, keeps its socket, and answers
what was sent to it once it runs again: the only session of its directory. -/
private def busyChecks (e : Env) : IO Unit := do
  -- ── 1. busy daemon still lists correctly ──────────────────────────────────
  let _ ← e.typeIn "busy" #["echo hi"]
  -- captured while the daemon is still HEALTHY, before the SIGSTOP: `info` has to
  -- be answered for `Env.daemonPid` to work. Aborts rather than printing a check:
  -- with no pid there is nothing below this line left to mean anything.
  let some dpid ←
    e.daemonPid "busy" | throw (IO.userError "no daemon answered for 'busy' — nothing to SIGSTOP")
  signalByName dpid "STOP"
  let out ← e.out #["ls"]
  let porc ← e.out #["ls", "--porcelain"]
  let socks ← e.dirNames ".sock"
  let stopped ← sendStopped e "busy"
  signalByName dpid "CONT"
  -- the leading glyph is the status column: a daemon that did not answer within
  -- the reply window is reported as unknown (`Status.icon .unknown`), which is the
  -- designed state for it — so this pins that a row is named by its socket
  -- (`rowFields_name`) *and* that a busy row is not shown as healthy. Compared
  -- against the core's own rendering of that row rather than against a copy of it:
  -- `cmdList` in `Linger.App.Shell` writes `terminalListing paint width` of its rows
  -- straight to stdout, plain and without width into this pipe, and for a socket that
  -- connected but sent nothing back the row is `rowFields name []` plus
  -- `state=live` and `rowStatus (.live [])`.
  let expected :=
    terminalListing .plain none
      [rowFields "busy" (("state", "live") :: statusFields (rowStatus (.live [])))]
  expect (out.toUTF8.toList == expected)
      s!"busy daemon lists under its name, marked unknown (got '{out.trimAscii.toString}')"
  let recs := records porc
  expect
      (recs.contains ("name", "busy") &&
        recs.contains ("status", Linger.Display.Status.name .unknown))
      "porcelain carries the name for a busy daemon"
  expect (socks == ["busy.sock"]) s!"busy daemon keeps its socket ({socks})"
  stoppedAnswers e "busy" stopped
  expect ((← e.cli #["send", "busy", "echo x\n"]).1 == 0) "busy daemon still reachable afterwards"
  e.killAll #["busy"]
  let _ ←
    await s!"{e.dir}/busy.sock to go" (return !(← System.FilePath.pathExists s!"{e.dir}/busy.sock"))

/-- The bytes of the text `stallDropped` sends, one frame, which a daemon whose program left
unread all the input it holds drops whole. -/
private def droppedText : Nat := 100000

/-- The bytes of standard input `stallDropped` sends, 4 times what a daemon holds for its
program. -/
private def droppedPiped : Nat := 16777216

/-- `count` bytes of lines of `y`, each 64 bytes long with its newline, as the flood's are, the last
cut short with none. -/
private def yLines (count : Nat) : String :=
  String.join (List.replicate (count / 64) (String.ofList (List.replicate 63 'y') ++ "\n")) ++
    String.ofList (List.replicate (count % 64) 'y')

/-- The count of dropped bytes the standard error `err` of a send to the session `name` of `total`
bytes tells, when it is exactly what linger's client says of that count (`sendAnswer`). -/
private def droppedSaid (name : String) (total : Nat) (err : String) : Option Nat :=
  let digits := (((err.splitOn " dropped ").drop 1).headD "").toList.takeWhile Char.isDigit
  (String.ofList digits).toNat?.filter fun count =>
    err == (sendAnswer name total (.confirmed count)).2

/-- A send to the stalled session `stall`, whose program left unread all the input its daemon holds
for it, of a text of one frame and of `droppedPiped` bytes of standard input, answers not done,
saying how many of the bytes it sent the daemon dropped, as linger's client answers and says it
(`sendAnswer`): all of the text, dropped whole, and of the standard input all but at most the room
the daemon had left, less than one frame. -/
private def stallDropped (e : Env) : IO Unit := do
  let (textCode, _, textErr) ← e.cli #["send", "stall", yLines droppedText]
  let (dropped, said) := sendAnswer "stall" droppedText (.confirmed droppedText)
  expect (textCode == dropped && textErr == said)
      s!"a send of {droppedText} bytes its daemon dropped whole answers not done, saying so \
        (exit {textCode}, '{textErr.trimAscii.toString}')"
  let piped ← sendPiped e "stall" (yLines droppedPiped)
  let told := piped.bind fun (_, err) => droppedSaid "stall" droppedPiped err
  expect
      (piped.any (·.1 == dropped) &&
        told.any fun count =>
          count ≤ droppedPiped && droppedPiped < count + Linger.Session.Wire.maxPayload)
      s!"a send of {droppedPiped} bytes of standard input past what its daemon holds answers not \
        done, saying how many it dropped \
        ({piped.map fun (code, err) => (code, err.trimAscii.toString)})"

/-- Concurrent starts of one name, the runtime's bounds and what a daemon does under pressure:
every check of the robust suite but those that run beside it in directories of their own. -/
private def mainChecks (e : Env) : IO Unit := do
  -- ── 2. stale socket + concurrent starts -> one owner ──────────────────────
  -- The name is unique to this run so the `ps` scan below cannot see a developer's
  -- own session of the same name (see the module docstring), the same trick
  -- `Env.make` already uses for the directory.
  let claim := s!"claim-{← Os.Shell.getpid}"
  let _ ← e.typeIn claim #["echo one"]
  -- a crashed session is a saved one only once its checkpoint is on disk
  unless
    (←
      await s!"{e.dir}/{claim}.ckpt to exist"
          (System.FilePath.pathExists s!"{e.dir}/{claim}.ckpt")) do
    throw (IO.userError s!"daemon for '{claim}' saved no checkpoint")
  unless (← e.crashDaemon claim) do
    throw (IO.userError s!"daemon for '{claim}' did not crash")
  let stale ← e.dirNames ".sock"
  expect (stale == [s!"{claim}.sock"]) s!"stale socket present for the race ({stale})"
  -- eight concurrent `resume <name>`, spawned before any is waited on
  let cfg : IO.Process.SpawnArgs :=
    { cmd := e.bin, args := #["resume", claim], env := e.procEnv, stdin := .null, stdout := .null,
      stderr := .null }
  let kids ← (List.range 8).mapM fun _ => launch <| IO.Process.spawn cfg
  for k in kids do
    let _ ← k.wait
  -- The daemons serving `claim`, whichever command started them, and the shells they
  -- started, from one `ps` read.
  let census : IO (Nat × Nat) := do
    let ps ← psTable
    let owners :=
      ps.filterMap fun (pid, _, args) =>
        if has args claim && ["__daemon ", "__start ", "__resume "].any (has args ·) then some pid
        else none
    let shells := ps.filter fun (_, ppid, args) => owners.contains ppid && has args "/bin/sh"
    return (owners.length, shells.length)
  let _ ← await "one daemon and one shell to own the name" (return (← census) == (1, 1))
  let (owners, shells) ← census
  expect (owners == 1) s!"exactly one daemon owns the name (got {owners})"
  expect (shells == 1) s!"exactly one shell (got {shells})"
  expect ((← e.cli #["send", claim, "echo y\n"]).1 == 0) "the surviving session is reachable"
  -- a lock file stays while a record names its name, as this session's checkpoint does,
  -- so ours must be among them. Listed BEFORE
  -- the flock probe, because `flock` opens the path with O_CREAT and would make
  -- the presence half of this check true by having run it.
  let locks ← e.dirNames ".lock"
  -- …and present is not held: `flock` returns `-1` when another process holds it,
  -- which is the property the file's existence only hints at. On the failing
  -- branch it returns a held fd, which must be closed or THIS process would own
  -- the name for the rest of the suite.
  let lockFd ← Os.Shell.flock 0o600 s!"{e.dir}/{claim}.lock"
  if lockFd ≥ 0 then
    Os.Shell.close (UInt32.ofNat lockFd.toNatClampNeg)
  expect (locks.contains s!"{claim}.lock" && lockFd == -1) s!"ownership lock file present ({locks})"
  e.killAll #[claim]
  let _ ←
    await s!"{e.dir}/{claim}.sock to go"
        (return !(← System.FilePath.pathExists s!"{e.dir}/{claim}.sock"))
  -- the lock must be re-acquirable once the owner is gone (kernel released it). The old
  -- daemon unlinks its socket before it releases its locks and exits, so `ps` can list
  -- both daemons for a moment.
  let (rerun, _, _) ← e.typeIn claim #["echo three"]
  expect
      (rerun == 0 && (← await "one daemon to own the re-claimed name" (return (← census).1 == 1)))
      "name is re-claimable after the owner exits (no stale lock)"
  e.killAll #[claim]
  -- ── 3. a child that stops reading cannot grow the daemon ──────────────────
  -- `sleep` never reads its stdin, so the pty master's input buffer fills and
  -- `flushPty` stops draining; every `.input` frame after that would append
  -- forever without the `ptyInCap` cap. Input goes in over a raw control
  -- connection (no `.attach`), which `Session.onMsg .input` routes to `.typePty`,
  -- whose drop the session counts for the connection.
  --
  -- The payload is newline-terminated lines, not one long run of 'x', and that is
  -- load-bearing on macOS: there a nonblocking write of an unterminated blob to a
  -- pty master whose slave is not reading *succeeds* forever (measured: 98 MB in
  -- 3 s), because the BSD tty layer discards an over-long canonical line instead
  -- of pushing back, so `ptyIn` never grew and the cap never tripped. With lines
  -- it is EAGAIN after ~1 KB, as on Linux.
  let _ ← e.typeIn "stall" #["echo STALL-$((40+2)); exec sleep 600"]
  let _ ←
    await "capture of stall to show STALL-42"
        (return has (← e.out #["capture", "stall"]) "STALL-42")
  -- only whether a daemon answers matters here, not its pid
  let sp ← e.daemonPid "stall"
  if sp.isSome then
    let r ← Os.Shell.unixConnect s!"{e.dir}/stall.sock"
    let sock := UInt32.ofNat r.toNatClampNeg
    -- the frame is built by the implementation's own codec: `.input` is
    -- `Wire.Msg.tag 0` and the length is `Wire.writeU32`, so a tag renumbering is
    -- a compile-time fact here instead of a silently-ignored frame. 262144 B is
    -- `Wire.maxPayload` exactly — the largest legal frame, which is what makes 64
    -- of them ~4x the cap.
    let payload := (List.replicate 4096 (List.replicate 63 (0x78 : UInt8) ++ [0x0A])).flatten
    let frame := ByteArray.mk (Linger.Session.Wire.encode (.input payload)).toArray
    for _ in List.range 64 do -- 16 MiB, ~4x the cap
      Os.Shell.writeAll sock frame
    Os.Shell.close sock
    -- the daemon logs the cap once on the transition into backpressure; its stderr
    -- is an O_APPEND file, so give the write a moment to land. The reported
    -- pending count is the bounded-buffer property itself — a full buffer that
    -- stayed <= cap is exactly "the child could not grow us".
    let _ ←
      await "the stalled daemon to report its full input buffer"
          (return (parseFull (← e.log "stall")).isSome)
    let log ← e.log "stall"
    let m := parseFull log
    expect m.isSome "daemon reports the full input buffer"
    -- …and the cap it reports is `Daemon.ptyInCap`, not merely some number it also
    -- compared itself against
    expect (m.any fun (p, c) => p ≤ c && c == ptyInCap)
        "pending stayed within the cap, and the cap is Daemon.ptyInCap"
    expect (countFull log == 1) "logged once on the edge, not per dropped chunk"
    expect ((← e.cli #["send", "stall", "echo x\n"]).1 == 0)
        "the stalled session is still reachable"
    stallDropped e
    e.killAll #["stall"]
  else
    expect false "stall daemon started"
  -- ── 4. a held ownership lock makes a failed connect non-stale ─────────────
  let heldName := "lock-held"
  let heldSocket := s!"{e.dir}/{heldName}.sock"
  let heldLock ← Os.Shell.flock 0o600 s!"{e.dir}/{heldName}.lock"
  if heldLock < 0 then
    throw (IO.userError "could not acquire lock-held test lock")
  IO.FS.writeFile heldSocket "not-a-socket" -- failed connect while the name is owned
  let (heldRc, heldOut, heldErr) ← e.cli #["ls"]
  let heldSocks ← e.dirNames ".sock"
  expect (heldRc == 0 && heldSocks.contains s!"{heldName}.sock" && has heldOut heldName)
      s!"list preserves a failed-connect owned socket (rc={heldRc}, sockets={heldSocks}, out='{heldOut}', err='{heldErr}')"
  Os.Shell.close heldLock.toUInt64.toUInt32
  try
    IO.FS.removeFile heldSocket
  catch _ =>
    pure ()
  -- ── 5. info has an absolute deadline, not a silence deadline ──────────────
  -- The stream lasts until its peer is gone or twice `hangMs`, so a listing that waited for
  -- silence would still be running at `hangMs`, while one that kept its deadline ends.
  let streamPath := s!"{e.dir}/streaming.sock"
  let streamReady := s!"{e.dir}/streaming.ready"
  let self ← IO.appPath
  let streamServer ←
    launch <|
        IO.Process.spawn
          { cmd := self.toString, args := #["--stream-info-server", streamPath, streamReady],
            stdout := .null, stderr := .null }
  unless (← await s!"{streamReady} to exist" (System.FilePath.pathExists streamReady)) do
    throw (IO.userError "streaming info server did not become ready")
  let listing ←
    launch <|
        IO.Process.spawn
          { cmd := e.bin, args := #["ls"], env := e.procEnv, stdout := .null, stderr := .null }
  let listCode ← awaitProcess listing "ls beside a daemon that streams info to end"
  let streamCode ← awaitProcess streamServer "the streaming info server to end"
  expect (listCode == some 0 && streamCode == some 0)
      "continuous info traffic cannot extend the request deadline"
  -- An answer that came before the deadline is read though the reader looks only after it: the
  -- daemon's answer waits in the socket, and the deadline has passed when the reader first looks.
  let latePath := s!"{e.dir}/late-info.sock"
  let lateListener ← Os.Shell.unixListen latePath
  Os.Shell.setNonblock lateListener
  try
    let raw ← Os.Shell.unixConnect latePath
    unless raw ≥ 0 do
      throw (IO.userError "the late reader could not connect")
    let reader := raw.toUInt64.toUInt32
    try
      let some daemon ←
        acceptWithin lateListener
            hangMs | throw (IO.userError "the late reader's daemon accepted nothing")
      try
        -- longer than one read, which the socket holds whole until the reader looks
        let padding := "".pushn 'x' 70000
        Linger.Session.Shell.Client.sendMsg daemon (.infoReply "pid\t42\n".toUTF8.toList)
        Linger.Session.Shell.Client.sendMsg daemon
            (.infoReply s!"padding\t{padding}\n".toUTF8.toList)
        Linger.Session.Shell.Client.sendMsg daemon .done
        let read ←
          (Linger.Session.Shell.Inventory.readInfo reader (some (← Os.Shell.monotonicMs))).toBaseIO
        let (answered, how) :=
          match read with
          | .ok fields =>
            (fields.contains ("pid", "42") && fields.contains ("padding", padding), "read")
          | .error err => (false, toString err)
        expect answered
            s!"an info answer that came before its deadline is read whole though the reader \
                looks only after it ({how})"
      finally
        Os.Shell.close daemon
    finally
      Os.Shell.close reader
  finally
    Os.Shell.close lateListener
    IO.FS.removeFile latePath
  -- ── 6. one listener round accepts at most the pure roster cap ─────────────
  let acceptPath := s!"{e.dir}/accept-bound.sock"
  let lfd ← Os.Shell.unixListen acceptPath
  Os.Shell.setNonblock lfd
  let (sleepPid, ptyFd) ← launch <| Os.Shell.spawnPty 80 24 "" "sleep" #["600"]
  Os.Shell.setNonblock ptyFd
  let mut peers : Array UInt32 := #[]
  for _ in List.range (2 * maxClients) do
    let fd ← Os.Shell.unixConnect acceptPath
    if fd ≥ 0 then
      peers := peers.push fd.toUInt64.toUInt32
  let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { st := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] [], listenFd := lfd, ptyFd,
      childPid := sleepPid, owned := ← IO.mkRef [], saveCkpt := fun _ => pure (),
      dropCkpt := pure () }
  let (bounded, connected) ← Linger.Session.Shell.Daemon.pollRound rt
  expect
      (peers.size == 2 * maxClients && bounded.conns.length ≤ maxClients &&
        connected.length ≤ maxClients)
      s!"one poll round accepts at most maxClients ({bounded.conns.length})"
  for c in bounded.conns do
    Os.Shell.close c.fd
  for fd in peers do
    Os.Shell.close fd
  Os.Shell.close lfd
  Os.Shell.close ptyFd
  Os.Shell.kill sleepPid 9
  let _ ←
    await "the killed sleep to be reaped" do
        return (← Os.Shell.waitpidNohang sleepPid) != -1
  try
    IO.FS.removeFile acceptPath
  catch _ =>
    pure ()
  -- ── 7. the slow-client output cut is wired into the real runtime ──────────
  let cutPath := s!"{e.dir}/output-cut.sock"
  let cutListen ← Os.Shell.unixListen cutPath
  let cutPeerRaw ← Os.Shell.unixConnect cutPath
  let cutFdRaw ← Os.Shell.accept cutListen
  let cutPeer := cutPeerRaw.toUInt64.toUInt32
  let cutFd := cutFdRaw.toUInt64.toUInt32
  Os.Shell.setNonblock cutFd
  let id := cutFd.toNat
  let st0 := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
  let st := (Linger.Session.step st0 (.connected id)).1
  let full := ByteArray.mk (Array.replicate outbufCap (0 : UInt8))
  let q := (Linger.Session.Buf.bufEnqueue outbufCap .empty full).1
  let cutRt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { st, listenFd := cutListen, ptyFd := cutFd, childPid := 1,
      conns := [{ fd := cutFd, out := q }], owned := ← IO.mkRef [cutFd],
      saveCkpt := fun _ => pure (), dropCkpt := pure () }
  let (cutRt', follow) ← Linger.Session.Shell.Daemon.runEffect cutRt (.send id .done)
  let peerEof ← Os.Shell.read cutPeer 1
  let pumped ← Linger.Session.Shell.Daemon.pump cutRt' follow
  let attached := (Linger.Session.infoFields pumped.st).find? (·.1 == "clients") |>.map (·.2)
  let closed :=
    match follow with
    | [.closed got] => got == id
    | _ => false
  expect
      (Linger.Session.Buf.owedLen q == outbufCap && (cutRt'.conn? cutFd).isNone && closed &&
        peerEof.isNone &&
        attached == some "0")
      "crossing outbufCap closes the peer and feeds .closed into the session"
  Os.Shell.close cutPeer
  Os.Shell.close cutListen
  try
    IO.FS.removeFile cutPath
  catch _ =>
    pure ()
  -- ── 8. cancelling an unread reply cannot kill the session ────────────────
  let resetName := "peer-reset"
  try
    let _ ← e.typeIn resetName #["true"]
    let initialPid ← e.info resetName "pid"
    let raw ← Os.Shell.unixConnect s!"{e.dir}/{resetName}.sock"
    unless raw ≥ 0 do
      throw (IO.userError "unread-reply peer could not connect")
    let fd := raw.toUInt64.toUInt32
    let ready ←
      try
        Os.Shell.writeAll fd (ByteArray.mk (Linger.Session.Wire.encode .info).toArray)
        let revs ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (Int32.ofNat hangMs)
        pure (revs[0]! &&& Os.Shell.POLLIN != 0)
      finally
        Os.Shell.close fd
    -- The echoed input does not contain the contiguous output marker.
    let sent ← e.cliTimeout #["send", resetName, "printf 'PEER-%s\\n' 'ALIVE'\n"] hangMs
    let ran ←
      await s!"a capture of {resetName} to show PEER-ALIVE" do
          let captured ← e.cliTimeout #["capture", resetName]
          return captured.any fun (rc, text, _) => rc == 0 && has text "PEER-ALIVE"
    let finalPid ← e.info resetName "pid"
    expect
        (ready && initialPid.isSome && finalPid == initialPid &&
          sent.any (fun (rc, _, _) => rc == 0) &&
          ran)
        "closing a peer with an unread reply preserves the same usable session shell"
  finally
    e.killAll #[resetName]
  -- ── 9. a starting daemon waits out an offline reader ───────────────────────
  -- A daemon that finds both locks free logs no wait. It claims them before it
  -- reports to `start`, so the log is complete when `start` returns.
  let free := "free-claim"
  try
    let (code, _, _) ← e.typeIn free #["true"]
    let log ← e.log free
    let shown := log.trimAscii.toString.replace "\n" "; "
    expect (code == 0 && !has log (claimWaitLine free))
        s!"a daemon that finds its locks free logs no wait (exit {code}, log '{shown}')"
  finally
    e.killAll #[free]
  -- ── 10. a capture its reader does not read holds no lock ──────────────────
  unreadCapture e
  -- ── 11. a write that finds its pipe full waits for the reader ─────────────
  nonblockingReader e
  hostileInput e
  inputBurst e
  pipelined e
  failedDiagnostics
  slowSave e

/-- The robust suite: runtime boundaries under adverse timing. Concurrent starts of one name,
and a resume while another process holds the name's locks, exercise the operating system's
lock contract. The checks that wait out a stopped daemon, a held name or a daemon's descriptor
pressure run beside the rest (`together`), each in a directory of its own (`Env.apart`, and the
pressure daemon's own), since a listing looks at every session of its directory. -/
def run : IO UInt32 :=
  Env.suite "robust" fun e => do
    together
        [busyChecks (← e.apart "busy"), heldClaim (← e.apart "claim"), heldReads (← e.apart "held"),
          admissionPressure e, mainChecks e]

end Linger.Session.Suites.Robust
