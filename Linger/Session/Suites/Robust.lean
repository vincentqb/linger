module

public import Verify.Harness
import Linger.App.WorldCode.Api
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Process
import Linger.Os.CoreCode.Answer
import Terminal.CoreCode.Render
import Linger.Display.CoreCode.Listing
import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.WorldCode.Daemon.Writers
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Client
import Linger.Session.Suites.Quiet
import Linger.Session.Suites.Upgrade
public import Linger.Session.CoreSpec
import Linger.Session.Suites.Worker

public section

/-! # Linger.Session.Suites.Robust — runtime boundaries under adverse timing

The suite covers busy-daemon listing, full queues of connections, name ownership,
bounded child input, lock-aware stale cleanup, absolute info deadlines, bounded accept rounds, the
slow-client output cut, a daemon starting while its locks are held or with
its locks free, a capture whose reader does not read, which holds no lock,
one into a nonblocking pipe, which waits for its reader, two requests in one write, which
are both answered, and the writes the disk holds up past a fence: what a daemon tells meanwhile,
how it answers as its ended session while it holds the name for them, and what is on disk once
they land. Two premises are not optional:

* **SIGSTOP and SIGCONT are sent by this platform's numbers.** On Linux SIGSTOP is 19
  and SIGCONT is 18; on macOS/BSD SIGSTOP is **17**, SIGCONT is **19** and 18 is
  SIGTSTP — so a hardcoded `kill dpid 19` would send SIGCONT to a running daemon
  (check 1 fails, nothing was ever stopped) and a hardcoded `18` would then send
  SIGTSTP and wedge the rest of the suite. `Os.Shell.sigstop` and `Os.Shell.sigcont`
  hold each platform's numbers in one place, and each goes through the daemon's pin
  (`Env.daemon`), so that it reaches that daemon or nothing.
  `Env.crashDaemon`'s SIGKILL needs no such care — 9 is fixed by POSIX;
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
   reading — dropping its terminal's answers until it does` -/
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

/-- What the daemon at the other end of `fd` answers an `info`, waited for until `deadline` on the
monotonic clock (`Inventory.askInfo`); a failure that says why when it gave no answer. -/
private def infoOn (fd : UInt32) (deadline : Nat) : IO (List (String × String)) := do
  let waiting ← Linger.Session.Shell.Client.Waiting.quietly (some deadline)
  match ← Linger.Session.Shell.Inventory.askInfo fd waiting with
  | .ok fields =>
    return fields
  | .error (_, why) =>
    throw (IO.userError why)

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
  makeClosed pressure.dir
  let socketPath := s!"{pressure.dir}/pressure.sock"
  let logPath := s!"{pressure.dir}/daemon.log"
  let marker := s!"{pressure.dir}/alive"
  -- how many descriptors the daemon may hold
  let limit := 24
  -- the daemon's request, whose command this stands for until the daemon answers
  let waiting ← standFor s!"{pressure.dir}/pressure.report"
  let server ←
    launch <|
        spawnGuarded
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
      let .ok fd ← Os.Shell.unixConnect socketPath | return false
      owned.modify (·.push fd)
      return true
    let listens ←
      try
        await "the descriptor-pressure daemon to listen" listen
      finally
        closeEverywhere waiting
    unless listens do
      throw (IO.userError "descriptor-pressure daemon did not listen")
    let control := (← owned.get)[0]!
    -- an answer on the control connection comes from a round of the daemon's loop that began
    -- after the request was sent
    let answered : IO Nat := do
      let _ ← infoOn control ((← Os.Shell.monotonicMs) + hangMs)
      Os.Shell.monotonicMs
    let initial ← infoOn control ((← Os.Shell.monotonicMs) + hangMs)
    let some pidText :=
      initial.find? (·.1 == "pid") |>.map
        (·.2) | throw (IO.userError "descriptor-pressure daemon did not report its child")
    let some pid := pidText.toNat? | throw (IO.userError "invalid child pid")
    child.set (some pid.toUInt32)
    -- the clients are the worker's, whose holder has its own descriptors, as many as this
    let serving := (← workerOf server.pid).getD server.pid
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
          let (_, files) ← heldFiles serving
          before.set files
          return !files.any (writing ·.2)
    unless settled do
      throw (IO.userError "descriptor-pressure daemon did not settle its first writes")
    for _ in List.range maxClients do
      if let .ok peer← Os.Shell.unixConnect socketPath true then
        owned.modify (·.push peer)
    let exhausted ←
      await "the pressure daemon's log to show its accept failing" do
          let log ← IO.FS.readFile logPath
          return has log "accept:"
    expect exhausted "descriptor pressure reaches the daemon's accept syscall"
    let held ← before.get
    let alone ←
      if exhausted && measured then
        await "the pressure daemon to hold exactly its own files at the limit" do
            let (count, files) ← heldFiles serving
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
        let current ← infoOn control ((← Os.Shell.monotonicMs) + hangMs)
        let line ← pressure.line "pressure"
        try
          Os.Shell.writeAll line s!"printf alive > {shellQuote marker}\n".toUTF8
        finally
          Os.Shell.close line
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
      discard <| e.signalOwn pid 9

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
(`Framer.release_length`), so that a round steps at most one of them before another connection's
request; the robust suite checks that the running daemon keeps up and
`Linger.Session.Suites.Perf` reports what that costs. The write also carries 200 CHT/CBT
pairs of 999 steps each; a tab step that scans every column would make each pair O(cols²).
Every wait is `hangMs`, which only a hang outlasts. -/
def hostileRun (e : Env) : IO Hostile := do
  let name := "hostile"
  try
    e.typeIn name #["true"]
    let _ ← e.cli #["resize", name, "1000", "1000"]
    let counts :=
      String.join (["S", "T", "I", "Z", "@", "L", "M", "P", "X"].map (s!"\\033[65535{·}"))
    let tabs := s!"{e.dir}/hostile-tabs"
    IO.FS.writeFile tabs (String.join (List.replicate 200 "\x1b[999I\x1b[999Z"))
    let start ← Os.Shell.monotonicMs
    e.typeIn name #[s!"printf '{counts}'; cat {tabs}; echo HOSTILE-$((40+2))"]
    let written ←
      await s!"a capture of {name} to show HOSTILE-42"
          (return has (← e.out #["capture", name]) "HOSTILE-42")
    let writeMs := (← Os.Shell.monotonicMs) - start
    let fd ← connectedOr "history flood" (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
    let (answered, infoMs) ←
      try
        let flood := (List.replicate 1000 (Linger.Session.Wire.encode .history)).flatten
        Os.Shell.writeAll fd (ByteArray.mk flood.toArray)
        let start ← Os.Shell.monotonicMs
        -- an info conversation of its own under the hang guard, not a listing under its answer
        -- window, so that only a daemon that stopped answering fails it
        let other ←
          connectedOr "the info after the history flood"
              (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
        let info ←
          try
            awaitBy s!"{name} to answer info after the history flood" fun deadline =>
                infoOn other deadline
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

/-- The daemon's peak resident set after `floodRun`'s output, in KiB: about four times the
49,084 KiB measured when it was set, where a feed that kept every state of a read alive, and
copied the history's arrays for every row it pushed, reached 544,476 KiB. -/
def floodBudgetKb : Nat := 200000

/-- What `floodRun` saw: whether the daemon kept up, how long it took and what it held. -/
structure Flood where
  /-- Whether the screen showed the marker the program prints after its output. -/
  shown : Bool
  /-- Milliseconds from typing the command to the marker on the screen. -/
  floodMs : Nat
  /-- The daemon's peak resident set in KiB, where `/proc` reports it. -/
  peak : Option Nat

/-- How many bytes each of `floodRun`'s two floods prints. -/
def floodBytes : Nat := 200000

/-- A program that prints `floodBytes` bare newlines, then `floodBytes` bytes of `y` lines, as fast
as the daemon reads them: each newline past the first screen scrolls a row into the history, full
after the first reads, and a read of the terminal, at most 4 KiB on Linux, holds up to 2,048 rows.
The mediator steps each byte in place (`Terminal.Mediation.feed_eq_feedLinear`), so what the
daemon holds does not grow with the rows a read pushes, where a feed that kept each byte's state
alive to the read's end would hold a copy of the history's arrays for each row the read pushed.
Each flood ends at its size (`head -c`), so the check signals nothing. Every wait is `hangMs`,
which only a hang outlasts. -/
def floodRun (e : Env) : IO Flood := do
  let name := "flood"
  try
    let start ← Os.Shell.monotonicMs
    e.typeIn name
        #[s!"yes '' | head -c {floodBytes}; yes | head -c {floodBytes}; echo FLOOD-$((40+2))"]
    let shown ←
      await s!"a capture of {name} to show FLOOD-42"
          (return has (← e.out #["capture", name]) "FLOOD-42")
    let floodMs := (← Os.Shell.monotonicMs) - start
    -- A daemon that did not keep up cannot be measured; the check fails on `shown`.
    let peak ←
      if shown then
        e.daemonPeakKb name
      else
        pure none
    return { shown, floodMs, peak }
  finally
    e.killAll #[name]

/-- What `floodRun` produced: a daemon that kept up with its two floods, each row of them pushed
into a full history, within its memory budget where `/proc` reports it. -/
private def outputFlood (e : Env) : IO Unit := do
  let f ← floodRun e
  expect f.shown
      "a session whose program floods bare newlines, then y lines, shows what it prints after them"
  expectMeasured f.peak.isSome (f.shown && f.peak.all (· ≤ floodBudgetKb))
      s!"after {2 * floodBytes} bytes of output, each row pushed into a full history, the daemon's peak resident set stays within {floodBudgetKb} KiB ({f.peak} KiB, {f.floodMs} ms)"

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
    e.typeIn name #["echo PIPELINED-$((40+2))"]
    let _ ←
      await s!"a capture of {name} to show PIPELINED-42"
          (return has (← e.out #["capture", name]) "PIPELINED-42")
    let fd ← connectedOr "the pipelined requests" (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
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

/-- The words a client said what its person typed in, while that went over this wire, are words
linger does not know: bytes under tag 0, which now carries none, and tags 22 and 23, each framed as
the versions that said it framed it (`Wire.frame`), tag 23 with the keys the last of them read, get
a client that attached to type the refusal of a message the daemon does not know, each, and nothing
of them reaches the program: the session goes on with its client, and what is typed at its keyboard
after them runs. -/
private def retiredWords (e : Env) : IO Unit := do
  let name := "retired"
  try
    e.typeIn name #["echo RETIRED-$((40+2))"]
    let up ← e.awaitCapture name "RETIRED-42"
    let fd ← connectedOr "the retired words" (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
    try
      Linger.Session.Shell.Client.sendMsg fd (.attach .writable 80 24)
      let attached ← e.awaitClients name 1
      -- everything the connection receives, decoded from its first byte
      let stream ← IO.mkRef ByteArray.empty
      let refusals : IO Nat := do
        let msgs := (({} : Linger.Session.Wire.Decoder).feed (← stream.get).toList).2
        return (msgs.filter (· == .err "unknown message".toUTF8.toList)).length
      -- a line the program would run, had the daemon typed it: the check reads its expansion
      let line (tag : UInt8) : String := s!"echo retired-{tag}-$((6*7))"
      -- tag 0 carried the bytes typed, and tag 23 the keys pressed, each a kind, 0, a name, 0 and
      -- its character's code point or 1 for Enter, and its modifiers, none: the line, then Enter
      let pressed (text : String) : List UInt8 :=
        (text.toList.flatMap fun c => [0, 0, UInt8.ofNat c.toNat, 0]) ++ [0, 1, 0]
      let mut refused := true
      for (tag, payload) in
        [((0 : UInt8), (line 0 ++ "\r").toUTF8.toList), (22, "5".toUTF8.toList),
          (23, pressed (line 23))] do
        let before ← refusals
        Os.Shell.writeAll fd (ByteArray.mk (Linger.Session.Wire.frame tag payload).toArray)
        let heard ←
          await s!"the daemon of {name} to refuse a message of tag {tag}" do
              let ready ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] 100
              if ready[0]! &&& Os.Shell.POLLIN != 0 then
                if let some bytes← Os.Shell.read fd 65536 then
                  stream.modify (· ++ bytes)
              return (← refusals) == before + 1
        refused := refused && heard
      -- a line typed at the keyboard once the refusals were heard runs, so one of the words,
      -- before it, would have
      let (sendRc, _, _) ← e.cli #["send", name, "echo after-$((1+1))\n"]
      let ran ← e.awaitCapture name "after-2"
      let history ← e.out #["capture", "--history", name]
      -- the tags whose line the program ran
      let typed := [(0 : UInt8), 23].filter fun tag => has history s!"retired-{tag}-42"
      let kept := (← e.info name "clients") == some "1"
      expect (up && attached && refused && sendRc == 0 && ran && typed.isEmpty && kept)
          s!"a client that says tag 0 with a payload, tag 22 or tag 23, the words that what a \
            person typed went over the wire in, is refused, each as a message the daemon does not \
            know, types nothing at the program, and the session goes on with it ({up}, {attached}, \
            {refused}, {sendRc}, {ran}, the program ran the lines of tags {typed}, {kept})"
    finally
      Os.Shell.close fd
  finally
    e.killAll #[name]

/-- Diagnostic output can fail along with the operation it reports, such as
when checkpoints and logs share a full filesystem. Exercise each recovery path. -/
def failedDiagnostics : IO Unit := do
  let rt ← Worker.still (Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] [])
  let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { rt with
      saveCkpt := fun _ _ => throw (IO.userError "injected checkpoint save failure"),
      dropCkpt := throw (IO.userError "injected checkpoint delete failure") }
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
        -- the delete runs on its own thread too, and only once the session asked for its end
        -- record: its failure is reported when the daemon collects it, and fed back to no one
        let (started, now) ←
          Linger.Session.Shell.Daemon.runEffect { rt with recorded := true } .dropCheckpoint
        let (_, later) ← Linger.Session.Shell.Daemon.collectSave started true
        pure (now.isEmpty && later.isEmpty)),
      ("input backpressure", do
        let next ← Linger.Session.Shell.Daemon.queuePty { rt with owed := ptyInCap } [0]
        pure (next.ptyInFull && next.owed == ptyInCap && next.round.input.isEmpty))]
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
on optional work). Once the session started, its checkpoint's temporary file becomes a FIFO with
no reader, once no save holds that file, so that the next save blocks writing it until this check
opens it: the session's first, which its first tick asks for, when it comes after the FIFO, or
else the one of the detach of a client attached at a size the session did not have, which leaves
it changed. Meanwhile the daemon must still answer `info`,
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
  IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt"
    (Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [], none⟩)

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
    let locks ← [s!"{e.dir}/{name}.lock", s!"{e.dir}/.locks/{name}.lock"].mapM (holdLock 0o600)
    let released ← IO.mkRef false
    let release : IO Unit := do
      unless ← released.get do
        released.set true
        for fd in locks do
          if fd ≥ 0 then
            closeEverywhere fd.toUInt64.toUInt32
    let held ←
      try
        let starter ←
          launch <|
              spawnGuarded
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
whose program ended, a typist leaves one and discards it, `kill` discards a saved session, and
`resume` says that no session holds a name none holds. -/
def heldReads (e : Env) : IO Unit := do
  let crash := "held-crash"
  let viewed := [("held-view", #["--read-only"]), ("held-attach", #[])]
  let saved := "held-saved"
  let seen := "held-seen"
  let missing := "held-missing"
  -- end a session's program and wait until its daemon lets the name go, which it holds for its last
  -- writes after it lists the session as ended
  let finish (name : String) : IO Bool := do
    e.typeIn name #["echo held-$((6*7)); exec sh -c 'exit 5'"]
    let ended ← await s!"{name} to be listed as ended" (return (← e.state name) == .exitedBad)
    let freed ←
      await s!"the daemon of {name} to let its name go"
          (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)
    return ended && freed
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
    -- leaves, says how it ended; a writable one, a typist's, then discards it and never runs it
    -- again, and a read-only one keeps it (`Recovery.visit`)
    for (name, options) in viewed do
      let ended ← finish name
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
      let watched := options.contains "--read-only"
      expect
          (ended && visit.taken && visit.released && visit.outlasted && shown &&
            has told "ended (status 5)" &&
            (← System.FilePath.pathExists s!"{e.dir}/{name}.ckpt") == watched &&
            (← e.info name "pid").isNone)
          s!"an attach {options} of an ended session another process holds waits for the name, \
            then tells how its program ended and {if watched then "keeps" else "discards"} it \
            ({visit.taken} {visit.released} {visit.outlasted} {shown}: {told.trimAscii})"
    -- a session whose program ended, seen by a typist: the discard once the typist leaves waits
    -- for the name, which another process took while it was shown
    let ended ← finish seen
    let client ← e.spawn #["attach", seen] 80 24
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
        s!"a typist that leaves an ended session another process took meanwhile waits for the \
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
    -- a name no session holds: only a holder of its locks says so, so `resume` says it once the
    -- name is let go, its daemon having taken the locks, and that daemon, having told it, leaves
    -- nothing of the name by the time the command answers, its log and its locks included
    let (hold, release) ← nameHold e.dir missing
    let resumed ← whileHeld hold release stopMs (e.cli #["resume", missing])
    let (resumeRc, _, resumeErr) := resumed.result
    let said := s!"linger: no session '{missing}'"
    let files :=
      [s!"{missing}.ckpt", s!"logs/{missing}.log", s!"{missing}.lock", s!".locks/{missing}.lock"]
    let left ← files.filterM fun file => System.FilePath.pathExists s!"{e.dir}/{file}"
    expect
        (resumed.taken && resumed.released && resumed.outlasted && resumeRc == 127 &&
          has resumeErr said &&
          left.isEmpty)
        s!"a resume of a name no session holds, which another process holds, waits for the name, \
          then says that no session holds it and leaves nothing of the name, its daemon's log \
          and its locks included ({resumed.taken} {resumed.released} {resumed.outlasted} \
          {resumeRc}: {resumeErr.trimAscii}; left {left})"
  finally
    e.killAll (#[crash, saved, seen, missing] ++ (viewed.map (·.1)).toArray)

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
        spawnGuarded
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
        spawnGuarded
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

/-- What a command says on standard error as it waits for the daemon of the session `name`, which
has answered nothing yet (`Env.waits`), as the command line renders linger's client's line
(`Client.Policy.waitingSays`). -/
private def waitsLine (name : String) : String :=
  Linger.App.cli.render { text := Linger.App.client.waitingSays name false }

/-- How long a check holds what every command waits for: past the ten seconds after which a command
once gave up on a daemon that says nothing. -/
private def pastSilenceMs : Nat := Linger.Session.process.replyMs + 1000

/-- **Every command that asks a session's daemon for something waits for it** (`answers_true`):
while the daemon is stopped, its worker and its holder, as a host that stalls all of it stops it, a
capture, a resize, a detach, a rename, a start and a resume each say once that nothing answers for
the session yet, and wait, past the ten seconds after which they once gave up; and once the daemon
runs again each does its work: the capture shows the screen, the session takes its size and its new
name, the start answers that the session is running, and the resume leaves it as it is, neither
having begun a daemon meanwhile. A holder that ran would end a worker that says nothing to those
who knock for that long (`Shell.Client.knock`), so the worker alone is stopped after that, and for
less long: stopped again, it has an attach say so and wait, which shows the session once it runs
again; and stopped once more, a kill and a wait say so and wait too, the kill having asked it for
nothing, and once it runs again the kill ends the session and the wait answers how it ended. -/
private def frozenChecks (e : Env) : IO Unit := do
  let name := "frozen"
  let renamed := "thawed"
  let done := Linger.Os.Answer.code .done
  e.typeIn name #["echo ready-$((1+1))"]
  let ready ← e.awaitCapture name "ready-2"
  let pid ← e.info name "pid"
  let some served ←
    e.served name | throw (IO.userError s!"no daemon answered for {name}: nothing to stop")
  -- the worker, and then the holder
  let whole := served.worker.toList ++ [served.holder]
  let worker := whole.take 1
  let stop (pins : List Os.Shell.Pin) : IO Bool :=
    pins.allM fun pin => do
      return (← pin.signal Os.Shell.sigstop) &&
          (← await s!"the process {pin.pid} of the daemon of {name} to stop" (stopped pin.pid))
  let run (pins : List Os.Shell.Pin) : IO Unit := do
    for pin in pins do
      discard <| pin.signal Os.Shell.sigcont
  let failing (ran : List (HeldUp × UInt32)) : List String :=
    ran.filterMap fun (did, code) =>
      if did.waited && did.code == some code then none
      else some s!"{did.args}: waited={did.waited}, {did.code} {did.err.quote}"
  -- the requests under way for a daemon of the commands' own, whose wait locks are there
  let begun ← IO.mkRef ([] : List String)
  try
    let held ← stop whole
    let commands : List (Array String × UInt32) :=
      [(#["capture", name], done), (#["resize", name, "90", "25"], done), (#["detach", name], done),
        (#["rename", name, renamed], done),
        (#["start", name, "/bin/sh"], Linger.Os.Answer.code .notDone), (#["resume", name], done)]
    let ran ←
      e.heldUp (commands.map fun (args, _) => { args, says := waitsLine name }) pastSilenceMs do
          try
            for file in ← System.FilePath.readDir s!"{e.dir}/logs" do
              if file.fileName.endsWith ".wait" then
                begun.modify (file.fileName :: ·)
          finally
            run whole
    let judged := ran.zip (commands.map (·.2))
    let out (verb : String) : HeldUp :=
      (ran.find? (·.args.startsWith verb)).getD
        { args := verb, waited := false, code := none, out := "", err := "" }
    let sized := (← e.info renamed "cols", ← e.info renamed "rows")
    let same := (← e.info renamed "pid") == pid
    expect
        (ready && pid.isSome && held && (failing judged).isEmpty && (← begun.get).isEmpty &&
          sized == (some "90", some "25") &&
          has (out "capture").out "ready-2" &&
          has (out "start").err s!"session '{name}' is running" &&
          same)
        s!"each command that asks a stopped daemon for something says once that it waits, waits \
          past {pastSilenceMs / 1000} s, beginning no daemon, and does its work once the daemon \
          runs again (failed {failing judged}, began {← begun.get}, sized {sized}, same \
          program={same})"
    let attachHeld ← stop worker
    let client ← e.spawn #["attach", renamed]
    let (told, shown) ←
      try
        let seen ← IO.mkRef ByteArray.empty
        let told ←
          client.awaitText seen (hasText · (waitsLine renamed).trimAscii.toString) (what :=
              s!"the attach of {renamed} to say that it waits")
        run worker
        let shown ←
          client.awaitText seen (hasText · "ready-2") (what :=
              s!"the attach of {renamed} to show its screen")
        pure (told, shown)
      finally
        run worker
        client.bye
    expect (attachHeld && told && shown)
        s!"an attach to a stopped daemon says that it waits, and shows the session once the daemon \
          runs again (held={attachHeld}, told={told}, shown={shown})"
    let heldAgain ← stop worker
    let held := (Linger.App.client.killSays renamed .held).getD ""
    let ended ←
      e.heldUp
          [{ args := #["kill", renamed], says := Linger.App.cli.render { text := held } },
            { args := #["wait", renamed], says := waitsLine renamed }]
          0 (run worker)
    let judged := ended.zip [done, 129]
    -- the daemon lets the name go, which is all `kill` waits for, before it removes its socket
    let left ← IO.mkRef ([] : List String)
    discard <|
        await s!"the daemon of {name} to leave no file of its session" do
          left.set
              (←
                [".ckpt", ".final", ".sock"].filterM fun ext =>
                    System.FilePath.pathExists s!"{e.dir}/{name}{ext}")
          return (← left.get).isEmpty
    let left ← left.get
    expect (heldAgain && (failing judged).isEmpty && left.isEmpty)
        s!"a kill and a wait of a session whose daemon is stopped say so and wait, and once it \
          runs again the kill ends the session and the wait answers how it ended \
          (failed {failing judged}, left {left})"
  finally
    run whole
    served.close
    e.killAll #[name, renamed]

/-- A wait says nothing while its session runs on (`answers_true`): its daemon answered it, and the
session's end, however late, is what it waits for. -/
private def quietWait (e : Env) : IO Unit := do
  let name := "quiet-wait"
  let go := s!"{e.home}/{name}.go"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", s!"{untilExists e.home go}; exit 3"]
  let wait ← e.beside #["wait", name]
  -- kept as a window: nothing marks the line a wait must not say, and load can only make the window
  -- miss one; it is longer than a silent daemon takes to be told
  let spoke ← waitFor 2500 (return !(← wait.said.get).isEmpty)
  let waits := !(← wait.ended)
  IO.FS.writeFile go ""
  let (code, said) ← wait.finish s!"the wait of {name} to end"
  expect (startRc == 0 && !spoke && waits && code == some 3 && said.isEmpty)
      s!"a wait whose session runs on says nothing, and answers how its program ended \
        (start {startRc}, spoke={spoke}, waited={waits}, {code} {said.quote})"
  e.killAll #[name]

/-- A rename asks the daemon of the name it takes once more as it holds the names lock, which every
other rename waits for, and gives up on one that says nothing then after the hang bound (`held`),
changing nothing: a fake daemon on the name's socket answers the first ask that its session ended,
and the next, which comes under the lock, never. A stand-in for the keyboard of that name's session
takes each line that knocks there meanwhile (`Shell.Client.knock`): the ask that is answered at once
knocks never, and the one that waits `replyMs` three times, as long after it began as the process
says (`Session.process.knocks`), a second, three and seven, and not as it gives up. A play in which
a busy host left the first ask unanswered for as long as a wait is before its first knock is played
again (`inTime`). -/
private def lateRename (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"late-rename{play}"
    let taken := s!"late-taken{play}"
    let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
    let pid ← e.info name "pid"
    let listener ← Os.Shell.unixListen s!"{e.dir}/{taken}.sock"
    Os.Shell.setNonblock listener
    let keyboard ← Os.Shell.unixListen s!"{e.dir}/{taken}.keys"
    Os.Shell.setNonblock keyboard
    let asks ← IO.mkRef (#[] : Array UInt32)
    -- when the ask that is never answered came
    let waited ← IO.mkRef (none : Option Nat)
    let daemon ←
      IO.asTask (prio := .dedicated) do
          let some first ← acceptWithin listener hangMs | return
          asks.modify (·.push first)
          discard <| Os.Shell.poll #[first] #[Os.Shell.POLLIN] hangMs.toInt32
          Linger.Session.Shell.Client.sendMsg first (.infoReply "pid\t1\nexit\t7\n".toUTF8.toList)
          Linger.Session.Shell.Client.sendMsg first .done
          let some second ← acceptWithin listener hangMs | return
          waited.set (some (← Os.Shell.monotonicMs))
          asks.modify (·.push second)
    try
      let began ← Os.Shell.monotonicMs
      let (code, _, said) ← e.cli #["rename", name, taken]
      let took := (← Os.Shell.monotonicMs) - began
      IO.ofExcept (← IO.wait daemon)
      let asked := (← asks.get).size
      -- a knock is a line that came and went, which its listener still gives whoever takes it
      let mut knocked := 0
      repeat
        let line ← Os.Shell.accept keyboard
        if line < 0 then
          break
        Os.Shell.close line.toUInt64.toUInt32
        knocked := knocked + 1
      -- the first ask was answered before the second came, which no knock of it is due before
      let first := ((← waited.get).map (· - began)).getD 0
      let soon := first < Linger.Session.process.knocks 0
      let unchanged :=
        startRc == 0 && pid.isSome && asked == 2 && took ≥ Linger.Session.process.replyMs &&
          code == Linger.Os.Answer.code .notDone &&
          has said s!"session '{taken}' exists" &&
          (← e.info name "pid") == pid
      tell (soon || knocked == 3) (unchanged && (knocked == 3 || knocked == 4)) fun _ => do
          expect unchanged
              s!"a rename gives up on a daemon that says nothing as it holds the names lock, and \
                changes nothing (asked {asked} times, {code} {said.trimAscii.toString.quote} in \
                {took} ms)"
          expect (knocked == 3)
              s!"a command knocks at the keyboard of a session whose daemon answers it at once \
                never, and three times as it waits {Linger.Session.process.replyMs / 1000} s for \
                one that says nothing ({knocked} lines came, the second ask {first} ms after the \
                command began)"
    finally
      for fd in ← asks.get do
        Os.Shell.close fd
      Os.Shell.close listener
      Os.Shell.close keyboard
      for socket in [".sock", ".keys"] do
        discard <| (IO.FS.removeFile s!"{e.dir}/{taken}{socket}").toBaseIO
    e.killAll #[name]

/-- A busy daemon, one stopped, lists under its name, marked unknown, keeps its socket, and answers
once it runs again: the only session of its directory. -/
private def busyChecks (e : Env) : IO Unit := do
  -- ── 1. busy daemon still lists correctly ──────────────────────────────────
  e.typeIn "busy" #["echo hi"]
  -- pinned while the daemon is still HEALTHY, before the SIGSTOP: `info` has to
  -- be answered for `Env.daemon` to work. Aborts rather than printing a check:
  -- with no pin there is nothing below this line left to mean anything.
  let some held ←
    e.daemon "busy" | throw (IO.userError "no daemon answered for 'busy' — nothing to SIGSTOP")
  discard <| held.signal Os.Shell.sigstop
  let out ← e.out #["ls"]
  let porc ← e.out #["ls", "--porcelain"]
  let socks ← e.dirNames ".sock"
  discard <| held.signal Os.Shell.sigcont
  held.close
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
  expect ((← e.cli #["resize", "busy", "90", "25"]).1 == 0) "busy daemon still reachable afterwards"
  e.killAll #["busy"]
  let _ ←
    await s!"{e.dir}/busy.sock to go" (return !(← System.FilePath.pathExists s!"{e.dir}/busy.sock"))

/-- Concurrent starts of one name, the runtime's bounds and what a daemon does under pressure:
every check of the robust suite but those that run beside it in directories of their own. -/
private def mainChecks (e : Env) : IO Unit := do
  -- ── 2. stale socket + concurrent starts -> one owner ──────────────────────
  -- The name is unique to this run so the `ps` scan below cannot see a developer's
  -- own session of the same name (see the module docstring), the same trick
  -- `Env.make` already uses for the directory.
  let claim := s!"claim-{← Os.Shell.getpid}"
  e.typeIn claim #["echo one"]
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
  let kids ← (List.range 8).mapM fun _ => launch <| spawnGuarded cfg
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
  expect ((← e.cli #["resize", claim, "90", "25"]).1 == 0) "the surviving session is reachable"
  -- a lock file stays while a record names its name, as this session's checkpoint does,
  -- so ours must be among them.
  let locks ← e.dirNames ".lock"
  -- …and present is not held: the probe finds it held while another process holds it,
  -- which is the property the file's existence only hints at.
  let held := !(← lockFree s!"{e.dir}/{claim}.lock")
  expect (locks.contains s!"{claim}.lock" && held) s!"ownership lock file present ({locks})"
  e.killAll #[claim]
  let _ ←
    await s!"{e.dir}/{claim}.sock to go"
        (return !(← System.FilePath.pathExists s!"{e.dir}/{claim}.sock"))
  -- the lock must be re-acquirable once the owner is gone (kernel released it). The old
  -- daemon unlinks its socket before it releases its locks and exits, so `ps` can list
  -- both daemons for a moment.
  let (rerun, _, _) ← e.typeInStatus #[] claim #["echo three"]
  expect
      (rerun == 0 && (← await "one daemon to own the re-claimed name" (return (← census).1 == 1)))
      "name is re-claimable after the owner exits (no stale lock)"
  e.killAll #[claim]
  -- ── 3. a child that stops reading cannot grow the daemon ──────────────────
  -- The program asks its terminal what it is a million times, `ESC Z`, and reads no answer: its
  -- terminal takes what the system holds for it, the session's holder keeps the rest, and the
  -- worker counts what it gave of them that the program has yet to read, which would grow
  -- forever without the `ptyInCap` cap, since 7 MB of answers are more than the cap and what the
  -- system holds. What is typed never comes this way: it waits on its line of the holder's
  -- keyboard.
  --
  -- The program's terminal is raw, and that is load-bearing: a terminal that reads lines
  -- discards a line too long for it instead of pushing back, and an answer ends no line, so
  -- that the holder would write every answer and the cap never trip.
  e.typeIn "stall"
      #["stty raw -echo; echo STALL-$((40+2));",
        "yes \"$(printf '\\033Z')\" | tr -d '\\n' | head -c 2000000; exec sleep 600"]
  let _ ←
    await "capture of stall to show STALL-42"
        (return has (← e.out #["capture", "stall"]) "STALL-42")
  -- only whether a daemon answers matters here, not its pid
  let sp ← e.daemonPid "stall"
  if sp.isSome then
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
    let (resizeRc, _, _) ← e.cli #["resize", "stall", "90", "25"]
    let (sendRc, _, _) ← e.cli #["send", "stall", "echo x\n"]
    expect (resizeRc == 0 && sendRc == 0)
        s!"the stalled session is still reachable, and a send types there ({resizeRc}, {sendRc})"
    e.killAll #["stall"]
  else
    expect false "stall daemon started"
  -- ── 4. a held ownership lock makes a failed connect non-stale ─────────────
  let heldName := "lock-held"
  let heldSocket := s!"{e.dir}/{heldName}.sock"
  let heldLock ← holdLock 0o600 s!"{e.dir}/{heldName}.lock"
  if heldLock < 0 then
    throw (IO.userError "could not acquire lock-held test lock")
  IO.FS.writeFile heldSocket "not-a-socket" -- failed connect while the name is owned
  let (heldRc, heldOut, heldErr) ← e.cli #["ls"]
  let heldSocks ← e.dirNames ".sock"
  expect (heldRc == 0 && heldSocks.contains s!"{heldName}.sock" && has heldOut heldName)
      s!"list preserves a failed-connect owned socket (rc={heldRc}, sockets={heldSocks}, out='{heldOut}', err='{heldErr}')"
  closeEverywhere heldLock.toUInt64.toUInt32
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
        spawnGuarded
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
    let reader ← connectedOr "the late reader" (← Os.Shell.unixConnect latePath)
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
        let read ← (infoOn reader (← Os.Shell.monotonicMs)).toBaseIO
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
  -- ── 6. a poll round accepts only what the daemon has places for ───────────
  let acceptPath := s!"{e.dir}/accept-bound.sock"
  let lfd ← Os.Shell.unixListen acceptPath
  Os.Shell.setNonblock lfd
  let peers ← IO.mkRef ([] : List UInt32)
  -- fewer than the listener's queue holds, since nobody accepts while they connect
  let wave := 3 * maxClients / 4
  let arrive : IO Unit := do
    for _ in List.range wave do
      if let .ok fd← Os.Shell.unixConnect acceptPath then
        peers.modify (fd :: ·)
  let (first, bounded, connected) ←
    Worker.withChannel fun channel => do
        let st := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
        arrive
        let (rt, _) ← Linger.Session.Shell.Daemon.pollRound (← Worker.runtime channel st lfd lfd)
        arrive
        let (bounded, connected) ← Linger.Session.Shell.Daemon.pollRound rt
        return (rt.conns.length, bounded, connected)
  expect
      ((← peers.get).length == 2 * wave && first == wave && bounded.conns.length == maxClients &&
        connected.length ≤ maxClients - wave)
      s!"a poll round accepts only what the daemon has places for ({first}, then \
        {bounded.conns.length} of {maxClients})"
  for c in bounded.conns do
    Os.Shell.close c.fd
  for fd in ← peers.get do
    Os.Shell.close fd
  Os.Shell.close lfd
  try
    IO.FS.removeFile acceptPath
  catch _ =>
    pure ()
  -- ── 7. the real runtime cuts no client past the output cap ────────────────
  let cutPath := s!"{e.dir}/output-cut.sock"
  let cutListen ← Os.Shell.unixListen cutPath
  let cutPeer ← connectedOr "the cut peer" (← Os.Shell.unixConnect cutPath)
  let cutFdRaw ← Os.Shell.accept cutListen
  let cutFd := cutFdRaw.toUInt64.toUInt32
  Os.Shell.setNonblock cutFd
  let id := cutFd.toNat
  let st0 := Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] []
  let st := (Linger.Session.step st0 (.connected id)).1
  let full := ByteArray.mk (Array.replicate outbufCap (0 : UInt8))
  let (cutRt', follow, pumped) ←
    Worker.withChannel fun channel => do
        let cutRt ←
          Worker.runtime channel st cutListen cutFd
              [{ fd := cutFd, box := Linger.Session.outbox.owing full false }]
        let (cutRt', follow) ← Linger.Session.Shell.Daemon.runEffect cutRt (.send id .done)
        return (cutRt', follow, ← Worker.turn cutRt' follow)
  let peerByte ← Os.Shell.read cutPeer 1
  let held :=
    (cutRt'.conn? cutFd).any fun c =>
      match Linger.Session.outbox.held c.box with
      | [.frame bytes false] => bytes.toList == Linger.Session.wire.encode .done
      | _ => false
  expect
      (held && follow.isEmpty && peerByte.any (·.size == 1) && (pumped.conn? cutFd).isSome &&
        (pumped.st.client? id).isSome)
      "a reply past outbufCap keeps its peer and holds the reply after the debt"
  Os.Shell.close cutPeer
  Os.Shell.close cutListen
  try
    IO.FS.removeFile cutPath
  catch _ =>
    pure ()
  -- ── 8. cancelling an unread reply cannot kill the session ────────────────
  let resetName := "peer-reset"
  try
    e.typeIn resetName #["true"]
    let initialPid ← e.info resetName "pid"
    let fd ← connectedOr "unread-reply peer" (← Os.Shell.unixConnect s!"{e.dir}/{resetName}.sock")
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
    let (code, _, _) ← e.typeInStatus #[] free #["true"]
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
  outputFlood e
  pipelined e
  retiredWords e
  failedDiagnostics
  slowSave e

/-! ## Writes the disk holds up past a fence

Each check below plants a FIFO that nothing reads where one of a session's off-loop writes opens its
temporary file, `path ++ ".tmp"` (`Os.Shell.replaceFile`), so that the write blocks in that open: a
write the disk holds up for as long as the check likes, which no wait of the daemon for its writes
in flight gives up on (`last_write_decides`). The check asserts what the daemon tells meanwhile
(`loop_off_disk`, `ended_answers`), then lets the write go on (`readFifo`): it moves the FIFO aside
and reads it, so that the write gives it its bytes, and then lands, the bytes in a regular file in
the FIFO's place, or fails, its temporary file gone, which the daemon reports, while a write of the
same kind after it makes that file afresh and lands. It then asserts what the daemon did once its
writes were over. Each runs in a directory of its own, beside the rest (`together`). -/

/-- Whether `path` names a regular file, and no FIFO, which a read would wait on for a writer. -/
private def regular (path : String) : IO Bool := do
  match ← (System.FilePath.mk path).symlinkMetadata.toBaseIO with
  | .ok stat =>
    return stat.type == .file
  | .error _ =>
    return false

/-- The record the end record at `path` holds (`Record.decode`), `none` for no regular file
(`regular`) or one that does not decode. -/
private def recordAt (path : String) : IO (Option Linger.Session.Record) := do
  unless ← regular path do
    return none
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes =>
    return Linger.Session.Record.decode bytes.toList
  | .error _ =>
    return none

/-- Whether the end record at `path` says that the session's program ended with `status`, the
status a shell reports. -/
private def recordEnded (path : String) (status : Nat) : IO Bool := do
  match ← recordAt path with
  | some (.ended outcome) =>
    return outcome.status.toNat == status
  | _ =>
    return false

/-- Whether the regular file at `path` (`regular`) holds a session's terminal, as a checkpoint and
a final screen hold it (`Checkpoint.loadBytes`), whose screen shows `marker`. -/
private def screenShows (path marker : String) : IO Bool := do
  unless ← regular path do
    return false
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes =>
    return (Linger.Session.Checkpoint.loadBytes bytes).any fun ck =>
        has ((String.fromUTF8? (ByteArray.mk (Terminal.Render.screenText ck.vt).toArray)).getD "")
          marker
  | .error _ =>
    return false

/-- Whether the pinned daemon `daemon` has ended, as `signalEnds` asks it: its pin reaches no
process, or one that has ended (`hasEnded`). -/
private def gone (daemon : Os.Shell.Pin) : IO Bool := do
  return !(← daemon.alive) || (← hasEnded daemon.pid)

/-- Run `check` on the daemon of the session `name`, pinned (`Env.daemon`), the pin closed after; a
session whose daemon no pin reaches fails `what`. Whatever `check` did, let a write still blocked in
the FIFO `fifo` go on (`freeFifo`), so that the daemon can end, and end the session. -/
private def holding (e : Env) (name fifo what : String) (check : Os.Shell.Pin → IO Unit) :
    IO Unit := do
  try
    match ← e.daemon name with
    | some daemon =>
      try
        check daemon
      finally
        daemon.close
    | none =>
      expect false s!"{what} (no daemon of {name} answered)"
  finally
    freeFifo fifo
    e.killAll #[name]

/-- Start the session `name` in the directory of `e`, running `/bin/sh -c` on a line that reads a
line, rings the bell and then runs `rest`, and stall the name's end record: a FIFO takes the place
of the record's temporary file (`plantFifo`), and the bell, which changes what the daemon sees,
asks the record to say so (`Shell.Daemon.publish`), a write that blocks in its open of the FIFO and
that every later write of the record waits for, the one that says how the session ended among
them, which lands once the FIFO is read (`readFifo`). Whether the session started, the FIFO was
made, the line was sent, the daemon said that it saw the bell, and a write of its then waited in its
open of the FIFO (`awaitOpen`): one that has yet to open it would open a file in its place once a
check moves it aside, whose reader would wait for good. The daemon is found through its program
(`Env.daemon`), which `rest` keeps running. -/
private def stallRecord (e : Env) (name rest : String) : IO Bool := do
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", s!"read x; printf '\\007'; {rest}"]
  let made ← plantFifo s!"{e.dir}/{name}.end.tmp"
  let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
  let asked ←
    await s!"the daemon of {name} to say that it saw the bell"
        (return (← e.info name "asks") == some "true")
  let waits := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
  return startRc == 0 && made && sendRc == 0 && asked && waits

/-- A kill of a session whose end record the disk holds up (`stallRecord`) ends the session, and its
daemon holds the name until the record is on disk, answering as its ended session meanwhile
(`last_write_decides`, `ended_answers`, `answers_true`): the `kill` answers 0 well within
`Wait.heldNameMs`, and `wait` answers the status the listing shows. A start of the name meanwhile
waits for that daemon, which its own daemon does for the claim's wait, and only then is refused,
saying that the daemon holds the name until its last writes are over; and once the record is on disk
it says how the program ended, the daemon has let the name go and no process holds a lock of the
directory. -/
private def lateRecord (e : Env) : IO Unit := do
  let name := "late-record"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "a kill whose end record the disk holds up is told that the session ended, and its daemon \
      holds the name until the record is on disk, for which a start waits before it is refused"
  let stalled ← stallRecord e name "exec sleep 1000"
  holding e name fifo what fun daemon => do
      let began ← Os.Shell.monotonicMs
      let (killRc, _, killErr) ← e.cli #["kill", name]
      let killMs := (← Os.Shell.monotonicMs) - began
      let exit ← e.info name "exit"
      let (waitRc, _, _) ← e.cli #["wait", name]
      let startBegan ← Os.Shell.monotonicMs
      let (startRc, _, startErr) ← e.cli #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
      let startMs := (← Os.Shell.monotonicMs) - startBegan
      let held ← daemon.alive
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let recorded ← recordEnded s!"{e.dir}/{name}.end" waitRc.toNat
      let unlocked ←
        await s!"every lock of {name} to be let go"
            (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)
      expect
          (stalled && killRc == Linger.Os.Answer.code .done &&
            killMs < Linger.App.client.heldNameMs &&
            exit == some (toString waitRc) &&
            startRc == Linger.Os.Answer.code .notDone &&
            has startErr (Linger.Session.Shell.Daemon.endingLine name) &&
            startMs ≥ Linger.Session.process.claimWaitMs &&
            held &&
            read == some 0 &&
            freed &&
            recorded &&
            unlocked)
          s!"{what} (kill {killRc} in {killMs} ms {killErr.quote}, exit {exit}, wait {waitRc}, \
          start {startRc} in {startMs} ms {startErr.quote}, held={held}, read={read}, \
          freed={freed}, recorded={recorded}, unlocked={unlocked})"

/-- A program that ends by itself while the disk holds up its final screen is told ended at once,
since a telling waits for no write (`loop_off_disk`): a watcher attached at the end hears the
program's status sooner than a write is called late (`Session.Disk.lateMs`). The daemon then holds
the name until its writes are over (`last_write_decides`), answering `wait` with that status and a
capture with the screen the program left, from memory. The save of that screen, asked once the
ending was told, failed here, its temporary file gone (`readFifo`), which the daemon's log reports,
and what it carried holds that screen. -/
private def lateFinal (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"late-final{play}"
    let fifo := s!"{e.dir}/{name}.final.tmp"
    let sink := s!"{e.dir}/{name}.read"
    let what :=
      "a program's ending is told at once while the disk holds up its final screen, and its daemon \
      holds the name, answering with that screen, until the write is over"
    let (startRc, _, _) ←
      e.cli #["start", name, "/bin/sh", "-c", "read x; echo final-$((40+2)); exit 3"]
    let made ← plantFifo fifo
    holding e name fifo what fun daemon => do
        let viewer ← e.spawn #["attach", "--read-only", name]
        let (watched, told, toldMs, viewerCode) ←
          try
            let watching ← e.awaitClients name 1
            let shown ← IO.mkRef ByteArray.empty
            let began ← Os.Shell.monotonicMs
            let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
            let told ← viewer.awaitText shown (hasText · "ended (status 3)")
            let toldMs := (← Os.Shell.monotonicMs) - began
            pure (watching && sendRc == 0, told, toldMs, ← viewer.awaitExit)
          finally
            viewer.bye (sendDetach := false)
        let (waitRc, _, _) ← e.cli #["wait", name]
        let captured := has (← e.out #["capture", name]) "final-42"
        let writes ← awaitOpen daemon.pid
        let held ← daemon.alive
        let read ← readFifo fifo sink
        let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
        let failed := has (← e.log name) "saving the final screen failed"
        let saved ← screenShows sink "final-42"
        tell (toldMs < Linger.Session.Disk.lateMs)
            (startRc == 0 && made && watched && told && viewerCode == 3 && waitRc == 3 &&
              captured &&
              writes &&
              held &&
              read == some 0 &&
              freed &&
              failed &&
              saved)
            (expect ·
              s!"{what} (told={told} in {toldMs} ms, viewer {viewerCode}, wait {waitRc}, \
          captured={captured}, writes={writes}, held={held}, read={read}, freed={freed}, \
          failed={failed}, saved={saved})")

/-- A program that ends by itself while a save holds the disk's writer, its end record's, which the
disk holds up (`stallRecord`), is told ended at once (`loop_off_disk`): the save of its final screen
waits behind that write, and the telling waits for neither, so that a watcher attached at the end
hears the program's status sooner than a write is called late (`Session.Disk.lateMs`), while the
write still holds the writer. Once it is over, the final screen is on disk before the daemon lets
the name go, the record says how the program ended, and a capture shows that screen with no daemon
to answer. Only `/proc` shows that a thread of the daemon waits in its open of the FIFO as the
program ends (`waitsInOpen`): where there is none, the check says SKIP. -/
private def toldBehindSave (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"told-behind{play}"
    let fifo := s!"{e.dir}/{name}.end.tmp"
    let what :=
      "a program's ending is told at once while a save holds the disk's writer, and its final \
      screen is on disk before its daemon lets the name go"
    let stalled ← stallRecord e name "read y; echo final-$((40+2)); exit 3"
    holding e name fifo what fun daemon => do
        let waits ←
          match ← waitsInOpen daemon.pid with
          | none =>
            pure none
          | some _ =>
            some <$>
                await s!"a thread of the daemon of {name} to wait in its open of {fifo}"
                  (return (← waitsInOpen daemon.pid) == some true)
        let viewer ← e.spawn #["attach", "--read-only", name]
        let (watched, told, toldMs, viewerCode) ←
          try
            let watching ← e.awaitClients name 1
            let shown ← IO.mkRef ByteArray.empty
            let began ← Os.Shell.monotonicMs
            let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
            let told ← viewer.awaitText shown (hasText · "ended (status 3)")
            let toldMs := (← Os.Shell.monotonicMs) - began
            pure (watching && sendRc == 0, told, toldMs, ← viewer.awaitExit)
          finally
            viewer.bye (sendDetach := false)
        -- as the ending is told, the write still holds the disk's writer
        let still ← waitsInOpen daemon.pid
        let held ← daemon.alive
        let read ← readFifo fifo s!"{e.dir}/{name}.read"
        let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
        let kept ← screenShows s!"{e.dir}/{name}.final" "final-42"
        let recorded ← recordEnded s!"{e.dir}/{name}.end" 3
        let after := has (← e.out #["capture", name]) "final-42"
        tell (toldMs < Linger.Session.Disk.lateMs)
            (stalled && waits != some false && watched && told && viewerCode == 3 &&
              still != some false &&
              held &&
              read == some 0 &&
              freed &&
              kept &&
              recorded &&
              after)
            (expectMeasured waits.isSome ·
              s!"{what} (stalled={stalled}, waits in its open={waits} and then {still}, told={told} in \
          {toldMs} ms, viewer {viewerCode}, held={held}, read={read}, freed={freed}, kept={kept}, \
          recorded={recorded}, after={after})")

/-- A daemon whose write the disk holds up (`stallRecord`) sleeps until that write ends, and looks at
no clock to hear of it (`Shell.Daemon.Writers.bell`): over a second it wakes for what its session is
due at most. The end of the write wakes it, with nobody asking it anything: the write that waited
behind that one follows, the record of the progress the program told meanwhile, and then it sleeps
again. Only `/proc` counts
wakeups: where there is none, the check says SKIP. -/
private def sleepsBehindWrite (e : Env) : IO Unit := do
  let name := "sleeps-behind"
  let record := s!"{e.dir}/{name}.end"
  let fifo := s!"{record}.tmp"
  let what :=
    "a daemon whose write the disk holds up sleeps until that write ends, which wakes it to make \
      the write that waited, and sleeps again"
  let stalled ← stallRecord e name "read y; printf '\\033]9;4;1;42\\007'; exec sleep 1000"
  holding e name fifo what fun _ => do
      let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
      let shown ←
        await s!"the daemon of {name} to say that it heard the progress" do
            return ((← e.info name "progress").getD "none") != "none"
      let pids ← Quiet.processes e name
      let settled ← await s!"the daemon of {name} to sleep" (Quiet.asleep pids)
      -- kept, a claim about time: that nothing wakes the daemon while its write waits, which only
      -- time passing shows
      let woke ← Quiet.wakeupsOver pids 1000
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let followed ←
        await s!"the record of {name} to tell the progress" do
            return (← recordAt record) matches some (.running (some { progress := some _, .. }))
      let again ← await s!"the daemon of {name} to sleep again" (Quiet.asleep pids)
      expectMeasured woke.isSome
          (stalled && sendRc == 0 && shown && pids.length == 2 && settled && woke.all (· ≤ 3) &&
            read == some 0 &&
            followed &&
            again)
          s!"{what} (stalled={stalled}, shown={shown}, settled={settled}, woke {woke} times in 1 s, \
          read={read}, followed={followed}, again={again})"

/-- A session a signal to its daemon saved, whose checkpoint the disk holds up, keeps its name until
the checkpoint's write is over (`last_write_decides`): its daemon says at once that the signal saved
the session (`loop_off_disk`), sooner than a write is called late (`Session.Disk.lateMs`), and once
the write is over, failed here, its temporary file gone (`readFifo`), which the daemon's log
reports, the daemon lets the name go, what the write carried holds the session's terminal, and the
end record says that the signal saved it. -/
private def lateCheckpoint (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"late-ckpt{play}"
    let fifo := s!"{e.dir}/{name}.ckpt.tmp"
    let sink := s!"{e.dir}/{name}.read"
    let what :=
      "a session a signal saved is told saved at once and keeps its name until its checkpoint's \
      write is over"
    let (startRc, _, _) ←
      e.cli #["start", name, "/bin/sh", "-c", "echo saved-$((40+2)); exec sleep 1000"]
    let shown ← e.awaitCapture name "saved-42"
    let made ← plantFifo fifo
    holding e name fifo what fun daemon => do
        let began ← Os.Shell.monotonicMs
        let signalled ← daemon.signal 15
        let saved ←
          await s!"the daemon of {name} to say that a signal saved it"
              (return (← e.info name "saved") == some "15")
        let savedMs := (← Os.Shell.monotonicMs) - began
        let writes ← awaitOpen daemon.pid
        let held ← daemon.alive
        let read ← readFifo fifo sink
        let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
        let failed := has (← e.log name) "checkpoint save failed"
        let kept ← screenShows sink "saved-42"
        let record ← recordAt s!"{e.dir}/{name}.end"
        let recorded :=
          match record with
          | some (.saved 15) => true
          | _ => false
        tell (savedMs < Linger.Session.Disk.lateMs)
            (startRc == 0 && shown && made && signalled && saved && writes && held &&
              read == some 0 &&
              freed &&
              failed &&
              kept &&
              recorded)
            (expect ·
              s!"{what} (saved={saved} in {savedMs} ms, writes={writes}, held={held}, read={read}, \
          freed={freed}, failed={failed}, kept={kept}, recorded={recorded})")

/-- A save of a session's checkpoint the disk holds up past its deadline is told late while the
daemon waits for it, and no longer once it lands (`saves_told`): once the session's first save has
landed, and the real-time clock has passed the second it was asked in, its end record is stalled as
`stallRecord` stalls it, a write that holds the disk's writer, and a detach at a size the session
did not have asks a save, which waits behind that write. No sooner than `Disk.lateMs` after the
detach, the daemon wakes with nobody asking it anything, where `/proc` counts its wakeups from
before then, and the first `info` after that says that the save is late and that none failed, as the
session still says as the record's write, which waits in its open of the FIFO by then (`awaitOpen`),
is let go; once that write goes on and fails (`readFifo`), the save lands: the record says that it
is no longer late and that none failed, and dates the last save later than the first. -/
private def lateSaveTold (e : Env) : IO Unit := do
  let name := "late-save"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what := "a save the disk holds up past its deadline is told late until it lands"
  let (startRc, _, _) ←
    e.cli #["start", name, "/bin/sh", "-c", "read x; printf '\\007'; exec sleep 1000"]
  let first ← await s!"the first save of {name} to land" (return (← e.info name "lastsave").isSome)
  let before := ((← e.info name "lastsave").bind (·.toNat?)).getD 0
  -- the save the check holds up is asked in a later second of the real-time clock
  let later ←
    await s!"the real-time clock to pass {before}" (return (← Os.Shell.realtimeS).toNat > before)
  let made ← plantFifo fifo
  let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
  let asked ←
    await s!"the daemon of {name} to say that it saw the bell"
        (return (← e.info name "asks") == some "true")
  holding e name fifo what fun daemon => do
      let client ← e.spawn #["attach", name] 100 30
      let began ← Os.Shell.monotonicMs
      let detached ←
        try
          let attached ← e.awaitClients name 1
          client.detach
          pure attached
        finally
          client.bye (sendDetach := false)
      let left ← e.awaitClients name 0
      let pids ← Quiet.processes e name
      let slept ← await s!"the daemon of {name} to sleep" (Quiet.asleep pids)
      let count ← Quiet.wakeups pids
      -- one that began once the save was due to be late may have missed the wakeup
      let sleeping :=
        if (← Os.Shell.monotonicMs) < began + Linger.Session.Disk.lateMs then count else none
      let woke ←
        await s!"the daemon of {name} to wake by itself" do
            return sleeping.isNone || (← Quiet.wakeups pids) != sleeping
      let lateMs := (← Os.Shell.monotonicMs) - began
      let late ←
        if sleeping.isSome then
          pure ((← e.info name "savelate") == some "true")
        else
          await s!"the daemon of {name} to say that its save is late"
              (return (← e.info name "savelate") == some "true")
      let failedLate ← e.info name "savefailed"
      let still ← e.info name "savelate"
      -- a write that has yet to open the FIFO would open a file in its place once it is moved
      -- aside, and the reader would wait for good
      let writes ← awaitOpen daemon.pid
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let landed ←
        await s!"the save of {name} to land" (return (← e.info name "savelate") == some "false")
      let failedLanded ← e.info name "savefailed"
      let after := ((← e.info name "lastsave").bind (·.toNat?)).getD 0
      expect
          (startRc == 0 && first && later && made && sendRc == 0 && asked && detached && left &&
            slept &&
            woke &&
            late &&
            lateMs ≥ Linger.Session.Disk.lateMs &&
            failedLate == some "false" &&
            still == some "true" &&
            writes &&
            read == some 0 &&
            landed &&
            failedLanded == some "false" &&
            after > before)
          s!"{what} (late={late} after {lateMs} ms, failed={failedLate}, still={still}, \
          writes={writes}, read={read}, landed={landed}, failed={failedLanded}, last save \
          {before} then {after})"

/-- A save at a session's cadence that fails is told in an attached client's title, and so is the
one after it that lands (`saves_shown`): with a client attached, a session's checkpoint saves on its
own only at its cadence (`ckptIntervalMs`), here while its temporary file is a directory, which the
save's write cannot open, so that the save its cadence asks once its program wrote fails, which the
daemon feeds back to the session (`collectSave`), and the client's title says `(save failed)`; once
the directory is gone, the save of the next cadence lands, and the title says nothing of saves. -/
private def cadenceTold (e : Env) : IO Unit := do
  let name := "cadence"
  let tmp := s!"{e.dir}/{name}.ckpt.tmp"
  -- a cadence's save comes within its interval of the first change no save holds
  let cadenceMs := Linger.Session.ckptIntervalMs + hangMs
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  let client ← e.spawn #["attach", name]
  let seen ← IO.mkRef ByteArray.empty
  let title : IO String := do
    return (Linger.Session.Suites.Upgrade.titleOf (← seen.get)).quote
  try
    let drawn ←
      client.awaitText seen (hasBytes · Terminal.Render.syncEnd) (what :=
          s!"the attach of {name} to draw")
    let made ←
      await s!"a directory to take the place of {tmp}" do
          match ← (IO.FS.createDir tmp).toBaseIO with
          | .ok () =>
            return true
          | .error _ =>
            return false
    let (sendRc, _, _) ← e.cli #["send", name, "wrote\n"]
    let failed ←
      client.awaitText seen
          (fun out => has (Linger.Session.Suites.Upgrade.titleOf out) "(save failed)") (what :=
          s!"the title of {name} to say that the save of its cadence failed") (ms := cadenceMs)
    let flagged ← e.info name "savefailed"
    expect (startRc == 0 && drawn && made && sendRc == 0 && failed && flagged == some "true")
        s!"a save at the session's cadence that fails is told in an attached client's title \
          (savefailed={flagged}; title {(← title)})"
    let removed ←
      match ← (IO.FS.removeDir tmp).toBaseIO with
      | .ok () =>
        pure true
      | .error _ =>
        pure false
    -- a title that never said so has nothing to stop saying
    let landed ←
      if failed then
        client.awaitText seen (fun out => !has (Linger.Session.Suites.Upgrade.titleOf out) "(save")
            (what := s!"the title of {name} to say nothing of saves once the next cadence's landed")
            (ms := cadenceMs)
      else
        pure false
    let unflagged ← e.info name "savefailed"
    expect (removed && landed && unflagged == some "false")
        s!"once the save of the next cadence lands, the attached client's title says nothing of \
          saves (savefailed={unflagged}; title {(← title)})"
  finally
    client.bye
    discard <| (IO.FS.removeDir tmp).toBaseIO
    e.killAll #[name]

/-- A listing reads when an offline session's checkpoint was asked for from the checkpoint's first
bytes alone (`Record.lastsave`, `Checkpoint.askedSpan`), never its body: once the session's daemon
is killed, as a crash kills it, its checkpoint is a FIFO whose writer writes the first bytes of a
checkpoint dated later than the session's last save and then holds the FIFO open, so that a read
of any more bytes would wait for the writer; `ls --porcelain` lists that date as the session's
`lastsave` while the writer still holds the FIFO. -/
private def headListed (e : Env) : IO Unit := do
  let name := "head-listed"
  let path := s!"{e.dir}/{name}.ckpt"
  let aside := s!"{e.dir}/{name}.ckpt.aside"
  let head := s!"{e.dir}/{name}.head"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  discard <| await s!"the first save of {name} to land" (return (← e.info name "lastsave").isSome)
  let saved := (← e.info name "lastsave").bind (·.toNat?)
  let crashed ← e.crashDaemon name
  let dated := saved.getD 0 + 1000
  let dateOnly : Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt :=
    { vt := Terminal.Vt.Vt.init 20 2, cwd := e.dir, fields := [], asked := some dated }
  IO.FS.writeBinFile head
      ((Linger.Session.Checkpoint.saveBytes dateOnly).extract 0 Linger.Session.Checkpoint.askedSpan)
  let moved ←
    match ← (IO.FS.rename path aside).toBaseIO with
    | .ok () =>
      pure true
    | .error _ =>
      pure false
  let made := (← IO.Process.output { cmd := "mkfifo", args := #[path] }).exitCode == 0
  -- the writer holds the FIFO open well past the hang guard of the listing that reads it
  let writer ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", "exec > \"$1\"; cat \"$2\"; exec sleep \"$3\"", "sh", path, head,
                toString (outlastMs / 1000)],
            stdin := .null, stdout := .null, stderr := .null }
  try
    let (lsRc, out, _) ← e.cli #["ls", "--porcelain", "--", name]
    let holding := (← waitProcess writer 0).isNone
    let listed :=
      ((listingRecords out).find? (·.lookup "name" == some name)).bind (·.lookup "lastsave")
    expect
        (startRc == 0 && saved.isSome && crashed && moved && made && lsRc == 0 &&
          listed == some (toString dated) &&
          holding)
        s!"a listing reads when an offline session's checkpoint was asked for from its first \
          bytes alone (lastsave {listed} of {dated}, rc={lsRc}, the FIFO still held={holding})"
  finally
    reapOrKill writer 0
    discard <| (IO.FS.removeFile path).toBaseIO
    discard <| (IO.FS.rename aside path).toBaseIO
    discard <| (IO.FS.removeFile head).toBaseIO
    e.killAll #[name]

/-- A session whose program ended by itself, which its daemon holds while the disk holds its end
record up (`stallRecord`), ends once (`ended_answers`): a SIGTERM to the daemon during the hold
saves nothing and records no second ending, a kill during it is told that the session ended and
discards what the session left, its checkpoint and its final screen, and once the record is on
disk it says how the program ended. -/
private def lateTwice (e : Env) : IO Unit := do
  let name := "late-twice"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "a daemon that holds its ended session's name for its end record records no second ending \
      for a SIGTERM or a kill"
  let stalled ← stallRecord e name "read y; exit 5"
  holding e name fifo what fun daemon => do
      let (sendRc, _, _) ← e.cli #["send", name, "end\n"]
      let ended ←
        await s!"the daemon of {name} to say how its program ended"
            (return (← e.info name "exit") == some "5")
      let signalled ← daemon.signal 15
      let (killRc, _, _) ← e.cli #["kill", name]
      let exit ← e.info name "exit"
      let saved ← e.info name "saved"
      let held ← daemon.alive
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let recorded ← recordEnded s!"{e.dir}/{name}.end" 5
      let left ←
        [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
      expect
          (stalled && sendRc == 0 && ended && signalled && killRc == Linger.Os.Answer.code .done &&
            exit == some "5" &&
            saved.isNone &&
            held &&
            read == some 0 &&
            freed &&
            recorded &&
            left.isEmpty)
          s!"{what} (kill {killRc}, exit {exit}, saved {saved}, held={held}, read={read}, \
          freed={freed}, recorded={recorded}, left {left})"

/-- An attach to a session whose program ended by itself unseen, which its daemon holds while the
disk holds its end record up (`stallRecord`), is shown the screen the program left and told how it
ended, in either mode, and a later attach is told it all the same, while the checkpoint the ending
kept stays, since the daemon cannot tell who attaches, for a visit once the name is free
(`ended_answers`): nothing starts, and once the record is on disk it says how the program ended,
the daemon lets the name go and the checkpoint is still there. -/
private def lateVisit (e : Env) : IO Unit := do
  let name := "late-visit"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let ckpt := s!"{e.dir}/{name}.ckpt"
  let what :=
    "an attach to an ended session its daemon holds for its end record shows its last screen, \
      tells how it ended and keeps what the ending kept, in either mode"
  let stalled ← stallRecord e name "read y; echo visit-$((40+2)); exit 4"
  holding e name fifo what fun daemon => do
      let (sendRc, _, _) ← e.cli #["send", name, "end\n"]
      let ended ←
        await s!"the daemon of {name} to say how its program ended"
            (return (← e.info name "exit") == some "4")
      let kept ← System.FilePath.pathExists ckpt
      let mut visits : List (Bool × Int64 × Bool) := []
      for mode in [#["--read-only"], #[]] do
        let client ← e.spawn (#["attach"] ++ mode ++ #[name])
        try
          let shown ← IO.mkRef ByteArray.empty
          let told ←
            client.awaitText shown fun out =>
                hasText out "visit-42" && hasText out "ended (status 4)"
          let code ← client.awaitExit
          visits := visits ++ [(told, code, ← System.FilePath.pathExists ckpt)]
        finally
          client.bye (sendDetach := false)
      let still ← e.info name "exit"
      let held ← daemon.alive
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let recorded ← recordEnded s!"{e.dir}/{name}.end" 4
      let stays ← System.FilePath.pathExists ckpt
      expect
          (stalled && sendRc == 0 && ended && kept &&
            visits == [(true, 4, true), (true, 4, true)] &&
            still == some "4" &&
            held &&
            read == some 0 &&
            freed &&
            recorded &&
            stays)
          s!"{what} (kept={kept}, visits {visits}, exit {still}, held={held}, read={read}, \
          freed={freed}, recorded={recorded}, stays={stays})"

/-- An attach to a session a signal to its daemon saved, which its daemon holds while the disk
holds its end record up (`stallRecord`), is shown the saved screen and told that the signal saved
the session, and the checkpoint stays (`ended_answers`), so that once the daemon has let the name
go an attach resumes the session. -/
private def lateResume (e : Env) : IO Unit := do
  let name := "late-resume"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let ckpt := s!"{e.dir}/{name}.ckpt"
  let what :=
    "an attach to a saved session its daemon holds for its end record shows its screen, tells \
      that a signal saved it and keeps it to resume"
  let stalled ← stallRecord e name "echo resume-$((40+2)); exec sleep 1000"
  holding e name fifo what fun daemon => do
      let shown ← e.awaitCapture name "resume-42"
      let signalled ← daemon.signal 15
      let saved ←
        await s!"the daemon of {name} to say that a signal saved it"
            (return (← e.info name "saved") == some "15")
      let viewer ← e.spawn #["attach", "--read-only", name]
      let (told, code) ←
        try
          let out ← IO.mkRef ByteArray.empty
          let told ←
            viewer.awaitText out fun out =>
                hasText out "resume-42" && hasText out "was saved when signal 15 stopped its daemon"
          pure (told, ← viewer.awaitExit)
        finally
          viewer.bye (sendDetach := false)
      let kept ← System.FilePath.pathExists ckpt
      let held ← daemon.alive
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let client ← e.spawn #["attach", name]
      let resumed ←
        try
          let attached ← e.awaitClients name 1
          let live := (← e.info name "saved").isNone
          client.detach
          pure (attached && live)
        finally
          client.bye (sendDetach := false)
      expect
          (stalled && shown && signalled && saved && told &&
            code == Int64.ofNat (Linger.Os.Answer.code (.saved 15)).toNat &&
            kept &&
            held &&
            read == some 0 &&
            freed &&
            resumed)
          s!"{what} (told={told}, attach {code}, kept={kept}, held={held}, read={read}, \
          freed={freed}, resumed={resumed})"

/-- Keys, a resize and a detach sent to a session whose program ended, which its daemon holds while
the disk holds its end record up (`stallRecord`), answer as once its daemon has gone
(`ended_answers`, `answers_true`): each finds no session, 127, saying so. -/
private def lateSend (e : Env) : IO Unit := do
  let name := "late-send"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "keys, a resize and a detach sent to an ended session its daemon holds for its end record \
      find no session"
  let stalled ← stallRecord e name "read y; exit 6"
  holding e name fifo what fun daemon => do
      let (sendRc, _, _) ← e.cli #["send", name, "end\n"]
      let ended ←
        await s!"the daemon of {name} to say how its program ended"
            (return (← e.info name "exit") == some "6")
      let answers ←
        [#["send", name, "late\n"], #["resize", name, "100", "40"], #["detach", name]].mapM
            fun args => do
            let (rc, _, err) ← e.cli args
            return (rc, has err s!"no session '{name}'")
      let held ← daemon.alive
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let missing := (Linger.Os.Answer.code .notFound, true)
      expect
          (stalled && sendRc == 0 && ended && answers == [missing, missing, missing] && held &&
            read == some 0 &&
            freed)
          s!"{what} (answers {answers}, held={held}, read={read}, freed={freed})"

/-- `linger` run with `args` in the directory of `e` (`Env.cli`) on a task of its own: its exit
status, output and error output, and when it answered, in monotonic ms. -/
private def cliTask (e : Env) (args : Array String) :
    IO (Task (Except IO.Error ((UInt32 × String × String) × Nat))) :=
  IO.asTask
    (do
      let answer ← e.cli args
      return (answer, ← Os.Shell.monotonicMs))
    Task.Priority.dedicated

/-- End the program of the session `name` in the directory of `e`, a shell that reads a line and
exits 3, with nobody attached, so that its daemon keeps its checkpoint (`seenBy`), and wait until
the daemon closes a connection it answered before, as an ending closes every connection once it told
how the session ended (`Ending.effects`): the daemon then holds the name until its end record is
written (`last_write_decides`), answering as its ended session (`ended_answers`). Whether the
connection was answered, the line was sent and the daemon closed the connection. -/
private def endUnseen (e : Env) (name : String) : IO Bool := do
  let fd ← connectedOr s!"a client of {name}" (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
  try
    Linger.Session.Shell.Client.sendMsg fd .info
    let answer ← awaitBy s!"the daemon of {name} to answer" (repliesUntil fd 1)
    let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
    -- nothing more is asked, so nothing comes before the daemon closes the connection
    let rest ← awaitBy s!"the daemon of {name} to close its connections" (repliesUntil fd 1)
    return answer.any (·.contains .done) && sendRc == 0 && rest == some []
  finally
    Os.Shell.close fd

/-- Whether a client's connection to the socket at `path` waits for the daemon to accept it, as
`/proc/net/unix` lists it from the client's connect on: the row of a stream socket in state 02,
connecting, that names the path, since a connection's socket on the listener's side takes the
listener's address, and goes to state 03, connected, once the daemon accepts it; `none` where
there is no `/proc`. -/
private def waitingAt (path : String) : IO (Option Bool) := do
  unless ← System.FilePath.pathExists "/proc/net/unix" do
    return none
  -- a row: number, references, protocol, flags, type (0001 a stream), state, inode and path, the
  -- bytes another program's socket was bound to, which need not be UTF-8
  let word (text : String) := text.toUTF8.toList
  let waits (row : List UInt8) : Bool :=
    match (row.splitOn 0x20).filter (!·.isEmpty) with
    | _ :: _ :: _ :: _ :: kind :: state :: _ :: rest =>
      kind == word "0001" && state == word "02" &&
        List.intercalate [(0x20 : UInt8)] rest == word path
    | _ => false
  return some (((← IO.FS.readBinFile "/proc/net/unix").toList.splitOn 0x0A).any waits)

/-- Wait, under the hang guard, until a client's connection to the socket at `path` waits for the
daemon to accept it (`waitingAt`): whether one does, or, without waiting, `none` where there is no
`/proc`, which cannot tell, so that the check says SKIP (`expectMeasured`). -/
private def awaitWaiting (what path : String) : IO (Option Bool) := do
  let some _ ← waitingAt path | return none
  some <$> await what (return (← waitingAt path) == some true)

/-- Whether a daemon holds both locks of the session `name`, whose ID is its name, in the directory
of `e`: its lock beside its socket and its lock in `.locks` (`lockFree`). -/
private def nameLocked (e : Env) (name : String) : IO Bool := do
  return !(← lockFree s!"{e.dir}/{name}.lock") && !(← lockFree s!"{e.dir}/.locks/{name}.lock")

/-- A start of a name whose program ended unseen, while its daemon holds the name for its end record
(`endUnseen`), waits for it and is told how the program ended: the daemon the start begins says that
it waits for the name's locks (`claimRetry`, `claimWaitLine`), and once the disk has the record, as
a reader copies it from the FIFO into a regular file in its place (`readFifo`), reads it holding
them (`Daemon.savedLine`). The start answers `notDone`, saying that the session ended, with the
status the record holds, and that an attach shows it, and leaves the session as it was. -/
private def lateClaim (e : Env) : IO Unit := do
  let name := "late-claim"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "a start of a name whose daemon holds it for its end record waits for it, and is told how the \
      session ended once the record is on disk"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "read x; exit 3"]
  let made ← plantFifo fifo
  holding e name fifo what fun daemon => do
      let ended ← endUnseen e name
      let start ← cliTask e #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
      let waits ←
        await s!"the start of {name} to wait for its daemon"
            (return has (← e.log name) (claimWaitLine name))
      -- a write that has yet to open the FIFO would open a file in its place once it is moved
      -- aside, and the reader would wait for good
      let writes ← awaitOpen daemon.pid
      let read ← readFifo fifo fifo
      let ((againRc, _, againErr), _) ← IO.ofExcept (← IO.wait start)
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let recorded ← recordEnded s!"{e.dir}/{name}.end" 3
      let kept ← System.FilePath.pathExists s!"{e.dir}/{name}.ckpt"
      expect
          (startRc == 0 && made && ended && waits && writes && read == some 0 &&
            againRc == Linger.Os.Answer.code .notDone &&
            has againErr
              s!"session '{name}' ended (status 3); attach to see it, which discards it, or kill \
              it to discard it" &&
            freed &&
            recorded &&
            kept)
          s!"{what} (waits={waits}, writes={writes}, read={read}, start {againRc} \
          {againErr.quote}, freed={freed}, recorded={recorded}, kept={kept})"

/-- The two commands that begin a session again right after one ended wait for the ended one's last
write, which the disk holds up (`stallRecord`), and go on once it is over (`last_write_decides`): a
start of a name a kill just freed, and a resume of a session a signal to its daemon just saved. The
daemon each begins says that it waits for the name's locks (`claimWaitLine`); once the disk has the
end record, as a reader copies it from the FIFO into a regular file in its place (`readFifo`), the
command answers 0 and the session runs, on a pid of its own. -/
private def lateSuccessor (e : Env) : IO Unit := do
  for (name, saves, args) in
    [("late-start", false, #["start", "late-start", "/bin/sh", "-c", "exec sleep 1000"]),
      ("late-again", true, #["resume", "late-again"])] do
    let fifo := s!"{e.dir}/{name}.end.tmp"
    let what :=
      s!"a {args[0]!} of a name whose session just ended waits for the session's last write and \
        then runs it"
    let stalled ← stallRecord e name "exec sleep 1000"
    holding e name fifo what fun daemon => do
        let before ← e.info name "pid"
        let ended ←
          if saves then
            let sent ← daemon.signal 15
            await s!"the daemon of {name} to say that a signal saved it"
                (return sent && (← e.info name "saved") == some "15")
          else
            let (rc, _, _) ← e.cli #["kill", name]
            pure (rc == Linger.Os.Answer.code .done)
        let again ← cliTask e args
        let waits ←
          await s!"the {args[0]!} of {name} to wait for its daemon"
              (return has (← e.log name) (claimWaitLine name))
        let held ← daemon.alive
        let read ← readFifo fifo fifo
        let ((rc, _, err), _) ← IO.ofExcept (← IO.wait again)
        let after ← e.info name "pid"
        expect
            (stalled && before.isSome && ended && waits && held && read == some 0 && rc == 0 &&
              after.isSome &&
              after != before)
            s!"{what} (stalled={stalled}, ended={ended}, waits={waits}, held={held}, \
            read={read}, {rc} {err.quote}, pid {before} then {after})"

/-- A kill whose connection its daemon never answers, as the daemon ends with that connection in its
queue, ends the session all the same: the worker of a session a save of which landed is stopped, the
kill connects and waits for its answer, and the daemon is killed, both its processes
(`Served.crash`), so that the kill's connection is lost: the kill asks again on a connection of its
own, which no daemon takes (`askEnd`), and discards what the session left (`cmdKill`), answering 0
within `replyMs` of the daemon's end, and leaving no checkpoint, final screen or held lock, and a
record that says that the session was discarded. The daemon is killed once the kill's connection
waits for it to accept it (`waitingAt`), which only `/proc` shows: where there is none, the check
says SKIP. -/
private def lostKill (e : Env) : IO Unit := do
  let name := "lost-kill"
  let what := "a kill whose connection its daemon ends without answering ends the session"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  let saved ← await s!"the first save of {name} to land" (return (← e.info name "lastsave").isSome)
  match ← e.served name with
  | none =>
    expect false s!"{what} (no daemon of {name} answered)"
  | some daemon =>
    let worker := daemon.worker.getD daemon.holder
    try
      let sent ← worker.signal Os.Shell.sigstop
      let held ← await s!"the daemon of {name} to stop" (return sent && (← stopped worker.pid))
      let kill ← cliTask e #["kill", name]
      let reached ← awaitWaiting s!"the kill of {name} to reach its daemon" s!"{e.dir}/{name}.sock"
      let ended ← daemon.crash name
      let endedAt ← Os.Shell.monotonicMs
      let ((killRc, _, killErr), killed) ← IO.ofExcept (← IO.wait kill)
      let record ← recordAt s!"{e.dir}/{name}.end"
      let left ←
        [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
      let locks ← heldLocks (System.FilePath.mk e.dir)
      expectMeasured reached.isSome
          (startRc == 0 && saved && held && reached != some false && ended &&
            killRc == Linger.Os.Answer.code .done &&
            killed - endedAt ≤ Linger.Session.process.replyMs &&
            record matches some .dismissed &&
            left.isEmpty &&
            locks.isEmpty)
          s!"{what} (saved={saved}, held={held}, reached={reached}, ended={ended}, kill \
          {killRc} {killed - endedAt} ms after its daemon's end {killErr.quote}, \
          dismissed={record matches some .dismissed}, left {left}, locks {locks})"
    finally
      discard <| worker.signal Os.Shell.sigcont
      daemon.close
  e.killAll #[name]

/-- The holder of a session of `e` whose worker is `worker`, that worker's parent, pinned
(`Os.Shell.pin`) once judged one of this suite's own (`Env.owns`), which the caller closes: for a
session whose program has ended, by which `Env.holder` finds none. -/
private def holderOf (e : Env) (worker : Os.Shell.Pin) : IO (Option Os.Shell.Pin) := do
  let some { parent, .. } ← procOf worker.pid | return none
  unless 1 < parent && parent ≤ 0x7FFFFFFF && (← worker.alive) do
    return none
  Os.Shell.pin parent.toUInt32 (e.owns parent.toUInt32)

/-- A kill of a session whose daemon holds the name for its end record (`last_write_decides`), and
is stopped there, its holder with its worker, as a host that stalls all of it stops it, waits for
that daemon's answer, however long it takes (`askEnd`), and says so. The daemon stays stopped for
twice as long as a command awaits an answer (`Client.replySilenceMs`), for which a holder that ran
would end a worker that says nothing to the kill's knocks (`Shell.Client.knock`); once it runs
again, its write going on into a reader that opens the FIFO in its place, and lets the name go, the
kill answers 0 within `replyMs`, and leaves no checkpoint or final screen. -/
private def stalledKill (e : Env) : IO Unit := do
  let name := "stalled-kill"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "a kill waits for a daemon stopped while it holds the name for its last writes, and ends the \
      session once the daemon runs again"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "read x; exit 3"]
  let made ← plantFifo fifo
  holding e name fifo what fun daemon => do
      let ended ← endUnseen e name
      let holds ←
        await s!"the daemon of {name} to hold the name for its last writes"
            (return has (← e.log name) "holds its name until its last writes are over")
      let reader ← IO.mkRef (none : Option (IO.Process.Child ⟨.null, .null, .null⟩))
      let resumed ← IO.mkRef 0
      let holder ← IO.mkRef (none : Option Os.Shell.Pin)
      let silence := Linger.Session.process.replyMs
      let hold ←
        whileHeld
            (do
              -- its holder with it, which it is found by, since the program has ended
              holder.set (← holderOf e daemon)
              let some holder ← holder.get | return false
              unless (← daemon.signal Os.Shell.sigstop) && (← holder.signal Os.Shell.sigstop) do
                return false
              await s!"the daemon of {name} to stop"
                  (return (← stopped daemon.pid) && (← stopped holder.pid)))
            (do
              -- the stopped write goes on into this reader once the daemon runs again
              let child ←
                launch <|
                    IO.Process.spawn
                      { cmd := "/bin/sh",
                        args := #["-c", "exec cat \"$1\" > /dev/null", "sh", fifo], stdin := .null,
                        stdout := .null, stderr := .null }
              reader.set (some child)
              let sent ← daemon.signal Os.Shell.sigcont
              resumed.set (← Os.Shell.monotonicMs)
              let whole ←
                match ← holder.get with
                | some holder =>
                  try
                    pure
                        ((← holder.signal Os.Shell.sigcont) &&
                          (←
                            await s!"the holder of {name} to run again"
                                (return !(← stopped holder.pid))))
                  finally
                    holder.close
                | none =>
                  pure false
              return sent && whole &&
                  (← await s!"the daemon of {name} to run again" (return !(← stopped daemon.pid))))
            (2 * silence + Linger.Session.Disk.lateMs)
            (do
              let (rc, _, err) ← e.cli #["kill", name]
              return (rc, err, ← Os.Shell.monotonicMs))
      let read ←
        match ← reader.get with
        | some child =>
          awaitProcess child s!"a write to give the FIFO {fifo} its bytes"
        | none =>
          pure none
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let (killRc, killErr, killed) := hold.result
      let told := has killErr ((Linger.App.client.killSays name .held).getD "")
      let ran ← resumed.get
      let left ←
        [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
      expect
          (startRc == 0 && made && ended && holds && hold.taken && hold.outlasted &&
            hold.released &&
            told &&
            killRc == Linger.Os.Answer.code .done &&
            killed - ran ≤ silence &&
            read == some 0 &&
            freed &&
            left.isEmpty)
          s!"{what} (hold taken={hold.taken} outlasted={hold.outlasted} \
          released={hold.released}, kill {killRc} {killed - ran} ms after the daemon ran again \
          {killErr.quote}, read={read}, freed={freed}, left {left})"

/-- A kill whose daemon answers nobody, as a stopped one, has asked nothing of the session yet
(`askEnd`): it says that it waits for an answer, and once the person leaves it, the daemon, run
again, goes on with its session, whose program takes what is typed. -/
private def leftKill (e : Env) : IO Unit := do
  let name := "left-kill"
  let what := "a kill a person leaves while its daemon answers nobody ends nothing"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  let some daemon ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let sent ← daemon.signal Os.Shell.sigstop
    let held ← await s!"the daemon of {name} to stop" (return sent && (← stopped daemon.pid))
    let kill ← e.beside #["kill", name]
    let told ← kill.says ((Linger.App.client.killSays name .held).getD "")
    discard <| Os.Shell.signalChild kill.child.pid 2
    let (code, _) ← kill.finish s!"the kill of {name} a person left to end"
    let resumed ← daemon.signal Os.Shell.sigcont
    let (sendRc, _, _) ← e.cli #["send", name, "typed-after\n"]
    let shown ← e.awaitCapture name "typed-after"
    let record := (← e.reading name #["ls", "--porcelain", name]).out
    expect
        (startRc == 0 && held && told && code == some (128 + 2) && resumed && sendRc == 0 &&
          shown &&
          has record "\"state\":\"live\"")
        s!"{what} (held={held}, told={told}, kill {code}, send {sendRc}, shown={shown}, \
          {record.trimAscii})"
  finally
    discard <| daemon.signal Os.Shell.sigcont
    daemon.close
  e.killAll #[name]

/-- A kill a person leaves once it says that it waits leaves its session ending
(`kill_waits_for_program`): the program saves its work and ends by itself, nobody hurrying it, and
the session, which the kill discards once it ended, keeps how it ended alone. -/
private def partedKill (e : Env) : IO Unit := do
  let name := "parted-kill"
  let file (what : String) := s!"{e.home}/{name}.{what}"
  let (startRc, _, _) ←
    e.cli
        #["start", name, "/bin/sh", "-c",
          s!"trap 'saving=1' HUP; : > {file "set"}; \
            while [ -z \"$saving\" ]; do sleep 0.05; done; \
            {untilExists e.home (file "go")}; echo work > {file "work"}; exit 4"]
  let set ← awaitPath (file "set")
  let some daemon ← e.daemon name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let kill ← e.beside #["kill", name]
    let told ← kill.says (killWaits name)
    discard <| Os.Shell.signalChild kill.child.pid 2
    let (code, _) ← kill.finish s!"the kill of {name} a person left to end"
    let running := (← e.info name "pid").isSome
    IO.FS.writeFile (file "go") ""
    let freed ← await s!"the daemon of {name} to end" (gone daemon)
    let work := (← readText (file "work")).trimAscii.toString
    let recorded ← recordEnded s!"{e.dir}/{name}.end" 4
    let left ←
      [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
    expect
        (startRc == 0 && set && told && code == some (128 + 2) && running && freed &&
          work == "work" &&
          recorded &&
          left.isEmpty)
        s!"a kill a person leaves as it waits leaves its session ending, its program saving its \
          work (told={told}, kill {code}, running={running}, freed={freed}, work {work.quote}, \
          recorded={recorded}, left {left})"
  finally
    IO.FS.writeFile (file "go") ""
    daemon.close

/-- Wait, under the hang guard, for a second in which the command `waiting`, which runs beside its
check, and the processes `pids` wake three times at most, or for the command to end: how many times
they woke in the last second it looked at, none where there is no `/proc`. A command that looks
again and again, however briefly it sleeps in between, has no such second. -/
private def quietSecond (what : String) (waiting : Beside) (pids : List UInt32) : IO (Option Nat) :=
  do
  let woke ← IO.mkRef (none : Option Nat)
  discard <|
      await what do
        if ← waiting.ended then
          return true
        -- kept, a claim about time: that nothing wakes what waits, which only time passing shows
        match ← (Quiet.wakeupsOver (waiting.child.pid :: pids) 1000).toBaseIO with
        | .ok counted =>
          woke.set counted
          return counted.all (· ≤ 3)
        | .error _ =>
          -- a thread that ended between the listing and the read: look again
          return false
  woke.get

/-- A kill of a session that a signal to its daemon ended says that it waits for the program, which
ignores that signal and the hang-up and runs on, until a second kill ends it by force, when both
answer 0 and leave no checkpoint or final screen (`kill_waits_for_program`). The first sleeps as it
waits, as the daemon's two processes do (`quietSecond`), which only `/proc` shows: where there is
none, that check says SKIP. -/
private def outlivedKill (e : Env) : IO Unit := do
  let name := "outlived-kill"
  let (startRc, _, _) ←
    e.cli #["start", name, "/bin/sh", "-c", "trap '' HUP TERM; echo up; exec sleep 1000"]
  let up ← e.awaitCapture name "up"
  let some served ← e.served name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
    try
      let sent ← (served.worker.getD served.holder).signal 15
      let saved ←
        await s!"the daemon of {name} to say that a signal saved it"
            (return sent && (← e.info name "saved") == some "15")
      let first ← e.beside #["kill", name]
      let told ← first.says (killWaits name)
      let woke ← quietSecond s!"a second in which the kill of {name} sleeps" first served.pids
      let waits := !(← first.ended) && !(← gone program)
      let (secondRc, _, secondErr) ← e.cli #["kill", name]
      let ended ← gone program
      let (firstRc, firstErr) ← first.finish s!"the first kill of {name} to end"
      let left ←
        [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
      expect
          (startRc == 0 && up && saved && told && waits && secondRc == 0 && ended &&
            firstRc == some 0 &&
            left.isEmpty)
          s!"a kill of a session that a signal ended says that it waits for the program, which \
            runs on, until a second ends that by force, and both answer done (saved={saved}, \
            told={told}, waited={waits}, second {secondRc} {secondErr.trimAscii.toString.quote}, \
            ended={ended}, first {firstRc} {firstErr.trimAscii.toString.quote}, left {left})"
      expectMeasured woke.isSome (waits && woke.all (· ≤ 3))
          s!"a kill that waits for a program that outlives its session sleeps, as the daemon it \
            asked does (waited={waits}, woke {woke} times in 1 s)"
    finally
      program.close
  finally
    served.close
    e.killAll #[name]

/-- A kill that waits for its program as a signal to the daemon ends the session, which that signal
saves to resume, waits on (`kill_waits_for_program`): the program saves its work and ends by itself,
and only then does the kill answer 0, saying nothing more, having discarded what the signal saved,
so that the name keeps nothing to resume. -/
private def signalledKill (e : Env) : IO Unit := do
  let name := "signalled-kill"
  let file (what : String) := s!"{e.home}/{name}.{what}"
  let ckpt := s!"{e.dir}/{name}.ckpt"
  let (startRc, _, _) ←
    e.cli
        #["start", name, "/bin/sh", "-c",
          s!"trap '' HUP TERM; : > {file "set"}; {untilExists e.home (file "go")}; \
            echo work > {file "work"}; exit 4"]
  let set ← awaitPath (file "set")
  let some served ← e.served name | throw (IO.userError s!"no daemon answered for '{name}'")
  try
    let kill ← e.beside #["kill", name]
    let told ← kill.says (killWaits name)
    let sent ← served.holder.signal 15
    let saved ←
      await s!"the session {name} to end saved, its checkpoint written" do
          return sent && (← e.info name "saved") == some "15" && (← System.FilePath.pathExists ckpt)
    let woke ← quietSecond s!"a second in which the kill of {name} sleeps" kill served.pids
    let waits := !(← kill.ended) && !(← System.FilePath.pathExists (file "work"))
    let before ← kill.said.get
    let began ← Os.Shell.monotonicMs
    IO.FS.writeFile (file "go") ""
    let (code, said) ← kill.finish s!"the kill of {name} to end"
    -- a name held while its daemon exits is told once that lasted, as a slow host may make it
    let quiet := said == before || (← Os.Shell.monotonicMs) - began ≥ Linger.App.Api.tellMs
    let work := (← readText (file "work")).trimAscii.toString
    let left ←
      [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
    let (resumeRc, _, resumeErr) ← e.cli #["resume", name]
    expect
        (startRc == 0 && set && told && saved && waits && code == some 0 && quiet &&
          work == "work" &&
          left.isEmpty &&
          resumeRc == Linger.Os.Answer.code .notFound)
        s!"a kill that waits as a signal ends its session waits on until the program ends by \
          itself, says nothing more, and leaves nothing to resume (told={told}, saved={saved}, \
          waited={waits}, woke {woke} times in 1 s, kill {code} {said.trimAscii.toString.quote}, \
          quiet={quiet}, work {work.quote}, left {left}, resume {resumeRc} \
          {resumeErr.trimAscii.toString.quote})"
  finally
    IO.FS.writeFile (file "go") ""
    served.close
    e.killAll #[name]

/-- The line a command that would begin a daemon for `name` says when that daemon gave up its
claim of the name's locks, which another process held throughout its wait, `verb` saying what it
would have done. -/
private def ownedLine (name verb : String) : String :=
  s!"session '{name}' did not {verb}: session is owned by another process"

/-- A start whose session's saves the disk holds up, a FIFO at the checkpoint's temporary file
(`plantFifo`) from before the start, waits for none of them (`one_owner`): it answers that its
program runs sooner than a write is called late (`Session.Disk.lateMs`), the program reads what a
`send` gives it and a capture shows what it wrote, while no checkpoint is on disk; the session's
first save, which its loop asks for and which blocks in its open of the FIFO, is told late
(`saves_told`), no sooner than `Disk.lateMs` after the start began. Once that write, which waits
there by then (`awaitOpen`), is over, failed here (`readFifo`), which the daemon's log reports, the
session saves again, by a save that makes its temporary file afresh, and then tells no save late or
failed, and the checkpoint on disk holds what the program wrote. -/
private def unheldStart (e : Env) : IO Unit :=
  inTime fun play tell => do
    let name := s!"unheld-start{play}"
    let fifo := s!"{e.dir}/{name}.ckpt.tmp"
    let ckpt := s!"{e.dir}/{name}.ckpt"
    let what :=
      "a start whose saves the disk holds up answers at once that its program runs, which reads \
      its input, and its session tells its save late until one lands"
    let made ← plantFifo fifo
    let began ← Os.Shell.monotonicMs
    let (startRc, _, startErr) ←
      e.cli #["start", name, "/bin/sh", "-c", "read x; echo begun-$((40+2)); exec sleep 1000"]
    let startMs := (← Os.Shell.monotonicMs) - began
    holding e name fifo what fun daemon => do
        let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
        let shown ← e.awaitCapture name "begun-42"
        let late ←
          await s!"the daemon of {name} to say that its save is late"
              (return (← e.info name "savelate") == some "true")
        let lateMs := (← Os.Shell.monotonicMs) - began
        let unsaved := !(← System.FilePath.pathExists ckpt) && (← e.info name "lastsave").isNone
        -- a save that has yet to open the FIFO would open a file in its place once it is moved
        -- aside, and the reader would wait for good
        let writes ← awaitOpen daemon.pid
        let read ← readFifo fifo s!"{e.dir}/{name}.read"
        let landed ←
          await s!"a save of {name} to land"
              (return
                (← e.info name "lastsave").isSome && (← e.info name "savelate") == some "false" &&
                  (← e.info name "savefailed") == some "false")
        let logged := has (← e.log name) "checkpoint save failed"
        let kept ← screenShows ckpt "begun-42"
        tell (startMs < Linger.Session.Disk.lateMs)
            (made && startRc == 0 && sendRc == 0 && shown && late &&
              lateMs ≥ Linger.Session.Disk.lateMs &&
              unsaved &&
              writes &&
              read == some 0 &&
              landed &&
              logged &&
              kept)
            (expect ·
              s!"{what} (start {startRc} in {startMs} ms {startErr.quote}, send {sendRc}, \
          shown={shown}, late={late} after {lateMs} ms, unsaved={unsaved}, writes={writes}, \
          read={read}, landed={landed}, logged={logged}, kept={kept})")

/-- A start whose first write, its running record, the disk holds up, a FIFO at the record's
temporary file (`plantFifo`), waits for it however long it takes, saying so in its session's log,
and starts nothing before (`last_write_decides`): its program has not run by then, and it has waited
past the claim's wait of a resume of the name meanwhile. That resume, which finds no daemon that
answers and no saved session, begins a daemon that waits for the locks the start's holds and gives
up once its claim's wait has passed, answering 125, saying that another process owns the session.
Once the disk has the record, as a reader copies it from the FIFO into a regular file in its place
(`readFifo`), the start answers that its program runs, which it does. A checkpoint that came while the
start waited, past its look at the name's, stays as it is: the session's first save, which finds it
there, replaces nothing and says so in the log (`start_keeps_saved`). -/
private def lateBegin (e : Env) : IO Unit := do
  let name := "late-begin"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let ran := s!"{e.dir}/{name}.ran"
  let what :=
    "a start whose running record the disk holds up waits for it, its program not begun, and runs \
      once the record is in place, and a resume meanwhile waits for the name"
  let made ← plantFifo fifo
  try
    let start ← cliTask e #["start", name, "/bin/sh", "-c", ": > \"$0\"; exec sleep 1000", ran]
    let locked ← await s!"the daemon of {name} to hold its locks" (nameLocked e name)
    let resumeBegan ← Os.Shell.monotonicMs
    let (resumeRc, _, resumeErr) ← e.cli #["resume", name]
    let resumeMs := (← Os.Shell.monotonicMs) - resumeBegan
    let waits := !(← IO.hasFinished start) && !(← System.FilePath.pathExists ran)
    let logged := has (← e.log name) Linger.Session.Shell.Daemon.firstWritesLine
    let ckpt := s!"{e.dir}/{name}.ckpt"
    IO.FS.writeFile ckpt "another's"
    -- a write that has yet to open the FIFO would open a file in its place once it is moved aside,
    -- and the reader would wait for good
    let writes := (← e.withBegun "__start" name fun daemon => awaitOpen daemon.pid).getD false
    let read ← readFifo fifo fifo
    let ((startRc, _, startErr), _) ← IO.ofExcept (← IO.wait start)
    let runs ← await s!"the program of {name} to run" (System.FilePath.pathExists ran)
    let live := (← e.info name "pid").isSome
    let refused ←
      await s!"the first save of {name} to find a checkpoint there"
          (return has (← e.log name) s!"a checkpoint is already at {ckpt}")
    let stays := (← IO.FS.readBinFile ckpt).data == "another's".toUTF8.data
    expect
        (made && locked && resumeRc == Linger.Os.Answer.code .failed &&
          has resumeErr (ownedLine name "resume") &&
          resumeMs ≥ Linger.Session.process.claimWaitMs &&
          waits &&
          logged &&
          writes &&
          read == some 0 &&
          startRc == 0 &&
          runs &&
          live)
        s!"{what} (locked={locked}, resume {resumeRc} in {resumeMs} ms {resumeErr.quote}, \
        waits={waits}, logged={logged}, writes={writes}, read={read}, start {startRc} \
        {startErr.quote}, runs={runs}, live={live})"
    expect (refused && stays)
        s!"a new session's first save leaves a checkpoint that came since its start's look as it \
          is, and says so in the log (said={refused}, as it was={stays})"
  finally
    freeFifo fifo
    e.killAll #[name]

/-- A resume of a session a signal saved, whose first write, its running record, the disk holds up,
a FIFO at the record's temporary file (`plantFifo`), waits for it as a start does (`lateBegin`), so
that a start of the name meanwhile, which finds no daemon that answers, begins a daemon that waits
for the locks the resume's holds and gives up once its claim's wait has passed, answering 125,
saying that another process owns the session. Once the write is over, failed here (`readFifo`), the
resume answers 125 too, saying that the session did not resume and that its record was not replaced
(`unsaved`), and the session is as the signal saved it (`refused_leaves_nothing`): resumable, its
record saying that the signal saved it, and its checkpoint holding its screen. -/
private def lateResumeBegin (e : Env) : IO Unit := do
  let name := "late-begin-resume"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let ckpt := s!"{e.dir}/{name}.ckpt"
  let what :=
    "a resume whose running record the disk holds up waits for it, answers 125 once it fails and \
      leaves the session saved, and a start meanwhile waits for the name"
  let (startRc, _, _) ←
    e.cli #["start", name, "/bin/sh", "-c", "echo begin-$((40+2)); exec sleep 1000"]
  let shown ← e.awaitCapture name "begin-42"
  let saved ←
    match ← e.daemon name with
    | some daemon =>
      try
        signalEnds daemon 15 s!"the daemon of {name} to end once a signal saved it"
      finally
        daemon.close
    | none =>
      pure false
  let made ← plantFifo fifo
  try
    let resume ← cliTask e #["resume", name]
    let locked ← await s!"the daemon of {name} to hold its locks" (nameLocked e name)
    let againBegan ← Os.Shell.monotonicMs
    let (againRc, _, againErr) ← e.cli #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
    let againMs := (← Os.Shell.monotonicMs) - againBegan
    let waits := !(← IO.hasFinished resume)
    -- as in `lateBegin`: the write waits in its open of the FIFO before the FIFO is moved aside
    let writes := (← e.withBegun "__resume" name fun daemon => awaitOpen daemon.pid).getD false
    let read ← readFifo fifo s!"{e.dir}/{name}.read"
    let ((resumeRc, _, resumeErr), _) ← IO.ofExcept (← IO.wait resume)
    let free ←
      await s!"the locks of {name} to be free"
          (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)
    let state ← e.state name
    let record ← recordAt s!"{e.dir}/{name}.end"
    let recorded :=
      match record with
      | some (.saved 15) => true
      | _ => false
    let kept ← screenShows ckpt "begin-42"
    expect
        (startRc == 0 && shown && saved && made && locked &&
          againRc == Linger.Os.Answer.code .failed &&
          has againErr (ownedLine name "start") &&
          againMs ≥ Linger.Session.process.claimWaitMs &&
          waits &&
          writes &&
          read == some 0 &&
          resumeRc == Linger.Os.Answer.code .failed &&
          has resumeErr s!"session '{name}' did not resume: {e.dir}/{name}.end was not replaced" &&
          free &&
          state == .resumable &&
          recorded &&
          kept)
        s!"{what} (locked={locked}, start {againRc} in {againMs} ms {againErr.quote}, \
        waits={waits}, writes={writes}, read={read}, resume {resumeRc} {resumeErr.quote}, \
        free={free}, {Linger.Display.Status.name state}, recorded={recorded}, kept={kept})"
  finally
    freeFifo fifo
    e.killAll #[name]

/-- What the daemon that a start of `name`, whose ID it is, begins reports, and how many
milliseconds it takes to, run in the place of its command, whose request it stands for (`standFor`),
with `extra` over its environment: a command asks the name's daemon first and begins none before it
answers (`Api.heardOf`), so that only a daemon that stops answering once the command asked it meets
the claim of the daemon the command begins (`claimRetry`). The report is taken as the command takes
it, so that the daemon ends (`reportTaken`); none for a daemon that reported nothing under the hang
guard. -/
private def claimed (e : Env) (name : String) (extra : Array (String × Option String) := #[]) :
    IO (Option Linger.Session.Start.Report × Nat) := do
  let report := s!"{e.dir}/{name}-{← IO.rand 0 0xFFFFFFFF}.report"
  let waiting ← standFor report
  let began ← Os.Shell.monotonicMs
  let daemon ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["__start", report, name, name, e.dir, "cli", "/bin/sh"],
            cwd := some e.home, env := e.procEnv ++ extra, stdin := .null, stdout := .null,
            stderr := .null }
  try
    let told ←
      await s!"the daemon a start of {name} began to report" (System.FilePath.pathExists report)
    let took := (← Os.Shell.monotonicMs) - began
    let said ←
      if told then
        let bytes ← IO.FS.readBinFile report
        IO.FS.removeFile report
        pure (Linger.Session.Start.Report.decode bytes.toList)
      else
        pure none
    discard <| awaitProcess daemon s!"the daemon a start of {name} began to end"
    return (said, took)
  finally
    closeEverywhere waiting
    reapOrKill daemon 0

/-- What a daemon that a start began reported (`claimed`), for a check to judge and to show: its
failure's status, none unless it failed, and the line it gave. -/
private def reported : Option Linger.Session.Start.Report → Option UInt32 × String
  | some (.failed status line) =>
    (some status.toUInt32, (String.fromUTF8? (ByteArray.mk line.toArray)).getD "")
  | some other => (none, (repr other).pretty)
  | none => (none, "it reported nothing")

/-- Whether a daemon a start of `name` began reported that another process owns the session,
linger's own failure, on the line `ownedLine` gives. -/
private def owned (name : String) (said : Option Linger.Session.Start.Report) : Bool :=
  let (status, line) := reported said
  status == some (Linger.Os.Answer.code .failed) && line.startsWith (ownedLine name "start")

/-- The daemon a start begins for a name whose live daemon is stopped, so that it tells nothing
(`Process.heard`) to the claim of the name's locks (`claimed`), waits as long as the claim's wait
and then reports that another process owns the session, and starts nothing: once the daemon runs
again, its session runs on. -/
private def stoppedClaim (e : Env) : IO Unit := do
  let name := "stopped-claim"
  let what :=
    "the daemon a start begins for a name whose daemon is stopped waits for it as long as a claim \
      waits, then reports that another process owns the session"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
  let pid ← e.info name "pid"
  match ← e.daemon name with
  | none =>
    expect false s!"{what} (no daemon of {name} answered)"
  | some daemon =>
    try
      let sent ← daemon.signal Os.Shell.sigstop
      let held ← await s!"the daemon of {name} to stop" (return sent && (← stopped daemon.pid))
      let (said, took) ←
        try
          claimed e name
        finally
          discard <| daemon.signal Os.Shell.sigcont
      let runs ← await s!"the session {name} to run on" (return (← e.info name "pid") == pid)
      expect
          (startRc == 0 && pid.isSome && held && owned name said &&
            took ≥ Linger.Session.process.claimWaitMs &&
            runs)
          s!"{what} ({reported said} in {took} ms, runs={runs})"
    finally
      daemon.close
  e.killAll #[name]

/-- The environment of one context of `fullQueue`: no `LINGER_DIR`, the runtime directory `run`
below the check's directory, which every context shares, and the state directory `state` below it,
each context's own. -/
private def queueContext (e : Env) (state : String) : Array (String × Option String) :=
  #[("LINGER_DIR", none), ("XDG_RUNTIME_DIR", some s!"{e.dir}/run"),
    ("XDG_STATE_HOME", some s!"{e.dir}/{state}")]

/-- A daemon whose queue of connections is full, as a stopped daemon's fills, keeps its name once
its socket lock file is gone, as a cleaner that ages the files of its directory takes it: `ls` keeps
its socket and lists it, its status unknown, and the daemon a start of its name begins, in a context
that shares its runtime directory and keeps a state directory of its own (`claimed`), reports that
another process owns the session, having found the queue full as it dropped the ID
(`Paths.unheardAt`), and the daemon answers with its program once it runs again. While the queue is
full, each command that asks the daemon something, run at once, a start of its name from that other
context among them, says once that it waits, and waits, past the ten seconds after which it once
gave up, and does its work once the daemon runs again and its queue drains (`Process.again`).
Stopped once more, its queue drained, the daemon queues the connections it does not answer, and
another such start's daemon refuses so too, its connect to the socket accepted as it drops the ID,
and the daemon answers with its program once it runs again. The daemon is stopped whole each time,
its holder with its worker: a holder that ran would end a worker that says nothing for so long to
those who knock (`Shell.Client.knock`). A nonblocking connect to a full queue
fails at once, which Linux tells apart (`Os.Connect.Failure.busy`) and macOS refuses as it refuses a
socket nothing listens on, so the checks, the last of which follows the first three, are skipped
there. -/
private def fullQueue (e : Env) : IO Unit := do
  let listed :=
    "ls keeps the socket of a daemon whose queue of connections is full, its socket lock file \
      gone, and lists it, its status unknown"
  let refused :=
    "the daemon a start of the name of a daemon whose queue of connections is full begins, in a \
      context that shares its runtime directory and keeps a state directory of its own, refuses, \
      and the daemon answers with its program once it runs again"
  let queued :=
    "the daemon a start of the name of a daemon stopped with room in its queue of connections \
      begins, its socket lock file gone, in a context that shares its runtime directory and keeps \
      a state directory of its own, refuses, and the daemon answers with its program once it runs \
      again"
  let waiting :=
    s!"each command that asks a daemon whose queue of connections is full something says once that \
      it waits, waits past {pastSilenceMs / 1000} s, and does its work once the queue drains"
  if System.Platform.isOSX then
    expectMeasured false true listed
    expectMeasured false true waiting
    expectMeasured false true refused
    expectMeasured false true queued
    return
  let home := queueContext e "a"
  let other := queueContext e "b"
  let socket := s!"{e.dir}/run/linger/full.sock"
  e.typeInEnv home "full" #["echo full-$((1+1))"]
  let ready ←
    await "a capture of full to show full-2" do
        return has (← e.cliEnv home #["capture", "full"]).2.1 "full-2"
  let program ← e.info "full" "pid" home
  let some served ←
    e.served "full" home | throw (IO.userError "no daemon answered for 'full' — nothing to SIGSTOP")
  -- the worker, whose queue fills, and then the holder
  let held := served.worker.getD served.holder
  let whole := served.worker.toList ++ [served.holder]
  let run : IO Unit := do
    for pin in whole do
      discard <| pin.signal Os.Shell.sigcont
  let fillers ← IO.mkRef (#[] : Array UInt32)
  try
    unless ← whole.allM (·.signal Os.Shell.sigstop) do
      throw (IO.userError "the daemon of 'full' had ended before it could be stopped")
    unless ← await "the daemon of 'full' to stop" (whole.allM (stopped ·.pid)) do
      throw (IO.userError "the daemon of 'full' did not stop")
    let mut failure : Option Os.Connect.Failure := none
    for _ in List.range 1024 do
      match ← Os.Shell.unixConnect socket true with
      | .ok fd =>
        fillers.modify (·.push fd)
      | .error why =>
        failure := some why
        break
    unless failure == some .busy do
      throw (IO.userError s!"the queue of 'full' did not fill ({reprStr failure})")
    IO.FS.removeFile s!"{e.dir}/run/linger/full.lock"
    let (_, listing, _) ← e.cliEnv home #["ls", "--porcelain"]
    let recs := records listing
    expect
        ((← System.FilePath.pathExists socket) && recs.contains ("name", "full") &&
          recs.contains ("status", Linger.Display.Status.name .unknown))
        s!"{listed} ({listing.trimAscii.toString.replace "\n" "; "})"
    let done := Linger.Os.Answer.code .done
    let asks : List (Ask × UInt32) :=
      ([(#["capture", "full"], home, done), (#["resize", "full", "80", "24"], home, done),
              (#["detach", "full"], home, done),
              (#["start", "full", "/bin/sh"], other, Linger.Os.Answer.code .notDone)] :
            List (Array String × Array (String × Option String) × UInt32)).map
        fun (args, extra, code) => ({ args, extra, says := waitsLine "full" }, code)
    let claim ← IO.asTask (claimed e "full" other) Task.Priority.dedicated
    let claimSaid ← IO.mkRef (none : Option Linger.Session.Start.Report)
    let ran ←
      e.heldUp (asks.map (·.1)) pastSilenceMs do
          -- the claim of the start's daemon is over before the queue drains
          if let .ok (said, _)← IO.wait claim then
            claimSaid.set said
          for fd in ← fillers.get do
            Os.Shell.close fd
          fillers.set #[]
          run
    let failed :=
      (ran.zip (asks.map (·.2))).filterMap fun (did, code) =>
        if did.waited && did.code == some code then none
        else some s!"{did.args}: waited={did.waited}, {did.code} {did.err.quote}"
    expect
        (ready && failed.isEmpty && (ran.head?.any fun did => has did.out "full-2") &&
          (ran.getLast?.any fun did => has did.err "session 'full' is running"))
        s!"{waiting} (failed {failed})"
    let after ← e.info "full" "pid" home
    let said ← claimSaid.get
    expect (owned "full" said && program.isSome && after == program)
        s!"{refused} ({reported said}, program {program} then {after})"
    -- stopped once more, its queue drained, the daemon queues each connection and answers none: the
    -- look of the start's daemon goes unanswered, and that daemon's drop of the ID finds its
    -- connect to the socket accepted (`Paths.unheardAt`)
    let stoppedAgain ←
      if after == program then
        let sent ← whole.allM (·.signal Os.Shell.sigstop)
        if sent then
          await "the daemon of 'full' to stop again" (whole.allM (stopped ·.pid))
        else
          pure false
      else
        pure false
    let again ←
      if stoppedAgain then
        try
          (·.1) <$> claimed e "full" other
        finally
          run
      else
        pure none
    let last ←
      if stoppedAgain then
        e.info "full" "pid" home
      else
        pure none
    expect (stoppedAgain && owned "full" again && program.isSome && last == program)
        s!"{queued} (stopped again={stoppedAgain}, {reported again}, program \
          {program} then {last})"
  finally
    for fd in ← fillers.get do
      Os.Shell.close fd
    run
    discard <| e.cliEnv other #["kill", "--", "full"]
    discard <| e.cliEnv home #["kill", "--", "full"]
    unless ← waitFor hangMs (return !(← held.alive) || (← hasEnded held.pid)) do
      discard <| signalEnds held Os.Shell.sigkill "the daemon of 'full', killed, to be gone"
    served.close

/-- A holder of a session's lock that listens on the session's socket with its queue of
connections full, as a stopped daemon's fills, counts as a daemon at once (`Paths.holderAt`): a
connect that waited for room in the queue would wait on a daemon that may never take one. macOS
refuses a connection to a full queue as it refuses one to a socket nothing listens on, so the
check is skipped there. -/
private def busyHolder (e : Env) : IO Unit := do
  let what := "a lock's holder whose queue of connections is full counts as a daemon at once"
  if System.Platform.isOSX then
    expectMeasured false true what
    return
  let path := s!"{e.dir}/holder.sock"
  let listener ← Os.Shell.unixListen path
  let queued ← IO.mkRef (#[] : Array UInt32)
  let (full, told, asked) ←
    try
      let mut full := false
      for _ in List.range 1024 do
        match ← Os.Shell.unixConnect path true with
        | .ok fd =>
          queued.modify (·.push fd)
        | .error why =>
          full := why == .busy
          break
      let asked ← IO.asTask (Paths.holderAt path s!"{e.dir}/holder.daemon") Task.Priority.dedicated
      let told ← await "the holder of a full queue to be told" (IO.hasFinished asked)
      pure (full, told, asked)
    finally
      Os.Shell.close listener
      for fd in ← queued.get do
        Os.Shell.close fd
  let holder ← IO.wait asked
  IO.FS.removeFile path
  let said :=
    match holder with
    | .ok found => reprStr found
    | .error err => toString err
  expect (full && told && holder matches .ok .daemon) s!"{what} ({said})"

/-- A daemon whose rounds fail keeps its session (`failures_survived`): with its limit on open
descriptors lowered below the number of descriptors its poll waits on, each round of its loop fails,
as poll(2) takes no more descriptors than that limit, and the daemon naps and tries again, its
program running on, and its log tells the failure, once; once the limit is back, the session runs
as before, what is sent to it reaches its program, and the log says once that the loop runs again
after the rounds that failed, two or more, which the one line told (`Failures.tells`). The program
prints a line a second to its terminal, which wakes the poll the daemon sleeps in as the limit
drops, and to a file, and the limit stays low until the log tells the failure, which the first
failed round does, and the program then printed twice more, a second or more in which the rounds,
each after a nap of at most a second, go on failing. Where `prlimit` is not there to lower the
limit, as on macOS, the check says SKIP (`expectMeasured`). -/
def failedRounds (e : Env) : IO Unit := do
  let name := "failed-rounds"
  let prlimit := "/usr/bin/prlimit"
  let measured ← System.FilePath.pathExists prlimit
  let ticks := s!"{e.dir}/failed-rounds.ticks"
  let ticked : IO Nat := do
    if ← System.FilePath.pathExists ticks then
      return ((← IO.FS.readFile ticks).splitOn "\n").length - 1
    return 0
  let (startRc, _, _) ←
    e.cli
        #["start", name, "/bin/sh", "-c",
          s!"while :; do echo tick; echo tick >> '{ticks}'; sleep 1; done & exec cat"]
  try
    let some daemon ← e.daemon name | throw (IO.userError s!"no daemon of {name} to pin")
    let some program ← e.program name | throw (IO.userError s!"no program of {name} to pin")
    try
      let limitOf : IO String := do
        let out ←
          IO.Process.output
              { cmd := prlimit,
                args :=
                  #["--pid", toString daemon.pid, "--nofile", "--raw", "--noheadings", "--output",
                    "SOFT,HARD"] }
        return out.stdout.trimAscii.toString
      let setLimit (soft hard : String) : IO Bool := do
        let out ←
          IO.Process.output
              { cmd := prlimit,
                args := #["--pid", toString daemon.pid, s!"--nofile={soft}:{hard}"] }
        return out.exitCode == 0
      let (lowered, held, restored) ←
        if measured then
          match (← limitOf).splitOn " " |>.filter (!·.isEmpty) with
          | [soft, hard] =>
            let lowered ← setLimit "1" hard
            -- the rounds fail while the limit stays low, and the first tells the log
            let told ←
              if lowered then
                await "the daemon of failed-rounds to tell a failed round"
                    (return has (← e.log name) "a round of the session's loop failed")
              else
                pure false
            -- two more ticks, a second or more, in which the rounds go on failing untold
            let before ← ticked
            let failing ←
              if told then
                await "the program of failed-rounds to tick twice more"
                    (return before + 2 ≤ (← ticked))
              else
                pure false
            let held := told && failing && (← daemon.alive) && (← program.alive)
            let restored ← setLimit soft hard
            pure (lowered, held, restored)
          | _ =>
            pure (false, false, false)
        else
          pure (true, true, true)
      let (sendRc, _, _) ← e.cli #["send", name, "after-rounds\n"]
      let reached ← e.awaitCapture name "after-rounds"
      -- the log's writer writes that the loop runs again off the loop, after the round that ran,
      -- so the input may reach the program before the line reaches the log
      if measured then
        discard <|
            await "the daemon of failed-rounds to tell that its loop runs again"
              (return has (← e.log name) "the session's loop runs again after")
      let log ← e.log name
      let failures := (log.splitOn "a round of the session's loop failed").length - 1
      let recovered := (log.splitOn "the session's loop runs again after").length - 1
      let after := ((log.splitOn "the session's loop runs again after ").drop 1).headD ""
      let rounds := (String.ofList (after.toList.takeWhile Char.isDigit)).toNat?.getD 0
      expectMeasured measured
          (startRc == 0 && lowered && held && restored && sendRc == 0 && reached &&
            (← program.alive) &&
            (!measured || failures == 1 && recovered == 1 && 2 ≤ rounds))
          s!"a daemon whose rounds fail while its descriptor limit is below its poll's keeps its \
            session, naps and logs the failure once however many rounds fail, and runs on once \
            the limit is back (lowered={lowered}, held={held}, restored={restored}, \
            reached={reached}, {failures} failure lines, {recovered} recovery lines, {rounds} \
            failed rounds)"
    finally
      program.close
      daemon.close
  finally
    e.killAll #[name]

/-! ## A host at its limit of processes

A process of linger's that can start no thread, as under a limit of processes (RLIMIT_NPROC) below
what the user runs, which Linux's `prlimit` sets on a running process, starts none and goes on: a
command answers that linger failed (`cli.noThread`), and a daemon's loop makes the calls of a
writer whose thread could not start itself, but for the lines of its log, which wait for their
thread, and an upgrade's probe, which it refuses (`Writers.without`), and tries again to start it. A
host without `prlimit`, as macOS, measures no limit, and each check says SKIP (`expectMeasured`). -/

/-- A command that can start no thread answers that linger failed, 125 (`cli.noThread`), saying
why, and runs nothing: a `send` to a remote session, whose transport a talk on pipes runs, once the
command read its remotes file, a FIFO that holds the read until the command's limit is set
(`heldRemotes`). -/
private def threadlessCommand (e : Env) : IO Unit := do
  let what :=
    "a command that can start no thread answers that linger failed, saying why, and runs nothing"
  unless ← System.FilePath.pathExists prlimitPath do
    expectMeasured false true what
    return
  let home := s!"{e.dir}/home"
  let (made, opened, ran, go, feed) ← heldRemotes e.dir home
  let send ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["send", "work@far", "hi"], cwd := some home,
            env := e.procEnv ++ #[("HOME", some home)], stdin := .null, stdout := .null,
            stderr := .piped }
  try
    let (reached, limits) ←
      try
        let reached ←
          await "the send to work@far to open its remotes file" (System.FilePath.pathExists opened)
        let limits ←
          if reached then
            lowerNproc send.pid
          else
            pure none
        pure (reached, limits)
      finally
        go.putStrLn "go"
        go.flush
    let rc ← waitOrKill send hangMs
    let err ← send.stderr.readToEnd
    let fed ← waitOrKill feed hangMs
    let transported ← System.FilePath.pathExists ran
    let failed := Linger.App.cli.code (Linger.App.cli.answer Linger.App.cli.noThread)
    expect
        (made && reached && limits.isSome && rc == some failed &&
          has err "/bin/sh: no thread can start now" &&
          fed == some 0 &&
          !transported)
        s!"{what} (rc {rc}: {err.trimAscii.toString.quote}, reached={reached}, \
          limited={limits.isSome}, fed={fed}, transported={transported})"
  finally
    reapOrKill send 1000
    reapOrKill feed 1000

/-- How many tries to start a daemon's writers again the restart probe makes while they cannot
start, before the one its log tells (`restartProbe`). -/
private def restartTries : Nat := 5

/-- The line the restart probe's loop says in its log while the log's thread cannot start
(`restartProbe`). -/
private def heldLine : String := "linger: a line that waits for the log's thread"

/-- The child of `threadRestart`, which `suites --restart-probe` runs. It says `ready` and waits
for `limited`, once its parent has lowered its limit of processes below what the user runs, then
starts a daemon's writers (`Writers.start`), none of which can start, and tries again to start them
each time a try is due (`Writers.restart`), as a daemon's loop does at its poll's deadlines,
`restartTries` times, and then once `failedLogMs` after the start, when its log tells the try; it
hands a call before and after, which it then makes itself (`Writers.call`). Its loop then begins
(`Writers.beginLoop`): it says a line in its log (`heldLine`), which waits for the log's thread, and
asks for an upgrade's probe, which is refused (`Writers.unprobed`). It says `restore` and waits for
`restored`, once its parent gave its limit back, tries again, which starts them, hands a call, which
a writer's thread makes, and stops them (`Writers.stop`). The end of the first and of the last of
these calls rings its loop's bell, which it then hears (`Writers.bell`). It writes what it found on
standard output, a word and its values a line, and its log's lines on standard error, answering 0
once it got so far, else 1. -/
def restartProbe : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line (text : String) : IO Unit := do
    stdout.putStrLn text
    stdout.flush
  line "ready"
  unless (← stdin.getLine).trimAscii.toString == "limited" do
    return 1
  let caller ← IO.getTID
  let tid : IO UInt64 := do
    return ← IO.getTID
  let madeBy (made : Except IO.Error UInt64) : String :=
    match made with
    | .ok id => if id == caller then "caller" else "writer"
    | .error _ => "none"
  -- whether the bell rings within `ms` milliseconds, and is still once heard
  let rings (ms : Int32) : IO Bool := do
    let look (ms : Int32) : IO Bool := do
      return (← Os.Shell.poll #[← Daemon.Writers.bell] #[Os.Shell.POLLIN] ms)[0]! != 0
    let rang ← look ms
    Daemon.Writers.hear
    return rang && !(← look 0)
  Daemon.Writers.hang
  let before ← Os.Shell.monotonicMs
  Daemon.Writers.start
  let after ← Os.Shell.monotonicMs
  let first ← IO.wait (← Daemon.Writers.call .refresh tid)
  let firstRang ← rings 0
  let some due ← Daemon.Writers.restart 0 | return 1
  let began := due - Linger.Session.process.restartAfter none
  line s!"began {before ≤ began && began ≤ after}"
  let mut next := due
  let mut waits : List Nat := []
  for _ in List.range restartTries do
    let some later ← Daemon.Writers.restart next | return 1
    waits := waits ++ [later - next]
    next := later
  let some told ← Daemon.Writers.restart (began + Linger.Session.process.failedLogMs) | return 1
  let late ← IO.wait (← Daemon.Writers.call .refresh tid)
  Daemon.Writers.beginLoop
  Daemon.report heldLine
  let held ← Daemon.Writers.logBusy
  let refused :=
    match ← IO.wait (← Daemon.Writers.probe "/bin/sh" #["-c", "exit 0"]) with
    | .ok (.error why) => why == Daemon.Writers.unprobed
    | _ => false
  line s!"waits {" ".intercalate (waits.map toString)}"
  line s!"told {told - began}"
  line s!"held {held} unprobed {refused}"
  line "restore"
  unless (← stdin.getLine).trimAscii.toString == "restored" do
    return 1
  let ran ← Daemon.Writers.restart told
  Daemon.Writers.hear
  let threaded ← IO.wait (← Daemon.Writers.call .refresh tid)
  let threadedRang ← rings (Int32.ofNat hangMs)
  let stopped ← Daemon.Writers.stop
  line s!"calls {madeBy first} {madeBy late} {madeBy threaded}"
  line s!"rang {firstRang} {threadedRang}"
  line s!"ran {ran.isNone} stopped {stopped}"
  return 0

/-- A daemon's writers that cannot start leave its loop to make their calls itself, and it tries
again to start them as the session's process says (`Process.restartAfter`, `loop_off_disk`):
`Failures.napMs` after the start, then twice the wait before, up to `Failures.napCapMs`. Its log
tells the start's failure at once, and what the daemon does without each thread
(`Writers.without`), then a try at most each `failedLogMs`, with how many failed since the line
before (`Failures.tells`), and once the limit is back the next try starts them, which the log says,
and they make the calls handed to them. Two calls its loop never makes itself, which nothing
bounds: a line of its log waits for the log's thread, which writes it once it starts, and an
upgrade's probe is refused. A child of the suite's own (`restartProbe`) runs a daemon's writers,
under a limit that `prlimit` sets and gives back. -/
private def threadRestart (e : Env) : IO Unit := do
  let what :=
    "a daemon's writers that cannot start leave the loop their calls, and it tries again to start \
      them as the process says, its log telling the tries, until they start"
  unless ← System.FilePath.pathExists prlimitPath do
    expectMeasured false true what
    return
  let probe ←
    launch <|
        spawnGuarded
          { cmd := (← IO.appPath).toString, args := #["--restart-probe"], cwd := some e.home,
            env := e.procEnv, stdin := .piped, stdout := .piped, stderr := .piped }
  let (input, child) ← probe.takeStdin
  let said ← IO.mkRef (#[] : Array String)
  let reader ←
    IO.asTask
        (do
          repeat
            let next ← child.stdout.getLine
            if next.isEmpty then
              break
            said.modify (·.push (next.dropSuffix "\n").copy))
        Task.Priority.dedicated
  let log ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let says (word : String) : IO Bool := return (← said.get).contains word
  let tell (word : String) : IO Unit := do
    input.putStrLn word
    input.flush
  try
    let ready ← await "the restart probe to be ready" (says "ready")
    let limits ←
      if ready then
        lowerNproc child.pid
      else
        pure none
    tell "limited"
    let asked ← await "the restart probe to ask for its limit back" (says "restore")
    let restored ←
      match limits with
      | some (soft, hard) =>
        setNproc child.pid soft hard
      | none =>
        pure false
    tell "restored"
    let rc ← waitOrKill child hangMs
    discard <| IO.wait reader
    let lines := (← said.get).toList
    let logged := (((← IO.wait log).toOption.getD "").splitOn "\n").filter (!·.isEmpty)
    let P := Linger.Session.process
    let waits :=
      ((List.range restartTries).foldl
          (fun (ws, w) _ => (ws ++ [P.restartAfter (some w)], P.restartAfter (some w)))
          ([], P.restartAfter none)).1
    let told := P.failedLogMs + P.restartAfter (some (waits.getLast?.getD 0))
    let writers := P.writers.length
    let refused := "no thread can start now"
    -- what the log says of each writer's thread, and how many writers' lines end alike
    let missing (w : Linger.Session.Loop.Writer) : String :=
      s!"{refused}, so {Daemon.Writers.without w}"
    let alike (w : Linger.Session.Loop.Writer) : Nat :=
      (P.writers.filter fun v => Daemon.Writers.without v == Daemon.Writers.without w).length
    let started := P.writers.all fun w => (logged.filter (·.endsWith (missing w))).length == alike w
    let more := s!" ({restartTries + 1} failed since the line before)"
    let toldLines :=
      P.writers.all fun w => (logged.filter (·.endsWith (missing w ++ more))).length == alike w
    let ran := logged.filter (·.endsWith s!" thread runs after {restartTries + 2} failed starts")
    -- the line that waited for the log's thread, which wrote it before the lines of its start
    let waited := logged.idxOf heldLine
    let first := (logged.findIdx? (has · " thread runs after ")).getD logged.length
    expect
        (limits.isSome && asked && restored && rc == some 0 && lines.contains "began true" &&
          lines.contains s!"waits {" ".intercalate (waits.map toString)}" &&
          lines.contains s!"told {told}" &&
          lines.contains "calls caller caller writer" &&
          lines.contains "rang true true" &&
          lines.contains "ran true stopped true" &&
          lines.contains "held true unprobed true" &&
          started &&
          toldLines &&
          ran.length == writers &&
          (logged.filter (has · refused)).length == 2 * writers &&
          (logged.filter (· == heldLine)).length == 1 &&
          waited < first)
        s!"{what} (rc {rc}, said {lines}, logged {logged})"
  finally
    reapOrKill child 1000

/-! ## A log and a names directory that would hold up the loop

A daemon's log is its standard error, which may take no more: a FIFO in the log's place whose
reader reads nothing, as a log a stopped process reads. And a read of the names directory, for a
line of the log that says a session's name, may wait on an entry: a FIFO with a name's name that
no writer opens. Each check below holds one of them up, asserts that it did, and then that the
daemon's loop goes on answering (`loop_off_disk`): the log takes the daemon's lines off its loop,
its read of the names among them, and a line waits for the log, which tells it once it can
(`log_lines_told`). Each runs in a directory of its own, beside the rest (`together`). -/

/-- Fill this process's standard output, made nonblocking first, until a write finds that it takes
no more: 4 KiB at a time and then a byte at a time, so that not a byte more fits, as a pipe whose
reader reads nothing fills. It writes how many bytes it wrote on standard error, and answers 0
once a write found the output full, and 1 for a reader that is gone or a write that wrote
nothing. -/
def fillStdout : IO UInt32 := do
  Os.Shell.setNonblock Os.Shell.stdoutFd
  let stderr ← IO.getStderr
  let mut wrote := 0
  for size in [4096, 1] do
    let chunk := ByteArray.mk (Array.replicate size 0x2E)
    repeat
      match ← Os.Shell.write Os.Shell.stdoutFd chunk 0 with
      | .wrote 0 =>
        stderr.putStrLn s!"{wrote}"
        return 1
      | .wrote n =>
        wrote := wrote + n
      | .full =>
        break
      | .gone =>
        stderr.putStrLn s!"{wrote}"
        return 1
  stderr.putStrLn s!"{wrote}"
  return 0

/-- Fill the FIFO `fifo`, which a reader holds open and reads nothing of, until it takes no more,
as `fillStdout` fills its standard output, through a shell that opens the FIFO for it: how many
bytes it took, `none` when the filler did not find it full within the hang guard. -/
private def fillFifo (fifo : String) : IO (Option Nat) := do
  let app ← IO.appPath
  let filler ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args := #["-c", "exec \"$0\" --fill-stdout > \"$1\"", app.toString, fifo],
            stdin := .null, stdout := .null, stderr := .piped }
  let said ← IO.asTask filler.stderr.readToEnd Task.Priority.dedicated
  let code ← awaitProcess filler s!"a filler to fill the FIFO {fifo}"
  let wrote := (← IO.wait said).toOption.bind (·.trimAscii.toString.toNat?)
  return if code == some 0 then wrote else none

/-- Hold the FIFO `fifo` open, for reading and writing, and read nothing of it, as a reader that
does not read holds a log, until the holder is killed: a shell that opens it, says so by making
the file `ready`, and becomes a `sleep` that keeps it open. -/
private def holdFifo (fifo ready : String) : IO (IO.Process.Child ⟨.null, .null, .null⟩) :=
  launch <|
    IO.Process.spawn
      { cmd := "/bin/sh",
        args := #["-c", "exec 3<>\"$1\"; : > \"$2\"; exec sleep 3600", "sh", fifo, ready],
        stdin := .null, stdout := .null, stderr := .null }

/-- A reader of the FIFO `fifo` that copies all it reads into the file `sink`, until every writer
has closed it. -/
private def drainFifo (fifo sink : String) : IO (IO.Process.Child ⟨.null, .null, .null⟩) :=
  launch <|
    IO.Process.spawn
      { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > \"$2\"", "sh", fifo, sink],
        stdin := .null, stdout := .null, stderr := .null }

/-- How long, in ms, the daemon behind the socket at `path` took to answer one `info`, asked over a
connection of its own, as `info` asks it, with no read of the names directory: `none` when it did
not answer within the one-shot reply budget (`Linger.Session.process.replyMs`), or no daemon took
the connection. -/
private def infoWithin (path : String) : IO (Option Nat) := do
  let .ok fd ← Os.Shell.unixConnect path | return none
  try
    let began ← Os.Shell.monotonicMs
    Os.Shell.writeAll fd (ByteArray.mk (Linger.Session.Wire.encode .info).toArray)
    match ← (repliesUntil fd 1 (began + Linger.Session.process.replyMs)).toBaseIO with
    | .ok msgs =>
      if msgs.any (· matches .infoReply _) then
        return some ((← Os.Shell.monotonicMs) - began)
      return none
    | .error _ =>
      return none
  finally
    Os.Shell.close fd

/-- A daemon whose log takes no more, a FIFO in its place whose reader reads nothing, filled until
it takes not a byte more (`fillFifo`), holds up no answer and no output (`loop_off_disk`): each of
eight upgrades to binaries named by relative paths is refused within `replyMs`, as the loop refuses
one before any look at the disk (`notAbsolute`), the lines that say so waiting for the log, which
still takes no byte after them; an `info` meanwhile is answered within `replyMs`; and the program's
output reaches a capture. A kill then ends the session and frees its name, while the daemon's
process waits for its log, past the time after which a write is called late (`last_write_decides`,
`Session.Disk.lateMs`), so that no line is lost with it: once the FIFO is read, the log tells each
refusal (`log_lines_told`), and the process ends. -/
private def stalledLog (e : Env) : IO Unit := do
  let name := "stalled-log"
  let fifo := s!"{e.dir}/logs/{name}.log"
  let ready := s!"{e.dir}/{name}.held"
  let sink := s!"{e.dir}/{name}.read"
  let sock := s!"{e.dir}/{name}.sock"
  let what :=
    "a daemon whose log takes no more answers within replyMs, relays its program's output and \
      frees its name once killed, and its process ends once its log, read, tells all it refused"
  let paths := (List.range 8).map (s!"relative-{·}")
  let whys := paths.map Linger.Session.Shell.Daemon.notAbsolute
  makeClosed s!"{e.dir}/logs"
  let made ← plantFifo fifo
  let holder ← holdFifo fifo ready
  let drainer ← IO.mkRef (none : Option (IO.Process.Child ⟨.null, .null, .null⟩))
  -- the daemon's lines go on into this reader, and a daemon whose loop waits on its log goes on
  let drain : IO Unit := do
    if (← drainer.get).isNone then
      drainer.set (some (← drainFifo fifo sink))
  try
    let held ← await s!"a reader to hold the FIFO {fifo}" (System.FilePath.pathExists ready)
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh"]
    let filled ← fillFifo fifo
    let refused ←
      paths.mapM (Linger.Session.Suites.Upgrade.askUpgrade sock · Linger.Session.process.replyMs)
    let full ← fillFifo fifo
    let answered ← infoWithin sock
    let sent ← e.cliTimeout #["send", name, "printf 'LOG-%s\\n' 'FULL'\n"]
    let shown ← e.awaitCapture name "LOG-FULL"
    let some daemon ← e.daemon name |
      do
        expect false s!"{what} (no daemon of {name} answered)"
        return
    try
      let killed ← e.cliTimeout #["kill", name]
      let freed ←
        await s!"the daemon of {name} to let its name go"
            (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)
      let left ← waitFor (Linger.Session.Disk.lateMs + 1000) (gone daemon)
      drain
      let told ←
        await s!"the log of {name} to tell each refusal" do
            let log := (← (IO.FS.readFile sink).toBaseIO).toOption.getD ""
            return whys.all fun why => has log s!"did not upgrade: {why}"
      let ended ← await s!"the daemon of {name} to end once its log is read" (gone daemon)
      expect
          (made && held && startRc == 0 && filled.any (0 < ·) && refused == whys.map some &&
            full == some 0 &&
            answered.isSome &&
            sent.any (·.1 == 0) &&
            shown &&
            killed.any (·.1 == Linger.Os.Answer.code .done) &&
            freed &&
            !left &&
            told &&
            ended)
          s!"{what} (filled {filled} bytes, refused={refused == whys.map some}, then took {full} \
            bytes, info in {answered} ms, send {sent.map (·.1)}, shown={shown}, kill \
            {killed.map (·.1)}, freed={freed}, ended with its log unread={left}, told={told}, \
            ended={ended})"
    finally
      daemon.close
  finally
    drain
    e.killAll #[name]
    reapOrKill holder 0
    if let some reader← drainer.get then
      reapOrKill reader 2000

/-- Let a read that waits in its open of the FIFO `fifo` for a writer go on: move the FIFO aside,
to `held`, where no later read opens it, and open it for writing, which then closes, so that the
read reads nothing; then remove it. Whether a writer opened it within the hang guard. -/
private def releaseRead (fifo held : String) : IO Bool := do
  match ← (IO.FS.rename fifo held).toBaseIO with
  | .error _ =>
    return false
  | .ok () =>
    try
      let writer ←
        launch <|
            IO.Process.spawn
              { cmd := "/bin/sh", args := #["-c", ": > \"$1\"", "sh", held], stdin := .null,
                stdout := .null, stderr := .null }
      return (← awaitProcess writer s!"a writer to open the FIFO {held}") == some 0
    finally
      discard <| (IO.FS.removeFile held).toBaseIO

/-- A daemon that says a session's name in its log while a read of the names directory waits on an
entry, a FIFO with a name's name that no writer opens, holds up no answer (`loop_off_disk`): with
a thread of the daemon asleep in its open of the FIFO (`waitsInOpen`), an upgrade to a binary named
by a relative path is refused within `replyMs`, as the loop refuses one before any look at the
disk (`notAbsolute`), and an `info` meanwhile is answered within `replyMs`. Once a writer opens
the FIFO, set aside, which then holds nothing, the log tells the refusal (`log_lines_told`). Every
command reads the names directory, so while the FIFO is there the check asks the daemon over its
socket alone. Only `/proc` shows the open: where there is none, the check says SKIP. -/
private def stalledNames (e : Env) : IO Unit := do
  let name := "stalled-names"
  let entry := s!"{e.dir}/names/stalled-entry"
  let held := s!"{e.dir}/stalled-entry.held"
  let sock := s!"{e.dir}/{name}.sock"
  let what :=
    "a daemon that says a session's name while a read of the names directory waits answers \
      within replyMs, and its log tells what it refused once the read goes on"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh"]
  let some daemon ← e.daemon name |
    do
      expect false s!"{what} (no daemon of {name} answered)"
      e.killAll #[name]
  try
    let made ← plantFifo entry
    let refused ←
      Linger.Session.Suites.Upgrade.askUpgrade sock "relative" Linger.Session.process.replyMs
    let waits ←
      match ← waitsInOpen daemon.pid with
      | none =>
        pure none
      | some _ =>
        some <$>
            await s!"a thread of the daemon of {name} to wait in its open of {entry}"
              (return (← waitsInOpen daemon.pid) == some true)
    let answered ← infoWithin sock
    let released ← releaseRead entry held
    let why := Linger.Session.Shell.Daemon.notAbsolute "relative"
    let told ←
      await s!"the log of {name} to tell the refusal"
          (return has (← e.log name) s!"did not upgrade: {why}")
    expectMeasured waits.isSome
        (startRc == 0 && made && waits != some false && refused == some why && answered.isSome &&
          released &&
          told)
        s!"{what} (refused {refused}, waits in its open={waits}, info in {answered} ms, \
          released={released}, told={told})"
  finally
    -- a read that still waits on the FIFO goes on, so that the daemon can end
    if ← System.FilePath.pathExists entry then
      discard <| releaseRead entry held
    daemon.close
    e.killAll #[name]

/-- The robust suite: runtime boundaries under adverse timing. Concurrent starts of one name,
and a resume while another process holds the name's locks, exercise the operating system's
lock contract. The checks that wait out a stopped daemon, a held name, a daemon's descriptor
pressure, a write the disk holds up past a fence, a host at its limit of processes, a session's
cadence of saves, or a log or a names directory that would hold up the loop run beside the rest
(`together`), each in a directory of its own (`Env.apart`, and the pressure daemon's own), since a
listing looks at every session of its directory. -/
def run : IO UInt32 :=
  Env.suite "robust" fun e => do
    together
        [busyChecks (← e.apart "busy"), frozenChecks (← e.apart "frozen"),
          heldClaim (← e.apart "claim"), heldReads (← e.apart "held"),
          lateRecord (← e.apart "late-record"), lateFinal (← e.apart "late-final"),
          toldBehindSave (← e.apart "told-behind"), sleepsBehindWrite (← e.apart "sleeps-behind"),
          lateCheckpoint (← e.apart "late-ckpt"), lateSaveTold (← e.apart "late-save"),
          cadenceTold (← e.apart "cadence"), headListed (← e.apart "head"),
          lateTwice (← e.apart "late-twice"), lateVisit (← e.apart "late-visit"),
          lateResume (← e.apart "late-resume"), lateSend (← e.apart "late-send"),
          lateClaim (← e.apart "late-claim"), lateSuccessor (← e.apart "late-successor"),
          lostKill (← e.apart "lost-kill"), stalledKill (← e.apart "stalled-kill"),
          leftKill (← e.apart "left-kill"), partedKill (← e.apart "parted-kill"),
          outlivedKill (← e.apart "outlived-kill"), signalledKill (← e.apart "signalled-kill"),
          unheldStart (← e.apart "unheld-start"), lateBegin (← e.apart "late-begin"),
          lateResumeBegin (← e.apart "late-begin-resume"), stoppedClaim (← e.apart "stopped-claim"),
          fullQueue (← e.apart "full"), quietWait (← e.apart "quiet-wait"),
          lateRename (← e.apart "late-rename"), busyHolder (← e.apart "holder"),
          failedRounds (← e.apart "failed-rounds"), threadlessCommand (← e.apart "threadless"),
          threadRestart (← e.apart "restart"), stalledLog (← e.apart "stalled-log"),
          stalledNames (← e.apart "stalled-names"), admissionPressure e, mainChecks e]

/-- The robust suite's checks of a log and a names directory that would hold up the daemon's loop
(`stalledLog`, `stalledNames`) alone, as `suites robust stalls` runs them. -/
def runStalls : IO UInt32 :=
  Env.suite "robust-stalls" fun e => do
    together [stalledLog (← e.apart "stalled-log"), stalledNames (← e.apart "stalled-names")]

end Linger.Session.Suites.Robust
