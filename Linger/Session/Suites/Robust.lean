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
public import Linger.Session.CoreCode.Machine -- shake: keep
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Client
import Linger.Session.Suites.Quiet
import Linger.Session.Suites.Upgrade
public import Linger.Session.CoreSpec
import Linger.Session.Suites.Worker

public section

namespace Linger.Session.Suites.Robust

open Linger.Session.Shell
open Verify.Harness
open Linger.Display.Status (Status)
open Linger.Display.Listing (terminalListing rowFields rowStatus statusFields)
open Linger.Session (maxClients)
open Linger.Session.Shell.Daemon (outbufCap ptyInCap claimWaitLine)

def psTable : IO (List (Nat × Nat × String)) := do
  let out ← IO.Process.output { cmd := "ps", args := #["-e", "-ww", "-o", "pid,ppid,args"] }
  return (out.stdout.splitOn "\n").filterMap fun l =>
      match (l.split Char.isWhitespace).toStringList.filter (· != "") with
      | p :: pp :: _ =>
        match p.toNat?, pp.toNat? with
        | some pid, some ppid => some (pid, ppid, l)
        | _, _ => none
      | _ => none

def fullMarker : String := "pty input buffer full ("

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

def countFull (log : String) : Nat := (log.splitOn fullMarker).length - 1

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
    let deadline := (← Os.Shell.monotonicMs) + 2 * hangMs
    try
      while (← Os.Shell.monotonicMs) < deadline do
        Os.Shell.writeAll fd frame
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

private def infoOn (fd : UInt32) (deadline : Nat) : IO (List (String × String)) := do
  let waiting ← Linger.Session.Shell.Client.Waiting.quietly (some deadline)
  match ← Linger.Session.Shell.Inventory.askInfo fd waiting with
  | .ok fields =>
    return fields
  | .error (_, why) =>
    throw (IO.userError why)

def heldFiles (pid : UInt32) : IO (Nat × List (String × String)) := do
  let mut count := 0
  let mut files := []
  for fd in ← System.FilePath.readDir s!"/proc/{pid}/fd" do
    let some held := (← fd.path.metadata.toBaseIO).toOption | continue
    count := count + 1
    if held.type != .other then
      let path := (← (IO.FS.realPath fd.path).toBaseIO).toOption.map (·.toString)
      files := (fd.fileName, path.getD "") :: files
  return (count, files)

def admissionPressure (e : Env) : IO Unit := do
  let pressure : Env := { e with dir := s!"{e.dir}/admission" }
  makeClosed pressure.dir
  let socketPath := s!"{pressure.dir}/pressure.sock"
  let logPath := s!"{pressure.dir}/daemon.log"
  let marker := s!"{pressure.dir}/alive"
  let limit := 24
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
    let answered : IO Nat := do
      let _ ← infoOn control ((← Os.Shell.monotonicMs) + hangMs)
      Os.Shell.monotonicMs
    let initial ← infoOn control ((← Os.Shell.monotonicMs) + hangMs)
    let some pidText :=
      initial.find? (·.1 == "pid") |>.map
        (·.2) | throw (IO.userError "descriptor-pressure daemon did not report its child")
    let some pid := pidText.toNat? | throw (IO.userError "invalid child pid")
    child.set (some pid.toUInt32)
    let serving := (← workerOf server.pid).getD server.pid
    let measured ← System.FilePath.pathExists "/proc/self/fd"
    let stateDir := (← IO.FS.realPath pressure.dir).toString
    let writing (path : String) : Bool := path.isEmpty || path == stateDir || path.endsWith ".tmp"
    let before ← IO.mkRef ([] : List (String × String))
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
    let retried (since : Nat) : IO Nat := do
      let now ← Os.Shell.monotonicMs
      if now < since + Linger.Session.Shell.Daemon.acceptRetryMs then
        IO.sleep (UInt32.ofNat (since + Linger.Session.Shell.Daemon.acceptRetryMs - now))
      let _ ← answered
      answered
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

def hostileBudgetKb : Nat := 450000

structure Hostile where
  written : Bool
  answered : Bool
  writeMs : Nat
  infoMs : Nat
  peak : Option Nat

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
    let peak ←
      if answered then
        e.daemonPeakKb name
      else
        pure none
    return { written, answered, writeMs, infoMs, peak }
  finally
    e.killAll #[name]

private def hostileInput (e : Env) : IO Unit := do
  let h ← hostileRun e
  expect (h.written && h.answered)
      "hostile counts and a history flood at 1000x1000 leave the daemon writing and answering"
  expectMeasured h.peak.isSome (h.answered && h.peak.all (· ≤ hostileBudgetKb))
      s!"after hostile input at 1000x1000 the daemon's peak resident set stays within {hostileBudgetKb} KiB ({h.peak} KiB)"

def floodBudgetKb : Nat := 200000

structure Flood where
  shown : Bool
  floodMs : Nat
  peak : Option Nat

def floodBytes : Nat := 200000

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
    let peak ←
      if shown then
        e.daemonPeakKb name
      else
        pure none
    return { shown, floodMs, peak }
  finally
    e.killAll #[name]

private def outputFlood (e : Env) : IO Unit := do
  let f ← floodRun e
  expect f.shown
      "a session whose program floods bare newlines, then y lines, shows what it prints after them"
  expectMeasured f.peak.isSome (f.shown && f.peak.all (· ≤ floodBudgetKb))
      s!"after {2 * floodBytes} bytes of output, each row pushed into a full history, the daemon's peak resident set stays within {floodBudgetKb} KiB ({f.peak} KiB, {f.floodMs} ms)"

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

private def retiredWords (e : Env) : IO Unit := do
  let name := "retired"
  try
    e.typeIn name #["echo RETIRED-$((40+2))"]
    let up ← e.awaitCapture name "RETIRED-42"
    let fd ← connectedOr "the retired words" (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
    try
      Linger.Session.Shell.Client.sendMsg fd (.attach .writable 80 24)
      let attached ← e.awaitClients name 1
      let stream ← IO.mkRef ByteArray.empty
      let refusals : IO Nat := do
        let msgs := (({} : Linger.Session.Wire.Decoder).feed (← stream.get).toList).2
        return (msgs.filter (· == .err "unknown message".toUTF8.toList)).length
      let line (tag : UInt8) : String := s!"echo retired-{tag}-$((6*7))"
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
      let (sendRc, _, _) ← e.cli #["send", name, "echo after-$((1+1))\n"]
      let ran ← e.awaitCapture name "after-2"
      let history ← e.out #["capture", "--history", name]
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

def failedDiagnostics : IO Unit := do
  let rt ← Worker.still (Linger.Session.State.boot (Terminal.Vt.Vt.init 80 24) [] [])
  let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { rt with
      saveCkpt := fun _ _ => throw (IO.userError "injected checkpoint save failure"),
      dropCkpt := throw (IO.userError "injected checkpoint delete failure") }
  let cases : List (String × IO Bool) :=
    [("checkpoint save", do
        let (started, now) ← Linger.Session.Shell.Daemon.runEffect rt .checkpoint
        let (_, later) ← Linger.Session.Shell.Daemon.collectSave started true
        pure
            (now.isEmpty &&
              match later with
              | [.checkpointFailed] => true
              | _ => false)),
      ("checkpoint delete", do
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

def slowSave (e : Env) : IO Unit := do
  let name := "slow-save"
  let fifo := s!"{e.dir}/{name}.ckpt.tmp"
  let sink := s!"{e.dir}/{name}.read"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
    let made ← plantFifo fifo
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
    let writes := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
    let read ← readFifo fifo sink
    let saved ←
      match ← (IO.FS.readBinFile sink).toBaseIO with
      | .ok bytes =>
        pure (Linger.Session.Checkpoint.loadBytes bytes).isSome
      | .error _ =>
        pure false
    expect
        (startRc == 0 && made && detached && left && up && answered && writes && read == some 0 &&
          saved)
        s!"a daemon whose save is stuck on the disk still answers ({answerMs} ms, \
          writes={writes}, read={read}, saved={saved})"
  finally
    freeFifo fifo
    e.killAll #[name]

def longHistory (_ : Unit) : Terminal.Vt.Vt :=
  let rows := (List.range 4000).map fun i => s!"row {i} {String.ofList (List.replicate 60 'x')}"
  (Terminal.Vt.Vt.init 80 24).feedBytes (String.intercalate "\r\n" rows).toUTF8

def saveSession (e : Env) (name : String) (vt : Terminal.Vt.Vt) : IO Unit :=
  IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt"
    (Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [], none⟩)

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
        whileHeld (e.awaitLog name (claimWaitLine name))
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

def heldReads (e : Env) : IO Unit := do
  let crash := "held-crash"
  let viewed := [("held-view", #["--read-only"]), ("held-attach", #[])]
  let saved := "held-saved"
  let seen := "held-seen"
  let missing := "held-missing"
  let finish (name : String) : IO Bool := do
    e.typeIn name #["echo held-$((6*7)); exec sh -c 'exit 5'"]
    let ended ← await s!"{name} to be listed as ended" (return (← e.state name) == .exitedBad)
    let freed ←
      await s!"the daemon of {name} to let its name go"
          (return (← heldLocks (System.FilePath.mk e.dir)).isEmpty)
    return ended && freed
  try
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
    saveSession e saved (longHistory ())
    let (hold, release) ← nameHold e.dir saved
    let killed ← whileHeld hold release stopMs (e.cli #["kill", saved])
    let (killRc, _, killErr) := killed.result
    expect
        (killed.taken && killed.released && killed.outlasted && killRc == 0 &&
          !(← System.FilePath.pathExists s!"{e.dir}/{saved}.ckpt"))
        s!"kill of a saved session another process holds waits for the name and discards it \
          ({killed.taken} {killed.released} {killed.outlasted} {killRc}: {killErr.trimAscii})"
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

private def waitsLine (name : String) : String :=
  Linger.App.cli.render { text := Linger.App.client.waitingSays name false }

private def pastSilenceMs : Nat := Linger.Session.process.replyMs + 1000

private def frozenChecks (e : Env) : IO Unit := do
  let name := "frozen"
  let renamed := "thawed"
  let done := Linger.Os.Answer.code .done
  e.typeIn name #["echo ready-$((1+1))"]
  let ready ← e.awaitCapture name "ready-2"
  let pid ← e.info name "pid"
  let some served ←
    e.served name | throw (IO.userError s!"no daemon answered for {name}: nothing to stop")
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

private def quietWait (e : Env) : IO Unit := do
  let name := "quiet-wait"
  let go := s!"{e.home}/{name}.go"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", s!"{untilExists e.home go}; exit 3"]
  let wait ← e.beside #["wait", name]
  let spoke ← waitFor 2500 (return !(← wait.said.get).isEmpty)
  let waits := !(← wait.ended)
  IO.FS.writeFile go ""
  let (code, said) ← wait.finish s!"the wait of {name} to end"
  expect (startRc == 0 && !spoke && waits && code == some 3 && said.isEmpty)
      s!"a wait whose session runs on says nothing, and answers how its program ended \
        (start {startRc}, spoke={spoke}, waited={waits}, {code} {said.quote})"
  e.killAll #[name]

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
      let mut knocked := 0
      repeat
        let line ← Os.Shell.accept keyboard
        if line < 0 then
          break
        Os.Shell.close line.toUInt64.toUInt32
        knocked := knocked + 1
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

private def busyChecks (e : Env) : IO Unit := do
  e.typeIn "busy" #["echo hi"]
  let some held ←
    e.daemon "busy" | throw (IO.userError "no daemon answered for 'busy' — nothing to SIGSTOP")
  discard <| held.signal Os.Shell.sigstop
  let out ← e.out #["ls"]
  let porc ← e.out #["ls", "--porcelain"]
  let socks ← e.dirNames ".sock"
  discard <| held.signal Os.Shell.sigcont
  held.close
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

private def mainChecks (e : Env) : IO Unit := do
  let claim := s!"claim-{← Os.Shell.getpid}"
  e.typeIn claim #["echo one"]
  unless
    (←
      await s!"{e.dir}/{claim}.ckpt to exist"
          (System.FilePath.pathExists s!"{e.dir}/{claim}.ckpt")) do
    throw (IO.userError s!"daemon for '{claim}' saved no checkpoint")
  unless (← e.crashDaemon claim) do
    throw (IO.userError s!"daemon for '{claim}' did not crash")
  let stale ← e.dirNames ".sock"
  expect (stale == [s!"{claim}.sock"]) s!"stale socket present for the race ({stale})"
  let cfg : IO.Process.SpawnArgs :=
    { cmd := e.bin, args := #["resume", claim], env := e.procEnv, stdin := .null, stdout := .null,
      stderr := .null }
  let kids ← (List.range 8).mapM fun _ => launch <| spawnGuarded cfg
  for k in kids do
    let _ ← k.wait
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
  let locks ← e.dirNames ".lock"
  let held := !(← lockFree s!"{e.dir}/{claim}.lock")
  expect (locks.contains s!"{claim}.lock" && held) s!"ownership lock file present ({locks})"
  e.killAll #[claim]
  let _ ←
    await s!"{e.dir}/{claim}.sock to go"
        (return !(← System.FilePath.pathExists s!"{e.dir}/{claim}.sock"))
  let (rerun, _, _) ← e.typeInStatus #[] claim #["echo three"]
  expect
      (rerun == 0 && (← await "one daemon to own the re-claimed name" (return (← census).1 == 1)))
      "name is re-claimable after the owner exits (no stale lock)"
  e.killAll #[claim]
  e.typeIn "stall"
      #["stty raw -echo; echo STALL-$((40+2));",
        "yes \"$(printf '\\033Z')\" | tr -d '\\n' | head -c 2000000; exec sleep 600"]
  let _ ←
    await "capture of stall to show STALL-42"
        (return has (← e.out #["capture", "stall"]) "STALL-42")
  let sp ← e.daemonPid "stall"
  if sp.isSome then
    let _ ←
      await "the stalled daemon to report its full input buffer"
          (return (parseFull (← e.log "stall")).isSome)
    let log ← e.log "stall"
    let m := parseFull log
    expect m.isSome "daemon reports the full input buffer"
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
  let heldName := "lock-held"
  let heldSocket := s!"{e.dir}/{heldName}.sock"
  let heldLock ← holdLock 0o600 s!"{e.dir}/{heldName}.lock"
  if heldLock < 0 then
    throw (IO.userError "could not acquire lock-held test lock")
  IO.FS.writeFile heldSocket "not-a-socket"
  let (heldRc, heldOut, heldErr) ← e.cli #["ls"]
  let heldSocks ← e.dirNames ".sock"
  expect (heldRc == 0 && heldSocks.contains s!"{heldName}.sock" && has heldOut heldName)
      s!"list preserves a failed-connect owned socket (rc={heldRc}, sockets={heldSocks}, out='{heldOut}', err='{heldErr}')"
  closeEverywhere heldLock.toUInt64.toUInt32
  try
    IO.FS.removeFile heldSocket
  catch _ =>
    pure ()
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
  let acceptPath := s!"{e.dir}/accept-bound.sock"
  let lfd ← Os.Shell.unixListen acceptPath
  Os.Shell.setNonblock lfd
  let peers ← IO.mkRef ([] : List UInt32)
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
  let free := "free-claim"
  try
    let (code, _, _) ← e.typeInStatus #[] free #["true"]
    let log ← e.log free
    let shown := log.trimAscii.toString.replace "\n" "; "
    expect (code == 0 && !has log (claimWaitLine free))
        s!"a daemon that finds its locks free logs no wait (exit {code}, log '{shown}')"
  finally
    e.killAll #[free]
  unreadCapture e
  nonblockingReader e
  hostileInput e
  outputFlood e
  pipelined e
  retiredWords e
  failedDiagnostics
  slowSave e

private def regular (path : String) : IO Bool := do
  match ← (System.FilePath.mk path).symlinkMetadata.toBaseIO with
  | .ok stat =>
    return stat.type == .file
  | .error _ =>
    return false

private def recordAt (path : String) : IO (Option Linger.Session.Record) := do
  unless ← regular path do
    return none
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes =>
    return Linger.Session.Record.decode bytes.toList
  | .error _ =>
    return none

private def recordEnded (path : String) (status : Nat) : IO Bool := do
  match ← recordAt path with
  | some (.ended outcome) =>
    return outcome.status.toNat == status
  | _ =>
    return false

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

private def gone (daemon : Os.Shell.Pin) : IO Bool := do
  return !(← daemon.alive) || (← hasEnded daemon.pid)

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

private def startHeld (e : Env) (name script : String) : IO Bool := do
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
  let saved ← e.awaitFirstSave name
  return startRc == 0 && saved && (← plantFifo s!"{e.dir}/{name}.end.tmp")

private def stallRecord (e : Env) (name rest : String) : IO Bool := do
  let made ← startHeld e name s!"read x; printf '\\007'; {rest}"
  let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
  let asked ←
    await s!"the daemon of {name} to say that it saw the bell"
        (return (← e.info name "asks") == some "true")
  let waits := (← e.withDaemon name fun daemon => awaitOpen daemon.pid).getD false
  return made && sendRc == 0 && asked && waits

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
        let failed ← e.awaitLog name "saving the final screen failed"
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

private def quietSecond (what : String) (pids : List UInt32) (ended : IO Bool := pure false) :
    IO (Option Nat) := do
  let woke ← IO.mkRef (none : Option Nat)
  discard <|
      await what do
        if ← ended then
          return true
        match ← (Quiet.wakeupsOver pids 1000).toBaseIO with
        | .ok counted =>
          woke.set counted
          return counted.all (· ≤ 3)
        | .error _ =>
          return false
  woke.get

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
      let woke ← quietSecond s!"a second in which the daemon of {name} sleeps" pids
      let read ← readFifo fifo s!"{e.dir}/{name}.read"
      let followed ←
        await s!"the record of {name} to tell the progress" do
            return (← recordAt record) matches some (.running (some { progress := some _, .. }))
      let again ← await s!"the daemon of {name} to sleep again" (Quiet.asleep pids)
      expectMeasured woke.isSome
          (stalled && sendRc == 0 && shown && pids.length == 2 && woke.all (· ≤ 3) &&
            read == some 0 &&
            followed &&
            again)
          s!"{what} (stalled={stalled}, shown={shown}, woke {woke} times in 1 s, read={read}, \
          followed={followed}, again={again})"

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
        let failed ← e.awaitLog name "checkpoint save failed"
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

private def lateSaveTold (e : Env) : IO Unit := do
  let name := "late-save"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what := "a save the disk holds up past its deadline is told late until it lands"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "read x; printf '\\007'; read y"]
  let first ← e.awaitFirstSave name
  let before := ((← e.info name "lastsave").bind (·.toNat?)).getD 0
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
      let slept ←
        await s!"a second in which the daemon of {name} sleeps" do
            return (← Quiet.wakeupsOver pids 1000).all (· == 0)
      let count ← Quiet.wakeups pids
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

private def cadenceTold (e : Env) : IO Unit := do
  let name := "cadence"
  let tmp := s!"{e.dir}/{name}.ckpt.tmp"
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
    let saved ← e.awaitFirstSave name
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
    expect
        (startRc == 0 && drawn && saved && made && sendRc == 0 && failed && flagged == some "true")
        s!"a save at the session's cadence that fails is told in an attached client's title \
          (savefailed={flagged}; title {(← title)})"
    let removed ←
      match ← (IO.FS.removeDir tmp).toBaseIO with
      | .ok () =>
        pure true
      | .error _ =>
        pure false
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

private def headListed (e : Env) : IO Unit := do
  let name := "head-listed"
  let path := s!"{e.dir}/{name}.ckpt"
  let aside := s!"{e.dir}/{name}.ckpt.aside"
  let head := s!"{e.dir}/{name}.head"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  discard <| e.awaitFirstSave name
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

private def cliTask (e : Env) (args : Array String) :
    IO (Task (Except IO.Error ((UInt32 × String × String) × Nat))) :=
  IO.asTask
    (do
      let answer ← e.cli args
      return (answer, ← Os.Shell.monotonicMs))
    Task.Priority.dedicated

private def endUnseen (e : Env) (name : String) : IO Bool := do
  let fd ← connectedOr s!"a client of {name}" (← Os.Shell.unixConnect s!"{e.dir}/{name}.sock")
  try
    Linger.Session.Shell.Client.sendMsg fd .info
    let answer ← awaitBy s!"the daemon of {name} to answer" (repliesUntil fd 1)
    let (sendRc, _, _) ← e.cli #["send", name, "go\n"]
    let rest ← awaitBy s!"the daemon of {name} to close its connections" (repliesUntil fd 1)
    return answer.any (·.contains .done) && sendRc == 0 && rest == some []
  finally
    Os.Shell.close fd

private def waitingAt (path : String) : IO (Option Bool) := do
  unless ← System.FilePath.pathExists "/proc/net/unix" do
    return none
  let word (text : String) := text.toUTF8.toList
  let waits (row : List UInt8) : Bool :=
    match (row.splitOn 0x20).filter (!·.isEmpty) with
    | _ :: _ :: _ :: _ :: kind :: state :: _ :: rest =>
      kind == word "0001" && state == word "02" &&
        List.intercalate [(0x20 : UInt8)] rest == word path
    | _ => false
  return some (((← IO.FS.readBinFile "/proc/net/unix").toList.splitOn 0x0A).any waits)

private def awaitWaiting (what path : String) : IO (Option Bool) := do
  let some _ ← waitingAt path | return none
  some <$> await what (return (← waitingAt path) == some true)

private def nameLocked (e : Env) (name : String) : IO Bool := do
  return !(← lockFree s!"{e.dir}/{name}.lock") && !(← lockFree s!"{e.dir}/.locks/{name}.lock")

private def lateClaim (e : Env) : IO Unit := do
  let name := "late-claim"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "a start of a name whose daemon holds it for its end record waits for it, and is told how the \
      session ended once the record is on disk"
  let made ← startHeld e name "read x; exit 3"
  holding e name fifo what fun daemon => do
      let ended ← endUnseen e name
      let start ← cliTask e #["start", name, "/bin/sh", "-c", "exec sleep 1000"]
      let waits ← e.awaitLog name (claimWaitLine name)
      let writes ← awaitOpen daemon.pid
      let read ← readFifo fifo fifo
      let ((againRc, _, againErr), _) ← IO.ofExcept (← IO.wait start)
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      let recorded ← recordEnded s!"{e.dir}/{name}.end" 3
      let kept ← System.FilePath.pathExists s!"{e.dir}/{name}.ckpt"
      expect
          (made && ended && waits && writes && read == some 0 &&
            againRc == Linger.Os.Answer.code .notDone &&
            has againErr
              s!"session '{name}' ended (status 3); attach to see it, which discards it, or kill \
              it to discard it" &&
            freed &&
            recorded &&
            kept)
          s!"{what} (waits={waits}, writes={writes}, read={read}, start {againRc} \
          {againErr.quote}, freed={freed}, recorded={recorded}, kept={kept})"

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
        let waits ← e.awaitLog name (claimWaitLine name)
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

private def lostKill (e : Env) : IO Unit := do
  let name := "lost-kill"
  let what := "a kill whose connection its daemon ends without answering ends the session"
  let (startRc, _, _) ← e.cli #["start", name, "/bin/cat"]
  let saved ← e.awaitFirstSave name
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

private def holderOf (e : Env) (worker : Os.Shell.Pin) : IO (Option Os.Shell.Pin) := do
  let some { parent, .. } ← procOf worker.pid | return none
  unless 1 < parent && parent ≤ 0x7FFFFFFF && (← worker.alive) do
    return none
  Os.Shell.pin parent.toUInt32 (e.owns parent.toUInt32)

private def stalledKill (e : Env) : IO Unit := do
  let name := "stalled-kill"
  let fifo := s!"{e.dir}/{name}.end.tmp"
  let what :=
    "a kill waits for a daemon stopped while it holds the name for its last writes, and ends the \
      session once the daemon runs again"
  let made ← startHeld e name "read x; exit 3"
  holding e name fifo what fun daemon => do
      let ended ← endUnseen e name
      let holds ← e.awaitLog name "holds its name until its last writes are over"
      let writes ← awaitOpen daemon.pid
      let reader ← IO.mkRef (none : Option (IO.Process.Child ⟨.null, .null, .null⟩))
      let resumed ← IO.mkRef 0
      let holder ← IO.mkRef (none : Option Os.Shell.Pin)
      let silence := Linger.Session.process.replyMs
      let hold ←
        whileHeld
            (do
              holder.set (← holderOf e daemon)
              let some holder ← holder.get | return false
              unless (← daemon.signal Os.Shell.sigstop) && (← holder.signal Os.Shell.sigstop) do
                return false
              await s!"the daemon of {name} to stop"
                  (return (← stopped daemon.pid) && (← stopped holder.pid)))
            (do
              let child ←
                launch <|
                    IO.Process.spawn
                      { cmd := "/bin/sh",
                        args := #["-c", "exec cat <> \"$1\" > /dev/null", "sh", fifo],
                        stdin := .null, stdout := .null, stderr := .null }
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
      let freed ← await s!"the daemon of {name} to let the name go" (gone daemon)
      if let some child← reader.get then
        reapOrKill child 0
      let (killRc, killErr, killed) := hold.result
      let told := has killErr ((Linger.App.client.killSays name .held).getD "")
      let ran ← resumed.get
      let left ←
        [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{e.dir}/{name}{ext}"
      expect
          (made && ended && holds && writes && hold.taken && hold.outlasted && hold.released &&
            told &&
            killRc == Linger.Os.Answer.code .done &&
            killed - ran ≤ silence &&
            freed &&
            left.isEmpty)
          s!"{what} (hold taken={hold.taken} outlasted={hold.outlasted} \
          released={hold.released}, kill {killRc} {killed - ran} ms after the daemon ran again \
          {killErr.quote}, writes={writes}, freed={freed}, left {left})"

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
      let woke ←
        quietSecond s!"a second in which the kill of {name} sleeps" (first.child.pid :: served.pids)
            first.ended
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
    let woke ←
      quietSecond s!"a second in which the kill of {name} sleeps" (kill.child.pid :: served.pids)
          kill.ended
    let waits := !(← kill.ended) && !(← System.FilePath.pathExists (file "work"))
    let before ← kill.said.get
    let began ← Os.Shell.monotonicMs
    IO.FS.writeFile (file "go") ""
    let (code, said) ← kill.finish s!"the kill of {name} to end"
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

private def ownedLine (name verb : String) : String :=
  s!"session '{name}' did not {verb}: session is owned by another process"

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
        let writes ← awaitOpen daemon.pid
        let read ← readFifo fifo s!"{e.dir}/{name}.read"
        let landed ←
          await s!"a save of {name} to land"
              (return
                (← e.info name "lastsave").isSome && (← e.info name "savelate") == some "false" &&
                  (← e.info name "savefailed") == some "false")
        let logged ← e.awaitLog name "checkpoint save failed"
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
    let logged ← e.awaitLog name Linger.Session.Shell.Daemon.firstWritesLine
    let ckpt := s!"{e.dir}/{name}.ckpt"
    IO.FS.writeFile ckpt "another's"
    let writes := (← e.withBegun "__start" name fun daemon => awaitOpen daemon.pid).getD false
    let read ← readFifo fifo fifo
    let ((startRc, _, startErr), _) ← IO.ofExcept (← IO.wait start)
    let runs ← await s!"the program of {name} to run" (System.FilePath.pathExists ran)
    let live := (← e.info name "pid").isSome
    let refused ← e.awaitLog name s!"a checkpoint is already at {ckpt}"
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

private def reported : Option Linger.Session.Start.Report → Option UInt32 × String
  | some (.failed status line) =>
    (some status.toUInt32, (String.fromUTF8? (ByteArray.mk line.toArray)).getD "")
  | some other => (none, (repr other).pretty)
  | none => (none, "it reported nothing")

private def owned (name : String) (said : Option Linger.Session.Start.Report) : Bool :=
  let (status, line) := reported said
  status == some (Linger.Os.Answer.code .failed) && line.startsWith (ownedLine name "start")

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

private def queueContext (e : Env) (state : String) : Array (String × Option String) :=
  #[("LINGER_DIR", none), ("XDG_RUNTIME_DIR", some s!"{e.dir}/run"),
    ("XDG_STATE_HOME", some s!"{e.dir}/{state}")]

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
            let told ←
              if lowered then
                e.awaitLog name "a round of the session's loop failed"
              else
                pure false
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
      if measured then
        discard <| e.awaitLog name "the session's loop runs again after"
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

private def restartTries : Nat := 5

private def heldLine : String := "linger: a line that waits for the log's thread"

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
    let missing (w : Linger.Session.Loop.Writer) : String :=
      s!"{refused}, so {Daemon.Writers.without w}"
    let alike (w : Linger.Session.Loop.Writer) : Nat :=
      (P.writers.filter fun v => Daemon.Writers.without v == Daemon.Writers.without w).length
    let started := P.writers.all fun w => (logged.filter (·.endsWith (missing w))).length == alike w
    let more := s!" ({restartTries + 1} failed since the line before)"
    let toldLines :=
      P.writers.all fun w => (logged.filter (·.endsWith (missing w ++ more))).length == alike w
    let ran := logged.filter (·.endsWith s!" thread runs after {restartTries + 2} failed starts")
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

private def lateLook : IO Unit := do
  let ends ← IO.Promise.new (α := Unit)
  let look (read : IO UInt32) : IO (Option UInt32) := do
    return (← Daemon.Writers.lookBy (return some (← read, [], ""))).map (·.1)
  Daemon.Writers.hang
  Daemon.Writers.start
  try
    let late ←
      look do
          IO.wait ends.result!
          return 1
    ends.resolve ()
    let next ← IO.mkRef (none : Option UInt32)
    let told ←
      await "a later look to end in time" do
          next.set (← look (return 2))
          return (← next.get).isSome
    expect (late.isNone && told && (← next.get) == some 2)
        s!"a look that took longer than its wait is told nobody, and the next tells what it sees \
          ({late}, {← next.get})"
  finally
    ends.resolve ()
    discard <| Daemon.Writers.stop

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

private def holdFifo (fifo ready : String) : IO (IO.Process.Child ⟨.null, .null, .null⟩) :=
  launch <|
    IO.Process.spawn
      { cmd := "/bin/sh",
        args := #["-c", "exec 3<>\"$1\"; : > \"$2\"; exec sleep 3600", "sh", fifo, ready],
        stdin := .null, stdout := .null, stderr := .null }

private def drainFifo (fifo sink : String) : IO (IO.Process.Child ⟨.null, .null, .null⟩) :=
  launch <|
    IO.Process.spawn
      { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > \"$2\"", "sh", fifo, sink],
        stdin := .null, stdout := .null, stderr := .null }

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
    let told ← e.awaitLog name s!"did not upgrade: {why}"
    expectMeasured waits.isSome
        (startRc == 0 && made && waits != some false && refused == some why && answered.isSome &&
          released &&
          told)
        s!"{what} (refused {refused}, waits in its open={waits}, info in {answered} ms, \
          released={released}, told={told})"
  finally
    if ← System.FilePath.pathExists entry then
      discard <| releaseRead entry held
    daemon.close
    e.killAll #[name]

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
          threadRestart (← e.apart "restart"), lateLook, stalledLog (← e.apart "stalled-log"),
          stalledNames (← e.apart "stalled-names"), admissionPressure e, mainChecks e]

def runStalls : IO UInt32 :=
  Env.suite "robust-stalls" fun e => do
    together [stalledLog (← e.apart "stalled-log"), stalledNames (← e.apart "stalled-names")]

end Linger.Session.Suites.Robust
