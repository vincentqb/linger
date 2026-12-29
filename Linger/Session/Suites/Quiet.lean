module

public import Verify.Harness
import Linger.Session.CoreCode
public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Suites.Quiet

open Verify.Harness

def processes (e : Env) (name : String) : IO (List UInt32) := do
  let some served ← e.served name | return []
  served.close
  return served.pids

def wakeups (pids : List UInt32) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/self/task" do
    return none
  if pids.isEmpty then
    return none
  let mut total := 0
  for pid in pids do
    for task in ← System.FilePath.readDir s!"/proc/{pid}/task" do
      let status ← IO.FS.readFile (task.path / "status")
      for line in status.splitOn "\n" do
        if
            line.startsWith "voluntary_ctxt_switches:" ||
              line.startsWith "nonvoluntary_ctxt_switches:" then
          total := total + ((line.splitOn ":").getLastD "").trimAscii.toString.toNat?.getD 0
  return some total

def connectionsHeld (pid : UInt32) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/net/unix" do
    return none
  let listed ← IO.Process.output { cmd := "ls", args := #["-l", s!"/proc/{pid}/fd"] }
  if listed.exitCode != 0 then
    return none
  let inodes :=
    (listed.stdout.splitOn "socket:[").drop 1 |>.map fun rest =>
      String.ofList (rest.toList.takeWhile Char.isDigit)
  let connected :=
    ((← IO.FS.readFile "/proc/net/unix").splitOn "\n").filterMap fun row =>
      match row.splitOn " " |>.filter (· != "") with
      | _ :: _ :: _ :: _ :: kind :: state :: inode :: _ :: _ =>
        if kind == "0001" && state == "03" then some inode else none
      | _ => none
  return some (inodes.filter connected.contains).length

def asleep (pids : List UInt32) : IO Bool := do
  unless ← System.FilePath.pathExists "/proc/self/task" do
    return true
  try
    let mut all := true
    for pid in pids do
      for task in ← System.FilePath.readDir s!"/proc/{pid}/task" do
        let stat ← IO.FS.readFile (task.path / "stat")
        let state := (((stat.splitOn ")").getLastD "").toList.dropWhile (· == ' ')).head?
        all := all && state == some 'S'
    return all
  catch _ =>
    return false

def wakeupsOver (pids : List UInt32) (ms : Nat) : IO (Option Nat) := do
  let some before ← wakeups pids | return none
  IO.sleep ms.toUInt32
  let some after ← wakeups pids | return none
  return some (after - before)

def wakeupsDuring {α : Type} (pids : List UInt32) (action : IO α) : IO (Option Nat × α) := do
  let before ← wakeups pids
  let result ← action
  let after ← wakeups pids
  return (match before, after with
      | some b, some a => some (a - b)
      | _, _ => none,
      result)

def pollProbe (path ready : String) : IO UInt32 := do
  let listener ← Os.Shell.unixListen path
  IO.FS.writeFile ready "ready"
  let revs ← Os.Shell.poll #[listener] #[Os.Shell.POLLIN] (-1)
  Os.Shell.close listener
  return if revs[0]! &&& Os.Shell.POLLIN != 0 then 0 else 1

private def pollChecks (e : Env) : IO Unit := do
  let timed := s!"{e.dir}/poll-timed.sock"
  let listener ← Os.Shell.unixListen timed
  let mut early : List (Nat × Nat × UInt32) := []
  for timeout in [0, 1, 7, 50, 200] do
    let before ← Os.Shell.monotonicMs
    let revs ← Os.Shell.poll #[listener] #[Os.Shell.POLLIN] (Int32.ofNat timeout)
    let took := (← Os.Shell.monotonicMs) - before
    if revs[0]! != 0 || took < timeout then
      early := early ++ [(timeout, took, revs[0]!)]
  Os.Shell.close listener
  IO.FS.removeFile timed
  expect early.isEmpty
      s!"a quiet poll returns no sooner than its timeout (timeout, ms, events of each early one: \
        {early})"
  let untimed := s!"{e.dir}/poll-untimed.sock"
  let ready := s!"{e.dir}/poll-untimed.ready"
  let probe ←
    IO.Process.spawn
        { cmd := (← IO.appPath).toString, args := #["--poll-probe", untimed, ready], stdin := .null,
          stdout := .null, stderr := .null }
  let listening ← await s!"{ready} to exist" (System.FilePath.pathExists ready)
  let polling ←
    await "the probe to sleep in its poll" do
        return (← asleep [probe.pid]) || (← hasEnded probe.pid)
  IO.sleep 500
  let returned ← probe.tryWait
  let client ← Os.Shell.unixConnect untimed
  let rc ←
    if returned.isSome then
      pure returned
    else
      waitOrKill probe hangMs
  if let .ok fd := client then
    Os.Shell.close fd
  for path in [untimed, ready] do
    try
      IO.FS.removeFile path
    catch _ =>
      pure ()
  expect (listening && polling && returned.isNone && (client matches .ok _) && rc == some 0)
      s!"a poll with no timeout returns only once a descriptor is ready ({rc}, \
        {if returned.isSome then "before a client connected" else "once one did"})"

def run : IO UInt32 :=
  Env.suite "quiet" fun e => do
    pollChecks e
    let (idleRc, _, _) ← e.cli #["start", "q-idle", "/bin/sh", "-c", "exec sleep 1000"]
    let (burstRc, _, _) ←
      e.cli
          #["start", "q-burst", "/bin/sh", "-c",
            "seq 100; echo QUIET-$((6*7)); printf '\\033]133;C\\007'; exec sleep 1000"]
    let idlePids ← processes e "q-idle"
    let burstPids ← processes e "q-burst"
    let holding (pids : List UInt32) (n : Nat) : IO Bool := do
      let held ← pids.mapM connectionsHeld
      return held.any (·.isNone) || held.reduceOption.sum == n
    let answered ←
      await "each daemon to close the connections of the questions that found its pid" do
          return (← holding idlePids 0) && (← holding burstPids 0)
    let sender0 ←
      spawnGuarded
          { cmd := e.bin, args := #["send", "q-idle", "-"], env := e.procEnv, stdin := .piped,
            stdout := .null, stderr := .null }
    let (senderIn, sender) ← sender0.takeStdin
    let accepted ← await "q-idle's daemon to accept the waiting send" (holding idlePids 1)
    let says (name : String) (seen : Linger.Session.Seen → Bool) : IO Bool := do
      match ← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO with
      | .ok bytes =>
        return (Linger.Session.Record.published bytes.toList).any seen
      | .error _ =>
        return false
    let settled ←
      await "each record to say what its daemon saw, q-idle's boot to be saved, all to sleep" do
          return (← says "q-idle" (!·.unseen)) &&
              (← System.FilePath.pathExists s!"{e.dir}/q-idle.ckpt") &&
              (← says "q-burst" fun s => s.unseen && s.running) &&
              (← asleep (sender.pid :: idlePids ++ burstPids))
    let looked ←
      await "each daemon to sleep past its look at what runs" do
          let woke ← wakeupsOver (idlePids ++ burstPids) (2 * Linger.Session.Offer.quietMs)
          return woke.all (· == 0)
    let settled := answered && accepted && settled && looked
    let savedAt : IO (Option IO.FS.SystemTime) := do
      match ← (System.FilePath.metadata s!"{e.dir}/q-burst.ckpt").toBaseIO with
      | .ok found =>
        return some found.modified
      | .error _ =>
        return none
    let saveWithin (before : Option IO.FS.SystemTime) : IO Bool := do
      discard <| await "q-burst's daemon to sleep after the window" (asleep burstPids)
      return (← savedAt) != before
    let beforeWindows ← savedAt
    let (idle, burst, sending) ←
      do
        let measured ← IO.asTask (wakeupsOver idlePids 3000) Task.Priority.dedicated
        let sent ← IO.asTask (wakeupsOver [sender.pid] 3000) Task.Priority.dedicated
        let burst ← wakeupsOver burstPids 3000
        pure (← IO.ofExcept (← IO.wait measured), burst, ← IO.ofExcept (← IO.wait sent))
    let savedInWindow ← saveWithin beforeWindows
    try
      senderIn.flush
    catch _ =>
      pure ()
    reapOrKill sender 0
    let parted ←
      await "q-idle's daemon to close the ended send's connection" do
          return (← holding idlePids 0) && (← asleep idlePids)
    let beforeSummaries ← savedAt
    let (idleAsked, burstAsked, summaries) ←
      do
        let (idleAsked, (burstAsked, summaries)) ←
          wakeupsDuring idlePids <|
              wakeupsDuring burstPids <| (List.range 3).mapM fun _ => e.cli #["ls", "--summary"]
        pure (idleAsked, burstAsked, summaries)
    let savedInSummaries ← saveWithin beforeSummaries
    let history ← e.out #["capture", "--history", "q-burst"]
    expectMeasured idle.isSome (settled && idleRc == 0 && idlePids.length == 2 && idle.all (· == 0))
        s!"a session whose program prints nothing never wakes its daemon once its boot is saved \
          ({idle} in 3 s)"
    expectMeasured sending.isSome (settled && sending.all (· == 0))
        s!"a send - waiting for input sleeps ({sending} wakeups in 3 s)"
    if savedInWindow || savedInSummaries then
      hung "the windows to end before the burst's next save fell due" Linger.Session.ckptIntervalMs
    expectMeasured burst.isSome
        (settled && !savedInWindow && burstRc == 0 && burstPids.length == 2 && burst.all (· == 0) &&
          has history "QUIET-42")
        s!"a session whose output stopped and is saved sleeps ({burst} wakeups in 3 s)"
    let unread := Linger.Display.Status.summary [.unread] ++ "\n"
    expectMeasured (idleAsked.isSome && burstAsked.isSome)
        (parted && !savedInSummaries && idlePids.length == 2 && burstPids.length == 2 &&
          idleAsked.all (· == 0) &&
          burstAsked.all (· == 0) &&
          summaries.all (fun (rc, text, _) => rc == 0 && text == unread))
        s!"a summary reads what each daemon published and wakes none ({idleAsked} and {burstAsked} wakeups over three summaries: {summaries.map (·.2.1)})"
    let (freshRc, _, _) ← e.cli #["start", "q-fresh", "/bin/sh", "-c", "exec sleep 1000"]
    let published ←
      await "q-fresh's end record to be published" do
          match ← (IO.FS.readBinFile s!"{e.dir}/q-fresh.end").toBaseIO with
          | .ok bytes =>
            return (Linger.Session.Record.published bytes.toList).isSome
          | .error _ =>
            return false
    expect (freshRc == 0 && published)
        "a new daemon says in its end record what it sees before anyone asks it"
    e.killAll #["q-idle", "q-burst", "q-fresh"]

end Linger.Session.Suites.Quiet
