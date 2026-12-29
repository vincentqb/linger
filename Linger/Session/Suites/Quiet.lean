module

public import Verify.Harness
import Linger.Session.CoreCode
public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Suites.Quiet — an idle session costs no wakeup

Work follows events: a daemon sleeps until something happens, its session's next tick
(`Session.State.nextTick`), its next look at what runs, which comes once its program has written
nothing for a second (`command_known`), or the hourly refresh of the times of the files it keeps
where a cleaner may clean (`files_outlast_cleaners`), so a session whose program is quiet and whose state is saved,
its boot's among it, wakes its daemon, neither its holder nor its worker, for nothing within the
hour, and a summary reads what each daemon published to its name's end record instead of asking it.
That sleep rests on poll(2) waiting out its timeout (`Poll.Sleeps`), which the suite times first on
polls of its own. Wakeups are the context switches `/proc` counts for every thread of the daemon's
two processes; where there is no `/proc` (macOS) the counts are absent and those checks say SKIP
(`Verify.Harness.expectMeasured`), as the resident-set check in `Linger.Session.Suites.Resume` does.
-/

namespace Linger.Session.Suites.Quiet

open Verify.Harness

/-- The two processes of the daemon of the session `name`, its holder and its worker (`Env.served`);
none when no daemon of the suite's own answers. -/
def processes (e : Env) (name : String) : IO (List UInt32) := do
  let some served ← e.served name | return []
  served.close
  return served.pids

/-- The context switches of every thread of each of `pids`, which only a wakeup adds to; `none`
where there is no `/proc` or no pid. -/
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

/-- The client connections the daemon process `pid` accepted and has not closed, whether or not its
peer has closed its end: the connected stream sockets among its descriptors that `/proc/net/unix`
lists with a path, the listener's, which the socket pair a holder and its worker talk over has not;
`none` where there is no `/proc`. -/
def connectionsHeld (pid : UInt32) : IO (Option Nat) := do
  unless ← System.FilePath.pathExists "/proc/net/unix" do
    return none
  let listed ← IO.Process.output { cmd := "ls", args := #["-l", s!"/proc/{pid}/fd"] }
  if listed.exitCode != 0 then
    return none
  let inodes :=
    (listed.stdout.splitOn "socket:[").drop 1 |>.map fun rest =>
      String.ofList (rest.toList.takeWhile Char.isDigit)
  -- a row: number, references, protocol, flags, type (0001 a stream), state (03 connected), inode
  -- and path
  let connected :=
    ((← IO.FS.readFile "/proc/net/unix").splitOn "\n").filterMap fun row =>
      match row.splitOn " " |>.filter (· != "") with
      | _ :: _ :: _ :: _ :: kind :: state :: inode :: _ :: _ =>
        if kind == "0001" && state == "03" then some inode else none
      | _ => none
  return some (inodes.filter connected.contains).length

/-- Whether every thread of each of `pids` sleeps, `S` in its `/proc` stat: none runs, waits to run
or waits on the disk, so each is back in the wait the next event ends; true where there is no
`/proc`. -/
def asleep (pids : List UInt32) : IO Bool := do
  unless ← System.FilePath.pathExists "/proc/self/task" do
    return true
  try
    let mut all := true
    for pid in pids do
      for task in ← System.FilePath.readDir s!"/proc/{pid}/task" do
        -- the state follows the command's name, which may hold spaces and parentheses
        let stat ← IO.FS.readFile (task.path / "stat")
        let state := (((stat.splitOn ")").getLastD "").toList.dropWhile (· == ' ')).head?
        all := all && state == some 'S'
    return all
  catch _ =>
    -- a thread that ended between the listing and the read: look again
    return false

/-- How many times the processes `pids` woke in `ms` milliseconds; `none` where there is no `/proc`
or no pid. -/
def wakeupsOver (pids : List UInt32) (ms : Nat) : IO (Option Nat) := do
  let some before ← wakeups pids | return none
  IO.sleep ms.toUInt32
  let some after ← wakeups pids | return none
  return some (after - before)

/-- How many times the processes `pids` woke while `action` ran, and what `action` gave; the count
is `none` where there is no `/proc` or no pid. -/
def wakeupsDuring {α : Type} (pids : List UInt32) (action : IO α) : IO (Option Nat × α) := do
  let before ← wakeups pids
  let result ← action
  let after ← wakeups pids
  return (match before, after with
      | some b, some a => some (a - b)
      | _, _ => none,
      result)

/-- Poll, with no timeout, a listener this process makes at `path` once it said so at `ready`, and
exit 0 when the poll returns because a client is waiting, 1 when it returns with nothing ready. The
quiet suite runs it as a child (`suites --poll-probe`), so a poll that never returns costs a
process the suite kills, never the suite. -/
def pollProbe (path ready : String) : IO UInt32 := do
  let listener ← Os.Shell.unixListen path
  IO.FS.writeFile ready "ready"
  let revs ← Os.Shell.poll #[listener] #[Os.Shell.POLLIN] (-1)
  Os.Shell.close listener
  return if revs[0]! &&& Os.Shell.POLLIN != 0 then 0 else 1

/-- poll(2) waits out its timeout (`Poll.Sleeps`): a poll of a listener no client connects to
returns with nothing ready no sooner than each timeout below, and one with no timeout, in a child,
still waits half a second on and returns, ready, once a client connects. The suite catches no
signal, so none cuts a poll short, and a loaded host only makes a poll return later, so each
check holds however busy the host is. -/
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
  -- the window starts once the probe sleeps in its poll, or has ended, where there is `/proc`: a
  -- loaded host may run the probe's poll as late after its `ready` as it likes
  let polling ←
    await "the probe to sleep in its poll" do
        return (← asleep [probe.pid]) || (← hasEnded probe.pid)
  -- kept, a claim about time: a poll with no timeout still waits half a second on, which only
  -- that span passing shows, and load only lengthens the span
  IO.sleep 500
  -- a probe that already returned is reaped by the look that sees it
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

/-- The quiet suite: quiet polls wait out their timeouts; idle sessions, and sessions whose output
has stopped, sleep, a summary reads what their daemons published instead of waking them, and a
`send -` waiting for input sleeps. Nothing asks either daemon anything between finding its pid and
the last measurement, since a question is an event that wakes it. -/
def run : IO UInt32 :=
  Env.suite "quiet" fun e => do
    pollChecks e
    let (idleRc, _, _) ← e.cli #["start", "q-idle", "/bin/sh", "-c", "exec sleep 1000"]
    -- the marker is an expansion, so only the program's output, not an echo, can show it; the
    -- burst ends with a shell's mark that a command runs, so the end record says that only once
    -- the daemon has read every byte of the burst
    let (burstRc, _, _) ←
      e.cli
          #["start", "q-burst", "/bin/sh", "-c",
            "seq 100; echo QUIET-$((6*7)); printf '\\033]133;C\\007'; exec sleep 1000"]
    let idlePids ← processes e "q-idle"
    let burstPids ← processes e "q-burst"
    let holding (pids : List UInt32) (n : Nat) : IO Bool := do
      let held ← pids.mapM connectionsHeld
      return held.any (·.isNone) || held.reduceOption.sum == n
    -- each question that found a pid is a connection its daemon closes once it saw the asker go
    let answered ←
      await "each daemon to close the connections of the questions that found its pid" do
          return (← holding idlePids 0) && (← holding burstPids 0)
    -- a `send -` that waits for input: it wakes only for input, a reply or a close, and its idle
    -- connection asks the daemon nothing
    let sender0 ←
      spawnGuarded
          { cmd := e.bin, args := #["send", "q-idle", "-"], env := e.procEnv, stdin := .piped,
            stdout := .null, stderr := .null }
    let (senderIn, sender) ← sender0.takeStdin
    -- its connection, the one q-idle's daemon then holds, is the last event either daemon sees
    let accepted ← await "q-idle's daemon to accept the waiting send" (holding idlePids 1)
    let says (name : String) (seen : Linger.Session.Seen → Bool) : IO Bool := do
      match ← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO with
      | .ok bytes =>
        return (Linger.Session.Record.published bytes.toList).any seen
      | .error _ =>
        return false
    -- once each record says what its daemon has seen, q-idle's boot is saved, every thread of each
    -- process sleeps and each daemon has slept past its look at what runs, nothing is left for any
    -- of them to do, however late a loaded host ran it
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
    -- a burst read in more than one chunk is saved after the first and asks for its next save a
    -- save interval later, an event its daemon wakes for: each window says whether that save fell
    -- within it, by the checkpoint's time once the daemon is asleep again and so done with it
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
        -- kept, claims about time: what each window counts is that nothing happens over it, which
        -- only time passing shows, and an event that ended one would itself wake the daemon
        let measured ← IO.asTask (wakeupsOver idlePids 3000) Task.Priority.dedicated
        let sent ← IO.asTask (wakeupsOver [sender.pid] 3000) Task.Priority.dedicated
        let burst ← wakeupsOver burstPids 3000
        pure (← IO.ofExcept (← IO.wait measured), burst, ← IO.ofExcept (← IO.wait sent))
    let savedInWindow ← saveWithin beforeWindows
    -- the sender's input stays open until here, so it was waiting throughout
    try
      senderIn.flush
    catch _ =>
      pure ()
    reapOrKill sender 0
    -- the send's end is an event q-idle's daemon wakes for: the summaries come once it closed
    let parted ←
      await "q-idle's daemon to close the ended send's connection" do
          return (← holding idlePids 0) && (← asleep idlePids)
    -- the burst arrived while nobody looked, so a summary counts it, as asking would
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
    -- only a host that ran the suite late lets that save fall due within a window, which the
    -- burst's checks below then read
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
    -- a new daemon publishes what it sees before it first sleeps, so even the first summary
    -- after it starts need not wake it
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
