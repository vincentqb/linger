module

public import Verify.Harness
import Linger.Session.CoreCode.Checkpoint
import Terminal.CoreCode.Render
import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Loop
import Linger.Os.CoreCode.Answer
import Linger.Os.CoreCode.Env
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Cli
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Suites.Resume — reboot-resume: checkpoint, crash, restore

Checkpoint on last detach, daemon SIGKILLed (simulated crash/reboot), session
listed as resumable, attach restores the old screen and description and starts a fresh
shell in the saved cwd. The resumable row is compared as a `Status`, not as a
substring of the listing, which some *other* row's `(resumable)` could also match. A daemon
killed while it saves leaves the previous checkpoint or the new one, whole, and a checkpoint that
does not decode is refused and kept, never replaced by a fresh session. -/

namespace Linger.Session.Suites.Resume

open Verify.Harness
open Linger.Display.Status (Status)

/-- Child-side winsize probe. It must execute inside the resumed session's pty;
reading the parent process's tty would test the harness instead. -/
def winsizeProbe (resultPath : String) : IO UInt32 := do
  let (cols, rows) ← Os.Shell.winsizeGet Os.Shell.stdinFd
  IO.FS.writeFile resultPath s!"{cols} {rows}"
  return 0

/-- Exercise the real effect interpreter with one failed save and no further
output. The injected clock checks retry cadence without waiting a minute. -/
def checkpointRetry : IO Unit := do
  let attempts ← IO.mkRef (0 : Nat)
  let saved ← IO.mkRef ([] : List (String × String))
  let labels := [("description", "kept")]
  let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { st := Linger.Session.State.boot (Terminal.Vt.Vt.init 20 5) labels [], listenFd := 0,
      ptyFd := 0, childPid := 0, owned := ← IO.mkRef [],
      saveCkpt := fun st _ => do
        attempts.modify (· + 1)
        if (← attempts.get) == 1 then
          throw (IO.userError "injected save failure")
        saved.set st.fields,
      dropCkpt := pure () }
  let interval := Linger.Session.ckptIntervalMs
  let rt ← Linger.Session.Shell.Daemon.pump rt [.ptyOut [65], .tick interval]
  -- the save runs on its own thread; its failure comes back as the next round's event
  let (rt, failed) ← Linger.Session.Shell.Daemon.collectSave rt true
  let rt ← Linger.Session.Shell.Daemon.pump rt (failed ++ [.tick (interval + 1)])
  let before ← attempts.get
  let rt ← Linger.Session.Shell.Daemon.pump rt [.tick (interval + interval)]
  let _ ← Linger.Session.Shell.Daemon.finishSaves rt
  expect (before == 1 && (← attempts.get) == 2 && (← saved.get) == labels)
      "a failed quiet checkpoint retries at the next cadence with its state intact"

/-- What a session tells of its saves, through the real effect interpreter (`saves_told`): a save
that fails is told failed, with no save landed, and still is after a tick before the next cadence
and a reading of the world; the next cadence's save lands, which clears the failure and dates the
save when it was asked, by the real-time clock, and not when it landed; and a save the daemon has
not heard end is told late once the process's `diskWaitMs` has passed since it was asked, and only
then, once, and no longer once it lands. -/
def savesTold : IO Unit := do
  let attempts ← IO.mkRef (0 : Nat)
  let rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl :=
    { st := Linger.Session.State.boot (Terminal.Vt.Vt.init 20 5) [] [], listenFd := 0, ptyFd := 0,
      childPid := 0, owned := ← IO.mkRef [],
      saveCkpt := fun _ _ => do
        attempts.modify (· + 1)
        if (← attempts.get) == 1 then
          throw (IO.userError "injected save failure"),
      dropCkpt := pure () }
  let interval := Linger.Session.ckptIntervalMs
  let wait := Linger.Session.process.diskWaitMs
  let told := fun (rt : Linger.Session.Shell.Daemon.Rt Linger.Session.impl) (key : String) =>
    (Linger.Session.infoFields rt.st).lookup key
  -- the first save fails, which comes back as the next round's event
  let rt ← Linger.Session.Shell.Daemon.pump rt [.ptyOut [65], .tick interval]
  let (rt, failed) ← Linger.Session.Shell.Daemon.collectSave rt true
  let rt ← Linger.Session.Shell.Daemon.pump rt failed
  let failedTold := (told rt "savefailed", told rt "savelate", told rt "lastsave")
  let rt ←
    Linger.Session.Shell.Daemon.pump rt
        [.tick (interval + 1),
          .observed { nowMs := interval + 1, wallS := 7, login := false, foreground := none }]
  let keptTold := (told rt "savefailed", told rt "lastsave")
  expect
      ((match failed with
        | [.checkpointFailed] => true
        | _ => false) &&
        (← attempts.get) == 1 &&
        failedTold == (some "true", some "false", none) &&
        keptTold == (some "true", none))
      s!"a failed save is told failed, with no save landed, through a tick and a reading of the \
        world ({failedTold}, {keptTold})"
  -- the next cadence's save lands, asked at a reading of the real-time clock
  let before := (← Os.Shell.realtimeS).toNat
  let rt ← Linger.Session.Shell.Daemon.pump rt [.tick (interval + interval)]
  let after := (← Os.Shell.realtimeS).toNat
  let asked := rt.saveAsks.1.map (·.wall)
  -- the save is collected in a later second than it was asked in, so that a date read as it lands
  -- is not its ask's
  let passed ←
    await "the real-time clock to pass the second the save was asked in"
        (return (← Os.Shell.realtimeS).toNat > asked.getD 0)
  let (rt, landed) ← Linger.Session.Shell.Daemon.collectSave rt true
  let rt ← Linger.Session.Shell.Daemon.pump rt landed
  let landedTold := (told rt "savefailed", told rt "savelate", told rt "lastsave")
  expect
      ((← attempts.get) == 2 && passed && asked.any (fun wall => before ≤ wall && wall ≤ after) &&
        (match landed, asked with
        | [.checkpointSaved wall], some ask => wall == ask
        | _, _ => false) &&
        landedTold == (some "false", some "false", asked.map toString))
      s!"a save that lands clears the failure and is dated when it was asked ({landedTold}, \
        asked {asked} in [{before}, {after}])"
  -- a save the daemon has not heard end is told late at its deadline, once, until it lands
  let rt ← Linger.Session.Shell.Daemon.pump rt [.ptyOut [66], .tick (3 * interval)]
  let mono := (rt.saveAsks.1.map (·.mono)).getD 0
  let (rt, early) := Linger.Session.Shell.Daemon.lateSave rt (mono + wait - 1)
  let (rt, late) := Linger.Session.Shell.Daemon.lateSave rt (mono + wait)
  let (rt, again) := Linger.Session.Shell.Daemon.lateSave rt (mono + 2 * wait)
  let rt ← Linger.Session.Shell.Daemon.pump rt late
  let lateTold := (told rt "savelate", told rt "savefailed")
  let (rt, landedLate) ← Linger.Session.Shell.Daemon.collectSave rt true
  let rt ← Linger.Session.Shell.Daemon.pump rt landedLate
  let afterTold := told rt "savelate"
  let _ ← Linger.Session.Shell.Daemon.finishSaves rt
  expect
      ((← attempts.get) == 3 && mono != 0 && early.isEmpty &&
        (match late with
        | [.checkpointLate] => true
        | _ => false) &&
        again.isEmpty &&
        lateTold == (some "true", some "false") &&
        (match landedLate with
        | [.checkpointSaved _] => true
        | _ => false) &&
        afterTold == some "false")
      s!"a save that runs past its deadline is told late at it, once, until it lands \
        ({early.length}, {late.length}, {again.length}, {lateTold}, {afterTold})"

/-- The daemon's peak resident set after `scaleRun`, in KiB: about five times the 319 MB measured
when it was set, so only a pathological regression exceeds it. Memory does not grow with the
host's load. -/
def scaleBudgetKb : Nat := 1600000

/-- The most user-mode CPU milliseconds the attach client of `scaleRun` may spend from its start to
the replayed marker. -/
def attachCpuBudgetMs : Nat := 100

/-- How many reattaches `scaleRun` measures its daemon's CPU over. -/
def reattaches : Nat := 10

/-- The most user-mode CPU milliseconds the loop of the daemon of `scaleRun` may spend over
`reattaches` reattaches, each from the client's start to the replayed marker. -/
def replayCpuBudgetMs : Nat := 320

/-- The most user-mode CPU milliseconds the loop of the daemon of `shortRun` may spend over
`reattaches` reattaches, each from the client's start to the replayed marker. -/
def shortCpuBudgetMs : Nat := 400

/-- What `scaleRun` saw: whether each step completed, what it produced and what it cost. -/
structure Scale where
  /-- Whether the screen showed the marker printed after the 10,050 lines. -/
  filled : Bool
  /-- The exit status of `capture --history`; `none` when it was still running at `hangMs`. -/
  historyRc : Option UInt32
  /-- How many lines `capture --history` printed. -/
  historyLines : Nat
  /-- Whether a reattach at 200x50 replayed the marker. -/
  replayed : Bool
  /-- The reattach client's own user-mode CPU milliseconds from its start to the replayed marker,
  where `/proc` reports it. -/
  clientCpuMs : Option Nat
  /-- Whether the detach checkpoint on disk came to hold the full ring. -/
  saved : Bool
  /-- Whether each of `reattaches` more reattaches at 200x50 replayed the marker. -/
  rereplayed : Bool
  /-- The user-mode CPU milliseconds of the daemon's loop over those reattaches, each from the
  client's start to the replayed marker, where `/proc` reports it (`loopMs`). -/
  daemonCpuMs : Option Nat
  /-- The user-mode CPU milliseconds of the daemon's loop from typing the fill to the marker on the
  screen, where `/proc` reports it (`loopMs`). -/
  fillCpuMs : Option Nat
  /-- That checkpoint's size in bytes. -/
  size : UInt64
  /-- The daemon's peak resident set in KiB, where `/proc` reports it. -/
  peak : Option Nat
  /-- Milliseconds from typing the fill to the marker on the screen. -/
  fillMs : Nat
  /-- Milliseconds `capture --history` took. -/
  captureMs : Nat
  /-- Milliseconds from the reattach to the replayed marker. -/
  replayMs : Nat
  /-- Milliseconds from the detach to the full checkpoint on disk. -/
  saveMs : Nat

/-- The user-mode CPU milliseconds the daemon's loop, the thread of `after` that spent the most,
spent between two reads of `Env.daemonThreadsUserMs`, `before` and `after`. -/
def loopMs (before after : List (String × Nat)) : Option Nat :=
  let busiest := after.foldl (fun best t => if best.all (·.2 < t.2) then some t else best) none
  busiest.map fun (tid, ms) => ms - (before.lookup tid).getD 0

/-- Whether each of `reattaches` reattaches of `name` at 200x50 replayed the marker `marker`, each
wait `hangMs`, and the user-mode CPU milliseconds its daemon's loop spent over them, each from the
client's start to the marker, where `/proc` reports it. -/
def reattachCpu (e : Env) (name marker : String) : IO (Bool × Option Nat) := do
  let mut replayed := true
  let mut total : Option Nat := some 0
  for _ in [0:reattaches] do
    let before ← e.daemonThreadsUserMs name
    let client ← e.spawn #["attach", name] 200 50
    try
      replayed := replayed && (← client.awaitNeedle marker hangMs)
      let after ← e.daemonThreadsUserMs name
      total := total.bind fun t => before.bind fun b => after.bind fun a => (loopMs b a).map (t + ·)
    finally
      client.bye
  return (replayed, total)

/-- A 200-column session with its 10,000-row history ring full of varied text: fill it, export it
with `capture --history`, replay it to a reattach and checkpoint it on the detach, then replay it to
`reattaches` more, each wait `hangMs`. -/
def scaleRun (e : Env) : IO Scale := do
  let name := "scale"
  try
    e.typeIn name #["true"]
    let _ ← e.cli #["resize", name, "200", "50"]
    let start ← Os.Shell.monotonicMs
    let fillFrom ← e.daemonThreadsUserMs name
    e.typeIn name
        #["awk 'BEGIN { for (i = 0; i < 10050; i++) { s = \"\"; for (j = 0; j < 20; j++) s = s sprintf(\"%09d \", 20 * i + j); print s } }'; echo SCALE-$((40+2))"]
    let filled ←
      await s!"a capture of {name} to show SCALE-42"
          (return has (← e.out #["capture", name]) "SCALE-42")
    let fillMs := (← Os.Shell.monotonicMs) - start
    let fillTo ← e.daemonThreadsUserMs name
    let fillCpuMs := fillFrom.bind fun b => fillTo.bind (loopMs b ·)
    let start ← Os.Shell.monotonicMs
    let history ← e.cliTimeout #["capture", "--history", name] hangMs
    let captureMs := (← Os.Shell.monotonicMs) - start
    let client ← e.spawn #["attach", name] 200 50
    let (replayed, clientCpuMs, replayMs, saved, saveMs, size) ←
      try
        let start ← Os.Shell.monotonicMs
        let replayed ← client.awaitNeedle "SCALE-42" hangMs
        let replayMs := (← Os.Shell.monotonicMs) - start
        let clientCpuMs ← processUserMs client.pid
        let start ← Os.Shell.monotonicMs
        client.detach
        -- The detach save runs on its own thread, so the daemon answers at once: the save is
        -- done when the checkpoint on disk holds the full ring, which the rename makes whole.
        let ckpt := System.FilePath.mk s!"{e.dir}/{name}.ckpt"
        let full := (Terminal.Vt.sbCap * 200).toUInt64
        let sizeOf : IO UInt64 := do
          return ((← ckpt.metadata.toBaseIO).toOption.map (·.byteSize)).getD 0
        let saved ←
          await s!"the checkpoint of {name} to hold the full ring" (return (← sizeOf) ≥ full)
        let saveMs := (← Os.Shell.monotonicMs) - start
        pure (replayed, clientCpuMs, replayMs, saved, saveMs, ← sizeOf)
      finally
        client.bye (sendDetach := false)
    -- A daemon that did not answer cannot be measured, so its check fails.
    let peak ←
      if saved then
        e.daemonPeakKb name
      else
        pure none
    let (rereplayed, daemonCpuMs) ← reattachCpu e name "SCALE-42"
    let scale : Scale :=
      { filled, historyRc := history.map (·.1),
        historyLines := (history.map fun (_, text, _) => (lines text).length).getD 0, replayed,
        clientCpuMs, saved, rereplayed, daemonCpuMs, fillCpuMs, size, peak, fillMs, captureMs,
        replayMs, saveMs }
    return scale
  finally
    e.killAll #[name]

/-- What `scaleRun` produced: the full ring exported, replayed and saved, and the daemon's peak
resident set and the reattach client's user-mode CPU, where `/proc` reports them. -/
private def scaleChecks (e : Env) : IO Unit := do
  let s ← scaleRun e
  expect (s.filled && s.historyRc == some 0 && s.historyLines ≥ Terminal.Vt.sbCap + 50)
      s!"a full ring at 200 columns fills and exports with capture --history ({s.historyLines} lines)"
  expect (s.replayed && s.saved)
      s!"reattach replays a full ring and detach checkpoints it ({s.size} bytes)"
  expectMeasured s.peak.isSome (s.saved && s.peak.all (· ≤ scaleBudgetKb))
      s!"the daemon's peak resident set stays within {scaleBudgetKb} KiB ({s.peak} KiB)"
  expectMeasured s.clientCpuMs.isSome (s.replayed && s.clientCpuMs.all (· ≤ attachCpuBudgetMs))
      s!"an attach that replays a full ring costs its client at most {attachCpuBudgetMs} ms of user CPU ({s.clientCpuMs.getD 0} ms)"
  expectMeasured s.daemonCpuMs.isSome (s.rereplayed && s.daemonCpuMs.all (· ≤ replayCpuBudgetMs))
      s!"{reattaches} attaches that replay a full ring cost its daemon's loop at most {replayCpuBudgetMs} ms of user CPU ({s.daemonCpuMs.getD 0} ms; the fill {s.fillCpuMs.getD 0} ms)"

/-- What `shortRun` saw: whether the fill completed, the session's history and a client's after a
reattach, and what more reattaches cost the daemon. -/
structure Short where
  /-- Whether the screen showed the marker printed after the 10,050 lines. -/
  filled : Bool
  /-- The session's history, the text of each row, as `capture --history` prints it before the
  screen. -/
  history : List (List UInt8)
  /-- The history of a terminal 200 columns wide and 50 rows high fed a reattach's repaint, the
  text of each row. -/
  shown : List (List UInt8)
  /-- Whether each of `reattaches` more reattaches at 200x50 replayed the marker. -/
  rereplayed : Bool
  /-- The user-mode CPU milliseconds of the daemon's loop over those reattaches, each from the
  client's start to the replayed marker, where `/proc` reports it (`loopMs`). -/
  daemonCpuMs : Option Nat

/-- A 200-column session with its 10,000-row history ring full of the numbers up to 10,050, one to a
line: fill it, export it with `capture --history`, feed a reattach's repaint to a terminal of its
size, then replay it to `reattaches` more, each wait `hangMs`. -/
def shortRun (e : Env) : IO Short := do
  let name := "short"
  try
    e.typeIn name #["true"]
    let _ ← e.cli #["resize", name, "200", "50"]
    e.typeIn name #["awk 'BEGIN { for (i = 1; i <= 10050; i++) print i }'; echo SHORT-$((40+2))"]
    let filled ←
      await s!"a capture of {name} to show SHORT-42"
          (return has (← e.out #["capture", name]) "SHORT-42")
    let exported ← e.cliTimeout #["capture", "--history", name] hangMs
    let all := (exported.map fun (_, text, _) => lines text).getD []
    let history := (all.take (all.length - 50)).map (·.toUTF8.toList)
    let client ← e.spawn #["attach", name] 200 50
    let shown ←
      try
        let burst ← IO.mkRef ByteArray.empty
        let _ ←
          client.awaitText burst (hasBytes · Terminal.Render.syncEnd) (what :=
              s!"the repaint of {name} to close")
        let u := (Terminal.Vt.Vt.init 200 50).feed (← burst.get).toList
        pure (u.scrollback.map Terminal.Render.rowText)
      finally
        client.bye
    let (rereplayed, daemonCpuMs) ← reattachCpu e name "SHORT-42"
    return { filled, history, shown, rereplayed, daemonCpuMs }
  finally
    e.killAll #[name]

/-- What `shortRun` produced: a full ring of short lines arrives whole in a reattach's repaint, and
`reattaches` more cost the daemon's loop at most `shortCpuBudgetMs` of user CPU, where `/proc`
reports it. -/
private def shortChecks (e : Env) : IO Unit := do
  let s ← shortRun e
  expect (s.filled && s.history.length == Terminal.Vt.sbCap && s.shown == s.history)
      s!"a reattach's repaint brings a full ring of short lines whole ({s.shown.length} of {s.history.length} rows)"
  expectMeasured s.daemonCpuMs.isSome (s.rereplayed && s.daemonCpuMs.all (· ≤ shortCpuBudgetMs))
      s!"{reattaches} attaches that replay a full ring of short lines cost its daemon's loop at most {shortCpuBudgetMs} ms of user CPU ({s.daemonCpuMs.getD 0} ms)"

/-- A resume runs in its saved directory, or in `$HOME` when that is gone, and says so; with
HOME unset, empty or relative, which name no home, a resume and an attach run it in the home of the
user's entry in the account database (`Os.Shell.accountHome`), the one home (`Env.homeDir`), and a
resume says so. A HOME or SHELL that is not UTF-8, which a resume reads for
a path, refuses it on one line that names the variable, leaving the saved session as it was, and a
HOME it does not read changes nothing (`Env.pathOf`). A resume whose program cannot be found says
so as `start` does, and returns 127 as `env` does, keeping the saved session as it was. -/
private def directoryChecks (e : Env) : IO Unit := do
  let home := s!"{e.dir}/home"
  let kept := s!"{e.dir}/kept"
  IO.FS.createDirAll home
  IO.FS.createDirAll kept
  let gone := s!"{e.dir}/gone"
  let save (name dir : String) : IO Unit :=
    IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt"
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, dir, [], none⟩)
  save "rk" kept
  let (keptRc, _, _) ← e.cliEnv #[("HOME", some home)] #["resume", "rk"]
  expect
      (keptRc == 0 && (← e.info "rk" "start_dir") == some kept &&
        (← e.info "rk" "saved_dir").isNone)
      "a resume runs in its saved directory"
  save "rm" gone
  let (movedRc, _, movedErr) ← e.cliEnv #[("HOME", some home)] #["resume", "rm"]
  expect
      (movedRc == 0 && has movedErr s!"resumed in {home}" &&
        (← e.info "rm" "start_dir") == some home &&
        (← e.info "rm" "saved_dir") == some gone)
      s!"a resume whose directory is gone runs in HOME, and says so (rc={movedRc})"
  -- HOME unset, empty or relative names no home, so the account's is the one home
  let account ← Os.Shell.accountHome
  let mut ranThere := account.startsWith "/"
  let mut answers : List (UInt32 × Option String) := []
  for (name, value) in [("ru", none), ("re", some ""), ("rr", some "relative")] do
    save name gone
    let (rc, _, err) ← e.cliEnv #[("HOME", value)] #["resume", name]
    let dir ← e.info name "start_dir"
    answers := answers ++ [(rc, dir)]
    ranThere := ranThere && rc == 0 && has err s!"resumed in {account}" && dir == some account
  expect ranThere
      s!"a resume whose directory is gone runs in the account's home when HOME is unset, empty or \
        relative, and says so ({answers})"
  save "ra" gone
  let client ← e.spawnEnv #["HOME"] #["attach", "ra"]
  let attached ←
    try
      await "the attach of ra to resume it in the account's home" do
          return (← e.info "ra" "start_dir") == some account
    finally
      client.bye
  expect (account.startsWith "/" && attached)
      "an attach whose saved directory is gone resumes it in the account's home when HOME is unset"
  let line (name : String) := s!"linger: {Linger.Os.Env.unreadableWhy name}"
  let unchanged (name : String) : IO Bool := do
    return (← e.info name "pid").isNone && (← System.FilePath.pathExists s!"{e.dir}/{name}.ckpt")
  save "rh" gone
  let (homeRc, _, homeErr) ← e.cliBytes #[] #[("HOME", "/\\377")] #["resume", "rh"]
  expect (homeRc == 1 && homeErr == s!"{line "HOME"}\n" && (← unchanged "rh"))
      s!"a resume whose directory is gone refuses a HOME that is not UTF-8, and says so \
        (rc={homeRc}: {homeErr.trimAscii})"
  save "rp" kept
  let (presentRc, _, _) ← e.cliBytes #[] #[("HOME", "/\\377")] #["resume", "rp"]
  expect (presentRc == 0 && (← e.info "rp" "start_dir") == some kept)
      s!"a resume in its saved directory reads no HOME, so one that is not UTF-8 changes nothing \
        (rc={presentRc})"
  save "rs" kept
  let (shellRc, _, shellErr) ← e.cliBytes #[] #[("SHELL", "/\\377")] #["resume", "rs"]
  expect (shellRc == 1 && has shellErr (line "SHELL") && (← unchanged "rs"))
      s!"a resume refuses a SHELL that is not UTF-8, and says so (rc={shellRc}: \
        {shellErr.trimAscii})"
  -- a resume whose program cannot start says why as start says it, with the status `env`
  -- reports, and keeps the saved session as it was
  save "rx" kept
  let missingSaved ← IO.FS.readBinFile s!"{e.dir}/rx.ckpt"
  let missing := s!"{e.dir}/no-such-shell-rx"
  let (missingRc, _, missingErr) ← e.cliEnv #[("SHELL", some missing)] #["resume", "rx"]
  expect
      (missingRc == 127 &&
        missingErr == s!"linger: session 'rx' did not resume: {missing}: not found\n" &&
        (← unchanged "rx") &&
        (← IO.FS.readBinFile s!"{e.dir}/rx.ckpt").toList == missingSaved.toList)
      s!"a resume whose program cannot be found says so, returns 127 and keeps the saved session \
        (rc={missingRc}: {missingErr.trimAscii})"
  e.killAll #["rk", "rm", "ru", "re", "rr", "ra", "rh", "rp", "rs", "rx"]
  for name in ["rh", "rs", "rx"] do
    try
      IO.FS.removeFile s!"{e.dir}/{name}.ckpt"
    catch _ =>
      pure ()

/-- Whether no process holds the lock at `path`: `flock` takes it, and lets it go at once. -/
private def lockFree (path : String) : IO Bool := do
  let fd ← Os.Shell.flock 0o600 path
  if fd < 0 then
    return false
  Os.Shell.close fd.toUInt64.toUInt32
  return true

/-- The files of the name `name` beside its checkpoint, among the locks and among the logs, but its
log. -/
private def nameFiles (e : Env) (name : String) : IO (List String) := do
  let mut found := []
  for dir in [e.dir, s!"{e.dir}/.locks", s!"{e.dir}/logs"] do
    if ← System.FilePath.isDir dir then
      for entry in ← System.FilePath.readDir dir do
        if entry.fileName.startsWith s!"{name}." && entry.fileName != s!"{name}.log" then
          found := found ++ [s!"{dir}/{entry.fileName}"]
  return found

/-- The files of the name `name`'s locks, which a process that held the name leaves while a record
names it. -/
private def lockFiles (e : Env) (name : String) : List String :=
  [s!"{e.dir}/{name}.lock", s!"{e.dir}/.locks/{name}.lock"]

/-- What `command` gave over a checkpoint of `name` that is a FIFO, which a feeder fills with the
bytes of the file `source` once a reader opens it, as the daemon the command begins does: whether
the feeder wrote them whole, the files of the name the command wrote (`nameFiles`), and whether
its daemon let the name go and never listened. The FIFO and the name's locks go after. -/
private def overFifo {α : Type} (e : Env) (source name : String) (command : IO α) :
    IO (α × Bool × List String × Bool) := do
  let fifo := s!"{e.dir}/{name}.ckpt"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let before ← nameFiles e name
  let feed ←
    launch <|
        IO.Process.spawn
          { cmd := "sh", args := #["-c", s!"cat '{source}' > '{fifo}'"], stdin := .null,
            stdout := .null, stderr := .null }
  let ended ← IO.mkRef (none : Option UInt32)
  let ran ←
    try
      command
    finally
      ended.set (← waitOrKill feed hangMs)
  let wrote := (← nameFiles e name).filter (!before.contains ·)
  -- the lock's probe makes its file, so it comes once the files are listed
  let settled ← await s!"the lock of {name} to be free" (lockFree s!"{e.dir}/{name}.lock")
  let listened := (← e.dirNames ".sock").contains s!"{name}.sock"
  IO.FS.removeFile fifo
  for lock in lockFiles e name do
    try
      IO.FS.removeFile lock
    catch _ =>
      pure ()
  return (ran, made.exitCode == 0 && (← ended.get) == some 0, wrote, settled && !listened)

/-- A resume whose saved directory is gone refuses HOME as its daemon reads it where it is not
UTF-8, on the line a refusal before a daemon begins says, exiting 1. The command reads no
checkpoint that is no regular file (`resumesHome`), and a FIFO holds this one, which only the daemon
loads (`overFifo`). That daemon took the name's locks before it read HOME, so their files stay, as a
daemon leaves them while a record names the name, and they are all it wrote. -/
private def handedHomeChecks (e : Env) : IO Unit := do
  let gone := s!"{e.dir}/gone"
  let source := s!"{e.dir}/handed-home.src"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, gone, [], none⟩)
  let locks := lockFiles e
  let ((bytesRc, _, bytesErr), bytesFed, bytesWrote, bytesLeft) ←
    overFifo e source "fh" (e.cliBytes #[] #[("HOME", "/\\377")] #["resume", "fh"])
  expect
      (bytesRc == 1 && bytesErr == s!"linger: {Linger.Os.Env.unreadableWhy "HOME"}\n" && bytesFed &&
        bytesLeft &&
        bytesWrote.all (locks "fh").contains)
      s!"a resume whose daemon finds a HOME that is not UTF-8 where its saved directory is gone \
        refuses on the line a refusal before a daemon begins says, exits 1 and writes only the \
        name's locks (rc={bytesRc}: {bytesErr.trimAscii}, fed={bytesFed}, wrote {bytesWrote})"
  IO.FS.removeFile source

/-- A request's answer is true (`start_answer_true`): a daemon whose request's ticket is gone, as
when the command that asked took it, starts nothing and reports nothing. -/
private def answerChecks (e : Env) : IO Unit := do
  let report := s!"{e.dir}/logs/taken.start-check"
  IO.FS.createDirAll s!"{e.dir}/logs"
  let ran ←
    e.cliTimeout #["__start", report, "taken", "taken", e.dir, "cli", "/bin/sh", "-c", "exit 0"]
        hangMs
  expect
      (ran.any (·.1 == 0) && !(← System.FilePath.pathExists report) &&
        !(← e.dirNames ".sock").contains "taken.sock" &&
        !(← e.dirNames ".end").contains "taken.end" &&
        !(← e.dirNames ".ckpt").contains "taken.ckpt")
      s!"a daemon whose request's ticket is gone starts nothing and reports nothing \
        ({ran.map (·.1)})"
  e.killAll #["taken"]

/-- A request's answer is true (`start_answer_true`): a resume whose daemon cannot load its
checkpoint within the command's 30 s wait answers 124, that nothing starts, saying that the
daemon's log, which nothing keeps once the request ended, says nothing, as that daemon wrote none
of it, and the daemon starts nothing once it has loaded it: a FIFO holds the load until the
command has answered. It runs in a directory of its own, beside the rest (`together`). -/
private def lateChecks (e : Env) : IO Unit := do
  let a : Env := { e with dir := s!"{e.dir}/answer" }
  makeClosed a.dir
  let fifo := s!"{a.dir}/late.ckpt"
  let source := s!"{a.dir}/late.src"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let begun ← Os.Shell.monotonicMs
  let fed ← IO.mkRef (none : Option UInt32)
  let resumed ←
    try
      -- the command's 30 s wait, then only a hang
      a.cliTimeout #["resume", "late"] (30000 + hangMs)
    finally
      let feed ←
        launch <|
            IO.Process.spawn
              { cmd := "sh", args := #["-c", s!"cat '{source}' > '{fifo}'"], stdin := .null,
                stdout := .null, stderr := .null }
      fed.set (← waitOrKill feed hangMs)
  let waitedMs := (← Os.Shell.monotonicMs) - begun
  let settled ← await "the lock of late to be free" (lockFree s!"{a.dir}/late.lock")
  IO.FS.removeFile fifo
  let sockets ← a.dirNames ".sock"
  let left :=
    (← System.FilePath.readDir s!"{a.dir}/logs").toList.filter (·.fileName.startsWith "late.start-")
  a.endSessions
  expect
      (made.exitCode == 0 &&
        resumed.any
          (fun (rc, _, err) =>
            rc == 124 && has err "so it starts nothing (its log says nothing)") &&
        waitedMs ≥ 30000 &&
        (← fed.get) == some 0 &&
        settled &&
        !sockets.contains "late.sock" &&
        left.isEmpty)
      s!"a resume whose daemon does not answer within 30 s answers 124, that nothing starts, \
        saying that its log says nothing, and its daemon starts nothing once it could \
        ({resumed.map (·.1)}, {waitedMs} ms, settled={settled}, left \
        {left.map (·.fileName)}: {((resumed.map (·.2.2)).getD "").trimAscii})"

/-- A line a check writes at the end of a daemon's log, as a program that daemon ran could write
it: an escape that sets a terminal's title, ended by a BEL, each a control a terminal acts on. -/
private def plantedLine : String := "planted \x1b]0;title\x07 line"

/-- What a command says of a daemon's log that ends with `plantedLine`: that line, each control a
visible mark (`Said.drawn`), where the line itself never reaches the terminal. -/
private def plantedEnding : String :=
  s!"(its log ends: {plantedLine.map Linger.App.Api.Said.drawn})"

/-- Add `plantedLine` to the end of the log of the name `name` in `a`, whose daemon, stopped or
blocked, writes nothing more to it. -/
private def plantLine (a : Env) (name : String) : IO Unit := do
  let log ← IO.FS.Handle.mk s!"{a.dir}/logs/{name}.log" .append
  log.putStr s!"{plantedLine}\n"
  log.flush

/-- An attach held past its cap answers as `start` does (`start_answer_true`): an attach whose
daemon cannot load the name's checkpoint within `socketWaitCapMs` answers 124, on `start`'s line,
that nothing starts, quoting the last line of the daemon's log, since nothing keeps that log once
the request ended, each control of it a visible mark (`plantedEnding`), and the daemon starts
nothing once it has loaded it, so that no session appears later: a FIFO holds the load until the
attach has answered, and the log holds a line written before the daemon began, which it adds to.
It runs in a directory of its own, beside the rest (`together`). -/
private def attachLateChecks (e : Env) : IO Unit := do
  let a ← e.apart "attach-late"
  let fifo := s!"{a.dir}/lata.ckpt"
  let source := s!"{a.dir}/lata.src"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  makeClosed s!"{a.dir}/logs"
  plantLine a "lata"
  let cap := Linger.App.client.socketWaitCapMs
  let line :=
    s!"linger: session 'lata' did not start: its daemon did not answer within {cap / 1000} s, \
      so it starts nothing {plantedEnding}"
  let begun ← Os.Shell.monotonicMs
  let fed ← IO.mkRef (none : Option UInt32)
  let (told, ended, waitedMs) ←
    try
      let client ← a.spawn #["attach", "lata"]
      try
        -- the attach's cap, then only a hang
        let shown ← drainToEnd client.fd "the attach of lata to end its output" (cap + hangMs)
        let waitedMs := (← Os.Shell.monotonicMs) - begun
        pure
            ((String.fromUTF8? shown).getD "", ← client.awaitEnding "the attach of lata to end",
              waitedMs)
      finally
        client.bye (sendDetach := false)
    finally
      let feed ←
        launch <|
            IO.Process.spawn
              { cmd := "sh", args := #["-c", s!"cat '{source}' > '{fifo}'"], stdin := .null,
                stdout := .null, stderr := .null }
      fed.set (← waitOrKill feed hangMs)
  let settled ← await "the lock of lata to be free" (lockFree s!"{a.dir}/lata.lock")
  IO.FS.removeFile fifo
  let sockets ← a.dirNames ".sock"
  let left :=
    (← System.FilePath.readDir s!"{a.dir}/logs").toList.filter (·.fileName.startsWith "lata.start-")
  a.endSessions
  expect
      (made.exitCode == 0 && has told line && !has told plantedLine &&
        ended == some (.exited 124) &&
        waitedMs ≥ cap &&
        (← fed.get) == some 0 &&
        settled &&
        !sockets.contains "lata.sock" &&
        left.isEmpty)
      s!"an attach whose daemon does not answer within {cap / 1000} s answers 124, on start's \
        line, that nothing starts, quoting the last line of its log with each control a visible \
        mark, and its daemon starts nothing once it could ({repr ended}, {waitedMs} ms, \
        settled={settled}, left {left.map (·.fileName)}: {told.quote})"

/-- The files of the requests of the name `name` in the logs directory of `a`, by their names:
reports and their tickets, `logs/<name>.start-…`. -/
private def startFiles (a : Env) (name : String) : IO (List String) := do
  let logs := s!"{a.dir}/logs"
  unless ← System.FilePath.isDir logs do
    return []
  return (← System.FilePath.readDir logs).toList.filterMap fun entry =>
      if entry.fileName.startsWith s!"{name}.start-" then some entry.fileName else none

/-- The report of the request an attach of `name` in `a` made for the daemon it began, once the
request's ticket is there, under the hang guard: the report's name in the logs directory, which
the daemon's arguments name (`daemonAt`). -/
private def requestOf (a : Env) (name : String) : IO (Option String) := do
  let found ← IO.mkRef (none : Option String)
  discard <|
      await s!"the attach of {name} to make its request's ticket" do
        for file in ← startFiles a name do
          if let some report := file.dropSuffix? ".ticket" then
            found.set (some report.toString)
            return true
        return false
  found.get

/-- The pids `/proc/locks` lists as holding a lock taken with `flock`, or waiting for one: on each
of its lines, the word three after the lock's kind, `FLOCK`, past its mode and its access. -/
private def flockHolders (table : String) : List Nat :=
  ((table.splitOn "\n").filterMap fun line =>
      match ((line.splitOn " ").filter (· != "")).dropWhile (· != "FLOCK") with
      | _ :: _ :: _ :: pid :: _ => pid.toNat?
      | _ => none).eraseDups

/-- The arguments a `/proc/<pid>/cmdline` holds, each ended by a NUL, as UTF-8: one that is not
reads as empty. -/
private def argsOf (bytes : ByteArray) : List String :=
  let args := bytes.toList.splitOn 0
  (if args.getLast? == some [] then args.dropLast else args).map fun arg =>
    (String.fromUTF8? (ByteArray.mk arg.toArray)).getD ""

/-- The processes a look for a daemon looks among, by pid, with their arguments. Where the host has
Linux's `/proc`, each that `/proc/locks` lists as holding a lock taken with `flock`, its arguments
read from `/proc/<pid>/cmdline` (`argsOf`): a daemon holds its name's locks, which it takes with
`flock`, from its claim, before its commit point, to its end (`Daemon.serve`), and such holders are
some tens where the host runs thousands of processes. Elsewhere, as on macOS, or where
`/proc/locks` cannot be read, every process, by the words `ps -ww -A -o pid= -o args=` prints
after its pid, of which an argument with a blank in it makes two, as none of a suite's paths has.
At about 4,000 processes and a load near 400 (2026-12), `ps` took 2.8 to 4 s to list them, most of
the begin fence's wait that a check must stop a daemon within (`stoppedDaemon`), and
`/proc/locks` listed its holders in milliseconds. A process that ends as it is read is left
out. -/
private def daemonCandidates : IO (List (UInt32 × List String)) := do
  if ← Os.Shell.procfs then
    if let .ok table← (IO.FS.readFile "/proc/locks").toBaseIO then
      let mut found := []
      for pid in flockHolders table do
        if let .ok bytes← (IO.FS.readBinFile s!"/proc/{pid}/cmdline").toBaseIO then
          found := (pid.toUInt32, argsOf bytes) :: found
      return found
  let listed ←
    IO.Process.output { cmd := "ps", args := #["-ww", "-A", "-o", "pid=", "-o", "args="] }
  return (listed.stdout.splitOn "\n").filterMap fun line =>
      match (line.splitOn " ").filter (· != "") with
      | pid :: args => pid.toNat?.map fun pid => (pid.toUInt32, args)
      | [] => none

/-- The pid of a daemon a command began whose arguments `wanted` holds of, among the candidates
(`daemonCandidates`), looked for every 50 ms under the hang guard, as the wait for `what`: a
process whose first argument is `__handed`, the linger that `Os.Shell.spawnDetached` runs, and not
the `/bin/sh` that begins it, whose own arguments carry the daemon's and which ends once it began
the daemon, so that a signal to its pid stops no daemon. -/
private def begunDaemon (what : String) (wanted : List String → Bool) : IO (Option UInt32) := do
  let found ← IO.mkRef (none : Option UInt32)
  discard <|
      await what do
        let candidates ← daemonCandidates
        match candidates.find? fun (_, args) => args[1]? == some "__handed" && wanted args with
        | some (pid, _) =>
          found.set (some pid)
          return true
        | none =>
          return false
  found.get

/-- The pid of the daemon whose arguments name the report `report` of a logs directory, once it
runs (`begunDaemon`): the daemon a command began for that request, which `__daemon` runs
(`serveDaemon`). -/
private def daemonAt (report : String) : IO (Option UInt32) :=
  begunDaemon s!"the daemon that reports at {report} to run" fun args =>
    args.contains "__daemon" && args.any (·.endsWith s!"/logs/{report}")

/-- The daemon an attach of `name` in `a` began, once it runs (`requestOf`, `daemonAt`). -/
private def attachDaemon (a : Env) (name : String) : IO (Option UInt32) := do
  match ← requestOf a name with
  | some report =>
    daemonAt report
  | none =>
    return none

/-- Run `act` while the client `c`, this process's child, is stopped, SIGSTOP before it and SIGCONT
after it, whatever it does, each only while the child is not reaped (`Os.Shell.signalChild`):
whether the client was seen stopped, and what `act` gave. -/
private def whileStopped {α : Type} (c : Client) (act : IO α) : IO (Bool × α) := do
  let sent ← Os.Shell.signalChild c.pid Os.Shell.sigstop
  try
    let held ← await s!"the client {c.pid} to stop" (return sent && (← stopped c.pid))
    return (held, ← act)
  finally
    discard <| Os.Shell.signalChild c.pid Os.Shell.sigcont

/-- Whether the daemon `pid` ended, once it has ended or listens at `socket`, under the hang
guard: a daemon that starts nothing ends, and one that starts its session listens at its socket. -/
private def endedUnheard (pid : UInt32) (socket : String) : IO Bool := do
  discard <|
      await s!"the daemon {pid} to end, or to listen at {socket}" do
        return (← hasEnded pid) || (← System.FilePath.pathExists socket)
  hasEnded pid

/-- The pid of the daemon a command began for a request of the name `name` in `a`, once it runs
(`begunDaemon`): one whose arguments run `verb`, `__start` for `start` and `__daemon` for an
attach, and name a report of that name in the logs directory of `a`. -/
private def requestDaemon (a : Env) (verb name : String) : IO (Option UInt32) :=
  begunDaemon s!"the daemon of {verb} {name} to run" fun args =>
    args.contains verb && args.any (·.startsWith s!"{a.dir}/logs/{name}.start-")

/-- Whether the pinned process `p` has ended: no longer reached by the pin, as once it is reaped,
or a zombie, which keeps its id until it is reaped (`hasEnded`), as `signalEnds` asks. -/
private def pinEnded (p : Os.Shell.Pin) : IO Bool := do
  return !(← p.alive) || (← hasEnded p.pid)

/-- Whether the daemon of a request of the name `name` in `a` has told how the request ended, and
no command took that report: the report is in the logs directory, beside the request's ticket, its
wait lock and the temporary file each report is written through (`startFiles`). -/
private def toldReport (a : Env) (name : String) : IO Bool := do
  return (← startFiles a name).any fun file =>
      !(file.endsWith ".ticket" || file.endsWith ".wait" || file.endsWith ".tmp")

/-- The bytes of the record a daemon's begin fence places before its program runs, which says that
the session runs and nothing yet of what its daemon saw (`Record.running`). -/
private def runningBytes : List UInt8 := Linger.Session.store.writeRecord (.running none)

/-- What `untoldRequest` writes to the FIFO once its daemon has ended, before it reads as many bytes
back: as many zeros as the record a begin fence places has bytes (`runningBytes`), which no record
begins with, so that the read finds that record where the daemon's begin fence wrote it, and these
where it wrote nothing, which no read then waits for. -/
private def unwritten : ByteArray := ByteArray.mk (Array.replicate runningBytes.length 0)

/-- What a request whose daemon took it and then hung left, and what that daemon did once it could
go on (`untoldRequest`). -/
private structure Untold where
  /-- How long `run` took, in ms. -/
  waitedMs : Nat
  /-- Whether the FIFO was made and the daemon, pinned, ended once the FIFO was open. -/
  went : Bool
  /-- Whether the daemon's begin fence wrote the session's running record to the FIFO, which
  nothing but `untoldRequest` opens, so that the write went through its open of the FIFO. -/
  reached : Bool
  /-- The files of the name the daemon left. -/
  left : List String
  /-- What `wait` then answers of the name. -/
  waited : Option UInt32
  /-- The lines of the name's log that say that it did not start, or `none` when no log is
  left. -/
  said : Option (List String)
  /-- Whether, those files removed, none is left. -/
  cleaned : Bool

/-- What a command whose daemon took its request and then hung did, and what that daemon did once
it could go on: the daemon's begin fence writes the temporary file of the name's end record
(`Record.writeIf`), past the daemon's commit point, where a FIFO that nothing opens holds it in
its open until `run`, which runs the command, has ended and this opens the FIFO itself, for
reading and writing, which waits for no other end; the write then refuses the FIFO, no regular
file, and removes it (`Os.Shell.placeFile`), so that the daemon starts nothing, reports why, and
ends, removing the report, which nothing reads once its command's wait ended (`settle`). The
daemon is pinned
(`Os.Shell.pin`) once judged one of this suite's own (`Env.owns`): by `run`, into the reference it
is given, as it finds the daemon while the command runs, or else once `run` has ended
(`requestDaemon`), so that what this tells of the daemon's end is of that process, however soon it
ends. This starts no process to open the FIFO, holds its end open until the daemon ended, and then
reads back what the write gave it ahead of what this writes (`unwritten`); should the suite be
killed while the daemon waits, the batch runner ends that daemon, whose words name the suite's
directory (`Verify.Runner.endStarted`). What `run` gave, and what the request left (`Untold`): how
long `run` took; whether the FIFO was made and the daemon, pinned, then ended; whether its begin
fence wrote the session's running record to the FIFO; the files of the name it left; what `wait`
then answers of the name, which tells how the request ended from what the daemon kept of it
(`keptStatus`); the lines of the name's log that say that it did not start, or `none` when no log
is left; and, those files then removed, whether none is left. -/
private def untoldRequest {α : Type} (a : Env) (verb name : String)
    (run : IO.Ref (Option Os.Shell.Pin) → IO α) : IO (α × Untold) := do
  let fifo := s!"{a.dir}/{name}.end.tmp"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let begun ← Os.Shell.monotonicMs
  let pinned ← IO.mkRef (none : Option Os.Shell.Pin)
  let ended ← IO.mkRef false
  let wrote ← IO.mkRef false
  let (ran, waitedMs) ←
    try
      let ran ← run pinned
      pure (ran, (← Os.Shell.monotonicMs) - begun)
    finally
      if (← pinned.get).isNone then
        if let some pid← requestDaemon a verb name then
          pinned.set (← Os.Shell.pin pid (a.owns pid))
      if made.exitCode == 0 then
        -- the daemon, held in its begin fence's open of the FIFO, goes on once this end is open,
        -- and writes its record, far less than the FIFO holds, to it
        let held ← IO.FS.Handle.mk fifo .readWrite
        if let some daemon← pinned.get then
          ended.set
              (← await s!"the daemon of {name} to end once its write failed" (pinEnded daemon))
        -- this end stays open until the daemon ended, so that its write finds a reader, and then
        -- reads what the write gave it ahead of what this writes
        held.write unwritten
        held.flush
        wrote.set ((← held.read unwritten.size.toUSize).toList == runningBytes)
  let left ← nameFiles a name
  let waited := (← a.cliTimeout #["wait", name]).map (·.1)
  let log := s!"{a.dir}/logs/{name}.log"
  let said ←
    if ← System.FilePath.pathExists log then
      pure (some (((← IO.FS.readFile log).splitOn "\n").filter (has · "did not start")))
    else
      pure none
  for file in left do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  let went := made.exitCode == 0 && (← pinned.get).isSome && (← ended.get)
  if let some daemon← pinned.get then
    daemon.close
  return (ran,
      { waitedMs, went, reached := ← wrote.get, left, waited, said,
        cleaned := (← nameFiles a name).isEmpty })

/-- What `stoppedDaemon` saw of the command it ran and of the daemon it stopped. -/
private structure Stopped where
  /-- When the daemon was seen stopped, in ms from when the command began, or `none` when it was
  not. -/
  stop : Option Nat
  /-- Whether the daemon was stopped once its begin fence's write was seen waiting in its open of
  the FIFO (`waitsInOpen`), so that the try reached that open, which a host that does not tell what
  its threads wait in never shows. -/
  inOpen : Bool
  /-- How long the command took, in ms. -/
  tookMs : Nat
  /-- Whether the daemon, once continued, told how the request ended and, still running, held the
  name's locks from then on, for `heldMs`, as a daemon whose first writes are late does until they
  are over (`Disk.releases`). -/
  held : Bool

/-- How long a try of an untold check watches that the daemon, once it told how its request ended,
still runs and holds the name's locks, as one whose first writes are not over does
(`stoppedDaemon`): a daemon that lets the name go as it tells does so within it, and each such try
pays it once. -/
private def heldMs : Nat := 1000

/-- Run `command` while the daemon it began for a request of the name `name` in `a`, which runs
`verb` (`requestDaemon`), is stopped from once it has taken the request's ticket, at its commit
point, past which its session's first writes wait at the begin fence (`Session.Disk.waitMs`), so
that it tells nothing however long the command waits. The daemon is pinned once judged one of this
suite's own (`Env.owns`), into `pinned`, and stopped and continued through that pin: SIGSTOP once
the ticket has gone, which the command made before it began the daemon, and, where the host tells
what its threads wait in (`waitsInOpen`), once its record's write waits in its open of the FIFO
(`untoldRequest`), within half the fence's wait, past which it is stopped wherever it is, so that
the stop comes within that wait; and SIGCONT once the command has ended, whatever it did. Unless
the command's answer says that the daemon told it how the request ended (`told`), this then waits,
under the hang guard, for the daemon, continued, to tell it (`toldReport`), as one does at once
whose fence's wait passed while it was stopped, or to let go of the name's locks (`lockFiles`,
`Os.Shell.lockHeld`) or end, and then watches, for `heldMs`, that it still runs and holds them.
What the command gave, and what this saw (`Stopped`): when the daemon was seen stopped, and whether
in that open; how long the command took, which leaves out those waits; and whether the daemon told
and, still running, held the name's locks from then on. -/
private def stoppedDaemon {α : Type} (a : Env) (verb name : String)
    (pinned : IO.Ref (Option Os.Shell.Pin)) (told : α → Bool) (command : IO α) : IO (α × Stopped) :=
  do
  let begun ← Os.Shell.monotonicMs
  let task ← IO.asTask command Task.Priority.dedicated
  let (ran, (stop, inOpen), tookMs) ←
    try
      let stop ←
        match ← requestDaemon a verb name with
        | none =>
          pure (none, false)
        | some pid =>
          pinned.set (← Os.Shell.pin pid (a.owns pid))
          match ← pinned.get with
          | none =>
            pure (none, false)
          | some daemon =>
            let taken ←
              await s!"the daemon of {name} to take its request's ticket" do
                  return !(← startFiles a name).any (·.endsWith ".ticket")
            -- a write in its open stays there until `untoldRequest` opens the FIFO, past the
            -- command
            let inOpen ←
              if taken && (← waitsInOpen pid).isSome then
                waitFor (Linger.Session.Disk.waitMs / 2) (return (← waitsInOpen pid) == some true)
              else
                pure false
            let sent := taken && (← daemon.signal Os.Shell.sigstop)
            if sent && (← await s!"the daemon of {name} to stop" (stopped pid)) then
              pure (some ((← Os.Shell.monotonicMs) - begun), inOpen)
            else
              pure (none, false)
      let ran ← IO.ofExcept (← IO.wait task)
      pure (ran, stop, (← Os.Shell.monotonicMs) - begun)
    finally
      if let some daemon← pinned.get then
        discard <| daemon.signal Os.Shell.sigcont
  let held ←
    match ← pinned.get with
    | some daemon =>
      if told ran then
        pure false
      else
        let holds : IO Bool := do
          return !(← pinEnded daemon) && (← (lockFiles a name).allM Os.Shell.lockHeld)
        let came ←
          await
              s!"the daemon of {name}, continued, to tell how its request ended, or to let go of \
                the name"
              (return (← toldReport a name) || !(← holds))
        -- once it told, it holds the name until its first writes are over, which only
        -- `untoldRequest` ends
        pure (came && (← holds) && !(← waitFor heldMs (return !(← holds))))
    | none =>
      pure false
  return (ran, { stop, inOpen, tookMs, held })

/-- When a try saw its daemon stopped (`stoppedDaemon`), as its check's line says it. -/
private def stopText : Option Nat → String
  | some ms => s!"stopped at {ms} ms"
  | none => "not stopped"

/-- The line a command says when the daemon it began tells that the session's first writes did not
reach the disk within the begin fence's wait (`Session.Disk.waitMs`), which a daemon tells only
once it went on past that wait from its commit point. -/
private def lateLine (name : String) : String :=
  s!"linger: session '{name}' did not start: its first writes did not reach the disk within \
    {Linger.Session.Disk.waitMs / 1000} s"

/-- The files a request whose daemon kept how it ended leaves of the name `name` in `a`, by their
paths, in order (`untoldRequest`): its end record and its locks, which stay while a record names
the name; the FIFO at the record's temporary file is gone, which the write that found it removed
(`Os.Shell.placeFile`). -/
private def keptFiles (a : Env) (name : String) : List String :=
  (s!"{a.dir}/{name}.end" :: lockFiles a name).mergeSort (· ≤ ·)

/-- The line a daemon says of a start whose running record was not placed, the record's temporary
file being the FIFO `untoldRequest` made there, no regular file (`Os.Shell.placeFile`). -/
private def unplacedLine (a : Env) (name : String) : String :=
  s!"linger: session '{name}' did not start: {a.dir}/{name}.end was not replaced: \
    {a.dir}/{name}.end.tmp is not a regular file"

/-- The status `wait` tells of a request whose daemon kept how it ended, of the one line of its log
that says that it did not start (`untoldRequest`): 124, as `timeout` uses it, where the session's
first writes did not reach the disk in time (`lateLine`), and 125, linger's own failure, where its
running record was not placed (`unplacedLine`); `none` for any other lines. -/
private def keptStatus (a : Env) (name : String) (said : Option (List String)) : Option UInt32 :=
  match said with
  | some [line] =>
    if line == lateLine name then some 124
    else if line == unplacedLine a name then some 125 else none
  | _ => none

/-- Whether a request whose daemon kept how it ended left what it keeps (`untoldRequest`): the files
`keptFiles` names, as `left` lists them in any order, `wait` telling the status of the one line its
log says it did not start with (`keptStatus`). -/
private def kept (a : Env) (name : String) (left : List String) (waited : Option UInt32)
    (said : Option (List String)) : Bool :=
  left.mergeSort (· ≤ ·) == keptFiles a name && (keptStatus a name said).isSome &&
    waited == keptStatus a name said

/-- How many tries an untold check makes (`untoldTried`). -/
private def untoldTries : Nat := 3

/-- What one try of an untold check found (`untoldTried`). -/
private structure UntoldTry where
  /-- Why the try is not judged, or `none` when it is: as where its command said, before its waits
  had passed, that the session's first writes did not reach the disk in time (`lateLine`), its
  daemon having gone on past the begin fence's wait from its commit point, so that the stop came
  too late, or never (`toldLate`); or where its daemon's begin fence never wrote to the FIFO
  (`Untold.reached`) and was not seen waiting in its open when the daemon was stopped
  (`Stopped.inOpen`), so that the stop came before that write began, which the fence then gave up
  as the daemon went on past its wait, and the try never reached the path its check is about, a
  first write the FIFO holds in its open (`unjudgedWhy`). A try whose daemon was stopped in that
  open is judged, and fails where the write then never wrote. -/
  unjudged : Option String
  /-- Whether the try found what its check claims. -/
  ok : Bool
  /-- What the try found, as its check's line says it. -/
  found : String

/-- Why a try whose daemon told that its first writes did not reach the disk in time, before it was
stopped, is not judged (`UntoldTry.unjudged`). -/
private def toldLate : String :=
  s!"its daemon told that its first writes did not reach the disk within \
    {Linger.Session.Disk.waitMs / 1000} s before it was stopped"

/-- Why a try of an untold check is not judged, of whether its command heard, before its waits had
passed, that its daemon's first writes are late (`late`, `toldLate`), of what its request left
(`Untold`) and of where its daemon was stopped (`Stopped`), as where its daemon's begin fence never
wrote to the FIFO and was not seen in its open: `none` when it is judged (`UntoldTry.unjudged`). -/
private def unjudgedWhy (late : Bool) (u : Untold) (s : Stopped) : Option String :=
  if late then some toldLate
  else
    if u.reached || s.inOpen then none
    else
      some
        "its daemon's begin fence never wrote to the FIFO: the stop came before that write \
            began, which the begin fence then gave up"

/-- Run an untold check, whose premise bounds time from above: its daemon, which a busy host may
be slow to find among its processes, is stopped past its commit point within the begin fence's
wait for its session's running record (`stoppedDaemon`), which the FIFO is to hold in its open
(`untoldRequest`). Each try runs `body` in a directory of its own, `<slug>-<try>` in `e`'s, beside
the rest (`together`). A try that did not reach that path (`UntoldTry.unjudged`) is not judged,
whatever else it found, and the next one runs, up to `untoldTries`. The first try judged is the
check's verdict, on the line `claim` and what the try found; when none was judged, the check fails,
saying why each was not. It never passes on a try it did not judge, and it judges each other try on
what its command answered and its daemon did, so that a wrong answer fails. -/
private def untoldTried (e : Env) (slug claim : String) (body : Env → IO UntoldTry) : IO Unit := do
  let mut why : List String := []
  for attempt in List.range untoldTries do
    let tried ← body (← e.apart s!"{slug}-{attempt + 1}")
    match tried.unjudged with
    | none =>
      expect tried.ok s!"{claim} ({tried.found})"
      return
    | some reason =>
      why := why ++ [s!"try {attempt + 1}: {reason}"]
      IO.println
          s!"note: resume {slug}: try {attempt + 1} of {untoldTries} is not judged: {reason} \
          ({tried.found})"
  expect false s!"{claim} (no try of {untoldTries} was judged: {"; ".intercalate why})"

/-- A request's answer is true (`one_owner`): a start whose daemon took its request and is stopped
past its commit point, within the begin fence's wait for its session's running record, which a
FIFO holds in its open, answers 124 once its wait and the wait for a daemon that took the request,
`takenWaitMs`, have passed, saying that it cannot tell whether the program started, which that
daemon decides, where it waited while the daemon lived (`stoppedDaemon`); the daemon, once it can
go on, tells it at once and holds the name until that write is over (`Disk.releases`), starts
nothing and, since nothing told how the request ended, keeps it (`told_once`): its log says it
once, its end record holds the status it reported, which `wait` then tells, and its report goes
(`untoldRequest`, `kept`). Each try runs in a directory of its own, and one that did not reach
that write in its open is not judged (`untoldTried`). -/
private def untoldStartChecks (e : Env) : IO Unit := do
  let name := "unts"
  let waits := Linger.App.client.startWaitMs + Linger.App.client.takenWaitMs
  let line :=
    s!"linger: session '{name}': its daemon has not said within {waits / 1000} s whether it \
      started (see "
  let toldIt (started : Option (UInt32 × String × String)) : Bool :=
    has ((started.map (·.2.2)).getD "") (lateLine name)
  untoldTried e "untold-start"
      s!"a start whose daemon took its request and is stopped as its running record waits in its \
        open answers 124 once {waits / 1000} s have passed, saying that it cannot tell whether \
        the program started, and the daemon, once it can go on, holds the name until that write \
        is over, starts nothing and keeps how the request ended, which nothing told, in its log, \
        once, and in its end record, which wait tells"
      fun a => do
      let ((started, s), u) ←
        untoldRequest a "__start" name fun pinned =>
            -- the command's waits, then only a hang
            stoppedDaemon a "__start" name pinned toldIt
              (a.cliTimeout #["start", name, "/bin/cat"] (waits + hangMs))
      a.endSessions
      let err := (started.map (·.2.2)).getD ""
      return {
          unjudged := unjudgedWhy (toldIt started && s.tookMs < waits) u s
          ok :=
            s.stop.isSome && started.any (fun (rc, _, err) => rc == 124 && has err line) &&
              s.tookMs ≥ waits &&
              u.went &&
              u.reached &&
              s.held &&
              kept a name u.left u.waited u.said &&
              u.cleaned
          found :=
            s!"{stopText s.stop}, inOpen={s.inOpen}, {started.map (·.1)}, {s.tookMs} ms, \
              went={u.went}, reached={u.reached}, held={s.held}, left {u.left}, wait \
              {u.waited}, said {u.said}, cleaned={u.cleaned}: {err.quote}" }

/-- A request's answer is true (`one_owner`): an attach whose daemon took its request and is
stopped past its commit point, within the begin fence's wait for its session's running record,
which a FIFO holds in its open, so that it never listens, answers 124 once its wait for the socket
and the wait for a daemon that took the request, `takenWaitMs`, have passed, on `start`'s line,
that it cannot tell whether the program started (`stoppedDaemon`); the daemon, once it can go on,
tells it at once and holds the name until that write is over (`Disk.releases`), starts nothing
and, since nothing told how the request ended, keeps it, in its log, once, and in its end record,
which `wait` then tells, and its report goes (`untoldRequest`, `kept`). Each try runs in a
directory of its own, and one that did not reach that write in its open is not judged
(`untoldTried`). -/
private def untoldAttachChecks (e : Env) : IO Unit := do
  let name := "unta"
  let waits := Linger.App.client.socketWaitCapMs + Linger.App.client.takenWaitMs
  let line :=
    s!"linger: session '{name}': its daemon has not said within {waits / 1000} s whether it \
      started (see "
  untoldTried e "untold-attach"
      s!"an attach whose daemon took its request and is stopped as its running record waits in \
        its open answers 124 once {waits / 1000} s have passed, on start's line, that it cannot \
        tell whether the program started, and the daemon, once it can go on, holds the name until \
        that write is over, starts nothing and keeps how the request ended, which nothing told, \
        in its log, once, and in its end record, which wait tells"
      fun a => do
      let (((shown, ended), s), u) ←
        untoldRequest a "__daemon" name fun pinned =>
            stoppedDaemon a "__daemon" name pinned (fun (shown, _) => has shown (lateLine name)) do
              let client ← a.spawn #["attach", name]
              try
                -- the attach's waits, then only a hang
                let shown ←
                  drainToEnd client.fd s!"the attach of {name} to end its output" (waits + hangMs)
                pure
                    ((String.fromUTF8? shown).getD "",
                      ← client.awaitEnding s!"the attach of {name} to end")
              finally
                client.bye (sendDetach := false)
      a.endSessions
      return {
          unjudged := unjudgedWhy (has shown (lateLine name) && s.tookMs < waits) u s
          ok :=
            s.stop.isSome && has shown line && ended == some (.exited 124) && s.tookMs ≥ waits &&
              u.went &&
              u.reached &&
              s.held &&
              kept a name u.left u.waited u.said &&
              u.cleaned
          found :=
            s!"{stopText s.stop}, inOpen={s.inOpen}, {repr ended}, {s.tookMs} ms, \
              went={u.went}, reached={u.reached}, held={s.held}, left {u.left}, wait \
              {u.waited}, said {u.said}, cleaned={u.cleaned}: {shown.quote}" }

/-- A request's answer is true (`one_owner`): an attach whose daemon took its request and whose
session's running record the disk holds up past the begin fence's wait, a FIFO at the record's
temporary file, answers 124 once that wait has passed, on `start`'s line that the session did not
start, its first writes not on disk within it (`unsaved`), well before its wait for the socket; the
daemon, holding the name until the write is over, starts nothing and, once it can go on, since the
attach told how the request ended, leaves nothing of the session (`told_once`), the FIFO and its
log included, so that `wait` finds no session of the name, and ends (`untoldRequest`). It runs in
a directory of its own, beside the rest (`together`). -/
private def lateFirstAttachChecks (e : Env) : IO Unit := do
  let a ← e.apart "late-first-attach"
  let name := "lfat"
  let line := lateLine name
  let ((shown, ended), u) ←
    untoldRequest a "__daemon" name fun _ => do
        let client ← a.spawn #["attach", name]
        try
          let shown ← drainToEnd client.fd s!"the attach of {name} to end its output"
          pure
              ((String.fromUTF8? shown).getD "",
                ← client.awaitEnding s!"the attach of {name} to end")
        finally
          client.bye (sendDetach := false)
  a.endSessions
  expect
      (has shown line && ended == some (.exited 124) && u.waitedMs ≥ Linger.Session.Disk.waitMs &&
        u.waitedMs < Linger.App.client.socketWaitCapMs &&
        u.went &&
        u.left.isEmpty &&
        u.waited == some (Linger.Os.Answer.code .notFound) &&
        u.said.isNone &&
        u.cleaned)
      s!"an attach whose running record is not in place within the begin fence's wait answers \
        124, on start's line, that the session did not start, and its daemon starts nothing and, \
        the attach having told it, leaves nothing of the session, its log included \
        ({repr ended}, {u.waitedMs} ms, went={u.went}, left {u.left}, wait {u.waited}, said \
        {u.said}, cleaned={u.cleaned}: {shown.quote})"

/-- A request's report goes as its command does (`one_owner`): a start killed as it waits for a
daemon that took its request and hangs past its commit point, its session's running record held by
a FIFO, leaves nothing of its request once that daemon can go on, which starts nothing and removes
the report it wrote, which no command reads once its own is gone, and the request's wait lock,
which the kernel let go with the command, and, since nothing told how the request ended, keeps it,
in its log, once, and in its end record, which `wait` then tells (`untoldRequest`, `kept`). The
daemon is pinned as the start waits for it. It runs in a directory of its own, beside the rest
(`together`). -/
private def killedStartChecks (e : Env) : IO Unit := do
  let a ← e.apart "killed-start"
  let name := "kils"
  let ((killed, ended), u) ←
    untoldRequest a "__start" name fun pinned => do
        let client ← a.spawn #["start", name, "/bin/cat"]
        try
          -- the command holds its request's wait lock once its daemon runs
          if let some pid← requestDaemon a "__start" name then
            pinned.set (← Os.Shell.pin pid (a.owns pid))
          let killed := (← pinned.get).isSome && (← Os.Shell.signalChild client.pid 9)
          pure (killed, ← client.awaitEnding s!"the start of {name} to end once killed")
        finally
          client.bye (sendDetach := false)
  a.endSessions
  expect
      (killed && ended == some (.signaled 9) && u.went && kept a name u.left u.waited u.said &&
        u.cleaned)
      s!"a start killed as it waits for a daemon that took its request and hangs in its first \
        write leaves nothing of its request once the daemon can go on, which starts nothing and \
        keeps how the request ended, which nothing told, in its log, once, and in its end \
        record, which wait tells (killed={killed}, {repr ended}, went={u.went}, left {u.left}, \
        wait {u.waited}, said {u.said}, cleaned={u.cleaned})"

/-- A request's ending is told once (`told_once`): a start whose daemon ends before its commit
point, killed as it waits for the name's lock in the state directory, which another process holds,
as a daemon of another runtime directory that shares it does, answers 125, linger's own failure,
that the session did not start since its daemon ended first, quoting the last line of that daemon's
log, since nothing keeps that log once the request ended, each control of it a visible mark
(`plantedEnding`), and, having told it, leaves nothing of the session, its log and its locks
included (`Names.dropOwn`). The daemon, which holds the name's other lock as it waits
(`Paths.withSessionLockHeld`), so that a look among the holders of locks finds it
(`requestDaemon`), is stopped once its log says that it waits for its locks (`claimWaitLine`), so
that the line this adds to that log is its last, and killed once the lock is let go. It runs in a
directory of its own, beside the rest (`together`). -/
private def endedFirstChecks (e : Env) : IO Unit := do
  let a ← e.apart "ended-first"
  let name := "endf"
  IO.FS.createDirAll s!"{a.dir}/.locks"
  let lock ← Os.Shell.flock 0o600 s!"{a.dir}/.locks/{name}.lock"
  let held : Bool := lock ≥ 0
  let daemon ← IO.mkRef (none : Option UInt32)
  let planted ← IO.mkRef false
  let task ←
    try
      -- the command's wait, then only a hang
      let task ←
        IO.asTask
            (a.cliTimeout #["start", name, "/bin/cat"] (Linger.App.client.startWaitMs + hangMs))
            Task.Priority.dedicated
      if let some pid← requestDaemon a "__start" name then
        daemon.set (some pid)
        let waiting ←
          await s!"the log of {name} to show its daemon waiting for its locks"
              (return has (← a.log name) (Linger.Session.Shell.Daemon.claimWaitLine name))
        if
            waiting && (← a.signalOwn pid Os.Shell.sigstop) &&
              (← await s!"the daemon of {name} to stop" (stopped pid)) then
          plantLine a name
          planted.set true
      pure task
    finally
      if lock ≥ 0 then
        Os.Shell.close lock.toUInt64.toUInt32
      if let some pid← daemon.get then
        discard <| a.signalOwn pid Os.Shell.sigkill
  let started ← IO.ofExcept (← IO.wait task)
  let left ← nameFiles a name
  let logged ← System.FilePath.pathExists s!"{a.dir}/logs/{name}.log"
  for file in left do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  a.endSessions
  let err := (started.map (·.2.2)).getD ""
  let line := s!"linger: session '{name}' did not start: its daemon ended first {plantedEnding}"
  let wasPlanted ← planted.get
  expect
      (held && wasPlanted &&
        started.any
          (fun (rc, _, err) =>
            rc == Linger.Os.Answer.code .failed && has err line && !has err plantedLine) &&
        left.isEmpty &&
        !logged)
      s!"a start whose daemon ends before its commit point answers 125, that the session did not \
        start since its daemon ended first, quoting the last line of its log with each control a \
        visible mark, and leaves nothing of the session, its log and its locks included \
        (held={held}, planted={wasPlanted}, {started.map (·.1)}, left {left}, \
        logged={logged}: {err.quote})"

/-- Whether the end record of the name `name` in `a` says that its session runs, as the begin
fence writes it before the session's program starts (`Record.running`). -/
private def runsRecorded (a : Env) (name : String) : IO Bool := do
  let bytes ← (IO.FS.readBinFile s!"{a.dir}/{name}.end").toBaseIO
  return (bytes.toOption.bind fun b => Linger.Session.Record.decode b.toList) matches
      some (.running _)

/-- What a command whose daemon took its request and was killed before it said that its program
runs did and left: `run`, which runs the command, runs on a task of its own while the daemon it
began for a request of the name `name` in `a`, which runs `verb` (`requestDaemon`), takes the
request's ticket, at its commit point, past which its begin fence's write of the record that says
the session runs waits in its open of a FIFO at the record's temporary file, which nothing opens,
where the host tells what its threads wait in (`waitsInOpen`), within half the fence's wait; the
daemon is then stopped, and, since nothing holds a daemon between that record and its program's
start, this places the record itself, as that write would have (`runningBytes`), so that the
daemon leaves what one killed right after that write leaves, a record that says the session runs
and no checkpoint (`runsRecorded`); the line this adds to its log is then its last (`plantLine`),
and it is killed. What `run` gave; when the daemon was seen stopped, in ms from when the command
began, or `none` when it was not; whether the daemon, stopped, had left that record and no
checkpoint; the files of the name left once `run` ended (`nameFiles`), which then go; and whether
its log was left. -/
private def unsaidRequest {α : Type} (a : Env) (verb name : String) (run : IO α) :
    IO (α × Option Nat × Bool × List String × Bool) := do
  let fifo := s!"{a.dir}/{name}.end.tmp"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let begun ← Os.Shell.monotonicMs
  let task ← IO.asTask run Task.Priority.dedicated
  let daemon ← IO.mkRef (none : Option UInt32)
  let stop ← IO.mkRef (none : Option Nat)
  let unsaved ← IO.mkRef false
  try
    if let some pid← requestDaemon a verb name then
      daemon.set (some pid)
      let taken ←
        await s!"the daemon of {name} to take its request's ticket" do
            return !(← startFiles a name).any (·.endsWith ".ticket")
      -- a write in its open stays there, since nothing opens the FIFO
      if taken && (← waitsInOpen pid).isSome then
        discard <|
            waitFor (Linger.Session.Disk.waitMs / 2) (return (← waitsInOpen pid) == some true)
      if
          made.exitCode == 0 && taken && (← a.signalOwn pid Os.Shell.sigstop) &&
            (← await s!"the daemon of {name} to stop" (stopped pid)) then
        stop.set (some ((← Os.Shell.monotonicMs) - begun))
        IO.FS.writeBinFile s!"{a.dir}/{name}.end" (ByteArray.mk runningBytes.toArray)
        unsaved.set
            ((← runsRecorded a name) && !(← System.FilePath.pathExists s!"{a.dir}/{name}.ckpt"))
        plantLine a name
  finally
    if let some pid← daemon.get then
      discard <| a.signalOwn pid Os.Shell.sigkill
  let ran ← IO.ofExcept (← IO.wait task)
  let left ← nameFiles a name
  let logged ← System.FilePath.pathExists s!"{a.dir}/logs/{name}.log"
  for file in left do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  return (ran, ← stop.get, ← unsaved.get, left, logged)

/-- A request's ending is told once (`told_once`): a start whose daemon took its request, past its
commit point, and ends without a word, killed within the begin fence's wait, before it said that
its program runs, once the record that says the session runs is there (`unsaidRequest`), answers
125, linger's own failure, that its daemon ended without saying whether the
session started, quoting the last line of that daemon's log, since nothing keeps that log once the
request ended, each control of it a visible mark (`plantedEnding`), and, having told it, leaves
nothing of the session, which never ran, the record that says it runs, the FIFO, its log and its
locks included: the command puts the record back as the daemon's begin fence would have
(`putBackUnsaved`), and then drops the ID (`Names.dropOwn`). Each try runs in a directory of its
own, and one whose daemon told that its first writes were late before it was stopped is not judged
(`untoldTried`). -/
private def unsaidChecks (e : Env) : IO Unit := do
  let name := "unsd"
  let line :=
    s!"linger: session '{name}': its daemon ended without saying whether it started \
      {plantedEnding}"
  untoldTried e "unsaid"
      s!"a start whose daemon took its request and is killed before it said that its program \
        runs answers 125, that its daemon ended without saying whether the session started, \
        quoting the last line of its log with each control a visible mark, and leaves nothing of \
        the session, the record that says it runs, the FIFO and its log included"
      fun a => do
      -- the command's waits, then only a hang
      let (started, stopAt, unsaved, left, logged) ←
        unsaidRequest a "__start" name
            (a.cliTimeout #["start", name, "/bin/cat"]
              (Linger.App.client.startWaitMs + Linger.App.client.takenWaitMs + hangMs))
      a.endSessions
      let err := (started.map (·.2.2)).getD ""
      return {
          unjudged := if has err (lateLine name) then some toldLate else none
          ok :=
            stopAt.isSome && unsaved &&
              started.any
                (fun (rc, _, err) =>
                  rc == Linger.Os.Answer.code .failed && has err line && !has err plantedLine) &&
              left.isEmpty &&
              !logged
          found :=
            s!"{stopText stopAt}, unsaved={unsaved}, {started.map (·.1)}, left {left}, \
              logged={logged}: {err.quote}" }

/-- An attach's ending is told once (`told_once`), as a start's is (`unsaidChecks`): an attach
whose daemon took its request, past its commit point, and ends without a word, killed within the
begin fence's wait, before it said that its program runs, once the record that says the session
runs is there (`unsaidRequest`), answers 125 on start's line, that its
daemon ended without saying whether the session started, quoting the last line of that daemon's
log, each control of it a visible mark (`plantedEnding`), and leaves nothing of the session, which
never ran, the record that says it runs, the FIFO, its log and its locks included: the attach puts
the record back as the daemon's begin fence would have (`putBackUnsaved`) before it looks at the
name again, which then shows no session that ended (`lookAgain`), and drops the ID
(`Names.dropOwn`). Each try runs in a directory of its own, and one whose daemon told that its
first writes were late before it was stopped is not judged (`untoldTried`). -/
private def unsaidAttachChecks (e : Env) : IO Unit := do
  let name := "unsa"
  let line :=
    s!"linger: session '{name}': its daemon ended without saying whether it started \
      {plantedEnding}"
  untoldTried e "unsaid-attach"
      s!"an attach whose daemon took its request and is killed before it said that its program \
        runs answers 125 on start's line, that its daemon ended without saying whether the \
        session started, quoting the last line of its log with each control a visible mark, and \
        leaves nothing of the session, the record that says it runs, the FIFO and its log \
        included"
      fun a => do
      let attach : IO (String × Option Os.Shell.Reaped) := do
        let client ← a.spawn #["attach", name]
        try
          -- the attach's waits, then only a hang
          let shown ←
            drainToEnd client.fd s!"the attach of {name} to end its output"
                (Linger.App.client.socketWaitCapMs + Linger.App.client.takenWaitMs + hangMs)
          pure
              ((String.fromUTF8? shown).getD "",
                ← client.awaitEnding s!"the attach of {name} to end")
        finally
          client.bye (sendDetach := false)
      let ((shown, ended), stopAt, unsaved, left, logged) ← unsaidRequest a "__daemon" name attach
      a.endSessions
      return {
          unjudged := if has shown (lateLine name) then some toldLate else none
          ok :=
            stopAt.isSome && unsaved &&
              ended == some (.exited (Linger.Os.Answer.code .failed).toUInt8) &&
              has shown line &&
              !has shown plantedLine &&
              left.isEmpty &&
              !logged
          found :=
            s!"{stopText stopAt}, unsaved={unsaved}, {repr ended}, left {left}, \
              logged={logged}: {shown.quote}" }

/-- A request's report goes as its command does (`one_owner`): a resume killed as it waits for its
daemon, which the name's checkpoint, a FIFO, holds before its commit point, leaves nothing of its
request once that daemon goes on: the daemon takes the ticket the command left, resumes the
session and removes the report that its program runs, which no command reads once its own is gone,
and the request's wait lock, which the kernel let go with the command, as soon as it wrote the
report, while the session runs (`settle`). It runs in a directory of its own, beside the rest
(`together`). -/
private def killedResumeChecks (e : Env) : IO Unit := do
  let a ← e.apart "killed-resume"
  let name := "kilr"
  let fifo := s!"{a.dir}/{name}.ckpt"
  let source := s!"{a.dir}/{name}.src"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let fed ← IO.mkRef (none : Option UInt32)
  let (killed, ended) ←
    try
      let client ← a.spawn #["resume", name]
      try
        -- the command holds its request's wait lock once its daemon runs
        let running := (← requestDaemon a "__resume" name).isSome
        let killed := running && (← Os.Shell.signalChild client.pid 9)
        pure (killed, ← client.awaitEnding s!"the resume of {name} to end once killed")
      finally
        client.bye (sendDetach := false)
    finally
      fed.set (← feedFifo source fifo)
  -- a daemon answers info only once it has said that its program runs
  let resumed ←
    await s!"the session {name} to run" do
        return (← a.info name "pid").isSome
  let left ← startFiles a name
  let fedRc ← fed.get
  a.endSessions
  for file in [source, fifo] do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  expect
      (made.exitCode == 0 && killed && ended == some (.signaled 9) && fedRc == some 0 && resumed &&
        left.isEmpty)
      s!"a resume killed as it waits for a daemon that has not reached its commit point leaves \
        nothing of its request once that daemon resumes the session, as it runs (killed={killed}, \
        {repr ended}, fed={fedRc}, resumed={resumed}, left {left})"

/-- An attach whose daemon ran its session to its end before the attach looked again shows the
screen the session's program left and says how it ended, as an attach to an ended session does,
answering its program's status, and not `start`'s line that its daemon ended without saying
whether it started: a daemon reports no session it started, and the attach looks at the name once
more (`connectUpsert`). The attach is stopped once its daemon runs, which blocks on the name's
checkpoint, a FIFO, and goes on once that daemon has resumed the session, whose program, the
attach's `SHELL`, prints and exits 3, and has ended. It runs in a directory of its own, beside the
rest (`together`). -/
private def attachEndedChecks (e : Env) : IO Unit := do
  let a ← e.apart "attach-ended"
  let name := "atse"
  let fifo := s!"{a.dir}/{name}.ckpt"
  let source := s!"{a.dir}/{name}.src"
  let shell := s!"{a.dir}/quick.sh"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  -- the marker is an expansion, so only the program's output, not an echo, can show it
  IO.FS.writeFile shell s!"#!/bin/sh\nprintf '{name}-%s' $((6*7))\nexit 3\n"
  Os.Shell.chmod shell 0o755
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let out ← IO.mkRef ByteArray.empty
  let client ← a.spawnEnv #[s!"SHELL={shell}"] #["attach", name]
  let (found, held, fed, ended, showed, ending) ←
    try
      let daemon ← attachDaemon a name
      let (held, fed, ended) ←
        whileStopped client do
            let fed ← feedFifo source fifo
            let some pid := daemon | return (fed, false)
            let ended ←
              await s!"the daemon of {name} to end and let the name go" do
                  return (← hasEnded pid) && (← lockFree s!"{a.dir}/{name}.lock")
            return (fed, ended)
      let showed ←
        client.awaitText out (hasText · s!"{name}-42") (what :=
            s!"the attach of {name} to show the screen its session's program left")
      if showed then
        client.detach
      let rest ← drainToEnd client.fd s!"the attach of {name} to end its output"
      out.modify (· ++ rest)
      pure
          (daemon.isSome, held, fed, ended, showed,
            ← client.awaitEnding s!"the attach of {name} to end")
    finally
      client.bye (sendDetach := false)
  let told := (String.fromUTF8? (← out.get)).getD ""
  for file in [fifo, source, shell] do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  a.endSessions
  expect
      (made.exitCode == 0 && found && held && fed == some 0 && ended && showed &&
        has told s!"session '{name}' ended (status 3)" &&
        !has told "without saying" &&
        ending == some (.exited 3))
      s!"an attach whose daemon ran its session to its end before the attach looked again shows \
        the screen its program left and says how it ended, answering its status, not start's line \
        ({repr ending}, daemon found={found}, stopped={held}, fed={fed}, ended={ended}: \
        {told.quote})"

/-- What an attach of `name` in `a` left of the request of the daemon it began, once it reached the
daemon of a session `start` began after its own daemon had ended: the attach is stopped once its
daemon runs, with the name's checkpoint a FIFO, `finish` ends that daemon, given its pid and the
FIFO, and once it has ended and let the name go, the FIFO goes and `start` starts the session,
whose program prints, before the attach goes on and attaches to it. Whether each step came, the
attach then detached, exiting 0, what each step gave, and the files of the name's requests
(`startFiles`) while the attach was attached and once it had ended. -/
private def overtakenAttach (a : Env) (name : String) (finish : UInt32 → String → IO Unit) :
    IO (Bool × String × List String × List String) := do
  let fifo := s!"{a.dir}/{name}.ckpt"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let client ← a.spawn #["attach", name]
  try
    let daemon ← attachDaemon a name
    let (held, gone, started) ←
      whileStopped client do
          let some pid := daemon | return (false, false)
          finish pid fifo
          let gone ←
            await s!"the daemon of {name} to end and let the name go" do
                return (← hasEnded pid) && (← lockFree s!"{a.dir}/{name}.lock")
          try
            IO.FS.removeFile fifo
          catch _ =>
            pure ()
          -- the marker is an expansion, so only the program's output, not an echo, can show it
          let (rc, _, _) ←
            a.cli #["start", name, "/bin/sh", "-c", s!"printf '{name}-%s' $((6*7)); exec sleep 600"]
          return (gone, rc == 0)
    let showed ← client.awaitNeedle s!"{name}-42"
    let attached ← startFiles a name
    if showed then
      client.detach
    discard <| drainToEnd client.fd s!"the attach of {name} to end its output"
    let ending ← client.awaitEnding s!"the attach of {name} to end"
    pure
        (made.exitCode == 0 && daemon.isSome && held && gone && started && showed &&
            ending == some (.exited 0),
          s!"fifo={made.exitCode}, daemon={daemon}, stopped={held}, gone={gone}, \
            started={started}, showed={showed}, {repr ending}",
          attached, ← startFiles a name)
  finally
    client.bye (sendDetach := false)
    try
      IO.FS.removeFile fifo
    catch _ =>
      pure ()

/-- The reports the daemons of the requests of the name `name` in `a` wrote, by their names in the
logs directory: the files of its requests (`startFiles`) but their tickets, wait locks and
temporary siblings, which a daemon renames onto a report whole (`writeReport`). -/
private def reportsOf (a : Env) (name : String) : IO (List String) := do
  return (← startFiles a name).filter fun file =>
      !(file.endsWith ".ticket" || file.endsWith ".wait" || file.endsWith ".tmp")

/-- An attach that reaches a daemon another command began once the daemon it began has ended leaves
nothing of its own request in the logs directory, as it attaches and after it detaches: the ticket
of a daemon killed before its commit point, which it takes, and the report of one that refused and
was killed before it could take that report back, which it removes, since nothing else reads them
(`awaitReport`). The attach is stopped once its daemon runs, blocked on the name's checkpoint, a
FIFO, and that daemon is killed, or fed no bytes, which do not decode, so that it refuses them and
reports it, and then, as it waits for the stopped attach to take that report (`reportTaken`),
killed through its pin, so that its report stays once it ended, which a daemon that ends by itself
never leaves there, having taken it back (`overtakenAttach`). It runs in a directory of its own,
beside the rest (`together`). -/
private def attachOvertakenChecks (e : Env) : IO Unit := do
  let a ← e.apart "attach-overtaken"
  let (killedRan, killedSteps, killedAttached, killedAfter) ←
    overtakenAttach a "atsk" fun pid _ =>
        discard <| Os.Shell.withPin pid (a.owns pid) (·.signal Os.Shell.sigkill)
  -- whether the refusing daemon was killed through its pin and ended, and the reports left once it
  -- had, before the attach goes on
  let refusal ← IO.mkRef (false, ([] : List String))
  let (refusedRan, refusedSteps, refusedAttached, refusedAfter) ←
    overtakenAttach a "atsr" fun pid fifo => do
        discard <| feedFifo "/dev/null" fifo
        let wrote ←
          await "the daemon of atsr to report its refusal" (return !(← reportsOf a "atsr").isEmpty)
        let killed ←
          if wrote then
            pure <|
                (←
                      Os.Shell.withPin pid (a.owns pid) fun held =>
                          signalEnds held Os.Shell.sigkill
                            "the daemon of atsr, killed, to end").getD
                  false
          else
            pure false
        refusal.set (killed, ← reportsOf a "atsr")
  let (refusedKilled, refusedLeft) ← refusal.get
  a.endSessions
  expect
      (killedRan && refusedRan && refusedKilled && refusedLeft.length == 1 &&
        killedAttached.isEmpty &&
        killedAfter.isEmpty &&
        refusedAttached.isEmpty &&
        refusedAfter.isEmpty)
      s!"an attach that reaches another command's daemon once its own daemon has ended leaves \
        nothing of its request in the logs directory, as it attaches and after: the ticket of a \
        daemon killed before its commit point and the report of one that refused and was killed \
        before it took that report back (killed: ran={killedRan}, left {killedAttached} attached, \
        {killedAfter} after; refused: ran={refusedRan}, killed={refusedKilled}, reports \
        {refusedLeft} once it ended, left {refusedAttached} attached, {refusedAfter} after; \
        killed: {killedSteps}; refused: {refusedSteps})"

/-- What an attach of `name` in `a` did and left once the daemon it began refused, and took its
report back, while the attach was held in its look at that report past its whole wait, and then
the daemon of a session `start` began answered the name. A FIFO takes the place of the attach's
report, so that the attach's next look opens it and waits there, between its look at the name's
socket and its look at the report, where a stop can hold it (`overtakenAttach`); a feeder holds
the FIFO's other end and says so. The attach's daemon, blocked on the name's checkpoint, another
FIFO, is then fed no bytes, which do not decode, so that it refuses them, saying so in its log,
and writes its report onto the report's name; the attach, held, holds the request's wait lock, so
that the daemon leaves the report for it as long as the attach waits, and then takes it back, and
ends (`reportTaken`). The checkpoint goes and `start` starts the session, whose program prints;
only then does the feeder go on, and, finding no report to give the attach, it ends, exiting 3, so
that the attach's look finds none, and its next finds that session. Whether each step came, the
attach then detached, exiting 0, the log saying the refusal once, what each step gave, and the
files of the name's requests (`startFiles`) while the attach was attached and once it had
ended. -/
private def heldReportAttach (a : Env) (name : String) :
    IO (Bool × String × List String × List String) := do
  let fifo := s!"{a.dir}/{name}.ckpt"
  let opened := s!"{a.dir}/{name}.opened"
  let gate := s!"{a.dir}/{name}.gate"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let gated ← IO.Process.output { cmd := "mkfifo", args := #[gate] }
  let fifos := s!"fifos={made.exitCode},{gated.exitCode}"
  let client ← a.spawn #["attach", name]
  try
    let some report ← requestOf a name | return (false, s!"{fifos}, no request", [], [])
    let path := s!"{a.dir}/logs/{report}"
    let daemon ← daemonAt report
    let planted ← IO.Process.output { cmd := "mkfifo", args := #[path] }
    -- once the gate opens, the feeder gives the attach the report that is there, if any, and
    -- exits 3 where none is
    let feeder ←
      launch <|
          IO.Process.spawn
            { cmd := "/bin/sh",
              args :=
                #["-c",
                  "exec 3>\"$1\"; : >\"$2\"; read go <\"$3\"; [ -e \"$1\" ] || exit 3; \
                    exec cat \"$1\" >&3",
                  "sh", path, opened, gate],
              stdin := .null, stdout := .null, stderr := .null }
    let gave ← IO.mkRef (none : Option UInt32)
    let steps : IO (Bool × Option UInt32 × Bool × Bool × Option UInt32) := do
      let held ←
        await s!"the attach of {name} to open its report" (System.FilePath.pathExists opened)
      let some pid := daemon | return (held, none, false, false, none)
      let fed ← feedFifo "/dev/null" fifo
      -- the daemon leaves its report while the attach waits, at most the attach's whole wait,
      -- and then takes it back and ends
      let gone ←
        await s!"the daemon of {name} to end and let the name go" (ms :=
            Linger.App.client.socketWaitCapMs + Linger.App.client.takenWaitMs + hangMs) do
            return (← hasEnded pid) && (← lockFree s!"{a.dir}/{name}.lock")
      try
        IO.FS.removeFile fifo
      catch _ =>
        pure ()
      let (rc, _, _) ←
        a.cli #["start", name, "/bin/sh", "-c", s!"printf '{name}-%s' $((6*7)); exec sleep 600"]
      return (held, fed, gone, rc == 0, ← feedFifo "/dev/null" gate)
    let (held, fed, gone, started, released) ←
      try
        steps
      finally
        gave.set (← waitOrKill feeder hangMs)
    let showed ← client.awaitNeedle s!"{name}-42"
    let attached ← startFiles a name
    if showed then
      client.detach
    discard <| drainToEnd client.fd s!"the attach of {name} to end its output"
    let ending ← client.awaitEnding s!"the attach of {name} to end"
    let gave ← gave.get
    -- the daemon said why it refused, once, and the feeder found no report: the daemon took it
    -- back
    let log ← a.log name
    let refusals := (log.splitOn "is damaged and does not decode").length - 1
    let said := refusals == 1 && has log s!"linger: session '{name}': its checkpoint "
    let feeds := [fed, released].all (· == some 0) && gave == some 3
    pure
        ([made, gated, planted].all (·.exitCode == 0) && daemon.isSome && held && gone && started &&
            feeds &&
            said &&
            showed &&
            ending == some (.exited 0),
          s!"{fifos},{planted.exitCode}, daemon={daemon}, held={held}, fed={fed}, gone={gone}, \
            started={started}, released={released}, gave={gave}, refusals={refusals}, \
            said={said}, showed={showed}, {repr ending}",
          attached, ← startFiles a name)
  finally
    client.bye (sendDetach := false)
    for file in [fifo, opened, gate] do
      try
        IO.FS.removeFile file
      catch _ =>
        pure ()

/-- A request's ending is told once (`told_once`): an attach held in its look at the report of the
daemon it began past its whole wait, while that daemon refuses the name's checkpoint, which does not
decode, finds no report once its look goes on, since the daemon, which left its report for the
attach as long as the attach waited, took it back and ended, keeping how the request ended, its
refusal, said once in its log (`reportTaken`); the attach then attaches to the session `start`
began since, which answers the name, as it does when it looks at the name's socket first
(`attachOvertakenChecks`), exits 0 once it detaches, and leaves nothing of its request in the logs
directory, as it attaches and after. The attach is held in its look at the report, which a FIFO
takes the place of, until the session runs (`heldReportAttach`). It runs in a directory of its
own, beside the rest (`together`). -/
private def attachReadChecks (e : Env) : IO Unit := do
  let a ← e.apart "attach-read"
  let (ran, steps, attached, after) ← heldReportAttach a "atrr"
  a.endSessions
  expect (ran && attached.isEmpty && after.isEmpty)
      s!"an attach held in its look at its daemon's report past its whole wait, while that daemon \
        refuses the checkpoint, finds no report, since the daemon took it back once the wait was \
        over, saying its refusal once in its log, and then attaches to the session start began \
        since, exits 0 and leaves nothing of its request in the logs directory, as it attaches and \
        after ({steps}; left {attached} attached, {after} after)"

/-- Listen at `path` on a task of its own and hang up on every connection at once, as a daemon that
ends hangs up on those it has not answered, until `stop` is set, or until `Wait.heldNameMs` and
the hang guard have passed: the task gives how many it hung up on. The listener closes as the task
ends, and its path stays. -/
private def hangingUp (path : String) (stop : IO.Ref Bool) : IO (Task (Except IO.Error Nat)) := do
  let lfd ← Os.Shell.unixListen path
  Os.Shell.setNonblock lfd
  let serve : IO Nat := do
    try
      let deadline := (← Os.Shell.monotonicMs) + Linger.App.client.heldNameMs + hangMs
      let mut closed := 0
      while !(← stop.get) && (← Os.Shell.monotonicMs) < deadline do
        if let some fd← acceptWithin lfd 100 then
          Os.Shell.close fd
          closed := closed + 1
      return closed
    finally
      Os.Shell.close lfd
  serve.asTask .dedicated

/-- An attach that gives up on a name held past `Wait.heldNameMs` takes the ticket of the daemon it
began as it answers, so that the daemon, which has not reached its commit point by then, starts
nothing once it could, and no session appears after the answer (`cmdAttach`). The daemon holds the
name while it reads the name's checkpoint, a FIFO, which a feeder opens once the daemon does,
past its look at the name's socket, and fills only once the attach has answered; while it reads, a
listener at the name's socket hangs up on every connection, as an ending daemon hangs up on those
it has not answered (`hangingUp`). It runs in a directory of its own, beside the rest
(`together`). -/
private def attachGaveUpChecks (e : Env) : IO Unit := do
  let a ← e.apart "attach-gave-up"
  let name := "atsg"
  let fifo := s!"{a.dir}/{name}.ckpt"
  let socket := s!"{a.dir}/{name}.sock"
  let source := s!"{a.dir}/{name}.src"
  let opened := s!"{a.dir}/{name}.opened"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  -- it opens the FIFO, which it can once the daemon opens it to read it, says so, and fills it
  -- once it reads a line
  let feeder ←
    launch <|
        IO.Process.spawn
          { cmd := "sh",
            args :=
              #["-c", s!"exec 3>'{fifo}'; : >'{opened}'; read -r go; exec cat '{source}' >&3"],
            stdin := .piped, stdout := .null, stderr := .null }
  let (gate, feed) ← feeder.takeStdin
  let client ← a.spawn #["attach", name]
  let stop ← IO.mkRef false
  let listener ← IO.mkRef (none : Option (Task (Except IO.Error Nat)))
  let fed ← IO.mkRef (none : Option UInt32)
  let (daemon, reading, told, ending, hungUp) ←
    try
      let daemon ← attachDaemon a name
      let reading ←
        await s!"the daemon of {name} to open its checkpoint" (System.FilePath.pathExists opened)
      if reading then
        listener.set (some (← hangingUp socket stop))
      -- the attach's give-up, then only a hang
      let shown ←
        drainToEnd client.fd s!"the attach of {name} to give up"
            (Linger.App.client.heldNameMs + hangMs)
      let ending ← client.awaitEnding s!"the attach of {name} to end"
      stop.set true
      let hungUp ←
        match ← listener.get with
        | some task =>
          pure ((← IO.wait task).toOption.getD 0)
        | none =>
          pure 0
      pure (daemon, reading, (String.fromUTF8? shown).getD "", ending, hungUp)
    finally
      stop.set true
      if let some task← listener.get then
        discard <| IO.wait task
      client.bye (sendDetach := false)
      try
        IO.FS.removeFile socket
      catch _ =>
        pure ()
      -- the listener gone, the daemon may go on
      try
        gate.putStr "go\n"
        gate.flush
      catch _ =>
        pure ()
      fed.set (← waitOrKill feed hangMs)
  let ended ←
    match daemon with
    | some pid =>
      endedUnheard pid socket
    | none =>
      pure false
  let listened := (← a.dirNames ".sock").contains s!"{name}.sock"
  let freed ← await s!"the lock of {name} to be free" (lockFree s!"{a.dir}/{name}.lock")
  let left ← startFiles a name
  for file in [fifo, source, opened] do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  a.endSessions
  expect
      (made.exitCode == 0 && daemon.isSome && reading && ending == some (.exited 1) && hungUp > 0 &&
        (← fed.get) == some 0 &&
        ended &&
        !listened &&
        freed &&
        left.isEmpty)
      s!"an attach that gives up on a name held past {Linger.App.client.heldNameMs / 1000} s \
        takes its daemon's ticket as it answers, so that the daemon starts nothing once it could \
        ({repr ending}, hung up on {hungUp}, fed={← fed.get}, daemon ended={ended}, \
        listened={listened}, left {left}: {told.quote})"

/-- An attach whose wait for the daemon it began fails takes that daemon's ticket as it fails, so
that the daemon, which has not reached its commit point by then, starts nothing once it could, and
no session appears after the failure (`cmdAttach`): the daemon holds the name while it reads the
name's checkpoint, a FIFO, and a directory where it would report, which the attach cannot read,
fails the attach's wait. It runs in a directory of its own, beside the rest (`together`). -/
private def attachThrewChecks (e : Env) : IO Unit := do
  let a ← e.apart "attach-threw"
  let name := "atst"
  let fifo := s!"{a.dir}/{name}.ckpt"
  let socket := s!"{a.dir}/{name}.sock"
  let source := s!"{a.dir}/{name}.src"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  let client ← a.spawn #["attach", name]
  let blocked ← IO.mkRef (none : Option String)
  let (daemon, told, ending) ←
    try
      let report ← requestOf a name
      let daemon ←
        match report with
        | some report =>
          daemonAt report
        | none =>
          pure none
      -- a report the attach cannot read
      if let some report := report then
        IO.FS.createDir s!"{a.dir}/logs/{report}"
        blocked.set (some s!"{a.dir}/logs/{report}")
      let shown ← drainToEnd client.fd s!"the attach of {name} to fail"
      pure
          (daemon, (String.fromUTF8? shown).getD "",
            ← client.awaitEnding s!"the attach of {name} to end")
    finally
      client.bye (sendDetach := false)
  let fed ← feedFifo source fifo
  let ended ←
    match daemon with
    | some pid =>
      endedUnheard pid socket
    | none =>
      pure false
  let listened := (← a.dirNames ".sock").contains s!"{name}.sock"
  let freed ← await s!"the lock of {name} to be free" (lockFree s!"{a.dir}/{name}.lock")
  if let some dir← blocked.get then
    IO.FS.removeDir dir
  let left ← startFiles a name
  for file in [fifo, source] do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  a.endSessions
  expect
      (made.exitCode == 0 && daemon.isSome && (← blocked.get).isSome &&
        ending == some (.exited 1) &&
        has told "linger: " &&
        fed == some 0 &&
        ended &&
        !listened &&
        freed &&
        left.isEmpty)
      s!"an attach whose wait for its daemon fails takes the daemon's ticket as it fails, so that \
        the daemon starts nothing once it could ({repr ending}, fed={fed}, daemon \
        ended={ended}, listened={listened}, left {left}: {told.quote})"

/-- What linger says on standard error of a checkpoint at `path` it loads no session of `name`
from, of what its read found, as the command line renders the line (`Client.Policy.unloaded`,
`Cli.render`). -/
private def unloadedSaid (name path : String) (read : Os.Found ByteArray) : String :=
  Linger.App.cli.render { text := Linger.App.client.unloaded .checkpoint name path read }

/-- A checkpoint whose bytes do not decode is never taken for no checkpoint: `resume`, `start` and
`attach` refuse it, start nothing, leave the file as it is and say why, on the one line
`Client.Policy.unloaded` gives, which never tells the person to discard it: that it is damaged and
does not decode, or, of one whose header names a format past this linger's, that a newer linger
wrote it, which reads it; and `kill` still discards it. The damage is what a crash or a failing
disk leaves at a saved session's path: an empty file, the session's own checkpoint cut short, and
a body that runs off its end behind a valid tag. That last one is deterministic: written with
`Checkpoint.magic`, it passes the version gate, 80 and 24 read back as the geometry, and the
grid's length is an `rNat` over a run of 0xFF, all continuation bytes, which runs off the end. A
checkpoint no read can read, a link to itself (`ELOOP`), is never taken for no checkpoint either:
the three commands refuse it, answering `failed`, saying that it could not be read, in the
system's words, and leave the link as it is (`unreadableChecks`). -/
private def damagedChecks (e : Env) : IO Unit := do
  let name := "damaged"
  let path := s!"{e.dir}/{name}.ckpt"
  -- a saved session: its daemon saves its boot at its first tick, and then crashes
  e.typeIn name #["true"]
  let saved ←
    await s!"the checkpoint of {name} to load" do
        match ← (IO.FS.readBinFile path).toBaseIO with
        | .ok bytes =>
          return (Linger.Session.Checkpoint.loadBytes bytes).isSome
        | .error _ =>
          return false
  unless saved && (← e.crashDaemon name) do
    throw (IO.userError s!"no saved session '{name}' to damage")
  let real ← IO.FS.readBinFile path
  let corrupt := Linger.Session.Checkpoint.magic ++ [80, 24] ++ List.replicate 198 (0xFF : UInt8)
  let newer :=
    Linger.Session.Checkpoint.header (Linger.Session.Checkpoint.version + 1) ++
      real.data.toList.drop 5
  for (what, bytes) in
    [("an empty checkpoint", ByteArray.empty),
      ("a checkpoint cut short", real.extract 0 (real.size / 2)),
      ("a checkpoint whose body runs off its end", ByteArray.mk corrupt.toArray),
      ("a checkpoint a newer linger wrote", ByteArray.mk newer.toArray)] do
    -- what a command that started nothing leaves: the file as it was, and no daemon answering;
    -- the crashed daemon's socket stays, as a crash leaves it
    let untouched : IO Bool := do
      let kept ← (IO.FS.readBinFile path).toBaseIO
      return kept.toOption.map (·.toList) == some bytes.toList && (← e.info name "pid").isNone
    IO.FS.writeBinFile path bytes
    let said := unloadedSaid name path (.found bytes)
    let (rc, _, err) ← e.cli #["resume", name]
    expect (rc == 1 && err == said && !has err "kill" && (← untouched))
        s!"resume refuses {what}, says why, starts nothing and keeps it (rc={rc}, {err})"
    -- nothing resumes such a checkpoint, so `start` says why, on the line `resume` refuses it
    -- with, never that an attach resumes it or that the file should go
    let (startRc, _, startErr) ← e.cli #["start", name, "/bin/sh"]
    expect (startRc == 1 && startErr == said && (← untouched))
        s!"start refuses {what}, says why as resume says it, and keeps it (rc={startRc}, \
          {startErr})"
    let client ← e.spawn #["attach", name]
    let shown ← IO.mkRef ByteArray.empty
    let told ← client.awaitText shown (hasText · (said.dropPrefix "linger: ").copy.trimAscii.copy)
    let attachRc ← client.awaitExit
    client.bye (sendDetach := false)
    let kept ← untouched
    -- a session that started over the file is ended before the next file is written
    if (← e.info name "pid").isSome then
      e.killAll #[name]
    expect (told && attachRc == 1 && kept)
        s!"attach refuses {what}, says why, starts nothing and keeps it (rc={attachRc})"
  let (killRc, _, _) ← e.cli #["kill", name]
  expect (killRc == 0 && !(← System.FilePath.pathExists path))
      s!"kill discards a checkpoint that does not decode (rc={killRc})"

/-- A saved session's checkpoint that no read can read, a link to itself, at its path, which the
system says is there (`ELOOP`): `resume`, `start` and `attach` refuse it, start nothing, answer
`failed` and say, on one line, that it could not be read, in the system's words, in the words of
`Client.Policy.unloaded`, and leave the link as it is. -/
private def unreadableChecks (e : Env) : IO Unit := do
  let name := "unreadable"
  let path := s!"{e.dir}/{name}.ckpt"
  let made ← IO.Process.output { cmd := "ln", args := #["-s", s!"{name}.ckpt", path] }
  unless made.exitCode == 0 do
    throw (IO.userError s!"ln -s {name}.ckpt {path}: {made.stderr}")
  try
    let (before, after) :=
      match (unloadedSaid name path (.failed "@why@")).splitOn "@why@" with
      | [before, after] => (before, after)
      | _ => ("", "")
    let saysOne (err : String) : Bool :=
      !before.isEmpty && err.startsWith before && err.endsWith after &&
        err.length > before.length + after.length &&
        (err.splitOn "\n").length == 2
    let untouched : IO Bool := do
      let link ← IO.Process.output { cmd := "readlink", args := #[path] }
      return link.stdout == s!"{name}.ckpt\n" && (← e.info name "pid").isNone
    let failed := Linger.Os.Answer.code .failed
    let (rc, _, err) ← e.cli #["resume", name]
    expect (rc == failed && saysOne err && (← untouched))
        s!"resume refuses a checkpoint no read can read, says why on one line, starts nothing and \
          keeps it (rc={rc}, {escapedText err})"
    let (startRc, _, startErr) ← e.cli #["start", name, "/bin/sh"]
    expect (startRc == failed && startErr == err && (← untouched))
        s!"start refuses a checkpoint no read can read as resume does, and keeps it \
          (rc={startRc}, {escapedText startErr})"
    let client ← e.spawn #["attach", name]
    let shown ← IO.mkRef ByteArray.empty
    let told ← client.awaitText shown (hasText · (before.dropPrefix "linger: ").copy)
    let attachRc ← client.awaitExit
    client.bye (sendDetach := false)
    let kept ← untouched
    if (← e.info name "pid").isSome then
      e.killAll #[name]
    expect (told && attachRc == Int64.ofNat failed.toNat && kept)
        s!"attach refuses a checkpoint no read can read, says why, starts nothing and keeps it \
          (rc={attachRc})"
  finally
    try
      IO.FS.removeFile path
    catch _ =>
      pure ()

/-- The last generation the screen of the checkpoint at `path` shows, a line `GEN-<n>` the
session printed, or `none` when the file does not decode or shows none. -/
private def savedDescription (path : String) : IO (Option String) := do
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes =>
    return (Linger.Session.Checkpoint.loadBytes bytes).bind fun ck =>
        ((lines
                ((String.fromUTF8? (ByteArray.mk (Terminal.Render.screenText ck.vt).toArray)).getD
                  "")).filterMap
            fun line =>
            if line.startsWith "GEN-" && ((line.drop 4).toString.toNat?).isSome then
              some (line.drop 4).toString
            else none).getLast?
  | .error _ =>
    return none

/-- What an attach of a session whose checkpoint cannot be read showed (`readFailRun`). -/
structure ReadFail where
  /-- A resume said why at once, and the attach the same, both answering 125, linger's own
  failure, its daemon logged the failure, and nothing listens for the session. -/
  held : Bool
  /-- What the resume and the attach exited with, for a label. -/
  seen : String
  /-- How long the attach took to give up, in milliseconds from its spawn. -/
  ms : Nat

/-- Resume, and then attach, a session whose checkpoint exists but cannot be read, which is not
taken for no checkpoint: the resume says why at once, and the attach's daemon reports why and
exits, so the client says it once that daemon has reported, long before its wait's 30 s cap, a
claim about time that the perf suite reports. -/
def readFailRun (e : Env) (cols rows : UInt32) : IO ReadFail := do
  let readPath := s!"{e.dir}/read-fail.ckpt"
  IO.FS.createDirAll readPath
  let readResume ← e.cliTimeout #["resume", "read-fail"]
  let readStart ← Os.Shell.monotonicMs
  let reader ← e.spawn #["attach", "read-fail"] cols rows
  let readOut ← IO.mkRef ByteArray.empty
  -- the line both say, `Client.Policy.unloaded`'s, but for the system's words, which a check
  -- cannot know beforehand
  let (before, after) :=
    match (unloadedSaid "read-fail" readPath (.failed "@why@")).splitOn "@why@" with
    | [before, after] => (before, after)
    | _ => ("", "")
  let shown := (before.dropPrefix "linger: ").copy
  let gaveUp ←
    reader.awaitText readOut (hasText · shown) (what := "the attach of read-fail to say why")
  let ms := (← Os.Shell.monotonicMs) - readStart
  let readRc ← reader.awaitExit "the attach of read-fail to exit"
  reader.bye (sendDetach := false)
  let readSockets ← e.dirNames ".sock"
  -- the daemon tells the attach why before its log says it
  discard <| await "the log of read-fail to say why" (return has (← e.log "read-fail") shown)
  let readLog ← e.log "read-fail"
  e.killAll #["read-fail"]
  IO.FS.removeDirAll readPath
  let held :=
    readResume.any
        (fun (rc, _, err) =>
          rc == 125 && !shown.isEmpty && err.startsWith before && err.endsWith after &&
            err.length > before.length + after.length) &&
      gaveUp &&
      readRc == 125 &&
      has readLog shown &&
      !readSockets.contains "read-fail.sock"
  return { held, seen := s!"{readResume.map (·.1)}, {readRc}", ms }

/-- How long `soon` aims a kill at a save before the kill lands anyway: the save may be done
before the first look, and a kill anywhere leaves a checkpoint whole, so a miss costs this
window and changes no verdict. -/
private def aimMs : Nat := 15000

/-- Whether `p` holds within `ms`, looked at every millisecond: a kill that must land inside a
save cannot wait out `waitFor`'s 50 ms between looks. -/
private def soon (ms : Nat) (p : IO Bool) : IO Bool := do
  let deadline := (← Os.Shell.monotonicMs) + ms
  repeat
    if ← p then
      return true
    unless ← Os.Shell.nap deadline 1 do
      return ← p
  return false

/-- A crash while the daemon saves leaves the previous checkpoint or the new one at the path,
whole, and an end record that decodes (`Disk.Durable`, whose flushes only a power cut could
test, which no suite makes). Each save is the one a last detach asks for once the description
changed. The daemon is killed with SIGKILL while a FIFO at the temporary sibling holds a save
open before it writes a byte, and then, over a checkpoint of a full history ring, at three points
of a save: just after it is asked for, once its temporary sibling appears, and once the new
checkpoint is in place, when only the directory's flush may remain. -/
private def durableChecks (e : Env) : IO Unit := do
  let name := "durable"
  let path := s!"{e.dir}/{name}.ckpt"
  let tmp := path ++ ".tmp"
  -- attach, print the generation, and detach: the last detach asks for a save
  let askSave (gen : Nat) : IO Unit := do
    let client ← e.spawn #["attach", name]
    let _ ← e.awaitClients name 1
    client.type s!"echo GEN-$(({gen}+0))\r"
    let _ ← client.awaitNeedle s!"GEN-{gen}"
    client.detach
    client.bye (sendDetach := false)
  let recordDecodes : IO Bool := do
    match ← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO with
    | .ok bytes =>
      return (Linger.Session.Record.decode bytes.toList).isSome
    | .error _ =>
      return false
  e.typeIn name #["true"]
  askSave 1
  let first ←
    await s!"the checkpoint of {name} to hold generation 1"
        (return (← savedDescription path) == some "1")
  let made ← IO.Process.output { cmd := "mkfifo", args := #[tmp] }
  askSave 2
  -- the save waits to open the FIFO, off the daemon's loop, so the daemon still answers
  let answered ← e.awaitClients name 0
  let crashed ← e.crashDaemon name
  IO.FS.removeFile tmp
  expect
      (first && made.exitCode == 0 && answered && crashed &&
        (← savedDescription path) == some "1" &&
        (← recordDecodes))
      "a crash while a save waits to write leaves the previous checkpoint whole, and the daemon \
        answers meanwhile"
  -- a full history ring of varied text, so that a save takes a while to write and flush
  e.typeIn name
      #["awk 'BEGIN { for (i = 0; i < 12000; i++) { s = \"\"; for (j = 0; j < 7; j++) s = s sprintf(\"%09d \", 7 * i + j); print s } }'; echo DURABLE-$((40+2))"]
  let filled ←
    await s!"a capture of {name} to show DURABLE-42"
        (return has (← e.out #["capture", name]) "DURABLE-42")
  let mut kept ← savedDescription path
  let mut whole := filled
  let mut during := 0
  for (gen, point) in
    [(3, "asked"), (4, "writing"), (5, "placed"), (6, "writing"), (7, "writing")] do
    let client ← e.spawn #["attach", name]
    let _ ← e.awaitClients name 1
    client.type s!"echo GEN-$(({gen}+0))\r"
    let _ ← client.awaitNeedle s!"GEN-{gen}"
    let daemon ← e.daemon name
    let gone ←
      try
        client.detach
        let _ ←
          match point with
          | "writing" =>
            soon aimMs (System.FilePath.pathExists tmp)
          | "placed" =>
            soon aimMs (return (← savedDescription path) == some (toString gen))
          | _ =>
            pure true
        match daemon with
        | some held =>
          signalEnds held 9 "the killed daemon to be gone"
        | none =>
          pure false
      finally
        if let some held := daemon then
          held.close
    client.bye (sendDetach := false)
    -- a temporary sibling still there was being written or flushed when the kill landed
    if ← System.FilePath.pathExists tmp then
      during := during + 1
      IO.FS.removeFile tmp
    let now ← savedDescription path
    whole := whole && gone && (now == kept || now == some (toString gen)) && (← recordDecodes)
    kept := now
  expect whole
      s!"a crash at each point of a save leaves the previous checkpoint or the new one whole, \
        and an end record that decodes ({during} of 5 kills landed while a save wrote)"
  e.killAll #[name]

/-- A terminating signal to a daemon is the environment stopping linger, not the program ending.
The daemon stops the program, saves the screen as of the signal and keeps it, records that the
signal stopped it, and gives the name up: the session then lists as resumable, `info` and `wait`
say it was saved, and `resume` restores that screen. A session's first save is of its boot, at
its daemon's first tick, so only the daemon's last save can hold the marker printed after that
one. -/
private def signalChecks (e : Env) : IO Unit := do
  let name := "stopped"
  e.typeIn name #["true"]
  let first ← awaitPath s!"{e.dir}/{name}.ckpt"
  e.typeIn name #["printf '\\033[6 q'; echo SIGTERM-$((40+2))"]
  let shown ←
    await s!"a capture of {name} to show SIGTERM-42"
        (return has (← e.out #["capture", name]) "SIGTERM-42")
  let gone := (← e.withDaemon name (signalEnds · 15 s!"the daemon of {name} to end")).getD false
  let socketGone := !(← e.dirNames ".sock").contains s!"{name}.sock"
  let saved ← e.out #["capture", name]
  expect (first && shown && gone && socketGone && has saved "SIGTERM-42")
      "SIGTERM to a daemon saves the screen as of the signal, keeps it and removes the socket"
  let record := (← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO).toOption.map (·.toList)
  let (waitRc, _, waitErr) ← e.cli #["wait", name]
  let status ← e.state name
  let savedBy ← e.info name "saved"
  let says :=
    (lines (← e.out #["ls"])).any fun row =>
      has row s!" {name} " && has row "(resumable, saved by signal 15)"
  expect
      (record == some (Linger.Session.Record.encode (.saved 15)) && status == .resumable && says &&
        savedBy == some "15" &&
        waitRc == 143)
      s!"a session a signal saved says so in its end record, lists as resumable, saved by the \
        signal, and info says so, and wait answers that signal's status, 143 for SIGTERM \
        ({Linger.Display.Status.name status}, saved={savedBy}, rc={waitRc}, \
        {waitErr.trimAscii.toString})"
  let (resumedRc, _, _) ← e.cli #["resume", name]
  let restored ←
    await s!"{name} to run again on the screen the signal saved" do
        return (← e.info name "pid").isSome && has (← e.out #["capture", name]) "SIGTERM-42"
  expect (resumedRc == 0 && restored) "resume restores the screen a signal saved"
  -- the checkpoint keeps what the program set on its terminal: the bar cursor it chose comes
  -- back with an attach's repaint after the resume (`CSI 6 SP q`, the program's bytes)
  let viewer ← e.spawn #["attach", name] 80 24
  let burst ← IO.mkRef ByteArray.empty
  let shaped ← viewer.awaitText burst (hasBytes · [0x1B, 0x5B, 0x36, 0x20, 0x71])
  expect shaped "resume restores the cursor shape a signal saved"
  viewer.bye
  e.killAll #[name]
  -- a client attached when a signal stops the daemon tells that signal as its session's ending:
  -- it hands its terminal back and exits with the signal's status, as `wait` answers, and the
  -- signal, which never reached the client, does not end it
  let attached := "stopped-attached"
  e.typeIn attached #["echo attached-$((40+2))"]
  let client ← e.spawn #["attach", attached] 80 24
  let seen ← IO.mkRef ByteArray.empty
  let up ← client.awaitText seen (hasText · "attached-42")
  let stopped ← e.daemon attached
  try
    let sent ←
      match stopped with
      | some held =>
        held.signal 15
      | none =>
        pure false
    let ended ← client.awaitEnding
    expect (up && sent && ended == some (.exited 143))
        s!"a client attached when SIGTERM saves its session exits 143, that signal's status \
          ({repr ended})"
    client.bye (sendDetach := false)
    -- the daemon tells its clients before it saves and gives the name up, and `kill` discards the
    -- saved session only once it has
    let _ ←
      await "the saved session's daemon to be gone" do
          match stopped with
          | some held =>
            return !(← held.alive) || (← hasEnded held.pid)
          | none =>
            return true
  finally
    if let some held := stopped then
      held.close
  e.killAll #[attached]
  -- the kill discarded the session the signal saved: `ls` of its name lists no row and finds no
  -- session, as `resume` would, rather than the signal that saved what is gone
  -- (`named_as_listed`)
  let (goneRc, gone, goneErr) ← e.cli #["ls", "--porcelain", attached]
  let (goneRowRc, goneRow, _) ← e.cli #["ls", attached]
  expect
      (goneRc == Linger.Os.Answer.code .notFound && gone.isEmpty && has goneErr "no session" &&
        goneRowRc == Linger.Os.Answer.code .notFound &&
        goneRow.isEmpty)
      s!"ls of a saved session a kill discarded lists no row and finds no session \
        (rc={goneRc}, {goneRowRc}, {gone.trimAscii.toString}, {goneErr.trimAscii.toString})"

/-- Checkpoint, crash and restore, and where a resume runs: every check of the resume suite but the
late resume's (`lateChecks`). -/
private def mainChecks (e : Env) : IO Unit := do
  signalChecks e
  directoryChecks e
  handedHomeChecks e
  answerChecks e
  checkpointRetry
  savesTold
  scaleChecks e
  shortChecks e
  -- one source for the pty geometry and for the off-the-screen window below
  let cols : UInt32 := 80
  let rows : UInt32 := 24
  let marker := "survives-the-reboot-42"
  -- a session an older linger saved with a description, resumed working in this suite's
  -- directory, with a marker left on screen
  let legacy : Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt :=
    { vt := Terminal.Vt.Vt.init cols.toNat rows.toNat, cwd := e.dir,
      fields := [("description", "kept across")] }
  IO.FS.writeBinFile s!"{e.dir}/boot.ckpt" (Linger.Session.Checkpoint.saveBytes legacy)
  let boot ← e.spawn #["attach", "boot"] cols rows
  let _ ← e.awaitClients "boot" 1
  boot.type s!"cd '{e.dir}' && echo survives-the-reboot-$((40+2))\r"
  let _ ← boot.awaitText (← IO.mkRef ByteArray.empty) (hasText · marker)
  -- …then push it off the screen. Before scrollback replay the marker below had
  -- to be on the visible grid for the reattach assertion to pass, so that
  -- assertion proved only that the *screen* survived the checkpoint. With 60
  -- lines after it on a 24-row terminal it is in the ring, and the same
  -- assertion now proves the ring survived the checkpoint AND reached the
  -- terminal. It fails against a restore that drops history.
  boot.type "i=1; while [ $i -le 60 ]; do echo filler-$i; i=$((i+1)); done\r"
  -- the typed line says `filler-$i`; only the output says `filler-60`
  let _ ← boot.awaitText (← IO.mkRef ByteArray.empty) (hasText · "filler-60")
  -- exact-line membership, not substring: the typed line the tty echoed back
  -- says `echo survives-the-reboot-$((40+2))`, and only the shell's *output*
  -- line is the marker itself; `has` would weaken it.
  let hist0 := lines (← e.out #["capture", "--history", "boot"])
  expect (hist0.contains marker && !(hist0.drop (hist0.length - rows.toNat)).contains marker)
      "the pre-reboot marker is in the ring, off the 24-row screen"
  -- detach (last attached client): the machine checkpoints here
  boot.detach
  -- the save runs on its own thread, so the daemon answers at once: it is on disk once the
  -- checkpoint holds the description given just before the detach
  let _ ← e.awaitClients "boot" 0
  let _ ←
    await "the checkpoint of boot to hold its description" do
        match ← (IO.FS.readBinFile s!"{e.dir}/boot.ckpt").toBaseIO with
        | .ok bytes =>
          return (Linger.Session.Checkpoint.loadBytes bytes).any
              (·.fields.contains ("description", "kept across"))
        | .error _ =>
          return false
  boot.bye (sendDetach := false) -- fd and zombie only; the client already left
  let ckpts ← e.dirNames ".ckpt"
  let ckptOk := ckpts == ["boot.ckpt"]
  -- …and it is a checkpoint in THIS format, compared against the writer's own
  -- tag. Read only when the name check passed, so a missing file is a FAIL line
  -- rather than an exception that costs the `FAILURES:` verdict entirely.
  let magicOk ←
    if ckptOk then
      do
        let bytes ← IO.FS.readBinFile s!"{e.dir}/boot.ckpt"
        pure (startsWithBytes bytes Linger.Session.Checkpoint.magic)
    else
      pure false
  expect (ckptOk && magicOk) s!"checkpoint written on last detach ({ckpts})"
  -- simulate reboot: SIGKILL the DAEMON (the pid in `list` is the shell —
  -- killing that ends the program, which leaves an ended session, not an
  -- interrupted one). Aborts the
  -- suite rather than printing a check: with no crash there is nothing below
  -- this line left to mean anything.
  unless (← e.crashDaemon "boot") do
    throw (IO.userError "daemon for this LINGER_DIR not found, or the SIGKILL did not land")
  expect ((← e.state "boot") == .resumable && has (← e.out #["ls"]) "boot")
      "killed session listed as resumable"
  -- attach again: fresh shell, restored screen, restored description, saved cwd
  let boot2 ← e.spawn #["attach", "boot"] cols rows
  let replay ← IO.mkRef ByteArray.empty
  expect (← boot2.awaitText replay (hasText · marker))
      "reattach replays the pre-reboot scrollback, not just the screen"
  boot2.type "pwd -P\r"
  -- The checkpoint records the physical cwd, which is what `pwd -P` prints whatever
  -- `PWD` the fresh shell inherits.
  let savedCwd ← IO.FS.realPath e.dir
  expect (← boot2.awaitText (← IO.mkRef ByteArray.empty) (hasText · savedCwd.toString))
      "fresh shell starts in the saved cwd"
  expect ((← e.info "boot" "description") == some "kept across")
      "the description survives the reboot"
  -- a clean exit nobody sees keeps the session as a result: its last screen stays saved,
  -- listed as ended with status 0. The marker is an expansion, so the typed line cannot show
  -- it, and the program ends only once the client has left.
  let trigger := s!"{e.dir}/boot.leave"
  boot2.type s!"echo LAST-$((6*7)); exec sh -c 'while [ ! -e {trigger} ]; do sleep 0.1; done'\r"
  let _ ← boot2.awaitNeedle "LAST-42"
  boot2.bye
  IO.FS.writeFile trigger ""
  let ended ← await "boot to be listed as ended" (return (← e.state "boot") == .exitedOk)
  let ckpts2 ← e.dirNames ".ckpt"
  expect
      (ended && (← e.field "boot" "exit") == some "0" && ckpts2 == ["boot.ckpt"] &&
        has (← e.out #["capture", "boot"]) "LAST-42")
      s!"a clean exit nobody sees keeps the last screen, listed as ended with status 0 \
          ({ckpts2})"
  -- `resume` runs an ended session's program again without attaching and leaves a live one as
  -- it is; a name no session holds starts nothing
  let (resumedRc, _, _) ← e.cli #["resume", "boot"]
  let live ←
    await "boot to run again" do
        return (← e.state "boot") != .exitedOk && (← e.info "boot" "pid").isSome
  let pid ← e.info "boot" "pid"
  let (againRc, _, _) ← e.cli #["resume", "boot"]
  expect
      (resumedRc == 0 && live && has (← e.out #["capture", "--history", "boot"]) "LAST-42" &&
        (← e.info "boot" "description") == some "kept across" &&
        againRc == 0 &&
        (← e.info "boot" "pid") == pid)
      "resume runs an ended session's program again on its last screen, and leaves a live one as it is"
  -- the resumed shell ends with nobody attached; the first attach shows its last screen and how
  -- it ended, and once it leaves, nothing of the session stays but its end record and its
  -- final screen
  let _ ← e.cli #["send", "boot", "exit\n"]
  let _ ← await "boot to be listed as ended again" (return (← e.state "boot") == .exitedOk)
  let boot3 ← e.spawn #["attach", "boot"] cols rows
  let shown ← boot3.awaitNeedle "LAST-42"
  boot3.detach
  let told ← drainStr boot3.fd hangMs
  boot3.bye (sendDetach := false)
  let (seenRc, _, _) ← e.cli #["wait", "boot"]
  expect
      (shown && has told "ended (status 0)" && (← e.dirNames ".ckpt") == [] &&
        (← e.field "boot" "status").isNone &&
        seenRc == 0)
      "attach shows an ended session's last screen and how it ended, then discards it"
  let (missingRc, _, missingErr) ← e.cli #["resume", "nosuch"]
  expect
      (missingRc == 127 && has missingErr "no session 'nosuch'" &&
        !(← System.FilePath.pathExists s!"{e.dir}/nosuch.ckpt") &&
        !(← System.FilePath.pathExists s!"{e.dir}/nosuch.sock"))
      "resume of a name no session holds starts nothing and exits 127"
  -- what a seen ending leaves is its final screen, which capture shows until a `kill` discards
  -- it, keeping how its program ended, which `wait` answers until a second kill discards it, and
  -- then nothing
  let (finalRc, final, _) ← e.cli #["capture", "--history", "boot"]
  let (goneRc, _, _) ← e.cli #["kill", "boot"]
  let (afterRc, _, afterErr) ← e.cli #["capture", "boot"]
  let (endedRc, _, _) ← e.cli #["wait", "boot"]
  let (againRc, _, _) ← e.cli #["kill", "boot"]
  let record := (← (IO.FS.readBinFile s!"{e.dir}/boot.end").toBaseIO).toOption.map (·.toList)
  let (lastRc, _, lastErr) ← e.cli #["kill", "boot"]
  let ckpts3 ← e.dirNames ".ckpt"
  expect
      (finalRc == 0 && has final "LAST-42" && goneRc == 0 && afterRc == 127 &&
        has afterErr "no session" &&
        endedRc == 0 &&
        againRc == 0 &&
        record == some (Linger.Session.Record.encode .dismissed) &&
        lastRc == 127 &&
        has lastErr "no session 'boot'" &&
        ckpts3 == [] &&
        !has (← e.out #["ls"]) "boot")
      s!"a seen ending leaves its final screen, which kill discards, keeping how its program \
          ended, which a second kill discards, leaving `dismissed`, and then nothing \
          (rc={finalRc}, {goneRc}, {afterRc}, {endedRc}, {againRc}, {lastRc}; {ckpts3})"
  damagedChecks e
  unreadableChecks e
  durableChecks e
  -- ── the resumed pty is born at the CHECKPOINT's size, not a fixed 80x24 ────
  -- Measured with NO sizing attach: `resume` and `send` never send `.attach`,
  -- so nothing reconciles the pty with the restored Vt. With an attach the
  -- assertion passes either way (`.resizePty` fixes the winsize in
  -- milliseconds), which is the version of this test that cannot fail.
  let gCols : UInt32 := 100
  let gRows : UInt32 := 40
  let geom ← e.spawn #["attach", "geom"] gCols gRows
  let _ ← geom.awaitFrame "the attach to geom to draw its first frame"
  -- output at the attached size, which the last detach saves; the needle is the shell's, not
  -- the echo of the typed line
  geom.type "printf 'geom-%s\\n' ready\r"
  let _ ← geom.awaitNeedle "geom-ready"
  geom.detach -- last detach → checkpoint at 100x40
  let _ ← e.awaitClients "geom" 0
  -- the save runs on its own thread: wait for a checkpoint at the attached size
  let _ ←
    await s!"the checkpoint of geom to hold {gCols} columns" do
        match ← (IO.FS.readBinFile s!"{e.dir}/geom.ckpt").toBaseIO with
        | .ok bytes =>
          return (Linger.Session.Checkpoint.loadBytes bytes).any (·.vt.colCount == gCols.toNat)
        | .error _ =>
          return false
  geom.bye (sendDetach := false)
  let _ ← e.crashDaemon "geom" -- simulated reboot; tolerated if already gone
  let sizePath := s!"{e.dir}/geom.size"
  -- The probe must run on the far side of the resumed pty; this suite binary is
  -- already a Lean child probe for the terminal suite, so reuse it rather than
  -- embedding a second-language ioctl script.
  let probe ← IO.appPath
  e.typeIn "geom" #[probe.toString, "--winsize-probe", sizePath]
  -- `writeFile` creates the file before it writes, so wait for its contents
  let _ ←
    await s!"{sizePath} to hold a size" do
        if ← System.FilePath.pathExists sizePath then
          return !(← IO.FS.readFile sizePath).isEmpty
        return false
  let got ←
    if (← System.FilePath.pathExists sizePath) then
      pure ((← IO.FS.readFile sizePath).trimAscii.toString.splitOn " ")
    else
      pure []
  expect (got == [toString gCols, toString gRows])
      s!"resumed pty is born at the checkpoint size, not 80x24 ({got})"
  e.killAll #["geom"]
  -- Save failure: a bad tmp path is reported, but the daemon keeps serving.
  let saveFail ← e.spawn #["attach", "save-fail"] cols rows
  let _ ← saveFail.awaitFrame "the attach to save-fail to draw its first frame"
  let saveTmp := s!"{e.dir}/save-fail.ckpt.tmp"
  -- the daemon's first save may hold the path as its file until it renames it, for as long as a
  -- loaded disk takes: the directory is made once the path is free
  let tmpBlocked ←
    await s!"{saveTmp} to be made a directory" do
        try
          IO.FS.createDirAll saveTmp
          return true
        catch _ =>
          return false
  -- Produce output *after* the bad tmp path exists. The last-detach save fires
  -- only when there is something new to save, and the daemon's first tick saves at
  -- once (the boot is unsaved work and `lastCkptMs` starts at 0), so it can checkpoint
  -- the shell's prompt — clearing `dirty` — before this point in the test. Asserted
  -- rather than slept on: a silent miss here used to look like a save-report bug.
  saveFail.type "echo save-fail-dirty\n"
  let seen ← IO.mkRef ByteArray.empty
  let dirtied ← saveFail.awaitText seen (hasText · "save-fail-dirty")
  expect (tmpBlocked && dirtied) "session has unsaved output once the bad tmp path exists"
  saveFail.detach
  let _ ← e.awaitClients "save-fail" 0
  saveFail.bye (sendDetach := false)
  let saveReported ←
    await "the log of save-fail to report the failed save"
        (return has (← e.log "save-fail") "checkpoint save failed")
  let saveLog ← e.log "save-fail"
  let savePid ← e.info "save-fail" "pid"
  expect (saveReported && savePid.isSome)
      s!"checkpoint save failure is reported without killing the daemon (pid={savePid}, log='{saveLog}')"
  IO.FS.removeDirAll saveTmp
  e.killAll #["save-fail"]
  -- Existing but unreadable recovery state is not equivalent to no checkpoint.
  let readFail ← readFailRun e cols rows
  expect readFail.held
      s!"checkpoint read failure is visible and does not start fresh ({readFail.seen})"
  -- A daemon that holds its locks but needs 4 s to listen still serves the attach that started
  -- it, which waits while it lives; a FIFO checkpoint holds its load for 4 s, and then passes a
  -- checkpoint the daemon resumes.
  let slowPath := s!"{e.dir}/slow.ckpt"
  let slowSource := s!"{e.dir}/slow.src"
  IO.FS.writeBinFile slowSource
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, e.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[slowPath] }
  -- taken before the release starts its 4 s, so that however late the spawn returns, the
  -- daemon listens at least 4 s after it
  let slowStart ← Os.Shell.monotonicMs
  let release ←
    launch <|
        IO.Process.spawn
          { cmd := "sh", args := #["-c", s!"sleep 4; cat '{slowSource}' > '{slowPath}'"],
            stdin := .null, stdout := .null, stderr := .null }
  let slow ← e.spawn #["attach", "slow"] cols rows
  -- it lists only once the attach's daemon holds the name's locks, so that no listing, which
  -- reads a checkpoint's first bytes holding them, opens the FIFO: a FIFO gives its bytes to one
  -- reader, where a disk gives every reader the file
  let claimed ←
    match ← requestDaemon e "__daemon" "slow" with
    | some _ =>
      await "the daemon of slow to hold the name's locks"
          ((lockFiles e "slow").allM Os.Shell.lockHeld)
    | none =>
      pure false
  let attached ←
    if claimed then
      e.awaitClients "slow" 1
    else
      pure false
  let slowMs := (← Os.Shell.monotonicMs) - slowStart
  let _ ← waitOrKill release hangMs
  slow.bye
  expect (made.exitCode == 0 && attached && slowMs ≥ 4000)
      s!"a daemon that needs 4 s to listen still serves the attach that started it ({slowMs} ms)"
  e.killAll #["slow"]
  -- Delete failure is observable in the daemon log instead of silently leaving
  -- recovery state behind.
  e.typeIn "drop-fail" #["sleep", "600"]
  let dropPath := s!"{e.dir}/drop-fail.ckpt"
  -- a save of the typed line may rename its checkpoint into the path until the path is a
  -- directory, so the path is cleared and made one until it is
  let dropBlocked ←
    await s!"{dropPath} to be made a directory" do
        try
          unless ← System.FilePath.isDir dropPath do
            try
              IO.FS.removeFile dropPath
            catch _ =>
              pure ()
            IO.FS.createDirAll dropPath
          return true
        catch _ =>
          return false
  let _ ← e.cli #["kill", "drop-fail"]
  let dropReported ←
    await "the log of drop-fail to report the failed delete"
        (return has (← e.log "drop-fail") "checkpoint delete failed")
  expect (dropBlocked && dropReported && (← System.FilePath.pathExists dropPath))
      "checkpoint delete failure is reported"
  -- …and reporting it is not the same as surviving it. A logged cleanup failure
  -- must still let `.exit` run: this suite leaked a `drop-fail` daemon that
  -- outlived its run by two hours, because nothing here asked.
  expect (← await "the daemon of drop-fail to exit" (return (← e.daemonPid "drop-fail").isNone))
      "a reported delete failure still lets the daemon exit"
  IO.FS.removeDirAll dropPath
  e.killAll #["drop-fail"]

/-- What the name `name` in `a` answers once a kill discarded what it kept: `wait` answers 127,
saying so, and a second kill finds no session. Whether it did, and what each said. -/
private def keptGone (a : Env) (name : String) : IO (Bool × String) := do
  let (waitRc, _, waitErr) ← a.cli #["wait", name]
  let (againRc, _, againErr) ← a.cli #["kill", name]
  return (waitRc == Linger.Os.Answer.code .notFound &&
        has waitErr s!"no session '{name}': a kill discarded what it kept" &&
        againRc == Linger.Os.Answer.code .notFound &&
        has againErr s!"no session '{name}'",
      s!"wait {waitRc}: {waitErr.trimAscii}; kill {againRc}: {againErr.trimAscii}")

/-- What a name keeps while no daemon answers for it is what each command reads of it
(`kept_alike`). An end record that says that a signal saved a session whose checkpoint is gone
keeps nothing, which `wait` answers 127 for, as of a name of which a kill discarded what it kept;
a checkpoint whose end record does not say how its session ended, there being none or one a kill
cut short left, is a save, which `wait` answers 125 for, saying that `linger resume NAME` runs it
again; a final screen whose end record does not say how its program ended is an ending of an
unknown outcome, which `wait` answers 125 for and `ls NAME` lists. A kill of a save discards its
files and then leaves `dismissed`, and a kill of how a program ended, when that is all the name
keeps, is `done` and leaves `dismissed` too (`keptGone`). It runs in a directory of its own, beside
the rest (`together`). -/
private def keptChecks (e : Env) : IO Unit := do
  let a ← e.apart "kept"
  let ckpt :=
    Linger.Session.Checkpoint.saveBytes
      ({ vt := Terminal.Vt.Vt.init 20 5, cwd := a.dir, fields := [] } :
        Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt)
  let record := fun (r : Linger.Session.Record) =>
    ByteArray.mk (Linger.Session.Record.encode r).toArray
  let dismissed := some (Linger.Session.Record.encode .dismissed)
  -- a save whose checkpoint is gone, as a kill of an older linger left it
  IO.FS.writeBinFile s!"{a.dir}/gone.end" (record (.saved 15))
  let (goneRc, _, goneErr) ← a.cli #["wait", "gone"]
  expect
      (goneRc == Linger.Os.Answer.code .notFound &&
        has goneErr "no session 'gone': a kill discarded what it kept")
      s!"wait of an end record that says that a signal saved a session whose checkpoint is gone \
        answers 127, that a kill discarded what the name kept (rc={goneRc}: {goneErr.trimAscii})"
  -- a checkpoint with no end record, and one with the end record a kill cut short left
  IO.FS.writeBinFile s!"{a.dir}/lone.ckpt" ckpt
  IO.FS.writeBinFile s!"{a.dir}/cut.ckpt" ckpt
  IO.FS.writeBinFile s!"{a.dir}/cut.end" (record .dismissed)
  for name in ["lone", "cut"] do
    let (rc, _, err) ← a.cli #["wait", name]
    expect
        (rc == Linger.Os.Answer.code .failed &&
          has err
            s!"session '{name}' ended (outcome unknown); `linger resume {name}` runs it again")
        s!"wait of a checkpoint whose end record does not say how its session ended answers 125, \
          that linger did not see it end, and that `linger resume NAME` runs it again \
          ({name}: rc={rc}: {err.trimAscii})"
  -- a final screen whose end record says that a signal saved its session
  IO.FS.writeBinFile s!"{a.dir}/final.final" ckpt
  IO.FS.writeBinFile s!"{a.dir}/final.end" (record (.saved 15))
  let (finalRc, _, finalErr) ← a.cli #["wait", "final"]
  let (namedRc, named, _) ← a.cli #["ls", "--porcelain", "final"]
  let fields := records named
  expect
      (finalRc == Linger.Os.Answer.code .failed &&
        has finalErr "session 'final' ended (outcome unknown)" &&
        !has finalErr "linger resume" &&
        namedRc == 0 &&
        fields.lookup "name" == some "final" &&
        fields.lookup "outcome" == some "unknown" &&
        (fields.lookup "saved").isNone)
      s!"a final screen whose end record does not say how its program ended is an ending of an \
        unknown outcome, which wait answers 125 for and ls lists (rc={finalRc}, {namedRc}: \
        {finalErr.trimAscii}; {named.trimAscii})"
  -- a kill of a save discards its checkpoint and its final screen, and then leaves `dismissed`
  IO.FS.writeBinFile s!"{a.dir}/saved.ckpt" ckpt
  IO.FS.writeBinFile s!"{a.dir}/saved.final" ckpt
  IO.FS.writeBinFile s!"{a.dir}/saved.end" (record (.saved 15))
  let (savedRc, _, savedErr) ← a.cli #["kill", "saved"]
  let savedLeft ←
    [".ckpt", ".final"].filterM fun ext => System.FilePath.pathExists s!"{a.dir}/saved{ext}"
  let savedRecord := (← (IO.FS.readBinFile s!"{a.dir}/saved.end").toBaseIO).toOption.map (·.toList)
  let (savedGone, savedSaid) ← keptGone a "saved"
  expect
      (savedRc == Linger.Os.Answer.code .done && savedErr.isEmpty && savedLeft.isEmpty &&
        savedRecord == dismissed &&
        savedGone)
      s!"a kill of a save discards its checkpoint and its final screen and leaves `dismissed` \
        (rc={savedRc}: {savedErr.trimAscii}; left {savedLeft}; {savedSaid})"
  -- a kill of how a program ended, when that is all its name keeps, leaves `dismissed`
  IO.FS.writeBinFile s!"{a.dir}/ended.end" (record (.ended (.exited 3)))
  let (endedWaitRc, _, _) ← a.cli #["wait", "ended"]
  let (endedRc, _, endedErr) ← a.cli #["kill", "ended"]
  let endedRecord := (← (IO.FS.readBinFile s!"{a.dir}/ended.end").toBaseIO).toOption.map (·.toList)
  let (endedGone, endedSaid) ← keptGone a "ended"
  expect
      (endedWaitRc == 3 && endedRc == Linger.Os.Answer.code .done && endedErr.isEmpty &&
        endedRecord == dismissed &&
        endedGone)
      s!"a kill of how a program ended, when that is all its name keeps, is done and leaves \
        `dismissed` (rc={endedWaitRc}, {endedRc}: {endedErr.trimAscii}; {endedSaid})"

/-- A start waits for no save, and its session's first save follows it (`one_owner`,
`saves_told`): `start` answers that its program runs, and the daemon's loop then saves the
session's boot, at its first tick, by itself. So a session whose program never writes, which
nothing attaches to, resizes or asks to save, is saved, and a crash leaves it resumable and
`resume` runs it again. It runs in a directory of its own, beside the rest (`together`), whose
checks count the checkpoints of theirs. -/
private def silentChecks (e : Env) : IO Unit := do
  let s ← e.apart "silent"
  let name := "silent"
  let path := s!"{s.dir}/{name}.ckpt"
  let seen := s!"{s.dir}/seen at its start"
  let (startRc, _, _) ←
    s.cli #["start", name, "/bin/sh", "-c", "echo started > \"$0\"; exec sleep 1000", seen]
  let ran ←
    await s!"the program of {name} to say that it started" do
        match ← (IO.FS.readFile seen).toBaseIO with
        | .ok text =>
          return text == "started\n"
        | .error _ =>
          return false
  let landed ←
    await s!"the session of {name} to be saved" do
        match ← (IO.FS.readBinFile path).toBaseIO with
        | .ok bytes =>
          return (Linger.Session.Checkpoint.loadBytes bytes).isSome
        | .error _ =>
          return false
  expect (startRc == 0 && ran && landed)
      s!"start answers that its program runs, which starts, and its session's first save follows \
        by itself (rc={startRc}, ran={ran}, saved={landed})"
  let crashed ←
    if landed then
      s.crashDaemon name
    else
      pure false
  let state ← s.state name
  let (resumedRc, _, _) ← s.cli #["resume", name]
  let running ← await s!"{name} to run again" (return (← s.info name "pid").isSome)
  expect (landed && crashed && state == .resumable && resumedRc == 0 && running)
      s!"a session whose program never writes is saved, so a crash leaves it resumable and \
        resume runs it again ({Linger.Display.Status.name state}, rc={resumedRc})"
  s.endSessions

/-- A resume whose daemon can start no thread for its begin fence's writes, as under a limit of
processes (RLIMIT_NPROC) below what the user runs, answers that linger failed, 125
(`cli.noThread`), saying why, and its daemon, which writes and starts nothing, ends and lets the
name go without listening: a FIFO holds the daemon's load of the name's checkpoint until Linux's
`prlimit` has set the daemon's limit. A host without it measures no limit and skips the check
(`expectMeasured`). It runs in a directory of its own, beside the rest (`together`). -/
private def threadlessChecks (e : Env) : IO Unit := do
  let what :=
    "a resume whose daemon can start no thread for its begin fence answers that linger failed, \
      saying why, and its daemon writes nothing, ends and lets the name go"
  unless ← System.FilePath.pathExists prlimitPath do
    expectMeasured false true what
    return
  let a ← e.apart "threadless"
  let name := "nothread"
  let fifo := s!"{a.dir}/{name}.ckpt"
  let source := s!"{a.dir}/{name}.src"
  let opened := s!"{a.dir}/{name}.opened"
  IO.FS.writeBinFile source
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, a.dir, [], none⟩)
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
  -- the feeder opens the FIFO as the daemon opens it to load it, says so, and writes the
  -- checkpoint only once it is told to
  let feeder ←
    launch <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", "exec 3>\"$1\"; : > \"$2\"; read go; cat \"$3\" >&3; exec 3>&-", "feeder",
                fifo, opened, source],
            stdin := .piped, stdout := .null, stderr := .null }
  let (go, feed) ← feeder.takeStdin
  let resume ← IO.asTask (a.cli #["resume", name]) Task.Priority.dedicated
  let (reached, daemon, limits) ←
    try
      let reached ←
        await s!"the daemon of {name} to open its checkpoint" (System.FilePath.pathExists opened)
      let daemon ←
        if reached then
          begunDaemon s!"the daemon of {name} to run" fun args =>
              args.contains "__resume" && args.contains name
        else
          pure none
      let limits ←
        match daemon with
        | some pid =>
          lowerNproc pid
        | none =>
          pure none
      pure (reached, daemon, limits)
    finally
      go.putStrLn "go"
      go.flush
  let (rc, _, err) ← IO.ofExcept (← IO.wait resume)
  let fed ← waitOrKill feed hangMs
  let ended ←
    match daemon with
    | some pid =>
      await s!"the daemon of {name} to end" (hasEnded pid)
    | none =>
      pure false
  let settled ← await s!"the lock of {name} to be free" (lockFree s!"{a.dir}/{name}.lock")
  let listened := (← a.dirNames ".sock").contains s!"{name}.sock"
  for file in [fifo, source, opened] ++ lockFiles a name do
    try
      IO.FS.removeFile file
    catch _ =>
      pure ()
  a.endSessions
  let failed := Linger.App.cli.code (Linger.App.cli.answer Linger.App.cli.noThread)
  let refusal :=
    s!"session '{name}' did not resume: the begin fence's writes: no thread can start now"
  expect
      (made.exitCode == 0 && reached && limits.isSome && rc == failed && has err refusal &&
        fed == some 0 &&
        ended &&
        settled &&
        !listened)
      s!"{what} (rc {rc}: {err.trimAscii.toString.quote}, reached={reached}, \
        limited={limits.isSome}, fed={fed}, ended={ended}, settled={settled}, \
        listened={listened})"

/-- The resume suite: checkpoint, crash and restore, and where a resume runs. The late resume and
the late attach, which wait out their commands' 30 s, the start and the attach whose daemon is
stopped past its commit point, which wait out their commands' waits and `takenWaitMs`, and try
again when the stop came too late, or before their daemon's first write began (`untoldTried`), the
attach whose daemon's first write is late, the start killed as it waits for a daemon whose first
write hangs, the starts whose daemon ends before its commit point or after it without a word, the
resume killed as it waits for a daemon short of its commit point,
the attach that gives up on a held name, which waits out `Wait.heldNameMs`, the attaches whose
daemon ends before they look again, or while they look, or that fail, the silent session's save,
what a name keeps while no daemon answers for it and the resume whose daemon can start no thread
run beside the rest (`together`). -/
def run : IO UInt32 :=
  Env.suite "resume" fun e =>
    together
      [lateChecks e, attachLateChecks e, untoldStartChecks e, untoldAttachChecks e,
        lateFirstAttachChecks e, killedStartChecks e, endedFirstChecks e, unsaidChecks e,
        unsaidAttachChecks e, killedResumeChecks e, attachEndedChecks e, attachOvertakenChecks e,
        attachReadChecks e, attachGaveUpChecks e, attachThrewChecks e, silentChecks e, keptChecks e,
        threadlessChecks e, mainChecks e]

end Linger.Session.Suites.Resume
