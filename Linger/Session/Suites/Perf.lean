module

public import Verify.Harness
import Linger.Display.Suites.Title
import Linger.Display.Suites.Status
import Linger.Session.Suites.Resume
import Linger.Session.Suites.Robust
import Linger.Session.Suites.Attach
import Linger.Target.Suites.Remote
import Linger.App.WorldCode.Api

public section

namespace Linger.Session.Suites.Perf

open Verify.Harness

def scaleBudgetMs : Nat × Nat × Nat × Nat := (5500, 3000, 1200, 1300)

def hostileBudgetMs : Nat × Nat := (1700, 800)

def idleBudgetMs : Nat := 100

def readFailBudgetMs : Nat := 20000

def callCount : Nat := 200

def callsRun : IO (List (String × Bool × Nat)) := do
  let printed ← IO.Process.output { cmd := "id", args := #["-ru"] }
  let real := printed.stdout.trimAscii.toString.toNat?
  IO.FS.withTempDir fun dir => do
      IO.FS.writeFile (dir / "file") "x"
      let time (label : String) (act : Nat → IO Bool) : IO (String × Bool × Nat) := do
        let start ← IO.monoNanosNow
        let mut answered := true
        for i in [0:callCount] do
          answered := (← act i) && answered
        return (label, answered, ((← IO.monoNanosNow) - start) / 1000 / callCount)
      return [← time "getuid" fun _ => return some (← Os.Shell.getuid).toNat == real,
          ←
            time "linkNew" fun i =>
                Os.Shell.linkNew (dir / "file").toString (dir / s!"link{i}").toString]

def loadAverage : IO String := do
  let text ←
    if ← System.FilePath.pathExists "/proc/loadavg" then
      IO.FS.readFile "/proc/loadavg"
    else
      try
        pure (← IO.Process.output { cmd := "sysctl", args := #["-n", "vm.loadavg"] }).stdout
      catch _ =>
        pure ""
  let fields := (text.split fun c => c.isWhitespace || c == '{').toStringList.filter (· != "")
  return fields.headD "unknown"

def cost (strict : Bool) (label : String) (completed : Bool) (ms : Option Nat) (budget : Nat) :
    IO Unit := do
  let load ← loadAverage
  let over := ms.any (· > budget)
  let verdict :=
    if !completed then "did not complete"
    else if ms.isNone then "unmeasured here" else if over then "over budget" else "within budget"
  let shown := (ms.map fun ms => s!"{ms} ms").getD "unmeasured"
  expectMeasured ms.isSome (completed && (!over || !strict))
      s!"{label}: {shown}, {verdict} ({budget} ms), at load {load}"

def run (strict : Bool) : IO UInt32 :=
  Env.suite "perf" fun e => do
    IO.println
        s!"perf: {if strict then "strict" else "report"} mode, at load {← loadAverage}; \
          {if strict then "a cost over its budget fails" else "a cost over its budget fails nothing"}"
    for (label, answered, us) in ← callsRun do
      let load ← loadAverage
      expect answered s!"{label}: {us} µs a call, at load {load}"
    let s ← Linger.Session.Suites.Resume.scaleRun e
    let (fill, capture, replay, save) := scaleBudgetMs
    cost strict "fill a full ring at 200 columns" s.filled s.fillMs fill
    cost strict "export it with capture --history" (s.historyRc == some 0) s.captureMs capture
    cost strict "replay it to a reattach" s.replayed s.replayMs replay
    cost strict "checkpoint it on detach" s.saved s.saveMs save
    let h ← Linger.Session.Suites.Robust.hostileRun e
    let (write, info) := hostileBudgetMs
    cost strict "write hostile counts and tab runs at 1000x1000" h.written h.writeMs write
    cost strict "answer info after a history flood" h.answered h.infoMs info
    let (attached, cpu) ← Linger.Display.Suites.Title.idleRun e
    cost strict
        s!"an idle attached client's own CPU over {Linger.Display.Suites.Title.idleWindowMs} ms"
        attached (cpu.map (·.1)) idleBudgetMs
    let deadline := Linger.App.Api.remoteQueryTimeoutMs
    let barrier ← Linger.Target.Suites.Remote.barrierRun e
    let overlapped := barrier.answered && barrier.names.length == 3
    cost strict
        s!"ls -r queries a local daemon and two remote hosts at once\
          {if overlapped then "" else ", not all three in time"}"
        (barrier.seen.code == some 0 && (overlapped || !strict)) (some barrier.seen.took) deadline
    let reuse ← Linger.Target.Suites.Remote.deadlineRun e
    let waiting := Linger.Target.Suites.Remote.stalledHosts[Linger.App.Api.remoteQueryLimit - 1]!
    let reused := reuse.seen.started.lookup waiting
    let ended := reuse.seen.code == some Linger.Target.Suites.Remote.deadlineCode
    cost strict
        s!"remote discovery gives a completed job's slot to the next host\
          {if reused.isSome then "" else ", not before the listing ended"}\
          {if ended then "" else s!", the listing's exit {reuse.seen.code}"}"
        (ended && (reused.isSome || !strict)) (some (reused.getD reuse.seen.took)) deadline
    let cancel ← Linger.Target.Suites.Remote.cancelRun e
    cost strict
        s!"a chooser cancelled while its discovery is pending ends\
          {if cancel.pending then "" else ", cancelled once its discovery had ended"}"
        (cancel.code == 130 && (cancel.pending || !strict)) (some cancel.lived) deadline
    let stubborn ← Linger.Session.Suites.Attach.stubbornKillRun e
    cost strict "a second kill ends a program that ignores the first one's hang-up" stubborn.killed
        (some stubborn.forced.ms) 1000
    for kind in ["sleeping", "busy"] do
      let killed ← Linger.Session.Suites.Attach.sigkillRun kind
      cost strict s!"SIGKILL ends a {kind} process that ignores every other signal within a second"
          (killed.up && killed.how == .signaled 9) (some killed.ms) 1000
    let readFail ← Linger.Session.Suites.Resume.readFailRun e 80 24
    cost strict "an attach whose checkpoint cannot be read gives up long before its wait's cap"
        readFail.held (some readFail.ms) readFailBudgetMs
    let stalled := Linger.Display.Suites.Status.stalledPeers
    let summary ← Linger.Display.Suites.Status.deadlineRun e "perf-waiting"
    let counted := summary.output == Linger.Display.Status.summary [.unread] ++ "\n"
    cost strict
        s!"a summary among {stalled} stalled peers ends in one shared reply window, \
          {if counted then "counting" else "not counting"} the responsive peer behind them"
        (summary.code == some 0 && (counted || !strict)) (some summary.ms)
        (Linger.Display.Suites.Status.summaryWindowMs * 3 / 2)

end Linger.Session.Suites.Perf
