module

public import Verify.Harness
import Linger.Display.Suites.Title
import Linger.Display.Suites.Status
import Linger.Session.Suites.Resume
import Linger.Session.Suites.Robust
import Linger.Session.Suites.Attach
import Linger.Session.WorldCode.Client
import Linger.Session.CoreSpec
import Linger.Target.Suites.Remote
import Linger.App.WorldCode.Api

public section

/-! # Linger.Session.Suites.Perf — what the largest workloads cost, opt-in

The resume, robust, title, status, remote and attach suites check what their largest workloads,
remote discovery, a summary among stalled peers and a session's ending produce, whatever the host's
speed (`Linger.Session.Suites.Resume.scaleRun`, `Linger.Session.Suites.Robust.hostileRun`,
`Linger.Session.Suites.Robust.burstRun`, `Linger.Display.Suites.Title.idleRun`,
`Linger.Display.Suites.Status.deadlineRun`, `Linger.Target.Suites.Remote`'s `barrierRun`,
`deadlineRun` and `cancelRun`, `Linger.Session.Suites.Attach`'s `olderRun`, `stubbornKillRun` and
`sigkillRun`, and `Linger.Session.Suites.Resume.readFailRun`); this suite runs the same workloads
and reports what they cost. Discovery's costs are those of its speed, which its deadline turns into
results: overlapping local and remote queries, a completed job's slot given to the next host, and a
cancelled chooser that does not wait for its listing, each within `remoteQueryTimeoutMs`, the
deadline: a result the deadline cut short is a cost over it, which fails only when strict, and its
label says what the deadline cut. A summary among stalled peers ends within half the time one reply
window for each would take, and, when strict, counts the responsive peer behind them, which
answers within the shared window. An attach refuses a silent daemon once its `info` answer is
overdue, `Client.replySilenceMs`, and a kill ends a program that ignores SIGHUP once its grace,
`Stop.grace`, has passed, each within a second more; SIGKILL ends a process within a second, as the
daemon's own wait looks (`Signal.Ends`); an attach whose daemon cannot read its checkpoint gives up
long before the 30 s cap of its wait. First, and without a budget, it prints what each call of
`Os.Shell` that Lean's runtime answers costs (`callsRun`). Each cost prints with its budget and the
host's one-minute load average, so a slow run says how busy the host was. Budgets are about five
times the cost measured when they were set, so on an idle host only a pathological regression
exceeds one.

`suites perf` reports: a cost over its budget says so and fails nothing. `suites perf strict`
fails it. In either mode a workload that did not complete fails, since its cost would measure
nothing, and a cost the platform cannot measure (CPU time without `/proc`) says SKIP. Neither
runs in `scripts/verify.sh`, whose verdict must not depend on how fast the host is. -/

namespace Linger.Session.Suites.Perf

open Verify.Harness

/-- Budgets for `Resume.scaleRun` in milliseconds, about five times the cost measured when they
were set (fill 1.1 s, capture 0.56 s, replay 0.22 s, save 0.25 s): the 10,000-row fill,
`capture --history`, the reattach replay and the detach checkpoint. -/
def scaleBudgetMs : Nat × Nat × Nat × Nat := (5500, 3000, 1200, 1300)

/-- Budgets for `Robust.hostileRun` in milliseconds, about five times the cost measured when they
were set (write 0.33 s, info 0.15 s): the counted CSI write and the `info` answer after the
history flood. -/
def hostileBudgetMs : Nat × Nat := (1700, 800)

/-- Budget for `Robust.burstRun` in milliseconds, about five times the 0.44 s measured when it
was set: eight reads of one-byte input frames and the `info` answer after them. -/
def inputBurstBudgetMs : Nat := 2200

/-- Budget for `Title.idleRun`: the attached client's own CPU over `Title.idleWindowMs`, in
milliseconds, about five times the cost measured when it was set. It took 70 ms at a load of
134 (2026-11-12), so CPU time, too, grows with the host's load. -/
def idleBudgetMs : Nat := 100

/-- Budget for `Resume.readFailRun` in milliseconds: an attach whose daemon exits gives up once
the 3 s floor of its wait for the daemon's socket has passed, and this is the wait's 30 s cap less
ten seconds, the window the resume suite held it to before its time became this suite's claim. -/
def readFailBudgetMs : Nat := 20000

/-- How many times `callsRun` makes each call. -/
def callCount : Nat := 200

/-- What the calls of `Os.Shell` that Lean's runtime answers cost, in microseconds a call over
`callCount` calls each: the user's id, which each call answers as `id -ru` prints it, the names of
this process's environment, which it lists, and a link to a free name, which it places. Each label
comes with whether every call answered so. -/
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
          ← time "environNames" fun _ => return !(← Os.Shell.environNames).isEmpty,
          ←
            time "linkNew" fun i =>
                Os.Shell.linkNew (dir / "file").toString (dir / s!"link{i}").toString]

/-- The host's one-minute load average as the system reports it: the first field of
`/proc/loadavg`, else of `sysctl -n vm.loadavg` (macOS, `{ 1.23 1.45 1.67 }`), else `unknown`. -/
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

/-- One cost in milliseconds, with its budget and the load average when it was reported: it fails
when the workload did not complete, and when it exceeds `budget` only if `strict`. A cost the
platform did not measure, `none`, says SKIP (`expectMeasured`). -/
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

/-- The performance suite: what the workloads above cost against their budgets, failing a cost
over its budget only when `strict`. -/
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
    let b ← Linger.Session.Suites.Robust.burstRun e
    cost strict "answer info after eight reads of one-byte input frames" (b.reading && b.answered)
        b.burstMs inputBurstBudgetMs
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
    cost strict
        s!"remote discovery gives a completed job's slot to the next host\
          {if reused.isSome then "" else ", not before the listing ended"}"
        (reuse.seen.code == some 0 && (reused.isSome || !strict))
        (some (reused.getD reuse.seen.took)) deadline
    let cancel ← Linger.Target.Suites.Remote.cancelRun e
    cost strict
        s!"a chooser cancelled while its discovery is pending ends\
          {if cancel.pending then "" else ", cancelled once its discovery had ended"}"
        (cancel.code == 130 && (cancel.pending || !strict)) (some cancel.lived) deadline
    let silence := Linger.Session.Shell.Client.replySilenceMs.toNatClampNeg
    let older ← Linger.Session.Suites.Attach.olderRun e "older-silent-perf" "silent" #[]
    cost strict "attach refuses a silent daemon once its info answer is overdue"
        (older.code == 1 && older.served == some 0) (some older.ms) (silence + 1000)
    let stubborn ← Linger.Session.Suites.Attach.stubbornKillRun e
    cost strict "kill ends a program that ignores SIGHUP once its grace has passed" stubborn.killed
        (some stubborn.ms) (Linger.Session.Stop.grace + 1000)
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
        (stalled * Linger.Display.Suites.Status.summaryWindowMs / 2)

end Linger.Session.Suites.Perf
