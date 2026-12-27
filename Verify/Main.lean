module

import Linger.Session.Suites.Watch
import Linger.Display.Suites.Status
import Linger.Session.Suites.Paths
import Linger.Terminal.Suites.Graphics
import Linger.Session.Suites.Agent
import Linger.Session.Suites.Resume
import Linger.Session.Suites.Attach
import Linger.Session.Suites.Delivery
import Linger.Session.Suites.Robust
import Linger.Target.Suites.Remote
import Linger.Terminal.Suites.Mediation
import Linger.Display.Suites.Title
import Linger.Import.Suites.Recipes
import Linger.Import.Suites.Interop
import Linger.App.Suites.Manager
import Linger.App.Suites.Api
import Linger.App.Suites.Serve
import Linger.App.Suites.Table
import Linger.Target.Suites.RemoteLive
import Linger.Target.Suites.Shells
import Verify.Ci
import Verify.Hygiene
import Linger.Session.Suites.Identity
import Linger.Session.Suites.Keyboard
import Linger.Session.Suites.Quiet
import Linger.Session.Suites.Upgrade
import Linger.Session.Suites.Crash
import Linger.Session.Suites.Rename
import Linger.Session.Suites.Takeover
import Linger.Session.Suites.Perf
import Verify.Runner

public section

/-! # The `suites` executable — the pty suites, dispatched by name

One executable, one `lean_exe`, one argv dispatch: `./lake exe suites watch`.
The suites share a harness; separate executable blocks would duplicate the same
lakefile stanza.

Each suite prints `PASS <name>` / `FAIL <name>` / `SKIP <name>` per check and `FAILURES: <n>`
last; `scripts/verify.sh` supplies the exact recorded check and skip counts to the batch runner
as `<suite>:<checks>` or `<suite>:<checks>:<skips>`, which starts them the longest first
(`suites`), whose logs go to `LINGER_LOG_DIR` (by default one the run makes), and which fails
a run that leaves a scratch directory its suites created, or a daemon, running when it ends
(`Verify.Runner.run`). An unknown name is an error, not a silent success. -/

/-- Every suite by name, the longest first, by what each took on average in two runs of the suites
of `scripts/verify.sh` together, four at a time, on a loaded host (2026-12-11, at loads from 60
to 120): the batch runner starts the suites it runs in this order (`--suites`), so that the last
to start are the shortest, and no long one starts as the rest end. `ci` and `hygiene` are the
verifier's own regression checks, apart from the live product suites; `remote-live` and `perf`
are opt-in, so not in `scripts/verify.sh`. -/
def suites : List (String × IO UInt32) :=
  [("upgrade", Linger.Session.Suites.Upgrade.run), ("remote", Linger.Target.Suites.Remote.run),
    ("attach", Linger.Session.Suites.Attach.run), ("ci", Verify.Ci.run),
    ("watch", Linger.Session.Suites.Watch.run), ("identity", Linger.Session.Suites.Identity.run),
    ("manager", Linger.App.Suites.Manager.run), ("resume", Linger.Session.Suites.Resume.run),
    ("serve", Linger.App.Suites.Serve.run), ("interop", Linger.Import.Suites.Interop.run),
    ("status", Linger.Display.Suites.Status.run), ("table", Linger.App.Suites.Table.run),
    ("rename", Linger.Session.Suites.Rename.run), ("robust", Linger.Session.Suites.Robust.run),
    ("takeover", Linger.Session.Suites.Takeover.run), ("title", Linger.Display.Suites.Title.run),
    ("crash", Linger.Session.Suites.Crash.run), ("keyboard", Linger.Session.Suites.Keyboard.run),
    ("hygiene", Verify.Hygiene.run), ("agent", Linger.Session.Suites.Agent.run),
    ("delivery", Linger.Session.Suites.Delivery.run), ("quiet", Linger.Session.Suites.Quiet.run),
    ("overview", Linger.Session.Suites.Paths.run), ("recipes", Linger.Import.Suites.Recipes.run),
    ("graphics", Linger.Terminal.Suites.Graphics.run),
    ("terminal", Linger.Terminal.Suites.Mediation.run), ("shells", Linger.Target.Suites.Shells.run),
    ("api", Linger.App.Suites.Api.run),
    -- opt-in: needs a real reachable host
    ("remote-live", Linger.Target.Suites.RemoteLive.run),
    -- opt-in: reports what workloads cost on this host; `suites perf strict` fails a cost over
    -- its budget
    ("perf", Linger.Session.Suites.Perf.run false)]

/-- The suite the words `words` name: one of `suites` by its name, or one of its variants, a single
delivery check, the title suite against another binary, the remote suite's discovery checks, the
perf suite strict, the watch suite's checkpoint checks and those of a crowd, and the robust suite's
checks of a log and a names directory that would hold up the loop. `main` runs each through
`Verify.Harness.onAllowlist`, and only there. -/
def suiteRun : List String → Option (IO UInt32)
  | ["delivery", check] => some (Linger.Session.Suites.Delivery.run (some check))
  | ["title", binary] => some (Linger.Display.Suites.Title.run (some binary))
  | ["remote", "discovery"] => some Linger.Target.Suites.Remote.runDiscovery
  | ["perf", "strict"] => some (Linger.Session.Suites.Perf.run true)
  | ["watch", "checkpoint"] => some Linger.Session.Suites.Watch.runCheckpoint
  | ["watch", "crowd"] => some Linger.Session.Suites.Watch.runCrowd
  | ["robust", "stalls"] => some Linger.Session.Suites.Robust.runStalls
  | [name] => (suites.find? (·.1 == name)).map (·.2)
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  -- Not a suite: the child `Linger.Terminal.Suites.Mediation` runs under its own session's pty, because
  -- the terminal query has to be written to the session's OWN tty and read back from
  -- it — nothing on this side of the pty can do either. Five argv elements, so it can
  -- never collide with a one-element suite name.
  | ["--probe", result, ready, trigger, finish] =>
    Linger.Terminal.Suites.Mediation.probe result ready trigger finish
  | ["--winsize-probe", result] =>
    Linger.Session.Suites.Resume.winsizeProbe result
  | ["--title-probe"] =>
    Linger.Display.Suites.Title.probe
  | ["--title-attach-probe", name] =>
    Linger.Display.Suites.Title.attachProbe name
  | ["--paths-probe"] =>
    Linger.Session.Suites.Paths.probe
  | ["--poll-probe", path, ready] =>
    Linger.Session.Suites.Quiet.pollProbe path ready
  | ["--malformed-server", socketPath, readyPath] =>
    Linger.Session.Suites.Agent.malformedServer socketPath readyPath
  | ["--env-probe", path] =>
    Linger.Session.Suites.Agent.envProbe path
  | "--notify" :: lines =>
    Linger.Display.Suites.Status.notifyProbe lines
  | ["--info-server", socketPath, readyPath, mode] =>
    Linger.Session.Suites.Agent.infoServer socketPath readyPath mode
  | ["--stream-info-server", socketPath, readyPath] =>
    Linger.Session.Suites.Robust.streamInfoServer socketPath readyPath
  | "--nonblocking-stdout" :: full :: cmd :: args =>
    Linger.Session.Suites.Robust.nonblockingStdout full cmd args
  | ["--fill-stdout"] =>
    Linger.Session.Suites.Robust.fillStdout
  | ["--restart-probe"] =>
    Linger.Session.Suites.Robust.restartProbe
  | ["--ancient-daemon", socketPath, readyPath, socketLock, stateLock, mode] =>
    Linger.Session.Suites.Takeover.ancientDaemon socketPath readyPath socketLock stateLock mode
  -- Not a suite: the image of the ancient daemon, which a command runs in its own place with the
  -- words of a send (`Linger.Session.Suites.Takeover.fallbackProbe`).
  | "send" :: words =>
    Linger.Session.Suites.Takeover.fallbackProbe words
  | ["--handing-daemon", dir, id] =>
    Linger.Session.Suites.Upgrade.handingDaemon dir id
  | "--keeping" :: kept :: next :: args =>
    Linger.Session.Suites.Upgrade.keepStart kept next args
  | "--brief-worker" :: exe :: args =>
    Linger.Session.Suites.Crash.briefWorker exe args
  | ["--take-owed", bytes] =>
    Linger.Session.Suites.Crash.takeOwed bytes
  | "--losing-session" :: base :: turns =>
    Linger.Session.Suites.Keyboard.losingSession base turns
  | ["--older-daemon", socketPath, readyPath, mode] =>
    Linger.Session.Suites.Attach.olderDaemon socketPath readyPath mode
  | ["--cutting-daemon", socketPath, readyPath, countPath] =>
    Linger.Session.Suites.Attach.cuttingDaemon socketPath readyPath countPath
  | ["--held-daemon", socketPath, readyPath, ckptPath, mode] =>
    Linger.App.Suites.Table.heldDaemon socketPath readyPath ckptPath mode
  | ["--previous-daemon", socketPath, readyPath, stopPath] =>
    Linger.App.Suites.Serve.previousDaemon socketPath readyPath stopPath
  | ["--fence-daemon", base] =>
    Linger.App.Suites.Serve.fenceDaemon base
  | ["--notice-probe", dir, bin, ms] =>
    Linger.App.Suites.Serve.noticeProbe dir bin ms
  | "--discovery-ssh" :: root :: rest =>
    Linger.Target.Suites.Remote.discoverySsh root rest
  | ["--discovery-leaf", root, host] =>
    Linger.Target.Suites.Remote.discoveryLeaf root host
  | ["--discovery-info", root] =>
    Linger.Target.Suites.Remote.discoveryInfo root
  | ["--delivery-child", trigger] =>
    Linger.Session.Suites.Delivery.childProbe trigger
  | ["--delivery-flood", trigger, stop] =>
    Linger.Session.Suites.Delivery.floodProbe trigger stop
  | ["--delivery-signals", dir] =>
    Linger.Session.Suites.Delivery.signalProbe dir
  | "--api-probe" :: rest =>
    Linger.App.Suites.Api.probe rest
  | "--wait-probe" :: rest =>
    Linger.Session.Suites.Identity.waitProbe rest
  | "--manager-probe" :: rest =>
    Linger.App.Suites.Manager.probe rest
  | ["--runner-probe", dir, name] =>
    Verify.Ci.runnerProbe dir name
  | "--suites" :: entries =>
    let specs :=
      entries.filterMap fun entry => do
        let name :: count :: skipped := entry.splitOn ":" | none
        guard (suites.any (·.1 == name))
        let skips ←
          match skipped with
          | [] =>
            some 0
          | [skips] =>
            skips.toNat?
          | _ =>
            none
        return (name, ← count.toNat?, skips)
    if specs.length != entries.length then
      IO.eprintln "suites: expected known-suite:check-count or known-suite:check-count:skip-count"
      return 2
    -- `scripts/verify.sh` supplies a directory per run, so concurrent checkouts never share logs;
    -- without one, the run makes its own, since another user can predict each log's name, and the
    -- shell that writes a log follows a link planted there
    let logDir ←
      match (← IO.getEnv "LINGER_LOG_DIR").filter (!·.isEmpty) with
      | some dir =>
        pure dir
      | none =>
        (·.toString) <$> IO.FS.createTempDir
    IO.println s!"  suite logs: {logDir}/linger-<suite>.out"
    -- the longest first, in the order of `suites`, whatever the order given
    let rank (name : String) : Nat := (suites.findIdx? (·.1 == name)).getD suites.length
    let ordered := (specs.toArray.qsort fun a b => rank a.1 < rank b.1).toList
    Verify.Runner.run (← IO.appPath).toString #[] logDir ordered (checkLeaks := true)
  | words =>
    match suiteRun words, words with
    | some run, _ =>
      -- a suite runs on the environment the harness gives it alone, as every program it starts
      Verify.Harness.onAllowlist run
    | none, [name] =>
      IO.eprintln s!"suites: unknown suite '{name}'"
      IO.eprintln s!"     known: {String.intercalate " " (suites.map (·.1))}"
      return 2
    | none, _ =>
      IO.eprintln s!"usage: suites <suite>   ({String.intercalate " " (suites.map (·.1))})"
      return 2
