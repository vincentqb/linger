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
import Linger.Session.Suites.Quiet
import Linger.Session.Suites.Upgrade
import Linger.Session.Suites.Rename
import Linger.Session.Suites.Perf
import Verify.Runner

public section

/-! # The `suites` executable — the pty suites, dispatched by name

One executable, one `lean_exe`, one argv dispatch: `./lake exe suites watch`.
The suites share a harness; separate executable blocks would duplicate the same
lakefile stanza.

Each suite prints `PASS <name>` / `FAIL <name>` / `SKIP <name>` per check and `FAILURES: <n>`
last; `scripts/verify.sh` supplies the exact recorded check and skip counts to the batch runner
as `<suite>:<checks>` or `<suite>:<checks>:<skips>`, whose logs go to `LINGER_LOG_DIR` (default
`Verify.Harness.tempRoot`), and which fails a run that leaves a scratch directory its suites
created, or a daemon, running when it ends (`Verify.Runner.run`). An unknown name is an error, not
a silent success. -/

def suites : List (String × IO UInt32) :=
  [("watch", Linger.Session.Suites.Watch.run), ("status", Linger.Display.Suites.Status.run),
    ("overview", Linger.Session.Suites.Paths.run),
    ("graphics", Linger.Terminal.Suites.Graphics.run), ("agent", Linger.Session.Suites.Agent.run),
    ("resume", Linger.Session.Suites.Resume.run), ("attach", Linger.Session.Suites.Attach.run),
    ("delivery", Linger.Session.Suites.Delivery.run), ("robust", Linger.Session.Suites.Robust.run),
    ("remote", Linger.Target.Suites.Remote.run), ("shells", Linger.Target.Suites.Shells.run),
    ("terminal", Linger.Terminal.Suites.Mediation.run), ("title", Linger.Display.Suites.Title.run),
    ("recipes", Linger.Import.Suites.Recipes.run), ("interop", Linger.Import.Suites.Interop.run),
    ("manager", Linger.App.Suites.Manager.run),
    -- opt-in: needs a real reachable host, so NOT in scripts/verify.sh
    ("remote-live", Linger.Target.Suites.RemoteLive.run),
    -- opt-in: reports what workloads cost on this host, so NOT in scripts/verify.sh;
    -- `suites perf strict` fails a cost over its budget
    ("perf", Linger.Session.Suites.Perf.run false),
    -- Verifier regression checks, separate from the live product suites.
    ("ci", Verify.Ci.run), ("hygiene", Verify.Hygiene.run),
    ("identity", Linger.Session.Suites.Identity.run), ("quiet", Linger.Session.Suites.Quiet.run),
    ("upgrade", Linger.Session.Suites.Upgrade.run), ("rename", Linger.Session.Suites.Rename.run),
    ("api", Linger.App.Suites.Api.run), ("serve", Linger.App.Suites.Serve.run),
    ("table", Linger.App.Suites.Table.run)]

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
  | ["--older-daemon", socketPath, readyPath, mode] =>
    Linger.Session.Suites.Attach.olderDaemon socketPath readyPath mode
  | ["--cutting-daemon", socketPath, readyPath, countPath] =>
    Linger.Session.Suites.Attach.cuttingDaemon socketPath readyPath countPath
  | ["--previous-daemon", socketPath, readyPath, stopPath] =>
    Linger.App.Suites.Serve.previousDaemon socketPath readyPath stopPath
  | ["--fence-daemon", base] =>
    Linger.App.Suites.Serve.fenceDaemon base
  | "--discovery-ssh" :: root :: rest =>
    Linger.Target.Suites.Remote.discoverySsh root rest
  | ["--discovery-leaf", root, host] =>
    Linger.Target.Suites.Remote.discoveryLeaf root host
  | ["--discovery-info", root] =>
    Linger.Target.Suites.Remote.discoveryInfo root
  | ["--delivery-child", trigger] =>
    Linger.Session.Suites.Delivery.childProbe trigger
  | ["--delivery-server", dir] =>
    Linger.Session.Suites.Delivery.serveProbe dir
  | "--api-probe" :: rest =>
    Linger.App.Suites.Api.probe rest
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
    -- `scripts/verify.sh` supplies a directory per run, so concurrent checkouts never share logs.
    let logDir :=
      ((← IO.getEnv "LINGER_LOG_DIR").filter (!·.isEmpty)).getD (← Verify.Harness.tempRoot).toString
    IO.println s!"  suite logs: {logDir}/linger-<suite>.out"
    Verify.Runner.run (← IO.appPath).toString #[] logDir specs (checkLeaks := true)
  | ["delivery", check] =>
    Linger.Session.Suites.Delivery.run (some check)
  | ["title", binary] =>
    Linger.Display.Suites.Title.run (some binary)
  | ["remote", "discovery"] =>
    Linger.Target.Suites.Remote.runDiscovery
  | ["perf", "strict"] =>
    Linger.Session.Suites.Perf.run true
  | ["watch", "checkpoint"] =>
    Linger.Session.Suites.Watch.runCheckpoint
  | [name] =>
    match suites.find? (·.1 == name) with
    | some (_, run) =>
      run
    | none =>
      IO.eprintln s!"suites: unknown suite '{name}'"
      IO.eprintln s!"     known: {String.intercalate " " (suites.map (·.1))}"
      return 2
  | _ =>
    IO.eprintln s!"usage: suites <suite>   ({String.intercalate " " (suites.map (·.1))})"
    return 2
