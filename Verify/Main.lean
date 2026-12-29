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
import Linger.Session.Suites.Perf
import Verify.Runner

public section

def suites : List (String × IO UInt32) :=
  [("upgrade", Linger.Session.Suites.Upgrade.run), ("remote", Linger.Target.Suites.Remote.run),
    ("attach", Linger.Session.Suites.Attach.run), ("ci", Verify.Ci.run),
    ("watch", Linger.Session.Suites.Watch.run), ("identity", Linger.Session.Suites.Identity.run),
    ("manager", Linger.App.Suites.Manager.run), ("resume", Linger.Session.Suites.Resume.run),
    ("serve", Linger.App.Suites.Serve.run), ("interop", Linger.Import.Suites.Interop.run),
    ("status", Linger.Display.Suites.Status.run), ("table", Linger.App.Suites.Table.run),
    ("rename", Linger.Session.Suites.Rename.run), ("robust", Linger.Session.Suites.Robust.run),
    ("title", Linger.Display.Suites.Title.run), ("crash", Linger.Session.Suites.Crash.run),
    ("keyboard", Linger.Session.Suites.Keyboard.run), ("hygiene", Verify.Hygiene.run),
    ("agent", Linger.Session.Suites.Agent.run), ("delivery", Linger.Session.Suites.Delivery.run),
    ("quiet", Linger.Session.Suites.Quiet.run), ("overview", Linger.Session.Suites.Paths.run),
    ("recipes", Linger.Import.Suites.Recipes.run),
    ("graphics", Linger.Terminal.Suites.Graphics.run),
    ("terminal", Linger.Terminal.Suites.Mediation.run), ("shells", Linger.Target.Suites.Shells.run),
    ("api", Linger.App.Suites.Api.run), ("remote-live", Linger.Target.Suites.RemoteLive.run),
    ("perf", Linger.Session.Suites.Perf.run false)]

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
  | "--keeping" :: kept :: next :: args =>
    Linger.Session.Suites.Upgrade.keepStart kept next args
  | "--brief-worker" :: exe :: args =>
    Linger.Session.Suites.Crash.briefWorker exe args
  | "--mute-worker" :: muted :: exe :: args =>
    Linger.Session.Suites.Crash.muteWorker muted exe args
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
  | ["--watchless-daemon", socketPath, readyPath, mode] =>
    Linger.App.Suites.Table.watchlessDaemon socketPath readyPath mode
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
  | "--stalled-worker" :: goes :: args =>
    Linger.Session.Suites.Delivery.stalledWorker goes args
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
    let logDir ←
      match (← IO.getEnv "LINGER_LOG_DIR").filter (!·.isEmpty) with
      | some dir =>
        pure dir
      | none =>
        (·.toString) <$> IO.FS.createTempDir
    IO.println s!"  suite logs: {logDir}/linger-<suite>.out"
    let rank (name : String) : Nat := (suites.findIdx? (·.1 == name)).getD suites.length
    let ordered := (specs.toArray.qsort fun a b => rank a.1 < rank b.1).toList
    Verify.Runner.run (← IO.appPath).toString #[] logDir ordered (checkLeaks := true)
  | words =>
    match suiteRun words, words with
    | some run, _ =>
      Verify.Harness.onAllowlist run
    | none, [name] =>
      IO.eprintln s!"suites: unknown suite '{name}'"
      IO.eprintln s!"     known: {String.intercalate " " (suites.map (·.1))}"
      return 2
    | none, _ =>
      IO.eprintln s!"usage: suites <suite>   ({String.intercalate " " (suites.map (·.1))})"
      return 2
