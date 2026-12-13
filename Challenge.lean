module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Session
public import Linger.App.CoreSpec.Wrong
public import Linger.Display.CoreSpec
public import Linger.Display.CoreSpec.Wrong
public import Linger.Import.CoreSpec
public import Linger.Import.CoreSpec.Wrong
public import Linger.Os.CoreSpec
public import Linger.Os.CoreSpec.Wrong
public import Linger.Selector.CoreSpec
public import Linger.Selector.CoreSpec.Wrong
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Target.CoreSpec
public import Linger.Target.CoreSpec.Wrong
public import Linger.Session.WorldSpec
public import Linger.Target.WorldSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
public import Terminal.CoreCode.Title
public import Terminal.CoreCode.Vt
public import Os.WorldSpec
public import ExactJSON.Codec
public import ExactJSON.Canonical
meta import SoftwareChallenge

public section

open Linger.App Linger.Display Linger.Session Linger.Target Terminal

def Linger.App.cli : App.Cli := sorry

def Linger.App.client : App.Client.Policy Vt.Vt := sorry

def Linger.App.Serve.json : Serve.Json := sorry

def Linger.Session.wire : Wire.Codec := sorry

def Linger.App.Serve.impl : Serve.Machine Session.wire := sorry

def Linger.App.Serve.screen : Serve.Screener Vt.Vt := sorry

def Linger.App.Serve.peer : Serve.Table.Peer.Machine := sorry

def Linger.App.Serve.remote : Serve.RemoteClient := sorry

def Linger.Target.impl : Target.Targets := sorry

def Linger.Os.env : Os.Env.Policy := sorry

def Linger.Display.status : Display.Statuses := sorry

def Linger.Display.listing : Display.Listings := sorry

def Linger.Session.impl : Session.Machine Vt.Vt Replay.Plan := sorry

def Linger.Session.process : Session.Process := sorry

def Linger.Session.drive : Session.Driver := sorry

def Linger.Session.store : Checkpoint.Store Vt.Vt := sorry

def Linger.Session.names : Names.Directory := sorry

def Linger.Session.queue : Buf.Queue := sorry

def Linger.Session.framer : Session.Framing := sorry

def Linger.Selector.impl : Selector.Machine := sorry

def Linger.Import.impl : Import.Importer Vt.Vt := sorry

namespace Linger

theorem clients_see_screen :
    ClientsSeeScreen.of Session.impl Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed
      Mediation.finish Replay.start Render.screenText Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_blank :
    ¬ClientsSeeScreen.of (Session.Machine.without Effect.replays Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_drop :
    ¬ClientsSeeScreen.of (Session.Machine.without Effect.rendered Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_told :
    ¬ClientsSeeScreen.of (Session.Machine.tellsAlways Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_writes_first :
    ¬ClientsSeeScreen.of (Session.Machine.writesFirst Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_broadcast :
    ¬ClientsSeeScreen.of (Session.Machine.broadcastsReplies Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_notice :
    ¬ClientsSeeScreen.of (Session.Machine.noticesDrops Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_bare :
    ¬ClientsSeeScreen.of (Session.Machine.screenBare Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_bare_history :
    ¬ClientsSeeScreen.of (Session.Machine.historyBare Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

theorem screen_is_output :
    ScreenIsOutput.of Session.impl Vt.Vt.feed Vt.Vt.resize Mediation.feed := by sorry

@[kills screen_is_output]
theorem screen_is_output_rejects_muted :
    ¬ScreenIsOutput.of (Session.Machine.mutesScreen Session.impl) Vt.Vt.feed Vt.Vt.resize
        Mediation.feed := by
  sorry

@[kills screen_is_output]
theorem screen_is_output_rejects_fresh :
    ¬ScreenIsOutput.of (Session.Machine.bootsFresh Session.impl) Vt.Vt.feed Vt.Vt.resize
        Mediation.feed := by
  sorry

@[kills screen_is_output]
theorem screen_is_output_rejects_escaped :
    ¬ScreenIsOutput.of (Session.Machine.bootsAfter [0x1B] Session.impl) Vt.Vt.feed Vt.Vt.resize
        Mediation.feed := by
  sorry

theorem program_hears_exactly : HearsExactly.of Session.impl Vt.Vt.getModes Mediation.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_raw :
    ¬HearsExactly.of (Session.Machine.forwardsRaw Session.impl) Vt.Vt.getModes Mediation.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_unanswered :
    ¬HearsExactly.of (Session.Machine.unanswering Session.impl) Vt.Vt.getModes Mediation.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_recorded :
    ¬HearsExactly.of (Session.Machine.recordsAlways Session.impl) Vt.Vt.getModes
        Mediation.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_told :
    ¬HearsExactly.of (Session.Machine.tellsAlways Session.impl) Vt.Vt.getModes Mediation.feed := by
  sorry

theorem drops_counted : CountsDrops.of Session.impl := by sorry

@[kills drops_counted]
theorem drops_counted_rejects_blind : ¬CountsDrops.of (Session.Machine.dropBlind Session.impl) := by
  sorry

@[kills drops_counted]
theorem drops_counted_rejects_bare : ¬CountsDrops.of (Session.Machine.infoBare Session.impl) := by
  sorry

@[kills drops_counted]
theorem drops_counted_rejects_none : ¬CountsDrops.of (Session.Machine.infoNone Session.impl) := by
  sorry

theorem queue_exact (reads : Pty.Mode → ByteArray → ByteArray) (delivers : Pty.Delivers reads) :
    Buf.QueueExact Session.queue reads := by sorry

@[kills queue_exact]
theorem queue_exact_rejects_prefix :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.keepsPrefix Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_refusing :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.refusesAll Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_uncut :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.uncut Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_uncounted :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.uncounted Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_dropping :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.dropsAll Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_cutting :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.cutsAll Session.queue) reads := by
  sorry

theorem framing_exact : Session.FramingExact Session.framer Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_reordered :
    ¬Session.FramingExact (Session.Framing.reordered Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_forgetful :
    ¬Session.FramingExact (Session.Framing.forgetful Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_batched :
    ¬Session.FramingExact (Session.Framing.batched Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_quiet :
    ¬Session.FramingExact (Session.Framing.quiet Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_stalled :
    ¬Session.FramingExact (Session.Framing.stalled Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_unread :
    ¬Session.FramingExact (Session.Framing.unread Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_greedy :
    ¬Session.FramingExact (Session.Framing.greedy Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_hasty :
    ¬Session.FramingExact (Session.Framing.hasty Session.framer) Session.wire := by sorry

@[kills framing_exact]
theorem framing_exact_rejects_deaf :
    ¬Session.FramingExact (Session.Framing.deaf Session.framer) Session.wire := by sorry

theorem fields_from_owners (reportedFg seenFg : UInt32 → Option Foreground)
    (foreground : Pty.Foreground reportedFg seenFg) (reportedEcho setEcho : UInt32 → Option Bool)
    (echo : Pty.Echo reportedEcho setEcho) (received : Nat → List (List UInt8) → List (List UInt8))
    (whole : Os.Dgram.Whole received) :
    App.FieldsFromOwners.of App.cli Session.impl Mediation.feed Vt.Vt.windowTitle reportedFg seenFg
      reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_named_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.namedTwice App.cli) Session.impl Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_reset :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.resets Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_reboot :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli
                    (Session.Machine.reboots (Vt.Vt.init 1 1) Session.impl) Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_rung :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.rings Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.outputNotifies Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_forgotten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.forgetsProgress Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_rewritten :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli
                    (Session.Machine.rewritten Session.process Session.impl) Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_unreported :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.unreported Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_counted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.counted Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_window :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.windowed Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_error_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.errorWorks Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_pause_working :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.pauseWorks Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_any_output :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.anyOutput Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_unlisted :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.unlisted App.cli) Session.impl Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_detach_owns :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.detachOwnsClients App.cli) Session.impl
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_kept :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.keepsInput Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_listed_twice :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.listedTwice App.cli) Session.impl Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_human_pid :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.humanPid App.cli) Session.impl Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_machine_status :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.machineStatus App.cli) Session.impl
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_forgotten_fields :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.forgetsFields Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_hidden_fields :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.hidesFields Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_never_asks :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.neverAsks Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_no_fgpid :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.omits "fgpid" Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_no_fgdir :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.omits "fgdir" Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_no_echo :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.omits "echo" Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_unobserved :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.unobserved Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_unnotified :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.unnotified Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_peek :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.peeks Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_noted_capture :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.notesCapture Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_rung_on_close :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.ringsOnClose Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_starting :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.saysStarting Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_dropped_metadata :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.dropsMetadata Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_fields_first :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.fieldsFirst Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_hidden_metadata :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.hidesMetadata Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

theorem writers_only : WritersOnly.of Session.impl Vt.Vt.colCount Vt.Vt.rowCount := by sorry

@[kills writers_only]
theorem writers_only_rejects_kept :
    ¬WritersOnly.of (Session.Machine.keepsInput Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_watched :
    ¬WritersOnly.of (Session.Machine.watcherSizes Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_unsized :
    ¬WritersOnly.of (Session.Machine.without Effect.resizes Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_moded :
    ¬WritersOnly.of (Session.Machine.watchesUnsized Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_silent :
    ¬WritersOnly.of (Session.Machine.without Effect.refuses Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_stopped_on_malformed :
    ¬WritersOnly.of (Session.Machine.stopsOnMalformed Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_all_writable :
    ¬WritersOnly.of (Session.Machine.writesAll Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_pty_only :
    ¬WritersOnly.of (Session.Machine.resizesPtyOnly Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_noted_unknown :
    ¬WritersOnly.of (Session.Machine.notesUnknown Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_noted_close :
    ¬WritersOnly.of (Session.Machine.notesClose Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_deaf_detach :
    ¬WritersOnly.of (Session.Machine.detachDeaf Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_deaf_upgrade :
    ¬WritersOnly.of (Session.Machine.upgradeDeaf Session.impl) Vt.Vt.colCount Vt.Vt.rowCount := by
  sorry

theorem input_unrecorded : InputUnrecorded.of Session.impl := by sorry

@[kills input_unrecorded]
theorem input_unrecorded_rejects_kept :
    ¬InputUnrecorded.of (Session.Machine.keepsInput Session.impl) := by sorry

@[kills input_unrecorded]
theorem input_unrecorded_rejects_echoed :
    ¬InputUnrecorded.of (Session.Machine.echoesInput Session.impl) := by sorry

theorem user_alone :
    Os.env.dirMode = 0o700 ∧
      Os.env.fileMode = 0o600 ∧
      (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
      ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_shared_dirs :
    ¬((Os.Env.sharedDirs Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedDirs Os.env).fileMode = 0o600 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_shared_files :
    ¬((Os.Env.sharedFiles Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedFiles Os.env).fileMode = 0o600 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_tcp :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        (∀ (dir id : String),
          ((Process.listensTcp Session.process).listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String),
          (Process.listensTcp Session.process).listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_nothing :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        (∀ (dir id : String),
          ((Process.listensNothing Session.process).listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String),
          (Process.listensNothing Session.process).listens dir id = Session.listensOf dir id) := by
  sorry

theorem cli_one_meaning : App.CliOneMeaning App.cli Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_selector :
    ¬App.CliOneMeaning (App.Cli.noSelector App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_crossed :
    ¬App.CliOneMeaning (App.Cli.crossed App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_outside :
    ¬App.CliOneMeaning (App.Cli.timesOut App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_bare :
    ¬App.CliOneMeaning (App.Cli.bare App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_aliased :
    ¬App.CliOneMeaning (App.Cli.aliased App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_hardcoded :
    ¬App.CliOneMeaning (App.Cli.hardcoded App.cli Terminal.Mediation.versionNumber)
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_attach_by_name :
    ¬App.CliOneMeaning (App.Cli.attachByName App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_hidden :
    ¬App.CliOneMeaning (App.Cli.hidden App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_stale_help :
    ¬App.CliOneMeaning (App.Cli.staleHelp App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_argless :
    ¬App.CliOneMeaning (App.Cli.argless App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_indented :
    ¬App.CliOneMeaning (App.Cli.indented App.cli) Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_one_word :
    ¬App.CliOneMeaning (App.Cli.refusesOneWord App.cli) Terminal.Mediation.versionNumber := by sorry

theorem one_request :
    App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote Target.impl
      Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_crossed :
    ¬App.Serve.OneRequest (App.Serve.Json.crossedCalls App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_outside :
    ¬App.Serve.OneRequest (App.Serve.Json.outside App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_cli :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.asCli App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_unshaken :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unshaken App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_remote_crossed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.crossed App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_lenient :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.lenient App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_modeless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.modeless App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_trusting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.trusting App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.doubting App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_keys_trusting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.keysTrusting App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_size_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.sizeDoubting App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_reinitialized :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.reinitialized App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_miscoded :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.miscoded App.Serve.impl App.Serve.json.reader) App.Serve.remote
        Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_mute :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.mute App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_by_status :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.byStatus App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_unscrubbed :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unscrubbed App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_unqualified :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unqualified App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_one_word :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.oneWord Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_asks_none :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.asksNone App.Serve.impl App.Serve.json.reader) App.Serve.remote
        Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_watches_none :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.watchesNone App.Serve.impl App.Serve.json.result) App.Serve.remote
        Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_name_only :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.nameOnly App.Serve.remote) Target.impl Display.status := by
  sorry

theorem serve_is_jsonrpc :
    App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.impl
      Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_crossed :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.crossedMethods App.Serve.json) ExactJSON.Value.read
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_strict :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.strict App.Serve.json) ExactJSON.Value.read App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_dataless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.dataless App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_one_by_one :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.oneByOne App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_eager :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.eager App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_chatty :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.chatty App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_defaulted :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.defaulted App.Serve.json) ExactJSON.Value.read
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_blind_to_many :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.blindToMany App.Serve.json) ExactJSON.Value.read
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_handshakeless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.handshakeless App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_self_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.selfReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_any_version :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.anyVersion App.Serve.impl App.Serve.json.reader
          Terminal.Mediation.versionNumber App.cli.build)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_own_version :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.ownVersion App.Serve.impl App.Serve.json.reader)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_misasked :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.misasked App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_types_always :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.typesAlways App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_null_subscribe :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.nullId App.Serve.impl "sessions/subscribe")
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_list_once :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.listOnce App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unclosed :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.unclosed App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_null_watch :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.nullId App.Serve.impl "session/history") Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_kept :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.kept App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_off_build :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read App.Serve.impl
        Terminal.Mediation.versionNumber (App.Cli.offBuild App.cli) := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_never_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.neverReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unanswered :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.Value.read
        (App.Serve.Machine.unanswered App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

theorem subscriptions_exact :
    App.Serve.SubscriptionsExact
      (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
      Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
      Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
      Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untrimmed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untrimmed App.Serve.screen
          (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow))
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_uncounted :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.uncounted App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unpainted :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unpainted App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unframed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unframed App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_done_anyway :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json (App.Cli.doneAnyway App.cli) App.Serve.screen
        App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_every_line :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyLine App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_change :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstChange App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_chatty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.chatty App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_queued :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.queued App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_keep_all :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepAll App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_undecoded :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.undecoded App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unmarked :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmarked App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_spelled_shadow :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.spelledShadow App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_every_row :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyRow App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_row :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstRow App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_rows :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepsRows App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_gridless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.gridless App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unrelayed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unrelayed App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_types_always :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.typesAlways App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_hasty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.hasty App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_written :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.written App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_early :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.early App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_drops_confirmed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.dropsConfirmed App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_keyless_dropped :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keylessDropped App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_agreeable :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.agreeable App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_frames_first :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.framesFirst App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_typist :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.typist App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_eager :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.eager App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_late_parser :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.lateParser App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_bottomless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bottomless App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_newlined :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.newlined App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_trailing_pens :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.trailingPens App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_empty_run :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptyRun App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unmerged :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmerged App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_one_based :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.oneBased App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untitled :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitled App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_transposed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.transposed App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_penless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.penless App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_empty_span :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptySpan App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_cell_runs :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cellRuns App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_held_size :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.heldSize App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_cursor_room :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cursorRoom App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_clears_below :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.clearsBelow App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_shifted_bits :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.shiftedBits App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_bare_blanks :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bareBlanks App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_added_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.addedTwice App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_never_removes :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.neverRemoves App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_removed_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.removedTwice App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_always_cursor :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysCursor App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_always_title :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysTitle App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_zero_based :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.zeroBased App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untitled_frames :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitledFrames App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_rows_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.rowsTwice App.Serve.screen) App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unsplit :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.unsplit App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_endless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.endless App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unnamed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.unnamed App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_text_keys :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen
        (App.Serve.RemoteClient.textKeys App.Serve.remote) Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_uncounted_log :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.uncountedLog App.Serve.screen) App.Serve.remote Vt.Vt.colCount
        Render.utf8s Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_history_shown :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.historyShown App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_history_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_history_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .look .history App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_drops_unsent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.dropsUnsent App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_history_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .history App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unopened_update :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unopenedUpdate App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_unopened_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .attaching App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_framing_ignored :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.framingIgnored App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_silent_reads :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.silentReads App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .read .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_notifies_first :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.notifiesFirst App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_lossy :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lossy App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_empty_output :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.emptyOutput App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_holds_updates :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.holdsUpdates App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screen_unshown :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.screenUnshown App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_asked_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .look .asked App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screen_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screen_flushed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookFlushes .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_chatty_screen :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.chattyScreen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_screen_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .screen App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tells_once :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.tellsOnce App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_retells :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.retells App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_forgets_latest :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.forgetsLatest App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_opening_notifies :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.openingNotifies App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_opens_once :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.opensOnce App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_opened_empty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.openedEmpty App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_closes_when_empty :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.closesWhenEmpty App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_sampled_told :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.sampledTold App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_listing_only :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.firstListingOnly App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_table_as_attach :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.tableAsAttach App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_flushed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookFlushes .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_read_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .read .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_tabling_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .read .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_parted_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.partedLook App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_parting_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .parting .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_tabling_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .parting .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_tabling_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .ending .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_tabling_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_table_sent :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.lookSends .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_look :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .look .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_break_unsettled :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.breakUnsettled App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_table_framing_ignored :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.tableFramingIgnored App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .read .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_read :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .read .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .parting .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .parting .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_parted_to_told :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.partedToTold App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .flush .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_flush :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .flush .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .ending .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_end :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .ending .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_input :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .input .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_stream_input :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .input .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_unopened_input :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .input .attaching App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .resize .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .table App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .resize .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_stream_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_stream_resize_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .resize .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_unopened_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .attaching App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_tabling_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .resize .tabling App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_stream_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.mutesOn .parting .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_parted_ends :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.partedEnds App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_parting :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .parting .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_reply :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.keepsOn .reply .stream App.Serve.impl) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_stream_reply_answers :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText
        (App.Serve.Machine.answersOn .reply .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_hostless_table :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.hostless .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_hostless_attach :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.hostless .attach App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_writable_table :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.startsWritable .table App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_writable_state :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.startsWritable .state App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_counts_frames :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.countsFrames App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ended_always :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.endedAlways App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ended_read_only :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.endedReadOnly App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_crossed :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.crossed App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_square :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.square App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_blind_to_many :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.blindToMany App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_restarts :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.restarts App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unclosing :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.unclosing App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_peer_answer :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.keepsOn .answer App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_peer_refusal :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.keepsOn .refusal App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_dataless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.dataless App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ignores_invalid :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.ignoresInvalid App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_null_id :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.nullId App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_null_refusal :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.nullRefusal App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_takes_refusals :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.takesRefusals App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_eager_resize :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.eagerOn .resize App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_sizes_twice :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.sizesTwice App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_passes_through :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.passesThrough App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_whole_params :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.wholeParams App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_peer_update :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText App.Serve.impl App.Serve.json App.cli App.Serve.screen App.Serve.remote
        Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        (Serve.Table.Peer.Machine.keepsOn .update App.Serve.peer) := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_detach_kept :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.detachKept App.Serve.impl App.Serve.json.reader)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s
        Render.dropTrailingBlanks App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unopened :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.unopened App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_toldless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.toldless App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_latestless :
    ¬App.Serve.SubscriptionsExact
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Render.screenText
        Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes Vt.Vt.windowTitle Render.textChar
        Render.rowText (App.Serve.Machine.latestless App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote Vt.Vt.colCount Render.utf8s Render.dropTrailingBlanks
        App.Serve.peer := by
  sorry

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip.of Session.wire Session.impl Session.store Vt.Vt.init Vt.Vt.feed
      Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.silent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.uncut Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.anyLevel Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.asSent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.dropsProtocol Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_broken :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.broken Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unreported Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", []⟩) Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_level_only :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.levelOnly Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_stale_header :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.staleHeader Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_falls_back :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.fallsBack Session.store ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", []⟩)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unreaped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.unreaped Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_leaves_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.leavesRunning Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_presumes_success :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.presumesSuccess Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_answers_missing :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.answersMissing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable afterSave := by
  sorry

theorem names_one_to_one
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) :
    App.NamesOneToOne placed Session.names Target.impl := by sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_stale :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.stale Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_reid :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.reid Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_self :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.selfClaimed Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_bare :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.bare Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_move :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.alwaysMoves Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_replace :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.replacing Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_keyed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.keysOnly Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_any_name :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyKey Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_any_target :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyTarget Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_any_hosts :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyHosts Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_unguarded :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.unguarded Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_entries_only :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.entriesOnly Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_kept_old :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.keepsOld Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_dropped_id :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.dropsId Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_reserving :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.reserving Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_evicting :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.evicting Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_no_separator :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.noSeparator Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_unspelled :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.unspelled Session.names) Target.impl := by
  sorry

theorem one_owner (grant : Claim.State → Nat → Nat → Bool) (exclusive : Claim.Exclusive grant) :
    App.OneOwner grant Session.names Session.process Import.impl := by sorry

@[kills one_owner]
theorem one_owner_rejects_socket :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.socketOnly Session.names) Session.process
            Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_take :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.takesHeld Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_saved :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.ignoresSaved Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_proceed :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.alwaysRuns Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never_runs :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverRuns Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_started :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.claimsStarted Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_unsaved :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.beginsUnsaved Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never_begins :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverBegins Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names Session.process
            (Import.Importer.listsNothing Import.impl) := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_overwrite :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names Session.process
            (Import.Importer.overwrites Import.impl) := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_kept :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.keepsLocks Session.names) Session.process
            Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never_enters :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.neverEnters Session.names) Session.process
            Import.impl := by
  sorry

theorem runs_what_was_asked : Start.RunsWhatWasAsked Mediation.versionNumber Session.process := by
  sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_passing :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.unsetsNone Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_own :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.keepsOwn Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_inherited :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.inheritsIgnored Session.process) := by
  sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_silent :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.dirOnly Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_through_shell :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.throughShell Session.process) := by
  sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_cli_only :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber (Process.cliOnly Session.process) := by sorry

theorem ending_protocol : EndingProtocol.of Session.impl := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_recorded :
    ¬EndingProtocol.of (Session.Machine.recordsAlways Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_told :
    ¬EndingProtocol.of (Session.Machine.tellsAlways Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_dropped :
    ¬EndingProtocol.of (Session.Machine.without Effect.isFinalScreen Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unstopped :
    ¬EndingProtocol.of (Session.Machine.without Effect.stops Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unsaved :
    ¬EndingProtocol.of (Session.Machine.without Effect.saves Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_silent :
    ¬EndingProtocol.of (Session.Machine.without Effect.tells Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_hung_up :
    ¬EndingProtocol.of (Session.Machine.closesFirst Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_ended_on_load :
    ¬EndingProtocol.of (Session.Machine.endsOnLoad Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_noted :
    ¬EndingProtocol.of (Session.Machine.notesEnd Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_deaf_wait :
    ¬EndingProtocol.of (Session.Machine.waitDeaf Session.impl) := by sorry

theorem stops_exactly (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
    (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone) (member reaches : Nat → Nat → Bool)
    (group : Os.Signal.Group member reaches) :
    StopsExactly.of Session.impl Session.process o pre ev id m gone member reaches := by sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_exits :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.killExits Session.impl) Session.process o pre ev id m
                gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_closed :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.stopsOnClose Session.impl) Session.process o pre ev
                id m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_exits_on_close :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.exitsOnClose Session.impl) Session.process o pre ev
                id m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_pid :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.pidOnly Session.process) o pre ev id m gone
                member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_saves_on_output :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.savesOnOutput Session.impl) Session.process o pre ev
                id m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_drops_on_failure :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.dropsOnFailure Session.impl) Session.process o pre ev
                id m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_noted_kill :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.notesKill Session.impl) Session.process o pre ev id m
                gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_noted_close :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.notesClose Session.impl) Session.process o pre ev id
                m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_term_first :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.termFirst Session.process) o pre ev id m gone
                member reaches := by
  sorry

theorem answers_true (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave) :
    App.AnswersTrue.of Session.store Import.impl App.client Session.process Session.impl
      afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store (Import.Importer.hangsUp Import.impl) App.client
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.alwaysResumes App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of (Checkpoint.Store.unknowing Session.store) Import.impl App.client
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_failed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitFails App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_drain :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.drainOnly App.client Session.process.drainTimeoutMs) Session.process
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unread_patience :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.unreadPatience App.client Session.process.drainTimeoutMs) Session.process
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_slow_drain :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client
            (Process.slowDrain Session.process) Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_lock :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.byLock App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_saved_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client Session.process
            (Session.Machine.savedUnknown Session.impl) afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client Session.process
            (Session.Machine.silent Session.impl) afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unconfirmed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unconfirmed App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_confirms_drops :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.confirmsDrops App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unsent_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unsentUnknown App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_untold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.untold App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_saved_as_killed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.savedAsKilled App.client Session.store) Session.process Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_visits_as_waits :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.visitsAsWaits App.client Session.store) Session.process Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_missing_ended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.missingEnded App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_waits_on_saved :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitsOnSaved App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_restarted_hold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.restartsHold App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_late_asked :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .asked)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_late_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .held)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_looks_once :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.looksOnce App.client)
            Session.process Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_daemon_as_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.daemonAsHeld App.client)
            Session.process Session.impl afterSave := by
  sorry

theorem starts_once : App.StartsOnce App.client := by sorry

@[kills starts_once]
theorem starts_once_rejects_restarts : ¬App.StartsOnce (App.Client.restarts App.client) := by sorry

@[kills starts_once]
theorem starts_once_rejects_never : ¬App.StartsOnce (App.Client.neverStarts App.client) := by sorry

theorem daemon_performs_model : Driver.PerformsModel Session.drive := by sorry

@[kills daemon_performs_model]
theorem daemon_performs_model_rejects_deaf : ¬Driver.PerformsModel (Driver.deaf Session.drive) := by
  sorry

@[kills daemon_performs_model]
theorem daemon_performs_model_rejects_restless :
    ¬Driver.PerformsModel (Driver.restless Session.drive) := by sorry

theorem bounded : App.Bounded.of Session.impl Session.process App.client Import.impl := by sorry

@[kills bounded]
theorem bounded_rejects_crowded :
    ¬App.Bounded.of (Session.Machine.crowded Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_overfull :
    ¬App.Bounded.of (Session.Machine.overfull Vt.Vt.colCount Session.impl) Session.process
        App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_oversize :
    ¬App.Bounded.of (Session.Machine.oversends Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_late :
    ¬App.Bounded.of (Session.Machine.repliesLate Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_twice :
    ¬App.Bounded.of (Session.Machine.resizesTwice Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_poll :
    ¬App.Bounded.of (Session.Machine.polls Session.impl) Session.process App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_polling :
    ¬App.Bounded.of Session.impl (Process.polling Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_skipping :
    ¬App.Bounded.of Session.impl (Process.skipsBusy Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_eager :
    ¬App.Bounded.of Session.impl (Process.eager Session.process) App.client Import.impl := by sorry

@[kills bounded]
theorem bounded_rejects_waiting :
    ¬App.Bounded.of Session.impl (Process.waitsAlways Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_held :
    ¬App.Bounded.of Session.impl Session.process (App.Client.heldThrough App.client)
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_unwritten :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesNothing App.client)
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_unlocked :
    ¬App.Bounded.of Session.impl Session.process (App.Client.readsUnlocked App.client)
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_inside :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesInside App.client)
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_unbounded :
    ¬App.Bounded.of Session.impl Session.process App.client
        (Import.Importer.uncapped Import.impl) := by
  sorry

@[kills bounded]
theorem bounded_rejects_keeps_nothing :
    ¬App.Bounded.of Session.impl Session.process App.client
        (Import.Importer.keepsNothing Import.impl) := by
  sorry

theorem patient :
    App.Patient Session.process Session.names App.client Import.impl Display.listing := by sorry

@[kills patient]
theorem patient_rejects_brief_claim :
    ¬App.Patient (Process.claimsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_probe :
    ¬App.Patient (Process.probesBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_reply :
    ¬App.Patient (Process.repliesBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_lock :
    ¬App.Patient Session.process (Names.Directory.locksBriefly Session.names) App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_summary :
    ¬App.Patient Session.process Session.names (App.Client.summarizesBriefly App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_start :
    ¬App.Patient Session.process Session.names (App.Client.startsBriefly App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_socket :
    ¬App.Patient Session.process Session.names (App.Client.listensBriefly App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_upgrade :
    ¬App.Patient Session.process Session.names (App.Client.upgradesBriefly App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_look :
    ¬App.Patient Session.process Session.names (App.Client.looksBriefly App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_export :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.exportsBriefly Import.impl) Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_command :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.commandsBriefly Import.impl) Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_drain :
    ¬App.Patient (Process.drainsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_brief_stop :
    ¬App.Patient (Process.stopsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_waits_out_owner :
    ¬App.Patient Session.process (Names.Directory.waitsOutOwner Session.names) App.client
        Import.impl Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_unheld :
    ¬App.Patient Session.process Session.names App.client Import.impl
        (Display.Listings.unheld Display.listing) := by
  sorry

theorem upgrade_continues (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) :
    App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
      Vt.Vt.quiet Session.impl Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_rebuilt :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet (Session.Machine.rebuilt Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_lossy :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet (Session.Machine.dropsOwed Session.impl) Session.process App.client
            exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_closing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet (Session.Machine.closesAsker Session.impl) Session.process App.client
            exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_resumed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet (Session.Machine.resumesHanded Session.impl) Session.process App.client
            exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unconnected :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.dropsConns Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unprobed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.unprobed Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unasked :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.skipsTake Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_credulous :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl (Process.takesAll Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_kept :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl Session.process (App.Client.keeps App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_equal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl Session.process (App.Client.anyBuild App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_watcher :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Vt.Vt.quiet Session.impl Session.process (App.Client.anyMode App.client) exec := by
  sorry

theorem resume_restores :
    App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.Machine.bootsBlank (Vt.Vt.init 1 1) Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_forgetful :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.Machine.forgetsFields Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores.of (App.Client.damagedAsMissing App.client Session.store) Session.store
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl
        Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_saved_as_command :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.savedAsCommand Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_command_as_saved :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.commandAsSaved Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_always_captured :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.alwaysCaptured Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores.of (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores.of (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_tiny :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.Machine.freshFrom (Vt.Vt.init 1 1) Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_dirless :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.Machine.dirless Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_blank_screens :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.blankScreens Import.impl Vt.Vt.init) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_uncaptured :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.uncaptured Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_unlabelled :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable Session.impl (Import.Importer.unlabelled Import.impl) := by
  sorry

theorem writes_clean :
    App.WritesClean.of Display.listing App.Serve.json Session.impl Selector.impl Terminal.Title.ansi
      Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
      Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_row :
    ¬App.WritesClean.of (Display.Listings.escapedRow Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset :
    ¬App.WritesClean.of (Display.Listings.resetting Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_raw :
    ¬App.WritesClean.of Display.listing (App.Serve.Json.raw App.Serve.json) Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_raw_notice :
    ¬App.WritesClean.of (Display.Listings.rawNotice Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_info :
    ¬App.WritesClean.of Display.listing App.Serve.json (Session.Machine.escapedInfo Session.impl)
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_frames :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetFrames Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_updates :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetUpdates Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_on_enter :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetOnEnter Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_on_exit :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetOnExit Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_erased_rows :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.erasesRows Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  sorry

theorem signals_standard : App.Signals.Standard App.cli Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_zero :
    ¬App.Signals.Standard (App.Cli.zero App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_lumped :
    ¬App.Signals.Standard (App.Cli.lumped App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_alike :
    ¬App.Signals.Standard App.cli (Process.alike Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_presence :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.colorByPresence Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_fixed :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.fixedShell Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_never :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.neverDetaches Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_shared :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.sharedRemotes Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_gone :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.goneResume Os.env) := by sorry

theorem crash_costs_last_save (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) :
    App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
      Vt.Vt.quiesce Vt.Vt.Decodable Session.impl afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_fresh :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of (App.Client.alwaysFresh App.client) Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_unsaved :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.without Effect.saves Session.impl)
            afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_never :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.neverWakes Session.impl) afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_clean_boot :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.cleanBoot Session.impl) afterCrash := by
  sorry

@[kills crash_costs_last_save]
theorem crash_costs_last_save_rejects_unretried :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.failDeaf Session.impl) afterCrash := by
  sorry

theorem status_declared : App.StatusDeclared Display.status Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_idle :
    ¬App.StatusDeclared (Display.Statuses.allIdle Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_lumped :
    ¬App.StatusDeclared (Display.Statuses.lumped Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_single :
    ¬App.StatusDeclared (Display.Statuses.single Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_unknown_icon :
    ¬App.StatusDeclared (Display.Statuses.unknownIcon Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_count :
    ¬App.StatusDeclared (Display.Statuses.counting Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_unknown_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.unknownRows Display.listing) := by sorry

@[kills status_declared]
theorem status_declared_rejects_idle_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.idleRows Display.listing) := by sorry

@[kills status_declared]
theorem status_declared_rejects_swapped_icons :
    ¬App.StatusDeclared (Display.Statuses.swappedIcons Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_swapped_words :
    ¬App.StatusDeclared (Display.Statuses.swappedWords Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_one_mark :
    ¬App.StatusDeclared (Display.Statuses.oneMark Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_blank_idle :
    ¬App.StatusDeclared (Display.Statuses.blankIdle Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_dash :
    ¬App.StatusDeclared (Display.Statuses.dashNone Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_paused_unknown :
    ¬App.StatusDeclared (Display.Statuses.pausedUnknown Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_unread_none :
    ¬App.StatusDeclared (Display.Statuses.unreadNone Display.status) Display.listing := by sorry

@[kills status_declared]
theorem status_declared_rejects_ended_ok :
    ¬App.StatusDeclared Display.status (Display.Listings.endedOk Display.listing) := by sorry

@[kills status_declared]
theorem status_declared_rejects_peer_live :
    ¬App.StatusDeclared Display.status (Display.Listings.peerLive Display.listing) := by sorry

@[kills status_declared]
theorem status_declared_rejects_remote_saved :
    ¬App.StatusDeclared Display.status (Display.Listings.remoteSaved Display.listing) := by sorry

theorem views_stable :
    App.ViewsStable.of Selector.impl
      (fun v : Vt.Vt =>
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Vt.stick v).top = 0 ∧
          (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
      Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_resort :
    ¬App.ViewsStable.of (Selector.Machine.resorting Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_top :
    ¬App.ViewsStable.of (Selector.Machine.toTop Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_full :
    ¬App.ViewsStable.of (Selector.Machine.repaintsAll Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_polling :
    ¬App.ViewsStable.of (Selector.Machine.polling Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_unheld :
    ¬App.ViewsStable.of (Selector.Machine.unheld Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_window :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount
        (Session.Machine.windowed Session.impl) Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_first :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.summaryFirst Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.everySample Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_self :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.withSelf Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_before_attach :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.beforeAttach Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_arrival :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.arrival Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_activity :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.byActivity Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_done_above :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.doneAboveLive Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_ended_above_saved :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.endedAboveSaved Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_none :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.unordered Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_lexicographic :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.lexicographic Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_relist_clears :
    ¬App.ViewsStable.of (Selector.Machine.relistClears Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_stale_descriptions :
    ¬App.ViewsStable.of (Selector.Machine.staleDescriptions Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_listed_order :
    ¬App.ViewsStable.of (Selector.Machine.listedOrder Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_enter_clears :
    ¬App.ViewsStable.of (Selector.Machine.enterClears Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_focus_always :
    ¬App.ViewsStable.of (Selector.Machine.focusAlways Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_self_update :
    ¬App.ViewsStable.of (Selector.Machine.selfUpdate Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_forgets_frame :
    ¬App.ViewsStable.of (Selector.Machine.forgetsFrame Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_anew_twice :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.anewTwice Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_drops_unknown :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.dropsUnknown Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_reflexive :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.reflexiveBefore Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_length_first :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.lengthFirst Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_relist_top :
    ¬App.ViewsStable.of (Selector.Machine.relistsTop Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_silent_notice :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.silentNotice Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_titleless :
    ¬App.ViewsStable.of Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl
        (Display.Listings.titleless Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_relists_read_only :
    ¬App.ViewsStable.of (Selector.Machine.relistsReadOnly Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_undescribed :
    ¬App.ViewsStable.of (Selector.Machine.undescribed Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_enters_read_only :
    ¬App.ViewsStable.of (Selector.Machine.entersReadOnly Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing := by
  sorry

theorem chooser_shows :
    Selector.Picker.Shows Selector.impl
      (fun v : Vt.Vt =>
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Vt.stick v).top = 0 ∧
          (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
      Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Display.status Display.listing
      Terminal.Vt.charWidth := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_blank :
    ¬Selector.Picker.Shows (Selector.Machine.blank Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Display.status Display.listing
        Terminal.Vt.charWidth := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_hidden_query :
    ¬Selector.Picker.Shows (Selector.Machine.hidesQuery Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Display.status Display.listing
        Terminal.Vt.charWidth := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_fixed_cursor :
    ¬Selector.Picker.Shows (Selector.Machine.fixedCursor Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Display.status Display.listing
        Terminal.Vt.charWidth := by
  sorry

theorem listing_exact :
    App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
      App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_reply :
    ¬App.ListingExact (Display.Listings.asReplied Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_every_field :
    ¬App.ListingExact (Display.Listings.everyField Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_described :
    ¬App.ListingExact (Display.Listings.described Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_overflow :
    ¬App.ListingExact
        (Display.Listings.overflowing Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_join :
    ¬App.ListingExact (Display.Listings.joined Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_all :
    ¬App.ListingExact (Display.Listings.oneCell Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_tsv :
    ¬App.ListingExact (Display.Listings.tsv Display.listing) Display.status Terminal.Render.textChar
        Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_own :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines (Selector.Machine.ownList Selector.impl) Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_memory :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.recordsNothing Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_single :
    ¬App.ListingExact Display.listing (Display.Statuses.single Display.status)
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_raw :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        (App.Serve.Json.raw App.Serve.json) ExactJSON.encodeLines Selector.impl Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unstatused :
    ¬App.ListingExact (Display.Listings.unstatused Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_undescribed :
    ¬App.ListingExact (Display.Listings.undescribed Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_repeated_program :
    ¬App.ListingExact (Display.Listings.repeatsProgram Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_cut_whole :
    ¬App.ListingExact (Display.Listings.cutWhole Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_cut_name :
    ¬App.ListingExact (Display.Listings.cutName Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_socket :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsSocket Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_checkpoint :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsCheckpoint Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_entry :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsEntry Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_notify :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsNotify Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_lists_all :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.listsAll Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_overflow_joined :
    ¬App.ListingExact (Display.Listings.overflowJoined Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_name_only :
    ¬App.ListingExact (Display.Listings.nameOnly Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unknown_live :
    ¬App.ListingExact (Display.Listings.unknownLive Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_peer_unknown :
    ¬App.ListingExact (Display.Listings.peerUnknown Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_silent :
    ¬App.ListingExact (Display.Listings.silent Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_silent_in_color :
    ¬App.ListingExact (Display.Listings.silentInColor Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_programless :
    ¬App.ListingExact (Display.Listings.programless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_width_bare :
    ¬App.ListingExact
        (Display.Listings.widthBare Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_blank_cells :
    ¬App.ListingExact (Display.Listings.blankCells Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unnoticed :
    ¬App.ListingExact (Display.Listings.unnoticed Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_foregroundless :
    ¬App.ListingExact (Display.Listings.foregroundless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_dirless :
    ¬App.ListingExact (Display.Listings.dirless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_ageless :
    ¬App.ListingExact (Display.Listings.ageless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unwatched :
    ¬App.ListingExact (Display.Listings.unwatched Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_extra_cell :
    ¬App.ListingExact (Display.Listings.extraCell Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_blank_after :
    ¬App.ListingExact (Display.Listings.blankAfter Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  sorry

theorem chooser_explicit : Selector.Picker.Explicit Selector.impl Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit (Selector.Machine.fixed Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit (Selector.Machine.createsEmpty Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit (Selector.Machine.createsAny Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Machine.eofCancels Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelling Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Machine.clamped Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit (Selector.Machine.queryLength Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.impl (Display.Listings.shortHidden Display.listing) := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_cancel_accepts :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelAccepts Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_folded :
    ¬Selector.Picker.Explicit (Selector.Machine.createsFolded Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_unmatched :
    ¬Selector.Picker.Explicit (Selector.Machine.createsUnmatched Selector.impl)
        Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_up_stops :
    ¬Selector.Picker.Explicit (Selector.Machine.upStops Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_inert :
    ¬Selector.Picker.Explicit (Selector.Machine.inert Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_deaf :
    ¬Selector.Picker.Explicit (Selector.Machine.deaf Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_keeps_screen :
    ¬Selector.Picker.Explicit (Selector.Machine.keepsScreen Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_draws_over :
    ¬Selector.Picker.Explicit (Selector.Machine.drawsOver Selector.impl) Display.listing := by sorry

end Linger
