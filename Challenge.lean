module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Linger.App.CoreSpec.Ops
public import Linger.App.CoreSpec.Session
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreSpec.Wrong.Serve
public import Linger.Display.CoreSpec
public import Linger.Display.CoreSpec.Wrong
public import Linger.Import.CoreSpec
public import Linger.Import.CoreSpec.Wrong
public import Linger.Os.CoreSpec
public import Linger.Os.CoreSpec.Wrong
public import Linger.Selector.CoreSpec
public import Linger.Selector.CoreSpec.Ops
public import Linger.Selector.CoreSpec.Wrong
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Attach
public import Linger.Session.CoreSpec.Formats
public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreSpec.Laws
public import Linger.Session.CoreSpec.Offer
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreSpec.Wrong.Hold
public import Linger.Target.CoreSpec
public import Linger.Target.CoreSpec.Wrong
public import Linger.Session.WorldSpec
public import Linger.Target.WorldSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Parser
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Keys
public import Terminal.CoreCode.Title
public import Terminal.CoreCode.Vt
public import Terminal.CoreCode.Ops
public import Fuzzy.CoreCode
public import Os.WorldSpec
public import ExactJSON.Canonical
public import ExactJSON.ReadSpec
meta import SoftwareChallenge

public section

open Linger.App Linger.Display Linger.Session Linger.Target Terminal

def Linger.App.cli : App.Cli := sorry

def Linger.App.client : App.Client.Policy Vt.Vt := sorry

def Linger.App.Serve.json : Serve.Json := sorry

def Linger.Session.wire : Wire.Codec := sorry

def Linger.App.Serve.impl : Serve.Machine := sorry

def Linger.App.Serve.here : Serve.Here := sorry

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

def Linger.Session.talk : Hold.Talk := sorry

def Linger.Session.eventNotes : Hold.Notes := sorry

def Linger.Session.holder : Hold.Holder := sorry

def Linger.Session.worker : Hold.Worker := sorry

def Linger.Session.store : Checkpoint.Store Vt.Vt := sorry

def Linger.Session.names : Names.Directory := sorry

def Linger.Session.offer : Session.Offer.Offers Vt.Vt := sorry

def Linger.Session.attach : Session.Attach.Machine Vt.Parser := sorry

def Linger.Session.queue : Buf.Queue := sorry

def Linger.Session.outbox : Session.Outbox Vt.Vt Replay.Plan := sorry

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

@[kills clients_see_screen]
theorem clients_see_screen_rejects_even :
    ¬ClientsSeeScreen.of (Session.Machine.cutsEvenly Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_ungated :
    ¬ClientsSeeScreen.of (Session.Machine.ungated Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_raw :
    ¬ClientsSeeScreen.of (Session.Machine.joinersRaw Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_redraw :
    ¬ClientsSeeScreen.of (Session.Machine.redrawsResizes Render.screenText Session.impl)
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Render.screenText Render.history := by
  sorry

@[kills clients_see_screen]
theorem clients_see_screen_rejects_attached_capture :
    ¬ClientsSeeScreen.of (Session.Machine.capturesAttached Render.screenText Session.impl)
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Render.screenText Render.history := by
  sorry

theorem clients_follow_size :
    ClientsFollowSize.of Session.impl Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := by
  sorry

@[kills clients_follow_size]
theorem clients_follow_size_rejects_unrestarted :
    ¬ClientsFollowSize.of (Session.Machine.without Effect.restarts Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := by
  sorry

@[kills clients_follow_size]
theorem clients_follow_size_rejects_unsized :
    ¬ClientsFollowSize.of (Session.Machine.without Effect.sizes Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := by
  sorry

@[kills clients_follow_size]
theorem clients_follow_size_rejects_every :
    ¬ClientsFollowSize.of (Session.Machine.restartsAttached Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := by
  sorry

@[kills clients_follow_size]
theorem clients_follow_size_rejects_late :
    ¬ClientsFollowSize.of (Session.Machine.restartsLate Vt.Vt.pushes Vt.Vt.takes Session.impl)
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := by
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
theorem program_hears_exactly_rejects_unfocused :
    ¬HearsExactly.of (Session.Machine.without Effect.focuses Session.impl) Vt.Vt.getModes
        Mediation.feed := by
  sorry

@[kills program_hears_exactly]
theorem program_hears_exactly_rejects_recorded :
    ¬HearsExactly.of (Session.Machine.recordsAlways Session.impl) Vt.Vt.getModes
        Mediation.feed := by
  sorry

theorem info_whole : InfoWhole.of Session.impl := by sorry

@[kills info_whole]
theorem info_whole_rejects_bare : ¬InfoWhole.of (Session.Machine.infoBare Session.impl) := by sorry

@[kills info_whole]
theorem info_whole_rejects_none : ¬InfoWhole.of (Session.Machine.infoNone Session.impl) := by sorry

@[kills info_whole]
theorem info_whole_rejects_cut : ¬InfoWhole.of (Session.Machine.infoCut Session.impl) := by sorry

@[kills info_whole]
theorem info_whole_rejects_done_first :
    ¬InfoWhole.of (Session.Machine.infoDoneFirst Session.impl) := by sorry

@[kills info_whole]
theorem info_whole_rejects_elsewhere :
    ¬InfoWhole.of (Session.Machine.infoElsewhere Session.impl) := by sorry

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
theorem queue_exact_rejects_uncounted :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.uncounted Session.queue) reads := by
  sorry

@[kills queue_exact]
theorem queue_exact_rejects_admits_all :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.admitsAll Session.queue) reads := by
  sorry

theorem outbox_exact :
    Session.Outbox.Exact Session.outbox Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount
      Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_cutting :
    ¬Session.Outbox.Exact (Session.Outbox.cutsPast Session.wire Session.outbox) Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_dropping_notices :
    ¬Session.Outbox.Exact (Session.Outbox.dropsHeld Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_resuming :
    ¬Session.Outbox.Exact (Session.Outbox.resumes Session.wire Session.outbox) Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_hoarding :
    ¬Session.Outbox.Exact (Session.Outbox.hoards Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_hasty :
    ¬Session.Outbox.Exact (Session.Outbox.hasty Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_reading :
    ¬Session.Outbox.Exact (Session.Outbox.readsAll Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_uncounted :
    ¬Session.Outbox.Exact
        (Session.Outbox.uncounted Session.wire Vt.Vt.pushes Vt.Vt.takes Render.sbRows
          Session.outbox)
        Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_unsized :
    ¬Session.Outbox.Exact
        (Session.Outbox.unsized Session.wire Vt.Vt.colCount Vt.Vt.rowCount Session.outbox)
        Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_unrestarting :
    ¬Session.Outbox.Exact (Session.Outbox.unrestarting Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_asking_while_owing :
    ¬Session.Outbox.Exact (Session.Outbox.asksWhileOwing Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_asking_only_committed :
    ¬Session.Outbox.Exact (Session.Outbox.asksOnlyCommitted Session.outbox) Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

@[kills outbox_exact]
theorem outbox_exact_rejects_asking_only_fresh :
    ¬Session.Outbox.Exact (Session.Outbox.asksOnlyFresh Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  sorry

theorem shown_in_time : Session.Outbox.InTime Session.outbox := by sorry

@[kills shown_in_time]
theorem shown_in_time_rejects_patient :
    ¬Session.Outbox.InTime (Session.Outbox.patient Session.outbox) := by sorry

theorem framing_exact : Session.FramingExact Session.framer Session.wire := by sorry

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

@[kills framing_exact]
theorem framing_exact_rejects_hoarding :
    ¬Session.FramingExact (Session.Framing.hoarding Session.framer) Session.wire := by sorry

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

@[kills fields_from_owners]
theorem fields_from_owners_rejects_no_owners :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of (App.Cli.noOwners App.cli) Session.impl Mediation.feed
                    Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_status_untold :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.statusUntold Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

@[kills fields_from_owners]
theorem fields_from_owners_rejects_texts_scrubbed :
    ¬∀ (reportedFg seenFg : UInt32 → Option Foreground),
        Pty.Foreground reportedFg seenFg →
          ∀ (reportedEcho setEcho : UInt32 → Option Bool),
            Pty.Echo reportedEcho setEcho →
              ∀ (received : Nat → List (List UInt8) → List (List UInt8)),
                Os.Dgram.Whole received →
                  App.FieldsFromOwners.of App.cli (Session.Machine.textsScrubbed Session.impl)
                    Mediation.feed Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
                    received := by
  sorry

theorem writers_only :
    WritersOnly.of Session.impl Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
      Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_watched :
    ¬WritersOnly.of (Session.Machine.watcherSizes Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_unsized :
    ¬WritersOnly.of (Session.Machine.without Effect.resizes Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_moded :
    ¬WritersOnly.of (Session.Machine.watchesUnsized Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_silent :
    ¬WritersOnly.of (Session.Machine.without Effect.refuses Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_stopped_on_malformed :
    ¬WritersOnly.of (Session.Machine.stopsOnMalformed Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_all_writable :
    ¬WritersOnly.of (Session.Machine.writesAll Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_pty_only :
    ¬WritersOnly.of (Session.Machine.resizesPtyOnly Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_noted_unknown :
    ¬WritersOnly.of (Session.Machine.notesUnknown Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_noted_close :
    ¬WritersOnly.of (Session.Machine.notesClose Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_deaf_detach :
    ¬WritersOnly.of (Session.Machine.detachDeaf Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_tick_save :
    ¬WritersOnly.of (Session.Machine.tickSaves Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_deaf_upgrade :
    ¬WritersOnly.of (Session.Machine.upgradeDeaf Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_typing_unsized :
    ¬WritersOnly.of (Session.Machine.typingUnsized Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_owner_only :
    ¬WritersOnly.of (Session.Machine.resizesOwnerOnly Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_size_kept :
    ¬WritersOnly.of (Session.Machine.sizeKept Session.impl) Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_heir_first :
    ¬WritersOnly.of (Session.Machine.heirFirst Vt.Vt.colCount Vt.Vt.rowCount Session.impl)
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable := by
  sorry

@[kills writers_only]
theorem writers_only_rejects_turned_away :
    ¬WritersOnly.of (Session.Machine.turnsAway Session.impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable := by
  sorry

theorem user_alone :
    Os.env.dirMode = 0o700 ∧
      Os.env.fileMode = 0o600 ∧
      Os.env.dirUse = Os.Env.dirPolicy 0o700 ∧
      (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
      ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_shared_dirs :
    ¬((Os.Env.sharedDirs Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedDirs Os.env).fileMode = 0o600 ∧
        (Os.Env.sharedDirs Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_shared_files :
    ¬((Os.Env.sharedFiles Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedFiles Os.env).fileMode = 0o600 ∧
        (Os.Env.sharedFiles Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_followed_links :
    ¬((Os.Env.followsAny Os.env).dirMode = 0o700 ∧
        (Os.Env.followsAny Os.env).fileMode = 0o600 ∧
        (Os.Env.followsAny Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_any_owner :
    ¬((Os.Env.anyOwner Os.env).dirMode = 0o700 ∧
        (Os.Env.anyOwner Os.env).fileMode = 0o600 ∧
        (Os.Env.anyOwner Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_kept_bits :
    ¬((Os.Env.keepsBits Os.env).dirMode = 0o700 ∧
        (Os.Env.keepsBits Os.env).fileMode = 0o600 ∧
        (Os.Env.keepsBits Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_named_closed :
    ¬((Os.Env.closesNamed Os.env).dirMode = 0o700 ∧
        (Os.Env.closesNamed Os.env).fileMode = 0o600 ∧
        (Os.Env.closesNamed Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_named_unusable :
    ¬((Os.Env.usesUnusable Os.env).dirMode = 0o700 ∧
        (Os.Env.usesUnusable Os.env).fileMode = 0o600 ∧
        (Os.Env.usesUnusable Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_tcp :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        Os.env.dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String),
          ((Process.listensTcp Session.process).listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String),
          (Process.listensTcp Session.process).listens dir id = Session.listensOf dir id) := by
  sorry

@[kills user_alone]
theorem user_alone_rejects_nothing :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        Os.env.dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String),
          ((Process.listensNothing Session.process).listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String),
          (Process.listensNothing Session.process).listens dir id = Session.listensOf dir id) := by
  sorry

theorem cli_one_meaning :
    App.CliOneMeaning App.cli Target.impl Terminal.Mediation.versionNumber := by sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_selector :
    ¬App.CliOneMeaning (App.Cli.noSelector App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_crossed :
    ¬App.CliOneMeaning (App.Cli.crossed App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_outside :
    ¬App.CliOneMeaning (App.Cli.timesOut App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_bare :
    ¬App.CliOneMeaning (App.Cli.bare App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_raw :
    ¬App.CliOneMeaning (App.Cli.raw App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_aliased :
    ¬App.CliOneMeaning (App.Cli.aliased App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_hardcoded :
    ¬App.CliOneMeaning (App.Cli.hardcoded App.cli Terminal.Mediation.versionNumber) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_attach_by_name :
    ¬App.CliOneMeaning (App.Cli.attachByName App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_hidden :
    ¬App.CliOneMeaning (App.Cli.hidden App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_stale_help :
    ¬App.CliOneMeaning (App.Cli.staleHelp App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_argless :
    ¬App.CliOneMeaning (App.Cli.argless App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_indented :
    ¬App.CliOneMeaning (App.Cli.indented App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_one_word :
    ¬App.CliOneMeaning (App.Cli.refusesOneWord App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_bare_help :
    ¬App.CliOneMeaning (App.Cli.bareHelp App.cli) Target.impl Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_summaryless :
    ¬App.CliOneMeaning (App.Cli.summaryless App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_bare_usage :
    ¬App.CliOneMeaning (App.Cli.bareUsage App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_uncomplaining :
    ¬App.CliOneMeaning (App.Cli.uncomplaining App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_first_found :
    ¬App.CliOneMeaning (App.Cli.firstFound App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

@[kills cli_one_meaning]
theorem cli_one_meaning_rejects_last_found :
    ¬App.CliOneMeaning (App.Cli.lastFound App.cli) Target.impl
        Terminal.Mediation.versionNumber := by
  sorry

theorem cli_orthogonal : App.CliOrthogonal App.cli Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_dashless :
    ¬App.CliOrthogonal (App.Cli.dashless App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_padded :
    ¬App.CliOrthogonal (App.Cli.padded App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_unended :
    ¬App.CliOrthogonal (App.Cli.unended App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_repeats :
    ¬App.CliOrthogonal (App.Cli.repeats App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_history_ignored :
    ¬App.CliOrthogonal (App.Cli.historyIgnored App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_table_as_attach :
    ¬App.CliOrthogonal (App.Cli.tableAsAttach App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_dead_option :
    ¬App.CliOrthogonal (App.Cli.deadOption App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_undocumented :
    ¬App.CliOrthogonal (App.Cli.undocumented App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_help_as_usage :
    ¬App.CliOrthogonal (App.Cli.helpAsUsage App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_unparsed_help :
    ¬App.CliOrthogonal (App.Cli.unparsedHelp App.cli) Target.impl := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_fresh_accepts :
    ¬App.CliOrthogonal App.cli (Target.freshAccepts Target.impl) := by sorry

@[kills cli_orthogonal]
theorem cli_orthogonal_rejects_bidi_fresh :
    ¬App.CliOrthogonal App.cli (Target.bidiFresh Target.impl) := by sorry

theorem help_exact : App.HelpExact App.cli Display.status := by sorry

@[kills help_exact]
theorem help_exact_rejects_exits_dropped :
    ¬App.HelpExact (App.Cli.exitsDropped App.cli) Display.status := by sorry

@[kills help_exact]
theorem help_exact_rejects_glyph_added :
    ¬App.HelpExact (App.Cli.glyphAdded App.cli) Display.status := by sorry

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
theorem one_request_rejects_unbounded :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.unbounded App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_overdue :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.overdue App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_unasked :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.unasked App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_overflowing :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.overflowing App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_rewatching :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.rewatching App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_shadowing :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.shadowing App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_subscribing_over_watch :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.subscribingOverWatch App.Serve.impl App.Serve.json) App.Serve.remote
        Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_resubscribing :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.resubscribing App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_screen_as_history :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.screenAsHistory App.Serve.impl App.Serve.json) App.Serve.remote
        Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_escalating :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.escalating App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_deescalating :
    ¬App.Serve.OneRequest App.Serve.json App.cli
        (App.Serve.Machine.deescalating App.Serve.impl App.Serve.json) App.Serve.remote Target.impl
        Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_name_only :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.nameOnly App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_no_remotes :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.noRemotes Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_any_file :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.anyFile Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_fileless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.fileless Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_dashless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.dashless Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_terminal :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.withTerminal Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_clean_first :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.cleanFirst Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_nameless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.nameless Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_blank :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl App.Serve.remote
        (Target.blank Target.impl) Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_silent :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.silent App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_reordered :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.reordered App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_unversioned :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.unversioned App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_callless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.callless App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_renumbered :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.renumbered App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_sizeless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.sizeless App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_deaf :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.deaf App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_dropping :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.dropping App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_staying :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.staying App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_writable_table :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.writableTable App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_padded :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.padded App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_whyless :
    ¬App.Serve.OneRequest (App.Serve.Json.whyless App.Serve.json) App.cli App.Serve.impl
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_cli_named :
    ¬App.Serve.OneRequest App.Serve.json App.cli (App.Serve.Machine.cliNamed App.Serve.impl)
        App.Serve.remote Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_methodless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.methodless App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_stamped :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.stamped App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_errorless :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.errorless App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_takes_later :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.takesLater App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_deaf_host :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.deafHost App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_serve_capped :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.serveCapped App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_hoarding :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.hoarding App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_mutes :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.mutes App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_rows_silent :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.rowsSilent App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_lists_done :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.listsDone App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_keys_unforwarded :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.keysUnforwarded App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_hurried :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.hurried App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_waits_an_hour :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.waitsAnHour App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_waits_forever :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.waitsForever App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_bounds_wait :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.boundsWait App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_overdue_refused :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueRefused App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_overdue_late :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueLate App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_overdue_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueDoubting App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_reads_doubting :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.readsDoubting App.Serve.remote) Target.impl Display.status := by
  sorry

@[kills one_request]
theorem one_request_rejects_overdue_mutes :
    ¬App.Serve.OneRequest App.Serve.json App.cli App.Serve.impl
        (App.Serve.RemoteClient.overdueMutes App.Serve.remote) Target.impl Display.status := by
  sorry

theorem dead_links_found :
    App.Serve.DeadLinksFound App.Serve.impl App.Serve.remote Target.impl := by sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_sparse :
    ¬App.Serve.DeadLinksFound (App.Serve.Machine.sparse App.Serve.impl) App.Serve.remote
        Target.impl := by
  sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_waits_dead :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.waitsDead App.Serve.remote)
        Target.impl := by
  sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_impatient :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.impatient App.Serve.remote)
        Target.impl := by
  sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_unfenced :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.unfenced App.Serve.remote)
        Target.impl := by
  sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_unscoped :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.unscoped App.Serve.remote)
        Target.impl := by
  sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_dead_mutes :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.deadMutes App.Serve.remote)
        Target.impl := by
  sorry

@[kills dead_links_found]
theorem dead_links_found_rejects_dead_certain :
    ¬App.Serve.DeadLinksFound App.Serve.impl (App.Serve.RemoteClient.deadCertain App.Serve.remote)
        Target.impl := by
  sorry

theorem older_hosts :
    App.Serve.Remote.Older App.Serve.remote.heard App.Serve.remote.relay
      App.Serve.remote.tableRelay := by
  sorry

@[kills older_hosts]
theorem older_hosts_rejects_text_data :
    ¬App.Serve.Remote.Older (App.Serve.RemoteClient.textData App.Serve.remote).heard
        (App.Serve.RemoteClient.textData App.Serve.remote).relay
        (App.Serve.RemoteClient.textData App.Serve.remote).tableRelay := by
  sorry

@[kills older_hosts]
theorem older_hosts_rejects_drops_old_welcome :
    ¬App.Serve.Remote.Older (App.Serve.RemoteClient.dropsOldWelcome App.Serve.remote).heard
        (App.Serve.RemoteClient.dropsOldWelcome App.Serve.remote).relay
        (App.Serve.RemoteClient.dropsOldWelcome App.Serve.remote).tableRelay := by
  sorry

theorem serve_is_jsonrpc :
    App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec App.Serve.impl
      Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_crossed :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.crossedMethods App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_strict :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.strict App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_dataless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.dataless App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_one_by_one :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.oneByOne App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_eager :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec (App.Serve.Machine.eager App.Serve.impl)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_chatty :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec (App.Serve.Machine.chatty App.Serve.impl)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_defaulted :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.defaulted App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_blind_to_many :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.blindToMany App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_handshakeless :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.handshakeless App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_self_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.selfReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_any_version :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.anyVersion App.Serve.impl App.Serve.json.reader
          Terminal.Mediation.versionNumber App.cli.build)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_own_version :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.ownVersion App.Serve.impl App.Serve.json.reader)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_misasked :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.misasked App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_types_always :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.typesAlways App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_null_subscribe :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.nullId App.Serve.impl "sessions/subscribe")
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_list_once :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.listOnce App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unclosed :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unclosed App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_null_watch :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.nullId App.Serve.impl "session/history") Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_kept :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.kept App.Serve.impl App.Serve.json.result)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_off_build :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber (App.Cli.offBuild App.cli) := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_never_ready :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.neverReady App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unanswered :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unanswered App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_traded :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.traded App.Serve.impl App.Serve.json) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unsubscribed_done :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unsubscribedDone App.Serve.impl App.Serve.json)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_controls_done :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.controlsDone App.Serve.impl App.Serve.json)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unsupported_again :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unsupportedAgain App.Serve.impl App.Serve.json.reader)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_as_alone :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.asAlone App.Serve.impl App.Serve.json) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unlined :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.unlined App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_hasty :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.hasty App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_forgetful :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.forgetful App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_with_newline :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.withNewline App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_uncapped :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.uncapped App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_cap_short :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.capShort App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_stuck_over :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.stuckOver App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_hoarding :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.hoarding App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_exact_calls :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.exactCalls App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_blind_to_arrays :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.blindToArrays App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_forgiving :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.forgiving App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_reasonless :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.saying "" App.Serve.json) ExactJSON.readSpec App.Serve.impl
        Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_vague :
    ¬App.Serve.IsJsonRpc (App.Serve.Json.saying "Invalid params" App.Serve.json) ExactJSON.readSpec
        App.Serve.impl Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_forgets_amid :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.forgetsAmid App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_unpipelined :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.unpipelined App.Serve.impl) Terminal.Mediation.versionNumber
        App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_exits_at_end :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec
        (App.Serve.Machine.exitsAtEnd App.Serve.impl) Terminal.Mediation.versionNumber App.cli := by
  sorry

@[kills serve_is_jsonrpc]
theorem serve_is_jsonrpc_rejects_frozen :
    ¬App.Serve.IsJsonRpc App.Serve.json ExactJSON.readSpec (App.Serve.Machine.frozen App.Serve.impl)
        Terminal.Mediation.versionNumber App.cli := by
  sorry

theorem subscriptions_exact :
    App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
      App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untrimmed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untrimmed App.Serve.screen
          (fun (v : Vt.Vt) => (List.range v.rowCount).map v.getRow))
        App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_uncounted :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.uncounted App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unpainted :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unpainted App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_done_anyway :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json
        (App.Cli.doneAnyway App.cli) App.Serve.screen App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_every_line :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyLine App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_change :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstChange App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_chatty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.chatty App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_queued :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.queued App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_keep_all :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepAll App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_undecoded :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.undecoded App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_output_request :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.outputRequest App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unmarked :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmarked App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_spelled_shadow :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.spelledShadow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_every_row :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.everyRow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_row :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.firstRow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_rows :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.keepsRows App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_gridless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.gridless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unrelayed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unrelayed App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_types_always :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.typesAlways App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_hasty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.hasty App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_early :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.early App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_agreeable :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.agreeable App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_oldest_answered :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.oldestAnswered App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_frames_first :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.framesFirst App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_typist :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.typist App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_eager :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.eager App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_late_parser :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.lateParser App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_bottomless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bottomless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_newlined :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.newlined App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_trailing_pens :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.trailingPens App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_empty_run :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptyRun App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unmerged :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.unmerged App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_one_based :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.oneBased App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untitled :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitled App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_transposed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.transposed App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_penless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.penless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_empty_span :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.emptySpan App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_cell_runs :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cellRuns App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_held_size :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.heldSize App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_cursor_room :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.cursorRoom App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_clears_below :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.clearsBelow App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_shifted_bits :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.shiftedBits App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_bare_blanks :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.bareBlanks App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_added_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.addedTwice App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_never_removes :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.neverRemoves App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_removed_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.removedTwice App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_always_cursor :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysCursor App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_always_title :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.alwaysTitle App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_zero_based :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.zeroBased App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_untitled_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.untitledFrames App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_rows_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.rowsTwice App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unsplit :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.unsplit App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_endless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.endless App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unnamed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.unnamed App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_text_keys :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.textKeys App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tableless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.tableless App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_fresh_grids :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.freshGrids App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_uncapped_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.uncappedFrames App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_quiet_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.quietFrames App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_any_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.anyTable App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_endless_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.endlessTable App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_table_only :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.tableOnly App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_uncounted_log :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.uncountedLog App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_history_shown :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.historyShown App.Serve.impl App.Serve.json.result) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_history_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_history_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .look .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_drops_unsent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.dropsUnsent App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_history_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unopened_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unopenedUpdate App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_unopened_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .attaching App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .read .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_notifies_first :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.notifiesFirst App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_lossy :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.lossy App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_empty_output :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.emptyOutput App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_holds_updates :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.holdsUpdates App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screen_unshown :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.screenUnshown App.Serve.impl App.Serve.json.result) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_asked_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .look .asked App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screen_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .screen App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screen_flushed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookFlushes .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_chatty_screen :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.chattyScreen App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_screen_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tells_once :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.tellsOnce App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_retells :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.retells App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_forgets_latest :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.forgetsLatest App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_opening_notifies :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.openingNotifies App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_opens_once :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.opensOnce App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_opened_empty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.openedEmpty App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_closes_when_empty :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.closesWhenEmpty App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_forgets_on_answer :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.forgetsOnAnswer App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_subscribed_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.subscribedAtStart App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_watched_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.watchedAtStart App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_told_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.toldAtStart App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_latest_at_start :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.latestAtStart App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_told_on_open :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.toldOnOpen App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_writes_untold :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.writesUntold App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_samples_loud :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.samplesLoud App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_drops_watch_on_answer :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.dropsWatchOnAnswer App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_answers_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.answersFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_performs_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.performsFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_screens_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.screensFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_responds_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.respondsFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_replies_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.repliesFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_relays_free :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.relaysFree App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_answers_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.answersEnd App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_answers_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.answersLook App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_notifies_read :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.notifiesRead App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_answers_detach :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersDetach App.Serve.impl App.Serve.json.reader) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_relays_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.relaysTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_answers_unsubscribe_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersUnsubscribeTwice App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_settles_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.settlesTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ends_asked_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.endsAskedTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_closes_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.closesTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_subscribes_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.subscribesTwice App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_sends_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.sendsTwice App.Serve.impl App.Serve.json.reader) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_performs_as :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.performsAs App.Serve.impl (.kill "b")) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_sampled_told :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.sampledTold App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_first_listing_only :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.firstListingOnly App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_table_as_attach :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.tableAsAttach App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_flushed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookFlushes .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_parted_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.partedLook App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_tabling_parting_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .parting .tabling App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_tabling_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .parting .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_tabling_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_tabling_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_table_sent :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.lookSends .table App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_look :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .look .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .parting .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .parting .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_parted_to_told :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.partedToTold App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .flush .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_flush :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .flush .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_input :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .input .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_stream_input :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .input .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_unopened_input :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .input .attaching App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_table_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .resize .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_table_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .table App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .resize .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_stream_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_stream_resize_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .resize .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_unopened_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .attaching App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_tabling_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .resize .tabling App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_stream_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .parting .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_parted_ends :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.partedEnds App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_parting :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .parting .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_stream_reply :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .reply .stream App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_stream_reply_answers :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.answersOn .reply .stream App.Serve.impl App.Serve.json.result)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_hostless_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.hostless .table App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_hostless_attach :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.hostless .attach App.Serve.impl) App.Serve.json App.cli App.Serve.screen
        App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_writable_table :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (Serve.Table.Peer.Machine.startsWritable .table App.Serve.peer) Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_writable_state :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (Serve.Table.Peer.Machine.startsWritable .state App.Serve.peer) Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_counts_frames :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.countsFrames App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ended_always :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.endedAlways App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ended_read_only :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.endedReadOnly App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_crossed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.crossed App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_square :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.square App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_blind_to_many :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.blindToMany App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_strict_controls :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.strict App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_blind_to_arrays :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.blindToArrays App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_reasonless_controls :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.saying "" App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_vague_controls :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote
        (Serve.Table.Peer.Machine.saying "Invalid params" App.Serve.peer) Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_restarts :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.restarts App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unclosing :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.unclosing App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_peer_answer :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.keepsOn .answer App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_peer_refusal :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.keepsOn .refusal App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_dataless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.dataless App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ignores_invalid :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.ignoresInvalid App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_null_id :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.nullId App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_null_refusal :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.nullRefusal App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_takes_refusals :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.takesRefusals App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_eager_resize :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.eagerOn .resize App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_sizes_twice :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.sizesTwice App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_passes_through :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.passesThrough App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_whole_params :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.wholeParams App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_peer_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.keepsOn .update App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_asks_at_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.asksAtUpdate App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ends_at_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.endsAtUpdate App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_forgets_at_update :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.forgetsAtUpdate App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_writes_at_ignored :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.writesAtIgnored App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ends_at_malformed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.endsAtMalformed App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_frames_requests :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.framesRequests App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_detach_kept :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.detachKept App.Serve.impl App.Serve.json.reader) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unopened :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unopened App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_toldless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.toldless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_latestless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.latestless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unnoted :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unnoted App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_asked_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .asked App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_asked_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .asked App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_screen_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_screen_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .screen App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_muted_history_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.mutesOn .ending .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_kept_history_end :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keepsOn .ending .history App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unsubscribed_unanswered :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.unsubscribedUnanswered App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unsubscribed_unsettled :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.unsubscribedUnsettled App.Serve.impl) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unsubscribe_kept :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.unsubscribeKept App.Serve.impl App.Serve.json.reader) App.Serve.json
        App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unsaid :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unsaid App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_unrecorded :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.unrecorded App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ends_done :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.endsDone (App.Serve.Result.of App.cli.answer App.cli.code .done {}).json
          App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_ends_refused :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.endsRefused
          (App.Serve.Result.of App.cli.answer App.cli.code .refused {}).json App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_blinkless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.blinkless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_modeless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        (App.Serve.Screener.modeless App.Serve.screen) App.Serve.remote App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_passless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.passless App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_still_quiet :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops (App.Serve.Machine.stillQuiet App.Serve.impl)
        App.Serve.json App.cli App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_keys_typed :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops
        (App.Serve.Machine.keysTyped App.Serve.impl App.Serve.json.reader) App.Serve.json App.cli
        App.Serve.screen App.Serve.remote App.Serve.peer Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_remote_passless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen (App.Serve.RemoteClient.passless App.Serve.remote) App.Serve.peer
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_old_hello :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.oldHello App.Serve.peer)
        Session.impl := by
  sorry

@[kills subscriptions_exact]
theorem subscriptions_exact_rejects_keyless :
    ¬App.Serve.SubscriptionsExact.of Terminal.ops App.Serve.impl App.Serve.json App.cli
        App.Serve.screen App.Serve.remote (Serve.Table.Peer.Machine.keyless App.Serve.peer)
        Session.impl := by
  sorry

theorem controls_here :
    App.Serve.Here.TypesAlike App.Serve.here App.client (App.Serve.json.result .done {}) := by sorry

@[kills controls_here]
theorem controls_here_rejects_mute :
    ¬App.Serve.Here.TypesAlike (App.Serve.Here.mute App.Serve.here) App.client
        (App.Serve.json.result .done {}) := by
  sorry

@[kills controls_here]
theorem controls_here_rejects_fresh_keys :
    ¬App.Serve.Here.TypesAlike (App.Serve.Here.freshKeys App.Serve.here) App.client
        (App.Serve.json.result .done {}) := by
  sorry

@[kills controls_here]
theorem controls_here_rejects_unasked :
    ¬App.Serve.Here.TypesAlike (App.Serve.Here.unasked App.Serve.here) App.client
        (App.Serve.json.result .done {}) := by
  sorry

@[kills controls_here]
theorem controls_here_rejects_agrees :
    ¬App.Serve.Here.TypesAlike (App.Serve.Here.agrees App.Serve.here) App.client
        (App.Serve.json.result .done {}) := by
  sorry

@[kills controls_here]
theorem controls_here_rejects_wordless :
    ¬App.Serve.Here.TypesAlike (App.Serve.Here.wordless App.Serve.here) App.client
        (App.Serve.json.result .done {}) := by
  sorry

theorem history_resumes : App.Serve.Resumes.of Terminal.ops App.Serve.screen := by sorry

@[kills history_resumes]
theorem history_resumes_rejects_skipping :
    ¬App.Serve.Resumes.of Terminal.ops (App.Serve.Screener.skipsMissed App.Serve.screen) := by sorry

@[kills history_resumes]
theorem history_resumes_rejects_rereporting :
    ¬App.Serve.Resumes.of Terminal.ops
        (App.Serve.Screener.rereports Terminal.ops App.Serve.screen) := by
  sorry

theorem table_history (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
    (told : List (List (Option Terminal.Mediation.Clip))) (seen : ∃ ev ∈ evs, (ev.look? key).isSome)
    (looks :
      App.Serve.Table.Told.of Terminal.ops App.Serve.screen App.Serve.impl key evs states told) :
    App.Serve.Table.Sent.of Terminal.ops App.Serve.screen App.Serve.impl key evs states told := by
  sorry

@[kills table_history]
theorem table_history_rejects_backless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.backless App.Serve.screen)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.backless App.Serve.screen)
            App.Serve.impl key evs states told := by
  sorry

@[kills table_history]
theorem table_history_rejects_eraseless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.eraseless Terminal.ops)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.eraseless Terminal.ops)
            App.Serve.impl key evs states told := by
  sorry

@[kills table_history]
theorem table_history_rejects_erase_once :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.eraseOnce Terminal.ops)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.eraseOnce Terminal.ops)
            App.Serve.impl key evs states told := by
  sorry

@[kills table_history]
theorem table_history_rejects_dropless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.dropless Terminal.ops)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.dropless Terminal.ops)
            App.Serve.impl key evs states told := by
  sorry

@[kills table_history]
theorem table_history_rejects_clipless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Told.of Terminal.ops (App.Serve.Screener.clipless App.Serve.screen)
            App.Serve.impl key evs states told →
          App.Serve.Table.Sent.of Terminal.ops (App.Serve.Screener.clipless App.Serve.screen)
            App.Serve.impl key evs states told := by
  sorry

@[witness table_history]
theorem table_history_applies :
    ∃ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Vt.Vt) (told :
      List (List (Option Terminal.Mediation.Clip))) (_ : ∃ ev ∈ evs, (ev.look? key).isSome),
      App.Serve.Table.Told.of Terminal.ops App.Serve.screen App.Serve.impl key evs states told := by
  sorry

theorem remote_table_joined (evs : List App.Serve.Event) (key : App.Serve.Id)
    (frames : List App.Serve.Table.Frame) (seen : ∃ ev ∈ evs, (ev.look? key).isSome)
    (relayed : App.Serve.Table.Relayed.of App.Serve.remote App.Serve.impl key evs frames) :
    App.Serve.Table.Joined.of App.Serve.impl key evs frames := by sorry

@[kills remote_table_joined]
theorem remote_table_joined_rejects_passless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (frames : List App.Serve.Table.Frame),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Relayed.of App.Serve.remote (App.Serve.Machine.passless App.Serve.impl)
            key evs frames →
          App.Serve.Table.Joined.of (App.Serve.Machine.passless App.Serve.impl) key evs frames := by
  sorry

@[kills remote_table_joined]
theorem remote_table_joined_rejects_remote_passless :
    ¬∀ (evs : List App.Serve.Event) (key : App.Serve.Id) (frames : List App.Serve.Table.Frame),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          App.Serve.Table.Relayed.of (App.Serve.RemoteClient.passless App.Serve.remote)
            App.Serve.impl key evs frames →
          App.Serve.Table.Joined.of App.Serve.impl key evs frames := by
  sorry

@[witness remote_table_joined]
theorem remote_table_joined_applies :
    ∃ (evs : List App.Serve.Event) (key : App.Serve.Id) (frames : List App.Serve.Table.Frame) (_ :
      ∃ ev ∈ evs, (ev.look? key).isSome),
      App.Serve.Table.Relayed.of App.Serve.remote App.Serve.impl key evs frames := by
  sorry

theorem updates_in_turn : App.Serve.UpdatesInTurn App.Serve.impl := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_unqueued :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.unqueued App.Serve.impl) := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_favouring :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.favouring (.integer 3) App.Serve.impl) := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_table_first :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.tableFirst App.Serve.impl) := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_newest_first :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.newestFirst App.Serve.impl) := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_repeated :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.repeated App.Serve.impl) := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_always_table :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.alwaysTable App.Serve.impl) := by sorry

@[kills updates_in_turn]
theorem updates_in_turn_rejects_ghost :
    ¬App.Serve.UpdatesInTurn (App.Serve.Machine.ghost (.integer 0) App.Serve.impl) := by sorry

theorem lines_bounded : App.Serve.LinesBounded App.Serve.impl := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_unlined :
    ¬App.Serve.LinesBounded (App.Serve.Machine.unlined App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_doubled :
    ¬App.Serve.LinesBounded (App.Serve.Machine.doubled App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_unerased :
    ¬App.Serve.LinesBounded (App.Serve.Machine.unerased App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_reanswering :
    ¬App.Serve.LinesBounded (App.Serve.Machine.reanswering App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_forgetful :
    ¬App.Serve.LinesBounded (App.Serve.Machine.forgetful App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_forgetful_at_end :
    ¬App.Serve.LinesBounded (App.Serve.Machine.forgetfulAtEnd App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_relisting :
    ¬App.Serve.LinesBounded (App.Serve.Machine.relisting App.Serve.impl) := by sorry

@[kills lines_bounded]
theorem lines_bounded_rejects_unlisted :
    ¬App.Serve.LinesBounded (App.Serve.Machine.unlisted App.Serve.impl) := by sorry

theorem pending_noticed : App.Serve.PendingNoticed App.Serve.impl := by sorry

@[kills pending_noticed]
theorem pending_noticed_rejects_unnoticing :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.unnoticing App.Serve.impl) := by sorry

@[kills pending_noticed]
theorem pending_noticed_rejects_noticing_idle :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.noticingIdle App.Serve.impl) := by sorry

@[kills pending_noticed]
theorem pending_noticed_rejects_noticing_early :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.noticingEarly App.Serve.impl) := by sorry

@[kills pending_noticed]
theorem pending_noticed_rejects_tick_forgets :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.tickForgets App.Serve.impl) := by sorry

@[kills pending_noticed]
theorem pending_noticed_rejects_sparse :
    ¬App.Serve.PendingNoticed (App.Serve.Machine.sparse App.Serve.impl) := by sorry

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip.of Session.wire Session.impl Session.store Vt.Vt.init Vt.Vt.feed
      Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
      Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.silent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.anyLevel Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_packs_none :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.packsNone Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unpacks_none :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unpacksNone Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.asSent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.dropsProtocol Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_broken :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.broken Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unreported Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.savesOnly Session.store
              { vt := Vt.Vt.init 1 1, cwd := "x", fields := [] })
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_five :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesFive Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_six :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesSix Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_seven :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesSeven Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_eight :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesEight Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_nine :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesNine Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_ten :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesTen Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_eleven :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesEleven Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesOne Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_two :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesTwo Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_counted_history :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.countsHistory Session.store Vt.Vt.scrollback) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_forgets_repeat :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.forgetsRepeat Session.store Vt.Vt.feed) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_exacting :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.exacting Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unbounded :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.unbounded Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_out_of_bounds :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.outOfBounds Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_level_only :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.levelOnly Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_stale_header :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.staleHeader Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_falls_back :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.fallsBack Session.store
              { vt := Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], cwd := "", fields := [] })
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_unreaped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.unreaped Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_leaves_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.leavesRunning Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_presumes_success :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.presumesSuccess Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_newest_only :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.newestOnly Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_three :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.refusesThree Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_blanks_old :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.blanksOld Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_renumbers_info :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.renumbersInfo Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_first :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesFirst Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_blanks_old_checkpoint :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.blanksOld Session.store (Vt.Vt.init 80 24)) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_publishes_two :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.publishesTwo Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_never_publishes :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.neverPublishes Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_publishes_working :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.publishesWorking Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_hoarding :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.hoarding Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_pads_saved :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.padsSaved Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_asks_idle_two :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.asksIdleTwo Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_refuses_twelve :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesTwelve Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_asked_blind :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.askedBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_saves_undated :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.savesUndated Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_dates_older :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.datesOlder Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

@[kills formats_round_trip]
theorem formats_round_trip_rejects_dates_unheaded :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.datesUnheaded Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  sorry

theorem titles_load_cut : Checkpoint.TitlesCut Session.store Vt.Vt.windowTitle Vt.Vt.withTitle := by
  sorry

@[kills titles_load_cut]
theorem titles_load_cut_rejects_split :
    ¬Checkpoint.TitlesCut
        (Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store)
        Vt.Vt.windowTitle Vt.Vt.withTitle := by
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
theorem names_one_to_one_rejects_reversed_rest :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.reversedRest Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_unspelled :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.unspelled Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_local_only :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.localOnly Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_unchecked :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.unchecked Target.impl) := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_dashless :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.dashless Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_prefixed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.prefixed Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_fresh_only :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.freshOnly Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_newlined :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.newlined Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_untrimmed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.untrimmed Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_keeps_bidi :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.keepsBidi Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_drops_migrated :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.dropsMigrated Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_takes_in_use :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.takesInUse Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_split :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.splitsMigrated Session.names) Target.impl := by
  sorry

@[kills names_one_to_one]
theorem names_one_to_one_rejects_headless :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.recordsHeadless Session.names) Target.impl := by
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
theorem one_owner_rejects_awaits_save :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.awaitsSave Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never_begins :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverBegins Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_takes_ending :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.takesEnding Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_ending_runs :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.endingRuns Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_lost_live :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.lostIsLive Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_busy_absent :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.busyAbsent Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_busy_nobody :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.busyNobody Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_resumes_ending :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.resumesEnding Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_resumes_live :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.resumesLive Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_resumes_fresh :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.resumesFresh Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_denying_untold :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.deniesUntold Session.process) Import.impl := by
  sorry

@[kills one_owner]
theorem one_owner_rejects_never_tells :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverTells Session.process) Import.impl := by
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

theorem files_outlast_cleaners (removes : Nat → Cleaner.Entry → Bool)
    (ages : Cleaner.Ages removes) : Refresh.Outlasts removes Session.process := by sorry

@[kills files_outlast_cleaners]
theorem files_outlast_cleaners_rejects_unrefreshed :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes → Refresh.Outlasts removes (Process.unrefreshed Session.process) := by
  sorry

@[kills files_outlast_cleaners]
theorem files_outlast_cleaners_rejects_never :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes →
          Refresh.Outlasts removes (Process.neverRefreshes Session.process) := by
  sorry

@[kills files_outlast_cleaners]
theorem files_outlast_cleaners_rejects_sleeps_past :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes →
          Refresh.Outlasts removes (Process.sleepsPastRefresh Session.process) := by
  sorry

@[kills files_outlast_cleaners]
theorem files_outlast_cleaners_rejects_locks_only :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes →
          Refresh.Outlasts removes (Process.refreshesLocksOnly Session.process) := by
  sorry

theorem state_moves_whole : Migrate.MovesWhole Session.names.relocate := by sorry

@[kills state_moves_whole]
theorem state_moves_whole_rejects_held :
    ¬Migrate.MovesWhole (Names.Directory.movesHeld Session.names).relocate := by sorry

@[kills state_moves_whole]
theorem state_moves_whole_rejects_overwrites :
    ¬Migrate.MovesWhole (Names.Directory.overwrites Session.names).relocate := by sorry

@[kills state_moves_whole]
theorem state_moves_whole_rejects_removed_records :
    ¬Migrate.MovesWhole (Names.Directory.removesRecords Session.names).relocate := by sorry

@[kills state_moves_whole]
theorem state_moves_whole_rejects_left_behind :
    ¬Migrate.MovesWhole (Names.Directory.leavesBehind Session.names).relocate := by sorry

@[kills state_moves_whole]
theorem state_moves_whole_rejects_strands :
    ¬Migrate.MovesWhole (Names.Directory.strands Session.names).relocate := by sorry

@[kills state_moves_whole]
theorem state_moves_whole_rejects_split :
    ¬Migrate.MovesWhole (Names.Directory.splitsMoved Session.names).relocate := by sorry

theorem records_named : Names.RecordsNamed Session.names := by sorry

@[kills records_named]
theorem records_named_rejects_kept :
    ¬Names.RecordsNamed (Names.Directory.sweepsNothing Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_held :
    ¬Names.RecordsNamed (Names.Directory.sweepsHeld Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_keys :
    ¬Names.RecordsNamed (Names.Directory.sweepsKeys Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_shadowed :
    ¬Names.RecordsNamed (Names.Directory.keepsShadowed Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_entered :
    ¬Names.RecordsNamed (Names.Directory.sweepsEntered Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_strays :
    ¬Names.RecordsNamed (Names.Directory.sweepsStrays Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_logs :
    ¬Names.RecordsNamed (Names.Directory.keepsLogs Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_replaced :
    ¬Names.RecordsNamed (Names.Directory.keepsReplaced Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_entries_only :
    ¬Names.RecordsNamed (Names.Directory.entriesOnly Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unread :
    ¬Names.RecordsNamed (Names.Directory.sweepsUnread Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unlisted :
    ¬Names.RecordsNamed (Names.Directory.sweepsUnlisted Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_orphans :
    ¬Names.RecordsNamed (Names.Directory.sweepsOrphans Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_untold :
    ¬Names.RecordsNamed (Names.Directory.tellsNoOrphans Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unlinked :
    ¬Names.RecordsNamed (Names.Directory.relinksNothing Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_relinked_taken :
    ¬Names.RecordsNamed (Names.Directory.relinksTaken Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_relinked_unkept :
    ¬Names.RecordsNamed (Names.Directory.relinksUnkept Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_dismissed :
    ¬Names.RecordsNamed (Names.Directory.keepsDismissed Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_ended :
    ¬Names.RecordsNamed (Names.Directory.dropsEnded Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unrecorded :
    ¬Names.RecordsNamed (Names.Directory.writesNoRecords Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_carried :
    ¬Names.RecordsNamed (Names.Directory.shadowsCarried Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unread_records :
    ¬Names.RecordsNamed (Names.Directory.sweepsUnreadRecords Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_taken_keys :
    ¬Names.RecordsNamed (Names.Directory.sweepsTakenKeys Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_digits :
    ¬Names.RecordsNamed (Names.Directory.relinksDigits Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_around_renamed :
    ¬Names.RecordsNamed (Names.Directory.relinksAroundRenamed Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_undecodable :
    ¬Names.RecordsNamed (Names.Directory.strandsUndecodable Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_newer :
    ¬Names.RecordsNamed (Names.Directory.relinksNewer Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_over_newer :
    ¬Names.RecordsNamed (Names.Directory.recordsOverNewer Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unmigrated :
    ¬Names.RecordsNamed (Names.Directory.recordsUnmigrated Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_unlocked :
    ¬Names.RecordsNamed (Names.Directory.writesUnlocked Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_past_deadline :
    ¬Names.RecordsNamed (Names.Directory.writesPastDeadline Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_lock_wait :
    ¬Names.RecordsNamed (Names.Directory.writesToLockWait Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_first_look :
    ¬Names.RecordsNamed (Names.Directory.tellsFirstLook Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_untold_failures :
    ¬Names.RecordsNamed (Names.Directory.tellsNoFailures Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_untold_left :
    ¬Names.RecordsNamed (Names.Directory.tellsNoneLeft Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_told_yielded :
    ¬Names.RecordsNamed (Names.Directory.tellsYielded Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_listing_order :
    ¬Names.RecordsNamed (Names.Directory.relinksInListingOrder Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_uncut :
    ¬Names.RecordsNamed (Names.Directory.relinksUncut Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_each_entry :
    ¬Names.RecordsNamed (Names.Directory.recordsEachEntry Session.names) := by sorry

@[kills records_named]
theorem records_named_rejects_record_ids :
    ¬Names.RecordsNamed (Names.Directory.migratesOverRecords Session.names) := by sorry

theorem entries_recorded : Names.EntriesRecorded Session.names := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_kept :
    ¬Names.EntriesRecorded (Names.Directory.prunesNothing Session.names) := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_held :
    ¬Names.EntriesRecorded (Names.Directory.prunesHeld Session.names) := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_recorded :
    ¬Names.EntriesRecorded (Names.Directory.prunesRecorded Session.names) := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_files :
    ¬Names.EntriesRecorded (Names.Directory.keepsOnFiles Session.names) := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_by_name :
    ¬Names.EntriesRecorded (Names.Directory.prunesByName Session.names) := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_unread :
    ¬Names.EntriesRecorded (Names.Directory.prunesUnread Session.names) := by sorry

@[kills entries_recorded]
theorem entries_recorded_rejects_unlisted :
    ¬Names.EntriesRecorded (Names.Directory.prunesUnlisted Session.names) := by sorry

theorem entries_durable
    (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray)
    (durable : Os.Place.Durable afterCrash) : Names.EntriesDurable Session.names afterCrash := by
  sorry

@[kills entries_durable]
theorem entries_durable_rejects_unflushed :
    ¬∀ (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray),
        Os.Place.Durable afterCrash →
          Names.EntriesDurable (Names.Directory.linksUnflushed Session.names) afterCrash := by
  sorry

@[kills entries_durable]
theorem entries_durable_rejects_dir_unflushed :
    ¬∀ (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray),
        Os.Place.Durable afterCrash →
          Names.EntriesDurable (Names.Directory.dirUnflushed Session.names) afterCrash := by
  sorry

@[kills entries_durable]
theorem entries_durable_rejects_unreplaced :
    ¬∀ (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray),
        Os.Place.Durable afterCrash →
          Names.EntriesDurable (Names.Directory.recordsUnreplaced Session.names) afterCrash := by
  sorry

theorem listings_keep (listed : List String → Os.Found (List String))
    (whole : Os.Dir.Whole listed) : Names.ListingsKeep Session.names listed := by sorry

@[kills listings_keep]
theorem listings_keep_rejects_unlisted :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.sweepsUnlisted Session.names) listed := by
  sorry

@[kills listings_keep]
theorem listings_keep_rejects_prune_unlisted :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.prunesUnlisted Session.names) listed := by
  sorry

@[kills listings_keep]
theorem listings_keep_rejects_unread :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.sweepsUnread Session.names) listed := by
  sorry

@[kills listings_keep]
theorem listings_keep_rejects_relinks_unread :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.relinksUnread Session.names) listed := by
  sorry

@[kills listings_keep]
theorem listings_keep_rejects_orphans :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.sweepsOrphans Session.names) listed := by
  sorry

theorem replaced_gone : Names.ReplacedGone Session.names := by sorry

@[kills replaced_gone]
theorem replaced_gone_rejects_unforgotten :
    ¬Names.ReplacedGone (Names.Directory.replacesUnforgotten Session.names) := by sorry

@[kills replaced_gone]
theorem replaced_gone_rejects_unmoved :
    ¬Names.ReplacedGone (Names.Directory.replacesUnmoved Session.names) := by sorry

theorem unread_refused : Names.UnreadRefused Session.names := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_absent :
    ¬Names.UnreadRefused (Names.Directory.unreadAsAbsent Session.names) := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_unlisted :
    ¬Names.UnreadRefused (Names.Directory.unlistedAsMissing Session.names) := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_untold :
    ¬Names.UnreadRefused (Names.Directory.tellsNoUnread Session.names) := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_keys :
    ¬Names.UnreadRefused (Names.Directory.keysUnchecked Session.names) := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_record_absent :
    ¬Names.UnreadRefused (Names.Directory.recordUnreadAsAbsent Session.names) := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_shown :
    ¬Names.UnreadRefused (Names.Directory.showsUnchecked Session.names) := by sorry

@[kills unread_refused]
theorem unread_refused_rejects_newer :
    ¬Names.UnreadRefused (Names.Directory.newerAsDamaged Session.names) := by sorry

theorem told_once : Start.ToldOnce Session.process := by sorry

@[kills told_once]
theorem told_once_rejects_untold : ¬Start.ToldOnce (Process.prunesUntold Session.process) := by
  sorry

@[kills told_once]
theorem told_once_rejects_told : ¬Start.ToldOnce (Process.keepsTold Session.process) := by sorry

theorem start_keeps_saved
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) : Start.KeepsSaved Session.process placed := by sorry

@[kills start_keeps_saved]
theorem start_keeps_saved_rejects_unread :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          Start.KeepsSaved (Process.unreadAsUnsaved Session.process) placed := by
  sorry

@[kills start_keeps_saved]
theorem start_keeps_saved_rejects_replacing :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          Start.KeepsSaved (Process.firstReplaces Session.process) placed := by
  sorry

theorem runs_what_was_asked : Start.RunsWhatWasAsked Session.process := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_inherited :
    ¬Start.RunsWhatWasAsked (Process.inheritsIgnored Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_huge_pages_off :
    ¬Start.RunsWhatWasAsked (Process.keepsHugePagesOff Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_silent :
    ¬Start.RunsWhatWasAsked (Process.dirOnly Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_through_shell :
    ¬Start.RunsWhatWasAsked (Process.throughShell Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_cli_only :
    ¬Start.RunsWhatWasAsked (Process.cliOnly Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_hands_nothing :
    ¬Start.RunsWhatWasAsked (Process.handsNothing Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_refuses_handed :
    ¬Start.RunsWhatWasAsked (Process.refusesHanded Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_empties_handed :
    ¬Start.RunsWhatWasAsked (Process.emptiesHanded Session.process) := by sorry

@[kills runs_what_was_asked]
theorem runs_what_was_asked_rejects_headless :
    ¬Start.RunsWhatWasAsked (Process.headless Session.process) := by sorry

theorem environment_exact (listed : List (List UInt8) → List (List UInt8))
    (lists : Os.Env.Lists listed) :
    Start.EnvironmentExact Mediation.versionNumber listed Session.process := by sorry

@[kills environment_exact]
theorem environment_exact_rejects_keeps_lingers :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.keepsLingers Session.process) := by
  sorry

@[kills environment_exact]
theorem environment_exact_rejects_keeps_term :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.keepsTerm Session.process) := by
  sorry

@[kills environment_exact]
theorem environment_exact_rejects_drops_malformed :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.dropsMalformed Session.process) := by
  sorry

@[kills environment_exact]
theorem environment_exact_rejects_drops_unreadable :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.dropsUnreadable Session.process) := by
  sorry

@[kills environment_exact]
theorem environment_exact_rejects_refuses_handed :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.refusesHanded Session.process) := by
  sorry

@[witness environment_exact]
theorem environment_exact_applies :
    ∃ listed : List (List UInt8) → List (List UInt8), Os.Env.Lists listed := by sorry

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
    ¬EndingProtocol.of (Session.Machine.without Effect.hangsUp Session.impl) := by sorry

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

@[kills ending_protocol]
theorem ending_protocol_rejects_interrupted_dropped :
    ¬EndingProtocol.of (Session.Machine.dropsInterrupted Session.impl) := by sorry

@[kills ending_protocol]
theorem ending_protocol_rejects_unknown_dropped :
    ¬EndingProtocol.of (Session.Machine.dropsUnknown Session.impl) := by sorry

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
theorem stops_exactly_rejects_stops_at_end :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.stopsAtEnd Session.impl) Session.process o pre ev id
                m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_stops_on_tick :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.stopsOnTick Session.impl) Session.process o pre ev id
                m gone member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_forces_first :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.forcesFirst Session.process) o pre ev id m gone
                member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_never_forces :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.neverForces Session.process) o pre ev id m gone
                member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_forgets_kill :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.forgetsKill Session.process) o pre ev id m gone
                member reaches := by
  sorry

@[kills stops_exactly]
theorem stops_exactly_rejects_killed_always :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.killedAlways Session.process) o pre ev id m gone
                member reaches := by
  sorry

theorem ended_answers : Session.EndedAnswers.of Session.impl := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_stopped :
    ¬Session.EndedAnswers.of (Session.Machine.stopsAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_saved :
    ¬Session.EndedAnswers.of (Session.Machine.savesAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_untold :
    ¬Session.EndedAnswers.of (Session.Machine.untoldAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_upgraded :
    ¬Session.EndedAnswers.of (Session.Machine.upgradesAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_ended_twice :
    ¬Session.EndedAnswers.of (Session.Machine.exitsAgain Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_typed :
    ¬Session.EndedAnswers.of (Session.Machine.answersTyped Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_focused :
    ¬Session.EndedAnswers.of (Session.Machine.focusesAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_resized :
    ¬Session.EndedAnswers.of (Session.Machine.resizesAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_silent :
    ¬Session.EndedAnswers.of (Session.Machine.silentAfterEnd Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_kill_untold :
    ¬Session.EndedAnswers.of (Session.Machine.killsUntold Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_leaves_running :
    ¬Session.EndedAnswers.of (Session.Machine.leavesRunning Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_attach_drops :
    ¬Session.EndedAnswers.of (Session.Machine.dropsAtAttach Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_resize_refused :
    ¬Session.EndedAnswers.of (Session.Machine.refusesResize Session.impl) := by sorry

@[kills ended_answers]
theorem ended_answers_rejects_upgrade_refused :
    ¬Session.EndedAnswers.of (Session.Machine.refusesUpgrade Session.impl) := by sorry

theorem answers_true (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave) :
    App.AnswersTrue.of Session.store Import.impl App.client Session.impl afterSave := by sorry

@[kills answers_true]
theorem answers_true_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store (Import.Importer.hangsUp Import.impl) App.client
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.alwaysResumes App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unknowing App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_failed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitFails App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unread_patience :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.unreadPatience App.client Session.process.drainTimeoutMs) Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_lock :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.byLock App.client) Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_saved_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client
            (Session.Machine.savedUnknown Session.impl) afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client
            (Session.Machine.silent Session.impl) afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_sends_blind :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.sendsBlind App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_sends_part :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.sendsPart App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_sends_cut :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.sendsCut App.client) Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_sends_ended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.sendsEnded App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_untold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.untold App.client) Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_saved_as_killed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.savedAsKilled App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_visits_as_waits :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.visitsAsWaits App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_missing_ended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.missingEnded App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_waits_on_saved :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitsOnSaved App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_restarted_hold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.restartsHold App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_late_asked :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .asked)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_late_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .held)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_kill_mute :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsMute App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_daemon_as_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.daemonAsHeld App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_looks_on :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.looksOn App.client) Session.impl
            afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_visits_known :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.visitsKnown App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_watcher_discards :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.watcherDiscards App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_agent_discards :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.agentDiscards App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_interrupted_shown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.interruptedShown App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unknown_shown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unknownShown App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_kill_unended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsUnended App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_waits_mute :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitsMute App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_waits_unasked :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitsUnasked App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unsent_untold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unsentUntold App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_unsent_uncounted :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unsentUncounted App.client)
            Session.impl afterSave := by
  sorry

@[kills answers_true]
theorem answers_true_rejects_lost_is_done :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.lostIsDone App.client)
            Session.impl afterSave := by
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
theorem bounded_rejects_admitting_all :
    ¬App.Bounded.of Session.impl (Process.admitsAll Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_letting_none :
    ¬App.Bounded.of Session.impl (Process.letsNone Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_letting_any :
    ¬App.Bounded.of Session.impl (Process.letsAny Session.process) App.client Import.impl := by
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

@[kills bounded]
theorem bounded_rejects_reads_no_handed :
    ¬App.Bounded.of Session.impl (Process.readsNoHanded Session.process) App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_holds_no_answer :
    ¬App.Bounded.of Session.impl (Process.holdsNoAnswer Session.process) App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_reads_no_answer :
    ¬App.Bounded.of Session.impl (Process.readsNoAnswer Session.process) App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_drops_answer :
    ¬App.Bounded.of Session.impl (Process.dropsAnswer Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_gathers_all :
    ¬App.Bounded.of Session.impl (Process.gathersAll Session.process) App.client Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_waits_on_handed :
    ¬App.Bounded.of Session.impl (Process.waitsOnHanded Session.process) App.client
        Import.impl := by
  sorry

@[kills bounded]
theorem bounded_rejects_takes_all_handed :
    ¬App.Bounded.of Session.impl (Process.takesAllHanded Session.process) App.client
        Import.impl := by
  sorry

theorem handed_fits (starts : List (List UInt8) → List (List UInt8) → Bool)
    (within : Os.Exec.Within Os.Exec.argCap starts) : App.HandedFits starts Session.process := by
  sorry

@[kills handed_fits]
theorem handed_fits_rejects_reads_no_handed :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.readsNoHanded Session.process) := by
  sorry

@[kills handed_fits]
theorem handed_fits_rejects_caps_at_args :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.capsAtArgs Session.process) := by
  sorry

@[kills handed_fits]
theorem handed_fits_rejects_hands_nothing :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.handsNothing Session.process) := by
  sorry

@[witness handed_fits]
theorem handed_fits_applies :
    ∃ starts : List (List UInt8) → List (List UInt8) → Bool,
      Os.Exec.Within Os.Exec.argCap starts := by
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
theorem patient_rejects_brief_handed :
    ¬App.Patient (Process.briefHanded Session.process) Session.names App.client Import.impl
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
theorem patient_rejects_loses_answers :
    ¬App.Patient (Process.losesAnswers Session.process) Session.names App.client Import.impl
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

@[kills patient]
theorem patient_rejects_hour_claim :
    ¬App.Patient (Process.claimsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_probe :
    ¬App.Patient (Process.probesForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_handed :
    ¬App.Patient (Process.handedForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_reply :
    ¬App.Patient (Process.repliesForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_lock :
    ¬App.Patient Session.process (Names.Directory.locksForAnHour Session.names) App.client
        Import.impl Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_summary :
    ¬App.Patient Session.process Session.names (App.Client.summarizesForAnHour App.client)
        Import.impl Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_start :
    ¬App.Patient Session.process Session.names (App.Client.startsForAnHour App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_socket :
    ¬App.Patient Session.process Session.names (App.Client.listensForAnHour App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_taken :
    ¬App.Patient Session.process Session.names (App.Client.waitsOnTakerForAnHour App.client)
        Import.impl Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_upgrade :
    ¬App.Patient Session.process Session.names (App.Client.upgradesForAnHour App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_look :
    ¬App.Patient Session.process Session.names (App.Client.looksForAnHour App.client) Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_export :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.exportsForAnHour Import.impl) Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_command :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.commandsForAnHour Import.impl) Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_hour_drain :
    ¬App.Patient (Process.drainsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_gives_up_on_silence :
    ¬App.Patient (Process.givesUpOnSilence Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_asks_forever :
    ¬App.Patient (Process.asksForever Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

@[kills patient]
theorem patient_rejects_gives_up_on_queues :
    ¬App.Patient (Process.givesUpOnQueues Session.process) Session.names App.client Import.impl
        Display.listing := by
  sorry

theorem disk_waits_bounded : App.DiskWaitsBounded Session.process App.client := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_late :
    ¬App.DiskWaitsBounded (Process.lateAfterAnHour Session.process) App.client := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_brief_look :
    ¬App.DiskWaitsBounded Session.process (App.Client.looksBriefly App.client) := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_brief_upgrade :
    ¬App.DiskWaitsBounded Session.process (App.Client.upgradesBriefly App.client) := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_brief_start :
    ¬App.DiskWaitsBounded Session.process (App.Client.startsBriefly App.client) := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_brief_socket :
    ¬App.DiskWaitsBounded Session.process (App.Client.listensBriefly App.client) := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_brief_taken :
    ¬App.DiskWaitsBounded Session.process (App.Client.waitsOnTakerBriefly App.client) := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_hour_probe :
    ¬App.DiskWaitsBounded (Process.probesForAnHour Session.process) App.client := by sorry

@[kills disk_waits_bounded]
theorem disk_waits_bounded_rejects_hour_claim :
    ¬App.DiskWaitsBounded (Process.claimsForAnHour Session.process) App.client := by sorry

theorem kill_waits_for_program : App.KillWaits.of Session.impl Session.process App.client := by
  sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_unwaited :
    ¬App.KillWaits.of Session.impl Session.process (App.Client.killsUnwaited App.client) := by sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_asks_forever :
    ¬App.KillWaits.of Session.impl (Process.asksForever Session.process) App.client := by sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_saves_on_loop :
    ¬App.KillWaits.of Session.impl (Process.savesOnLoop Session.process) App.client := by sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_looks_long :
    ¬App.KillWaits.of Session.impl (Process.looksLong Session.process) App.client := by sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_hour_nap :
    ¬App.KillWaits.of Session.impl (Process.napsForAnHour Session.process) App.client := by sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_exits :
    ¬App.KillWaits.of (Session.Machine.killExits Session.impl) Session.process App.client := by
  sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_untold :
    ¬App.KillWaits.of (Session.Machine.without Effect.tells Session.impl) Session.process
        App.client := by
  sorry

@[kills kill_waits_for_program]
theorem kill_waits_for_program_rejects_recorded_early :
    ¬App.KillWaits.of (Session.Machine.recordsAlways Session.impl) Session.process App.client := by
  sorry

theorem talk_exact (read : List UInt8 → List UInt8) (kept : Os.Channel.Kept read) :
    Hold.TalkExact Session.talk Session.eventNotes Session.wire read := by sorry

@[kills talk_exact]
theorem talk_exact_rejects_unheld :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.forgetsHeld Session.talk) Session.eventNotes Session.wire
            read := by
  sorry

@[kills talk_exact]
theorem talk_exact_rejects_told_cut :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.losesTold Session.talk) Session.eventNotes Session.wire
            read := by
  sorry

@[kills talk_exact]
theorem talk_exact_rejects_said_cut :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.losesSaid Session.talk) Session.eventNotes Session.wire
            read := by
  sorry

@[kills talk_exact]
theorem talk_exact_rejects_answer_cut :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.readsCut Session.talk) Session.eventNotes Session.wire
            read := by
  sorry

@[kills talk_exact]
theorem talk_exact_rejects_events_lost :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact Session.talk (Hold.Notes.losesLast Session.eventNotes) Session.wire
            read := by
  sorry

theorem talk_frozen : Hold.TalkFrozen Session.talk Session.eventNotes Session.wire := by sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_undirected :
    ¬Hold.TalkFrozen (Hold.Talk.forgetsDirs Session.talk) Session.eventNotes Session.wire := by
  sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_renamed :
    ¬Hold.TalkFrozen (Hold.Talk.renames Session.talk) Session.eventNotes Session.wire := by sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_told_renumbered :
    ¬Hold.TalkFrozen (Hold.Talk.renumbersTold Session.talk) Session.eventNotes Session.wire := by
  sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_said_renumbered :
    ¬Hold.TalkFrozen (Hold.Talk.renumbersSaid Session.talk) Session.eventNotes Session.wire := by
  sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_recounted :
    ¬Hold.TalkFrozen (Hold.Talk.recounts Session.talk) Session.eventNotes Session.wire := by sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_events_renumbered :
    ¬Hold.TalkFrozen Session.talk (Hold.Notes.renumbered Session.eventNotes) Session.wire := by
  sorry

@[kills talk_frozen]
theorem talk_frozen_rejects_asks_renumbered :
    ¬Hold.TalkFrozen Session.talk (Hold.Notes.renumbersAsks Session.eventNotes)
        (Wire.Codec.renumbersAsks Session.wire) := by
  sorry

theorem talk_refuses : Hold.TalkRefuses Session.talk Session.eventNotes Session.worker := by sorry

@[kills talk_refuses]
theorem talk_refuses_rejects_told_guess :
    ¬Hold.TalkRefuses (Hold.Talk.guesses Session.talk) Session.eventNotes Session.worker := by sorry

@[kills talk_refuses]
theorem talk_refuses_rejects_said_guess :
    ¬Hold.TalkRefuses (Hold.Talk.guessesSaid Session.talk) Session.eventNotes Session.worker := by
  sorry

@[kills talk_refuses]
theorem talk_refuses_rejects_events_guess :
    ¬Hold.TalkRefuses Session.talk (Hold.Notes.guesses Session.eventNotes) Session.worker := by
  sorry

@[kills talk_refuses]
theorem talk_refuses_rejects_unread_note :
    ¬Hold.TalkRefuses Session.talk Session.eventNotes
        (Hold.Worker.skipsUnread Session.eventNotes Session.worker) := by
  sorry

theorem holder_exact : Hold.HolderExact Session.eventNotes Session.holder := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_repeating :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.repeats Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_hanging_up :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.hangsUp Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_asking_nothing :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.asksNothing Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_giving_nothing :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.givesNothing Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_typing_nothing :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.typesNothing Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_typing_through_workers :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.typesThroughWorkers Session.holder) := by
  sorry

@[kills holder_exact]
theorem holder_exact_rejects_unturned :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.keepsTurns Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_unbounded :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.hearsAlways Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_answering_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.answersNone Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_uncounted :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.countsNothing Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_left_open :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.leavesOpen Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_forgetting_notes :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsNotes Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_forgetting_items :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsItems Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_telling_taken :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.tellsTaken Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_telling_typed :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.tellsTyped Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_talking_on :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.talksOn Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_forgetting_deaths :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsDeaths Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_blaming_items :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.blamesItems Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_losing_untold :
    ¬Hold.HolderExact Session.eventNotes
        (Hold.Holder.losesUntold Session.eventNotes Session.holder) := by
  sorry

@[kills holder_exact]
theorem holder_exact_rejects_forgetting_discard :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsDiscard Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_starting_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.startsNone Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_starting_same :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.startsSame Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_trusting :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.trusts Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_no_nap :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.napsNever Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_ending_too :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.endsToo Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_reading_never :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.readsNever Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_reading_always :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.readsAlways Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_waiting_for_good :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsForGood Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_waiting_long :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsLong Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_late_for_good :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.lateForGood Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_forgetting_newest :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsNewest Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_flushing_never :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.flushesNever Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_telling_no_read :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.tellsNoRead Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_burying_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.buriesNone Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_awaiting_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsNone Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_waiting_workers_long :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsWorkersLong Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_waiting_workers_briefly :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsWorkersBriefly Session.holder) := by
  sorry

@[kills holder_exact]
theorem holder_exact_rejects_forgetting_stalls :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsStalls Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_nudging_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.nudgesNone Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_nudging_again :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.nudgesAgain Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_burying_idle :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.buriesIdle Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_burying_coming :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.buriesComing Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_awaiting_typed :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsTyped Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_awaiting_until_read :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsUntilRead Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_awaiting_taken :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsTaken Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_awaiting_answered :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsAnswered Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_waiting_anew_for_words :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsAnewForWords Session.holder) := by sorry

@[kills holder_exact]
theorem holder_exact_rejects_waiting_once :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsOnce Session.holder) := by sorry

theorem workers_cost_nothing {V Plan : Type} (M : Session.Machine V Plan) (exe : String)
    (own : Bool) (base : ByteArray) (s₀ : M.State) (heard : List Hold.Event)
    (began : (M.unpack base).map Prod.fst = some s₀)
    (honest : Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard) :
    Hold.WorkersCostNothing Session.eventNotes Session.worker M exe own base s₀ heard := by sorry

@[kills workers_cost_nothing]
theorem workers_cost_nothing_rejects_skipping_notes :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing Session.eventNotes (Hold.Worker.skipsNotes Session.worker) M exe
            own base s₀ heard := by
  sorry

@[kills workers_cost_nothing]
theorem workers_cost_nothing_rejects_untold_ending :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing Session.eventNotes (Hold.Worker.endsUntold Session.worker) M exe
            own base s₀ heard := by
  sorry

@[kills workers_cost_nothing]
theorem workers_cost_nothing_rejects_kept_discarded :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing Session.eventNotes (Hold.Worker.keepsDiscarded Session.worker) M
            exe own base s₀ heard := by
  sorry

@[witness workers_cost_nothing]
theorem workers_cost_nothing_applies :
    ∃ (V Plan : Type) (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
      (s₀ : M.State) (heard : List Hold.Event) (_ : (M.unpack base).map Prod.fst = some s₀),
      Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard := by
  sorry

theorem no_item_sticks : Hold.NoItemSticks Session.worker := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_taking_none :
    ¬Hold.NoItemSticks (Hold.Worker.takesNone Session.worker) := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_taking_all :
    ¬Hold.NoItemSticks (Hold.Worker.takesAll Session.worker) := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_taking_all_soon :
    ¬Hold.NoItemSticks (Hold.Worker.takesAllSoon Session.worker) := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_passing_nothing :
    ¬Hold.NoItemSticks (Hold.Worker.passesNothing Session.worker) := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_passing_ends :
    ¬Hold.NoItemSticks (Hold.Worker.passesEnds Session.worker) := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_passing_on :
    ¬Hold.NoItemSticks (Hold.Worker.passesOn Session.worker) := by sorry

@[kills no_item_sticks]
theorem no_item_sticks_rejects_passing_untold :
    ¬Hold.NoItemSticks (Hold.Worker.passesUntold Session.worker) := by sorry

theorem attach_goes_on :
    Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
      (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_typing_over_worker :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOverWorker Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_dying_with_worker :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.diesWithWorker Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_coming_back_forever :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.comesBackForever Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_leaving_cut :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesCut Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_overtyping :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.overtypes Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_typing_looking :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesLooking Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_keeping_size :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.keepsSize Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_typing_unsaid :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesUnsaid Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_saying_every_size :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.saysEverySize Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_forgetting_asks :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.forgetsAsks Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_losing_why :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.losesWhy Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_unseeing :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1))
        (Attach.Machine.unseeing (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_typing_only_hearing :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOnlyHearing Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_reading_ahead :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.readsAhead Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_holding_all_shown :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.holdsAllShown Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_leaving_holding :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesHolding Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_staying_for_good :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.staysForGood Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_showing_leaver :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.showsLeaver Session.attach) := by
  sorry

@[kills attach_goes_on]
theorem attach_goes_on_rejects_leaving_slowly :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesSlowly Session.attach) := by
  sorry

theorem program_untouched : Laws.ProgramUntouched Session.holder := by sorry

@[kills program_untouched]
theorem program_untouched_rejects_repeating :
    ¬Laws.ProgramUntouched (Hold.Holder.repeats Session.holder) := by sorry

@[kills program_untouched]
theorem program_untouched_rejects_hanging_up :
    ¬Laws.ProgramUntouched (Hold.Holder.hangsUp Session.holder) := by sorry

@[kills program_untouched]
theorem program_untouched_rejects_asking_nothing :
    ¬Laws.ProgramUntouched (Hold.Holder.asksNothing Session.holder) := by sorry

@[kills program_untouched]
theorem program_untouched_rejects_giving_nothing :
    ¬Laws.ProgramUntouched (Hold.Holder.givesNothing Session.holder) := by sorry

@[kills program_untouched]
theorem program_untouched_rejects_typing_nothing :
    ¬Laws.ProgramUntouched (Hold.Holder.typesNothing Session.holder) := by sorry

@[kills program_untouched]
theorem program_untouched_rejects_typing_through_workers :
    ¬Laws.ProgramUntouched (Hold.Holder.typesThroughWorkers Session.holder) := by sorry

theorem typed_arrives (read : List UInt8 → List UInt8) (kept : Os.Channel.Kept read)
    (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
    (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat)
    (carried : Laws.Carried Session.attach read mode cols rows events heard line taken) :
    Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
      (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base heard line
      taken := by
  sorry

@[kills typed_arrives]
theorem typed_arrives_rejects_typing_over_worker :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried (Attach.Machine.typesOverWorker Session.attach) read mode cols rows events
                heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base
                heard line taken := by
  sorry

@[kills typed_arrives]
theorem typed_arrives_rejects_overtyping :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried (Attach.Machine.overtypes Session.attach) read mode cols rows events heard
                line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base
                heard line taken := by
  sorry

@[kills typed_arrives]
theorem typed_arrives_rejects_typing_looking :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried (Attach.Machine.typesLooking Session.attach) read mode cols rows events
                heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base
                heard line taken := by
  sorry

@[kills typed_arrives]
theorem typed_arrives_rejects_typing_nothing :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried Session.attach read mode cols rows events heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) (Hold.Holder.typesNothing Session.holder) mode cols
                rows events exe own base heard line taken := by
  sorry

@[kills typed_arrives]
theorem typed_arrives_rejects_typing_through_workers :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried Session.attach read mode cols rows events heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) (Hold.Holder.typesThroughWorkers Session.holder)
                mode cols rows events exe own base heard line taken := by
  sorry

@[kills typed_arrives]
theorem typed_arrives_rejects_repeating :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried Session.attach read mode cols rows events heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) (Hold.Holder.repeats Session.holder) mode cols rows
                events exe own base heard line taken := by
  sorry

@[witness typed_arrives]
theorem typed_arrives_applies :
    ∃ (read : List UInt8 → List UInt8) (_ : Os.Channel.Kept read) (mode : Session.Mode) (cols rows :
      UInt32) (events : List Attach.Event) (_exe : String) (_own : Bool) (_base : ByteArray) (heard
      : List Hold.Event) (line taken : Nat),
      Laws.Carried Session.attach read mode cols rows events heard line taken := by
  sorry

theorem views_true {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool)
    (base : ByteArray) (s₀ : M.State) (heard : List Hold.Event) (here : String)
    (began : (M.unpack base).map Prod.fst = some s₀)
    (honest : Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard) :
    Laws.ViewsTrue Session.eventNotes Session.holder Session.worker M exe own base s₀ heard
      here := by
  sorry

@[kills views_true]
theorem views_true_rejects_skipping_notes :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event) (here : String),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Laws.ViewsTrue Session.eventNotes Session.holder (Hold.Worker.skipsNotes Session.worker) M
            exe own base s₀ heard here := by
  sorry

@[kills views_true]
theorem views_true_rejects_forgetting_notes :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event) (here : String),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Laws.ViewsTrue Session.eventNotes (Hold.Holder.forgetsNotes Session.holder) Session.worker
            M exe own base s₀ heard here := by
  sorry

@[witness views_true]
theorem views_true_applies :
    ∃ (V Plan : Type) (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
      (s₀ : M.State) (heard : List Hold.Event) (_here : String) (_ :
      (M.unpack base).map Prod.fst = some s₀),
      Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard := by
  sorry

theorem newest_kept : Laws.NewestKept Session.eventNotes Session.holder := by sorry

@[kills newest_kept]
theorem newest_kept_rejects_forgetting_newest :
    ¬Laws.NewestKept Session.eventNotes (Hold.Holder.forgetsNewest Session.holder) := by sorry

@[kills newest_kept]
theorem newest_kept_rejects_flushing_never :
    ¬Laws.NewestKept Session.eventNotes (Hold.Holder.flushesNever Session.holder) := by sorry

@[kills newest_kept]
theorem newest_kept_rejects_telling_no_read :
    ¬Laws.NewestKept Session.eventNotes (Hold.Holder.tellsNoRead Session.holder) := by sorry

theorem nothing_waits_below :
    Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
      (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_typing_over_worker :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOverWorker Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_typing_only_hearing :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOnlyHearing Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_reading_ahead :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.readsAhead Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_holding_all_shown :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.holdsAllShown Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_leaving_holding :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesHolding Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_staying_for_good :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.staysForGood Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_leaving_slowly :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesSlowly Session.attach)
        Session.holder := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_typing_through_workers :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach
        (Hold.Holder.typesThroughWorkers Session.holder) := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_typing_nothing :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach
        (Hold.Holder.typesNothing Session.holder) := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_waiting_for_good :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach
        (Hold.Holder.waitsForGood Session.holder) := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_waiting_long :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach (Hold.Holder.waitsLong Session.holder) := by
  sorry

@[kills nothing_waits_below]
theorem nothing_waits_below_rejects_reading_never :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach (Hold.Holder.readsNever Session.holder) := by
  sorry

theorem no_worker_keeps : Laws.NoWorkerKeeps Session.holder := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_burying_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.buriesNone Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_awaiting_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsNone Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_waiting_workers_long :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsWorkersLong Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_waiting_workers_briefly :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsWorkersBriefly Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_forgetting_stalls :
    ¬Laws.NoWorkerKeeps (Hold.Holder.forgetsStalls Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_nudging_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.nudgesNone Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_nudging_again :
    ¬Laws.NoWorkerKeeps (Hold.Holder.nudgesAgain Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_burying_idle :
    ¬Laws.NoWorkerKeeps (Hold.Holder.buriesIdle Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_burying_coming :
    ¬Laws.NoWorkerKeeps (Hold.Holder.buriesComing Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_awaiting_typed :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsTyped Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_awaiting_until_read :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsUntilRead Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_awaiting_taken :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsTaken Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_awaiting_answered :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsAnswered Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_waiting_anew_for_words :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsAnewForWords Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_waiting_once :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsOnce Session.holder) := by sorry

@[kills no_worker_keeps]
theorem no_worker_keeps_rejects_starting_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.startsNone Session.holder) := by sorry

theorem upgrade_continues (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) :
    App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
      Session.impl Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_rebuilt :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.rebuilt Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_lossy :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.dropsOwed Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_closing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.closesAsker Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_resumed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.resumesHanded Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_never_saves :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.neverSaves Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_between :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.savesBetween Vt.Vt.atBoundary Session.impl) Session.process App.client
            exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_cancelling :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.cancelsBegun Session.impl) Session.process App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unconnected :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.dropsConns Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unprobed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.unprobed Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_any_format :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.anyFormat Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_credulous :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.takesAll Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_kept :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.keeps App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_equal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.anyBuild App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_keeps_send :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.keepsSend App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_hands_listing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.handsListing App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_unreaching :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.unreaching App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_mute :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.mute App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_names_no_format :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.namesNoFormat Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_reads_no_format :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.readsNoFormat Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_answers_nothing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.answersNothing Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_says_yes :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.saysYes Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_trusting_pid :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.trustsPid Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_any_user :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.anyUser Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_any_terminal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.anyTerminal Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_taking_early :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.takesEarly Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_killing_first :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.killsFirst Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_leaving_stopped :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.leavesStopped Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_continuing_others :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.continuesOthers Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_giving_up :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.givesUp Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_reading_late :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.readsLate Session.process) App.client exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_stranding :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.strands App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_takes_listing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.takesListing App.client) exec := by
  sorry

@[kills upgrade_continues]
theorem upgrade_continues_rejects_takes_handing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.takesHanding App.client) exec := by
  sorry

theorem resume_restores :
    App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops)
        (Session.Machine.bootsBlank (Vt.Vt.init 1 1) Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_forgetful :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.forgetsFields Session.impl)
        Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores.of (App.Client.damagedAsMissing App.client Session.store) Session.store
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
        (Session.renewed Terminal.ops) Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_unread :
    ¬App.ResumeRestores.of (App.Client.unreadAsMissing App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops)
        Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_unread_capture :
    ¬App.ResumeRestores.of (App.Client.unreadAsNoCheckpoint App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops)
        Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_saved_as_command :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.savedAsCommand Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_command_as_saved :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.commandAsSaved Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_always_captured :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.alwaysCaptured Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores.of (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores.of (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops)
        Session.impl Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_tiny :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops)
        (Session.Machine.freshFrom (Vt.Vt.init 1 1) Session.impl) Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_as_left :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.resumesAsLeft Session.impl)
        Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_dirless :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.dirless Session.impl)
        Import.impl := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_blank_screens :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.blankScreens Import.impl Vt.Vt.init) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_uncaptured :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.uncaptured Import.impl) := by
  sorry

@[kills resume_restores]
theorem resume_restores_rejects_unlabelled :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.unlabelled Import.impl) := by
  sorry

theorem command_held : Session.Offer.Held Terminal.ops Session.offer := by sorry

@[kills command_held]
theorem command_held_rejects_entered :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.enters Session.offer) := by sorry

@[kills command_held]
theorem command_held_rejects_forgotten :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.forgets Session.offer) := by sorry

@[kills command_held]
theorem command_held_rejects_ended :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.clings Session.offer) := by sorry

@[kills command_held]
theorem command_held_rejects_unquoted :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.unquoted Session.offer) := by sorry

@[kills command_held]
theorem command_held_rejects_forgetful :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.forgetful Session.offer) := by sorry

@[kills command_held]
theorem command_held_rejects_believed :
    ¬Session.Offer.Held Terminal.ops
        (Session.Offer.Offers.believes Terminal.ops Session.offer) := by
  sorry

theorem command_offered : Session.Offer.Offered Terminal.ops Session.offer := by sorry

@[kills command_offered]
theorem command_offered_rejects_eager :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.eager Session.offer) := by sorry

@[kills command_offered]
theorem command_offered_rejects_unsized :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.unsized Session.offer) := by sorry

@[kills command_offered]
theorem command_offered_rejects_repeated :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.repeats Session.offer) := by sorry

@[kills command_offered]
theorem command_offered_rejects_late :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.lingers Session.offer) := by sorry

theorem unloaded_told : App.UnloadedTold App.client := by sorry

@[kills unloaded_told]
theorem unloaded_told_rejects_kill : ¬App.UnloadedTold (App.Client.suggestsKill App.client) := by
  sorry

@[kills unloaded_told]
theorem unloaded_told_rejects_newer_as_damaged :
    ¬App.UnloadedTold (App.Client.newerAsDamaged App.client) := by sorry

@[kills unloaded_told]
theorem unloaded_told_rejects_unresolved_missing :
    ¬App.UnloadedTold (App.Client.unresolvedAsMissing App.client) := by sorry

theorem writes_clean :
    App.WritesClean.of Display.listing App.Serve.json Session.impl Selector.impl Terminal.Title.ansi
      Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
      Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_row :
    ¬App.WritesClean.of (Display.Listings.escapedRow Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_overridden :
    ¬App.WritesClean.of (Display.Listings.overridden Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset :
    ¬App.WritesClean.of (Display.Listings.resetting Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_raw :
    ¬App.WritesClean.of Display.listing (App.Serve.Json.raw App.Serve.json) Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_raw_notice :
    ¬App.WritesClean.of (Display.Listings.rawNotice Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_escaped_info :
    ¬App.WritesClean.of Display.listing App.Serve.json (Session.Machine.escapedInfo Session.impl)
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_frames :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetFrames Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_updates :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetUpdates Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_on_enter :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetOnEnter Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_reset_on_exit :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetOnExit Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
  sorry

@[kills writes_clean]
theorem writes_clean_rejects_erased_rows :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.erasesRows Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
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
theorem signals_standard_rejects_fails_late :
    ¬App.Signals.Standard App.cli (Process.failsLate Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_presence :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.colorByPresence Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_always_escapes :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.alwaysEscapes Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_unset_dumb :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.unsetDumb Os.env) := by sorry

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

@[kills signals_standard]
theorem signals_standard_rejects_program_statuses :
    ¬App.Signals.Standard (App.Cli.programStatuses App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_signal_statuses :
    ¬App.Signals.Standard (App.Cli.signalStatuses App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_deaf :
    ¬App.Signals.Standard App.cli (Process.deaf Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_nohup :
    ¬App.Signals.Standard App.cli (Process.nohup Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_child_stops :
    ¬App.Signals.Standard App.cli (Process.childStops Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_program_first :
    ¬App.Signals.Standard App.cli (Process.programFirst Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_signal_first :
    ¬App.Signals.Standard App.cli (Process.signalFirst Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_last_stop :
    ¬App.Signals.Standard App.cli (Process.lastStop Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_stop_leads :
    ¬App.Signals.Standard App.cli (Process.stopLeads Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_stop_trails :
    ¬App.Signals.Standard App.cli (Process.stopTrails Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_drops_stop :
    ¬App.Signals.Standard App.cli (Process.dropsStop Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_always_fences :
    ¬App.Signals.Standard App.cli (Process.alwaysFences Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_end_fences_only :
    ¬App.Signals.Standard App.cli (Process.endFencesOnly Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_tells_nothing :
    ¬App.Signals.Standard App.cli (Process.tellsNothing Session.process) Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_lossy_path :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.lossyPath Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_relative_xdg :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeXdg Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_unreadable_unset :
    ¬App.Signals.Standard App.cli (Process.readsUnreadableAsUnset Session.process) Os.env := by
  sorry

@[kills signals_standard]
theorem signals_standard_rejects_unset_home :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.unsetHome Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_relative_home :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeHome Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_relative_account :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeAccount Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_temp_state :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.tempState Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_relative_state_home :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeStateHome Os.env) := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_uncaught_refused :
    ¬App.Signals.Standard (App.Cli.uncaughtRefused App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_thread_refused :
    ¬App.Signals.Standard (App.Cli.threadRefused App.cli) Session.process Os.env := by sorry

@[kills signals_standard]
theorem signals_standard_rejects_thread_late :
    ¬App.Signals.Standard (App.Cli.threadLate App.cli) Session.process Os.env := by sorry

theorem stop_heard (reads : List UInt8 → List UInt8 → List (List UInt8))
    (piped : Os.Signal.Piped reads) : App.Signals.StopHeard reads Session.process := by sorry

@[kills stop_heard]
theorem stop_heard_rejects_deaf :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads → App.Signals.StopHeard reads (Process.deaf Session.process) := by
  sorry

@[kills stop_heard]
theorem stop_heard_rejects_nohup :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads → App.Signals.StopHeard reads (Process.nohup Session.process) := by
  sorry

@[kills stop_heard]
theorem stop_heard_rejects_child_stops :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.childStops Session.process) := by
  sorry

@[kills stop_heard]
theorem stop_heard_rejects_drops_stop :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.dropsStop Session.process) := by
  sorry

@[kills stop_heard]
theorem stop_heard_rejects_end_fences_only :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.endFencesOnly Session.process) := by
  sorry

@[kills stop_heard]
theorem stop_heard_rejects_last_stop :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads → App.Signals.StopHeard reads (Process.lastStop Session.process) := by
  sorry

@[kills stop_heard]
theorem stop_heard_rejects_stop_trails :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.stopTrails Session.process) := by
  sorry

@[witness stop_heard]
theorem stop_heard_applies :
    ∃ reads : List UInt8 → List UInt8 → List (List UInt8), Os.Signal.Piped reads := by sorry

theorem end_heard (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool)
    (piped : Os.Signal.Piped reads) (hung : Pty.Hangs hangs) :
    App.Signals.EndHeard reads hangs Session.process := by sorry

@[kills end_heard]
theorem end_heard_rejects_asks_on_signal :
    ¬∀ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
        Os.Signal.Piped reads →
          Pty.Hangs hangs →
          App.Signals.EndHeard reads hangs (Process.asksOnSignal Session.process) := by
  sorry

@[kills end_heard]
theorem end_heard_rejects_asks_on_close :
    ¬∀ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
        Os.Signal.Piped reads →
          Pty.Hangs hangs →
          App.Signals.EndHeard reads hangs (Process.asksOnClose Session.process) := by
  sorry

@[kills end_heard]
theorem end_heard_rejects_asks_unpiped :
    ¬∀ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
        Os.Signal.Piped reads →
          Pty.Hangs hangs →
          App.Signals.EndHeard reads hangs (Process.asksUnpiped Session.process) := by
  sorry

@[witness end_heard]
theorem end_heard_applies :
    ∃ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
      Os.Signal.Piped reads ∧ Pty.Hangs hangs := by
  sorry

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

theorem saves_told : Session.SavesTold.of Session.impl := by sorry

@[kills saves_told]
theorem saves_told_rejects_untold :
    ¬Session.SavesTold.of (Session.Machine.savesUntold Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_deaf :
    ¬Session.SavesTold.of (Session.Machine.savesDeaf Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_sticky :
    ¬Session.SavesTold.of (Session.Machine.savesSticky Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_kept_late :
    ¬Session.SavesTold.of (Session.Machine.savesKeepLate Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_ticked_late :
    ¬Session.SavesTold.of (Session.Machine.savesTickLate Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_sampled :
    ¬Session.SavesTold.of (Session.Machine.savesSampled Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_refreshed :
    ¬Session.SavesTold.of (Session.Machine.savesRefreshed Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_dated_at_ask :
    ¬Session.SavesTold.of (Session.Machine.savesDatedAtAsk Session.impl) := by sorry

@[kills saves_told]
theorem saves_told_rejects_boot_saved :
    ¬Session.SavesTold.of (Session.Machine.savesAtBoot Session.impl) := by sorry

theorem saves_shown : Session.SavesShown.of Session.impl := by sorry

@[kills saves_shown]
theorem saves_shown_rejects_unshown :
    ¬Session.SavesShown.of (Session.Machine.savesUnshown Session.impl) := by sorry

@[kills saves_shown]
theorem saves_shown_rejects_unshown_at_attach :
    ¬Session.SavesShown.of (Session.Machine.savesUnshownAtAttach Session.impl) := by sorry

@[kills saves_shown]
theorem saves_shown_rejects_each_tick :
    ¬Session.SavesShown.of (Session.Machine.savesShownEachTick Session.impl) := by sorry

@[kills saves_shown]
theorem saves_shown_rejects_to_all :
    ¬Session.SavesShown.of (Session.Machine.savesShownToAll Session.impl) := by sorry

@[kills saves_shown]
theorem saves_shown_rejects_stale :
    ¬Session.SavesShown.of (Session.Machine.savesShownStale Session.impl) := by sorry

@[kills saves_shown]
theorem saves_shown_rejects_after_end :
    ¬Session.SavesShown.of (Session.Machine.savesShownAfterEnd Session.impl) := by sorry

theorem last_write_decides : Session.Disk.LastWriteDecides Session.process := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_ahead :
    ¬Session.Disk.LastWriteDecides (Process.goesAhead Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_slow_refused :
    ¬Session.Disk.LastWriteDecides (Process.refusesSlow Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_failure_ignored :
    ¬Session.Disk.LastWriteDecides (Process.ignoresFailures Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_held_for_good :
    ¬Session.Disk.LastWriteDecides (Process.holdsForGood Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_before_final :
    ¬Session.Disk.LastWriteDecides (Process.releasesBeforeFinal Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_release_after_log :
    ¬Session.Disk.LastWriteDecides (Process.releasesAfterLog Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_exit_undrained :
    ¬Session.Disk.LastWriteDecides (Process.exitsUndrained Session.process) := by sorry

@[kills last_write_decides]
theorem last_write_decides_rejects_exit_over_saves :
    ¬Session.Disk.LastWriteDecides (Process.exitsOverSaves Session.process) := by sorry

theorem refused_leaves_nothing : Session.Disk.RefusedLeavesNothing Session.process := by sorry

@[kills refused_leaves_nothing]
theorem refused_leaves_nothing_rejects_kept :
    ¬Session.Disk.RefusedLeavesNothing (Process.keepsRefused Session.process) := by sorry

@[kills refused_leaves_nothing]
theorem refused_leaves_nothing_rejects_always :
    ¬Session.Disk.RefusedLeavesNothing (Process.undoesAlways Session.process) := by sorry

theorem flushes_follow : Session.Disk.FlushesFollow Session.process := by sorry

@[kills flushes_follow]
theorem flushes_follow_rejects_begin :
    ¬Session.Disk.FlushesFollow (Process.flushesToBegin Session.process) := by sorry

@[kills flushes_follow]
theorem flushes_follow_rejects_unflushed :
    ¬Session.Disk.FlushesFollow (Process.releasesUnflushed Session.process) := by sorry

theorem failures_survived : Session.Failures.Survived Session.process := by sorry

@[kills failures_survived]
theorem failures_survived_rejects_spins :
    ¬Session.Failures.Survived (Process.spinsOnFailure Session.process) := by sorry

@[kills failures_survived]
theorem failures_survived_rejects_gives_up :
    ¬Session.Failures.Survived (Process.givesUpOnFailure Session.process) := by sorry

@[kills failures_survived]
theorem failures_survived_rejects_floods_log :
    ¬Session.Failures.Survived (Process.floodsLog Session.process) := by sorry

theorem loop_off_disk : Session.Loop.OffDisk Session.process := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_saves :
    ¬Session.Loop.OffDisk (Process.savesOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_records :
    ¬Session.Loop.OffDisk (Process.recordsOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_finals :
    ¬Session.Loop.OffDisk (Process.finalsOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_logs :
    ¬Session.Loop.OffDisk (Process.logsOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_refreshes :
    ¬Session.Loop.OffDisk (Process.refreshesOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_names :
    ¬Session.Loop.OffDisk (Process.namesOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_looks :
    ¬Session.Loop.OffDisk (Process.looksOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_probes :
    ¬Session.Loop.OffDisk (Process.probesOnLoop Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_no_writers :
    ¬Session.Loop.OffDisk (Process.startsNoWriters Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_looks_behind_saves :
    ¬Session.Loop.OffDisk (Process.looksBehindSaves Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_looks_behind_log :
    ¬Session.Loop.OffDisk (Process.looksBehindLog Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_waits_on_log :
    ¬Session.Loop.OffDisk (Process.waitsOnLog Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_waits_on_disk :
    ¬Session.Loop.OffDisk (Process.waitsOnDisk Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_waits_on_probe :
    ¬Session.Loop.OffDisk (Process.waitsOnProbe Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_looks_long :
    ¬Session.Loop.OffDisk (Process.looksLong Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_restarts_at_once :
    ¬Session.Loop.OffDisk (Process.restartsAtOnce Session.process) := by sorry

@[kills loop_off_disk]
theorem loop_off_disk_rejects_restarts_uncapped :
    ¬Session.Loop.OffDisk (Process.restartsUncapped Session.process) := by sorry

theorem log_lines_told : Session.Loop.LinesTold Session.process := by sorry

@[kills log_lines_told]
theorem log_lines_told_rejects_hoarding :
    ¬Session.Loop.LinesTold (Process.hoardsLines Session.process) := by sorry

@[kills log_lines_told]
theorem log_lines_told_rejects_silent :
    ¬Session.Loop.LinesTold (Process.dropsSilently Session.process) := by sorry

@[kills log_lines_told]
theorem log_lines_told_rejects_miscount :
    ¬Session.Loop.LinesTold (Process.miscountsDrops Session.process) := by sorry

@[kills log_lines_told]
theorem log_lines_told_rejects_room :
    ¬Session.Loop.LinesTold (Process.dropsWithRoom Session.process) := by sorry

@[kills log_lines_told]
theorem log_lines_told_rejects_eviction :
    ¬Session.Loop.LinesTold (Process.evictsQueued Session.process) := by sorry

@[kills log_lines_told]
theorem log_lines_told_rejects_zero_note :
    ¬Session.Loop.LinesTold (Process.notesNone Session.process) := by sorry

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
theorem status_declared_rejects_legend_reordered :
    ¬App.StatusDeclared (Display.Statuses.legendReordered Display.status) Display.listing := by
  sorry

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

@[kills status_declared]
theorem status_declared_rejects_recorded_unread :
    ¬App.StatusDeclared Display.status (Display.Listings.recordedUnread Display.listing) := by sorry

theorem views_stable :
    App.ViewsStable.on Terminal.ops Selector.impl Session.impl Display.listing := by sorry

@[kills views_stable]
theorem views_stable_rejects_resort :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.resorting Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_top :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.toTop Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_full :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.repaintsAll Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_polling :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.polling Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_unheld :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.unheld Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_window :
    ¬App.ViewsStable.on Terminal.ops Selector.impl (Session.Machine.windowed Session.impl)
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_first :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.summaryFirst Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.everySample Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_self :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.withSelf Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_before_attach :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.beforeAttach Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_arrival :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.arrival Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_activity :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.byActivity Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_done_above :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.doneAboveLive Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_ended_above_saved :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.endedAboveSaved Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_none :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.unordered Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_lexicographic :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.lexicographic Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_relist_clears :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.relistClears Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_stale_descriptions :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.staleDescriptions Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_listed_order :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.listedOrder Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_enter_clears :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.enterClears Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_focus_always :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.focusAlways Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_self_update :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.selfUpdate Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_forgets_frame :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.forgetsFrame Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_anew_twice :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.anewTwice Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_alerts_reversed :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.alertsReversed Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_drops_unknown :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.dropsUnknown Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_reflexive :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.reflexiveBefore Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_length_first :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.lengthFirst Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_relist_top :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.relistsTop Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_silent_notice :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.silentNotice Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_bidi_notice :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.bidiNotice Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_titleless :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.titleless Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_bidi_title :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.bidiTitle Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_splits_notices :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.splitsNotices Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_splits_titles :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.splitsTitles Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_relists_read_only :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.relistsReadOnly Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_undescribed :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.undescribed Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_enters_read_only :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.entersReadOnly Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_suffixed :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.suffixed Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_framed_twice :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.framedTwice Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_padded_rows :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.paddedRows Selector.impl) Session.impl
        Display.listing := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_saves_untitled :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.savesUntitled Display.listing) := by
  sorry

@[kills views_stable]
theorem views_stable_rejects_saves_flagged :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.savesFlagged Display.listing) := by
  sorry

theorem chooser_shows :
    Selector.Picker.Shows.on Terminal.ops Selector.impl Display.status Display.listing Fuzzy.align
      Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_blank :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.blank Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_hidden_query :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.hidesQuery Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_bidi_shown :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.bidiShown Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_fixed_cursor :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.fixedCursor Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_always_colors :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.alwaysColors Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_never_colors :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.neverColors Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_faintless :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.faintless Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_unreversed :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unreversed Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_ununderlined :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.ununderlined Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_underlines_all :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.underlinesAll Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_shaped :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.shaped Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_titled :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.titled Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_unpasted :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unpasted Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_cursor_shown :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.cursorShown Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_rows_unpasted :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsUnpasted Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_notified :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.notified Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_unblinked :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unblinked Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_synced :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.synced Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_belled :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.belled Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_saved :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.saved Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_rows_notified :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsNotified Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_underline_coloured :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.underlineColoured Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_rows_marked :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsMarked Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_rows_overridden :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsOverridden Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_marks_overflowed :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.marksOverflowed Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_charsets_kept :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.charsetsKept Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_region_kept :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.regionKept Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_padded_paints :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.paddedPaints Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_unsized :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unsized Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_leaves_alt :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.leavesAlt Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_cup_short :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.cupShort Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_tall_update :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.tallUpdate Selector.impl)
        Display.status Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_names_only :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.namesOnly Selector.impl) Display.status
        Display.listing Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

@[kills chooser_shows]
theorem chooser_shows_rejects_summed :
    ¬Selector.Picker.Shows.on Terminal.ops
        (Selector.Machine.summed Display.listing.cells Selector.impl) Display.status Display.listing
        Fuzzy.align Terminal.Render.rowAnsi := by
  sorry

theorem listing_exact :
    App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
      Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_reply :
    ¬App.ListingExact (Display.Listings.asReplied Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_every_field :
    ¬App.ListingExact (Display.Listings.everyField Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_described :
    ¬App.ListingExact (Display.Listings.described Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_overflow :
    ¬App.ListingExact
        (Display.Listings.overflowing Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar App.Serve.json Selector.impl Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_join :
    ¬App.ListingExact (Display.Listings.joined Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_all :
    ¬App.ListingExact (Display.Listings.oneCell Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_tsv :
    ¬App.ListingExact (Display.Listings.tsv Display.listing) Display.status Terminal.Render.textChar
        App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_own :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        (Selector.Machine.ownList Selector.impl) Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_memory :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.recordsNothing Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_single :
    ¬App.ListingExact Display.listing (Display.Statuses.single Display.status)
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_raw :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar
        (App.Serve.Json.raw App.Serve.json) Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unstatused :
    ¬App.ListingExact (Display.Listings.unstatused Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_undescribed :
    ¬App.ListingExact (Display.Listings.undescribed Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_repeated_program :
    ¬App.ListingExact (Display.Listings.repeatsProgram Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_cut_whole :
    ¬App.ListingExact (Display.Listings.cutWhole Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_cut_name :
    ¬App.ListingExact (Display.Listings.cutName Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_socket :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsSocket Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_checkpoint :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsCheckpoint Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_entry :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsEntry Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_drops_notify :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsNotify Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_lists_all :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.listsAll Import.impl) := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_overflow_joined :
    ¬App.ListingExact (Display.Listings.overflowJoined Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_name_only :
    ¬App.ListingExact (Display.Listings.nameOnly Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unknown_live :
    ¬App.ListingExact (Display.Listings.unknownLive Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_peer_unknown :
    ¬App.ListingExact (Display.Listings.peerUnknown Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_silent :
    ¬App.ListingExact (Display.Listings.silent Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_silent_in_color :
    ¬App.ListingExact (Display.Listings.silentInColor Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_plain_in_color :
    ¬App.ListingExact (Display.Listings.plainInColor Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_faintless :
    ¬App.ListingExact (Display.Listings.faintless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_programless :
    ¬App.ListingExact (Display.Listings.programless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_ending_untold :
    ¬App.ListingExact (Display.Listings.endingUntold Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_saved_running :
    ¬App.ListingExact (Display.Listings.savedRunning Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_width_bare :
    ¬App.ListingExact
        (Display.Listings.widthBare Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar App.Serve.json Selector.impl Target.impl
        Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_blank_cells :
    ¬App.ListingExact (Display.Listings.blankCells Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unnoticed :
    ¬App.ListingExact (Display.Listings.unnoticed Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unreached :
    ¬App.ListingExact (Display.Listings.unreached Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_foregroundless :
    ¬App.ListingExact (Display.Listings.foregroundless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_dirless :
    ¬App.ListingExact (Display.Listings.dirless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_ageless :
    ¬App.ListingExact (Display.Listings.ageless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_unwatched :
    ¬App.ListingExact (Display.Listings.unwatched Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_extra_cell :
    ¬App.ListingExact (Display.Listings.extraCell Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_blank_after :
    ¬App.ListingExact (Display.Listings.blankAfter Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_padded :
    ¬App.ListingExact (Display.Listings.padded Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_summed :
    ¬App.ListingExact (Display.Listings.summed Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

@[kills listing_exact]
theorem listing_exact_rejects_parted :
    ¬App.ListingExact (Display.Listings.parted Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  sorry

theorem named_as_listed :
    App.NamedAsListed App.client Display.listing Display.status Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_bare_ending :
    ¬App.NamedAsListed (App.Client.bareEndings App.client Session.impl.outcomeFields)
        Display.listing Display.status Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_unlisted_ending :
    ¬App.NamedAsListed (App.Client.unlistedEndings App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_unseen_ending :
    ¬App.NamedAsListed
        (App.Client.unseenEndings App.client Display.listing Display.status
          Session.impl.outcomeFields)
        Display.listing Display.status Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_discarded :
    ¬App.NamedAsListed (App.Client.listsDiscarded App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_dismissed :
    ¬App.NamedAsListed (App.Client.listsDismissed App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_held_missing :
    ¬App.NamedAsListed (App.Client.heldMissing App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  sorry

@[kills named_as_listed]
theorem named_as_listed_rejects_edited :
    ¬App.NamedAsListed (App.Client.editsListed App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  sorry

theorem saved_listed : App.SavedListed.of Session.store Session.impl := by sorry

@[kills saved_listed]
theorem saved_listed_rejects_told_running :
    ¬App.SavedListed.of (Checkpoint.Store.tellsRunning Session.store) Session.impl := by sorry

@[kills saved_listed]
theorem saved_listed_rejects_told_kept :
    ¬App.SavedListed.of (Checkpoint.Store.tellsKept Session.store) Session.impl := by sorry

@[kills saved_listed]
theorem saved_listed_rejects_untold_keep :
    ¬App.SavedListed.of Session.store (Machine.omits "kept" Session.impl) := by sorry

@[kills saved_listed]
theorem saved_listed_rejects_interrupted :
    ¬App.SavedListed.of (Checkpoint.Store.listsInterruptedEnded Session.store) Session.impl := by
  sorry

@[kills saved_listed]
theorem saved_listed_rejects_bare :
    ¬App.SavedListed.of (Checkpoint.Store.listsBare Session.store) Session.impl := by sorry

@[kills saved_listed]
theorem saved_listed_rejects_failed :
    ¬App.SavedListed.of (Checkpoint.Store.listsFailedAsMissing Session.store) Session.impl := by
  sorry

@[kills saved_listed]
theorem saved_listed_rejects_undated :
    ¬App.SavedListed.of (Checkpoint.Store.listsUndated Session.store) Session.impl := by sorry

@[kills saved_listed]
theorem saved_listed_rejects_ended_dated :
    ¬App.SavedListed.of (Checkpoint.Store.listsEndedDated Session.store) Session.impl := by sorry

theorem kept_alike : App.KeptAlike App.client Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_saved_outlives_save :
    ¬App.KeptAlike (App.Client.savedOutlivesSave App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_unseen_as_save :
    ¬App.KeptAlike (App.Client.unseenAsSave App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_final_unread :
    ¬App.KeptAlike (App.Client.finalUnread App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_save_record_kept :
    ¬App.KeptAlike (App.Client.keepsSaveRecord App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_unseen_dismissed :
    ¬App.KeptAlike (App.Client.dismissesUnseen App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_screen_dismissed :
    ¬App.KeptAlike (App.Client.dismissesScreen App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_ending_kept :
    ¬App.KeptAlike (App.Client.keepsEnding App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_pane_kept :
    ¬App.KeptAlike (App.Client.keepsPane App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_nothing_dismissed :
    ¬App.KeptAlike (App.Client.dismissesNothing App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_resumes_fresh :
    ¬App.KeptAlike App.client (Process.resumesFresh Session.process) := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_checkpoint_only :
    ¬App.KeptAlike (App.Client.checkpointOnly App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_waits_on_dismissed :
    ¬App.KeptAlike (App.Client.waitsOnDismissed App.client) Session.process := by sorry

@[kills kept_alike]
theorem kept_alike_rejects_lists_dismissed :
    ¬App.KeptAlike (App.Client.listsDismissed App.client) Session.process := by sorry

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
theorem chooser_explicit_rejects_cursor_count :
    ¬Selector.Picker.Explicit (Selector.Machine.cursorCount Selector.impl) Display.listing := by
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

@[kills chooser_explicit]
theorem chooser_explicit_rejects_zero_region :
    ¬Selector.Picker.Explicit (Selector.Machine.zeroRegion Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_without_unlink :
    ¬Selector.Picker.Explicit (Selector.Machine.takesWithout .link Selector.impl)
        Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_without_margins :
    ¬Selector.Picker.Explicit (Selector.Machine.takesWithout .margins Selector.impl)
        Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_unbound :
    ¬Selector.Picker.Explicit (Selector.Machine.unbound Selector.impl) Display.listing := by sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_ctrl_c_accepts :
    ¬Selector.Picker.Explicit (Selector.Machine.ctrlCAccepts Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_ctrl_d_cancels :
    ¬Selector.Picker.Explicit (Selector.Machine.ctrlDCancels Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_fails_partial :
    ¬Selector.Picker.Explicit (Selector.Machine.failsPartial Selector.impl) Display.listing := by
  sorry

@[kills chooser_explicit]
theorem chooser_explicit_rejects_takes_any :
    ¬Selector.Picker.Explicit (Selector.Machine.takesAny Selector.impl) Display.listing := by sorry

theorem chooser_keys : Terminal.Keys.Quiets Selector.impl.enterAnsi := by sorry

@[kills chooser_keys]
theorem chooser_keys_rejects_modify_kept :
    ¬Terminal.Keys.Quiets (Selector.Machine.modifyKept Selector.impl).enterAnsi := by sorry

@[kills chooser_keys]
theorem chooser_keys_rejects_taken_flags_kept :
    ¬Terminal.Keys.Quiets (Selector.Machine.takenFlagsKept Selector.impl).enterAnsi := by sorry

@[kills chooser_keys]
theorem chooser_keys_rejects_shown_flags_kept :
    ¬Terminal.Keys.Quiets (Selector.Machine.shownFlagsKept Selector.impl).enterAnsi := by sorry

end Linger
