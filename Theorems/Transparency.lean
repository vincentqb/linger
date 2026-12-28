module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.Session.WorldSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Fetch
import all Linger.Display.Proofs.Title
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Outbox
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Follow
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Program
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Outbox
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Vt.State

/-! # Part 1 of `Challenge.lean`, transparency: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem clients_see_screen :
    ClientsSeeScreen.of Session.impl Vt.Vt.getModes Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize
      Mediation.feed Mediation.finish Replay.start Render.screenText Render.history :=
  Session.clients_see_screen_holds Handoff.load
    (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.1) fun _ _ _ h => Handoff.load_unended h

theorem clients_see_screen_rejects_blank :
    ¬ClientsSeeScreen.of (Session.Machine.without Effect.replays Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Render.screenText
        Render.history := Session.clients_see_screen_rejects_blank_holds Handoff.load

theorem clients_see_screen_rejects_drop :
    ¬ClientsSeeScreen.of (Session.Machine.without Effect.rendered Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Render.screenText
        Render.history := Session.clients_see_screen_rejects_drop_holds Handoff.load

theorem clients_see_screen_rejects_told :
    ¬ClientsSeeScreen.of (Session.Machine.tellsAlways Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_told_holds Handoff.load

theorem clients_see_screen_rejects_writes_first :
    ¬ClientsSeeScreen.of (Session.Machine.writesFirst Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_writes_first_holds Handoff.load

theorem clients_see_screen_rejects_broadcast :
    ¬ClientsSeeScreen.of (Session.Machine.broadcastsReplies Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start
        Render.screenText
        Render.history := Session.clients_see_screen_rejects_broadcast_holds Handoff.load

theorem clients_see_screen_rejects_notice :
    ¬ClientsSeeScreen.of (Session.Machine.noticesDrops Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_notice_holds Handoff.load

theorem clients_see_screen_rejects_bare :
    ¬ClientsSeeScreen.of (Session.Machine.screenBare Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_bare_holds Handoff.load

theorem clients_see_screen_rejects_bare_history :
    ¬ClientsSeeScreen.of (Session.Machine.historyBare Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_bare_history_holds Handoff.load

theorem clients_see_screen_rejects_even :
    ¬ClientsSeeScreen.of (Session.Machine.cutsEvenly Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_even_holds Handoff.load

theorem clients_see_screen_rejects_ungated :
    ¬ClientsSeeScreen.of (Session.Machine.ungated Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_ungated_holds Handoff.load

theorem clients_see_screen_rejects_raw :
    ¬ClientsSeeScreen.of (Session.Machine.joinersRaw Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish Replay.start Render.screenText
        Render.history := Session.clients_see_screen_rejects_raw_holds Handoff.load

theorem clients_see_screen_rejects_redraw :
    ¬ClientsSeeScreen.of (Session.Machine.redrawsResizes Render.screenText Session.impl)
        Vt.Vt.getModes Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history :=
  Session.clients_see_screen_rejects_redraw_holds Handoff.load

theorem clients_see_screen_rejects_attached_capture :
    ¬ClientsSeeScreen.of (Session.Machine.capturesAttached Render.screenText Session.impl)
        Vt.Vt.getModes Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.resize Mediation.feed Mediation.finish
        Replay.start Render.screenText Render.history :=
  Session.clients_see_screen_rejects_attached_capture_holds Handoff.load

theorem clients_follow_size :
    ClientsFollowSize.of Session.impl Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes :=
  Session.clients_follow_size_holds Handoff.load

theorem clients_follow_size_rejects_unrestarted :
    ¬ClientsFollowSize.of (Session.Machine.without Effect.restarts Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes :=
  Session.clients_follow_size_rejects_unrestarted_holds

theorem clients_follow_size_rejects_unsized :
    ¬ClientsFollowSize.of (Session.Machine.without Effect.sizes Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := Session.clients_follow_size_rejects_unsized_holds

theorem clients_follow_size_rejects_every :
    ¬ClientsFollowSize.of (Session.Machine.restartsAttached Session.impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := Session.clients_follow_size_rejects_every_holds

theorem clients_follow_size_rejects_late :
    ¬ClientsFollowSize.of (Session.Machine.restartsLate Vt.Vt.pushes Vt.Vt.takes Session.impl)
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes :=
  Session.clients_follow_size_rejects_late_holds

theorem screen_is_output : ScreenIsOutput.of Session.impl Vt.Vt.feed Vt.Vt.resize Mediation.feed :=
  Session.screen_is_output_holds Handoff.load

theorem screen_is_output_rejects_muted :
    ¬ScreenIsOutput.of (Session.Machine.mutesScreen Session.impl) Vt.Vt.feed Vt.Vt.resize Mediation.feed :=
  Session.screen_is_output_rejects_muted_holds Handoff.load

theorem screen_is_output_rejects_fresh :
    ¬ScreenIsOutput.of (Session.Machine.bootsFresh Session.impl) Vt.Vt.feed Vt.Vt.resize Mediation.feed :=
  Session.screen_is_output_rejects_fresh_holds Handoff.load

theorem screen_is_output_rejects_escaped :
    ¬ScreenIsOutput.of (Session.Machine.bootsAfter [0x1B] Session.impl) Vt.Vt.feed Vt.Vt.resize
        Mediation.feed :=
  Session.screen_is_output_rejects_escaped_holds Handoff.load

theorem program_hears_exactly :
    HearsExactly.of Session.impl Vt.Vt.getModes Vt.Vt.colCount Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_holds Handoff.load
    (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.1) (fun _ _ _ h => Handoff.load_unended h)
    fun _ _ _ h => (Handoff.load_valid h).2.2.2.2

theorem program_hears_exactly_rejects_raw :
    ¬HearsExactly.of (Session.Machine.forwardsRaw Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_raw_holds Handoff.load

theorem program_hears_exactly_rejects_unanswered :
    ¬HearsExactly.of (Session.Machine.unanswering Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_unanswered_holds Handoff.load

theorem program_hears_exactly_rejects_recorded :
    ¬HearsExactly.of (Session.Machine.recordsAlways Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_recorded_holds Handoff.load

theorem program_hears_exactly_rejects_told :
    ¬HearsExactly.of (Session.Machine.tellsAlways Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_told_holds Handoff.load

theorem program_hears_exactly_rejects_unmoded :
    ¬HearsExactly.of (Session.Machine.keysUnmoded Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_unmoded_holds

theorem program_hears_exactly_rejects_unclamped :
    ¬HearsExactly.of (Session.Machine.keysUnclamped Vt.Vt.getModes Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_unclamped_holds

theorem program_hears_exactly_rejects_unheld :
    ¬HearsExactly.of (Session.Machine.piecesUnheld Vt.Vt.getModes Session.impl) Vt.Vt.getModes
        Vt.Vt.colCount Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_unheld_holds

theorem program_hears_exactly_rejects_writes_first :
    ¬HearsExactly.of (Session.Machine.writesFirst Session.impl) Vt.Vt.getModes Vt.Vt.colCount
        Vt.Vt.rowCount Mediation.feed :=
  Session.program_hears_exactly_rejects_writes_first_holds

theorem drops_counted : CountsDrops.of Session.impl := Session.drops_counted_holds Handoff.load

theorem drops_counted_rejects_blind :
    ¬CountsDrops.of (Session.Machine.dropBlind Session.impl) :=
  Session.drops_counted_rejects_blind_holds Handoff.load

theorem drops_counted_rejects_bare : ¬CountsDrops.of (Session.Machine.infoBare Session.impl) :=
  Session.drops_counted_rejects_bare_holds Handoff.load

theorem drops_counted_rejects_none : ¬CountsDrops.of (Session.Machine.infoNone Session.impl) :=
  Session.drops_counted_rejects_none_holds Handoff.load

theorem drops_counted_rejects_info_cut : ¬CountsDrops.of (Session.Machine.infoCut Session.impl) :=
  Session.drops_counted_rejects_cut_holds Handoff.load

theorem drops_counted_rejects_done_first :
    ¬CountsDrops.of (Session.Machine.infoDoneFirst Session.impl) :=
  Session.drops_counted_rejects_done_first_holds Handoff.load

theorem drops_counted_rejects_elsewhere :
    ¬CountsDrops.of (Session.Machine.infoElsewhere Session.impl) :=
  Session.drops_counted_rejects_elsewhere_holds Handoff.load

theorem queue_exact (reads : Pty.Mode → ByteArray → ByteArray) (delivers : Pty.Delivers reads) :
    Buf.QueueExact Session.queue reads := Buf.queue_exact_holds reads delivers

theorem queue_exact_rejects_prefix :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.keepsPrefix Session.queue) reads :=
  Buf.queue_exact_rejects_prefix_holds

theorem queue_exact_rejects_refusing :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.refusesAll Session.queue) reads :=
  Buf.queue_exact_rejects_refusing_holds

theorem queue_exact_rejects_uncounted :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.uncounted Session.queue) reads :=
  Buf.queue_exact_rejects_uncounted_holds

theorem queue_exact_rejects_admits_all :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → Buf.QueueExact (Buf.Queue.admitsAll Session.queue) reads :=
  Buf.queue_exact_rejects_admits_all_holds

theorem outbox_exact :
    Session.Outbox.Exact Session.outbox Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount
      Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_holds

theorem outbox_exact_rejects_cutting :
    ¬Session.Outbox.Exact (Session.Outbox.cutsPast Session.wire Session.outbox) Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_cutting_holds

theorem outbox_exact_rejects_dropping_notices :
    ¬Session.Outbox.Exact (Session.Outbox.dropsHeld Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_dropping_notices_holds

theorem outbox_exact_rejects_resuming :
    ¬Session.Outbox.Exact (Session.Outbox.resumes Session.wire Session.outbox) Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_resuming_holds

theorem outbox_exact_rejects_hoarding :
    ¬Session.Outbox.Exact (Session.Outbox.hoards Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_hoarding_holds

theorem outbox_exact_rejects_reading :
    ¬Session.Outbox.Exact (Session.Outbox.readsAll Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_reading_holds

theorem outbox_exact_rejects_uncounted :
    ¬Session.Outbox.Exact
        (Session.Outbox.uncounted Session.wire Vt.Vt.pushes Vt.Vt.takes Render.sbRows
          Session.outbox)
        Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_uncounted_holds

theorem outbox_exact_rejects_unsized :
    ¬Session.Outbox.Exact
        (Session.Outbox.unsized Session.wire Vt.Vt.colCount Vt.Vt.rowCount Session.outbox)
        Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_unsized_holds

theorem outbox_exact_rejects_unrestarting :
    ¬Session.Outbox.Exact (Session.Outbox.unrestarting Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_unrestarting_holds

theorem outbox_exact_rejects_asking_while_owing :
    ¬Session.Outbox.Exact (Session.Outbox.asksWhileOwing Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_asking_while_owing_holds

theorem outbox_exact_rejects_asking_only_committed :
    ¬Session.Outbox.Exact (Session.Outbox.asksOnlyCommitted Session.outbox) Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_asking_only_committed_holds

theorem outbox_exact_rejects_asking_only_fresh :
    ¬Session.Outbox.Exact (Session.Outbox.asksOnlyFresh Session.outbox) Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows :=
  Session.Outbox.outbox_exact_rejects_asking_only_fresh_holds

theorem framing_exact : Session.FramingExact Session.framer Session.wire :=
  Session.framing_exact_holds

theorem framing_exact_rejects_reordered :
    ¬Session.FramingExact (Session.Framing.reordered Session.framer) Session.wire :=
  Session.framing_exact_rejects_reordered_holds

theorem framing_exact_rejects_forgetful :
    ¬Session.FramingExact (Session.Framing.forgetful Session.framer) Session.wire :=
  Session.framing_exact_rejects_forgetful_holds

theorem framing_exact_rejects_batched :
    ¬Session.FramingExact (Session.Framing.batched Session.framer) Session.wire :=
  Session.framing_exact_rejects_batched_holds

theorem framing_exact_rejects_quiet :
    ¬Session.FramingExact (Session.Framing.quiet Session.framer) Session.wire :=
  Session.framing_exact_rejects_quiet_holds

theorem framing_exact_rejects_stalled :
    ¬Session.FramingExact (Session.Framing.stalled Session.framer) Session.wire :=
  Session.framing_exact_rejects_stalled_holds

theorem framing_exact_rejects_unread :
    ¬Session.FramingExact (Session.Framing.unread Session.framer) Session.wire :=
  Session.framing_exact_rejects_unread_holds

theorem framing_exact_rejects_greedy :
    ¬Session.FramingExact (Session.Framing.greedy Session.framer) Session.wire :=
  Session.framing_exact_rejects_greedy_holds

theorem framing_exact_rejects_hasty :
    ¬Session.FramingExact (Session.Framing.hasty Session.framer) Session.wire :=
  Session.framing_exact_rejects_hasty_holds

theorem framing_exact_rejects_deaf :
    ¬Session.FramingExact (Session.Framing.deaf Session.framer) Session.wire :=
  Session.framing_exact_rejects_deaf_holds

theorem framing_exact_rejects_hoarding :
    ¬Session.FramingExact (Session.Framing.hoarding Session.framer) Session.wire :=
  Session.framing_exact_rejects_hoarding_holds

end Linger
