module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreCode.Client
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec.Wrong
public import Linger.Display.CoreCode.Status
public import Linger.Session.CoreCode
public import Linger.Selector.CoreCode.Fetch
public import Linger.Selector.CoreSpec.Wrong
public import Linger.Selector.CoreCode.Picker
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.Session.CoreCode.Process
public import Linger.App.CoreSpec.Session
public import Linger.App.CoreSpec.Ops
public import Linger.Selector.CoreSpec.Ops
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Ops
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Keys
public import Leeway.Solution
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Client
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
import all Linger.App.Proofs.Views
import all Linger.App.Proofs.Status
import all Linger.App.Proofs.Named
import all Linger.App.Proofs.Kept
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Search
import all Linger.Selector.Proofs.Fetch
import all Linger.Display.Proofs.Title
import all Terminal.CoreCode.Cut
import all Terminal.Proofs.Cut
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Leaves
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Status
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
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
public import Linger.App.CoreCode.Json
public import Linger.Import.CoreCode.Resurrect
public import Linger.Import.CoreSpec.Wrong
public import Linger.Target.CoreCode.Remote
public import Terminal.CoreCode.Render
import all Linger.Selector.Proofs.Explicit
import Linger.Selector.Proofs.Shows
import Linger.Selector.Proofs.Confined
import Linger.Selector.Proofs.Draws
import all Linger.App.Proofs.Listing
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Keys
import all Linger.Selector.CoreCode.Picker
import all Input.CoreCode
import all Init.Data.List.SplitOn.Basic
import Std.Data.String.ToNat
import Theorems.Identity
import Theorems.Accounting

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem status_declared : App.StatusDeclared Display.status Display.listing :=
  App.status_declared_holds

theorem status_declared_rejects_idle :
    ¬App.StatusDeclared (Display.Statuses.allIdle Display.status) Display.listing := by
  intro h
  exact absurd ((h.1 { known := false } ⟨.none, .unknown⟩).mpr ⟨⟨rfl, rfl⟩, rfl⟩) (by decide)

theorem status_declared_rejects_lumped :
    ¬App.StatusDeclared (Display.Statuses.lumped Display.status) Display.listing := by
  intro h
  have := (App.StatusDeclared.attention_iff h { asks := true } .asked).mpr rfl
  revert this
  decide

theorem status_declared_rejects_single :
    ¬App.StatusDeclared (Display.Statuses.single Display.status) Display.listing := by
  intro h
  exact
    absurd
      (App.StatusDeclared.state_independent h { running := true } { running := true, asks := true }
        rfl rfl rfl rfl rfl)
      (by decide)

theorem status_declared_rejects_unknown_icon :
    ¬App.StatusDeclared (Display.Statuses.unknownIcon Display.status) Display.listing := by
  intro h
  cases (h.2.2.1 .unknown .idle).mp rfl

theorem status_declared_rejects_count :
    ¬App.StatusDeclared (Display.Statuses.counting Display.status) Display.listing := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.1 []) (by simp [Display.Statuses.counting])

theorem status_declared_rejects_unknown_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.unknownRows Display.listing) := by
  intro h
  exact
    absurd (h.2.2.2.2.2.2.2.2.2.2.1 0 default).1
      (by simp [Display.Listings.unknownRows, Status.Is, Status.Attention.Is])

theorem status_declared_rejects_idle_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.idleRows Display.listing) := by
  intro h
  exact absurd h.2.2.2.2.2.2.2.2.2.2.2 (by simp [Display.Listings.idleRows])

theorem status_declared_rejects_swapped_icons :
    ¬App.StatusDeclared (Display.Statuses.swappedIcons Display.status) Display.listing := by
  intro h
  exact absurd (h.2.2.2.1 .exitedOk '✓' (by decide)) (by decide)

theorem status_declared_rejects_swapped_words :
    ¬App.StatusDeclared (Display.Statuses.swappedWords Display.status) Display.listing := by
  intro h
  obtain ⟨marks, states, legend, -, -, one, -⟩ := (App.StatusDeclared.icon_glyphs h).2.2.2.2.2
  have mem :
    Status.legendLine ((Display.Statuses.swappedWords Display.status).icon .exitedOk)
        Status.State.exitedOk.meaning ∈
      states :=
    List.count_pos_iff.mp
      (by
        have := one .exitedOk; omega)
  have told :
    Status.legendLine ((Display.Statuses.swappedWords Display.status).icon .exitedOk)
        Status.State.exitedOk.meaning ∈
      (Display.Statuses.swappedWords Display.status).legend := by
    rw [legend]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem))
  exact absurd told (by decide)

theorem status_declared_rejects_legend_reordered :
    ¬App.StatusDeclared (Display.Statuses.legendReordered Display.status) Display.listing := by
  intro h
  exact absurd h.2.2.2.2.2.2.2.2.1 (by decide)

theorem status_declared_rejects_one_mark :
    ¬App.StatusDeclared (Display.Statuses.oneMark Display.status) Display.listing := by
  intro h
  exact absurd ((h.2.1 .asked .unread).mp rfl) (by decide)

theorem status_declared_rejects_blank_idle :
    ¬App.StatusDeclared (Display.Statuses.blankIdle Display.status) Display.listing := by
  intro h
  exact h.2.2.2.2.1 .none .idle rfl

theorem status_declared_rejects_dash :
    ¬App.StatusDeclared (Display.Statuses.dashNone Display.status) Display.listing := by
  intro h
  exact absurd h.2.2.2.2.2.1 (by decide)

theorem status_declared_rejects_paused_unknown :
    ¬App.StatusDeclared (Display.Statuses.pausedUnknown Display.status) Display.listing := by
  intro h
  exact absurd (h.2.2.2.2.2.2.1 .paused) (by decide)

theorem status_declared_rejects_unread_none :
    ¬App.StatusDeclared (Display.Statuses.unreadNone Display.status) Display.listing := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.1 .unread) (by decide)

theorem status_declared_rejects_ended_ok :
    ¬App.StatusDeclared Display.status (Display.Listings.endedOk Display.listing) := by
  intro h
  have failed := (h.2.2.2.2.2.2.2.2.2.2.1 1 default).1.2
  simp [Display.Listings.endedOk, Display.listing, Listing.rowStatus, Status.classify,
    Status.stateOf, Status.State.Is] at failed

theorem status_declared_rejects_peer_live :
    ¬App.StatusDeclared Display.status (Display.Listings.peerLive Display.listing) := by
  intro h
  obtain ⟨o, -, down, is⟩ := (h.2.2.2.2.2.2.2.2.2.2.1 0 ⟨.none, .idle⟩).2.2.1
  simp [Display.Listings.peerLive, Display.listing, Listing.rowStatus, Display.status,
    Status.attentionName, Status.name, Status.ofName, Status.ofAttentionName, Status.Is,
    Status.State.Is, Status.Attention.Is] at is
  simp_all

theorem status_declared_rejects_remote_saved :
    ¬App.StatusDeclared Display.status (Display.Listings.remoteSaved Display.listing) := by
  intro h
  exact absurd ((h.2.2.2.2.2.2.2.2.2.2.1 0 ⟨.none, .exitedOk⟩).2.2.2 (Or.inl rfl)) (by decide)

theorem status_declared_rejects_recorded_unread :
    ¬App.StatusDeclared Display.status (Display.Listings.recordedUnread Display.listing) := by
  intro h
  have unread := (h.2.2.2.2.2.2.2.2.2.2.1 0 default).2.1.1
  simp [Display.Listings.recordedUnread, Display.listing, Listing.rowStatus, Status.classify,
    Status.attentionOf, Status.Attention.Is] at unread

theorem views_stable : App.ViewsStable.on Terminal.ops Selector.impl Session.impl Display.listing :=
  App.views_stable_holds

private theorem views_stable_rejects_resort_parts :
    ¬App.ViewsStable (Selector.Machine.resorting Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have kept := (h.1 false [.relist false ["a", "b"] []] _ rfl false ["b", "a"] []).1
  exact absurd kept (by decide)

theorem views_stable_rejects_resort :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.resorting Selector.impl) Session.impl
        Display.listing := views_stable_rejects_resort_parts

private theorem views_stable_rejects_top_parts :
    ¬App.ViewsStable (Selector.Machine.toTop Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have chosen := (h.2.1 false [] _ rfl [] (some "b") ["a", "b"] []).2.2.2.2.1 "b" rfl rfl (by simp)
  exact absurd chosen (by decide)

theorem views_stable_rejects_top :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.toTop Selector.impl) Session.impl
        Display.listing := views_stable_rejects_top_parts

private theorem views_stable_rejects_full_parts :
    ¬App.ViewsStable (Selector.Machine.repaintsAll Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 1 1
  have bound :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) false
        .attributes false false .attributes false none none (Vt.Vt.init 1 1)
        ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).2.2.1
  have zero : ∀ n, (List.replicate n (0 : Nat)).sum = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]
  simp only [Selector.Machine.repaintsAll, ↓reduceIte, List.map_const', zero, List.length_append,
    List.length_cons, List.length_nil] at bound
  omega

theorem views_stable_rejects_full :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.repaintsAll Selector.impl) Session.impl
        Display.listing := views_stable_rejects_full_parts

private theorem views_stable_rejects_polling_parts :
    ¬App.ViewsStable (Selector.Machine.polling Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have second := (h.2.2.2.1 [.list]).mp rfl
  simp at second

theorem views_stable_rejects_polling :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.polling Selector.impl) Session.impl
        Display.listing := views_stable_rejects_polling_parts

private theorem views_stable_rejects_unheld_parts :
    ¬App.ViewsStable (Selector.Machine.unheld Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have shown :=
    congrArg Selector.Picker.Snapshot.records
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        { candidates := ["s"], records := [[("name", "s"), ("status", "idle")]] }
        { candidates := ["s"], records := [[("name", "s"), ("state", "live")]] } fun _ => default)
  exact absurd shown (by decide)

theorem views_stable_rejects_unheld :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.unheld Selector.impl) Session.impl
        Display.listing := views_stable_rejects_unheld_parts

private theorem views_stable_rejects_window_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step
        (Seen.windowed Session.infoFields State.seen) Display.listing := by
  intro h
  have := congrArg Seen.running (h.2.2.2.2.1 Session.wroteUnticked [0])
  simp only [List.map_cons, List.map_nil, Session.trace] at this
  rw [Session.windowed_ticked, Session.windowed_unticked] at this
  cases this

theorem views_stable_rejects_window :
    ¬App.ViewsStable.on Terminal.ops Selector.impl (Session.Machine.windowed Session.impl)
        Display.listing := views_stable_rejects_window_parts

private theorem views_stable_rejects_first_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.summaryFirst Display.listing) := by
  intro h
  exact absurd (h.2.2.2.2.2.1 "" "" "x" 0) (by decide)

theorem views_stable_rejects_first :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.summaryFirst Display.listing) := views_stable_rejects_first_parts

private theorem views_stable_rejects_every_sample_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.everySample Display.listing) := by
  intro h
  have told :=
    ((h.2.2.2.2.2.2.1 0 [("b", 1)] [("b", some 1)] "a" "b").1).mp
      (by simp [Display.Listings.everySample, Alert.everySample])
  obtain ⟨_, start, current, _, newer⟩ := told
  simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq, true_and] at current
  have := newer 1 (by simp)
  omega

theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.everySample Display.listing) := views_stable_rejects_every_sample_parts

private theorem views_stable_rejects_self_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.withSelf Display.listing) := by
  intro h
  have :=
    ((h.2.2.2.2.2.2.1 0 [] [("a", some 1)] "a" "a").1).mp
      (by simp [Display.Listings.withSelf, Alert.withSelf])
  exact this.1 rfl

theorem views_stable_rejects_self :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.withSelf Display.listing) := views_stable_rejects_self_parts

private theorem views_stable_rejects_before_attach_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.beforeAttach Display.listing) := by
  intro h
  have told :=
    ((h.2.2.2.2.2.2.1 1 [] [("b", some 0)] "a" "b").1).mp
      (by simp [Display.Listings.beforeAttach, Alert.beforeAttach])
  obtain ⟨_, start, current, after, _⟩ := told
  simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq, true_and] at current
  omega

theorem views_stable_rejects_before_attach :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.beforeAttach Display.listing) := views_stable_rejects_before_attach_parts

private theorem views_stable_rejects_arrival_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.arrival Display.listing) := by
  intro h
  obtain ⟨-, first, rest, split, front, back⟩ :=
    h.2.2.2.2.2.2.2.1 id
      [({ attention := .none, state := .idle } : Status.Status), ⟨.unread, .idle⟩]
  match first, split with
  | [],
    split =>
    have whole : rest = [⟨.none, .idle⟩, ⟨.unread, .idle⟩] := by
      simpa [Display.Listings.arrival, View.arrival] using split.symm
    exact absurd (back ⟨.unread, .idle⟩ (by simp [whole])) (by decide)
  | a :: _, split =>
    have head : a = ⟨.none, .idle⟩ := (List.cons.inj split).1.symm
    exact absurd (front a (by simp)) (by simp [head])

theorem views_stable_rejects_arrival :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.arrival Display.listing) := views_stable_rejects_arrival_parts

private theorem views_stable_rejects_activity_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.byActivity Display.listing) := by
  intro h
  have kept :=
    h.2.2.2.2.2.2.2.2.1 (α := Bool) (fun b => ⟨.none, if b then .working else .idle⟩)
      (fun b => ⟨.none, if b then .idle else .working⟩) [false, true] fun x _ => by cases x <;> simp
  exact absurd kept (by decide)

theorem views_stable_rejects_activity :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.byActivity Display.listing) := views_stable_rejects_activity_parts

private theorem views_stable_rejects_done_above_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.doneAboveLive Display.listing) := by
  intro h
  exact
    h.2.2.2.2.2.2.2.2.2.1
      (fun b : Bool => (⟨.none, if b then .exitedOk else .working⟩ : Status.Status)) [true, false]
      [true] [false] (by decide) true (by simp) (by simp) false (by simp) rfl (by simp)

theorem views_stable_rejects_done_above :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.doneAboveLive Display.listing) := views_stable_rejects_done_above_parts

private theorem views_stable_rejects_ended_above_saved_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.endedAboveSaved Display.listing) := by
  intro h
  have :=
    (h.2.2.2.2.2.2.2.2.2.2.1 (α := Status.Status) id (fun _ _ => True)
        [⟨.none, .resumable⟩, ⟨.none, .exitedOk⟩] (by simp)).2
  revert this
  decide

theorem views_stable_rejects_ended_above_saved :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.endedAboveSaved Display.listing) :=
  views_stable_rejects_ended_above_saved_parts

private theorem views_stable_rejects_none_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.unordered Display.listing) := by
  intro h
  exact
    absurd ((h.2.2.2.2.2.2.2.2.2.2.2.1 "a" "b" "a").2.2 (by decide))
      (by simp [Display.Listings.unordered])

theorem views_stable_rejects_none :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.unordered Display.listing) := views_stable_rejects_none_parts

private theorem views_stable_rejects_lexicographic_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.lexicographic Display.listing) := by
  intro h
  have wrong := h.2.2.2.2.2.2.2.2.2.2.2.2.1 "p" "" 2 10 (by decide) (by decide) (by decide)
  exact
    absurd wrong
      (by
        simp only [Display.Listings.lexicographic, decide_eq_true_eq, ← String.toList_lt_toList_iff]
        decide)

theorem views_stable_rejects_lexicographic :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.lexicographic Display.listing) := views_stable_rejects_lexicographic_parts

private theorem views_stable_rejects_relist_clears_parts :
    ¬App.ViewsStable (Selector.Machine.relistClears Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have typed :
    Selector.Picker.visit Selector.Picker.step Selector.Picker.enter
        (Selector.Machine.relistClears Selector.impl).relist (Selector.Picker.opening false)
        [.key (.text 'a')] =
      .stay
        { Selector.Picker.opening false with
          query := "".push 'a', cursor := 0 } := by
    simp [Selector.Picker.visit, Selector.Picker.step, printable, Selector.Picker.opening,
      Selector.Picker.maxQueryLength]
  have kept := (h.1 false [.key (.text 'a')] _ typed false [] []).2.1
  exact absurd kept (by decide)

theorem views_stable_rejects_relist_clears :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.relistClears Selector.impl) Session.impl
        Display.listing := views_stable_rejects_relist_clears_parts

private theorem views_stable_rejects_stale_descriptions_parts :
    ¬App.ViewsStable (Selector.Machine.staleDescriptions Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have taken := (h.1 false [] _ rfl false ["a"] [("a", "x")]).2.2.1
  exact absurd taken (by decide)

theorem views_stable_rejects_stale_descriptions :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.staleDescriptions Selector.impl) Session.impl
        Display.listing := views_stable_rejects_stale_descriptions_parts

private theorem views_stable_rejects_listed_order_parts :
    ¬App.ViewsStable (Selector.Machine.listedOrder Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have kept := (h.2.1 false [] _ rfl ["b", "a"] none ["a", "b"] []).1
  exact absurd kept (by decide)

theorem views_stable_rejects_listed_order :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.listedOrder Selector.impl) Session.impl
        Display.listing := views_stable_rejects_listed_order_parts

private theorem views_stable_rejects_enter_clears_parts :
    ¬App.ViewsStable (Selector.Machine.enterClears Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have typed :
    Selector.Picker.visit Selector.Picker.step (Selector.Machine.enterClears Selector.impl).enter
        Selector.Picker.relist (Selector.Picker.opening false) [.key (.text 'a')] =
      .stay
        { Selector.Picker.opening false with
          query := "".push 'a', cursor := 0 } := by
    simp [Selector.Picker.visit, Selector.Picker.step, printable, Selector.Picker.opening,
      Selector.Picker.maxQueryLength]
  have kept := (h.2.1 false [.key (.text 'a')] _ typed [] none [] []).2.1
  exact absurd kept (by decide)

theorem views_stable_rejects_enter_clears :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.enterClears Selector.impl) Session.impl
        Display.listing := views_stable_rejects_enter_clears_parts

private theorem views_stable_rejects_focus_always_parts :
    ¬App.ViewsStable (Selector.Machine.focusAlways Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have typed :
    Selector.Picker.visit Selector.Picker.step (Selector.Machine.focusAlways Selector.impl).enter
        Selector.Picker.relist (Selector.Picker.opening false) [.key (.text 'a')] =
      .stay
        { Selector.Picker.opening false with
          query := "".push 'a', cursor := 0 } := by
    simp [Selector.Picker.visit, Selector.Picker.step, printable, Selector.Picker.opening,
      Selector.Picker.maxQueryLength]
  have top :=
    (h.2.1 false [.key (.text 'a')] _ typed [] (some "b") ["a", "b"] []).2.2.2.2.2
      (fun _ _ empty => absurd empty (by decide))
  exact absurd top (by decide)

theorem views_stable_rejects_focus_always :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.focusAlways Selector.impl) Session.impl
        Display.listing := views_stable_rejects_focus_always_parts

private theorem opening_created_lines :
    Selector.Picker.lines Display.status Display.listing Selector.impl.row (Leeway.search · ·)
        (Selector.Picker.opening true) {} (fun _ => default) true .attributes false none
        (Vt.Vt.init 2 1).rowCount =
      ["  ▸ + Create main".toList.map fun c => (c, [7])] := by
  cbv

private theorem views_stable_rejects_self_update_parts :
    ¬App.ViewsStable (Selector.Machine.selfUpdate Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 2 1
  have brought :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) false
          .attributes false true .attributes false none none (Vt.Vt.init 2 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).1
      0 (by decide +kernel)
  have loading :
    Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) false .attributes false
        none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
      [27, 91, 48, 109, 27, 91, 72, 27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32] := by
    decide +kernel
  have loaded :
    Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) true .attributes false
        none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
      [27, 91, 48, 109, 27, 91, 72, 27, 91, 48, 59, 55, 109, 32, 27, 91, 48, 109, 32] := by
    rw [Selector.Picker.frames_holds, opening_created_lines]
    decide +kernel
  have same :
    ∀ (y : Nat) (rows : List (List UInt8)), Selector.Picker.updateFrom y rows rows = [] := by
    intro y rows
    induction rows generalizing y with
    | nil => rfl
    | cons row rest ih => simp [Selector.Picker.updateFrom, ih]
  simp only [Selector.Machine.selfUpdate, loading, loaded] at brought
  rw [show Selector.impl.update = Selector.Picker.update from rfl, Selector.Picker.update,
    same] at brought
  exact absurd (congrArg (fun r => r[0]!.pen.reverse) brought) (by decide +kernel)

theorem views_stable_rejects_self_update :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.selfUpdate Selector.impl) Session.impl
        Display.listing := views_stable_rejects_self_update_parts

private theorem views_stable_rejects_forgets_frame_parts :
    ¬App.ViewsStable (Selector.Machine.forgetsFrame Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 2 1
  have kept :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) true
          .attributes false true .attributes false none none (Vt.Vt.init 2 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).2.1
      0 (by decide +kernel) rfl
  have painted :
    Selector.impl.update []
        (Selector.impl.frameRows (Selector.Picker.opening true) {} (fun _ => default) true
          .attributes false none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount) =
      [27, 91, 49, 59, 49, 72, 27, 91, 48, 109, 27, 91, 48, 59, 55, 109, 32, 27, 91, 48, 109,
        32] := by
    rw [Selector.Picker.paints_holds, opening_created_lines]
    decide +kernel
  simp only [Selector.Machine.forgetsFrame, painted] at kept
  exact absurd kept (by decide +kernel)

theorem views_stable_rejects_forgets_frame :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.forgetsFrame Selector.impl) Session.impl
        Display.listing := views_stable_rejects_forgets_frame_parts

private theorem views_stable_rejects_anew_twice_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.anewTwice Display.listing) := by
  intro h
  have once := (h.2.2.2.2.2.2.1 0 [("a", 1)] [("a", some 2)] "" "a").2.1 (by decide)
  exact absurd once (by decide)

theorem views_stable_rejects_anew_twice :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.anewTwice Display.listing) := views_stable_rejects_anew_twice_parts

private theorem views_stable_rejects_alerts_reversed_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.alertsReversed Display.listing) := by
  intro h
  have ordered := (h.2.2.2.2.2.2.1 0 [] [("a", some 1), ("b", some 1)] "" "a").2.2
  exact absurd ordered (by decide)

theorem views_stable_rejects_alerts_reversed :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.alertsReversed Display.listing) :=
  views_stable_rejects_alerts_reversed_parts

private theorem views_stable_rejects_drops_unknown_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.dropsUnknown Display.listing) := by
  intro h
  have kept := (h.2.2.2.2.2.2.2.1 (α := Status.Status) id [⟨.none, .unknown⟩]).1
  exact absurd kept (by decide)

theorem views_stable_rejects_drops_unknown :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.dropsUnknown Display.listing) := views_stable_rejects_drops_unknown_parts

private theorem views_stable_rejects_reflexive_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.reflexiveBefore Display.listing) := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 "a" "a" "a").1 (by decide)

theorem views_stable_rejects_reflexive :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.reflexiveBefore Display.listing) := views_stable_rejects_reflexive_parts

private theorem views_stable_rejects_length_first_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.lengthFirst Display.listing) := by
  intro h
  have chained :=
    (h.2.2.2.2.2.2.2.2.2.2.2.1 "z" "aa" "b").2.1 (by decide +kernel) (by decide +kernel)
  exact absurd chained (by decide +kernel)

theorem views_stable_rejects_length_first :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.lengthFirst Display.listing) := views_stable_rejects_length_first_parts

private theorem views_stable_rejects_relist_top_parts :
    ¬App.ViewsStable (Selector.Machine.relistsTop Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have kept :=
    (h.1 false [.enter [] none ["a", "b"] [], .key .down]
        { candidates := ["a", "b"], cursor := 1, allowCreate := false } rfl false ["a", "b"]
        []).2.2.2.2
  exact absurd kept (by decide)

theorem views_stable_rejects_relist_top :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.relistsTop Selector.impl) Session.impl
        Display.listing := views_stable_rejects_relist_top_parts

private theorem views_stable_rejects_silent_notice_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.silentNotice Display.listing) := by
  intro h
  have told := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a" ""
  revert told
  simp [Display.Listings.silentNotice, Display.Piece.bytes]

theorem views_stable_rejects_silent_notice :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.silentNotice Display.listing) := views_stable_rejects_silent_notice_parts

private theorem views_stable_rejects_bidi_notice_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.bidiNotice Display.listing) := by
  intro h
  have told := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a" "\u202E"
  revert told
  decide +kernel

theorem views_stable_rejects_bidi_notice :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.bidiNotice Display.listing) := views_stable_rejects_bidi_notice_parts

private theorem views_stable_rejects_titleless_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.titleless Display.listing) := by
  intro h
  have titled := congrArg String.length (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a" "" "" 10)
  revert titled
  simp only [Display.Listings.titleless, Display.Title.composed, Name.shown, String.length_append,
    String.length_ofList, List.length_map]
  decide +kernel

theorem views_stable_rejects_titleless :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.titleless Display.listing) := views_stable_rejects_titleless_parts

private theorem views_stable_rejects_bidi_title_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.bidiTitle Display.listing) := by
  intro h
  have titled := congrArg String.toList (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a" "\u202E" "" 10)
  revert titled
  simp only [Display.Listings.bidiTitle, Display.Title.composed, Name.shown, String.toList_append,
    String.toList_ofList]
  decide +kernel

theorem views_stable_rejects_bidi_title :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.bidiTitle Display.listing) := views_stable_rejects_bidi_title_parts

private theorem views_stable_rejects_splits_notices_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.splitsNotices Display.listing) := by
  intro h
  have told :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (String.ofList (List.replicate 497 'a')) "\u2764\uFE0F"
  have hm : ("\u2764\uFE0F" : String).isEmpty = false := by decide
  have hc :
    Cut.glyphCount (fun _ => 1) Terminal.Title.cap Vt.Ref.Typing.start 0 0 0
        ((List.replicate 497 'a' ++ ": ".toList ++ "\u2764\uFE0F".toList).map
          Terminal.Render.scrub) =
      499 := by
    rw [List.map_append, List.map_append, List.map_replicate,
      show Terminal.Render.scrub 'a' = 'a' by decide, List.replicate_succ, List.cons_append,
      List.cons_append, List.append_assoc,
      Cut.glyphCount_as (size := fun _ => 1) rfl Terminal.Title.cap 496 _ 0 0 0 _ (by decide)]
    decide +kernel
  revert told
  simp only [Display.Listings.splitsNotices, Display.noticeText, Terminal.Title.shown, toString, hm,
    Bool.false_eq_true, ↓reduceIte, String.toList_append, String.toList_ofList]
  rw [← Cut.glyphs_eq, Cut.glyphs, hc]
  decide +kernel

theorem views_stable_rejects_splits_notices :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.splitsNotices Display.listing) :=
  views_stable_rejects_splits_notices_parts

private theorem views_stable_rejects_splits_titles_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.splitsTitles Display.listing) := by
  intro h
  have titled :=
    congrArg String.toList
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a"
        (String.ofList [Char.ofNat 0x1F1EB, Char.ofNat 0x1F1F7]) "" 5)
  revert titled
  simp only [Display.Listings.splitsTitles, Display.Title.composed, Name.shown,
    String.toList_append, String.toList_ofList]
  decide +kernel

theorem views_stable_rejects_splits_titles :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.splitsTitles Display.listing) := views_stable_rejects_splits_titles_parts

private theorem views_stable_rejects_relists_read_only_parts :
    ¬App.ViewsStable (Selector.Machine.relistsReadOnly Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have kept := (h.1 true [] _ rfl false [] []).2.2.2.1
  exact absurd kept (by decide)

theorem views_stable_rejects_relists_read_only :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.relistsReadOnly Selector.impl) Session.impl
        Display.listing := views_stable_rejects_relists_read_only_parts

private theorem views_stable_rejects_undescribed_parts :
    ¬App.ViewsStable (Selector.Machine.undescribed Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have taken := (h.2.1 true [] _ rfl [] none ["a"] [("a", "x")]).2.2.1
  exact absurd taken (by decide)

theorem views_stable_rejects_undescribed :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.undescribed Selector.impl) Session.impl
        Display.listing := views_stable_rejects_undescribed_parts

private theorem views_stable_rejects_enters_read_only_parts :
    ¬App.ViewsStable (Selector.Machine.entersReadOnly Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have kept := (h.2.1 true [] _ rfl [] none [] []).2.2.2.1
  exact absurd kept (by decide)

theorem views_stable_rejects_enters_read_only :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.entersReadOnly Selector.impl) Session.impl
        Display.listing := views_stable_rejects_enters_read_only_parts

private theorem views_stable_rejects_suffixed_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.suffixed Display.listing) := by
  intro h
  have same := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 "w") "w1"
  have suffixed : Display.View.before "wx" "w1x" = false := by decide +kernel
  have read : Display.View.before "w" "w1" = true := by decide +kernel
  have wx : ("w" ++ "x" : String) = "wx" := by simp
  have w1x : ("w1" ++ "x" : String) = "w1x" := by simp
  have unfolded :
    (Display.Listings.suffixed Display.listing).before "w" "w1" =
      Display.View.before ("w" ++ "x") ("w1" ++ "x") :=
    rfl
  rw [unfolded, wx, w1x, suffixed, read] at same
  exact absurd same (by decide)

theorem views_stable_rejects_suffixed :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.suffixed Display.listing) := views_stable_rejects_suffixed_parts

private theorem reset_injective :
    ∀ {a b : List (List UInt8)},
      a.map (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) = b.map (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.append_cancel_left h.1, reset_injective h.2]

private theorem views_stable_rejects_framed_twice_parts :
    ¬App.ViewsStable (Selector.Machine.framedTwice Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 2 1
  obtain ⟨paints, rows, framed⟩ :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) false
        .attributes false false .attributes false none none (Vt.Vt.init 2 1)
        ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).2.2.2
  have painted :
    Selector.impl.frameRows (Selector.Picker.opening true) {} (fun _ => default) false .attributes
        false none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
      [[27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32]].map
        (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) := by
    decide +kernel
  have loading :
    Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) false .attributes false
        none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
      [27, 91, 48, 109, 27, 91, 72, 27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32] := by
    decide +kernel
  have reset : Terminal.Vt.Ref.csi [0] 0x6D = [27, 91, 48, 109] := by cbv
  simp only [Selector.Machine.framedTwice] at rows framed
  have same := reset_injective (rows.symm.trans painted)
  subst same
  rw [loading, reset] at framed
  exact absurd framed (by decide)

theorem views_stable_rejects_framed_twice :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.framedTwice Selector.impl) Session.impl
        Display.listing := views_stable_rejects_framed_twice_parts

private theorem views_stable_rejects_padded_rows_parts :
    ¬App.ViewsStable (Selector.Machine.paddedRows Selector.impl)
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 2 1
  obtain ⟨paints, rows, framed⟩ :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) false
        .attributes false false .attributes false none none (Vt.Vt.init 2 1)
        ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).2.2.2
  simp only [Selector.Machine.paddedRows] at rows framed
  have same := reset_injective rows.symm
  subst same
  have painted :
    Selector.impl.frameRows (Selector.Picker.opening true) {} (fun _ => default) false .attributes
        false none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
      [[27, 91, 48, 109, 27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32]] := by
    decide +kernel
  have loading :
    Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) false .attributes false
        none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
      [27, 91, 48, 109, 27, 91, 72, 27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32] := by
    decide +kernel
  have reset : Terminal.Vt.Ref.csi [0] 0x6D = [27, 91, 48, 109] := by cbv
  rw [loading, painted, reset] at framed
  exact absurd framed (by decide)

theorem views_stable_rejects_padded_rows :
    ¬App.ViewsStable.on Terminal.ops (Selector.Machine.paddedRows Selector.impl) Session.impl
        Display.listing := views_stable_rejects_padded_rows_parts

private theorem views_stable_rejects_saves_untitled_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.savesUntitled Display.listing) := by
  intro h
  have k := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "" true
  simp [Display.Listings.savesUntitled, Display.Title.attention, Listing.savesText,
    String.intercalate_singleton] at k

theorem views_stable_rejects_saves_untitled :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.savesUntitled Display.listing) :=
  views_stable_rejects_saves_untitled_parts

private theorem views_stable_rejects_saves_flagged_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
              v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
            v.atBoundary = true ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.savesFlagged Display.listing) := by
  intro h
  have k := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "" true
  simp [Display.Listings.savesFlagged, Display.Title.attention, Listing.savesText,
    String.isEmpty_iff, String.intercalate_singleton] at k

theorem views_stable_rejects_saves_flagged :
    ¬App.ViewsStable.on Terminal.ops Selector.impl Session.impl
        (Display.Listings.savesFlagged Display.listing) := views_stable_rejects_saves_flagged_parts

theorem chooser_shows :
    Selector.Picker.Shows.on Terminal.ops Selector.impl Display.status Display.listing
      (Leeway.search · ·) Terminal.Render.rowAnsi :=
  ⟨Selector.Picker.shows_holds, Selector.Picker.confined_holds, Selector.Picker.readies_holds,
    Selector.Picker.paints_holds, Selector.Picker.frames_holds, Selector.Picker.updates_holds,
    fun _ _ => rfl⟩

theorem chooser_shows_rejects_blank :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.blank Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have shown :=
    h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  revert shown
  decide +kernel

theorem chooser_shows_rejects_hidden_query :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.hidesQuery Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 2
  have wrong :=
    h { candidates := [], query := "a" } {} (fun _ => default) true .attributes false none
      (Vt.Vt.init 8 2)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have empty :=
    Selector.Picker.shows_holds { candidates := [] } {} (fun _ => default) true .attributes false
      none (Vt.Vt.init 8 2)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have same := wrong.symm.trans empty
  revert same
  decide +kernel

theorem chooser_shows_rejects_bidi_shown :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.bidiShown Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 2
  have wrong :=
    h { candidates := [], query := "\u202E" } {} (fun _ => default) true .attributes false none
      (Vt.Vt.init 8 2)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have joined :=
    Selector.Picker.shows_holds
      { candidates := [],
        query :=
          String.ofList
            ("\u202E".toList.map fun c => if Target.Name.bidiControl c then '\u2060' else c) }
      {} (fun _ => default) true .attributes false none (Vt.Vt.init 8 2)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have same := wrong.symm.trans joined
  revert same
  decide +kernel

theorem chooser_shows_rejects_fixed_cursor :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.fixedCursor Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 8
  have wrong :=
    h { candidates := ["a", "b"], cursor := 1, allowCreate := false } {} (fun _ => default) true
      .attributes false none (Vt.Vt.init 4 8)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      5 (by decide +kernel)
  have first :=
    Selector.Picker.shows_holds { candidates := ["a", "b"], allowCreate := false } {}
      (fun _ => default) true .attributes false none (Vt.Vt.init 4 8)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      5 (by decide +kernel)
  have same := wrong.symm.trans first
  simp only [Selector.Picker.lines_seen] at same
  revert same
  decide +kernel

theorem chooser_shows_rejects_always_colors :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.alwaysColors Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 3
  have wrong :=
    h { candidates := ["a"], allowCreate := false } {} (fun _ => default) true .attributes false
      none (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  have colored :=
    Selector.Picker.shows_holds { candidates := ["a"], allowCreate := false } {} (fun _ => default)
      true .colors false none (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  have same := wrong.symm.trans colored
  simp only [Selector.Picker.lines_seen] at same
  revert same
  decide +kernel

theorem chooser_shows_rejects_never_colors :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.neverColors Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 3
  have wrong :=
    h { candidates := ["a"], allowCreate := false } {} (fun _ => default) true .colors false none
      (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  have plain :=
    Selector.Picker.shows_holds { candidates := ["a"], allowCreate := false } {} (fun _ => default)
      true .attributes false none (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  have same := wrong.symm.trans plain
  simp only [Selector.Picker.lines_seen] at same
  revert same
  decide +kernel

theorem chooser_shows_rejects_faintless :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.faintless Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 3
  have wrong :=
    h { candidates := ["a"], allowCreate := false }
      { records := [[("name", "a"), ("status", "idle")]] } (fun _ => default) true .attributes false
      none (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  have plain :=
    Selector.Picker.shows_holds { candidates := ["a"], allowCreate := false }
      { records := [[("name", "a"), ("status", "idle")]] } (fun _ => default) true .plain false none
      (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  have same := wrong.symm.trans plain
  simp only [Selector.Picker.lines_seen] at same
  revert same
  decide +kernel

theorem chooser_shows_rejects_unreversed :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unreversed Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 3
  have shown :=
    h { candidates := ["a"], allowCreate := false } {} (fun _ => default) true .attributes false
      none (Vt.Vt.init 8 3)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  rw [Selector.Picker.lines_seen] at shown
  revert shown
  decide +kernel

theorem chooser_shows_rejects_ununderlined :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.ununderlined Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 12 4
  have shown :=
    h { candidates := ["a", "ba"], query := "a", allowCreate := false } {} (fun _ => default) true
      .attributes false none (Vt.Vt.init 12 4)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      1 (by decide +kernel)
  simp only [Selector.Machine.ununderlined, Selector.Picker.frames_holds,
    Selector.Picker.lines_seen] at shown
  revert shown
  decide +kernel

theorem chooser_shows_rejects_underlines_all :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.underlinesAll Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 12 4
  have shown :=
    h { candidates := ["a", "ba"], query := "a", allowCreate := false } {} (fun _ => default) true
      .attributes false none (Vt.Vt.init 12 4)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  simp only [Selector.Machine.underlinesAll, Selector.Picker.frames_holds,
    Selector.Picker.lines_seen] at shown
  revert shown
  decide +kernel

theorem chooser_shows_rejects_shaped :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.shaped Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have live := Vt.Live.feed init (Vt.Ref.Seq.shape 2).bytes
  have kept :=
    (h { candidates := [] } {} (fun _ => default) false .attributes false none
        ((Vt.Vt.init 4 1).feed (Vt.Ref.Seq.shape 2).bytes)
        ⟨⟨live, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).1
  have shape := congrArg (fun r => r.2.2.1.cursorShape) kept
  revert shape
  decide +kernel

theorem chooser_shows_rejects_titled :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.titled Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have kept :=
    (h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
        ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).1
  have title := congrArg (fun r => r.2.2.2.2.1) kept
  revert title
  decide +kernel

theorem chooser_shows_rejects_unpasted :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unpasted Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have live := Vt.Live.feed init (Vt.Ref.Seq.set .paste true).bytes
  have kept :=
    (h { candidates := [] } {} (fun _ => default) false .attributes false none
        ((Vt.Vt.init 4 1).feed (Vt.Ref.Seq.set .paste true).bytes)
        ⟨⟨live, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).1
  have paste := congrArg (fun r => r.2.2.1.bracketedPaste) kept
  revert paste
  decide +kernel

theorem chooser_shows_rejects_cursor_shown :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.cursorShown Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have live := Vt.Live.feed init (Vt.Ref.Seq.set .cursor false).bytes
  have kept :=
    (h { candidates := [] } {} (fun _ => default) false .attributes false none
        ((Vt.Vt.init 4 1).feed (Vt.Ref.Seq.set .cursor false).bytes)
        ⟨⟨live, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel⟩).1
  have shown := congrArg (fun r => r.2.2.1.cursorVisible) kept
  revert shown
  decide +kernel

theorem chooser_shows_rejects_rows_unpasted :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsUnpasted Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have live := Vt.Live.feed init (Vt.Ref.Seq.set .paste true).bytes
  have kept :=
    ((h { candidates := [] } {} (fun _ => default) false .attributes false none
            ((Vt.Vt.init 4 1).feed (Vt.Ref.Seq.set .paste true).bytes)
            ⟨⟨live, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
              decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
        []).1
  have paste := congrArg (fun r => r.2.2.1.bracketedPaste) kept
  revert paste
  decide +kernel

theorem chooser_shows_rejects_notified :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.notified Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_notified _
      (h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).2.1

theorem chooser_shows_rejects_unblinked :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unblinked Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_unblinked _
      (h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).2.1

theorem chooser_shows_rejects_synced :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.synced Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_synced _
      (h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).2.1

theorem chooser_shows_rejects_belled :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.belled Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_belled _
      (h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).2.1

theorem chooser_shows_rejects_saved :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.saved Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_saved _
      (h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
          ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel⟩).2.1

theorem chooser_shows_rejects_rows_notified :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsNotified Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_rows_notified { candidates := [] } {} (fun _ => default) false
      .attributes false none _ _
      ((h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
              ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
                by decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
          []).2

theorem chooser_shows_rejects_underline_coloured :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.underlineColoured Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_rows_coloured { candidates := [] } {} (fun _ => default) false
      .attributes false none _ _
      ((h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
              ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
                by decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
          []).2

theorem chooser_shows_rejects_rows_marked :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsMarked Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_rows_marked '\u0301' (by decide +kernel) { candidates := [] } {}
      (fun _ => default) false .attributes false none _ _
      ((h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
              ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
                by decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
          []).2

theorem chooser_shows_rejects_rows_overridden :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.rowsOverridden Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  exact
    Selector.Picker.not_drawing_rows_marked '\u202E' (by decide +kernel) { candidates := [] } {}
      (fun _ => default) false .attributes false none _ _
      ((h { candidates := [] } {} (fun _ => default) false .attributes false none (Vt.Vt.init 4 1)
              ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
                by decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
          []).2

theorem chooser_shows_rejects_marks_overflowed :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.marksOverflowed Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 2
  exact
    Selector.Picker.not_drawing_nine_at _ 17 (by decide +kernel)
      ((h { candidates := [], query := "e\u0301\u0301\u0301\u0301\u0301\u0301\u0301\u0301" } {}
              (fun _ => default) true .attributes false none (Vt.Vt.init 8 2)
              ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
                by decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
          []).2

theorem chooser_shows_rejects_charsets_kept :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.charsetsKept Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have ready :=
    h ((Vt.Vt.init 4 1).feed [0x1B, 0x28, 0x30])
      ⟨Vt.Live.feed init _, by decide +kernel, by decide +kernel⟩
  exact absurd ready.2.2.2.2.1 (by decide +kernel)

theorem chooser_shows_rejects_region_kept :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.regionKept Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, h, -⟩
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 1 3
  have ready :=
    h
      ((Vt.Vt.init 1 3).feed
        [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68, 0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x72])
      ⟨Vt.Live.feed init _, by decide +kernel, by decide +kernel⟩
  exact absurd ready.2.2.2.1 (by decide +kernel)

theorem chooser_shows_rejects_padded_paints :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.paddedPaints Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, -, h, -⟩
  have padded :=
    (h (Selector.Picker.opening true) {} (fun _ => default) false .attributes false none 2 1).trans
      (Selector.Picker.paints_holds (Selector.Picker.opening true) {} (fun _ => default) false
          .attributes false none 2 1).symm
  simp only [Selector.Machine.paddedPaints] at padded
  have painted :
    Selector.impl.frameRows (Selector.Picker.opening true) {} (fun _ => default) false .attributes
        false none 2 1 =
      [[27, 91, 48, 109, 27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32]] := by
    decide +kernel
  have reset : Terminal.Vt.Ref.csi [0] 0x6D = [27, 91, 48, 109] := by cbv
  rw [painted, reset] at padded
  exact absurd padded (by decide)

theorem chooser_shows_rejects_unsized :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.unsized Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, -, -, h, -⟩
  have framed :=
    h (Selector.Picker.opening true) {} (fun _ => default) false .attributes false none 1001 1
  have blank :
    (Selector.Machine.unsized Selector.impl).frame (Selector.Picker.opening true) {}
        (fun _ => default) false .attributes false none 1001 1 =
      [] := by
    simp only [Selector.Machine.unsized]
    rfl
  have reset : Terminal.Vt.Ref.csi [0] 0x6D = [27, 91, 48, 109] := by cbv
  rw [blank, reset] at framed
  exact absurd framed (by simp)

theorem chooser_shows_rejects_leaves_alt :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.leavesAlt Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, -, -, h, -⟩
  have framed :=
    (h (Selector.Picker.opening true) {} (fun _ => default) false .attributes false none 1001
          1).trans
      (Selector.Picker.frames_holds (Selector.Picker.opening true) {} (fun _ => default) false
          .attributes false none 1001 1).symm
  have left :
    (Selector.Machine.leavesAlt Selector.impl).frame (Selector.Picker.opening true) {}
        (fun _ => default) false .attributes false none 1001 1 =
      [0x1B, 0x5B, 0x3F] ++ Terminal.Vt.Ref.dec 1049 ++ [0x6C] ++
        Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) false .attributes
          false none 1001 1 := by
    simp only [Selector.Machine.leavesAlt]
    rfl
  rw [left] at framed
  have := congrArg List.length framed
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

theorem chooser_shows_rejects_cup_short :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.cupShort Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, -, -, -, h, -⟩
  have updated := h [] [[0x41]]
  have short : Terminal.Vt.Ref.csi [1] 0x48 = [27, 91, 49, 72] := by cbv
  have cup : Terminal.Vt.Ref.csi [1, 1] 0x48 = [27, 91, 49, 59, 49, 72] := by cbv
  simp only [Selector.Machine.cupShort, List.length_singleton, List.range_one, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.getElem?_nil,
    List.getElem?_cons_zero, reduceCtorEq, ite_false, Option.getD_some, Nat.zero_add, short,
    cup] at updated
  exact absurd updated (by decide)

theorem chooser_shows_rejects_tall_update :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.tallUpdate Selector.impl)
        Display.status Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, -, -, -, h, -⟩
  have quiet :
    (Selector.Machine.tallUpdate Selector.impl).update [] ([0x41] :: List.replicate 1000 [0x41]) =
      [] := by
    simp only [Selector.Machine.tallUpdate, List.length_cons, List.length_replicate]
    rfl
  have updated := (h [] ([0x41] :: List.replicate 1000 [0x41])).symm.trans quiet
  generalize List.replicate 1000 ([0x41] : List UInt8) = rest at updated
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatten_cons] at updated
  have first := (List.append_eq_nil_iff.mp updated).1
  simp [Terminal.Vt.Ref.csi] at first

theorem chooser_shows_rejects_names_only :
    ¬Selector.Picker.Shows.on Terminal.ops (Selector.Machine.namesOnly Selector.impl) Display.status
        Display.listing (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨-, -, -, -, -, -, h⟩
  have row :=
    h { candidates := ["a"], records := [[("name", "a"), ("status", "idle")]], layout := some {} }
      "a"
  revert row
  decide +kernel

theorem chooser_shows_rejects_summed :
    ¬Selector.Picker.Shows.on Terminal.ops
        (Selector.Machine.summed Display.listing.cells Selector.impl) Display.status Display.listing
        (Leeway.search · ·) Terminal.Render.rowAnsi := by
  rintro ⟨h, -⟩
  have rows :
    List.map
        (Selector.impl.row
          { candidates := ["a"],
            records :=
              [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]] })
        ["a"] =
      [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]] := by
    decide +kernel
  have program :
    Listing.program
        (Listing.only (Listing.cellSources.getD 2 [])
          [("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]) =
      "" := by
    unfold Listing.program
    split <;> decide +kernel
  have note :
    Listing.noteCell Status.ofName
        (Listing.only (Listing.cellSources.getD 0 [])
          [("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]) =
      "" := by
    unfold Listing.noteCell
    rw [List.filter_eq_nil_iff.mpr ?_, String.intercalate_nil]
    decide +kernel
  have caption :
    Listing.captionCell Status.ofAttentionName
        (Listing.caption
          (Listing.only (Listing.cellSources.getD 1 [])
            [("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]))
        (Listing.only (Listing.cellSources.getD 1 [])
          [("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]) =
      "" := by
    unfold Listing.captionCell
    rw [List.filter_eq_nil_iff.mpr ?_, String.intercalate_nil]
    decide +kernel
  have cells :
    Display.listing.cells
        [("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")] =
      ["", "", "", "x❤\uFE0Fy", "", "+1"] := by
    simp only [Display.listing_cells, Listing.cells, program, note, caption]
    decide +kernel
  have laid :
    Display.Listing.Layout.of Display.listing.cells
        (List.map
          (Selector.impl.row
            { candidates := ["a"],
              records :=
                [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                    ("clients", "1")]] })
          ["a"])
        true =
      { nameCol := 1, widths := [0, 0, 0, 4, 0, 2] } := by
    rw [rows]
    simp only [Display.Listing.Layout.of, List.foldl_cons, List.foldl_nil, cells,
      Display.Listing.Layout.mk.injEq]
    decide +kernel
  have summed :
    Display.Listing.layoutSummed Display.listing.cells
        (List.map
          (Selector.impl.row
            { candidates := ["a"],
              records :=
                [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                    ("clients", "1")]] })
          ["a"])
        true =
      { nameCol := 1, widths := [0, 0, 0, 3, 0, 2] } := by
    rw [rows]
    simp only [Display.Listing.layoutSummed, List.foldl_cons, List.foldl_nil, cells,
      Display.Listing.Layout.mk.injEq]
    decide +kernel
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 18 1
  have wrong :=
    h { candidates := ["a"], allowCreate := false }
      { candidates := ["a"],
        records :=
          [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]] }
      (fun _ => default) true .attributes false none (Vt.Vt.init 18 1)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have right :=
    Selector.Picker.shows_holds { candidates := ["a"], allowCreate := false }
      { candidates := ["a"],
        records :=
          [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"), ("clients", "1")]],
        layout :=
          some
            (Display.Listing.layoutSummed Display.listing.cells
              (List.map
                (Selector.impl.row
                  { candidates := ["a"],
                    records :=
                      [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                          ("clients", "1")]] })
                ["a"])
              true) }
      (fun _ => default) true .attributes false none (Vt.Vt.init 18 1)
      ⟨⟨init, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have same :
    Selector.Picker.lineRow (Terminal.ops.colCount (Vt.Vt.init 18 1))
        ((Selector.Picker.lines Display.status Display.listing Selector.impl.row (Leeway.search · ·)
              { candidates := ["a"], allowCreate := false }
              { candidates := ["a"],
                records :=
                  [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                      ("clients", "1")]],
                layout :=
                  some
                    (Display.Listing.Layout.of Display.listing.cells
                      (List.map
                        (Selector.impl.row
                          { candidates := ["a"],
                            records :=
                              [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                                  ("clients", "1")]] })
                        ["a"])
                      true) }
              (fun _ => default) true .attributes false none
              (Terminal.ops.rowCount (Vt.Vt.init 18 1))).getD
          0 []) =
      Selector.Picker.lineRow (Vt.Vt.colCount (Vt.Vt.init 18 1))
        ((Selector.Picker.lines Display.status Display.listing Selector.impl.row (Leeway.search · ·)
              { candidates := ["a"], allowCreate := false }
              { candidates := ["a"],
                records :=
                  [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                      ("clients", "1")]],
                layout :=
                  some
                    (Display.Listing.layoutSummed Display.listing.cells
                      (List.map
                        (Selector.impl.row
                          { candidates := ["a"],
                            records :=
                              [[("name", "a"), ("fgdir", "x❤\uFE0Fy"), ("status", "working"),
                                  ("clients", "1")]] })
                        ["a"])
                      true) }
              (fun _ => default) true .attributes false none
              (Vt.Vt.rowCount (Vt.Vt.init 18 1))).getD
          0 []) :=
    wrong.symm.trans right
  rw [laid, summed] at same
  simp only [Selector.Picker.lines_seen] at same
  revert same
  decide +kernel

theorem write_table_head (members : List (String × ExactJSON.Value)) :
    (ExactJSON.write (.tableOf members)).toList.head? = some '{' := by
  rw [ExactJSON.Value.tableOf, ExactJSON.Value.text_table]
  rfl

theorem listing_exact :
    App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
      Selector.impl Target.impl Import.impl := App.listing_exact_holds

theorem listing_exact_rejects_reply :
    ¬App.ListingExact (Display.Listings.asReplied Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl
        Import.impl := fun h =>
  absurd (h.1 "s" []) (by simp [Display.Listings.asReplied])

theorem listing_exact_rejects_every_field :
    ¬App.ListingExact (Display.Listings.everyField Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have :=
    h.2.1 none {} [("label.k", "a")] [("label.k", "b")] (by simp [Listing.sources, List.lookup])
  simp [Display.Listings.everyField] at this

theorem listing_exact_rejects_described :
    ¬App.ListingExact (Display.Listings.described Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.1 [("description", "d"), ("title", "t")]).1 (by decide)

theorem listing_exact_rejects_overflow :
    ¬App.ListingExact
        (Display.Listings.overflowing Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar App.Serve.json Selector.impl Target.impl
        Import.impl := by
  intro h
  have := (h.2.2.2.1 (some 0) {} []).2 0 rfl
  exact absurd this (by decide +kernel)

theorem listing_exact_rejects_join :
    ¬App.ListingExact (Display.Listings.joined Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have := (h.2.2.2.2.1 {} []).2 (by decide) 1
  simp only [Display.Listings.joined, List.map_nil, String.intercalate_nil] at this
  revert this
  decide +kernel

theorem listing_exact_rejects_all :
    ¬App.ListingExact (Display.Listings.oneCell Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have := h.2.2.2.2.2.1 0 [("x", "a")] [] (by decide)
  simp [Display.Listings.oneCell] at this

theorem listing_exact_rejects_tsv :
    ¬App.ListingExact (Display.Listings.tsv Display.listing) Display.status Terminal.Render.textChar
        App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have same :=
    congrArg (fun text : String => text.toList.head?) (h.2.2.2.2.2.2.1 [[("name", "a")]]).2
  have opens :
    (ExactJSON.write
          (ExactJSON.toValue
            (Listing.Record.ofRow
              [("name".map Terminal.Render.textChar,
                  "a".map Terminal.Render.textChar)]))).toList.head? =
      some '{' := by
    rw [App.Serve.toValue_record, App.Serve.Record.json]
    exact write_table_head _
  have lines :
    App.Serve.json.records [[("name", "a")]] =
      [Listing.Record.ofRow
          [("name".map Terminal.Render.textChar, "a".map Terminal.Render.textChar)]] := by
    simp only [App.Serve.json_records]
    rfl
  rw [lines] at same
  simp only [List.map_cons, List.map_nil, String.join_cons, String.join_nil, String.append_empty,
    String.toList_append, List.head?_append, opens, Option.some_or] at same
  simp [Display.Listings.tsv, Listing.tsv] at same

theorem listing_exact_rejects_own :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        (Selector.Machine.ownList Selector.impl) Target.impl Import.impl := by
  intro h
  obtain ⟨snapshot, read, names, -⟩ :=
    h.2.2.2.2.2.2.2.1 []
      (by simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records])
      (by simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records])
  simp only [Selector.Machine.ownList, Selector.Picker.ownList, Except.ok.injEq] at read
  subst read
  simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records] at names

theorem listing_exact_rejects_memory :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.recordsNothing Import.impl) := by
  intro h
  have :=
    ((h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], []⟩ ⟨[], [], [], [], [], []⟩
              { name := "a", dir := "", line := 0 } []
              (by simp [Import.Importer.recordsNothing])).2.2.2.2.1
          "a").mpr
      (Or.inl rfl)
  simp [Import.Importer.recordsNothing] at this

theorem listing_exact_rejects_single :
    ¬App.ListingExact Display.listing (Display.Statuses.single Display.status)
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  obtain ⟨o, ho⟩ := h.2.2.2.2.2.2.2.2.2.1 .asked .working
  simp only [Display.Statuses.single, Status.single] at ho
  split at ho
  · split at ho
    · simp at ho
    · split at ho
      · simp_all
      · simp at ho
  · simp at ho

theorem listing_exact_rejects_raw :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar
        (App.Serve.Json.raw App.Serve.json) Selector.impl Target.impl Import.impl := by
  intro h
  have unkeyed : "".map Terminal.Render.textChar = "" := String.ext (by simp [String.toList_map])
  have same := (h.2.2.2.2.2.2.1 [[("", String.singleton '\x01')]]).1
  simp only [App.Serve.Json.raw, List.map_cons, List.map_nil, unkeyed, List.cons.injEq,
    and_true] at same
  have field := congrArg (·[""]?) same
  rw [Linger.Display.Listing.ofRow_head "" _ (.text (String.singleton '\x01')) []
      (by simp [Listing.Field.of, Listing.flagKeys, Listing.countKeys]),
    Linger.Display.Listing.ofRow_head "" _
      (.text ((String.singleton '\x01').map Terminal.Render.textChar)) []
      (by simp [Listing.Field.of, Listing.flagKeys, Listing.countKeys])] at field
  have chars := congrArg String.toList (Listing.Field.text.inj (Option.some.inj field))
  simp only [String.toList_map, String.toList_singleton, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at chars
  have safe := (Terminal.Render.textChar_safe '\x01').1
  rw [← chars] at safe
  exact absurd safe (by decide)

theorem listing_exact_rejects_unstatused :
    ¬App.ListingExact (Display.Listings.unstatused Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.1 [("status_text", "s")]).1 (by decide)

theorem listing_exact_rejects_undescribed :
    ¬App.ListingExact (Display.Listings.undescribed Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.1 [("description", "d")]).1 (by decide)

private theorem command_vim : Listing.command "vim" = "vim" := by
  unfold Listing.command String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

theorem listing_exact_rejects_repeated_program :
    ¬App.ListingExact (Display.Listings.repeatsProgram Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have repeated := (h.2.2.1 [("title", "vim"), ("fg", "vim")]).2
  have fg : Listing.foreground [("fg", "vim")] = "vim" := by decide
  have bare : Listing.caption [("fg", "vim")] = "" := by decide
  have named : Display.listing.caption [("title", "vim"), ("fg", "vim")] = "vim" := by decide
  have kept :
    List.filter (fun field => !["title", "status_text", "description"].contains field.1)
        [("title", "vim"), ("fg", "vim")] =
      [("fg", "vim")] := by
    decide
  simp only [Display.Listings.repeatsProgram, kept, named] at repeated
  simp [Display.listing, Listing.program, fg, bare, command_vim] at repeated

theorem listing_exact_rejects_cut_whole :
    ¬App.ListingExact (Display.Listings.cutWhole Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.2.1 (some 3) {} [("name", "main")]).1 (by decide)

theorem listing_exact_rejects_cut_name :
    ¬App.ListingExact (Display.Listings.cutName Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  obtain ⟨blanks, -, laid⟩ := (h.2.2.2.2.1 { nameCol := 2 } [("name", "main")]).1
  have lengths := congrArg List.length laid
  rw [List.length_append] at lengths
  have short :
    ((Display.Listings.cutName Display.listing).columns { nameCol := 2 }
          [("name", "main")]).flatten.length =
      6 := by
    decide
  have whole :
    ((Display.Listings.cutName Display.listing).rowText none { nameCol := 2 }
          [("name", "main")]).length =
      8 := by
    decide
  omega

theorem listing_exact_rejects_drops_socket :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsSocket Import.impl) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨["a"], [], [], [], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).1
      (by decide)

theorem listing_exact_rejects_drops_checkpoint :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsCheckpoint Import.impl) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨[], ["a"], [], [], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).2.1
      (by decide)

theorem listing_exact_rejects_drops_entry :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsEntry Import.impl) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], ["a"], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).2.2.1
      (by decide)

theorem listing_exact_rejects_drops_notify :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.dropsNotify Import.impl) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], ["a"]⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).2.2.2.1
      (by decide)

theorem listing_exact_rejects_lists_all :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar App.Serve.json
        Selector.impl Target.impl (Import.Importer.listsAll Import.impl) := by
  intro h
  exact
    (h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [{ name := "a", dir := "", line := 0 }]
          (by decide)).2.2.2.2.2
      (List.mem_singleton.mpr rfl)

theorem listing_exact_rejects_overflow_joined :
    ¬App.ListingExact (Display.Listings.overflowJoined Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have one := congrArg List.length (h.2.2.2.2.2.2.2.2.2.2.1 { nameCol := 2 } [("name", "main")])
  have joined :
    ((Display.Listings.overflowJoined Display.listing).columns { nameCol := 2 }
          [("name", "main")]).length =
      1 := by
    decide
  simp only [List.length_take, joined, List.length_cons, List.length_nil] at one
  omega

theorem listing_exact_rejects_name_only :
    ¬App.ListingExact (Display.Listings.nameOnly Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have := h.1 "s" [("title", "t")]
  simp [Display.Listings.nameOnly] at this

theorem listing_exact_rejects_unknown_live :
    ¬App.ListingExact (Display.Listings.unknownLive Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 (.live [("pid", "1")])) (by decide +kernel)

theorem listing_exact_rejects_peer_unknown :
    ¬App.ListingExact (Display.Listings.peerUnknown Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 (.remote true "" "idle")) (by decide +kernel)

theorem listing_exact_rejects_silent :
    ¬App.ListingExact (Display.Listings.silent Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.2.1 none []).1 (by decide +kernel)

theorem listing_exact_rejects_silent_in_color :
    ¬App.ListingExact (Display.Listings.silentInColor Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have styled := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 none []).2 .colors
  rw [(h.2.2.2.2.2.2.2.2.2.2.2.2.1 none []).1] at styled
  have empty :
    (Display.Listings.silentInColor Display.listing).terminalListing .colors none [] = [] := rfl
  rw [empty, Display.unstyled_nil] at styled
  exact absurd styled (by decide +kernel)

theorem listing_exact_rejects_plain_in_color :
    ¬App.ListingExact (Display.Listings.plainInColor Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have styled :=
    congrArg (List.take 3)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .colors none
        [[("name", "a"), ("status", "working")]])
  revert styled
  decide +kernel

theorem listing_exact_rejects_faintless :
    ¬App.ListingExact (Display.Listings.faintless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have styled :=
    congrArg (List.take 3)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 .attributes none
        [[("name", "a"), ("status", "idle")]])
  revert styled
  decide +kernel

theorem listing_exact_rejects_programless :
    ¬App.ListingExact (Display.Listings.programless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("fg", "vim")]
  have fg : Listing.foreground [("fg", "vim")] = "vim" := by decide
  have bare : Listing.caption [("fg", "vim")] = "" := by decide
  change "" = Listing.program [("fg", "vim")] at shown
  unfold Listing.program at shown
  rw [fg, bare, command_vim] at shown
  revert shown
  decide

theorem listing_exact_rejects_ending_untold :
    ¬App.ListingExact (Display.Listings.endingUntold Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[0]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("state", "resumable"), ("signal", "15")])
  have text : ∀ s : String, toString s = s := fun _ => rfl
  simp [Display.Listings.endingUntold, Listing.cells, Listing.noteCell, Listing.stateText,
    Listing.endingText, Listing.reachText, Listing.saveText, Listing.savesText, Listing.look,
    Listing.only, Listing.cellSources, List.lookup, Display.Status.ofName, text] at shown

theorem listing_exact_rejects_saved_running :
    ¬App.ListingExact (Display.Listings.savedRunning Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact
    absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 (.live [("pid", "1"), ("saved", "15")])) (by decide +kernel)

theorem listing_exact_rejects_width_bare :
    ¬App.ListingExact
        (Display.Listings.widthBare Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar App.Serve.json Selector.impl Target.impl
        Import.impl := by
  intro h
  have within :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 80 { nameCol := 1, widths := [0, 0, 0, 1] }
      [("name", "a"), ("fgdir", "d")]
  revert within
  decide +kernel

theorem listing_exact_rejects_notes_in_caption :
    ¬App.ListingExact (Display.Listings.notesInCaption Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[0]?) (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("savefailed", "true")])
  simp [Display.Listings.notesInCaption, Listing.cells, Listing.noteCell, Listing.stateText,
    Listing.reachText, Listing.saveText, Listing.savesText, Listing.look, Listing.only,
    Listing.cellSources, List.lookup, Display.Status.ofName] at shown

theorem listing_exact_rejects_blank_cells :
    ¬App.ListingExact (Display.Listings.blankCells Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 { nameCol := 1, widths := [0, 0, 0, 1] }
      [("name", "a"), ("fgdir", "d")]
  revert shown
  decide +kernel

theorem listing_exact_rejects_unnoticed :
    ¬App.ListingExact (Display.Listings.unnoticed Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[1]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("attention", "asked"), ("notice", "n"), ("pid", "1")])
  simp [Display.Listings.unnoticed, Display.Listings.without, Listing.cells, Listing.captionCell,
    Listing.caption, Listing.notice, Listing.lastText, Listing.look, Listing.only,
    Listing.cellSources, Listing.dropKeys, List.lookup, Display.Status.ofAttentionName] at shown

theorem listing_exact_rejects_unreached :
    ¬App.ListingExact (Display.Listings.unreached Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[0]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("reach", "older"), ("pid", "1")])
  simp [Display.Listings.unreached, Display.Listings.without, Listing.cells, Listing.noteCell,
    Listing.stateText, Listing.reachText, Listing.saveText, Listing.savesText, Listing.look,
    Listing.only, Listing.cellSources, Listing.dropKeys, List.lookup,
    Display.Status.ofName] at shown

private theorem program_vim : Listing.program [("fg", "vim"), ("pid", "1")] = "vim" := by
  have fg : Listing.foreground [("fg", "vim"), ("pid", "1")] = "vim" := by decide
  have bare : Listing.caption [("fg", "vim"), ("pid", "1")] = "" := by decide
  unfold Listing.program
  rw [fg, bare, command_vim]
  decide

private theorem program_bare : Listing.program [("pid", "1")] = "" := by
  unfold Listing.program
  split <;> decide

theorem listing_exact_rejects_foregroundless :
    ¬App.ListingExact (Display.Listings.foregroundless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[2]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("fg", "vim"), ("pid", "1")])
  have kept :
    Listing.only (Listing.cellSources.getD 2 []) [("fg", "vim"), ("pid", "1")] =
      [("fg", "vim"), ("pid", "1")] := by
    decide
  have dropped :
    Listing.only (Listing.cellSources.getD 2 [])
        (Listing.dropKeys ["fg"] [("fg", "vim"), ("pid", "1")]) =
      [("pid", "1")] := by
    decide
  simp only [Display.Listings.foregroundless, Display.Listings.without, Display.listing_cells,
    Display.listing_program, Listing.cells, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, kept, dropped, program_vim, program_bare] at shown
  exact absurd shown (by decide)

theorem listing_exact_rejects_dirless :
    ¬App.ListingExact (Display.Listings.dirless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[3]?) (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("fgdir", "d")])
  revert shown
  decide +kernel

private theorem toNat?_empty : "".toNat? = none :=
  String.toNat?_eq_none (Bool.eq_false_iff.mpr fun h => (String.isNat_iff.mp h).1 rfl)

theorem listing_exact_rejects_ageless :
    ¬App.ListingExact (Display.Listings.ageless Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[4]?) (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("idle", Nat.repr 5)])
  simp [Display.Listings.ageless, Display.Listings.without, Listing.cells, Listing.ageCell,
    Listing.look, Listing.only, Listing.cellSources, Listing.dropKeys, List.lookup, Nat.toNat?_repr,
    toNat?_empty, Listing.ago, Display.Status.ofName] at shown

theorem listing_exact_rejects_unwatched :
    ¬App.ListingExact (Display.Listings.unwatched Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown :=
    congrArg (fun cells => cells[5]?) (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("clients", "1")])
  revert shown
  decide +kernel

theorem listing_exact_rejects_extra_cell :
    ¬App.ListingExact (Display.Listings.extraCell Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown := congrArg List.length (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [])
  revert shown
  decide +kernel

theorem listing_exact_rejects_blank_after :
    ¬App.ListingExact (Display.Listings.blankAfter Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 { nameCol := 1 } [("name", "ab")]
  revert shown
  decide +kernel

theorem listing_exact_rejects_padded :
    ¬App.ListingExact (Display.Listings.padded Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have shown := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 { nameCol := 3 } [("name", "a")]
  revert shown
  decide +kernel

theorem listing_exact_rejects_summed :
    ¬App.ListingExact (Display.Listings.summed Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  exact
    absurd
      ((h.2.2.2.1 (some 9) { nameCol := 1, widths := [0, 0, 0, 4] }
            [("name", "a"), ("fgdir", "x❤\uFE0Fy")]).2
        9 rfl)
      (by decide +kernel)

theorem listing_exact_rejects_parted :
    ¬App.ListingExact (Display.Listings.parted Display.listing) Display.status
        Terminal.Render.textChar App.Serve.json Selector.impl Target.impl Import.impl := by
  intro h
  have within :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 8 { nameCol := 1, widths := [0, 0, 0, 3] }
      [("name", "a"), ("fgdir", "❤\uFE0Fx")]
  revert within
  decide +kernel

theorem named_as_listed :
    App.NamedAsListed App.client Display.listing Display.status Session.impl.outcomeFields :=
  App.named_as_listed_holds

theorem named_as_listed_rejects_bare_ending :
    ¬App.NamedAsListed (App.Client.bareEndings App.client Session.impl.outcomeFields)
        Display.listing Display.status Session.impl.outcomeFields := by
  intro h
  have row := congrArg List.length (App.Named.Next.lists.inj (h.2.1 "x" .unknown))
  rw [App.Named.ending_row] at row
  simp only [List.length_cons] at row
  all_goals omega

theorem named_as_listed_rejects_unlisted_ending :
    ¬App.NamedAsListed (App.Client.unlistedEndings App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  intro h
  have row := h.2.1 "x" .unknown
  simp [App.Client.unlistedEndings] at row

theorem named_as_listed_rejects_unseen_ending :
    ¬App.NamedAsListed
        (App.Client.unseenEndings App.client Display.listing Display.status
          Session.impl.outcomeFields)
        Display.listing Display.status Session.impl.outcomeFields := by
  intro h
  have row := h.2.1 "x" .unknown
  simp [App.Client.unseenEndings, Display.listing_rowFields, Listing.rowFields_eq] at row

theorem named_as_listed_rejects_discarded :
    ¬App.NamedAsListed (App.Client.listsDiscarded App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  intro h
  have row := h.2.2.1 "x" 15
  simp [App.Client.listsDiscarded] at row

theorem named_as_listed_rejects_dismissed :
    ¬App.NamedAsListed (App.Client.listsDismissed App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  intro h
  have row := h.2.2.2.1 "x"
  simp [App.Client.listsDismissed] at row

theorem named_as_listed_rejects_held_missing :
    ¬App.NamedAsListed (App.Client.heldMissing App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  intro h
  have answer := h.2.2.2.2.2 "x"
  simp [App.Client.heldMissing] at answer

theorem named_as_listed_rejects_edited :
    ¬App.NamedAsListed (App.Client.editsListed App.client) Display.listing Display.status
        Session.impl.outcomeFields := by
  intro h
  have row := h.1 "x" [("attention", "none")]
  simp [App.Client.editsListed] at row

theorem saved_listed : App.SavedListed.of Session.store Session.impl := by
  refine
    ⟨Session.told_leaves Handoff.load fun _ _ _ h => Handoff.load_unended h, fun _ _ => rfl,
      fun record head => ?_⟩
  have row :
    Session.store.savedRow (Os.Found.ofOption record) head =
      match record.bind Session.Record.decode with
      | some (.ended outcome) =>
        if outcome.interrupts then
          (.stale, Session.outcomeFields outcome ++ Session.Record.lastsave head)
        else (.ended outcome.status.toNat, Session.outcomeFields outcome)
      | some (.saved signal) =>
        (.stale, Session.endingFields (.saved signal) ++ Session.Record.lastsave head)
      | _ => (.stale, Session.Record.lastsave head) := by
    cases record <;> rfl
  rw [row]
  unfold App.Recovery.visit Session.Record.listedFields
  generalize record.bind Session.Record.decode = r
  rcases r with _ | ((_ | outcome | _ | _))
  · exact ⟨by simp, fun _ => by simp, by simp, by simp [Session.Record.lastsave]⟩
  · exact ⟨by simp, fun _ => by simp, by simp, by simp [Session.Record.lastsave]⟩
  · cases hi : outcome.interrupts
    · exact ⟨by simp [hi], fun _ => by simp [hi], by simp [hi], by simp [hi]⟩
    · exact
        ⟨by simp [hi], fun _ => by simp [hi], by simp [hi], by simp [hi, Session.Record.lastsave]⟩
  · exact ⟨by simp, fun _ => by simp, by simp, by simp [Session.Record.lastsave]⟩
  · exact ⟨by simp, fun _ => by simp, by simp, by simp [Session.Record.lastsave]⟩

theorem saved_listed_rejects_told_running :
    ¬App.SavedListed.of (Checkpoint.Store.tellsRunning Session.store) Session.impl := by
  intro h
  have told := h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited (.exited 7)] _ rfl nofun
  have left :=
    (Session.leaves_reached (load := Handoff.load) (o := .boot (Vt.Vt.init 1 1) [] []) (pre :=
        [.childExited (.exited 7)]) (fun _ _ _ h => Handoff.load_unended h) rfl).1
  have wrong : none = some (Session.Record.ended (.exited 7), true) := told.trans left
  cases wrong

theorem saved_listed_rejects_told_kept :
    ¬App.SavedListed.of (Checkpoint.Store.tellsKept Session.store) Session.impl := by
  intro h
  have left :=
    (Session.leaves_reached (load := Handoff.load) (o := .boot (Vt.Vt.init 1 1) [] []) (pre :=
        [.stopped (.exited 0)]) (fun _ _ _ h => Handoff.load_unended h) rfl).1
  exact
    Session.kept_ne_dropped (ending := .ended (.exited 0))
      ((saved_listed.1 (.boot (Vt.Vt.init 1 1) [] []) [.stopped (.exited 0)] _ rfl nofun).trans
        left)
      ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [.stopped (.exited 0)] _ rfl nofun).trans left)

theorem saved_listed_rejects_untold_keep :
    ¬App.SavedListed.of Session.store (Machine.omits "kept" Session.impl) := by
  intro h
  have left :=
    (Session.leaves_reached (load := Handoff.load) (o := .boot (Vt.Vt.init 1 1) [] []) (pre :=
        [.stopped (.exited 0)]) (fun _ _ _ h => Handoff.load_unended h) rfl).1
  exact
    Session.kept_ne_dropped (ending := .ended (.exited 0))
      ((saved_listed.1 (.boot (Vt.Vt.init 1 1) [] []) [.stopped (.exited 0)] _ rfl nofun).trans
        left)
      ((Session.told_omits_kept _).symm.trans
        ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [.stopped (.exited 0)] _ rfl nofun).trans left))

theorem saved_listed_rejects_interrupted :
    ¬App.SavedListed.of (Checkpoint.Store.listsInterruptedEnded Session.store) Session.impl := by
  intro h
  have stale := (h.2.2 (some (Session.Record.encode (.ended (.signaled 15)))) []).1
  simp [Checkpoint.Store.listsInterruptedEnded, Session.Record.decode_encode, App.Recovery.visit,
    Session.Outcome.interrupts, Os.Found.ofOption] at stale

theorem saved_listed_rejects_bare :
    ¬App.SavedListed.of (Checkpoint.Store.listsBare Session.store) Session.impl := by
  intro h
  have fields := (h.2.2 (some (Session.Record.encode (.ended (.exited 0)))) []).2.2.2
  simp [Checkpoint.Store.listsBare, Session.Record.decode_encode, Session.Record.listedFields,
    Os.Found.ofOption, Session.outcomeFields, App.Recovery.visit,
    Session.Outcome.interrupts] at fields

theorem saved_listed_rejects_failed :
    ¬App.SavedListed.of (Checkpoint.Store.listsFailedAsMissing Session.store) Session.impl := by
  intro h
  have row := h.2.1 "" []
  simp [Checkpoint.Store.listsFailedAsMissing, Session.store, Session.Record.savedRow] at row

theorem saved_listed_rejects_undated :
    ¬App.SavedListed.of (Checkpoint.Store.listsUndated Session.store) Session.impl := by
  intro h
  have dated := Checkpoint.askedOf_saveBytes ⟨Vt.Vt.init 1 1, "", [], some 5⟩ (by decide)
  have fields :=
    (h.2.2 none (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], some 5⟩).data.toList).2.2.2
  simp [Checkpoint.Store.listsUndated, Os.Found.ofOption, Session.Record.savedRow,
    Session.Record.lastsave, Session.Record.listedFields, App.Recovery.visit, dated,
    Checkpoint.askedOf_unheaded (b := []) rfl] at fields

theorem saved_listed_rejects_ended_dated :
    ¬App.SavedListed.of (Checkpoint.Store.listsEndedDated Session.store) Session.impl := by
  intro h
  have dated := Checkpoint.askedOf_saveBytes ⟨Vt.Vt.init 1 1, "", [], some 5⟩ (by decide)
  have fields :=
    (h.2.2 (some (Session.Record.encode (.ended (.exited 0))))
        (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], some 5⟩).data.toList).2.2.2
  simp [Checkpoint.Store.listsEndedDated, Session.Record.decode_encode, Os.Found.ofOption,
    Session.Record.savedRow, Session.Record.listedFields, App.Recovery.visit,
    Session.Outcome.interrupts, dated] at fields

theorem kept_alike : App.KeptAlike App.client Session.process := App.kept_alike_holds

theorem kept_alike_rejects_saved_outlives_save :
    ¬App.KeptAlike (App.Client.savedOutlivesSave App.client) Session.process := by
  intro h
  have kept := h.1 (some (Session.Record.encode (.saved 15))) false false false
  simp [App.Client.savedOutlivesSave, App.Kept.of, Session.Record.decode_encode] at kept

theorem kept_alike_rejects_unseen_as_save :
    ¬App.KeptAlike (App.Client.unseenAsSave App.client) Session.process := by
  intro h
  have kept := h.1 (some (Session.Record.encode (.ended (.exited 0)))) true false false
  simp [App.Client.unseenAsSave, App.Kept.of, Session.Record.decode_encode] at kept

theorem kept_alike_rejects_final_unread :
    ¬App.KeptAlike (App.Client.finalUnread App.client) Session.process := by
  intro h
  have kept := h.1 none false true false
  simp [App.Client.finalUnread, App.Kept.of] at kept

theorem kept_alike_rejects_save_record_kept :
    ¬App.KeptAlike (App.Client.keepsSaveRecord App.client) Session.process := by
  intro h
  have discarded := h.2.1 none
  simp [App.Client.keepsSaveRecord] at discarded

theorem kept_alike_rejects_unseen_dismissed :
    ¬App.KeptAlike (App.Client.dismissesUnseen App.client) Session.process := by
  intro h
  have discarded := h.2.2.1 .unknown
  simp [App.Client.dismissesUnseen] at discarded

theorem kept_alike_rejects_screen_dismissed :
    ¬App.KeptAlike (App.Client.dismissesScreen App.client) Session.process := by
  intro h
  have discarded := h.2.2.2.1 .unknown
  simp [App.Client.dismissesScreen] at discarded

theorem kept_alike_rejects_ending_kept :
    ¬App.KeptAlike (App.Client.keepsEnding App.client) Session.process := by
  intro h
  have discarded := h.2.2.2.2.1 .unknown
  simp [App.Client.keepsEnding] at discarded

theorem kept_alike_rejects_pane_kept :
    ¬App.KeptAlike (App.Client.keepsPane App.client) Session.process := by
  intro h
  have discarded := h.2.2.2.2.2.1
  simp [App.Client.keepsPane] at discarded

theorem kept_alike_rejects_nothing_dismissed :
    ¬App.KeptAlike (App.Client.dismissesNothing App.client) Session.process := by
  intro h
  have discarded := h.2.2.2.2.2.2.1 false
  simp [App.Client.dismissesNothing] at discarded

theorem kept_alike_rejects_resumes_fresh :
    ¬App.KeptAlike App.client (Process.resumesFresh Session.process) := by
  intro h
  have resumed :=
    (h.2.2.2.2.2.2.2.1 none false false false).1 ((App.process_resumes_nobody true).2 rfl)
  simp [App.Kept.of, App.Kill.discard] at resumed

theorem kept_alike_rejects_checkpoint_only :
    ¬App.KeptAlike (App.Client.checkpointOnly App.client) Session.process := by
  intro h
  have shown := h.2.2.2.2.2.2.2.2.1 none none (some ByteArray.empty) false
  simp [App.Client.checkpointOnly, App.Capture.shows_exact, App.Kept.of, App.Kill.discard,
    Os.Found.ofOption] at shown

theorem kept_alike_rejects_waits_on_dismissed :
    ¬App.KeptAlike (App.Client.waitsOnDismissed App.client) Session.process := by
  intro h
  have told :=
    h.2.2.2.2.2.2.2.2.2.1 (some (Session.Record.encode .dismissed)) false false false none none 0
  simp [App.Client.waitsOnDismissed, App.Kept.of, App.Kept.answer, App.Kill.discard,
    App.Wait.Next.told, Session.Record.decode_encode] at told

theorem kept_alike_rejects_lists_dismissed :
    ¬App.KeptAlike (App.Client.listsDismissed App.client) Session.process := by
  intro h
  have named := h.2.2.2.2.2.2.2.2.2.2 "w" (some (Session.Record.encode .dismissed)) false
  simp [App.Client.listsDismissed, App.Kept.of, App.Kept.answer, App.Kill.discard,
    Session.Record.decode_encode] at named

theorem chooser_explicit :
    Selector.Picker.Explicit Selector.impl Display.listing (Leeway.search · ·) :=
  Selector.Picker.explicit_holds

theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit (Selector.Machine.fixed Selector.impl) Display.listing
        (Leeway.search · ·) := by
  intro h
  exact absurd ((h.1 true [] _ rfl).1 .accept "s" rfl) (by simp [Selector.Picker.opening])

theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit (Selector.Machine.createsEmpty Selector.impl)
        Display.listing (Leeway.search · ·) := fun h =>
  ((h.1 true [] _ rfl).2.1 .accept "" rfl).2.2.2.1 rfl

theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit (Selector.Machine.createsAny Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.createsAny_not_explicit Display.listing _

theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Machine.eofCancels Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.eofCancels_not_explicit Display.listing _

theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelling Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have up := (h.1 true [] _ rfl).2.2.2.1 .up
  simp [Selector.Machine.cancelling] at up

theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Machine.clamped Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.clamped_not_explicit Display.listing _

theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit (Selector.Machine.queryLength Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  exact
    absurd ((h.1 true [] _ rfl).2.2.2.2.2.1.2 'a')
      (by simp [Selector.Machine.queryLength, Selector.Picker.opening])

theorem chooser_explicit_rejects_cursor_count :
    ¬Selector.Picker.Explicit (Selector.Machine.cursorCount Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.cursorCount_not_explicit Display.listing

theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.impl (Display.Listings.shortHidden Display.listing) (Leeway.search · ·) := by
  intro h
  exact absurd (h.2.1 []) (by simp [Display.Listings.shortHidden])

theorem chooser_explicit_rejects_cancel_accepts :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelAccepts Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have created :
    (Selector.Machine.cancelAccepts Selector.impl).step (Selector.Picker.opening true) .cancel =
      .create "main" := by
    cbv
  exact absurd ((h.1 true [] _ rfl).2.1 .cancel "main" created).1 (by simp)

theorem chooser_explicit_rejects_folded :
    ¬Selector.Picker.Explicit (Selector.Machine.createsFolded Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.createsFolded_not_explicit Display.listing _

theorem chooser_explicit_rejects_unmatched :
    ¬Selector.Picker.Explicit (Selector.Machine.createsUnmatched Selector.impl)
        Display.listing (Leeway.search · ·) := by
  intro h
  have reached :
    Selector.Picker.visit (Selector.Machine.createsUnmatched Selector.impl).step
        Selector.Picker.enter Selector.Picker.relist (Selector.Picker.opening true)
        [.key (.text ' ')] =
      .stay { candidates := [], query := " ", allowCreate := true } := by
    cbv
  have created :
    (Selector.Machine.createsUnmatched Selector.impl).step
        { candidates := [], query := " ", allowCreate := true } .accept =
      .create " " := by
    cbv
  have named := ((h.1 true _ _ reached).2.1 .accept " " created).2.2.2.2
  have head : (" ".splitOn "@").headD "" = " " := by cbv
  rw [head] at named
  have refused : Target.Name.accept " " = none := by cbv
  rw [(Target.Name.accept_eq_some_iff " " " ").mpr ⟨rfl, named⟩] at refused
  cases refused

theorem chooser_explicit_rejects_up_stops :
    ¬Selector.Picker.Explicit (Selector.Machine.upStops Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have two :
    (Selector.Picker.items { candidates := ["a", "b"], allowCreate := false }).length = 2 := by
    cbv
  have rows (i : Nat) :
    (∃ next,
        (Selector.Machine.upStops Selector.impl).step
            { ({ candidates := ["a", "b"], allowCreate := false } : Selector.Picker.State) with
              cursor := i }
            .accept =
          .stay next) ↔
      2 ≤ i := by
    rw [← two]
    exact Selector.Picker.accept_stays_iff { candidates := ["a", "b"], allowCreate := false } i
  have up :=
    ((h.1 false [.enter [] none ["a", "b"] []] { candidates := ["a", "b"], allowCreate := false }
            rfl).2.2.2.2.1
        2 1 rows (Or.inl (by decide))).2
  simp [Selector.Machine.upStops, Selector.Picker.press] at up

theorem chooser_explicit_rejects_inert :
    ¬Selector.Picker.Explicit (Selector.Machine.inert Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have cancel := (h.1 true [] _ rfl).2.2.2.2.2.2 .cancel
  simp [Selector.Machine.inert, Selector.Picker.inert, Selector.Picker.onKey] at cancel

theorem chooser_explicit_rejects_deaf :
    ¬Selector.Picker.Explicit (Selector.Machine.deaf Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have typed :=
    ((h.1 true [] _ rfl).2.2.2.2.2.2 (.text 'a')).trans (Selector.Picker.step_onKey _ _).symm
  have read :
    Selector.Picker.step (Selector.Picker.opening true) (.text 'a') =
      .stay { Selector.Picker.opening true with query := "a" } := by
    cbv
  rw [read] at typed
  exact
    absurd (congrArg Selector.Picker.State.query (Selector.Picker.Outcome.stay.inj typed))
      (by decide)

theorem chooser_explicit_rejects_keeps_screen :
    ¬Selector.Picker.Explicit (Selector.Machine.keepsScreen Selector.impl) Display.listing (Leeway.search · ·) :=
  fun h => absurd h.2.2.2.1 (by decide +kernel)

theorem chooser_explicit_rejects_draws_over :
    ¬Selector.Picker.Explicit (Selector.Machine.drawsOver Selector.impl) Display.listing (Leeway.search · ·) := fun h =>
  absurd h.2.2.1 (by decide +kernel)

theorem chooser_explicit_rejects_zero_region :
    ¬Selector.Picker.Explicit (Selector.Machine.zeroRegion Selector.impl) Display.listing (Leeway.search · ·) :=
  fun h => absurd h.2.2.1 (by decide +kernel)

theorem chooser_explicit_rejects_without_unlink :
    ¬Selector.Picker.Explicit (Selector.Machine.takesWithout .link Selector.impl) Display.listing (Leeway.search · ·) :=
  fun h => absurd h.2.2.1 (by decide +kernel)

theorem chooser_explicit_rejects_without_margins :
    ¬Selector.Picker.Explicit (Selector.Machine.takesWithout .margins Selector.impl)
        Display.listing (Leeway.search · ·) := fun h =>
  absurd h.2.2.1 (by decide +kernel)

theorem chooser_explicit_rejects_unbound :
    ¬Selector.Picker.Explicit (Selector.Machine.unbound Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have pressed : (none : Option Selector.Key) = some .accept := congrFun h.2.2.2.2.1 .enter
  simp at pressed

theorem chooser_explicit_rejects_ctrl_c_accepts :
    ¬Selector.Picker.Explicit (Selector.Machine.ctrlCAccepts Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have pressed : some Selector.Key.accept = some .cancel := congrFun h.2.2.2.2.1 (.control 3)
  simp at pressed

theorem chooser_explicit_rejects_ctrl_d_cancels :
    ¬Selector.Picker.Explicit (Selector.Machine.ctrlDCancels Selector.impl) Display.listing (Leeway.search · ·) := by
  intro h
  have pressed : some Selector.Key.cancel = some .deleteCharEof := congrFun h.2.2.2.2.1 (.control 4)
  simp at pressed

theorem chooser_explicit_rejects_fails_partial :
    ¬Selector.Picker.Explicit (Selector.Machine.failsPartial Selector.impl) Display.listing (Leeway.search · ·) :=
  fun h => absurd (h.2.2.2.2.2.1 true 1) (by decide +kernel)

theorem chooser_explicit_rejects_takes_any :
    ¬Selector.Picker.Explicit (Selector.Machine.takesAny Selector.impl) Display.listing (Leeway.search · ·) := fun h =>
  absurd (h.2.2.2.2.2.1 false 125) (by decide +kernel)

theorem chooser_explicit_rejects_creates_last :
    ¬Selector.Picker.Explicit (Selector.Machine.createsLast Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.createsLast_not_explicit Display.listing

theorem chooser_explicit_rejects_exact_only :
    ¬Selector.Picker.Explicit (Selector.Machine.exactOnly Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.exactOnly_not_explicit Display.listing

theorem chooser_explicit_rejects_unranked :
    ¬Selector.Picker.Explicit (Selector.Machine.listsUnranked Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.listsUnranked_not_explicit Display.listing

theorem chooser_explicit_rejects_describes_none :
    ¬Selector.Picker.Explicit (Selector.Machine.describesNone Selector.impl) Display.listing (Leeway.search · ·) :=
  Selector.Picker.describesNone_not_explicit Display.listing _

theorem chooser_keys : Terminal.Keys.Quiets Selector.impl.enterAnsi := by
  rw [Selector.Picker.explicit_holds.enterAnsi_takeover]
  intro k
  have shown :
    Terminal.Keys.effect (.csi true [1049] [] 0x68) = fun k => { k with onAlt := true } :=
    Terminal.Keys.effect_screen true
  rw [(Terminal.Keys.acts_writes (ws := Selector.Picker.takeover) (by decide)).after_eq k]
  rcases k with ⟨main, alt, onAlt, level, resource⟩
  cases onAlt <;>
    simp [Selector.Picker.takeover, Selector.Picker.canvas, Terminal.Render.inputQuiet,
      Terminal.Render.inputOff, Terminal.Keys.quiet, Terminal.Keys.effect_mode,
      Terminal.Keys.effect_esc, Terminal.Keys.effect_reset, Terminal.Keys.effect_pop,
      Terminal.Keys.effect_plain, Terminal.Keys.effect_control, Terminal.Keys.effect_unlink, shown,
      Terminal.Keys.screenMode, Terminal.Keys.State.onShown, Terminal.Keys.Legacy,
      Terminal.Keys.State.stack, Terminal.Keys.top_pop99]

theorem chooser_keys_rejects_modify_kept :
    ¬Terminal.Keys.Quiets (Selector.Machine.modifyKept Selector.impl).enterAnsi := fun h =>
  absurd (h ⟨.empty, .empty, false, 2, 0⟩).1.2 (by decide +kernel)

theorem chooser_keys_rejects_taken_flags_kept :
    ¬Terminal.Keys.Quiets (Selector.Machine.takenFlagsKept Selector.impl).enterAnsi := fun h =>
  absurd (h ⟨⟨[1], by decide⟩, .empty, false, 0, 0⟩).2.1 (by decide +kernel)

theorem chooser_keys_rejects_shown_flags_kept :
    ¬Terminal.Keys.Quiets (Selector.Machine.shownFlagsKept Selector.impl).enterAnsi := fun h =>
  absurd (h ⟨.empty, ⟨[1], by decide⟩, false, 0, 0⟩).1.1 (by decide +kernel)

end Linger
