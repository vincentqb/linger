module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong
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
public import Linger.App.CoreSpec.Session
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
import all Linger.App.Proofs.Views
import all Linger.App.Proofs.Status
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
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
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
import all Linger.App.Proofs.Listing
import all Terminal.Proofs.Render.Ends
import all Linger.Selector.CoreCode.Picker
import all Input.CoreCode
import Std.Data.String.ToNat

/-! # Part 11 of `Challenge.lean`, views: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem status_declared : App.StatusDeclared Display.status Display.listing :=
  App.status_declared_holds

theorem status_declared_rejects_idle :
    ¬App.StatusDeclared (Display.Statuses.allIdle Display.status) Display.listing := by
  -- a classifier that reads every row idle reads one whose daemon did not answer as idle
  intro h
  exact absurd ((h.1 { known := false } ⟨.none, .unknown⟩).mpr ⟨⟨rfl, rfl⟩, rfl⟩) (by decide)

theorem status_declared_rejects_lumped :
    ¬App.StatusDeclared (Display.Statuses.lumped Display.status) Display.listing := by
  -- the rule before asks never reads a bell or a notification since the last look as asking
  intro h
  have := (App.StatusDeclared.attention_iff h { asks := true } .asked).mpr rfl
  revert this
  decide

theorem status_declared_rejects_single :
    ¬App.StatusDeclared (Display.Statuses.single Display.status) Display.listing := by
  -- one glyph hides a running program's work behind its ask
  intro h
  exact
    absurd
      (App.StatusDeclared.state_independent h { running := true } { running := true, asks := true }
        rfl rfl rfl rfl rfl)
      (by decide)

theorem status_declared_rejects_unknown_icon :
    ¬App.StatusDeclared (Display.Statuses.unknownIcon Display.status) Display.listing := by
  -- one icon for every state
  intro h
  cases (h.2.2.1 .unknown .idle).mp rfl

theorem status_declared_rejects_count :
    ¬App.StatusDeclared (Display.Statuses.counting Display.status) Display.listing := by
  -- a count of every attention, the blank among them, is no summary of the asks and the unread
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.1 []) (by simp [Display.Statuses.counting])

theorem status_declared_rejects_unknown_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.unknownRows Display.listing) := by
  -- a listing that reads every row unknown reads a saved session's ending as nothing
  intro h
  exact
    absurd (h.2.2.2.2.2.2.2.2.2.2.1 0 default).1
      (by simp [Display.Listings.unknownRows, Status.Is, Status.Attention.Is])

theorem status_declared_rejects_idle_rows :
    ¬App.StatusDeclared Display.status (Display.Listings.idleRows Display.listing) := by
  -- a listing that reads every row idle reads a daemon that sent nothing as idle, not `?`
  intro h
  exact absurd h.2.2.2.2.2.2.2.2.2.2.2 (by simp [Display.Listings.idleRows])

theorem status_declared_rejects_swapped_icons :
    ¬App.StatusDeclared (Display.Statuses.swappedIcons Display.status) Display.listing := by
  -- a ballot X for a program that exited 0, under a legend that says so
  intro h
  exact absurd (h.2.2.2.1 .exitedOk '✓' (by decide)) (by decide)

theorem status_declared_rejects_swapped_words :
    ¬App.StatusDeclared (Display.Statuses.swappedWords Display.status) Display.listing := by
  -- a legend that tells the check mark with a failure's words
  intro h
  obtain ⟨marks, states, legend, -, -, one, -⟩ := h.2.2.2.2.2.2.2.2.1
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

theorem status_declared_rejects_one_mark :
    ¬App.StatusDeclared (Display.Statuses.oneMark Display.status) Display.listing := by
  -- a bell marked with the dot of new lines
  intro h
  exact absurd ((h.2.1 .asked .unread).mp rfl) (by decide)

theorem status_declared_rejects_blank_idle :
    ¬App.StatusDeclared (Display.Statuses.blankIdle Display.status) Display.listing := by
  -- a quiet session's blank state column, the blank of no news
  intro h
  exact h.2.2.2.2.1 .none .idle rfl

theorem status_declared_rejects_dash :
    ¬App.StatusDeclared (Display.Statuses.dashNone Display.status) Display.listing := by
  -- a dash for no news
  intro h
  exact absurd h.2.2.2.2.2.1 (by decide)

theorem status_declared_rejects_paused_unknown :
    ¬App.StatusDeclared (Display.Statuses.pausedUnknown Display.status) Display.listing := by
  -- `paused` read back as no answer
  intro h
  exact absurd (h.2.2.2.2.2.2.1 .paused) (by decide)

theorem status_declared_rejects_unread_none :
    ¬App.StatusDeclared (Display.Statuses.unreadNone Display.status) Display.listing := by
  -- `unread` read back as no news
  intro h
  exact absurd (h.2.2.2.2.2.2.2.1 .unread) (by decide)

theorem status_declared_rejects_ended_ok :
    ¬App.StatusDeclared Display.status (Display.Listings.endedOk Display.listing) := by
  -- a program that ended with status 1 read as one that exited 0
  intro h
  have failed := (h.2.2.2.2.2.2.2.2.2.2.1 1 default).1.2
  simp [Display.Listings.endedOk, Display.listing, Listing.rowStatus, Status.classify,
    Status.stateOf, Status.State.Is] at failed

theorem status_declared_rejects_peer_live :
    ¬App.StatusDeclared Display.status (Display.Listings.peerLive Display.listing) := by
  -- a session a host lists as saved read as idle, with a daemon
  intro h
  obtain ⟨o, -, down, is⟩ := (h.2.2.2.2.2.2.2.2.2.2.1 0 ⟨.none, .idle⟩).2.1
  simp [Display.Listings.peerLive, Display.listing, Listing.rowStatus, Display.status,
    Status.attentionName, Status.name, Status.ofName, Status.ofAttentionName, Status.Is,
    Status.State.Is, Status.Attention.Is] at is
  simp_all

theorem status_declared_rejects_remote_saved :
    ¬App.StatusDeclared Display.status (Display.Listings.remoteSaved Display.listing) := by
  -- a program a host says exited 0 read as one a resume runs again
  intro h
  exact absurd ((h.2.2.2.2.2.2.2.2.2.2.1 0 ⟨.none, .exitedOk⟩).2.2 (Or.inl rfl)) (by decide)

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
      Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  App.views_stable_holds

private theorem views_stable_rejects_resort_parts :
    ¬App.ViewsStable (Selector.Machine.resorting Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit lists `a` and `b`, then lists them again as `b` and `a`, unsorted
  intro h
  have kept := (h.1 false [.relist false ["a", "b"] []] _ rfl false ["b", "a"] []).1
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_resort_parts

private theorem views_stable_rejects_top_parts :
    ¬App.ViewsStable (Selector.Machine.toTop Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit that returns to `b` among `a` and `b` would land on `a`
  intro h
  have chosen := (h.2.1 false [] _ rfl [] (some "b") ["a", "b"] []).2.2.2.2.1 "b" rfl rfl (by simp)
  exact absurd chosen (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_top_parts

private theorem views_stable_rejects_full_parts :
    ¬App.ViewsStable (Selector.Machine.repaintsAll Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- two equal frames would cost the full repaint's clear, where the update writes nothing
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 1 1
  have bound :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) false false
        false false false false none none (Vt.Vt.init 1 1)
        ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
          decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩).2.2
  have zero : ∀ n, (List.replicate n (0 : Nat)).sum = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]
  simp only [Selector.Machine.repaintsAll, ↓reduceIte, List.map_const', zero, List.length_append,
    List.length_cons, List.length_nil] at bound
  omega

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_full_parts

private theorem views_stable_rejects_polling_parts :
    ¬App.ViewsStable (Selector.Machine.polling Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a chooser that fetched remote rows for every listing would fetch them for its second
  intro h
  have second := (h.2.2.2.1 [.list]).mp rfl
  simp at second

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_polling_parts

private theorem views_stable_rejects_unheld_parts :
    ¬App.ViewsStable (Selector.Machine.unheld Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- `s`, shown idle, then listed live with no answer, would show no answer for the idle row it
  -- showed
  intro h
  have shown :=
    congrArg Selector.Picker.Snapshot.records
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        { candidates := ["s"], records := [[("name", "s"), ("status", "idle")]] }
        { candidates := ["s"], records := [[("name", "s"), ("state", "live")]] } fun _ => default)
  exact absurd shown (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_unheld_parts

private theorem views_stable_rejects_window_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step
        (Seen.windowed Session.infoFields State.seen) Display.listing := by
  -- by the window, a program that wrote reads working once a tick records when
  intro h
  have := congrArg Seen.running (h.2.2.2.2.1 Session.wroteUnticked [0])
  simp only [List.map_cons, List.map_nil, Session.trace] at this
  rw [Session.windowed_ticked, Session.windowed_unticked] at this
  cases this

theorem views_stable_rejects_window :
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount (Session.Machine.windowed Session.impl) Display.listing :=
  views_stable_rejects_window_parts

private theorem views_stable_rejects_first_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.summaryFirst Display.listing) := by
  intro h
  exact absurd (h.2.2.2.2.2.1 "" "" "x" 0) (by decide)

theorem views_stable_rejects_first :
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.summaryFirst Display.listing) :=
  views_stable_rejects_first_parts

private theorem views_stable_rejects_every_sample_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.everySample Display.listing) := by
  -- `b`'s ask, known already, would be told again
  intro h
  have told :=
    ((h.2.2.2.2.2.2.1 0 [("b", 1)] [("b", some 1)] "a" "b").1).mp
      (by simp [Display.Listings.everySample, Alert.everySample])
  obtain ⟨_, start, current, _, newer⟩ := told
  simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq, true_and] at current
  have := newer 1 (by simp)
  omega

theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.everySample Display.listing) :=
  views_stable_rejects_every_sample_parts

private theorem views_stable_rejects_self_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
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
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.withSelf Display.listing) :=
  views_stable_rejects_self_parts

private theorem views_stable_rejects_before_attach_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.beforeAttach Display.listing) := by
  -- `b`'s ask, which began before the attach, would be told
  intro h
  have told :=
    ((h.2.2.2.2.2.2.1 1 [] [("b", some 0)] "a" "b").1).mp
      (by simp [Display.Listings.beforeAttach, Alert.beforeAttach])
  obtain ⟨_, start, current, after, _⟩ := told
  simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq, true_and] at current
  omega

theorem views_stable_rejects_before_attach :
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.beforeAttach Display.listing) :=
  views_stable_rejects_before_attach_parts

private theorem views_stable_rejects_arrival_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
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
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.arrival Display.listing) :=
  views_stable_rejects_arrival_parts

private theorem views_stable_rejects_activity_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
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
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.byActivity Display.listing) :=
  views_stable_rejects_activity_parts

private theorem views_stable_rejects_done_above_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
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
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.doneAboveLive Display.listing) :=
  views_stable_rejects_done_above_parts

private theorem views_stable_rejects_ended_above_saved_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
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
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.endedAboveSaved Display.listing) :=
  views_stable_rejects_ended_above_saved_parts

private theorem views_stable_rejects_none_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.unordered Display.listing) := by
  intro h
  exact
    absurd ((h.2.2.2.2.2.2.2.2.2.2.2.1 "a" "b" "a").2.2 (by decide))
      (by simp [Display.Listings.unordered])

theorem views_stable_rejects_none :
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.unordered Display.listing) :=
  views_stable_rejects_none_parts

private theorem views_stable_rejects_lexicographic_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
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
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.lexicographic Display.listing) :=
  views_stable_rejects_lexicographic_parts

private theorem views_stable_rejects_relist_clears_parts :
    ¬App.ViewsStable (Selector.Machine.relistClears Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit with `a` typed would lose it when it lists again
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have typed :
      Selector.Picker.visit Selector.Picker.step Selector.Picker.enter
          (Selector.Machine.relistClears Selector.impl).relist (Selector.Picker.opening false)
          [.key (.text 'a')] =
        .stay { Selector.Picker.opening false with query := "".push 'a', cursor := 0 } := by
    simp [Selector.Picker.visit, Selector.Picker.step, printable, Selector.Picker.opening,
      Selector.Picker.maxQueryLength]
  have kept := (h.1 false [.key (.text 'a')] _ typed false [] []).2.1
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_relist_clears_parts

private theorem views_stable_rejects_stale_descriptions_parts :
    ¬App.ViewsStable (Selector.Machine.staleDescriptions Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit that lists `a` again, now described as `x`, would keep no description
  intro h
  have taken := (h.1 false [] _ rfl false ["a"] [("a", "x")]).2.2.1
  exact absurd taken (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_stale_descriptions_parts

private theorem views_stable_rejects_listed_order_parts :
    ¬App.ViewsStable (Selector.Machine.listedOrder Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a view that showed `b` above `a` would enter with `a` above `b`, as listed
  intro h
  have kept := (h.2.1 false [] _ rfl ["b", "a"] none ["a", "b"] []).1
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_listed_order_parts

private theorem views_stable_rejects_enter_clears_parts :
    ¬App.ViewsStable (Selector.Machine.enterClears Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- `a` typed before the first listing would be lost when it comes
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have typed :
      Selector.Picker.visit Selector.Picker.step
          (Selector.Machine.enterClears Selector.impl).enter Selector.Picker.relist
          (Selector.Picker.opening false) [.key (.text 'a')] =
        .stay { Selector.Picker.opening false with query := "".push 'a', cursor := 0 } := by
    simp [Selector.Picker.visit, Selector.Picker.step, printable, Selector.Picker.opening,
      Selector.Picker.maxQueryLength]
  have kept := (h.2.1 false [.key (.text 'a')] _ typed [] none [] []).2.1
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_enter_clears_parts

private theorem views_stable_rejects_focus_always_parts :
    ¬App.ViewsStable (Selector.Machine.focusAlways Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- with `a` typed, a visit that returns to `b` among `a` and `b` would land on `b`
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have typed :
      Selector.Picker.visit Selector.Picker.step
          (Selector.Machine.focusAlways Selector.impl).enter Selector.Picker.relist
          (Selector.Picker.opening false) [.key (.text 'a')] =
        .stay { Selector.Picker.opening false with query := "".push 'a', cursor := 0 } := by
    simp [Selector.Picker.visit, Selector.Picker.step, printable, Selector.Picker.opening,
      Selector.Picker.maxQueryLength]
  have top :=
    (h.2.1 false [.key (.text 'a')] _ typed [] (some "b") ["a", "b"] []).2.2.2.2.2
      (fun _ _ empty => absurd empty (by decide))
  exact absurd top (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_focus_always_parts

private theorem views_stable_rejects_self_update_parts :
    ¬App.ViewsStable (Selector.Machine.selfUpdate Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- over the frame of a listing still loading, an update to the loaded frame would leave the
  -- terminal as it was
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 2 1
  have brought :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) false false
          false true false false none none (Vt.Vt.init 2 1)
          ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩).1
      0 (by decide +kernel)
  have loading :
      Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) false false false
          none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
        [27, 91, 48, 109, 27, 91, 72, 27, 91, 48, 59, 50, 109, 32, 27, 91, 48, 109, 32] := by
    cbv
  have loaded :
      Selector.impl.frame (Selector.Picker.opening true) {} (fun _ => default) true false false
          none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount =
        [27, 91, 48, 109, 27, 91, 72, 27, 91, 48, 59, 55, 109, 32, 27, 91, 48, 109, 32] := by
    cbv
  have same :
      ∀ (y : Nat) (rows : List (List UInt8)), Selector.Picker.updateFrom y rows rows = [] := by
    intro y rows
    induction rows generalizing y with
    | nil => rfl
    | cons row rest ih => simp [Selector.Picker.updateFrom, ih]
  simp only [Selector.Machine.selfUpdate, loading, loaded] at brought
  rw [show Selector.impl.update = Selector.Picker.update from rfl, Selector.Picker.update, same]
    at brought
  exact absurd brought (by decide +kernel)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_self_update_parts

private theorem views_stable_rejects_forgets_frame_parts :
    ¬App.ViewsStable (Selector.Machine.forgetsFrame Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- an update between two equal frames would paint their row again over a blank terminal
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 2 1
  have kept :=
    (h.2.2.1 true [] _ rfl true [] _ rfl {} {} (fun _ => default) (fun _ => default) true false
          false true false false none none (Vt.Vt.init 2 1)
          ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
            decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩).2.1
      0 (by decide +kernel) rfl
  have painted :
      Selector.impl.update []
          (Selector.impl.frameRows (Selector.Picker.opening true) {} (fun _ => default) true false
            false none (Vt.Vt.init 2 1).colCount (Vt.Vt.init 2 1).rowCount) =
        [27, 91, 49, 59, 49, 72, 27, 91, 48, 109, 27, 91, 48, 59, 55, 109, 32, 27, 91, 48, 109,
          32] := by
    cbv
  simp only [Selector.Machine.forgetsFrame, painted] at kept
  exact absurd kept (by decide +kernel)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_forgets_frame_parts

private theorem views_stable_rejects_anew_twice_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.anewTwice Display.listing) := by
  -- `a`, asking anew after an ask known, would be named twice
  intro h
  have once := (h.2.2.2.2.2.2.1 0 [("a", 1)] [("a", some 2)] "" "a").2 (by decide)
  exact absurd once (by decide)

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
        (Display.Listings.anewTwice Display.listing) :=
  views_stable_rejects_anew_twice_parts

private theorem views_stable_rejects_drops_unknown_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.dropsUnknown Display.listing) := by
  -- a row with no answer would be dropped
  intro h
  have kept :=
    (h.2.2.2.2.2.2.2.1 (α := Status.Status) id [⟨.none, .unknown⟩]).1
  exact absurd kept (by decide)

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
        (Display.Listings.dropsUnknown Display.listing) :=
  views_stable_rejects_drops_unknown_parts

private theorem views_stable_rejects_reflexive_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.reflexiveBefore Display.listing) := by
  -- `a` would come before itself
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 "a" "a" "a").1 (by decide)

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
        (Display.Listings.reflexiveBefore Display.listing) :=
  views_stable_rejects_reflexive_parts

private theorem views_stable_rejects_length_first_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.lengthFirst Display.listing) := by
  -- `z` before `aa` by length and `aa` before `b` by name, but not `z` before `b`
  intro h
  have chained :=
    (h.2.2.2.2.2.2.2.2.2.2.2.1 "z" "aa" "b").2.1 (by decide +kernel) (by decide +kernel)
  exact absurd chained (by decide +kernel)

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
        (Display.Listings.lengthFirst Display.listing) :=
  views_stable_rejects_length_first_parts

private theorem views_stable_rejects_relist_top_parts :
    ¬App.ViewsStable (Selector.Machine.relistsTop Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- on the second of two rows, a listing of the same rows would put the cursor on the first
  intro h
  have kept :=
    (h.1 false [.enter [] none ["a", "b"] [], .key .down]
        { candidates := ["a", "b"], cursor := 1, allowCreate := false } rfl false ["a", "b"]
        []).2.2.2.2
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_relist_top_parts

private theorem views_stable_rejects_silent_notice_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.silentNotice Display.listing) := by
  -- a bell of `a` would reach no desktop
  intro h
  have told := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a" ""
  revert told
  simp [Display.Listings.silentNotice, Display.Piece.bytes]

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
        (Display.Listings.silentNotice Display.listing) :=
  views_stable_rejects_silent_notice_parts

private theorem views_stable_rejects_titleless_parts :
    ¬App.ViewsStable Selector.impl
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        (Display.Listings.titleless Display.listing) := by
  -- the title of a quiet session `a` would be empty
  intro h
  have titled := congrArg String.length (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 "a" "" "" 10)
  revert titled
  simp only [Display.Listings.titleless, Display.Title.composed, Name.shown,
    String.length_append, String.length_ofList, List.length_map]
  decide +kernel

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
        (Display.Listings.titleless Display.listing) :=
  views_stable_rejects_titleless_parts

private theorem views_stable_rejects_relists_read_only_parts :
    ¬App.ViewsStable (Selector.Machine.relistsReadOnly Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit that offers creation would stop offering it when it lists again
  intro h
  have kept := (h.1 true [] _ rfl false [] []).2.2.2.1
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_relists_read_only_parts

private theorem views_stable_rejects_undescribed_parts :
    ¬App.ViewsStable (Selector.Machine.undescribed Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit whose first listing describes `a` as `x` would keep no description
  intro h
  have taken := (h.2.1 true [] _ rfl [] none ["a"] [("a", "x")]).2.2.1
  exact absurd taken (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_undescribed_parts

private theorem views_stable_rejects_enters_read_only_parts :
    ¬App.ViewsStable (Selector.Machine.entersReadOnly Selector.impl)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.step State.seen
        Display.listing := by
  -- a visit that offers creation would stop offering it when its first listing comes
  intro h
  have kept := (h.2.1 true [] _ rfl [] none [] []).2.2.2.1
  exact absurd kept (by decide)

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
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl Display.listing :=
  views_stable_rejects_enters_read_only_parts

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
      Terminal.Vt.charWidth :=
  Selector.Picker.shows_holds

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
  -- before the first listing, a terminal four columns wide and one row tall would stay blank
  -- where linger's frame shows `  L`, the start of `  Loading sessions…`
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 1
  have shown :=
    h { candidates := [] } {} (fun _ => default) false false false none (Vt.Vt.init 4 1)
      ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  revert shown
  decide +kernel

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
  -- with `a` typed, on a terminal eight columns wide and two rows tall, the query line would show
  -- `  › Fin`, the start of an empty query's placeholder, where linger's frame shows `  › a 0`
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 8 2
  have wrong :=
    h { candidates := [], query := "a" } {} (fun _ => default) true false false none
      (Vt.Vt.init 8 2)
      ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have empty :=
    Selector.Picker.shows_holds { candidates := [] } {} (fun _ => default) true false false none
      (Vt.Vt.init 8 2)
      ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      0 (by decide +kernel)
  have same := wrong.symm.trans empty
  revert same
  decide +kernel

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
  -- with the cursor on the second of two rows, on a terminal four columns wide and eight rows
  -- tall, that row would show `   `, as linger's frame does with the cursor on the first row,
  -- where linger's frame marks it `  ▸`
  intro h
  have init :=
    Vt.Live.init (init := Vt.Vt.init) (feed := Vt.Vt.feed) (resize := Vt.Vt.resize) (quiesce :=
      Vt.Vt.quiesce) (decodable := Vt.Vt.Decodable) 4 8
  have wrong :=
    h { candidates := ["a", "b"], cursor := 1, allowCreate := false } {} (fun _ => default) true
      false false none (Vt.Vt.init 4 8)
      ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      5 (by decide +kernel)
  have first :=
    Selector.Picker.shows_holds { candidates := ["a", "b"], allowCreate := false } {}
      (fun _ => default) true false false none (Vt.Vt.init 4 8)
      ⟨init, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      5 (by decide +kernel)
  have same := wrong.symm.trans first
  revert same
  decide +kernel

theorem render_table_head (members : List (String × ExactJSON.Value)) :
    (ExactJSON.Value.render (.table members.toArray)).toList.head? = some '{' := by
  rw [show members.toArray = (⟨members⟩ : Array (String × ExactJSON.Value)) from rfl,
    ExactJSON.Value.text_table]
  rfl

theorem listing_exact :
    App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
      App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := App.listing_exact_holds

theorem listing_exact_rejects_reply :
    ¬App.ListingExact (Display.Listings.asReplied Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := fun h =>
  absurd (h.1 "s" []) (by simp [Display.Listings.asReplied])

theorem listing_exact_rejects_every_field :
    ¬App.ListingExact (Display.Listings.everyField Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have :=
    h.2.1 none {} [("label.k", "a")] [("label.k", "b")] (by simp [Listing.sources, List.lookup])
  simp [Display.Listings.everyField] at this

theorem listing_exact_rejects_described :
    ¬App.ListingExact (Display.Listings.described Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  exact absurd (h.2.2.1 [("description", "d"), ("title", "t")]).1 (by decide)

theorem listing_exact_rejects_overflow :
    ¬App.ListingExact
        (Display.Listings.overflowing Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl
        Import.impl := by
  intro h
  have := (h.2.2.2.1 (some 0) {} []).2 0 rfl
  exact absurd this (by decide)

theorem listing_exact_rejects_join :
    ¬App.ListingExact (Display.Listings.joined Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have := (h.2.2.2.2.1 {} []).2 (by decide)
  simp [Display.Listings.joined, Listing.Layout.spans] at this

theorem listing_exact_rejects_all :
    ¬App.ListingExact (Display.Listings.oneCell Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
  intro h
  have := h.2.2.2.2.2.1 0 [("x", "a")] [] (by decide)
  simp [Display.Listings.oneCell] at this

theorem listing_exact_rejects_tsv :
    ¬App.ListingExact (Display.Listings.tsv Display.listing) Display.status Terminal.Render.textChar
        Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  intro h
  -- a session `a`'s porcelain opens with `{`, where the tab-separated block opens with `name`
  have same :=
    congrArg (fun text : String => text.toList.head?) (h.2.2.2.2.2.2.1 [[("name", "a")]]).2
  have opens :
    (ExactJSON.Value.render
          (ExactJSON.toValue
            (Listing.Record.ofRow
              [("name".map Terminal.Render.textChar,
                  "a".map Terminal.Render.textChar)]))).toList.head? =
      some '{' := by
    rw [App.Serve.toValue_record, App.Serve.Record.json]
    exact render_table_head _
  have lines :
    ((App.Serve.json.records [[("name", "a")]]).toArray.map ExactJSON.toValue).toList =
      [ExactJSON.toValue
          (Listing.Record.ofRow
            [("name".map Terminal.Render.textChar, "a".map Terminal.Render.textChar)])] := by
    simp only [Array.toList_map, App.Serve.json_records]
    rfl
  rw [ExactJSON.encodeLines_eq, ExactJSON.renderLines_eq, lines] at same
  simp only [List.map_cons, List.map_nil, String.join_cons, String.join_nil, String.append_empty,
    String.toList_append, List.head?_append, opens, Option.some_or] at same
  simp [Display.Listings.tsv, Listing.tsv] at same

theorem listing_exact_rejects_own :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines (Selector.Machine.ownList Selector.impl)
        Target.impl Import.impl := by
  intro h
  -- a chooser that read a list of its own would show a session `mine` where the listing shows none
  obtain ⟨snapshot, read, names, -⟩ :=
    h.2.2.2.2.2.2.2.1 []
      (by simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records])
      (by simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records])
  simp only [Selector.Machine.ownList, Selector.Picker.ownList, Except.ok.injEq] at read
  subst read
  simp [App.Serve.json_records, App.Serve.records, Linger.Display.Listing.records] at names

theorem listing_exact_rejects_memory :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.recordsNothing Import.impl) := by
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
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl
        Import.impl := by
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
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        (App.Serve.Json.raw App.Serve.json) ExactJSON.encodeLines Selector.impl Target.impl
        Import.impl := by
  intro h
  -- serve's record holds the control character a listing shows replaced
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
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a caption that skips the status text shows nothing of a program that gives only that
  intro h
  exact absurd (h.2.2.1 [("status_text", "s")]).1 (by decide)

theorem listing_exact_rejects_undescribed :
    ¬App.ListingExact (Display.Listings.undescribed Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a caption that skips the description shows nothing of a session an older linger described
  intro h
  exact absurd (h.2.2.1 [("description", "d")]).1 (by decide)

private theorem command_vim : Listing.command "vim" = "vim" := by
  unfold Listing.command String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

theorem listing_exact_rejects_repeated_program :
    ¬App.ListingExact (Display.Listings.repeatsProgram Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- `vim` beside a caption that already names it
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
    ¬App.ListingExact (Display.Listings.cutWhole Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  -- `main` cut from its own row three columns wide
  intro h
  exact absurd (h.2.2.2.1 (some 3) {} [("name", "main")]).1 (by decide)

theorem listing_exact_rejects_cut_name :
    ¬App.ListingExact (Display.Listings.cutName Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  -- `main` cut to a name column two wide, while the row's text holds it whole
  intro h
  obtain ⟨blanks, -, laid⟩ := (h.2.2.2.2.1 { nameCol := 2 } [("name", "main")]).1
  have lengths := congrArg List.length laid
  rw [List.length_append] at lengths
  have short :
      ((Display.Listings.cutName Terminal.Vt.charWidth Display.listing).columns { nameCol := 2 }
            [("name", "main")]).flatten.length = 6 := by
    decide
  have whole :
      ((Display.Listings.cutName Terminal.Vt.charWidth Display.listing).rowText none
            { nameCol := 2 } [("name", "main")]).length = 8 := by
    decide
  omega

theorem listing_exact_rejects_drops_socket :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsSocket Import.impl) := by
  -- the kill of the saved pane `a` removes the socket `a`
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨["a"], [], [], [], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).1
      (by decide)

theorem listing_exact_rejects_drops_checkpoint :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsCheckpoint Import.impl) := by
  -- the kill of the saved pane `a` deletes the checkpoint `a`
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨[], ["a"], [], [], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).2.1
      (by decide)

theorem listing_exact_rejects_drops_entry :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsEntry Import.impl) := by
  -- the kill of the saved pane `a` frees the name `a`
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], ["a"], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).2.2.1
      (by decide)

theorem listing_exact_rejects_drops_notify :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.dropsNotify Import.impl) := by
  -- the kill of the saved pane `a` removes the notification socket `a`
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], ["a"]⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [] (by decide)).2.2.2.1
      (by decide)

theorem listing_exact_rejects_lists_all :
    ¬App.ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
        App.Serve.json ExactJSON.encodeLines Selector.impl Target.impl
        (Import.Importer.listsAll Import.impl) := by
  -- the saved pane `a` listed after its kill recorded its end
  intro h
  exact
    (h.2.2.2.2.2.2.2.2.1 ⟨[], [], [], [], [], []⟩ ⟨[], [], ["a"], [], [], []⟩
          { name := "a", dir := "", line := 0 } [{ name := "a", dir := "", line := 0 }]
          (by decide)).2.2.2.2.2
      (List.mem_singleton.mpr rfl)

theorem listing_exact_rejects_overflow_joined :
    ¬App.ListingExact (Display.Listings.overflowJoined Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  -- `main`, wider than a name column two wide, lays its row out as one column
  intro h
  have one :=
    congrArg List.length (h.2.2.2.2.2.2.2.2.2.2.1 { nameCol := 2 } [("name", "main")])
  have joined :
      ((Display.Listings.overflowJoined Terminal.Vt.charWidth Display.listing).columns
            { nameCol := 2 } [("name", "main")]).length = 1 := by
    decide
  simp only [List.length_take, joined, List.length_cons, List.length_nil] at one
  omega

theorem listing_exact_rejects_name_only :
    ¬App.ListingExact (Display.Listings.nameOnly Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a row whose session answers a title holds it
  intro h
  have := h.1 "s" [("title", "t")]
  simp [Display.Listings.nameOnly] at this

theorem listing_exact_rejects_unknown_live :
    ¬App.ListingExact (Display.Listings.unknownLive Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a live session whose daemon answered is not unknown
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 (.live [("pid", "1")])) (by decide +kernel)

theorem listing_exact_rejects_peer_unknown :
    ¬App.ListingExact (Display.Listings.peerUnknown Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a live remote session its peer reports idle is not unknown
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.1 (.remote true "" "idle")) (by decide +kernel)

theorem listing_exact_rejects_silent :
    ¬App.ListingExact (Display.Listings.silent Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- with no row, `ls` prints `no sessions`
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.2.1 none []).1 (by decide +kernel)

theorem listing_exact_rejects_silent_in_color :
    ¬App.ListingExact (Display.Listings.silentInColor Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- with no row, `ls` in color prints `no sessions` too
  intro h
  have styled := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 none []).2
  rw [(h.2.2.2.2.2.2.2.2.2.2.2.2.1 none []).1] at styled
  have empty :
      (Display.Listings.silentInColor Display.listing).terminalListing true none [] = [] := rfl
  rw [empty, Display.unstyled_nil] at styled
  exact absurd styled (by decide +kernel)

theorem listing_exact_rejects_programless :
    ¬App.ListingExact (Display.Listings.programless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- `vim` in the foreground, under no caption
  intro h
  have shown := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("fg", "vim")]
  have fg : Listing.foreground [("fg", "vim")] = "vim" := by decide
  have bare : Listing.caption [("fg", "vim")] = "" := by decide
  change "" = Listing.program [("fg", "vim")] at shown
  unfold Listing.program at shown
  rw [fg, bare, command_vim] at shown
  revert shown
  decide

theorem listing_exact_rejects_width_bare :
    ¬App.ListingExact
        (Display.Listings.widthBare Display.status Terminal.Render.textChar Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  -- a row `a` whose foreground program runs in `d`, eighty columns wide, would not show `d`
  intro h
  have within :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 80 { nameCol := 1, widths := [0, 0, 1] }
      [("name", "a"), ("fgdir", "d")]
  revert within
  decide +kernel

theorem listing_exact_rejects_blank_cells :
    ¬App.ListingExact (Display.Listings.blankCells Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  -- a row `a` whose foreground program runs in `d` would show `d` as a blank
  intro h
  have shown :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 { nameCol := 1, widths := [0, 0, 1] }
      [("name", "a"), ("fgdir", "d")]
  revert shown
  decide +kernel

theorem listing_exact_rejects_unnoticed :
    ¬App.ListingExact (Display.Listings.unnoticed Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a live session that asks with the notice `n` would not show it
  intro h
  have shown :=
    congrArg (fun cells => cells[0]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("attention", "asked"), ("notice", "n"), ("pid", "1")])
  simp [Display.Listings.unnoticed, Display.Listings.without, Listing.cells, Listing.captionCell,
    Listing.stateText, Listing.caption, Listing.notice, Listing.lastText, Listing.look,
    Listing.only, Listing.cellSources, Listing.dropKeys, List.lookup, Display.Status.ofName,
    Display.Status.ofAttentionName] at shown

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
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- `vim` in the foreground of a live session would not show
  intro h
  have shown :=
    congrArg (fun cells => cells[1]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("fg", "vim"), ("pid", "1")])
  have kept :
      Listing.only (Listing.cellSources.getD 1 []) [("fg", "vim"), ("pid", "1")] =
        [("fg", "vim"), ("pid", "1")] := by
    decide
  have dropped :
      Listing.only (Listing.cellSources.getD 1 [])
          (Listing.dropKeys ["fg"] [("fg", "vim"), ("pid", "1")]) =
        [("pid", "1")] := by
    decide
  simp only [Display.Listings.foregroundless, Display.Listings.without, Display.listing_cells,
    Display.listing_program, Listing.cells, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, kept, dropped, program_vim, program_bare] at shown
  exact absurd shown (by decide)

theorem listing_exact_rejects_dirless :
    ¬App.ListingExact (Display.Listings.dirless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a foreground program that runs in `d` would not show `d`
  intro h
  have shown :=
    congrArg (fun cells => cells[2]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("fgdir", "d")])
  revert shown
  decide +kernel

private theorem toNat?_empty : "".toNat? = none :=
  String.toNat?_eq_none (Bool.eq_false_iff.mpr fun h => (String.isNat_iff.mp h).1 rfl)

theorem listing_exact_rejects_ageless :
    ¬App.ListingExact (Display.Listings.ageless Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a session that last printed five seconds ago would not show `5s`
  intro h
  have shown :=
    congrArg (fun cells => cells[3]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("idle", Nat.repr 5)])
  simp [Display.Listings.ageless, Display.Listings.without, Listing.cells, Listing.ageCell,
    Listing.look, Listing.only, Listing.cellSources, Listing.dropKeys, List.lookup,
    Nat.toNat?_repr, toNat?_empty, Listing.ago, Display.Status.ofName] at shown

theorem listing_exact_rejects_unwatched :
    ¬App.ListingExact (Display.Listings.unwatched Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a session one client watches would not show `+1`
  intro h
  have shown :=
    congrArg (fun cells => cells[4]?)
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [("clients", "1")])
  revert shown
  decide +kernel

theorem listing_exact_rejects_extra_cell :
    ¬App.ListingExact (Display.Listings.extraCell Display.listing) Display.status
        Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json ExactJSON.encodeLines
        Selector.impl Target.impl Import.impl := by
  -- a sixth, empty cell after a row's five
  intro h
  have shown := congrArg List.length (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [])
  revert shown
  decide +kernel

theorem listing_exact_rejects_blank_after :
    ¬App.ListingExact (Display.Listings.blankAfter Terminal.Vt.charWidth Display.listing)
        Display.status Terminal.Render.textChar Terminal.Vt.charWidth App.Serve.json
        ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  -- a name `ab` wider than its column, with no column after it, would end in a blank
  intro h
  have shown := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 { nameCol := 1 } [("name", "ab")]
  revert shown
  decide +kernel

theorem chooser_explicit :
    Selector.Picker.Explicit Selector.impl Display.listing := Selector.Picker.explicit_holds

theorem chooser_explicit_rejects_fixed :
    ¬Selector.Picker.Explicit (Selector.Machine.fixed Selector.impl)
        Display.listing := by
  intro h
  -- the state a visit opens in lists nothing, so an attach is to no listed target
  exact absurd ((h.1 true [] _ rfl).1 .accept "s" rfl) (by simp [Selector.Picker.opening])

theorem chooser_explicit_rejects_empty :
    ¬Selector.Picker.Explicit (Selector.Machine.createsEmpty Selector.impl)
        Display.listing :=
  fun h => ((h.1 true [] _ rfl).2.1 .accept "" rfl).2.2.2.1 rfl

theorem chooser_explicit_rejects_any :
    ¬Selector.Picker.Explicit (Selector.Machine.createsAny Selector.impl)
        Display.listing :=
  -- entered with one row, the cursor on it, an Enter that creates from any row creates `main`
  Selector.Picker.createsAny_not_explicit Display.listing

theorem chooser_explicit_rejects_eof :
    ¬Selector.Picker.Explicit (Selector.Machine.eofCancels Selector.impl)
        Display.listing :=
  -- a Ctrl-D that ended the visit whatever the query held would end one with a query typed
  Selector.Picker.eofCancels_not_explicit Display.listing

theorem chooser_explicit_rejects_cancel :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelling Selector.impl)
        Display.listing := by
  -- a chooser that cancels on every key would end the visit it opens on an up
  intro h
  have up := (h.1 true [] _ rfl).2.2.2.1 .up
  simp [Selector.Machine.cancelling] at up

theorem chooser_explicit_rejects_clamped :
    ¬Selector.Picker.Explicit (Selector.Machine.clamped Selector.impl) Display.listing :=
  -- of two rows, the second selected, a clamped down stays there, where the cycle selects the first
  Selector.Picker.clamped_not_explicit Display.listing

theorem chooser_explicit_rejects_length :
    ¬Selector.Picker.Explicit (Selector.Machine.queryLength Selector.impl) Display.listing := by
  intro h
  exact
    absurd ((h.1 true [] _ rfl).2.2.2.2.2.1 'a')
      (by simp [Selector.Machine.queryLength, Selector.Picker.opening])

theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.impl (Display.Listings.shortHidden Display.listing) := by
  intro h
  exact absurd (h.2.1 []) (by simp [Display.Listings.shortHidden])

theorem chooser_explicit_rejects_cancel_accepts :
    ¬Selector.Picker.Explicit (Selector.Machine.cancelAccepts Selector.impl) Display.listing := by
  -- on the create row of a visit that opens with nothing listed, Esc would create `main`
  intro h
  have created :
      (Selector.Machine.cancelAccepts Selector.impl).step (Selector.Picker.opening true) .cancel =
        .create "main" := by
    cbv
  exact absurd ((h.1 true [] _ rfl).2.1 .cancel "main" created).1 (by simp)

theorem chooser_explicit_rejects_folded :
    ¬Selector.Picker.Explicit (Selector.Machine.createsFolded Selector.impl) Display.listing := by
  -- with `a` listed and `A` typed, Enter on the create row would create `a`, which is listed
  intro h
  have reached :
      Selector.Picker.visit (Selector.Machine.createsFolded Selector.impl).step
          Selector.Picker.enter Selector.Picker.relist (Selector.Picker.opening true)
          [.enter [] none ["a"] [], .key (.text 'A'), .key .down] =
        .stay { candidates := ["a"], query := "A", cursor := 1, allowCreate := true } := by
    cbv
  have created :
      (Selector.Machine.createsFolded Selector.impl).step
          { candidates := ["a"], query := "A", cursor := 1, allowCreate := true } .accept =
        .create "a" := by
    cbv
  exact ((h.1 true _ _ reached).2.1 .accept "a" created).2.2.1 (by simp)

theorem chooser_explicit_rejects_unmatched :
    ¬Selector.Picker.Explicit (Selector.Machine.createsUnmatched Selector.impl)
        Display.listing := by
  -- with a space typed, which no command takes as a name, Enter would create it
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
    ¬Selector.Picker.Explicit (Selector.Machine.upStops Selector.impl) Display.listing := by
  -- of two rows, the first selected, up would stay there, where the cycle selects the second
  intro h
  have two : (Selector.Picker.items ["a", "b"] "" false []).length = 2 := by
    simp [Selector.Picker.items_disabled, Selector.Picker.visible_empty_query]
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
          rfl).2.2.2.2.1 2 1 rows (Or.inl (by decide))).2
  simp [Selector.Machine.upStops, Selector.Picker.press] at up

theorem chooser_explicit_rejects_inert :
    ¬Selector.Picker.Explicit (Selector.Machine.inert Selector.impl) Display.listing := by
  -- a chooser on which no key does anything keeps the visit going on the cancel key, which leaves
  intro h
  have cancel := (h.1 true [] _ rfl).2.2.2.2.2.2 .cancel
  simp [Selector.Machine.inert, Selector.Picker.inert, Selector.Picker.onKey] at cancel

theorem chooser_explicit_rejects_deaf :
    ¬Selector.Picker.Explicit (Selector.Machine.deaf Selector.impl) Display.listing := by
  -- a chooser that reads no character leaves the query empty when `a` is typed
  intro h
  have typed := (h.1 true [] _ rfl).2.2.2.2.2.2 (.text 'a')
  rw [← Selector.Picker.step_onKey] at typed
  have read :
      Selector.Picker.step (Selector.Picker.opening true) (.text 'a') =
        .stay { Selector.Picker.opening true with query := "a" } := by
    cbv
  rw [read] at typed
  exact absurd (congrArg Selector.Picker.State.query (Selector.Picker.Outcome.stay.inj typed))
    (by decide)

theorem chooser_explicit_rejects_keeps_screen :
    ¬Selector.Picker.Explicit (Selector.Machine.keepsScreen Selector.impl) Display.listing :=
  -- a chooser that writes nothing as it gives the terminal back leaves it on the alternate screen
  fun h => absurd h.2.2.2 (by decide +kernel)

theorem chooser_explicit_rejects_draws_over :
    ¬Selector.Picker.Explicit (Selector.Machine.drawsOver Selector.impl) Display.listing :=
  -- a chooser that writes nothing as it takes the terminal draws over the shell's screen
  fun h => absurd h.2.2.1 (by decide +kernel)

end Linger
