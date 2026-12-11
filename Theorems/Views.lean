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
import all Linger.App.Proofs.Listing
import all Terminal.Proofs.Render.Ends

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
  have chosen := (h.2.1 false [] _ rfl [] (some "b") ["a", "b"] []).2.2.1 "b" rfl rfl (by simp)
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
      (h.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  intro h
  have := (h.2.2.2.2.2.2.1 [] [("b", .asked)] "a" "b").1
  simp [Display.Listings.everySample, Alert.everySample] at this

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
    ((h.2.2.2.2.2.2.1 [] [("a", .asked)] "a" "a").2.1).mp
      (by simp [Display.Listings.withSelf, Alert.withSelf])
  exact this.1 rfl

theorem views_stable_rejects_self :
    ¬App.ViewsStable.of Selector.impl (fun v : Vt.Vt => Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧ v.atBoundary = true ∧ v.getModes.insert = false ∧ v.getModes.wrap = true ∧ v.getModes.origin = false ∧ (Vt.stick v).top = 0 ∧ (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false) Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Session.impl (Display.Listings.withSelf Display.listing) :=
  views_stable_rejects_self_parts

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
  have := (h.2.2.1 [("description", "d"), ("title", "t")]).1 (by simp [List.lookup])
  simp [Display.Listings.described, List.lookup] at this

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
    absurd ((h.1 true [] _ rfl).2.2.2.2.2 'a')
      (by simp [Selector.Machine.queryLength, Selector.Picker.opening])

theorem chooser_explicit_rejects_short :
    ¬Selector.Picker.Explicit Selector.impl (Display.Listings.shortHidden Display.listing) := by
  intro h
  exact absurd (h.2 []) (by simp [Display.Listings.shortHidden])

end Linger
