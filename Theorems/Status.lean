module

public import Linger.App.CoreSpec
public import Linger.Display.CoreCode.Alert
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreCode.Status
public import Linger.Display.CoreCode.View
public import Linger.Display.CoreCode.Title
public import Linger.Session.CoreCode
public import Linger.Selector.CoreCode.Fetch
public import Linger.Selector.CoreCode.Picker
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Mediation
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

/-! # The status rule of `Challenge.lean`: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem classify_iff (o : Status.Obs) (s : Status.Status) : Status.classify o = s ↔ Status.Is s o :=
  Status.classify_iff o s

theorem classify_iff_rejects_idle :
    ¬∀ (o : Status.Obs) (s : Status.Status),
        (fun (_ : Status.Obs) => ({ attention := .none, state := .idle } : Status.Status)) o = s ↔
          Status.Is s o := by
  intro h
  exact absurd ((h { known := false } ⟨.none, .unknown⟩).mpr ⟨⟨rfl, rfl⟩, rfl⟩) (by decide)

theorem working_declared (s : State) :
    s.seen.progress = s.owned.progress ∧
      s.seen.running = s.owned.commands.running.isSome ∧
      ((Status.classify
              { progress := s.seen.progress, running := s.seen.running, unseen := s.seen.unseen,
                asks := s.seen.asks }).state =
          .working ↔
        s.owned.progress = some .normal ∨
          s.owned.progress = some .indeterminate ∨
          s.owned.progress = none ∧ s.owned.commands.running.isSome = true) := by
  refine ⟨Session.seen_progress s, Session.seen_running s, ?_⟩
  rw [Session.seen_progress, Session.seen_running]
  simp only [Status.classify, Status.stateOf]
  cases s.owned.progress with
  | none => cases s.owned.commands.running.isSome <;> simp
  | some p => cases p <;> simp

theorem working_declared_rejects_window :
    ¬∀ (s : State),
        (Seen.windowed Session.infoFields State.seen s).progress = s.owned.progress ∧
          (Seen.windowed Session.infoFields State.seen s).running =
            s.owned.commands.running.isSome ∧
          ((Status.classify
                  { progress := (Seen.windowed Session.infoFields State.seen s).progress,
                    running := (Seen.windowed Session.infoFields State.seen s).running,
                    unseen := (Seen.windowed Session.infoFields State.seen s).unseen,
                    asks := (Seen.windowed Session.infoFields State.seen s).asks }).state =
              .working ↔
            s.owned.progress = some .normal ∨
              s.owned.progress = some .indeterminate ∨
              s.owned.progress = none ∧ s.owned.commands.running.isSome = true) := by
  -- a program that wrote a moment ago, and declared nothing, reads working by the window
  intro h
  have := (h (Session.step Session.wroteUnticked (.tick 0)).1).2.1
  rw [Session.windowed_ticked, Session.ticked_declares_nothing] at this
  cases this

theorem progress_status (s : State) (ev : Event) :
    (∀ chunk,
        ev = .ptyOut chunk →
          (Session.step s ev).1.seen.progress =
            ((Mediation.feed s.terminal s.scanner chunk).progress).getD s.seen.progress) ∧
      ((∀ chunk, ev ≠ .ptyOut chunk) → (Session.step s ev).1.seen.progress = s.seen.progress) ∧
      ((s.seen.progress = some .error →
          (Status.classify
                { progress := s.seen.progress, running := s.seen.running, unseen := s.seen.unseen,
                  asks := s.seen.asks }).state =
            .errored) ∧
        (s.seen.progress = some .paused →
          (Status.classify
                { progress := s.seen.progress, running := s.seen.running, unseen := s.seen.unseen,
                  asks := s.seen.asks }).state =
            .paused) ∧
        (s.seen.progress = some .normal ∨ s.seen.progress = some .indeterminate →
          (Status.classify
                { progress := s.seen.progress, running := s.seen.running, unseen := s.seen.unseen,
                  asks := s.seen.asks }).state =
            .working)) := by
  refine
    ⟨fun chunk hev => by
      subst hev
      exact Session.step_ptyOut_progress s chunk, fun out => Session.step_progress_kept s ev out,
      ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · simp [Status.classify, Status.stateOf, h]
  · simp [Status.classify, Status.stateOf, h]
  · rcases h with h | h <;> simp [Status.classify, Status.stateOf, h]

theorem progress_status_rejects_error_working :
    ¬∀ (s : State) (ev : Event),
        (∀ chunk,
            ev = .ptyOut chunk →
              (Seen.errorWorks State.seen (Session.step s ev).1).progress =
                ((Mediation.feed s.terminal s.scanner chunk).progress).getD
                  (Seen.errorWorks State.seen s).progress) ∧
          ((∀ chunk, ev ≠ .ptyOut chunk) →
            (Seen.errorWorks State.seen (Session.step s ev).1).progress =
              (Seen.errorWorks State.seen s).progress) ∧
          (((Seen.errorWorks State.seen s).progress = some .error →
              (Status.classify
                    { progress := (Seen.errorWorks State.seen s).progress,
                      running := (Seen.errorWorks State.seen s).running,
                      unseen := (Seen.errorWorks State.seen s).unseen,
                      asks := (Seen.errorWorks State.seen s).asks }).state =
                .errored) ∧
            ((Seen.errorWorks State.seen s).progress = some .paused →
              (Status.classify
                    { progress := (Seen.errorWorks State.seen s).progress,
                      running := (Seen.errorWorks State.seen s).running,
                      unseen := (Seen.errorWorks State.seen s).unseen,
                      asks := (Seen.errorWorks State.seen s).asks }).state =
                .paused) ∧
            ((Seen.errorWorks State.seen s).progress = some .normal ∨
                (Seen.errorWorks State.seen s).progress = some .indeterminate →
              (Status.classify
                    { progress := (Seen.errorWorks State.seen s).progress,
                      running := (Seen.errorWorks State.seen s).running,
                      unseen := (Seen.errorWorks State.seen s).unseen,
                      asks := (Seen.errorWorks State.seen s).asks }).state =
                .working)) := by
  -- an error read as progress under way is not the error the program declared
  intro h
  have := (h (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (Session.report 0x32))).1 _ rfl
  rw [Session.errorWorks_report.1, Session.errorWorks_report.2] at this
  cases this

theorem progress_status_rejects_pause_working :
    ¬∀ (s : State) (ev : Event),
        (∀ chunk,
            ev = .ptyOut chunk →
              (Seen.pauseWorks State.seen (Session.step s ev).1).progress =
                ((Mediation.feed s.terminal s.scanner chunk).progress).getD
                  (Seen.pauseWorks State.seen s).progress) ∧
          ((∀ chunk, ev ≠ .ptyOut chunk) →
            (Seen.pauseWorks State.seen (Session.step s ev).1).progress =
              (Seen.pauseWorks State.seen s).progress) ∧
          (((Seen.pauseWorks State.seen s).progress = some .error →
              (Status.classify
                    { progress := (Seen.pauseWorks State.seen s).progress,
                      running := (Seen.pauseWorks State.seen s).running,
                      unseen := (Seen.pauseWorks State.seen s).unseen,
                      asks := (Seen.pauseWorks State.seen s).asks }).state =
                .errored) ∧
            ((Seen.pauseWorks State.seen s).progress = some .paused →
              (Status.classify
                    { progress := (Seen.pauseWorks State.seen s).progress,
                      running := (Seen.pauseWorks State.seen s).running,
                      unseen := (Seen.pauseWorks State.seen s).unseen,
                      asks := (Seen.pauseWorks State.seen s).asks }).state =
                .paused) ∧
            ((Seen.pauseWorks State.seen s).progress = some .normal ∨
                (Seen.pauseWorks State.seen s).progress = some .indeterminate →
              (Status.classify
                    { progress := (Seen.pauseWorks State.seen s).progress,
                      running := (Seen.pauseWorks State.seen s).running,
                      unseen := (Seen.pauseWorks State.seen s).unseen,
                      asks := (Seen.pauseWorks State.seen s).asks }).state =
                .working)) := by
  -- a pause read as progress under way is not the pause the program declared
  intro h
  have := (h (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (Session.report 0x34))).1 _ rfl
  rw [Session.pauseWorks_report.1, Session.pauseWorks_report.2] at this
  cases this

theorem progress_status_rejects_forgotten :
    ¬∀ (s : State) (ev : Event),
        (∀ chunk,
            ev = .ptyOut chunk →
              (Session.forgetsProgress Session.step s ev).1.seen.progress =
                ((Mediation.feed s.terminal s.scanner chunk).progress).getD s.seen.progress) ∧
          ((∀ chunk, ev ≠ .ptyOut chunk) →
            (Session.forgetsProgress Session.step s ev).1.seen.progress = s.seen.progress) ∧
          ((s.seen.progress = some .error →
              (Status.classify
                    { progress := s.seen.progress, running := s.seen.running,
                      unseen := s.seen.unseen, asks := s.seen.asks }).state =
                .errored) ∧
            (s.seen.progress = some .paused →
              (Status.classify
                    { progress := s.seen.progress, running := s.seen.running,
                      unseen := s.seen.unseen, asks := s.seen.asks }).state =
                .paused) ∧
            (s.seen.progress = some .normal ∨ s.seen.progress = some .indeterminate →
              (Status.classify
                    { progress := s.seen.progress, running := s.seen.running,
                      unseen := s.seen.unseen, asks := s.seen.asks }).state =
                .working)) := by
  -- an error the program never removed is lost at its next output
  intro h
  have := (h Session.declaredError (.ptyOut [])).1 [] rfl
  rw [Session.forgets_declaredError, Session.declaredError_kept] at this
  cases this

theorem unseen_lines (s : State) (ev : Event) :
    (∀ chunk,
        ev = .ptyOut chunk →
          (Session.step s ev).1.seen.unseen =
            (!seenBy s.roster &&
              (s.seen.unseen || (Mediation.feed s.terminal s.scanner chunk).lines))) ∧
      (∀ (id : Nat) (chunk : List UInt8) (c : Client) (dec : Wire.Decoder) (m : Wire.Msg),
        ev = .bytes id chunk →
          s.client? id = some c →
          c.attached = false →
          c.decoder.feed chunk = (dec, [m]) →
          dec.errored = false → m.Looks → (Session.step s ev).1.seen.unseen = false) ∧
      ((∀ chunk, ev ≠ .ptyOut chunk) →
        (Session.step s ev).1.seen.unseen = true → s.seen.unseen = true) :=
  ⟨fun chunk hev => by
    subst hev
    exact Session.step_ptyOut_unseen s chunk,
    fun id chunk c dec m hev hc fresh read healthy looks => by
    subst hev
    exact Session.step_look_unseen s id chunk hc fresh read healthy looks, fun out raised =>
    Session.step_unseen_raised s ev out raised⟩

theorem unseen_lines_rejects_output :
    ¬∀ (s : State) (ev : Event),
        (∀ chunk,
            ev = .ptyOut chunk →
              (Seen.anyOutput Session.infoFields State.seen (Session.step s ev).1).unseen =
                (!seenBy s.roster &&
                  ((Seen.anyOutput Session.infoFields State.seen s).unseen ||
                    (Mediation.feed s.terminal s.scanner chunk).lines))) ∧
          (∀ (id : Nat) (chunk : List UInt8) (c : Client) (dec : Wire.Decoder) (m : Wire.Msg),
            ev = .bytes id chunk →
              s.client? id = some c →
              c.attached = false →
              c.decoder.feed chunk = (dec, [m]) →
              dec.errored = false →
              m.Looks →
              (Seen.anyOutput Session.infoFields State.seen (Session.step s ev).1).unseen = false) ∧
          ((∀ chunk, ev ≠ .ptyOut chunk) →
            (Seen.anyOutput Session.infoFields State.seen (Session.step s ev).1).unseen = true →
            (Seen.anyOutput Session.infoFields State.seen s).unseen = true) := by
  -- output that adds no line to the history, here none at all, is unseen by any output
  intro h
  have := (h (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [])).1 [] rfl
  rw [Session.anyOutput_output, Session.anyOutput_boot, Session.feed_nil_lines] at this
  simp at this

theorem views_stable :
    App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
      Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
      (fun v : Vt.Vt =>
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Vt.stick v).top = 0 ∧
          (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
      Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
      State.seen Title.compose Alert.announce View.sort View.before := App.views_stable_holds

theorem views_stable_rejects_resort :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter
        (fun (s : Selector.Picker.State) (_ : Bool) (ordered : List String)
            (descriptions : List (String × String)) =>
          { s with
            candidates := ordered, descriptions := descriptions })
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort View.before := by
  -- a visit lists `a` and `b`, then lists them again as `b` and `a`, unsorted
  intro h
  have kept := (h.1 false [.relist false ["a", "b"] []] _ rfl false ["b", "a"] []).1
  exact absurd kept (by decide)

theorem views_stable_rejects_top :
    ¬App.ViewsStable Selector.Picker.step
        (fun (s : Selector.Picker.State) (_ : List String) (_ : Option String)
            (ordered : List String) (descriptions : List (String × String)) =>
          { s with
            candidates := ordered, descriptions := descriptions, cursor := 0 })
        Selector.Picker.relist Selector.Picker.frame Selector.Picker.frameRows
        Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort View.before := by
  -- a visit that returns to `b` among `a` and `b` would land on `a`
  intro h
  have chosen := (h.2.1 false [] _ rfl [] (some "b") ["a", "b"] []).2.2.1 "b" rfl rfl (by simp)
  exact absurd chosen (by decide)

theorem views_stable_rejects_full :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows
        (fun (_ after : List (List UInt8)) =>
          ([0x1B, 0x5B, 0x48, 0x1B, 0x5B, 0x32, 0x4A] : List UInt8) ++
            (after.intersperse [0x0D, 0x0A]).flatten)
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort View.before := by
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
  simp only [↓reduceIte, List.map_const', zero, List.length_append, List.length_cons,
    List.length_nil] at bound
  omega

theorem views_stable_rejects_polling :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount
        (fun (_ : Bool) (_ : Selector.Picker.Event) => true) Session.step State.seen Title.compose
        Alert.announce View.sort View.before := by
  -- a chooser that fetched remote rows for every listing would fetch them for its second
  intro h
  have second := (h.2.2.2.1 [.list]).mp rfl
  simp at second

theorem views_stable_rejects_window :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        (Seen.windowed Session.infoFields State.seen) Title.compose Alert.announce View.sort
        View.before := by
  -- by the window, a program that wrote reads working once a tick records when
  intro h
  have := congrArg Seen.running (h.2.2.2.2.1 Session.wroteUnticked [0])
  simp only [List.map_cons, List.map_nil, Session.trace] at this
  rw [Session.windowed_ticked, Session.windowed_unticked] at this
  cases this

theorem views_stable_rejects_first :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen
        (fun (session application summary : String) (_ : Nat) => summary ++ session ++ application)
        Alert.announce View.sort View.before := by
  intro h
  exact absurd (h.2.2.2.2.2.1 "" "" "x" 0) (by decide)

theorem views_stable_rejects_every_sample :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.everySample View.sort View.before := by
  intro h
  have := (h.2.2.2.2.2.2.1 [] [("b", .asked)] "a" "b").1
  simp [Alert.everySample] at this

theorem views_stable_rejects_self :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.withSelf View.sort View.before := by
  intro h
  have := ((h.2.2.2.2.2.2.1 [] [("a", .asked)] "a" "a").2.1).mp (by simp [Alert.withSelf])
  exact this.1 rfl

theorem views_stable_rejects_arrival :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.arrival View.before := by
  intro h
  obtain ⟨-, first, rest, split, front, back⟩ :=
    h.2.2.2.2.2.2.2.1 id
      [({ attention := .none, state := .idle } : Status.Status), ⟨.unread, .idle⟩]
  match first, split with
  | [],
    split =>
    have whole : rest = [⟨.none, .idle⟩, ⟨.unread, .idle⟩] := by
      simpa [View.arrival] using split.symm
    exact absurd (back ⟨.unread, .idle⟩ (by simp [whole])) (by decide)
  | a :: _, split =>
    have head : a = ⟨.none, .idle⟩ := (List.cons.inj split).1.symm
    exact absurd (front a (by simp)) (by simp [head])

theorem views_stable_rejects_activity :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.byActivity View.before := by
  intro h
  have kept :=
    h.2.2.2.2.2.2.2.2.1 (α := Bool) (fun b => ⟨.none, if b then .working else .idle⟩)
      (fun b => ⟨.none, if b then .idle else .working⟩) [false, true] fun x _ => by cases x <;> simp
  exact absurd kept (by decide)

theorem views_stable_rejects_done_above :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.doneAboveLive View.before := by
  intro h
  exact
    h.2.2.2.2.2.2.2.2.2.1
      (fun b : Bool => (⟨.none, if b then .exitedOk else .working⟩ : Status.Status)) [true, false]
      [true] [false] (by decide) true (by simp) (by simp) false (by simp) rfl (by simp)

theorem views_stable_rejects_ended_above_saved :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.endedAboveSaved View.before := by
  intro h
  have :=
    (h.2.2.2.2.2.2.2.2.2.2.1 (α := Status.Status) id (fun _ _ => True)
        [⟨.none, .resumable⟩, ⟨.none, .exitedOk⟩] (by simp)).2
  revert this
  decide

theorem views_stable_rejects_none :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort (fun (_ _ : String) => false) := by
  intro h
  exact absurd ((h.2.2.2.2.2.2.2.2.2.2.2.1 "a" "b" "a").2.2 (by decide)) (by simp)

theorem views_stable_rejects_lexicographic :
    ¬App.ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        (fun v : Vt.Vt =>
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v ∧
            v.atBoundary = true ∧
            v.getModes.insert = false ∧
            v.getModes.wrap = true ∧
            v.getModes.origin = false ∧
            (Vt.stick v).top = 0 ∧
            (Vt.stick v).bot = v.rowCount - 1 ∧ (Vt.stick v).g0 = false ∧ (Vt.stick v).g1 = false)
        Vt.Vt.feed Vt.Vt.getRow Vt.Vt.colCount Vt.Vt.rowCount Selector.Picker.fetch Session.step
        State.seen Title.compose Alert.announce View.sort
        (fun (a b : String) => decide (a < b)) := by
  intro h
  have wrong := h.2.2.2.2.2.2.2.2.2.2.2.2 "p" "" 2 10 (by decide) (by decide) (by decide)
  exact
    absurd wrong
      (by
        simp only [decide_eq_true_eq, ← String.toList_lt_toList_iff]; decide)

theorem icon_glyphs :
    (∀ a b, Status.mark a = Status.mark b → a = b) ∧
      (∀ a b, Status.icon a = Status.icon b → a = b) ∧
      (∀ a s, Status.mark a ≠ Status.icon s) ∧
      Status.mark .none = ' ' ∧
      ∃ marks states,
        Status.legend = "Attention" :: marks ++ "State" :: states ∧
          (∀ a : Status.Attention,
            a ≠ .none →
              (marks.map fun line => line.toList.head?).count (some (Status.mark a)) = 1) ∧
          (∀ line ∈ marks,
            ∃ a : Status.Attention, a ≠ .none ∧ line.toList.head? = some (Status.mark a)) ∧
          (∀ s, (states.map fun line => line.toList.head?).count (some (Status.icon s)) = 1) ∧
          ∀ line ∈ states, ∃ s, line.toList.head? = some (Status.icon s) :=
  ⟨Status.mark_injective, Status.icon_injective, Status.mark_ne_icon, rfl, Status.legend_blocks⟩

theorem icon_glyphs_rejects_unknown :
    ¬((∀ a b, Status.mark a = Status.mark b → a = b) ∧
        (∀ a b, (fun (_ : Status.State) => '?') a = (fun (_ : Status.State) => '?') b → a = b) ∧
        (∀ a s, Status.mark a ≠ (fun (_ : Status.State) => '?') s) ∧
        Status.mark .none = ' ' ∧
        ∃ marks states,
          Status.legend = "Attention" :: marks ++ "State" :: states ∧
            (∀ a : Status.Attention,
              a ≠ .none →
                (marks.map fun line => line.toList.head?).count (some (Status.mark a)) = 1) ∧
            (∀ line ∈ marks,
              ∃ a : Status.Attention, a ≠ .none ∧ line.toList.head? = some (Status.mark a)) ∧
            (∀ s,
              (states.map fun line => line.toList.head?).count
                  (some ((fun (_ : Status.State) => '?') s)) =
                1) ∧
            ∀ line ∈ states,
              ∃ s, line.toList.head? = some ((fun (_ : Status.State) => '?') s)) := by
  intro h
  cases h.2.1 .unknown .idle rfl

theorem summary_exact (attentions : List Status.Attention) :
    Status.summary attentions =
      String.intercalate " "
        ((if attentions.count .asked = 0 then []
          else [(toString (attentions.count .asked)).push (Status.mark .asked)]) ++
          (if attentions.count .unread = 0 then []
          else [(toString (attentions.count .unread)).push (Status.mark .unread)])) :=
  Status.summary_exact attentions

theorem summary_exact_rejects_count :
    ¬∀ (attentions : List Status.Attention),
        (fun (all : List Status.Attention) => toString all.length) attentions =
          String.intercalate " "
            ((if attentions.count .asked = 0 then []
              else [(toString (attentions.count .asked)).push (Status.mark .asked)]) ++
              (if attentions.count .unread = 0 then []
              else [(toString (attentions.count .unread)).push (Status.mark .unread)])) := by
  intro h
  exact absurd (h []) (by simp)

theorem rowStatus_saved (status : Nat) (st : Status.Status) :
    Status.Is (Listing.rowStatus (.ended status))
        { daemonUp := false, exit := some status, unseen := true } ∧
      (∃ o : Status.Obs,
        o.known = true ∧
          o.daemonUp = false ∧
          Status.Is
            (Listing.rowStatus
              (.remote false (Status.attentionName st.attention) (Status.name st.state)))
            o) ∧
      (st.state = .exitedOk ∨ st.state = .exitedBad →
        Listing.rowStatus
            (.remote false (Status.attentionName st.attention) (Status.name st.state)) =
          st) := by
  refine
    ⟨?_, ?_, fun h => by
      rw [Listing.rowStatus_remote_saved]; simp [h]⟩
  · rw [Listing.rowStatus_ended]
    split <;> simp_all [Status.Is, Status.Attention.Is, Status.State.Is]
  · rw [Listing.rowStatus_remote_saved]
    obtain ⟨a, st⟩ := st
    refine
      ⟨{ daemonUp := false,
         exit := if st = .exitedOk then some 0 else if st = .exitedBad then some 1 else none,
         unseen := a == .unread, asks := a == .asked },
        rfl, rfl, ?_⟩
    cases a <;> cases st <;> simp [Status.Is, Status.Attention.Is, Status.State.Is]

theorem rowStatus_saved_rejects_unknown :
    ¬∀ (status : Nat) (st : Status.Status),
        Status.Is
            ((fun (_ : Listing.Row) => ({ attention := .none, state := .unknown } : Status.Status))
              (.ended status))
            { daemonUp := false, exit := some status, unseen := true } ∧
          (∃ o : Status.Obs,
            o.known = true ∧
              o.daemonUp = false ∧
              Status.Is
                ((fun (_ : Listing.Row) =>
                    ({ attention := .none, state := .unknown } : Status.Status))
                  (.remote false (Status.attentionName st.attention) (Status.name st.state)))
                o) ∧
          (st.state = .exitedOk ∨ st.state = .exitedBad →
            (fun (_ : Listing.Row) => ({ attention := .none, state := .unknown } : Status.Status))
                (.remote false (Status.attentionName st.attention) (Status.name st.state)) =
              st) := by
  intro h
  exact absurd (h 0 default).1 (by simp [Status.Is, Status.Attention.Is])

theorem attention_independent (o o' : Status.Obs) (asks : o.asks = o'.asks)
    (unseen : o.unseen = o'.unseen) :
    (Status.classify o).attention = (Status.classify o').attention :=
  Status.attention_independent o o' asks unseen

theorem attention_independent_rejects_single :
    ¬∀ (o o' : Status.Obs),
        o.asks = o'.asks →
          o.unseen = o'.unseen →
          (Status.single Status.classify o).attention =
            (Status.single Status.classify o').attention := by
  intro h
  exact absurd (h { unseen := true } { unseen := true, running := true } rfl rfl) (by decide)

theorem state_independent (o o' : Status.Obs) (known : o.known = o'.known)
    (daemonUp : o.daemonUp = o'.daemonUp) (exit : o.exit = o'.exit)
    (progress : o.progress = o'.progress) (running : o.running = o'.running) :
    (Status.classify o).state = (Status.classify o').state :=
  Status.state_independent o o' known daemonUp exit progress running

theorem state_independent_rejects_single :
    ¬∀ (o o' : Status.Obs),
        o.known = o'.known →
          o.daemonUp = o'.daemonUp →
          o.exit = o'.exit →
          o.progress = o'.progress →
          o.running = o'.running →
          (Status.single Status.classify o).state = (Status.single Status.classify o').state := by
  intro h
  exact
    absurd (h { running := true } { running := true, asks := true } rfl rfl rfl rfl rfl) (by decide)

end Linger
