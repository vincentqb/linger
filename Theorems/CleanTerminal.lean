module

public import Linger.App.CoreSpec
public import Linger.App.CoreCode.Serve
public import Linger.Display.CoreCode.Alert
public import Linger.Display.CoreCode.Listing
public import Linger.Selector.CoreCode.Picker
public import Linger.Os.CoreCode.Answer
public import Linger.Os.CoreCode.Env
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
public import Terminal.CoreCode.Title
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import all Linger.App.Proofs.Signals
import all Linger.App.Proofs.Clean
import Linger.Display.Proofs.Clean
import Linger.Display.Proofs.Record
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import Linger.Selector.Proofs.Frame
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

/-! # Part 8 of `Challenge.lean`, clean terminal: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem writes_clean :
    App.WritesClean Listing.rowText Listing.terminalListing App.Serve.records Alert.notification
      State.boot Handoff.load Session.step Session.infoText Selector.Picker.step
      Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame Selector.Picker.frameRows
      Selector.Picker.update Selector.Picker.enterAnsi Selector.Picker.exitAnsi Terminal.Title.ansi
      Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
      Terminal.Render.leaveAnsi := App.writes_clean_holds

theorem writes_clean_rejects_escaped_row :
    ¬App.WritesClean
        (fun (_ : Option Nat) (_ : Listing.Layout) (_ : List (String × String)) => ['\x1b'])
        Listing.terminalListing App.Serve.records Alert.notification State.boot Handoff.load
        Session.step Session.infoText Selector.Picker.step Selector.Picker.enter
        Selector.Picker.relist Selector.Picker.frame Selector.Picker.frameRows
        Selector.Picker.update Selector.Picker.enterAnsi Selector.Picker.exitAnsi
        Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
        Terminal.Render.leaveAnsi := by
  intro h
  have := h.1 none {} [] '\x1b' (by simp)
  simp [Display.Printable] at this

theorem writes_clean_rejects_reset :
    ¬App.WritesClean Listing.rowText
        (fun (_ : Bool) (_ : Option Nat) (_ : List (List (String × String))) =>
          ([0x1B, 0x63] : List UInt8))
        App.Serve.records Alert.notification State.boot Handoff.load Session.step
        Session.infoText Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
        Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
        Selector.Picker.enterAnsi Selector.Picker.exitAnsi Terminal.Title.ansi
        Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
        Terminal.Render.leaveAnsi :=
  fun h => Display.not_clean_reset (h.2.1 true none [])

theorem writes_clean_rejects_raw :
    ¬App.WritesClean Listing.rowText Listing.terminalListing
        (fun (rows : List (List (String × String))) => rows.map Listing.Record.ofRow)
        Alert.notification State.boot Handoff.load Session.step Session.infoText
        Selector.Picker.step Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame
        Selector.Picker.frameRows Selector.Picker.update Selector.Picker.enterAnsi
        Selector.Picker.exitAnsi Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  intro h
  -- a name with an escape character would reach the encoder as the escape it is
  have :=
    h.2.2.1 [[("name", "\x1b")]] (Listing.Record.ofRow [("name", "\x1b")]) "name" (.text "\x1b")
      (by simp)
      (Linger.Display.Listing.ofRow_head "name" "\x1b" (.text "\x1b") []
        (by simp [Listing.Field.of, Listing.flagKeys, Listing.countKeys]))
      '\x1b' (by simp [Listing.Field.render])
  exact
    absurd this
      (by
        simp only [Display.Printable]; decide)

theorem writes_clean_rejects_escaped_info :
    ¬App.WritesClean Listing.rowText Listing.terminalListing App.Serve.records Alert.notification
        State.boot Handoff.load Session.step (fun (_ : State) => ([0x1B] : List UInt8))
        Selector.Picker.step Selector.Picker.enter Selector.Picker.relist Selector.Picker.frame
        Selector.Picker.frameRows Selector.Picker.update Selector.Picker.enterAnsi
        Selector.Picker.exitAnsi Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  intro h
  -- the state a session boots in, before any event, is one a daemon runs
  obtain ⟨cs, text, safe⟩ :=
    h.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl
  have escape : (0x1B : UInt8) ∈ cs.flatMap String.utf8EncodeChar := by
    rw [← text]
    exact List.mem_singleton_self _
  obtain ⟨c, member, byte⟩ := List.mem_flatMap.mp escape
  rcases safe c member with tab | newline | ⟨printable, notDel, -⟩
  · subst tab
    revert byte
    decide
  · subst newline
    revert byte
    decide
  · rw [← Render.utf8_eq_utf8EncodeChar] at byte
    exact absurd (Render.utf8_no_ctl c printable notDel _ byte).1 (by decide)

theorem signals_standard :
    App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
      Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := App.Signals.standard_holds

theorem signals_standard_rejects_zero :
    ¬App.Signals.Standard (fun (_ : Os.Answer) => (0 : UInt32)) Start.failureStatus
        Os.Env.withColor Os.Env.shellOf Os.Env.detachEnabled Os.Env.remotesFile
        Os.Env.resumeDir :=
  fun h => absurd (congrFun h.1 .notDone) (by decide)

theorem signals_standard_rejects_lumped :
    ¬App.Signals.Standard Os.Answer.lumped Start.failureStatus Os.Env.withColor Os.Env.shellOf
        Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir :=
  -- SIGTERM's status is 143, which the rule that answered 130 for every signal does not give
  fun h => absurd (congrFun h.1 (.stopped 15)) (by decide)

theorem signals_standard_rejects_alike :
    ¬App.Signals.Standard Os.Answer.code (fun (_ : Spawn.Failure) => (1 : UInt8))
        Os.Env.withColor Os.Env.shellOf Os.Env.detachEnabled Os.Env.remotesFile
        Os.Env.resumeDir :=
  fun h => absurd (congrFun h.2.1 (.directory "")) (by decide)

theorem signals_standard_rejects_presence :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus
        (fun (terminal : Bool) (noColor : Option String) (_ : Option String) =>
          terminal && noColor.isNone)
        Os.Env.shellOf Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  intro h
  have colors := congrFun (congrFun (congrFun h.2.2.1 true) (some "")) (some "xterm")
  simp [Os.Env.colorOf] at colors

theorem signals_standard_rejects_fixed :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor
        (fun (_ : Option String) => "sh") Os.Env.detachEnabled Os.Env.remotesFile
        Os.Env.resumeDir := by
  intro h
  have shell := congrFun h.2.2.2.1 (some "bash")
  simp [Os.Env.shellPolicy, Option.filter] at shell

theorem signals_standard_rejects_never :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
        (fun (_ : Bool) (_ : Option String) => false) Os.Env.remotesFile Os.Env.resumeDir :=
  fun h => absurd (congrFun (congrFun h.2.2.2.2.1 true) none) (by decide)

theorem signals_standard_rejects_shared :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
        Os.Env.detachEnabled (fun (_ : Option String) => some "remotes") Os.Env.resumeDir := by
  intro h
  have shared := congrFun h.2.2.2.2.2.1 none
  simp [Os.Env.remotesOf] at shared

theorem signals_standard_rejects_gone :
    ¬App.Signals.Standard Os.Answer.code Start.failureStatus Os.Env.withColor Os.Env.shellOf
        Os.Env.detachEnabled Os.Env.remotesFile
        (fun (_ : Option String) (saved : String) (_ : Bool) => some saved) := by
  intro h
  have gone := congrFun (congrFun (congrFun h.2.2.2.2.2.2 none) "") false
  simp [Os.Env.resumeOf] at gone

end Linger
