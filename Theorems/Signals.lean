module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong
public import Linger.App.CoreCode.Cli
public import Linger.App.CoreCode.Json
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec.Wrong
public import Linger.Selector.CoreCode.Picker
public import Linger.Selector.CoreSpec.Wrong
public import Linger.Os.CoreCode.Env
public import Linger.Os.CoreSpec.Wrong
public import Os.WorldSpec
public import Linger.Session.WorldSpec
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
public import Terminal.CoreCode.Title
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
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
import Linger.Session.Proofs.Process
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
import all Linger.App.Proofs.Json

/-! # Part 9 of `Challenge.lean`, standard signals: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem writes_clean :
    App.WritesClean.of Display.listing App.Serve.json Session.impl Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom :=
  App.writes_clean_holds

private theorem writes_clean_rejects_escaped_row_parts :
    ¬App.WritesClean (Display.Listings.escapedRow Display.listing) App.Serve.json State.boot
        Handoff.load Session.step Session.infoText Selector.impl Terminal.Title.ansi
        Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
        Terminal.Render.leaveFrom := by
  intro h
  exact absurd (h.1 none {} [] '\x1b' (by simp [Display.Listings.escapedRow])) (by decide)

theorem writes_clean_rejects_escaped_row :
    ¬App.WritesClean.of (Display.Listings.escapedRow Display.listing) App.Serve.json Session.impl Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom :=
  writes_clean_rejects_escaped_row_parts

private theorem writes_clean_rejects_overridden_parts :
    ¬App.WritesClean (Display.Listings.overridden Display.listing) App.Serve.json State.boot
        Handoff.load Session.step Session.infoText Selector.impl Terminal.Title.ansi
        Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
        Terminal.Render.leaveFrom := by
  intro h
  -- a row would begin with U+202E, which a terminal prints, so that the row after it shows reversed
  exact absurd (h.1 none {} [] '\u202E' (by simp [Display.Listings.overridden])) (by decide)

theorem writes_clean_rejects_overridden :
    ¬App.WritesClean.of (Display.Listings.overridden Display.listing) App.Serve.json Session.impl Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom :=
  writes_clean_rejects_overridden_parts

theorem writes_clean_rejects_reset :
    ¬App.WritesClean.of (Display.Listings.resetting Display.listing) App.Serve.json Session.impl Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  Display.not_clean_reset (h.2.1 .colors none []).clean

private theorem writes_clean_rejects_raw_parts :
    ¬App.WritesClean Display.listing (App.Serve.Json.raw App.Serve.json) State.boot Handoff.load
        Session.step Session.infoText Selector.impl Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
  intro h
  -- a name with an escape character would reach the encoder as the escape it is
  have :=
    h.2.2.1 [[("name", "\x1b")]] (Listing.Record.ofRow [("name", "\x1b")]) "name" (.text "\x1b")
      (by simp [App.Serve.Json.raw])
      (Linger.Display.Listing.ofRow_head "name" "\x1b" (.text "\x1b") []
        (by simp [Listing.Field.of, Listing.flagKeys, Listing.countKeys]))
      '\x1b' (by simp [Listing.Field.render])
  exact
    absurd this
      (by
        simp only [Display.Printable]; decide)

theorem writes_clean_rejects_raw :
    ¬App.WritesClean.of Display.listing (App.Serve.Json.raw App.Serve.json) Session.impl Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom :=
  writes_clean_rejects_raw_parts

theorem writes_clean_rejects_raw_notice :
    ¬App.WritesClean.of (Display.Listings.rawNotice Display.listing) App.Serve.json Session.impl
        Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText
        Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  -- a notice of `ESC c`, written as it came, resets the terminal
  Display.not_clean_reset (h.2.2.2.1 "" "\x1bc").clean

private theorem writes_clean_rejects_escaped_info_parts :
    ¬App.WritesClean Display.listing App.Serve.json State.boot Handoff.load Session.step
        (fun (_ : State) => ([0x1B] : List UInt8)) Selector.impl Terminal.Title.ansi
        Terminal.Title.update Terminal.Render.screenText Terminal.Render.history
        Terminal.Render.leaveFrom := by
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

theorem writes_clean_rejects_escaped_info :
    ¬App.WritesClean.of Display.listing App.Serve.json (Session.Machine.escapedInfo Session.impl) Selector.impl Terminal.Title.ansi Terminal.Title.update Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom :=
  writes_clean_rejects_escaped_info_parts

theorem writes_clean_rejects_reset_frames :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetFrames Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  -- a visit reaches the state it opens in, whose frame begins with `ESC c`
  Display.not_clean_reset_prefix _
    (h.2.2.2.2.2.1 false [] _ rfl {} (fun _ => { attention := .none, state := .idle }) false
        .attributes false none 0 0).1.clean

theorem writes_clean_rejects_reset_updates :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetUpdates Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  -- an update to no rows, all of them clean, begins with `ESC c`
  Display.not_clean_reset_prefix _ (h.2.2.2.2.2.2.1 [] [] (by simp)).clean

theorem writes_clean_rejects_reset_on_enter :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetOnEnter Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  Display.not_clean_reset h.2.2.2.2.2.2.2.1

theorem writes_clean_rejects_reset_on_exit :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.resetOnExit Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  Display.not_clean_reset h.2.2.2.2.2.2.2.2.1

theorem writes_clean_rejects_erased_rows :
    ¬App.WritesClean.of Display.listing App.Serve.json Session.impl
        (Selector.Machine.erasesRows Selector.impl) Terminal.Title.ansi Terminal.Title.update
        Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := fun h =>
  -- a visit reaches the state it opens in, whose frame has a row, and each row begins with
  -- `ESC [ 2 K`
  have ⟨_, mem⟩ :=
    List.exists_mem_of_ne_nil _
      (show
          Selector.impl.frameRows (Selector.Picker.opening false) {}
              (fun _ => { attention := .none, state := .idle }) false .attributes false none 0 0 ≠
            [] by
        decide +kernel)
  Display.not_clean_erase_line_prefix _
    ((h.2.2.2.2.2.1 false [] _ rfl {} (fun _ => { attention := .none, state := .idle }) false
        .attributes false none 0 0).2 _ (List.mem_map_of_mem mem)).clean

theorem signals_standard : App.Signals.Standard App.cli Session.process Os.env :=
  App.Signals.standard_holds

theorem signals_standard_rejects_zero :
    ¬App.Signals.Standard (App.Cli.zero App.cli) Session.process Os.env := fun h =>
  absurd (congrFun h.1 .notDone) (by decide)

theorem signals_standard_rejects_lumped :
    ¬App.Signals.Standard (App.Cli.lumped App.cli) Session.process Os.env :=
  -- SIGTERM's status is 143, which the rule that answered 130 for every signal does not give
  fun h => absurd (congrFun h.1 (.stopped 15)) (by decide)

theorem signals_standard_rejects_alike :
    ¬App.Signals.Standard App.cli (Process.alike Session.process) Os.env := fun h =>
  absurd (congrFun h.2.1.1 (.directory "")) (by decide)

theorem signals_standard_rejects_late_fails :
    ¬App.Signals.Standard App.cli (Process.lateFails Session.process) Os.env := fun h =>
  -- a first save the disk did not take by the fence's deadline answers that its time limit passed
  absurd (h.2.1.2 true) (by decide)

theorem signals_standard_rejects_presence :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.colorByPresence Os.env) := by
  intro h
  have colors := congrFun (congrFun (congrFun h.2.2.1 true) (some "")) (some "xterm")
  simp [Os.Env.colorByPresence, Os.Env.colorOf, Os.Env.escapesOf] at colors

theorem signals_standard_rejects_always_escapes :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.alwaysEscapes Os.env) := by
  -- a `dumb` terminal takes no escape sequence
  intro h
  have escapes := congrFun (congrFun h.2.2.2.1 true) (some "dumb")
  simp [Os.Env.alwaysEscapes, Os.Env.escapesOf] at escapes

theorem signals_standard_rejects_unset_dumb :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.unsetDumb Os.env) := by
  -- with TERM unset, which says nothing of the terminal, linger writes escape sequences to it
  intro h
  have escapes := congrFun (congrFun h.2.2.2.1 true) none
  simp [Os.Env.unsetDumb, Os.Env.escapesOf] at escapes

theorem signals_standard_rejects_fixed :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.fixedShell Os.env) := by
  intro h
  have shell := congrFun h.2.2.2.2.1 (some "bash")
  simp [Os.Env.fixedShell, Os.Env.shellPolicy, Option.filter] at shell

theorem signals_standard_rejects_never :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.neverDetaches Os.env) := by
  intro h
  have never := congrFun (congrFun h.2.2.2.2.2.1 true) none
  simp [Os.Env.neverDetaches, Os.Env.detachPolicy] at never

theorem signals_standard_rejects_shared :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.sharedRemotes Os.env) := by
  intro h
  have shared := congrFun h.2.2.2.2.2.2.1 none
  simp [Os.Env.sharedRemotes, Os.Env.remotesOf] at shared

theorem signals_standard_rejects_gone :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.goneResume Os.env) := by
  intro h
  have gone := congrFun (congrFun (congrFun h.2.2.2.2.2.2.2.1 none) "") false
  simp [Os.Env.goneResume, Os.Env.resumeOf] at gone

theorem signals_standard_rejects_program_statuses :
    ¬App.Signals.Standard (App.Cli.programStatuses App.cli) Session.process Os.env := by
  intro h
  -- the status 1 reads back as linger's refused or failed, not as a program's
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.1 1) (by decide)

theorem signals_standard_rejects_signal_statuses :
    ¬App.Signals.Standard (App.Cli.signalStatuses App.cli) Session.process Os.env := by
  intro h
  -- SIGKILL's status, 137, reads back as a program's, not as the signal, which `main` would raise
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.1 137) (by decide)

theorem signals_standard_rejects_deaf :
    ¬App.Signals.Standard App.cli (Process.deaf Session.process) Os.env := by
  intro h
  -- SIGTERM stops a daemon
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.2.1 [15]) (by decide)

theorem signals_standard_rejects_nohup :
    ¬App.Signals.Standard App.cli (Process.nohup Session.process) Os.env := by
  intro h
  -- SIGHUP stops a daemon
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.2.1 [1]) (by decide)

theorem signals_standard_rejects_child_stops :
    ¬App.Signals.Standard App.cli (Process.childStops Session.process) Os.env := by
  intro h
  -- a child's end stops no daemon
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.2.1 [0]) (by decide)

theorem signals_standard_rejects_program_first :
    ¬App.Signals.Standard App.cli (Process.programFirst Session.process) Os.env := by
  intro h
  -- SIGTERM alone came before every child's end of its round
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.2.1 [15]) (by decide)

theorem signals_standard_rejects_signal_first :
    ¬App.Signals.Standard App.cli (Process.signalFirst Session.process) Os.env := by
  intro h
  -- SIGTERM came after a child's end
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.2.1 [0, 15]) (by decide)

theorem signals_standard_rejects_last_stop :
    ¬App.Signals.Standard App.cli (Process.lastStop Session.process) Os.env := by
  intro h
  -- SIGTERM, the first stop signal of the round, stops the daemon, not SIGHUP after it
  exact absurd (congrFun h.2.2.2.2.2.2.2.2.2.1 [15, 1]) (by decide)

theorem signals_standard_rejects_stop_leads :
    ¬App.Signals.Standard App.cli (Process.stopLeads Session.process) Os.env := by
  intro h
  -- a stop that came after the program exited ends the session as the program did
  have round :=
    congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.1 (some (15, false))) [.childExited (.exited 0)]
  simp [Process.stopLeads, Session.process, Session.endOfRound] at round

theorem signals_standard_rejects_stop_trails :
    ¬App.Signals.Standard App.cli (Process.stopTrails Session.process) Os.env := by
  intro h
  -- a stop that came before the program SIGTERM killed ended is told first
  have round :=
    congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.1 (some (15, true))) [.childExited (.signaled 15)]
  simp [Process.stopTrails, Session.process, Session.endOfRound] at round

theorem signals_standard_rejects_drops_stop :
    ¬App.Signals.Standard App.cli (Process.dropsStop Session.process) Os.env := by
  intro h
  -- SIGTERM alone ends the session
  have round := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.1 (some (15, true))) []
  simp [Process.dropsStop, Session.process, Session.endOfRound] at round

theorem signals_standard_rejects_always_fences :
    ¬App.Signals.Standard App.cli (Process.alwaysFences Session.process) Os.env := by
  intro h
  -- a round that heard nothing reads no connection again
  have round := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.1 none) []
  simp [Process.alwaysFences, Session.process, Session.endOfRound] at round

theorem signals_standard_rejects_end_fences_only :
    ¬App.Signals.Standard App.cli (Process.endFencesOnly Session.process) Os.env := by
  intro h
  -- a stop reads each open connection's fences
  have round := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.1 (some (15, true))) []
  simp [Process.endFencesOnly, Session.process, Session.endOfRound] at round

theorem signals_standard_rejects_tells_nothing :
    ¬App.Signals.Standard App.cli (Process.tellsNothing Session.process) Os.env := by
  intro h
  -- the program's end is the session's event
  have round := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.1 none) [.childExited (.exited 0)]
  simp [Process.tellsNothing, Session.process, Session.endOfRound] at round

theorem signals_standard_rejects_lossy_path :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.lossyPath Os.env) := by
  intro h
  -- a path whose bytes are not UTF-8, which the wrong read takes for the text of U+FFFD
  have read := congrFun h.2.2.2.2.2.2.2.2.2.2.2.1 (some [255])
  revert read
  decide

theorem signals_standard_rejects_relative_xdg :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeXdg Os.env) := by
  intro h
  -- a relative XDG base directory, which the wrong read takes for a path
  have read := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.1 (some [97])
  change Os.env.pathOf (some [97]) = _ at read
  rw [Os.Env.env_pathOf, Os.Env.pathOf_eq] at read
  revert read
  decide

theorem signals_standard_rejects_unreadable_unset :
    ¬App.Signals.Standard App.cli (Process.readsUnreadableAsUnset Session.process) Os.env := by
  intro h
  -- a handed SHELL whose bytes are not UTF-8, which the wrong daemon reads as unset
  have read :=
    congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [[83, 72, 69, 76, 76, 61, 255]]) "SHELL"
  simp only [Process.readsUnreadableAsUnset, process_varOf_eq] at read
  revert read
  decide

theorem signals_standard_rejects_unset_home :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.unsetHome Os.env) := by
  intro h
  have home := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 none) (some "/home")
  revert home
  decide

theorem signals_standard_rejects_relative_home :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeHome Os.env) := by
  intro h
  have home := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (some "home")) (some "/home")
  revert home
  decide

theorem signals_standard_rejects_relative_account :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeAccount Os.env) := by
  intro h
  have home := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 none) (some "home")
  revert home
  decide

theorem signals_standard_rejects_temp_state :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.tempState Os.env) := by
  intro h
  have dirs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have state := congrFun (congrFun (congrFun (congrFun dirs none) none) none) "host"
  simp only [Os.Env.tempState, Os.Env.env_stateDir_eq] at state
  revert state
  decide

theorem signals_standard_rejects_relative_state_home :
    ¬App.Signals.Standard App.cli Session.process (Os.Env.relativeStateHome Os.env) := by
  intro h
  have dirs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have state := congrFun (congrFun (congrFun (congrFun dirs none) (some "rel")) (some "/h")) "x"
  revert state
  decide

theorem signals_standard_rejects_uncaught_refused :
    ¬App.Signals.Standard (App.Cli.uncaughtRefused App.cli) Session.process Os.env := fun h =>
  absurd h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

theorem stop_heard (reads : List UInt8 → List UInt8 → List (List UInt8))
    (piped : Os.Signal.Piped reads) : App.Signals.StopHeard reads Session.process :=
  App.Signals.stop_heard_holds reads piped

theorem stop_heard_rejects_deaf :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.deaf Session.process) := by
  intro h
  -- SIGTERM, which came, and which the wrong daemon takes no stop of
  have round :=
    ((h _ App.Signals.drained_piped [] [15] (by decide)).1 [15] (by decide) []).1 15 (by decide)
  simp [Process.deaf, Session.process, Session.endOfRound] at round

theorem stop_heard_rejects_nohup :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.nohup Session.process) := by
  intro h
  -- SIGHUP, which came, and which the wrong daemon ignores
  have round :=
    ((h _ App.Signals.drained_piped [] [1] (by decide)).1 [1] (by decide) []).1 1 (by decide)
  simp [Process.nohup, Session.process, Session.stopOf, Session.endOfRound] at round

theorem stop_heard_rejects_child_stops :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.childStops Session.process) := by
  intro h
  -- a child's end alone, which the wrong daemon takes for SIGTERM
  have round :=
    ((h _ App.Signals.drained_piped [] [0] (by decide)).1 [0] (by decide) []).2 (by decide)
  have ends := congrArg Prod.fst round
  revert ends
  decide

theorem stop_heard_rejects_drops_stop :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.dropsStop Session.process) := by
  intro h
  -- SIGTERM, which came, and which the wrong daemon never gives the session
  have round :=
    ((h _ App.Signals.drained_piped [] [15] (by decide)).1 [15] (by decide) []).1 15 (by decide)
  simp [Process.dropsStop, Session.process, Session.stopOf, Session.endOfRound] at round

theorem stop_heard_rejects_end_fences_only :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.endFencesOnly Session.process) := by
  intro h
  -- SIGTERM, which came, for which the wrong daemon reads no connection's fences
  have round :=
    ((h _ App.Signals.drained_piped [] [15] (by decide)).1 [15] (by decide) []).1 15 (by decide)
  have fences := congrArg Prod.fst round.2
  revert fences
  decide

theorem stop_heard_rejects_last_stop :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.lastStop Session.process) := by
  intro h
  -- SIGHUP and SIGTERM, which came together, of which the wrong daemon takes the last
  have round :=
    ((h _ App.Signals.drained_piped [] [1, 15] (by decide)).1 [1, 15] (by decide) []).1 1
      (by decide)
  simp [Process.lastStop, Session.process, Session.stopOf, Session.endOfRound,
    Session.stopSignals] at round

theorem stop_heard_rejects_stop_trails :
    ¬∀ reads : List UInt8 → List UInt8 → List (List UInt8),
        Os.Signal.Piped reads →
          App.Signals.StopHeard reads (Process.stopTrails Session.process) := by
  intro h
  -- SIGTERM, which came before the program's end, and which the wrong daemon gives behind it
  have round :=
    ((h _ App.Signals.drained_piped [] [15] (by decide)).1 [15] (by decide)
        [.childExited (.exited 0)]).1 15 (by decide)
  simp [Process.stopTrails, Session.process, Session.stopOf, Session.endOfRound,
    Session.stopSignals] at round

theorem end_heard (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool)
    (piped : Os.Signal.Piped reads) (hung : Pty.Hangs hangs) :
    App.Signals.EndHeard reads hangs Session.process :=
  App.Signals.end_heard_holds reads hangs piped hung

theorem end_heard_rejects_asks_on_signal :
    ¬∀ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
        Os.Signal.Piped reads →
          Pty.Hangs hangs →
            App.Signals.EndHeard reads hangs (Process.asksOnSignal Session.process) := by
  intro h
  -- a child's end held across the exec, and no kind after it: the round that reads the end of the
  -- terminal its program alone held asks after it, and the wrong daemon's does not
  have round :=
    ((h _ (fun _ => true) App.Signals.drained_piped rfl).2.2 [0] [] (by decide)).2 (by decide)
      false false
  simp [Process.asksOnSignal, Session.process] at round

theorem end_heard_rejects_asks_on_close :
    ¬∀ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
        Os.Signal.Piped reads →
          Pty.Hangs hangs →
            App.Signals.EndHeard reads hangs (Process.asksOnClose Session.process) := by
  intro h
  -- a child's end that came, of a program whose terminal another process still holds: the round
  -- whose read holds it asks after it, and the wrong daemon's does not
  obtain ⟨_, -, -, asked⟩ :=
    ((h _ (fun _ => true) App.Signals.drained_piped rfl).2.2 [] [0] (by decide)).1
      (Or.inl (by decide))
  have round := asked false false
  simp [Process.asksOnClose, Session.process] at round

theorem end_heard_rejects_asks_unpiped :
    ¬∀ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
        Os.Signal.Piped reads →
          Pty.Hangs hangs →
            App.Signals.EndHeard reads hangs (Process.asksUnpiped Session.process) := by
  intro h
  -- a daemon with no signal pipe, in a round that told it nothing: it asks after its program's
  -- end all the same, and the wrong daemon does not
  have round := (h _ (fun _ => true) App.Signals.drained_piped rfl).2.1 false false false
  simp [Process.asksUnpiped, Session.process] at round

end Linger
