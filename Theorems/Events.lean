module

public import Linger.App.CoreCode.Api
public import Linger.App.CoreCode.Codec
public import Linger.App.CoreCode.Peer
public import Linger.App.CoreCode.Serve
public import Linger.Os.CoreCode.Answer
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Render
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Table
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

/-! # Part 9 of `Challenge.lean`, work follows events: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem changed_exactly (s : App.Serve.State) (version : String) (id : App.Serve.Id)
    (told latest : List App.Serve.Record) (ready : s.phase = .ready version)
    (subscribed : s.subscription = some id) (was : s.told = some told)
    (now : s.latest = some latest) :
    (App.Serve.step s .writable).2 =
        (if App.Serve.changes told latest = [] ∧ App.Serve.removed told latest = [] then []
        else
          [.notify "sessions/changed"
              (App.Serve.update id (App.Serve.changes told latest)
                (App.Serve.removed told latest))]) ∧
      (App.Serve.step s .writable).1.subscription = some id ∧
      (App.Serve.step s .writable).1.told = some latest ∧
      (App.Serve.step s .writable).1.latest = some latest :=
  App.Serve.step_writable s version id told latest ready subscribed was now

theorem changed_exactly_rejects_chatty :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id)
        (told latest : List App.Serve.Record),
        s.phase = .ready version →
          s.subscription = some id →
          s.told = some told →
          s.latest = some latest →
          (App.Serve.chatty App.Serve.step s .writable).2 =
              (if App.Serve.changes told latest = [] ∧ App.Serve.removed told latest = [] then []
              else
                [.notify "sessions/changed"
                    (App.Serve.update id (App.Serve.changes told latest)
                      (App.Serve.removed told latest))]) ∧
            (App.Serve.chatty App.Serve.step s .writable).1.subscription = some id ∧
            (App.Serve.chatty App.Serve.step s .writable).1.told = some latest ∧
            (App.Serve.chatty App.Serve.step s .writable).1.latest = some latest := by
  intro h
  -- with nothing changed, a free writer would still send an update
  have :=
    (h
        { stage := .ready "1", open? := some (.integer 1), toldRecords := some [],
          latestRecords := some [] }
        "1" (.integer 1) [] [] rfl rfl rfl rfl).1
  simp [App.Serve.chatty, App.Serve.changes, App.Serve.removed] at this

theorem screen_table_exact (s : App.Serve.State) (version : String) (id : App.Serve.Id)
    (told latest screen : App.Serve.Screen) (left : App.Serve.Log App.Serve.Line)
    (ready : s.phase = .ready version) :
    App.Serve.ScreenTable App.Serve.State.watching App.Serve.step App.Serve.result
      App.Serve.Screen.changes s id told latest screen left :=
  ⟨fun asked => App.Serve.watched_screen_opens s version id screen left ready asked, fun holds =>
    ⟨(App.Serve.watched_screen s version id told latest screen left ready holds).1,
      (App.Serve.watched_screen s version id told latest screen left ready holds).2,
      (App.Serve.flush_screen s version id told latest ready holds).1,
      (App.Serve.flush_screen s version id told latest ready holds).2⟩,
    App.Serve.changes_exact told latest⟩

theorem screen_table_exact_rejects_every_line :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id)
        (told latest screen : App.Serve.Screen) (left : App.Serve.Log App.Serve.Line),
        s.phase = .ready version →
          App.Serve.ScreenTable App.Serve.State.watching App.Serve.step App.Serve.result
            App.Serve.Screen.everyLine s id told latest screen left := by
  intro h
  -- an update of every line sends a line the subscriber holds already
  let line : App.Serve.Line := { text := [], spans := [] }
  let screen : App.Serve.Screen := { lines := [line], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h ({ stage := .ready "1" } : App.Serve.StateRec) "1" (.integer 1) screen screen screen {}
        rfl).2.2
  have := (exact.2.2.2.1 0 line).mp (by simp [App.Serve.Screen.everyLine, screen])
  simp [screen] at this

theorem screen_table_exact_rejects_first_change :
    ¬∀ (s : App.Serve.State) (version : String) (id : App.Serve.Id)
        (told latest screen : App.Serve.Screen) (left : App.Serve.Log App.Serve.Line),
        s.phase = .ready version →
          App.Serve.ScreenTable App.Serve.State.watching App.Serve.step App.Serve.result
            App.Serve.Screen.firstChange s id told latest screen left := by
  intro h
  -- an update of the first changed line alone leaves the second as the subscriber held it
  let before : App.Serve.Line := { text := [], spans := [] }
  let after : App.Serve.Line := { text := [0x41], spans := [] }
  let told : App.Serve.Screen := { lines := [before, before], cursor := ⟨0, 0, true⟩, title := "" }
  let latest : App.Serve.Screen := { lines := [after, after], cursor := ⟨0, 0, true⟩, title := "" }
  have exact :=
    (h ({ stage := .ready "1" } : App.Serve.StateRec) "1" (.integer 1) told latest latest {}
        rfl).2.2
  have := exact.1 1
  simp [App.Serve.Screen.View.line, App.Serve.Screen.firstChange, told, latest, before, after,
    List.lookup] at this

theorem table_one_renderer :
    App.Serve.Table.OneRenderer
      (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Vt.Vt.rowCount
      Vt.Vt.colCount Vt.Vt.getRow Render.utf8s Render.dropTrailingBlanks Render.rowText
      App.Serve.Screen.render App.Serve.Table.row App.Serve.Table.render
      App.Serve.Table.changes := App.Serve.Table.one_renderer

theorem table_one_renderer_rejects_unmarked :
    ¬App.Serve.Table.OneRenderer
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Vt.Vt.rowCount
        Vt.Vt.colCount Vt.Vt.getRow Render.utf8s Render.dropTrailingBlanks Render.rowText
        App.Serve.Screen.render App.Serve.Table.unmarked App.Serve.Table.render
        App.Serve.Table.changes :=
  -- a marked cell's runs drop its mark
  App.Serve.Table.rejects_unmarked

theorem table_one_renderer_rejects_spelled_shadow :
    ¬App.Serve.Table.OneRenderer
        (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) Vt.Vt.rowCount
        Vt.Vt.colCount Vt.Vt.getRow Render.utf8s Render.dropTrailingBlanks Render.rowText
        App.Serve.Screen.render App.Serve.Table.spelledShadow App.Serve.Table.render
        App.Serve.Table.changes :=
  -- a wide character's right half is spelled with the blank it holds
  App.Serve.Table.rejects_spelledShadow

theorem table_follows (s : App.Serve.State) (version : String) (ready : s.phase = .ready version) :
    App.Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result App.Api.answer
      Os.Answer.code App.Serve.Table.changes s := App.Serve.table_follows_spec s version ready

theorem table_follows_rejects_every_row :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          App.Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result
            App.Api.answer Os.Answer.code App.Serve.Table.everyRow s :=
  -- a frame of every row carries one the subscriber holds already
  App.Serve.table_follows_rejects_everyRow

theorem table_follows_rejects_first_row :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          App.Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result
            App.Api.answer Os.Answer.code App.Serve.Table.firstRow s :=
  -- a frame of the first changed row alone leaves the second as the subscriber held it
  App.Serve.table_follows_rejects_firstRow

theorem table_follows_rejects_kept_rows :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          App.Serve.TableFollows App.Serve.State.watching App.Serve.step App.Serve.result
            App.Api.answer Os.Answer.code App.Serve.Table.keepsRows s :=
  -- a frame of another size that keeps the grid's rows leaves a row of the new size blank
  App.Serve.table_follows_rejects_keepsRows

theorem table_follows_rejects_gridless :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          App.Serve.TableFollows App.Serve.State.watching (App.Serve.Table.gridless App.Serve.step)
            App.Serve.result App.Api.answer Os.Answer.code App.Serve.Table.changes s :=
  -- a table its session left answers its request with no frame of the grid the program left
  App.Serve.table_follows_rejects_gridless

theorem controls_reach (s : App.Serve.State) (version : String) (ready : s.phase = .ready version) :
    App.Serve.ControlsReach App.Serve.State.watching App.Serve.step App.Serve.result s :=
  App.Serve.controls_reach_spec s version ready

theorem controls_reach_rejects_unrelayed :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          App.Serve.ControlsReach App.Serve.State.watching (App.Serve.unrelayed App.Serve.step)
            App.Serve.result s :=
  -- a writable attach's keys are answered `done` and never reach its session
  App.Serve.controls_reach_rejects_unrelayed

theorem controls_reach_rejects_types_always :
    ¬∀ (s : App.Serve.State) (version : String),
        s.phase = .ready version →
          App.Serve.ControlsReach App.Serve.State.watching (App.Serve.typesAlways App.Serve.step)
            App.Serve.result s :=
  -- a read-only attach's keys reach its session though they are refused
  App.Serve.controls_reach_rejects_typesAlways

theorem table_controls :
    App.Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
      App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
      App.Serve.Table.Peer.Control.reader App.Serve.Table.Peer.step := App.Serve.Table.Peer.projects

theorem table_controls_rejects_frames_first :
    ¬App.Serve.Table.Peer.Projects (App.Serve.Table.Peer.framesFirst App.Serve.Table.Peer.start)
        App.Serve.Table.Peer.State.readOnly App.Serve.Table.Peer.State.version
        App.Serve.Table.Peer.State.ended App.Serve.Table.Peer.Control.reader
        App.Serve.Table.Peer.step :=
  -- its first line is a frame, not the hello
  App.Serve.Table.Peer.rejects_framesFirst

theorem table_controls_rejects_typist :
    ¬App.Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
        App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
        App.Serve.Table.Peer.Control.reader
        (App.Serve.Table.Peer.typist App.Serve.Table.Peer.step) :=
  -- a read-only peer hands `serve` the keys of a `ui/input` it refuses
  App.Serve.Table.Peer.rejects_typist

theorem table_controls_rejects_eager :
    ¬App.Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
        App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
        App.Serve.Table.Peer.Control.reader
        (App.Serve.Table.Peer.eager App.Serve.Table.Peer.step) :=
  -- a writable peer answers `ui/input` before `serve` took its keys
  App.Serve.Table.Peer.rejects_eager

theorem table_controls_rejects_late_parser :
    ¬App.Serve.Table.Peer.Projects App.Serve.Table.Peer.start App.Serve.Table.Peer.State.readOnly
        App.Serve.Table.Peer.State.version App.Serve.Table.Peer.State.ended
        App.Serve.Table.Peer.Control.reader
        (App.Serve.Table.Peer.lateParser App.Serve.Table.Peer.step) :=
  -- a peer whose table ended answers a line of the pane's
  App.Serve.Table.Peer.rejects_lateParser

end Linger
