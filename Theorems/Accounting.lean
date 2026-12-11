module

public import Linger.App.CoreCode.Client
public import Linger.Import.CoreCode.Resurrect
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Linger.Session.WorldSpec
public import Os.WorldSpec
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Answers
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
import all Linger.Session.Proofs.Ending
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

/-! # Part 6 of `Challenge.lean`, accounting: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem ending_protocol (o : Origin Vt.Vt) (pre : List Event) (ev : Event) :
    ((ev.ends true).isSome = true →
        (Session.impl.reach o pre).map (fun s => (Session.impl.step s ev).2) =
            (Session.impl.reach o pre).map
              (fun s =>
                Ending.effects ev (Session.impl.peers s)
                  ((Session.impl.step s ev).2.filter Effect.isOutput)) ∧
          (Session.impl.reach o (pre ++ [ev])).map Session.impl.screen =
            (Session.impl.reach o pre).map Session.impl.screen) ∧
      ((ev.ends true).isNone = true →
        (Session.impl.reach o pre).all (fun s => (Session.impl.step s ev).2.all (!·.final)) = true ∧
          ((∀ e ∈ pre, (e.ends true).isNone) →
            (Session.impl.reach o pre).all (fun s => (Session.impl.step s ev).2.all (!·.tells)) =
              true)) :=
  Session.ending_protocol_holds Handoff.load (fun _ _ _ h => Handoff.load_unended h) o pre ev

private theorem ending_protocol_rejects_recorded_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o pre).map
                  (fun s => (Session.recordsAlways Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.recordsAlways Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o pre).all
                  (fun s => (Session.recordsAlways Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                        pre).all
                    (fun s => (Session.recordsAlways Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon leaves an end record at a tick, which ends nothing
  have untouched := ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0)).2 rfl).1
  simp [Session.reach_boot, Session.trace, Session.recordsAlways, Effect.final] at untouched

theorem ending_protocol_rejects_recorded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.recordsAlways Session.impl).reach o pre).map (fun s => ((Session.Machine.recordsAlways Session.impl).step s ev).2) = ((Session.Machine.recordsAlways Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.recordsAlways Session.impl).peers s) (((Session.Machine.recordsAlways Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.recordsAlways Session.impl).reach o (pre ++ [ev])).map (Session.Machine.recordsAlways Session.impl).screen = ((Session.Machine.recordsAlways Session.impl).reach o pre).map (Session.Machine.recordsAlways Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.recordsAlways Session.impl).reach o pre).all (fun s => ((Session.Machine.recordsAlways Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.recordsAlways Session.impl).reach o pre).all (fun s => ((Session.Machine.recordsAlways Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_recorded_parts

private theorem ending_protocol_rejects_told_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  (fun s => (Session.tellsAlways Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.tellsAlways Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).all
                  (fun s => (Session.tellsAlways Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).all
                    (fun s => (Session.tellsAlways Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon tells connection 0 an exit at a tick, from a boot, before any ending
  have silent := ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0)).2 rfl).2 (by simp)
  simp [Session.reach_boot, Session.trace, Session.tellsAlways, Effect.tells] at silent

theorem ending_protocol_rejects_told :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.tellsAlways Session.impl).reach o pre).map (fun s => ((Session.Machine.tellsAlways Session.impl).step s ev).2) = ((Session.Machine.tellsAlways Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.tellsAlways Session.impl).peers s) (((Session.Machine.tellsAlways Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.tellsAlways Session.impl).reach o (pre ++ [ev])).map (Session.Machine.tellsAlways Session.impl).screen = ((Session.Machine.tellsAlways Session.impl).reach o pre).map (Session.Machine.tellsAlways Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.tellsAlways Session.impl).reach o pre).all (fun s => ((Session.Machine.tellsAlways Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.tellsAlways Session.impl).reach o pre).all (fun s => ((Session.Machine.tellsAlways Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_told_parts

private theorem ending_protocol_rejects_dropped_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  (fun s => (Session.without Effect.isFinalScreen Session.step s ev).2) =
                (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.without Effect.isFinalScreen Session.step s ev).2.filter
                        Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).all
                  (fun s =>
                    (Session.without Effect.isFinalScreen Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load
                        (Session.without Effect.isFinalScreen Session.step) o pre).all
                    (fun s =>
                      (Session.without Effect.isFinalScreen Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon keeps no final screen when the program ends by itself
  have effects :=
    Option.some.inj ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.childExited .unknown)).1 rfl).1
  have kept := congrArg (Effect.finalScreen ∈ ·) effects
  simp [Session.without, Effect.isFinalScreen, Ending.effects, Event.ends, Event.stopsAt] at kept

theorem ending_protocol_rejects_dropped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).map (fun s => ((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2) = ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.without Effect.isFinalScreen Session.impl).peers s) (((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o (pre ++ [ev])).map (Session.Machine.without Effect.isFinalScreen Session.impl).screen = ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).map (Session.Machine.without Effect.isFinalScreen Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.without Effect.isFinalScreen Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.isFinalScreen Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_dropped_parts

private theorem ending_protocol_rejects_unstopped_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.stops Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.without Effect.stops Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.stops Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                        pre).all
                    (fun s => (Session.without Effect.stops Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon tells how a program ended by itself without ending what outlives it
  have effects :=
    Option.some.inj ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.childExited .unknown)).1 rfl).1
  have stopped := congrArg (Effect.stopProgram ∈ ·) effects
  simp [Session.without, Effect.stops, Ending.effects, Event.ends, Event.stopsAt] at stopped

theorem ending_protocol_rejects_unstopped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.without Effect.stops Session.impl).reach o pre).map (fun s => ((Session.Machine.without Effect.stops Session.impl).step s ev).2) = ((Session.Machine.without Effect.stops Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.without Effect.stops Session.impl).peers s) (((Session.Machine.without Effect.stops Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.without Effect.stops Session.impl).reach o (pre ++ [ev])).map (Session.Machine.without Effect.stops Session.impl).screen = ((Session.Machine.without Effect.stops Session.impl).reach o pre).map (Session.Machine.without Effect.stops Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.without Effect.stops Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.stops Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.without Effect.stops Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.stops Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_unstopped_parts

private theorem ending_protocol_rejects_unsaved_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.saves Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.without Effect.saves Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.saves Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                        pre).all
                    (fun s => (Session.without Effect.saves Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon keeps no checkpoint when a stop signal saves the session
  have effects := Option.some.inj ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.signal 15)).1 rfl).1
  have saved := congrArg (Effect.checkpoint ∈ ·) effects
  simp [Session.without, Effect.saves, Ending.effects, Event.ends, Event.stopsAt] at saved

theorem ending_protocol_rejects_unsaved :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.without Effect.saves Session.impl).reach o pre).map (fun s => ((Session.Machine.without Effect.saves Session.impl).step s ev).2) = ((Session.Machine.without Effect.saves Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.without Effect.saves Session.impl).peers s) (((Session.Machine.without Effect.saves Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.without Effect.saves Session.impl).reach o (pre ++ [ev])).map (Session.Machine.without Effect.saves Session.impl).screen = ((Session.Machine.without Effect.saves Session.impl).reach o pre).map (Session.Machine.without Effect.saves Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.without Effect.saves Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.saves Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.without Effect.saves Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.saves Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_unsaved_parts

private theorem ending_protocol_rejects_silent_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.tells Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.without Effect.tells Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.tells Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                        pre).all
                    (fun s => (Session.without Effect.tells Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon tells a connection attached to the session nothing of how its program ended
  have effects :=
    Option.some.inj
      ((h (.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1, .msg 1 (.attach .writable 80 24)]
              (.childExited .unknown)).1
          rfl).1
  dsimp only at effects
  have same :=
    Session.trace_states Session.step (Session.without Effect.tells Session.step) fun _ _ => rfl
  rw [same] at effects
  have attached := Session.attached_peer_witness
  generalize
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)]).1 =
    s at effects attached
  have told :
    Effect.send 1 (.ended .unknown) ∈
      (Session.without Effect.tells Session.step s (.childExited .unknown)).2 := by
    rw [effects, Session.Ending.effects_of _ _ _ rfl]
    exact
      List.mem_append_left _ <|
        List.mem_append_left _ <|
        List.mem_append_right _ <|
        List.mem_flatMap.mpr
          ⟨_, List.mem_filter.mpr ⟨attached, rfl⟩, List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩
  simp [Session.without, Effect.tells] at told

theorem ending_protocol_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.without Effect.tells Session.impl).reach o pre).map (fun s => ((Session.Machine.without Effect.tells Session.impl).step s ev).2) = ((Session.Machine.without Effect.tells Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.without Effect.tells Session.impl).peers s) (((Session.Machine.without Effect.tells Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.without Effect.tells Session.impl).reach o (pre ++ [ev])).map (Session.Machine.without Effect.tells Session.impl).screen = ((Session.Machine.without Effect.tells Session.impl).reach o pre).map (Session.Machine.without Effect.tells Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.without Effect.tells Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.tells Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.without Effect.tells Session.impl).reach o pre).all (fun s => ((Session.Machine.without Effect.tells Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_silent_parts

private theorem ending_protocol_rejects_hung_up_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  (fun s => (Session.closesFirst Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.peers
                      ((Session.closesFirst Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).all
                  (fun s => (Session.closesFirst Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).all
                    (fun s => (Session.closesFirst Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon hangs up on each connection before it tells how the session ended
  have effects :=
    Option.some.inj
      ((h (.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1, .msg 1 (.attach .writable 80 24)]
              (.childExited .unknown)).1
          rfl).1
  dsimp only at effects
  have same := Session.trace_states Session.step (Session.closesFirst Session.step) fun _ _ => rfl
  rw [same] at effects
  have attached := Session.attached_peer_witness
  generalize
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)]).1 =
    s at effects attached
  have closed : Effect.close 1 ∈ (Session.step s (.childExited .unknown)).2 := by
    rw [Session.step_ending_effects s _ rfl, Session.Ending.effects_of _ _ _ rfl]
    exact List.mem_append_left _ <| List.mem_append_right _ <| List.mem_map.mpr ⟨_, attached, rfl⟩
  rw [Session.Ending.effects_of _ _ _ rfl] at effects
  simp only [Session.closesFirst] at effects
  cases first : (Session.step s (.childExited .unknown)).2.filter Effect.closes with
  | nil =>
    have kept : Effect.close 1 ∈ (Session.step s (.childExited .unknown)).2.filter Effect.closes :=
      List.mem_filter.mpr ⟨closed, rfl⟩
    rw [first] at kept
    cases kept
  | cons x
    rest =>
    have closes : x.closes = true := by
      have : x ∈ (Session.step s (.childExited .unknown)).2.filter Effect.closes := by
        rw [first]
        exact List.mem_cons_self
      exact (List.mem_filter.mp this).2
    rw [first] at effects
    simp only [Event.stopsAt, List.cons_append, List.append_assoc] at effects
    obtain ⟨rfl, -⟩ := List.cons.inj effects
    simp [Effect.closes] at closes

theorem ending_protocol_rejects_hung_up :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.closesFirst Session.impl).reach o pre).map (fun s => ((Session.Machine.closesFirst Session.impl).step s ev).2) = ((Session.Machine.closesFirst Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.closesFirst Session.impl).peers s) (((Session.Machine.closesFirst Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.closesFirst Session.impl).reach o (pre ++ [ev])).map (Session.Machine.closesFirst Session.impl).screen = ((Session.Machine.closesFirst Session.impl).reach o pre).map (Session.Machine.closesFirst Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.closesFirst Session.impl).reach o pre).all (fun s => ((Session.Machine.closesFirst Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.closesFirst Session.impl).reach o pre).all (fun s => ((Session.Machine.closesFirst Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_hung_up_parts

private theorem ending_protocol_rejects_unvalidated_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.decode Session.step o pre).map
                  (fun s => (Session.step s ev).2) =
                (Session.reach State.boot Handoff.decode Session.step o pre).map
                  (fun s =>
                    Ending.effects ev s.peers ((Session.step s ev).2.filter Effect.isOutput)) ∧
              (Session.reach State.boot Handoff.decode Session.step o (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.decode Session.step o pre).map State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.decode Session.step o pre).all
                  (fun s => (Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.decode Session.step o pre).all
                    (fun s => (Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- a new image that takes every handoff that decodes resumes an ended session, and tells a
  -- connection that waits how it ended, though no event it stepped ended it
  obtain ⟨s, w, decoded, -, told⟩ := Handoff.ended_handoff
  have silent :=
    ((h (.handed (Handoff.encode s w)) [] (.msg 1 .wait)).2 rfl).2 (by simp)
  simp only [Session.reach, Origin.start, decoded, Option.map_some, Session.trace,
    Option.all_some] at silent
  obtain ⟨e, mem, yes⟩ := List.any_eq_true.mp told
  have no := List.all_eq_true.mp silent e mem
  simp [yes] at no

theorem ending_protocol_rejects_unvalidated :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event), ((ev.ends true).isSome = true → ((Session.Machine.unvalidated Session.impl).reach o pre).map (fun s => ((Session.Machine.unvalidated Session.impl).step s ev).2) = ((Session.Machine.unvalidated Session.impl).reach o pre).map (fun s => Ending.effects ev ((Session.Machine.unvalidated Session.impl).peers s) (((Session.Machine.unvalidated Session.impl).step s ev).2.filter Effect.isOutput)) ∧ ((Session.Machine.unvalidated Session.impl).reach o (pre ++ [ev])).map (Session.Machine.unvalidated Session.impl).screen = ((Session.Machine.unvalidated Session.impl).reach o pre).map (Session.Machine.unvalidated Session.impl).screen) ∧ ((ev.ends true).isNone = true → ((Session.Machine.unvalidated Session.impl).reach o pre).all (fun s => ((Session.Machine.unvalidated Session.impl).step s ev).2.all (!·.final)) = true ∧ ((∀ e ∈ pre, (e.ends true).isNone) → ((Session.Machine.unvalidated Session.impl).reach o pre).all (fun s => ((Session.Machine.unvalidated Session.impl).step s ev).2.all (!·.tells)) = true)) :=
  ending_protocol_rejects_unvalidated_parts

theorem ending_protocol_rejects_noted :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            ((Session.Machine.notesEnd Session.impl).reach o pre).map
                  (fun s => ((Session.Machine.notesEnd Session.impl).step s ev).2) =
                ((Session.Machine.notesEnd Session.impl).reach o pre).map
                  (fun s =>
                    Ending.effects ev ((Session.Machine.notesEnd Session.impl).peers s)
                      (((Session.Machine.notesEnd Session.impl).step s ev).2.filter
                        Effect.isOutput)) ∧
              ((Session.Machine.notesEnd Session.impl).reach o (pre ++ [ev])).map
                  (Session.Machine.notesEnd Session.impl).screen =
                ((Session.Machine.notesEnd Session.impl).reach o pre).map
                  (Session.Machine.notesEnd Session.impl).screen) ∧
          ((ev.ends true).isNone = true →
            ((Session.Machine.notesEnd Session.impl).reach o pre).all
                  (fun s => ((Session.Machine.notesEnd Session.impl).step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                ((Session.Machine.notesEnd Session.impl).reach o pre).all
                    (fun s =>
                      ((Session.Machine.notesEnd Session.impl).step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  -- the wrong daemon writes `[exited]` on the screen as the program ends by itself, which moves
  -- the cursor
  have kept :=
    congrArg (Option.map Vt.Vt.cursorPos)
      ((h (.boot (Vt.Vt.init 20 1) [] []) [] (.childExited .unknown)).1 rfl).2
  revert kept
  decide +kernel

theorem stops_exactly (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
    (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone) (member reaches : Nat → Nat → Bool)
    (group : Os.Signal.Group member reaches) (program : Nat) (alive : List Nat)
    (members : alive.all (member program) = true) :
    (Session.impl.reach o pre).all
          (fun s =>
            !((Session.impl.step s ev).2.any Effect.stops) ||
              ((ev.ends true).isSome || ev.kills (Session.impl.client? s))) =
        true ∧
      (Session.impl.reach o pre).all
          (fun s =>
            (!((Session.impl.step s ev).2.any Effect.saves) ||
                (ev.isTick || ev.leaves (Session.impl.client? s) ||
                  (ev.ends true).isSome)) &&
              (!((Session.impl.step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
        true ∧
      (Session.impl.reach o pre).all
          (fun s =>
            !(Event.msg id m).kills (Session.impl.client? s) ||
              Kill.only id (Session.impl.step s (.msg id m)).2) =
        true ∧
      (Session.impl.reach o (pre ++ [.msg id m])).map Session.impl.screen =
        (Session.impl.reach o pre).map
          (fun s =>
            bif (Event.msg id m).kills (Session.impl.client? s) then
              Session.impl.screen s
            else Session.impl.screen (Session.impl.step s (.msg id m)).1) ∧
      (Session.impl.reach o pre).all
          (fun s => (Session.impl.step s (.closed id)).2.all Effect.closeOnly) =
        true ∧
      (Session.impl.reach o (pre ++ [.closed id])).map Session.impl.screen =
        (Session.impl.reach o pre).map Session.impl.screen ∧
      (Session.process.ending.head?.map (·.signal)) = some 1 ∧
      Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
        [] :=
  Session.stops_exactly_holds Handoff.load o pre ev id m gone ends member reaches group program
    alive members

theorem stops_exactly_rejects_exits :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.killExits Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills
                                ((Session.Machine.killExits Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.killExits Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves
                                  ((Session.Machine.killExits Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.killExits Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.killExits Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.killExits Session.impl).step s (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.killExits Session.impl).screen =
                      ((Session.Machine.killExits Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.killExits Session.impl).client? s) then
                            (Session.Machine.killExits Session.impl).screen s
                          else
                            (Session.Machine.killExits Session.impl).screen
                              ((Session.Machine.killExits Session.impl).step s (.msg id m)).1) ∧
                    ((Session.Machine.killExits Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.killExits Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.killExits Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.killExits Session.impl).screen =
                      ((Session.Machine.killExits Session.impl).reach o pre).map
                        (Session.Machine.killExits Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  -- the wrong daemon takes a writer's kill for its own end: it exits, leaving the program running
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.tick 0) 1 .kill (fun _ _ _ => true) (fun _ _ _ => rfl) (fun _ _ => true)
        (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.1
      (by decide +kernel)

theorem stops_exactly_rejects_closed :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.stopsOnClose Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills
                                ((Session.Machine.stopsOnClose Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.stopsOnClose Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves
                                  ((Session.Machine.stopsOnClose Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.stopsOnClose Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.stopsOnClose Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.stopsOnClose Session.impl).step s (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.stopsOnClose Session.impl).screen =
                      ((Session.Machine.stopsOnClose Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.stopsOnClose Session.impl).client? s) then
                            (Session.Machine.stopsOnClose Session.impl).screen s
                          else
                            (Session.Machine.stopsOnClose Session.impl).screen
                              ((Session.Machine.stopsOnClose Session.impl).step s (.msg id m)).1) ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.stopsOnClose Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.stopsOnClose Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.stopsOnClose Session.impl).screen =
                      ((Session.Machine.stopsOnClose Session.impl).reach o pre).map
                        (Session.Machine.stopsOnClose Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  -- the wrong daemon stops the program when a connection closes, which no ending or kill asked
  intro h
  exact
    absurd (h (.boot (Vt.Vt.init 1 1) [] []) [] (.closed 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl) (fun _ _ => true)
        (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).1
      (by decide +kernel)

theorem stops_exactly_rejects_exits_on_close :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.exitsOnClose Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills
                                ((Session.Machine.exitsOnClose Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.exitsOnClose Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves
                                  ((Session.Machine.exitsOnClose Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.exitsOnClose Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.exitsOnClose Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.exitsOnClose Session.impl).step s (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.exitsOnClose Session.impl).screen =
                      ((Session.Machine.exitsOnClose Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.exitsOnClose Session.impl).client? s) then
                            (Session.Machine.exitsOnClose Session.impl).screen s
                          else
                            (Session.Machine.exitsOnClose Session.impl).screen
                              ((Session.Machine.exitsOnClose Session.impl).step s (.msg id m)).1) ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.exitsOnClose Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.exitsOnClose Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.exitsOnClose Session.impl).screen =
                      ((Session.Machine.exitsOnClose Session.impl).reach o pre).map
                        (Session.Machine.exitsOnClose Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  -- the wrong daemon exits as a connection closes, which asks no more than a save and the report
  -- that the program lost focus
  intro h
  exact
    absurd (h (.boot (Vt.Vt.init 1 1) [] []) [] (.closed 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl) (fun _ _ => true)
        (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.2.2.1
      (by decide +kernel)

theorem stops_exactly_rejects_pid :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.impl.reach o pre).all
                        (fun s =>
                          !((Session.impl.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills (Session.impl.client? s))) =
                      true ∧
                    (Session.impl.reach o pre).all
                        (fun s =>
                          (!((Session.impl.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves (Session.impl.client? s) ||
                                (ev.ends true).isSome)) &&
                            (!((Session.impl.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.impl.reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills (Session.impl.client? s) ||
                            Kill.only id (Session.impl.step s (.msg id m)).2) =
                      true ∧
                    (Session.impl.reach o (pre ++ [.msg id m])).map Session.impl.screen =
                      (Session.impl.reach o pre).map
                        (fun s =>
                          bif (Event.msg id m).kills (Session.impl.client? s) then
                            Session.impl.screen s
                          else Session.impl.screen (Session.impl.step s (.msg id m)).1) ∧
                    (Session.impl.reach o pre).all
                        (fun s => (Session.impl.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.impl.reach o (pre ++ [.closed id])).map Session.impl.screen =
                      (Session.impl.reach o pre).map Session.impl.screen ∧
                    ((Process.pidOnly Session.process).ending.head?.map (·.signal)) = some 1 ∧
                    (Process.pidOnly Session.process).ending.foldl
                        (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  -- a group of two, the program 0 and its job 1, where every signal ends what it reaches: the
  -- job, which no signal to the program alone reaches, outlives the stop
  intro h
  have ends : Signal.Ends fun _ _ _ => true := fun _ _ _ => rfl
  have group : Os.Signal.Group (fun _ _ => true) fun _ _ => true := fun _ _ _ => rfl
  have survives :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info _ ends _ _ group 0 [1] rfl).2.2.2.2.2.2.2
  exact absurd survives (by decide)

/-- A conjunction that holds at the state a trace reaches holds of its first conjunct. -/
private theorem all_and_left {α : Type} {o : Option α} {p q : α → Bool}
    (h : o.all (fun s => p s && q s) = true) : o.all p = true := by
  cases o <;> simp_all

/-- A conjunction that holds at the state a trace reaches holds of its second conjunct. -/
private theorem all_and_right {α : Type} {o : Option α} {p q : α → Bool}
    (h : o.all (fun s => p s && q s) = true) : o.all q = true := by
  cases o <;> simp_all

theorem stops_exactly_rejects_saves_on_output :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.savesOnOutput Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.savesOnOutput Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills ((Session.Machine.savesOnOutput Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.savesOnOutput Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.savesOnOutput Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves
                                  ((Session.Machine.savesOnOutput Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.savesOnOutput Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.savesOnOutput Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.savesOnOutput Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.savesOnOutput Session.impl).step s (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.savesOnOutput Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.savesOnOutput Session.impl).screen =
                      ((Session.Machine.savesOnOutput Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.savesOnOutput Session.impl).client? s) then
                            (Session.Machine.savesOnOutput Session.impl).screen s
                          else
                            (Session.Machine.savesOnOutput Session.impl).screen
                              ((Session.Machine.savesOnOutput Session.impl).step s (.msg id m)).1) ∧
                    ((Session.Machine.savesOnOutput Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.savesOnOutput Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.savesOnOutput Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.savesOnOutput Session.impl).screen =
                      ((Session.Machine.savesOnOutput Session.impl).reach o pre).map
                        (Session.Machine.savesOnOutput Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  intro h
  -- the wrong daemon saves at a chunk of output, which is no tick, no leaving and no ending
  have saves :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.ptyOut [0x41]) 0 .info (fun _ _ _ => true)
        (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.1
  exact absurd (all_and_left saves) (by decide +kernel)

theorem stops_exactly_rejects_drops_on_failure :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.dropsOnFailure Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.dropsOnFailure Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills ((Session.Machine.dropsOnFailure Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.dropsOnFailure Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.dropsOnFailure Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves
                                  ((Session.Machine.dropsOnFailure Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.dropsOnFailure Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.dropsOnFailure Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.dropsOnFailure Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.dropsOnFailure Session.impl).step s
                                  (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.dropsOnFailure Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.dropsOnFailure Session.impl).screen =
                      ((Session.Machine.dropsOnFailure Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.dropsOnFailure Session.impl).client? s) then
                            (Session.Machine.dropsOnFailure Session.impl).screen s
                          else
                            (Session.Machine.dropsOnFailure Session.impl).screen
                              ((Session.Machine.dropsOnFailure Session.impl).step s
                                  (.msg id m)).1) ∧
                    ((Session.Machine.dropsOnFailure Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.dropsOnFailure Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.dropsOnFailure Session.impl).reach o
                            (pre ++ [.closed id])).map
                        (Session.Machine.dropsOnFailure Session.impl).screen =
                      ((Session.Machine.dropsOnFailure Session.impl).reach o pre).map
                        (Session.Machine.dropsOnFailure Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  intro h
  -- the wrong daemon drops the checkpoint as a save fails, which ends nothing
  have drops :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] .checkpointFailed 0 .info (fun _ _ _ => true)
        (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.1
  exact absurd (all_and_right drops) (by decide +kernel)

theorem stops_exactly_rejects_noted_kill :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.notesKill Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.notesKill Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills ((Session.Machine.notesKill Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.notesKill Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.notesKill Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves ((Session.Machine.notesKill Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.notesKill Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.notesKill Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.notesKill Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.notesKill Session.impl).step s (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.notesKill Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.notesKill Session.impl).screen =
                      ((Session.Machine.notesKill Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.notesKill Session.impl).client? s) then
                            (Session.Machine.notesKill Session.impl).screen s
                          else
                            (Session.Machine.notesKill Session.impl).screen
                              ((Session.Machine.notesKill Session.impl).step s (.msg id m)).1) ∧
                    ((Session.Machine.notesKill Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.notesKill Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.notesKill Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.notesKill Session.impl).screen =
                      ((Session.Machine.notesKill Session.impl).reach o pre).map
                        (Session.Machine.notesKill Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  intro h
  -- the wrong daemon writes `[killed]` on the screen as it heeds a writer's kill, which moves the
  -- cursor
  have kept :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 20 1) [] []) [.connected 1] (.tick 0) 1 .kill (fun _ _ _ => true)
          (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 []
          rfl).2.2.2.1
  revert kept
  decide +kernel

theorem stops_exactly_rejects_noted_close :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  ((Session.Machine.notesClose Session.impl).reach o pre).all
                        (fun s =>
                          !(((Session.Machine.notesClose Session.impl).step s ev).2.any
                                Effect.stops) ||
                            ((ev.ends true).isSome ||
                              ev.kills ((Session.Machine.notesClose Session.impl).client? s))) =
                      true ∧
                    ((Session.Machine.notesClose Session.impl).reach o pre).all
                        (fun s =>
                          (!(((Session.Machine.notesClose Session.impl).step s ev).2.any
                                  Effect.saves) ||
                              (ev.isTick ||
                                ev.leaves ((Session.Machine.notesClose Session.impl).client? s) ||
                                (ev.ends true).isSome)) &&
                            (!(((Session.Machine.notesClose Session.impl).step s ev).2.any
                                  Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    ((Session.Machine.notesClose Session.impl).reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills
                                ((Session.Machine.notesClose Session.impl).client? s) ||
                            Kill.only id
                              ((Session.Machine.notesClose Session.impl).step s (.msg id m)).2) =
                      true ∧
                    ((Session.Machine.notesClose Session.impl).reach o (pre ++ [.msg id m])).map
                        (Session.Machine.notesClose Session.impl).screen =
                      ((Session.Machine.notesClose Session.impl).reach o pre).map
                        (fun s =>
                          bif
                              (Event.msg id m).kills
                                ((Session.Machine.notesClose Session.impl).client? s) then
                            (Session.Machine.notesClose Session.impl).screen s
                          else
                            (Session.Machine.notesClose Session.impl).screen
                              ((Session.Machine.notesClose Session.impl).step s (.msg id m)).1) ∧
                    ((Session.Machine.notesClose Session.impl).reach o pre).all
                        (fun s =>
                          ((Session.Machine.notesClose Session.impl).step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    ((Session.Machine.notesClose Session.impl).reach o (pre ++ [.closed id])).map
                        (Session.Machine.notesClose Session.impl).screen =
                      ((Session.Machine.notesClose Session.impl).reach o pre).map
                        (Session.Machine.notesClose Session.impl).screen ∧
                    (Session.process.ending.head?.map (·.signal)) = some 1 ∧
                    Session.process.ending.foldl (Stop.survivors (Stop.reach program reaches) gone)
                        alive =
                      [] := by
  intro h
  -- the wrong daemon writes `[detached]` on the screen as a connection closes, which moves the
  -- cursor
  have kept :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 20 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true)
          (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 []
          rfl).2.2.2.2.2.1
  revert kept
  decide +kernel

theorem stops_exactly_rejects_term_first :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.impl.reach o pre).all
                        (fun s =>
                          !((Session.impl.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills (Session.impl.client? s))) =
                      true ∧
                    (Session.impl.reach o pre).all
                        (fun s =>
                          (!((Session.impl.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves (Session.impl.client? s) ||
                                (ev.ends true).isSome)) &&
                            (!((Session.impl.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.impl.reach o pre).all
                        (fun s =>
                          !(Event.msg id m).kills (Session.impl.client? s) ||
                            Kill.only id (Session.impl.step s (.msg id m)).2) =
                      true ∧
                    (Session.impl.reach o (pre ++ [.msg id m])).map Session.impl.screen =
                      (Session.impl.reach o pre).map
                        (fun s =>
                          bif (Event.msg id m).kills (Session.impl.client? s) then
                            Session.impl.screen s
                          else Session.impl.screen (Session.impl.step s (.msg id m)).1) ∧
                    (Session.impl.reach o pre).all
                        (fun s => (Session.impl.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.impl.reach o (pre ++ [.closed id])).map Session.impl.screen =
                      (Session.impl.reach o pre).map Session.impl.screen ∧
                    ((Process.termFirst Session.process).ending.head?.map (·.signal)) = some 1 ∧
                    (Process.termFirst Session.process).ending.foldl
                        (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  intro h
  -- the wrong stop's first signal is SIGTERM
  have first :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true)
        (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 []
        rfl).2.2.2.2.2.2.1
  exact absurd first (by decide +kernel)

theorem answers_true (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave) :
    App.AnswersTrue.of Session.store Import.impl App.client Session.process Session.impl afterSave :=
  App.answers_true_holds afterSave kept

private theorem answers_true_rejects_hangup_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store (Import.Importer.hangsUp Import.impl) App.client Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a dismissal that leaves the record of a program a hangup killed
  have read := ((h some (fun _ => rfl)).1 none none 0).1
  simp only [Import.Importer.hangsUp] at read
  rw [store_readRecord, store_writeRecord, Record.answer_ended] at read
  cases read

theorem answers_true_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store (Import.Importer.hangsUp Import.impl) App.client Session.process Session.impl afterSave :=
  answers_true_rejects_hangup_parts

private theorem answers_true_rejects_resume_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.alwaysResumes App.client) Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a visit that resumes an ended session, whose record says how it ended
  have shown := ((h some (fun _ => rfl)).2.1 false .unknown 0 none).1
  simp [App.Client.alwaysResumes] at shown

theorem answers_true_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl (App.Client.alwaysResumes App.client) Session.process Session.impl afterSave :=
  answers_true_rejects_resume_parts

private theorem answers_true_rejects_unknown_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue (Checkpoint.Store.unknowing Session.store) Import.impl App.client Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a reader that reads every record as an ending linger did not see, a dismissal's too
  exact absurd ((h some (fun _ => rfl)).1 none none 0).1 (by simp [Checkpoint.Store.unknowing])

theorem answers_true_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of (Checkpoint.Store.unknowing Session.store) Import.impl App.client Session.process Session.impl afterSave :=
  answers_true_rejects_unknown_parts

private theorem answers_true_rejects_running_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a daemon whose end records all say its program still runs, a dismissal's too
  have read := ((h some (fun _ => rfl)).1 none none 0).1
  simp [Checkpoint.Store.alwaysRunning, Record.answer_running] at read

theorem answers_true_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client Session.process Session.impl afterSave :=
  answers_true_rejects_running_parts

private theorem answers_true_rejects_failed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.waitFails App.client) Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a wait that answers every look as an ending it did not see
  have told := ((h some (fun _ => rfl)).2.2.1 none none 0 (.program (.exited 0))).1
  simp [App.Client.waitFails] at told

theorem answers_true_rejects_failed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl (App.Client.waitFails App.client) Session.process Session.impl afterSave :=
  answers_true_rejects_failed_parts

private theorem answers_true_rejects_drain_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.drainOnly App.client Session.process.drainTimeoutMs) Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a wait that gives up on a held name once a drain has passed, while the ending's signals may
  -- still run
  have k := (h some (fun _ => rfl)).2.2.2.1 none (some 0) Session.process.drainTimeoutMs .held
  exact k.2.2 rfl 0 rfl (by decide) (by decide)

theorem answers_true_rejects_drain :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl (App.Client.drainOnly App.client Session.process.drainTimeoutMs) Session.process Session.impl afterSave :=
  answers_true_rejects_drain_parts

private theorem answers_true_rejects_unread_patience_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.unreadPatience App.client Session.process.drainTimeoutMs) Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a declared patience of a drain, while the wait looks on at a held name until its own passed
  have k := (h some (fun _ => rfl)).2.2.2.1 none (some 0) Session.process.drainTimeoutMs .held
  exact
    absurd (k.1.mpr (.inr (.inr ⟨rfl, 0, rfl, by simp [App.Client.unreadPatience]⟩)))
      (by decide)

theorem answers_true_rejects_unread_patience :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl (App.Client.unreadPatience App.client Session.process.drainTimeoutMs) Session.process Session.impl afterSave :=
  answers_true_rejects_unread_patience_parts

private theorem answers_true_rejects_slow_drain_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl App.client (Process.slowDrain Session.process) Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a kill that gives up on a held name once its patience passed, while a longer drain and the
  -- ending's signals may still run
  have k := (h some (fun _ => rfl)).2.2.2.2.1 0 App.client.heldNameMs .held
  have still := k.2.2.2.2 (by decide)
  revert still
  decide

theorem answers_true_rejects_slow_drain :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl App.client (Process.slowDrain Session.process) Session.impl afterSave :=
  answers_true_rejects_slow_drain_parts

private theorem answers_true_rejects_lock_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.byLock App.client) Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a name a newer session took, which the rule before this one never reads as an ending
  have done := (((h some (fun _ => rfl)).2.2.2.2.1 0 0 .newer).1).mpr (.inr rfl)
  simp only [App.Client.byLock, App.client_heldNameMs] at done
  exact App.Kill.byLock_newer 0 0 done

theorem answers_true_rejects_lock :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl (App.Client.byLock App.client) Session.process Session.impl afterSave :=
  answers_true_rejects_lock_parts

private theorem answers_true_rejects_saved_unknown_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl App.client Session.process Session.outcomeFields (fun (e : Ending) => Session.endingFields (if e = .saved 15 then .program .unknown else e)) afterSave := by
  intro h
  -- a reader that hears a saved session as one whose program's ending is unknown
  have same := (h some (fun _ => rfl)).2.2.2.2.2.2.2 (.saved 15) (.program .unknown) (by simp)
  cases same

theorem answers_true_rejects_saved_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl App.client Session.process (Session.Machine.savedUnknown Session.impl) afterSave :=
  answers_true_rejects_saved_unknown_parts

private theorem answers_true_rejects_silence_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl App.client Session.process (fun (_ : Outcome) => ([] : List (String × String))) Session.endingFields afterSave := by
  intro h
  -- a listing of end records that reports no ending at all
  exact
    Session.outcomeFields_ne_nil (.exited 0)
      ((Session.endingFields_program _).symm.trans ((h some (fun _ => rfl)).2.2.2.2.2.2.1 _))

theorem answers_true_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl App.client Session.process (Session.Machine.silent Session.impl) afterSave :=
  answers_true_rejects_silence_parts

private theorem answers_true_rejects_unconfirmed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.unconfirmed App.client) Session.process Session.outcomeFields Session.endingFields afterSave := by
  intro h
  -- a send that answers done of a daemon that never answered the `info` after its frames
  have told := (h some (fun _ => rfl)).2.2.2.2.2.1 .silent
  simp [App.Client.unconfirmed] at told

theorem answers_true_rejects_unconfirmed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)), Record.Kept afterSave → App.AnswersTrue.of Session.store Import.impl (App.Client.unconfirmed App.client) Session.process Session.impl afterSave :=
  answers_true_rejects_unconfirmed_parts

theorem answers_true_rejects_saved_as_killed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.savedAsKilled App.client Session.store) Session.process Session.impl
            afterSave := by
  intro h
  -- an attach that tells a saved session as one its signal killed, and discards it
  have visit := ((h some (fun _ => rfl)).2.1 false .unknown 15 none).2.1
  simp only [App.Client.savedAsKilled] at visit
  rw [store_readRecord, store_writeRecord, Record.answer_saved] at visit
  simp at visit

theorem answers_true_rejects_visits_as_waits :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.visitsAsWaits App.client Session.store) Session.process Session.impl
            afterSave := by
  intro h
  -- an attach that tells a running session's record as an ending linger did not see
  have visit := ((h some (fun _ => rfl)).2.1 false .unknown 15 none).2.2.1
  simp only [App.Client.visitsAsWaits] at visit
  rw [store_readRecord, store_writeRecord, Record.answer_running] at visit
  simp at visit

theorem answers_true_rejects_missing_ended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.missingEnded App.client)
            Session.process Session.impl afterSave := by
  intro h
  -- an attach that tells a name with no record as an ending linger did not see
  have visit := ((h some (fun _ => rfl)).2.1 false .unknown 15 none).2.2.2
  simp [App.Client.missingEnded] at visit

theorem answers_true_rejects_waits_on_saved :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitsOnSaved App.client)
            Session.process Session.impl afterSave := by
  intro h
  -- a wait that looks again at a saved session's record
  have told := ((h some (fun _ => rfl)).2.2.1 none none 0 (.saved 15)).2
  simp [App.Client.waitsOnSaved] at told

theorem answers_true_rejects_restarted_hold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.restartsHold App.client)
            Session.process Session.impl afterSave := by
  intro h
  -- a wait that counts a name held since 0 from its look at 1
  have again :=
    ((h some (fun _ => rfl)).2.2.2.1 none (some 0) 1 .held).2.1 rfl (fun _ due => nomatch due)
      (fun _ since => by cases since; decide +kernel)
  revert again
  decide +kernel

theorem answers_true_rejects_late_asked :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .asked)
            Session.process Session.impl afterSave := by
  intro h
  -- a kill that says it timed out of a daemon that still answers as itself past its patience
  have k := ((h some (fun _ => rfl)).2.2.2.2.1 0 App.client.heldNameMs .asked).2.1
  exact absurd (k.mpr ⟨rfl, by decide +kernel⟩) (by decide +kernel)

theorem answers_true_rejects_late_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .held)
            Session.process Session.impl afterSave := by
  intro h
  -- a kill that says it timed out of a name held past its patience
  have k := ((h some (fun _ => rfl)).2.2.2.2.1 0 App.client.heldNameMs .held).2.2.1
  exact absurd (k.mpr ⟨rfl, by decide +kernel⟩) (by decide +kernel)

theorem answers_true_rejects_looks_once :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.looksOnce App.client)
            Session.process Session.impl afterSave := by
  intro h
  -- a kill that answers at its first look, as the daemon it asked takes its request
  have k := ((h some (fun _ => rfl)).2.2.2.2.1 0 0 .asked).2.2.2.1
  exact absurd (k.mpr ⟨.inl rfl, by decide +kernel⟩) (by decide +kernel)

theorem daemon_performs_model {S Plan : Type} (step : S → Event → S × List (Effect Plan))
    {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
    (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
    (r : Driver.Result S World) (events : List Event) :
    Session.drive.run step execute r events = Driver.spec step execute r events :=
  Driver.run_spec step execute r events

theorem daemon_performs_model_rejects_deaf :
    ¬∀ {S Plan : Type} (step : S → Event → S × List (Effect Plan)) {m : Type → Type} [Monad m]
        [LawfulMonad m] {World : Type}
        (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result S World) (events : List Event),
        (Driver.deaf Session.drive).run step execute r events =
          Driver.spec step execute r events := by
  intro h
  obtain ⟨r, events, differs⟩ := Driver.deaf_differs
  exact differs (h Session.step Driver.saveFails r events)

theorem daemon_performs_model_rejects_restless :
    ¬∀ {S Plan : Type} (step : S → Event → S × List (Effect Plan)) {m : Type → Type} [Monad m]
        [LawfulMonad m] {World : Type}
        (execute : S → World → (eff : Effect Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result S World) (events : List Event),
        (Driver.restless Session.drive).run step execute r events =
          Driver.spec step execute r events := by
  intro h
  obtain ⟨r, events, differs⟩ := Driver.restless_differs
  exact differs (h Session.step Driver.saveFails r events)

end Linger
