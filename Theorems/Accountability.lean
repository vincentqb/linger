module

public import Linger.App.CoreCode.Kill
public import Linger.App.CoreCode.Recovery
public import Linger.App.CoreCode.Wait
public import Linger.Os.CoreCode.Answer
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec
public import Os.WorldSpec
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

/-! # Part 5 of `Challenge.lean`, accountability: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem ending_protocol (o : Origin Vt.Vt) (pre : List Event) (ev : Event) :
    ((ev.ends true).isSome = true →
        (Session.reach State.boot Handoff.load Session.step o pre).map
              (fun s => (Session.step s ev).2) =
            (Session.reach State.boot Handoff.load Session.step o pre).map
              (fun s => Ending.effects ev s.roster ((Session.step s ev).2.filter Effect.isOutput)) ∧
          (Session.reach State.boot Handoff.load Session.step o (pre ++ [ev])).map State.terminal =
            (Session.reach State.boot Handoff.load Session.step o pre).map State.terminal) ∧
      ((ev.ends true).isNone = true →
        (Session.reach State.boot Handoff.load Session.step o pre).all
              (fun s => (Session.step s ev).2.all (!·.final)) =
            true ∧
          ((∀ e ∈ pre, (e.ends true).isNone) →
            (Session.reach State.boot Handoff.load Session.step o pre).all
                (fun s => (Session.step s ev).2.all (!·.tells)) =
              true)) :=
  Session.ending_protocol_holds Handoff.load (fun _ _ _ h => Handoff.load_unended h) o pre ev

theorem ending_protocol_rejects_recorded :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o pre).map
                  (fun s => (Session.recordsAlways Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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

theorem ending_protocol_rejects_told :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  (fun s => (Session.tellsAlways Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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

theorem ending_protocol_rejects_dropped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  (fun s => (Session.without Effect.isFinalScreen Session.step s ev).2) =
                (Session.reach State.boot Handoff.load
                      (Session.without Effect.isFinalScreen Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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

theorem ending_protocol_rejects_unstopped :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.stops Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.stops Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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

theorem ending_protocol_rejects_unsaved :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.saves Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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

theorem ending_protocol_rejects_silent :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  (fun s => (Session.without Effect.tells Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                      pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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
              [.connected 1, .bytes 1 (Wire.encode (.attach .writable 80 24))]
              (.childExited .unknown)).1
          rfl).1
  dsimp only at effects
  have same :=
    Session.trace_states Session.step (Session.without Effect.tells Session.step) fun _ _ => rfl
  rw [same] at effects
  have attached := Session.attached_roster_witness
  generalize
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .bytes 1 (Wire.encode (.attach .writable 80 24))]).1 =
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

theorem ending_protocol_rejects_hung_up :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  (fun s => (Session.closesFirst Session.step s ev).2) =
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                  (fun s =>
                    Ending.effects ev s.roster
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
              [.connected 1, .bytes 1 (Wire.encode (.attach .writable 80 24))]
              (.childExited .unknown)).1
          rfl).1
  dsimp only at effects
  have same := Session.trace_states Session.step (Session.closesFirst Session.step) fun _ _ => rfl
  rw [same] at effects
  have attached := Session.attached_roster_witness
  generalize
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .bytes 1 (Wire.encode (.attach .writable 80 24))]).1 =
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

theorem ending_protocol_rejects_unvalidated :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Session.reach State.boot Handoff.decode Session.step o pre).map
                  (fun s => (Session.step s ev).2) =
                (Session.reach State.boot Handoff.decode Session.step o pre).map
                  (fun s =>
                    Ending.effects ev s.roster ((Session.step s ev).2.filter Effect.isOutput)) ∧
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
    ((h (.handed (Handoff.encode s w)) [] (.bytes 1 (Wire.encode .wait))).2 rfl).2 (by simp)
  simp only [Session.reach, Origin.start, decoded, Option.map_some, Session.trace,
    Option.all_some] at silent
  obtain ⟨e, mem, yes⟩ := List.any_eq_true.mp told
  have no := List.all_eq_true.mp silent e mem
  simp [yes] at no

theorem stops_exactly (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat)
    (chunk : List UInt8) (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) (program : Nat)
    (alive : List Nat) (members : alive.all (member program) = true) :
    (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            !((Session.step s ev).2.any Effect.stops) ||
              ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            (!((Session.step s ev).2.any Effect.saves) ||
                (ev.isTick || ev.leaves Wire.Decoder.feed s.client? || (ev.ends true).isSome)) &&
              (!((Session.step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s =>
            Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
              (Session.step s (.bytes id chunk)).2) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o (pre ++ [.bytes id chunk])).map
          State.terminal =
        (Session.reach State.boot Handoff.load Session.step o pre).map
          (fun s =>
            bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then s.terminal
            else (Session.step s (.bytes id chunk)).1.terminal) ∧
      (Session.reach State.boot Handoff.load Session.step o pre).all
          (fun s => (Session.step s (.closed id)).2.all Effect.closeOnly) =
        true ∧
      (Session.reach State.boot Handoff.load Session.step o (pre ++ [.closed id])).map
          State.terminal =
        (Session.reach State.boot Handoff.load Session.step o pre).map State.terminal ∧
      (Session.ending.head?.map (·.signal)) = some 1 ∧
      Session.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = [] :=
  Session.stops_exactly_holds Handoff.load (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.2.1)
    o pre ev id chunk gone ends member reaches group program alive members

theorem stops_exactly_rejects_exits :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.reach State.boot Handoff.load (Session.killExits Session.step) o pre).all
                        (fun s =>
                          !((Session.killExits Session.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).all
                        (fun s =>
                          (!((Session.killExits Session.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Wire.Decoder.feed s.client? ||
                                (ev.ends true).isSome)) &&
                            (!((Session.killExits Session.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).all
                        (fun s =>
                          Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
                            (Session.killExits Session.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            (pre ++ [.bytes id chunk])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).map
                        (fun s =>
                          bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then
                            s.terminal
                          else (Session.killExits Session.step s (.bytes id chunk)).1.terminal) ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).all
                        (fun s =>
                          (Session.killExits Session.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            (pre ++ [.closed id])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.killExits Session.step) o
                            pre).map
                        State.terminal ∧
                    (Session.ending.head?.map (·.signal)) = some 1 ∧
                    Session.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  intro h
  -- the wrong daemon takes a client's kill for its own end: it exits, leaving the program running
  obtain ⟨joined, -⟩ := Session.connected_client_witness
  have stops :=
    (Session.step_kill_stops _ 1 (Wire.encode .kill) joined rfl
        (Session.feed_encode_fresh .kill (by simp [Wire.Msg.Fits])) rfl).1
  have heeded :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.tick 0) 1 (Wire.encode .kill)
        (fun _ _ _ => true) (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true)
        (fun _ _ _ => rfl) 0 [] rfl).2.2.1
  rw [Session.reach_boot,
    Session.trace_states Session.step (Session.killExits Session.step)
      (fun _ ev => by cases ev <;> rfl),
    Option.all_some] at heeded
  simp [Session.killExits, stops, joined, Kill.heeded, Kill.chunk, Kill.reached, Effect.stops,
    Kill.ends, Session.feed_encode_fresh .kill (by simp [Wire.Msg.Fits])] at heeded

theorem stops_exactly_rejects_closed :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          !((Session.stopsOnClose Session.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          (!((Session.stopsOnClose Session.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Wire.Decoder.feed s.client? ||
                                (ev.ends true).isSome)) &&
                            (!((Session.stopsOnClose Session.step s ev).2.any Effect.drops) ||
                              (ev.ends true).isSome)) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
                            (Session.stopsOnClose Session.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            (pre ++ [.bytes id chunk])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).map
                        (fun s =>
                          bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then
                            s.terminal
                          else (Session.stopsOnClose Session.step s (.bytes id chunk)).1.terminal) ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).all
                        (fun s =>
                          (Session.stopsOnClose Session.step s (.closed id)).2.all
                            Effect.closeOnly) =
                      true ∧
                    (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            (pre ++ [.closed id])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load (Session.stopsOnClose Session.step) o
                            pre).map
                        State.terminal ∧
                    (Session.ending.head?.map (·.signal)) = some 1 ∧
                    Session.ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  intro h
  -- the wrong daemon stops the program when a connection closes, which no ending or kill asked
  have stops :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.closed 0) 0 [] (fun _ _ _ => true) (fun _ _ _ => rfl)
        (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).1
  simp [Session.reach_boot, Session.trace, Session.stopsOnClose, Effect.stops, Event.ends,
    Event.kills] at stops

theorem stops_exactly_rejects_pid :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              ∀ (program : Nat) (alive : List Nat),
                alive.all (member program) = true →
                  (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s =>
                          !((Session.step s ev).2.any Effect.stops) ||
                            ((ev.ends true).isSome || ev.kills Wire.Decoder.feed s.client?)) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s =>
                          (!((Session.step s ev).2.any Effect.saves) ||
                              (ev.isTick || ev.leaves Wire.Decoder.feed s.client? ||
                                (ev.ends true).isSome)) &&
                            (!((Session.step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s =>
                          Kill.heeded Wire.Decoder.feed (s.client? id) id chunk
                            (Session.step s (.bytes id chunk)).2) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o
                            (pre ++ [.bytes id chunk])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load Session.step o pre).map
                        (fun s =>
                          bif (s.client? id).any (Kill.first Wire.Decoder.feed · chunk) then
                            s.terminal
                          else (Session.step s (.bytes id chunk)).1.terminal) ∧
                    (Session.reach State.boot Handoff.load Session.step o pre).all
                        (fun s => (Session.step s (.closed id)).2.all Effect.closeOnly) =
                      true ∧
                    (Session.reach State.boot Handoff.load Session.step o (pre ++ [.closed id])).map
                        State.terminal =
                      (Session.reach State.boot Handoff.load Session.step o pre).map
                        State.terminal ∧
                    (Stop.pidOnly.head?.map (·.signal)) = some 1 ∧
                    Stop.pidOnly.foldl (Stop.survivors (Stop.reach program reaches) gone) alive =
                      [] := by
  intro h
  -- a group of two, the program 0 and its job 1, where every signal ends what it reaches: the
  -- job, which no signal to the program alone reaches, outlives the stop
  have ends : Signal.Ends fun _ _ _ => true := fun _ _ _ => rfl
  have group : Os.Signal.Group (fun _ _ => true) fun _ _ => true := fun _ _ _ => rfl
  have survives :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 [] _ ends _ _ group 0 [1] rfl).2.2.2.2.2.2.2
  exact absurd survives (by decide)

theorem visit_result (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave)
    (readOnly : Bool) (o : Outcome) (n : UInt8) (seen : Option Seen) :
    App.Recovery.visit readOnly (afterSave (Record.encode (.ended o))) =
        [.show, .tell o, .discard] ∧
      App.Recovery.visit readOnly (afterSave (Record.encode (.saved n))) =
        (if readOnly then [.show] else [.resume]) ∧
      App.Recovery.visit readOnly (afterSave (Record.encode (.running seen))) =
        (if readOnly then [.show] else [.resume]) ∧
      App.Recovery.visit readOnly none = (if readOnly then [.show] else [.resume]) := by
  rw [kept, kept, kept]
  exact
    ⟨App.Recovery.visit_ended readOnly o, App.Recovery.visit_saved readOnly n,
      App.Recovery.visit_running readOnly seen, App.Recovery.visit_none readOnly⟩

theorem visit_result_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          ∀ (readOnly : Bool) (o : Outcome) (n : UInt8) (seen : Option Seen),
            (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly (afterSave (Record.encode (.ended o))) =
                [.show, .tell o, .discard] ∧
              (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly (afterSave (Record.encode (.saved n))) =
                (if readOnly then [.show] else [.resume]) ∧
              (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly (afterSave (Record.encode (.running seen))) =
                (if readOnly then [.show] else [.resume]) ∧
              (fun (readOnly : Bool) (_ : Option (List UInt8)) =>
                    if readOnly then [App.Visit.Step.show] else [App.Visit.Step.resume])
                  readOnly none =
                (if readOnly then [.show] else [.resume]) := by
  intro h
  have shown := (h some (fun _ => rfl) false .unknown 0 none).1
  simp at shown

theorem record_answer (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave)
    (o : Outcome) (n : UInt8) (seen : Option Seen) (file : Option (List UInt8)) :
    Record.answer (afterSave (Record.encode (.ended o))) = some (.program o) ∧
      Record.answer (afterSave (Record.encode (.saved n))) = some (.saved n) ∧
      Record.answer (afterSave (Record.encode (.running seen))) = some (.program .unknown) ∧
      (Record.answer file).isSome = file.isSome := by
  rw [kept, kept, kept]
  exact
    ⟨Record.answer_ended o, Record.answer_saved n, Record.answer_running seen,
      Record.answer_isSome file⟩

theorem record_answer_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          ∀ (o : Outcome) (n : UInt8) (seen : Option Seen) (file : Option (List UInt8)),
            (fun (_ : Option (List UInt8)) => some (Ending.program .unknown))
                  (afterSave (Record.encode (.ended o))) =
                some (.program o) ∧
              (fun (_ : Option (List UInt8)) => some (Ending.program .unknown))
                  (afterSave (Record.encode (.saved n))) =
                some (.saved n) ∧
              (fun (_ : Option (List UInt8)) => some (Ending.program .unknown))
                  (afterSave (Record.encode (.running seen))) =
                some (.program .unknown) ∧
              ((fun (_ : Option (List UInt8)) => some (Ending.program .unknown)) file).isSome =
                file.isSome := by
  intro h
  -- a file system that keeps every record whole, as the claim says
  exact absurd (h some (fun _ => rfl) (.exited 0) 15 none none).1 (by simp)

theorem record_answer_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          ∀ (o : Outcome) (n : UInt8) (seen : Option Seen) (file : Option (List UInt8)),
            Record.answer
                  (afterSave ((fun (_ : Record) => Record.encode (.running none)) (.ended o))) =
                some (.program o) ∧
              Record.answer
                  (afterSave ((fun (_ : Record) => Record.encode (.running none)) (.saved n))) =
                some (.saved n) ∧
              Record.answer
                  (afterSave
                    ((fun (_ : Record) => Record.encode (.running none)) (.running seen))) =
                some (.program .unknown) ∧
              (Record.answer file).isSome = file.isSome := by
  intro h
  -- a daemon whose end records all say its program still runs, as one that a signal killed left
  have ended := (h some (fun _ => rfl) (.exited 0) 15 none none).1
  simp [Record.answer_running] at ended

theorem wait_ending (deadline heldSince : Option Nat) (now : Nat) (e : Ending) :
    App.Wait.decide deadline heldSince now (.ended e) = .answer (.ended e) ∧
      App.Wait.decide deadline heldSince now (.recorded (some e)) = .answer (.ended e) :=
  App.Wait.wait_ending deadline heldSince now e

theorem wait_ending_rejects_failed :
    ¬∀ (deadline heldSince : Option Nat) (now : Nat) (e : Ending),
        (fun (_ _ : Option Nat) (_ : Nat) (_ : App.Wait.Heard) => App.Wait.Next.answer .unknown)
              deadline heldSince now (.ended e) =
            .answer (.ended e) ∧
          (fun (_ _ : Option Nat) (_ : Nat) (_ : App.Wait.Heard) => App.Wait.Next.answer .unknown)
              deadline heldSince now (.recorded (some e)) =
            .answer (.ended e) := by
  intro h
  have told := (h none none 0 (.program (.exited 0))).1
  simp at told

theorem wait_held (deadline heldSince : Option Nat) (now : Nat) (heard : App.Wait.Heard) :
    (App.Wait.Next.told (App.Wait.decide deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + App.Wait.heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + App.Wait.heldNameMs) →
        App.Wait.decide deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
      (heard = .held →
        ∀ since,
          heldSince = some since →
            now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
            App.Wait.Next.told (App.Wait.decide deadline heldSince now heard) ≠ some .failed) := by
  refine
    ⟨(App.Wait.wait_held deadline heldSince now heard).1,
      (App.Wait.wait_held deadline heldSince now heard).2, ?_⟩
  intro held since named ending failed
  have := (App.Wait.wait_held deadline heldSince now heard).1.mp failed
  subst held
  rcases this with h | h | ⟨-, since', named', late⟩
  · cases h
  · cases h
  · rw [named] at named'
    cases named'
    have := App.Wait.held_covers_ending
    omega

theorem wait_held_rejects_eager :
    ¬∀ (deadline heldSince : Option Nat) (now : Nat) (heard : App.Wait.Heard),
        (App.Wait.Next.told
                ((fun (_ _ : Option Nat) (_ : Nat) (_ : App.Wait.Heard) =>
                    App.Wait.Next.answer .unknown)
                  deadline heldSince now heard) =
              some .failed ↔
            heard = .ended (.program .unknown) ∨
              heard = .recorded (some (.program .unknown)) ∨
              heard = .held ∧ ∃ since, heldSince = some since ∧ since + App.Wait.heldNameMs ≤ now) ∧
          (heard = .held →
            (∀ due, deadline = some due → now < due) →
            (∀ since, heldSince = some since → now < since + App.Wait.heldNameMs) →
            (fun (_ _ : Option Nat) (_ : Nat) (_ : App.Wait.Heard) => App.Wait.Next.answer .unknown)
                deadline heldSince now heard =
              .again (some (heldSince.getD now))) ∧
          (heard = .held →
            ∀ since,
              heldSince = some since →
                now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
                App.Wait.Next.told
                    ((fun (_ _ : Option Nat) (_ : Nat) (_ : App.Wait.Heard) =>
                        App.Wait.Next.answer .unknown)
                      deadline heldSince now heard) ≠
                  some .failed) := by
  intro h
  have failed := ((h none none 0 .held).1).mp rfl
  simp at failed

theorem wait_held_rejects_drain :
    ¬∀ (deadline heldSince : Option Nat) (now : Nat) (heard : App.Wait.Heard),
        (App.Wait.Next.told (App.Wait.decide deadline heldSince now heard) = some .failed ↔
            heard = .ended (.program .unknown) ∨
              heard = .recorded (some (.program .unknown)) ∨
              heard = .held ∧
                ∃ since, heldSince = some since ∧ since + Session.drainTimeoutMs ≤ now) ∧
          (heard = .held →
            (∀ due, deadline = some due → now < due) →
            (∀ since, heldSince = some since → now < since + Session.drainTimeoutMs) →
            App.Wait.decide deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
          (heard = .held →
            ∀ since,
              heldSince = some since →
                now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
                App.Wait.Next.told (App.Wait.decide deadline heldSince now heard) ≠
                  some .failed) := by
  intro h
  -- a wait that fails once a drain has passed, while the ending's signals still wait
  have k := h none (some 0) Session.drainTimeoutMs .held
  exact k.2.2 rfl 0 rfl (by decide) (k.1.mpr (.inr (.inr ⟨rfl, 0, rfl, by simp⟩)))

theorem kill_answers (taken now : Nat) (heard : App.Kill.Heard) :
    (App.Kill.Next.told (App.Kill.decide taken now heard) = some .done ↔
        heard = .free ∨ heard = .newer) ∧
      (App.Kill.Next.told (App.Kill.decide taken now heard) = some .notDone ↔
        heard = .asked ∧ taken + App.Wait.heldNameMs ≤ now) ∧
      (App.Kill.Next.told (App.Kill.decide taken now heard) = some .failed ↔
        heard = .held ∧ taken + App.Wait.heldNameMs ≤ now) ∧
      (App.Kill.Next.told (App.Kill.decide taken now heard) = none ↔
        (heard = .asked ∨ heard = .held) ∧ now < taken + App.Wait.heldNameMs) ∧
      (now < taken + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
        App.Kill.Next.told (App.Kill.decide taken now heard) = some .done ∨
          App.Kill.Next.told (App.Kill.decide taken now heard) = none) :=
  ⟨(App.Kill.kill_answers taken now heard).1, (App.Kill.kill_answers taken now heard).2.1,
    (App.Kill.kill_answers taken now heard).2.2.1, (App.Kill.kill_answers taken now heard).2.2.2,
    App.Kill.kill_patient taken now heard⟩

theorem kill_answers_rejects_lock :
    ¬∀ (taken now : Nat) (heard : App.Kill.Heard),
        (App.Kill.Next.told (App.Kill.byLock App.Wait.heldNameMs taken now heard) = some .done ↔
            heard = .free ∨ heard = .newer) ∧
          (App.Kill.Next.told (App.Kill.byLock App.Wait.heldNameMs taken now heard) =
              some .notDone ↔
            heard = .asked ∧ taken + App.Wait.heldNameMs ≤ now) ∧
          (App.Kill.Next.told (App.Kill.byLock App.Wait.heldNameMs taken now heard) = some .failed ↔
            heard = .held ∧ taken + App.Wait.heldNameMs ≤ now) ∧
          (App.Kill.Next.told (App.Kill.byLock App.Wait.heldNameMs taken now heard) = none ↔
            (heard = .asked ∨ heard = .held) ∧ now < taken + App.Wait.heldNameMs) ∧
          (now < taken + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
            App.Kill.Next.told (App.Kill.byLock App.Wait.heldNameMs taken now heard) = some .done ∨
              App.Kill.Next.told (App.Kill.byLock App.Wait.heldNameMs taken now heard) = none) := by
  intro h
  -- a name a newer session took, which the rule before this one never reads as an ending
  exact App.Kill.byLock_newer 0 0 (((h 0 0 .newer).1).mpr (.inr rfl))

theorem code_documented (status : UInt32) (signal : UInt8) :
    Os.Answer.code .done = 0 ∧
      Os.Answer.code .notDone = 1 ∧
      Os.Answer.code .usage = 2 ∧
      Os.Answer.code .timedOut = 124 ∧
      Os.Answer.code .failed = 125 ∧
      Os.Answer.code .cannotRun = 126 ∧
      Os.Answer.code .notFound = 127 ∧
      Os.Answer.code .cancelled = 130 ∧
      Os.Answer.code (.stopped signal) = 128 + signal.toUInt32 ∧
      Os.Answer.code (.saved signal) = 128 + signal.toUInt32 ∧
      Os.Answer.code (.program status) = status := Os.Answer.code_documented status signal

theorem code_documented_rejects_zero :
    ¬∀ (status : UInt32) (signal : UInt8),
        (fun (_ : Os.Answer) => (0 : UInt32)) .done = 0 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .notDone = 1 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .usage = 2 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .timedOut = 124 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .failed = 125 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .cannotRun = 126 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .notFound = 127 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) .cancelled = 130 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) (.stopped signal) = 128 + signal.toUInt32 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) (.saved signal) = 128 + signal.toUInt32 ∧
          (fun (_ : Os.Answer) => (0 : UInt32)) (.program status) = status := by
  intro h
  exact absurd (h 0 0).2.1 (by decide)

theorem code_documented_rejects_lumped :
    ¬∀ (status : UInt32) (signal : UInt8),
        Os.Answer.lumped .done = 0 ∧
          Os.Answer.lumped .notDone = 1 ∧
          Os.Answer.lumped .usage = 2 ∧
          Os.Answer.lumped .timedOut = 124 ∧
          Os.Answer.lumped .failed = 125 ∧
          Os.Answer.lumped .cannotRun = 126 ∧
          Os.Answer.lumped .notFound = 127 ∧
          Os.Answer.lumped .cancelled = 130 ∧
          Os.Answer.lumped (.stopped signal) = 128 + signal.toUInt32 ∧
          Os.Answer.lumped (.saved signal) = 128 + signal.toUInt32 ∧
          Os.Answer.lumped (.program status) = status := by
  intro h
  -- SIGTERM's status is 143, which the rule that answered 130 for every signal does not give
  exact absurd (h 0 15).2.2.2.2.2.2.2.2.1 (by decide)

theorem endingFields_injective :
    (∀ o, Session.endingFields (.program o) = Session.outcomeFields o) ∧
      ∀ e₁ e₂, Session.endingFields e₁ = Session.endingFields e₂ → e₁ = e₂ :=
  ⟨Session.endingFields_program, fun _ _ h => Session.endingFields_injective h⟩

theorem endingFields_injective_rejects_unknown :
    ¬((∀ o,
          (fun (e : Ending) =>
                Session.endingFields (if e = .saved 15 then .program .unknown else e))
              (.program o) =
            Session.outcomeFields o) ∧
        ∀ e₁ e₂,
          (fun (e : Ending) =>
                  Session.endingFields (if e = .saved 15 then .program .unknown else e))
                e₁ =
              (fun (e : Ending) =>
                  Session.endingFields (if e = .saved 15 then .program .unknown else e))
                e₂ →
            e₁ = e₂) := by
  intro h
  -- a reader that hears a saved session as one whose program's ending is unknown
  have same := h.2 (.saved 15) (.program .unknown) (by simp)
  cases same

theorem endingFields_injective_rejects_silence :
    ¬((∀ o,
          Session.endingFields (.program o) =
            (fun (_ : Outcome) => ([] : List (String × String))) o) ∧
        ∀ e₁ e₂, Session.endingFields e₁ = Session.endingFields e₂ → e₁ = e₂) := by
  intro h
  -- a listing of end records that reports no ending at all
  exact
    Session.outcomeFields_ne_nil (.exited 0) ((Session.endingFields_program _).symm.trans (h.1 _))

theorem infoFields_wire (s : State) :
    ("wire", toString Wire.protocol) ∈ Session.infoFields s := (Session.infoFields_wire s).1

theorem infoFields_wire_rejects_empty :
    ¬∀ (s : State),
        ("wire", toString Wire.protocol) ∈
          (fun (_ : State) => ([] : List (String × String))) s := by
  intro h
  exact absurd (h (State.boot (Vt.Vt.init 1 1) [] [])) (by simp)

theorem admits_level (level : Option Nat) :
    Wire.admits level = true ↔ level = some Wire.protocol := Wire.admits_iff level

theorem admits_level_rejects_any :
    ¬∀ (level : Option Nat),
        (fun (_ : Option Nat) => true) level = true ↔ level = some Wire.protocol := by
  intro h
  cases (h none).1 rfl

theorem older_info_wire (fields : List (String × String)) :
    (Wire.named fields).lookup "protocol" = none ∧
      (Wire.named fields).lookup "wire" = (fields.lookup "wire").or (fields.lookup "protocol") ∧
      ∀ key, key ≠ "wire" → key ≠ "protocol" → (Wire.named fields).lookup key = fields.lookup key :=
  Wire.named_reads fields

theorem older_info_wire_rejects_unread :
    ¬∀ (fields : List (String × String)),
        ((fun (fields : List (String × String)) => fields) fields).lookup "protocol" = none ∧
          ((fun (fields : List (String × String)) => fields) fields).lookup "wire" =
            (fields.lookup "wire").or (fields.lookup "protocol") ∧
          ∀ key,
            key ≠ "wire" →
              key ≠ "protocol" →
              ((fun (fields : List (String × String)) => fields) fields).lookup key =
                fields.lookup key := by
  intro h
  -- a reader that leaves an older daemon's field as it was still reads `protocol`
  have k := (h [("protocol", "4")]).1
  simp at k

theorem older_info_wire_rejects_dropped :
    ¬∀ (fields : List (String × String)),
        ((fun (fields : List (String × String)) => fields.filter (·.1 != "protocol")) fields).lookup
              "protocol" =
            none ∧
          ((fun (fields : List (String × String)) => fields.filter (·.1 != "protocol"))
                  fields).lookup
              "wire" =
            (fields.lookup "wire").or (fields.lookup "protocol") ∧
          ∀ key,
            key ≠ "wire" →
              key ≠ "protocol" →
              ((fun (fields : List (String × String)) => fields.filter (·.1 != "protocol"))
                      fields).lookup
                  key =
                fields.lookup key := by
  intro h
  -- a reader that drops an older daemon's `protocol` reads no wire level of it
  have k := (h [("protocol", "4")]).2.1
  simp at k

theorem step_unknown_refused (s : State) (id : Nat) (chunk : List UInt8) {c : Client}
    {dec : Wire.Decoder} {tag : UInt8} {payload : List UInt8} (hc : s.client? id = some c)
    (read : c.decoder.feed chunk = (dec, [.unknown tag payload])) (healthy : dec.errored = false) :
    (Session.step s (.bytes id chunk)).2 = [.send id (.err "unknown message".toUTF8.toList)] ∧
      (Session.step s (.bytes id chunk)).1.terminal = s.terminal ∧
      (Session.step s (.bytes id chunk)).1.fieldList = s.fieldList :=
  Session.step_unknown_refused s id chunk hc read healthy

theorem step_unknown_refused_rejects_silence :
    ¬∀ (s : State) (id : Nat) (chunk : List UInt8) {c : Client} {dec : Wire.Decoder} {tag : UInt8}
        {payload : List UInt8},
        s.client? id = some c →
          c.decoder.feed chunk = (dec, [.unknown tag payload]) →
          dec.errored = false →
          ((fun (s : State) (_ : Event) => (s, ([] : List (Effect Replay.Plan)))) s
                  (.bytes id chunk)).2 =
              [.send id (.err "unknown message".toUTF8.toList)] ∧
            ((fun (s : State) (_ : Event) => (s, ([] : List (Effect Replay.Plan)))) s
                  (.bytes id chunk)).1.terminal =
              s.terminal ∧
            ((fun (s : State) (_ : Event) => (s, ([] : List (Effect Replay.Plan)))) s
                  (.bytes id chunk)).1.fieldList =
              s.fieldList := by
  intro h
  obtain ⟨joined, -⟩ := Session.connected_client_witness
  have refused :=
    (@h (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1 1
        (Wire.encode (.unknown 200 [])) { id := 1 } {} 200 [] joined
        (Session.feed_encode_fresh (.unknown 200 []) ⟨by simp, by decide⟩) rfl).1
  simp at refused

theorem daemon_performs_model {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
    (execute : State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff))
    (r : Driver.Result State World) (events : List Event) :
    Driver.run execute r events = Driver.spec Session.step execute r events :=
  Driver.run_spec execute r events

theorem daemon_performs_model_rejects_deaf :
    ¬∀ {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
        (execute : State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result State World) (events : List Event),
        Driver.deaf Driver.run execute r events = Driver.spec Session.step execute r events := by
  intro h
  obtain ⟨r, events, differs⟩ := Driver.deaf_differs
  exact differs (h Driver.saveFails r events)

theorem daemon_performs_model_rejects_restless :
    ¬∀ {m : Type → Type} [Monad m] [LawfulMonad m] {World : Type}
        (execute : State → World → (eff : Effect Replay.Plan) → m (World × Driver.Reply eff))
        (r : Driver.Result State World) (events : List Event),
        Driver.restless Driver.run execute r events =
          Driver.spec Session.step execute r events := by
  intro h
  obtain ⟨r, events, differs⟩ := Driver.restless_differs
  exact differs (h Driver.saveFails r events)

theorem run_total_safe {World ε : Type}
    (execute : State → World → (eff : Effect Replay.Plan) → Except ε (World × Driver.Reply eff))
    (hw : Driver.Responds execute) (r : Driver.Result State World) (events : List Event)
    (hb : Bounds State.roster State.fieldList State.scanner r.st)
    (hlive :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        (Checkpoint.Decoded Checkpoint.loadBytes) r.st.terminal) :
    ∃ out,
      Driver.run execute r events = .ok out ∧
        Bounds State.roster State.fieldList State.scanner out.st ∧
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
          (Checkpoint.Decoded Checkpoint.loadBytes) out.st.terminal := by
  have live : LiveVt r.st := (Session.liveVt_iff _).mpr (Checkpoint.live_decoded_iff.mp hlive)
  obtain ⟨out, ok, ⟨bounded, _⟩, kept⟩ :=
    Driver.run_total_safe execute hw r events
      ⟨(Session.bounded_iff_bounds _).mpr hb, Vt.good_of_liveReachable live⟩ live
  exact
    ⟨out, ok, (Session.bounded_iff_bounds _).mp bounded,
      Checkpoint.live_decoded_iff.mpr ((Session.liveVt_iff _).mp kept)⟩

theorem run_total_safe_rejects_jump :
    ¬∀ {World ε : Type}
        (execute :
          State → World → (eff : Effect Replay.Plan) → Except ε (World × Driver.Reply eff)),
        Driver.Responds execute →
          ∀ (r : Driver.Result State World) (events : List Event),
            Bounds State.roster
                (fun st =>
                  if st.terminal.colCount = 80 then [] else List.replicate (maxFields + 1) ("", ""))
                State.scanner r.st →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
                (Checkpoint.Decoded Checkpoint.loadBytes) r.st.terminal →
              ∃ out,
                Driver.jump (State.boot (Vt.Vt.init 1 1) [] []) execute r events = .ok out ∧
                  Bounds State.roster
                    (fun st =>
                      if st.terminal.colCount = 80 then []
                      else List.replicate (maxFields + 1) ("", ""))
                    State.scanner out.st ∧
                  Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
                    (Checkpoint.Decoded Checkpoint.loadBytes) out.st.terminal := by
  intro h
  obtain ⟨-, -, wide, roster, -, scanner⟩ := Session.boot_observed (Vt.Vt.init 80 24) [] []
  obtain ⟨-, -, narrow, -, -, -⟩ := Session.boot_observed (Vt.Vt.init 1 1) [] []
  let execute : State → Unit → (eff : Effect Replay.Plan) → Except Unit (Unit × Driver.Reply eff) :=
    fun _ world eff => .ok (world, Driver.success .unknown eff)
  obtain ⟨out, jumped, bounds, -⟩ :=
    @h Unit Unit execute (fun _ _ _ => ⟨_, rfl⟩)
      { st := State.boot (Vt.Vt.init 80 24) [] [], world := () } []
      ⟨by
        rw [roster]; decide, by
        rw [wide]; decide +kernel, fun c member =>
        absurd member
          (by
            rw [roster]; exact List.not_mem_nil),
        by
        rw [scanner]; trivial⟩
      (by
        rw [wide]; exact .init 80 24)
  cases jumped
  have overflow := bounds.fieldsLe
  rw [narrow] at overflow
  exact absurd overflow (by decide +kernel)

end Linger
