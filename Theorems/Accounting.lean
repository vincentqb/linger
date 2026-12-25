module

public import Linger.App.CoreCode.Client
public import Linger.Import.CoreCode.Resurrect
public import Linger.Import.CoreSpec.Wrong
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Linger.App.CoreSpec.Wrong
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
import all Linger.Session.CoreSpec
import all Linger.Session.CoreSpec.Events
import all Linger.Session.CoreSpec.Values
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Ending
import Linger.Session.Proofs.Process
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

theorem ending_protocol : EndingProtocol.of Session.impl :=
  Session.ending_protocol_holds Handoff.load (fun _ _ _ h => Handoff.load_unended h)

private theorem ending_protocol_rejects_recorded_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                        pre).map
                    (fun s => (Session.recordsAlways Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load (Session.recordsAlways Session.step) o
                        pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.recordsAlways Session.step s ev).2.filter Effect.isOutput))) ∧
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
  have untouched := ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0)).2 rfl).1
  simp [Session.reach_boot, Session.trace, Session.recordsAlways, Effect.final] at untouched

theorem ending_protocol_rejects_recorded :
    ¬EndingProtocol.of (Session.Machine.recordsAlways Session.impl) := fun h =>
  ending_protocol_rejects_recorded_parts h.1

private theorem ending_protocol_rejects_told_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o pre).map
                    (fun s => (Session.tellsAlways Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load (Session.tellsAlways Session.step) o
                        pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.tellsAlways Session.step s ev).2.filter Effect.isOutput))) ∧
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
  have silent := ((h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0)).2 rfl).2 (by simp)
  simp [Session.reach_boot, Session.trace, Session.tellsAlways, Effect.tells] at silent

theorem ending_protocol_rejects_told :
    ¬EndingProtocol.of (Session.Machine.tellsAlways Session.impl) := fun h =>
  ending_protocol_rejects_told_parts h.1

private theorem ending_protocol_rejects_dropped_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load
                        (Session.without Effect.isFinalScreen Session.step) o pre).map
                    (fun s => (Session.without Effect.isFinalScreen Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load
                        (Session.without Effect.isFinalScreen Session.step) o pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.without Effect.isFinalScreen Session.step s ev).2.filter
                          Effect.isOutput))) ∧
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
  have effects :=
    Option.some.inj (((h (.boot (Vt.Vt.init 1 1) [] []) [] (.childExited .unknown)).1 rfl).1 rfl)
  have kept := congrArg (Effect.finalScreen ∈ ·) effects
  simp [Session.without, Effect.isFinalScreen, Ending.effects, Event.ends, Event.endsWith] at kept

theorem ending_protocol_rejects_dropped :
    ¬EndingProtocol.of (Session.Machine.without Effect.isFinalScreen Session.impl) := fun h =>
  ending_protocol_rejects_dropped_parts h.1

private theorem ending_protocol_rejects_unstopped_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load (Session.without Effect.hangsUp Session.step)
                        o pre).map
                    (fun s => (Session.without Effect.hangsUp Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load
                        (Session.without Effect.hangsUp Session.step) o pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.without Effect.hangsUp Session.step s ev).2.filter
                          Effect.isOutput))) ∧
              (Session.reach State.boot Handoff.load (Session.without Effect.hangsUp Session.step) o
                      (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot Handoff.load (Session.without Effect.hangsUp Session.step)
                      o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot Handoff.load (Session.without Effect.hangsUp Session.step) o
                      pre).all
                  (fun s => (Session.without Effect.hangsUp Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot Handoff.load (Session.without Effect.hangsUp Session.step)
                        o pre).all
                    (fun s => (Session.without Effect.hangsUp Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  have effects := Option.some.inj (((h (.boot (Vt.Vt.init 1 1) [] []) [] (.signal 15)).1 rfl).1 rfl)
  have hung := congrArg (Effect.hangUp ∈ ·) effects
  simp [Session.without, Effect.hangsUp, Ending.effects, Event.ends, Event.endsWith] at hung

theorem ending_protocol_rejects_unstopped :
    ¬EndingProtocol.of (Session.Machine.without Effect.hangsUp Session.impl) := fun h =>
  ending_protocol_rejects_unstopped_parts h.1

private theorem ending_protocol_rejects_unsaved_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step) o
                        pre).map
                    (fun s => (Session.without Effect.saves Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load (Session.without Effect.saves Session.step)
                        o pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.without Effect.saves Session.step s ev).2.filter
                          Effect.isOutput))) ∧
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
  have effects := Option.some.inj (((h (.boot (Vt.Vt.init 1 1) [] []) [] (.signal 15)).1 rfl).1 rfl)
  have saved := congrArg (Effect.checkpoint ∈ ·) effects
  simp [Session.without, Effect.saves, Ending.effects, Event.ends, Event.endsWith] at saved

theorem ending_protocol_rejects_unsaved :
    ¬EndingProtocol.of (Session.Machine.without Effect.saves Session.impl) := fun h =>
  ending_protocol_rejects_unsaved_parts h.1

private theorem ending_protocol_rejects_silent_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step) o
                        pre).map
                    (fun s => (Session.without Effect.tells Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load (Session.without Effect.tells Session.step)
                        o pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.without Effect.tells Session.step s ev).2.filter
                          Effect.isOutput))) ∧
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
  have effects :=
    Option.some.inj
      (((h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 80 24)]
                (.childExited .unknown)).1
            rfl).1
        rfl)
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
    ¬EndingProtocol.of (Session.Machine.without Effect.tells Session.impl) := fun h =>
  ending_protocol_rejects_silent_parts h.1

private theorem ending_protocol_rejects_hung_up_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o pre).map
                    (fun s => (Session.closesFirst Session.step s ev).2) =
                  (Session.reach State.boot Handoff.load (Session.closesFirst Session.step) o
                        pre).map
                    (fun s =>
                      Ending.effects ev s.peers
                        ((Session.closesFirst Session.step s ev).2.filter Effect.isOutput))) ∧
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
  have effects :=
    Option.some.inj
      (((h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 80 24)]
                (.childExited .unknown)).1
            rfl).1
        rfl)
  dsimp only at effects
  have same := Session.trace_states Session.step (Session.closesFirst Session.step) fun _ _ => rfl
  rw [same] at effects
  have attached := Session.attached_peer_witness
  have unended :=
    Session.trace_unended (Vt.Vt.init 1 1) [] [] [.connected 1, .msg 1 (.attach .writable 80 24)]
      (by simp [Event.ends])
  generalize
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)]).1 =
    s at effects attached unended
  have closed : Effect.close 1 ∈ (Session.step s (.childExited .unknown)).2 := by
    rw [Session.step_ending_effects s _ unended rfl, Session.Ending.effects_of _ _ _ rfl]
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
    simp only [Event.endsWith, List.cons_append, List.append_assoc] at effects
    obtain ⟨rfl, -⟩ := List.cons.inj effects
    simp [Effect.closes] at closes

theorem ending_protocol_rejects_hung_up :
    ¬EndingProtocol.of (Session.Machine.closesFirst Session.impl) := fun h =>
  ending_protocol_rejects_hung_up_parts h.1

private theorem ending_protocol_rejects_ended_on_load_parts :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event),
        ((ev.ends true).isSome = true →
            (Trace.unended pre = true →
                (Session.reach State.boot (Session.endsOnLoad Session.step Handoff.load)
                        Session.step o pre).map
                    (fun s => (Session.step s ev).2) =
                  (Session.reach State.boot (Session.endsOnLoad Session.step Handoff.load)
                        Session.step o pre).map
                    (fun s =>
                      Ending.effects ev s.peers ((Session.step s ev).2.filter Effect.isOutput))) ∧
              (Session.reach State.boot (Session.endsOnLoad Session.step Handoff.load) Session.step
                      o (pre ++ [ev])).map
                  State.terminal =
                (Session.reach State.boot (Session.endsOnLoad Session.step Handoff.load)
                      Session.step o pre).map
                  State.terminal) ∧
          ((ev.ends true).isNone = true →
            (Session.reach State.boot (Session.endsOnLoad Session.step Handoff.load) Session.step o
                      pre).all
                  (fun s => (Session.step s ev).2.all (!·.final)) =
                true ∧
              ((∀ e ∈ pre, (e.ends true).isNone) →
                (Session.reach State.boot (Session.endsOnLoad Session.step Handoff.load)
                        Session.step o pre).all
                    (fun s => (Session.step s ev).2.all (!·.tells)) =
                  true)) := by
  intro h
  obtain ⟨s, w, loaded, told⟩ := Handoff.ended_after_load
  have silent := ((h (.handed (Handoff.encode s w)) [] (.msg 1 .wait)).2 rfl).2 (by simp)
  simp only [Session.reach, Origin.start, Session.endsOnLoad, loaded, Option.map_some,
    Session.trace, Option.all_some] at silent
  obtain ⟨e, mem, yes⟩ := List.any_eq_true.mp told
  have no := List.all_eq_true.mp silent e mem
  simp [yes] at no

theorem ending_protocol_rejects_ended_on_load :
    ¬EndingProtocol.of (Session.Machine.endsOnLoad Session.impl) := fun h =>
  ending_protocol_rejects_ended_on_load_parts h.1

theorem ending_protocol_rejects_noted :
    ¬EndingProtocol.of (Session.Machine.notesEnd Session.impl) := by
  intro h
  have kept :=
    congrArg (Option.map Vt.Vt.cursorPos)
      ((h.1 (.boot (Vt.Vt.init 20 1) [] []) [] (.childExited .unknown)).1 rfl).2
  revert kept
  decide +kernel

theorem ending_protocol_rejects_deaf_wait :
    ¬EndingProtocol.of (Session.Machine.waitDeaf Session.impl) := by
  intro h
  have marked := h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] 1 (by simp [Event.ends])
  revert marked
  decide +kernel

theorem ending_protocol_rejects_interrupted_dropped :
    ¬EndingProtocol.of (Session.Machine.dropsInterrupted Session.impl) := by
  intro h
  have effects :=
    ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 1 1)]
              (.childExited (.signaled 9))).1
          rfl).1
      rfl
  have kept := congrArg (Option.map (List.any · Effect.drops)) effects
  revert kept
  decide +kernel

theorem ending_protocol_rejects_unknown_dropped :
    ¬EndingProtocol.of (Session.Machine.dropsUnknown Session.impl) := by
  intro h
  have effects :=
    ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 1 1)]
              (.childExited .unknown)).1
          rfl).1
      rfl
  have kept := congrArg (Option.map (List.any · Effect.drops)) effects
  revert kept
  decide +kernel

theorem stops_exactly (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
    (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone) (member reaches : Nat → Nat → Bool)
    (group : Os.Signal.Group member reaches) :
    StopsExactly.of Session.impl Session.process o pre ev id m gone member reaches :=
  Session.stops_exactly_holds Handoff.load (fun _ _ _ h => Handoff.load_unended h) o pre ev id m
    gone ends member reaches group

/-- A conjunction that holds at the state a trace reaches holds of its first conjunct. -/
private theorem all_and_left {α : Type} {o : Option α} {p q : α → Bool}
    (h : o.all (fun s => p s && q s) = true) : o.all p = true := by cases o <;> simp_all

/-- A conjunction that holds at the state a trace reaches holds of its second conjunct. -/
private theorem all_and_right {α : Type} {o : Option α} {p q : α → Bool}
    (h : o.all (fun s => p s && q s) = true) : o.all q = true := by cases o <;> simp_all

theorem stops_exactly_rejects_exits :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.killExits Session.impl) Session.process o pre ev id m
                gone member reaches := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] (.tick 0) 1 .kill (fun _ _ _ => true)
          (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.1
      (by decide +kernel)

theorem stops_exactly_rejects_closed :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.stopsOnClose Session.impl) Session.process o pre ev
                id m gone member reaches := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [] (.closed 0) 0 .info (fun _ _ _ => true)
          (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).1
      (by decide +kernel)

theorem stops_exactly_rejects_exits_on_close :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.exitsOnClose Session.impl) Session.process o pre ev
                id m gone member reaches := by
  intro h
  exact
    absurd
      (h (.boot (Vt.Vt.init 1 1) [] []) [] (.closed 0) 0 .info (fun _ _ _ => true)
          (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 []
          rfl).2.2.2.2.1
      (by decide +kernel)

theorem stops_exactly_rejects_saves_on_output :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.savesOnOutput Session.impl) Session.process o pre ev
                id m gone member reaches := by
  intro h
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
              StopsExactly.of (Session.Machine.dropsOnFailure Session.impl) Session.process o pre ev
                id m gone member reaches := by
  intro h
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
              StopsExactly.of (Session.Machine.notesKill Session.impl) Session.process o pre ev id m
                gone member reaches := by
  intro h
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
              StopsExactly.of (Session.Machine.notesClose Session.impl) Session.process o pre ev id
                m gone member reaches := by
  intro h
  have kept :=
    congrArg (Option.map Vt.Vt.cursorPos)
      (h (.boot (Vt.Vt.init 20 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl)
          (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.2.2.2.1
  revert kept
  decide +kernel

theorem answers_true (afterSave : List UInt8 → Option (List UInt8)) (kept : Record.Kept afterSave) :
    App.AnswersTrue.of Session.store Import.impl App.client Session.impl afterSave :=
  App.answers_true_holds afterSave kept

private theorem answers_true_rejects_hangup_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store (Import.Importer.hangsUp Import.impl) App.client
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have read := ((h some (fun _ => rfl)).1 none none 0 false).1
  simp [Import.Importer.hangsUp, store_writeRecord, Record.decode_encode] at read

theorem answers_true_rejects_hangup :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store (Import.Importer.hangsUp Import.impl) App.client
            Session.impl afterSave := answers_true_rejects_hangup_parts

private theorem answers_true_rejects_resume_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.alwaysResumes App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have shown := ((h some (fun _ => rfl)).2.1 .typist (.exited 0) 0 none).1
  simp [App.Client.alwaysResumes, Outcome.interrupts] at shown

theorem answers_true_rejects_resume :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.alwaysResumes App.client)
            Session.impl afterSave := answers_true_rejects_resume_parts

private theorem answers_true_rejects_unknown_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.unknowing App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  exact absurd ((h some (fun _ => rfl)).1 none none 0 false).2.1 (by simp [App.Client.unknowing])

theorem answers_true_rejects_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unknowing App.client)
            Session.impl afterSave := answers_true_rejects_unknown_parts

private theorem answers_true_rejects_running_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have read := ((h some (fun _ => rfl)).1 none none 0 false).1
  simp [Checkpoint.Store.alwaysRunning, store_writeRecord, Record.decode_encode] at read

theorem answers_true_rejects_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of (Checkpoint.Store.alwaysRunning Session.store) Import.impl App.client
            Session.impl afterSave := answers_true_rejects_running_parts

private theorem answers_true_rejects_failed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.waitFails App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have told := ((h some (fun _ => rfl)).2.2.1 none none 0 (.program (.exited 0))).1
  simp [App.Client.waitFails] at told

theorem answers_true_rejects_failed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitFails App.client)
            Session.impl afterSave := answers_true_rejects_failed_parts

private theorem answers_true_rejects_unread_patience_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl
            (App.Client.unreadPatience App.client Session.process.drainTimeoutMs)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.1 none (some 0) Session.process.drainTimeoutMs .held
  exact
    absurd (k.1.mpr (.inr (.inr ⟨rfl, 0, rfl, by simp [App.Client.unreadPatience]⟩))) (by decide)

theorem answers_true_rejects_unread_patience :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl
            (App.Client.unreadPatience App.client Session.process.drainTimeoutMs) Session.impl
            afterSave := answers_true_rejects_unread_patience_parts

private theorem answers_true_rejects_lock_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.byLock App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have done := ((h some (fun _ => rfl)).2.2.2.2.1 .newer).1
  simp [App.Client.byLock, App.Kill.byLock_newer] at done

theorem answers_true_rejects_lock :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.byLock App.client) Session.impl
            afterSave := answers_true_rejects_lock_parts

private theorem answers_true_rejects_saved_unknown_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl App.client Session.outcomeFields
            (fun (e : Ending) =>
              Session.endingFields (if e = .saved 15 then .program .unknown else e))
            afterSave := by
  intro h
  have same := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.1 (.saved 15) (.program .unknown) (by simp)
  cases same

theorem answers_true_rejects_saved_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client
            (Session.Machine.savedUnknown Session.impl) afterSave :=
  answers_true_rejects_saved_unknown_parts

private theorem answers_true_rejects_silence_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl App.client
            (fun (_ : Outcome) => ([] : List (String × String))) Session.endingFields
            afterSave := by
  intro h
  exact
    Session.outcomeFields_ne_nil (.exited 0)
      ((Session.endingFields_program _).symm.trans ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.1 _))

theorem answers_true_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl App.client
            (Session.Machine.silent Session.impl) afterSave := answers_true_rejects_silence_parts

private theorem answers_true_rejects_unconfirmed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.unconfirmed App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.1.2.2.2.1 0 ""
  simp [App.Client.unconfirmed] at told

theorem answers_true_rejects_unconfirmed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unconfirmed App.client)
            Session.impl afterSave := answers_true_rejects_unconfirmed_parts

private theorem answers_true_rejects_confirms_drops_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.confirmsDrops App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.1.1 1
  simp [App.Client.confirmsDrops] at told

theorem answers_true_rejects_confirms_drops :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.confirmsDrops App.client)
            Session.impl afterSave := answers_true_rejects_confirms_drops_parts

private theorem answers_true_rejects_unsent_unknown_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.unsentUnknown App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.1.2.1
  simp [App.Client.unsentUnknown] at told

theorem answers_true_rejects_unsent_unknown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unsentUnknown App.client)
            Session.impl afterSave := answers_true_rejects_unsent_unknown_parts

private theorem answers_true_rejects_untold_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue Session.store Import.impl (App.Client.untold App.client)
            Session.outcomeFields Session.endingFields afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.1.2.2.2.2.2.2 "" 1 (.confirmed 1)
  simp [App.Client.untold, App.Send.says, App.Send.dropped] at told

theorem answers_true_rejects_untold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.untold App.client) Session.impl
            afterSave := answers_true_rejects_untold_parts

theorem answers_true_rejects_saved_as_killed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.savedAsKilled App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .typist .unknown 15 none).2.1
  simp only [App.Client.savedAsKilled] at visit
  simp [store_writeRecord, Record.decode_encode] at visit

theorem answers_true_rejects_visits_as_waits :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.visitsAsWaits App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .typist .unknown 15 none).2.2.1
  simp only [App.Client.visitsAsWaits, App.client_kept] at visit
  simp [store_writeRecord, Record.decode_encode, App.Kept.of, App.Kept.answer] at visit

theorem answers_true_rejects_missing_ended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.missingEnded App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .typist .unknown 15 none).2.2.2
  simp [App.Client.missingEnded] at visit

theorem answers_true_rejects_waits_on_saved :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.waitsOnSaved App.client)
            Session.impl afterSave := by
  intro h
  have told := ((h some (fun _ => rfl)).2.2.1 none none 0 (.saved 15)).2
  simp [App.Client.waitsOnSaved] at told

theorem answers_true_rejects_restarted_hold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.restartsHold App.client)
            Session.impl afterSave := by
  intro h
  have again :=
    ((h some (fun _ => rfl)).2.2.2.1 none (some 0) 1 .held).2.1 rfl (fun _ due => nomatch due)
      (fun _ since => by
        cases since; decide +kernel)
  revert again
  decide +kernel

theorem answers_true_rejects_late_asked :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .asked)
            Session.impl afterSave := by
  intro h
  exact absurd ((h some (fun _ => rfl)).2.2.2.2.1 .asked).1 (by decide +kernel)

theorem answers_true_rejects_late_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsLate App.client .held)
            Session.impl afterSave := by
  intro h
  exact absurd ((h some (fun _ => rfl)).2.2.2.2.1 .held).1 (by decide +kernel)

theorem answers_true_rejects_kill_mute :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsMute App.client)
            Session.impl afterSave := by
  intro h
  exact absurd (((h some (fun _ => rfl)).2.2.2.2.1 .asked).2 "") (by decide +kernel)

theorem answers_true_rejects_daemon_as_held :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.daemonAsHeld App.client)
            Session.impl afterSave := by
  intro h
  have k := ((h some (fun _ => rfl)).2.2.2.1 none none 0 .elsewhere).2.2 rfl (fun _ d => nomatch d)
  revert k
  decide +kernel

theorem answers_true_rejects_looks_on :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.looksOn App.client) Session.impl
            afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.1 none none 0 (.recorded none)
  revert k
  decide +kernel

theorem answers_true_rejects_visits_known :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.visitsKnown App.client)
            Session.impl afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2 .typist (some [])
  revert k
  decide +kernel

theorem answers_true_rejects_watcher_discards :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.watcherDiscards App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .watcher (.exited 0) 0 none).1
  simp only [App.Client.watcherDiscards] at visit
  simp [store_writeRecord, Record.decode_encode] at visit

theorem answers_true_rejects_agent_discards :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.agentDiscards App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .agent (.exited 0) 0 none).1
  simp only [App.Client.agentDiscards] at visit
  simp [store_writeRecord, Record.decode_encode, Outcome.interrupts] at visit

theorem answers_true_rejects_interrupted_shown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.interruptedShown App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .typist (.signaled 15) 0 none).1
  simp only [App.Client.interruptedShown] at visit
  simp [store_writeRecord, Record.decode_encode, Outcome.interrupts] at visit

theorem answers_true_rejects_unknown_shown :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unknownShown App.client)
            Session.impl afterSave := by
  intro h
  have visit := ((h some (fun _ => rfl)).2.1 .typist .unknown 0 none).1
  simp only [App.Client.unknownShown] at visit
  simp [store_writeRecord, Record.decode_encode, Outcome.interrupts] at visit

/-- An attach that began a daemon begins none at a later look. -/
private theorem begun_after_began (looks : List Bool) :
    App.Attach.begun App.Recovery.starts looks true = 0 := by
  induction looks with
  | nil => rfl
  | cons found looks ih => simp [App.Attach.begun, App.Recovery.starts_eq, ih]

theorem starts_once : App.StartsOnce App.client := by
  intro looks
  induction looks with
  | nil => simp [App.Attach.begun]
  | cons found looks ih =>
    cases found <;> simp_all [App.Attach.begun, App.Recovery.starts_eq, begun_after_began]

theorem starts_once_rejects_restarts : ¬App.StartsOnce (App.Client.restarts App.client) := by
  intro h
  have twice := h [true, true]
  simp [App.Attach.begun, App.Client.restarts] at twice

theorem starts_once_rejects_never : ¬App.StartsOnce (App.Client.neverStarts App.client) := by
  intro h
  have none := h [true]
  simp [App.Attach.begun, App.Client.neverStarts] at none

theorem daemon_performs_model : Driver.PerformsModel Session.drive := by
  intro _ _ step _ _ _ _ execute r events
  exact Driver.run_spec step execute r events

theorem daemon_performs_model_rejects_deaf : ¬Driver.PerformsModel (Driver.deaf Session.drive) := by
  intro h
  obtain ⟨r, events, differs⟩ := Driver.deaf_differs
  exact differs (h Driver.hears Driver.sendFails r events)

theorem daemon_performs_model_rejects_restless :
    ¬Driver.PerformsModel (Driver.restless Session.drive) := by
  intro h
  obtain ⟨r, events, differs⟩ := Driver.restless_differs
  exact differs (h Session.step Driver.sendFails r events)

theorem stops_exactly_rejects_stops_at_end :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.stopsAtEnd Session.impl) Session.process o pre ev id
                m gone member reaches := by
  intro h
  have stops :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.childExited .unknown) 0 .info (fun _ _ _ => true)
        (fun _ _ _ => rfl) (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).1
  exact absurd (all_and_left stops) (by decide +kernel)

theorem stops_exactly_rejects_stops_on_tick :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of (Session.Machine.stopsOnTick Session.impl) Session.process o pre ev id
                m gone member reaches := by
  intro h
  have stops :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl)
        (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).1
  exact absurd (all_and_left stops) (by decide +kernel)

theorem stops_exactly_rejects_forces_first :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.forcesFirst Session.process) o pre ev id m gone
                member reaches := by
  intro h
  have asks :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl)
          (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.2.2.2.2.1
      false
  exact absurd asks (by decide +kernel)

theorem stops_exactly_rejects_never_forces :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.neverForces Session.process) o pre ev id m gone
                member reaches := by
  intro h
  have asks :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl)
          (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.2.2.2.2.1
      true
  exact absurd asks (by decide +kernel)

theorem stops_exactly_rejects_forgets_kill :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.forgetsKill Session.process) o pre ev id m gone
                member reaches := by
  intro h
  have told :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl)
          (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.2.2.2.2.2.1
      true .unknown
  cases told

theorem stops_exactly_rejects_killed_always :
    ¬∀ (o : Origin Vt.Vt) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg)
        (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              StopsExactly.of Session.impl (Process.killedAlways Session.process) o pre ev id m gone
                member reaches := by
  intro h
  have told :=
    (h (.boot (Vt.Vt.init 1 1) [] []) [] (.tick 0) 0 .info (fun _ _ _ => true) (fun _ _ _ => rfl)
          (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) 0 [] rfl).2.2.2.2.2.2.2.1
      false .unknown
  cases told

theorem ended_answers : Session.EndedAnswers.of Session.impl :=
  Session.ended_answers_holds Handoff.load (fun _ _ _ h => Handoff.load_unended h)

theorem ended_answers_rejects_stopped :
    ¬Session.EndedAnswers.of (Session.Machine.stopsAfterEnd Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 .kill rfl rfl)
      (by decide +kernel)

theorem ended_answers_rejects_leaves_running :
    ¬Session.EndedAnswers.of (Session.Machine.leavesRunning Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.signal 15) (.saved 15) 1 .kill rfl
        rfl)
      (by decide +kernel)

theorem ended_answers_rejects_saved :
    ¬Session.EndedAnswers.of (Session.Machine.savesAfterEnd Session.impl) := by
  intro h
  exact
    absurd (h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited .unknown] (.tick 0) rfl)
      (by decide +kernel)

theorem ended_answers_rejects_untold :
    ¬Session.EndedAnswers.of (Session.Machine.untoldAfterEnd Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 .wait rfl rfl)
      (by decide +kernel)

theorem ended_answers_rejects_upgraded :
    ¬Session.EndedAnswers.of (Session.Machine.upgradesAfterEnd Session.impl) := by
  intro h
  exact
    absurd (h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited .unknown] (.msg 0 (.upgrade [])) rfl)
      (by decide +kernel)

theorem ended_answers_rejects_ended_twice :
    ¬Session.EndedAnswers.of (Session.Machine.exitsAgain Session.impl) := by
  intro h
  exact
    absurd (h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited .unknown] (.childExited .unknown) rfl)
      (by decide +kernel)

theorem ended_answers_rejects_typed :
    ¬Session.EndedAnswers.of (Session.Machine.typesAfterEnd Session.impl) := by
  intro h
  exact
    absurd (h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited .unknown] (.msg 0 (.input [1])) rfl)
      (by decide +kernel)

theorem ended_answers_rejects_focused :
    ¬Session.EndedAnswers.of (Session.Machine.focusesAfterEnd Session.impl) := by
  intro h
  exact
    absurd
      (h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited .unknown] (.msg 0 (.attach .writable 1 1))
        rfl)
      (by decide +kernel)

theorem ended_answers_rejects_resized :
    ¬Session.EndedAnswers.of (Session.Machine.resizesAfterEnd Session.impl) := by
  intro h
  exact
    absurd
      (h.1 (.boot (Vt.Vt.init 1 1) [] []) [.childExited .unknown] (.msg 0 (.attach .writable 1 1))
        rfl)
      (by decide +kernel)

theorem ended_answers_rejects_silent :
    ¬Session.EndedAnswers.of (Session.Machine.silentAfterEnd Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 .info rfl rfl)
      (by decide +kernel)

theorem ended_answers_rejects_kill_untold :
    ¬Session.EndedAnswers.of (Session.Machine.killsUntold Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 .kill rfl rfl)
      (by decide +kernel)

theorem ended_answers_rejects_attach_drops :
    ¬Session.EndedAnswers.of (Session.Machine.dropsAtAttach Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 (.attach .writable 1 1) rfl rfl)
      (by decide +kernel)

theorem ended_answers_rejects_resize_refused :
    ¬Session.EndedAnswers.of (Session.Machine.refusesResize Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 (.resize 1 1) rfl rfl)
      (by decide +kernel)

theorem ended_answers_rejects_upgrade_refused :
    ¬Session.EndedAnswers.of (Session.Machine.refusesUpgrade Session.impl) := by
  intro h
  exact
    absurd
      (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] [] (.childExited .unknown)
        (.program .unknown) 1 (.upgrade []) rfl rfl)
      (by decide +kernel)

theorem answers_true_rejects_kill_unended :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.killsUnended App.client)
            Session.impl afterSave := by
  intro h
  exact absurd ((h some (fun _ => rfl)).2.2.2.2.1 .ended).1 (by decide +kernel)

theorem answers_true_rejects_ended_cut :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.sendsEndedAsCut App.client)
            Session.impl afterSave := by
  intro h
  have same := (h some (fun _ => rfl)).2.2.2.2.2.1.2.2.2.2.2.1
  revert same
  decide +kernel

theorem answers_true_rejects_ended_done :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.sendsEndedAsDone App.client)
            Session.impl afterSave := by
  intro h
  have same := (h some (fun _ => rfl)).2.2.2.2.2.1.2.2.2.2.2.1
  revert same
  decide +kernel

theorem answers_true_rejects_ended_said_sent :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.saysEndedAsSent App.client)
            Session.impl afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.1.2.2.2.2.2.2 "" 1 .ended
  simp [App.Client.saysEndedAsSent, App.Send.says, App.Send.dropped] at told

theorem answers_true_rejects_unconnected_missing :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unconnectedMissing App.client)
            Session.impl afterSave := by
  intro h
  have found := (h some (fun _ => rfl)).2.2.2.2.2.2.1.1
  revert found
  decide +kernel

theorem answers_true_rejects_unconnected_untold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unconnectedUntold App.client)
            Session.impl afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.2.1.2 ""
  revert told
  decide +kernel

theorem answers_true_rejects_unsent_untold :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unsentUntold App.client)
            Session.impl afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.2.2.1 "" 1
  revert told
  decide +kernel

theorem answers_true_rejects_unsent_uncounted :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          App.AnswersTrue.of Session.store Import.impl (App.Client.unsentUncounted App.client)
            Session.impl afterSave := by
  intro h
  have told := (h some (fun _ => rfl)).2.2.2.2.2.2.2.1 "" 1
  revert told
  decide +kernel

end Linger
