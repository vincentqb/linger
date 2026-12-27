module

public import Linger.App.CoreCode.Client
public import Linger.Import.CoreCode.Resurrect
public import Linger.Import.CoreSpec.Wrong
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Offer
import all Linger.Session.CoreCode.Offer
public import Os.WorldSpec
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
public import Linger.App.CoreSpec.Wrong
public import Terminal.CoreCode.Ops
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Client
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import Linger.App.Proofs.Upgrade
import Std.Data.String.ToNat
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
import all Linger.Session.Proofs.Offer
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

/-! # Part 9 of `Challenge.lean`, recovery: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem upgrade_continues (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat)
    (keeps : Os.Exec.Keeps exec) :
    App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process App.client exec := App.upgrade_continues_holds keeps

private theorem upgrade_continues_rejects_rebuilt_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step
            (fun (s : State) (w : Handoff.World) =>
              Handoff.save (State.boot s.terminal s.fieldList []) w)
            Session.process App.client exec := by
  intro h
  have saves :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).1
      (.boot (Vt.Vt.init 1 1) [] []) [.signal 15] Handoff.someWorld
  revert saves
  decide

theorem upgrade_continues_rejects_rebuilt :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.rebuilt Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_rebuilt_parts

private theorem upgrade_continues_rejects_never_saves_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step (fun _ _ => none) Session.process
            App.client exec := by
  intro h
  have saves :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).1
      (.boot (Vt.Vt.init 1 1) [] []) [] Handoff.someWorld
  revert saves
  decide

theorem upgrade_continues_rejects_never_saves :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.neverSaves Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_never_saves_parts

/-- What a fresh 1 by 1 session saves after `pre`, when it saves anything: a handoff that loads
back as the state the trace reached and the world it was given. -/
private theorem saved_loads {pre : List Event} {w : Handoff.World}
    (saves :
      (Session.saveAt State.boot Handoff.load Session.step Handoff.save
          (.boot (Vt.Vt.init 1 1) [] []) pre w).isSome = true) :
    ∃ b,
      Session.saveAt State.boot Handoff.load Session.step Handoff.save
          (.boot (Vt.Vt.init 1 1) [] []) pre w = some b ∧
        Handoff.load b =
          some ((trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) pre).1, w) := by
  obtain ⟨b, saved⟩ := Option.isSome_iff_exists.mp saves
  exact ⟨b, saved, App.saveAt_loads (fun _ _ _ booted => by cases booted; exact .init 1 1) saved⟩

private theorem upgrade_continues_rejects_lossy_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step
            (fun (s : State) (w : Handoff.World) =>
              Handoff.save s { w with conns := w.conns.map fun c => { c with owed := [] } })
            Session.process App.client exec := by
  intro h
  obtain ⟨b, saved, loaded⟩ :=
    saved_loads (pre := [])
      (w := { Handoff.someWorld with conns := [{ fd := 8, owed := [], closeBy := none }] })
      (by decide)
  have same :
      Session.saveAt State.boot Handoff.load Session.step
          (fun (s : State) (w : Handoff.World) =>
            Handoff.save s { w with conns := w.conns.map fun c => { c with owed := [] } })
          (.boot (Vt.Vt.init 1 1) [] []) []
          { Handoff.someWorld with conns := [{ fd := 8, owed := [0x41], closeBy := none }] } =
        Session.saveAt State.boot Handoff.load Session.step Handoff.save
          (.boot (Vt.Vt.init 1 1) [] []) []
          { Handoff.someWorld with conns := [{ fd := 8, owed := [], closeBy := none }] } := by
    unfold Session.saveAt
    congr 1
  have kept :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.1
      (.boot (Vt.Vt.init 1 1) [] []) (.init 1 1) [] _ b (same.trans saved)
  rw [loaded] at kept
  simp [Session.reach, Session.Origin.start] at kept

theorem upgrade_continues_rejects_lossy :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.dropsOwed Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_lossy_parts

private theorem upgrade_continues_rejects_closing_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot
            (fun bytes =>
              (Handoff.load bytes).map fun r => ((Session.step r.1 (.closed r.2.asker)).1, r.2))
            Session.step Handoff.save Session.process App.client exec := by
  intro h
  obtain ⟨b, saved, loaded⟩ :=
    saved_loads (pre := [.connected 3]) (w := { Handoff.someWorld with asker := 3 }) (by decide)
  have same :
      Session.saveAt State.boot
          (fun bytes =>
            (Handoff.load bytes).map fun r => ((Session.step r.1 (.closed r.2.asker)).1, r.2))
          Session.step Handoff.save (.boot (Vt.Vt.init 1 1) [] []) [.connected 3]
          { Handoff.someWorld with asker := 3 } =
        Session.saveAt State.boot Handoff.load Session.step Handoff.save
          (.boot (Vt.Vt.init 1 1) [] []) [.connected 3] { Handoff.someWorld with asker := 3 } :=
    rfl
  have asked :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.1
      (.boot (Vt.Vt.init 1 1) [] []) (.init 1 1) [.connected 3] _ b (same.trans saved)
  simp only [loaded, Option.map_some, Session.reach, Session.Origin.start, Option.some.injEq,
    Prod.mk.injEq, and_true] at asked
  have counted := congrArg (fun s => (State.peers s).length) asked
  revert counted
  decide +kernel

theorem upgrade_continues_rejects_closing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.closesAsker Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_closing_parts

private theorem upgrade_continues_rejects_resumed_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot
            (fun bytes =>
              (Handoff.load bytes).map fun r =>
                (State.boot r.1.terminal r.1.fieldList r.1.metadata, r.2))
            Session.step Handoff.save Session.process App.client exec := by
  intro h
  obtain ⟨b, saved, loaded⟩ :=
    saved_loads (pre := [.connected 3]) (w := Handoff.someWorld) (by decide)
  have same :
      Session.saveAt State.boot
          (fun bytes =>
            (Handoff.load bytes).map fun r =>
              (State.boot r.1.terminal r.1.fieldList r.1.metadata, r.2))
          Session.step Handoff.save (.boot (Vt.Vt.init 1 1) [] []) [.connected 3]
          Handoff.someWorld =
        Session.saveAt State.boot Handoff.load Session.step Handoff.save
          (.boot (Vt.Vt.init 1 1) [] []) [.connected 3] Handoff.someWorld :=
    rfl
  have shown :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.1
      (.boot (Vt.Vt.init 1 1) [] []) (.init 1 1) [.connected 3] _ b (same.trans saved)
  simp only [loaded, Option.map_some, Session.reach, Session.Origin.start, Option.some.injEq,
    Prod.mk.injEq, and_true] at shown
  have counted := congrArg (fun s => (State.peers s).length) shown
  revert counted
  decide +kernel

theorem upgrade_continues_rejects_resumed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.resumesHanded Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_resumed_parts

private theorem upgrade_continues_rejects_between_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step
            (fun (s : State) (w : Handoff.World) =>
              if s.terminal.atBoundary then Handoff.save s w else none)
            Session.process App.client exec := by
  intro h
  have saves :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).1
      (.boot (Vt.Vt.init 1 1) [] []) [.ptyOut [0x1B]] Handoff.someWorld
  revert saves
  decide +kernel

theorem upgrade_continues_rejects_between :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.savesBetween Vt.Vt.atBoundary Session.impl) Session.process App.client
            exec :=
  upgrade_continues_rejects_between_parts

private theorem upgrade_continues_rejects_cancelling_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot
            (fun bytes =>
              (Handoff.load bytes).map fun r => ((Session.step r.1 (.ptyOut [0x18])).1, r.2))
            Session.step Handoff.save Session.process App.client exec := by
  intro h
  obtain ⟨b, saved, loaded⟩ :=
    saved_loads (pre := [.ptyOut [0x1B]]) (w := Handoff.someWorld) (by decide +kernel)
  have same :
      Session.saveAt State.boot
          (fun bytes =>
            (Handoff.load bytes).map fun r => ((Session.step r.1 (.ptyOut [0x18])).1, r.2))
          Session.step Handoff.save (.boot (Vt.Vt.init 1 1) [] []) [.ptyOut [0x1B]]
          Handoff.someWorld =
        Session.saveAt State.boot Handoff.load Session.step Handoff.save
          (.boot (Vt.Vt.init 1 1) [] []) [.ptyOut [0x1B]] Handoff.someWorld :=
    rfl
  have shown :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.1
      (.boot (Vt.Vt.init 1 1) [] []) (.init 1 1) [.ptyOut [0x1B]] _ b (same.trans saved)
  simp only [loaded, Option.map_some, Session.reach, Session.Origin.start, Option.some.injEq,
    Prod.mk.injEq, and_true] at shown
  have scanner := congrArg State.scanner shown
  revert scanner
  decide +kernel

theorem upgrade_continues_rejects_cancelling :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            (Session.Machine.cancelsBegun Session.impl) Session.process App.client exec :=
  upgrade_continues_rejects_cancelling_parts

private theorem upgrade_continues_rejects_unconnected_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.dropsConns Session.process)
            App.client exec := by
  intro h
  have kept :=
    (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.1 0
      { listenFd := 3, ptyFd := 4, childPid := 1, signals := (5, 6), locks := [7], conns := [],
        ptyIn := [], login := false, asker := 0 }
  revert kept
  decide

theorem upgrade_continues_rejects_unconnected :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl (Process.dropsConns Session.process) App.client exec :=
  upgrade_continues_rejects_unconnected_parts

private theorem upgrade_continues_rejects_unprobed_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.unprobed Session.process)
            App.client exec := by
  intro h
  obtain ⟨_, none_some, _⟩ :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.1 none).1 rfl
  cases none_some

theorem upgrade_continues_rejects_unprobed :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl (Process.unprobed Session.process) App.client exec :=
  upgrade_continues_rejects_unprobed_parts

private theorem upgrade_continues_rejects_any_format_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save
            (Process.anyFormat Session.process) App.client exec := by
  intro h
  obtain ⟨_, none, mem⟩ :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.1 (some [])).1
      rfl
  cases none
  cases mem

theorem upgrade_continues_rejects_any_format :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.anyFormat Session.process) App.client exec :=
  upgrade_continues_rejects_any_format_parts

private theorem upgrade_continues_rejects_credulous_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.takesAll Session.process) App.client exec := by
  intro h
  have empty := (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.1 []
  simp [Process.takesAll, Upgrade.takesAll, Handoff.load_nil] at empty

theorem upgrade_continues_rejects_credulous :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl (Process.takesAll Session.process) App.client exec :=
  upgrade_continues_rejects_credulous_parts

private theorem upgrade_continues_rejects_names_no_format_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.namesNoFormat Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have printed := parts.2.2.2.2.2.2.2.2.1
  simp only [Process.namesNoFormat, Upgrade.formatsText_eq] at printed
  exact absurd printed (by decide)

theorem upgrade_continues_rejects_names_no_format :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.namesNoFormat Session.process) App.client exec :=
  upgrade_continues_rejects_names_no_format_parts

private theorem upgrade_continues_rejects_reads_no_format_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.readsNoFormat Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have read := congrFun parts.2.2.2.2.2.2.2.2.2.1 (Upgrade.formatsText ++ "\n").toUTF8
  rw [Upgrade.readFormats_formatsText] at read
  simp [Process.readsNoFormat] at read

theorem upgrade_continues_rejects_reads_no_format :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.readsNoFormat Session.process) App.client exec :=
  upgrade_continues_rejects_reads_no_format_parts

private theorem upgrade_continues_rejects_answers_nothing_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.answersNothing Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have said := congrFun parts.2.2.2.2.2.2.2.2.2.2.1 true
  simp only [Process.answersNothing, Upgrade.takesLine] at said
  exact absurd said (by decide)

theorem upgrade_continues_rejects_answers_nothing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.answersNothing Session.process) App.client exec :=
  upgrade_continues_rejects_answers_nothing_parts

private theorem upgrade_continues_rejects_says_yes_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.saysYes Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have said := congrFun parts.2.2.2.2.2.2.2.2.2.2.1 false
  simp only [Process.saysYes, Upgrade.takesLine] at said
  exact absurd said (by decide)

theorem upgrade_continues_rejects_says_yes :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.saysYes Session.process) App.client exec :=
  upgrade_continues_rejects_says_yes_parts

/-- What a daemon of this version answers of its handoff and its build, when it reports build `n`:
the format it writes, which this version reads. -/
private theorem reported (n : Nat) :
    App.Handover.Daemon.ofInfo [("handoff", Nat.repr Handoff.version), ("build", Nat.repr n)] =
      { handoff := some Handoff.version, build := some n } := by
  have other : ("build" == "handoff") = false := by decide
  simp [App.Handover.Daemon.ofInfo, List.lookup, other, Nat.toNat?_repr]

private theorem upgrade_continues_rejects_kept_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.keeps App.client) exec := by
  intro h
  have kept :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.attach .writable []) 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)]
          true).1.mpr
      ⟨rfl, by
        rw [reported]; decide, by
        rw [reported]; decide⟩
  exact absurd kept (by decide)

theorem upgrade_continues_rejects_kept :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process (App.Client.keeps App.client) exec :=
  upgrade_continues_rejects_kept_parts

private theorem upgrade_continues_rejects_equal_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.anyBuild App.client) exec := by
  intro h
  have equal :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.attach .writable []) 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 1)]
          true).1.mp
      (by
        simp only [App.Client.anyBuild, App.Handover.anyBuild, reported]; decide)
  have older := equal.2.2
  rw [reported] at older
  exact absurd older (by decide)

theorem upgrade_continues_rejects_equal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process (App.Client.anyBuild App.client) exec :=
  upgrade_continues_rejects_equal_parts

private theorem upgrade_continues_rejects_keeps_send_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.keepsSend App.client) exec := by
  intro h
  have kept :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.deliver []) 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)]
          true).1.mpr
      ⟨rfl, by
        rw [reported]; decide, by
        rw [reported]; decide⟩
  exact absurd kept (by decide)

theorem upgrade_continues_rejects_keeps_send :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process (App.Client.keepsSend App.client) exec :=
  upgrade_continues_rejects_keeps_send_parts

private theorem upgrade_continues_rejects_hands_listing_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.handsListing App.client) exec := by
  intro h
  have listed :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.list .summary) 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)]
          true).1.mp
      (by
        simp only [App.Client.handsListing, App.Handover.handsListing, reported]; decide)
  exact absurd listed.1 (by decide)

theorem upgrade_continues_rejects_hands_listing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process (App.Client.handsListing App.client) exec :=
  upgrade_continues_rejects_hands_listing_parts

private theorem upgrade_continues_rejects_unreaching_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.unreaching App.client) exec := by
  intro h
  have reached :=
    congrFun
      (congrFun (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.2.1
        1)
      []
  simp [App.Client.unreaching, App.Handover.Reach.of, App.Handover.Daemon.ofInfo,
    App.Handover.Daemon.hands, App.Handover.Daemon.older] at reached

theorem upgrade_continues_rejects_unreaching :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process (App.Client.unreaching App.client) exec :=
  upgrade_continues_rejects_unreaching_parts

private theorem upgrade_continues_rejects_mute_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.mute App.client) exec := by
  intro h
  have said :=
    congrFun
      (congrFun
        (h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.2.2.1 "a")
      []
  simp [App.Client.mute, App.Handover.Refusal.says, App.Handover.Refusal.of] at said
  exact absurd said.1.1.1.1 (by decide)

theorem upgrade_continues_rejects_mute :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat), Os.Exec.Keeps exec → App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl Session.process (App.Client.mute App.client) exec :=
  upgrade_continues_rejects_mute_parts

private theorem upgrade_continues_rejects_trusting_pid_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.trustsPid Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 []
  have wrong : (Process.trustsPid Session.process).takeover [] = .run .state := rfl
  have right : Takeover.next [] = .run .user := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_trusting_pid :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.trustsPid Session.process) App.client exec :=
  upgrade_continues_rejects_trusting_pid_parts

private theorem upgrade_continues_rejects_any_user_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.anyUser Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 []
  have wrong : (Process.anyUser Session.process).takeover [] = .run .listener := rfl
  have right : Takeover.next [] = .run .user := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_any_user :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.anyUser Session.process) App.client exec :=
  upgrade_continues_rejects_any_user_parts

private theorem upgrade_continues_rejects_any_terminal_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.anyTerminal Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 [true, true, true]
  have wrong :
      (Process.anyTerminal Session.process).takeover [true, true, true] =
        .run .state := rfl
  have right : Takeover.next [true, true, true] = .run .terminal := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_any_terminal :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.anyTerminal Session.process) App.client exec :=
  upgrade_continues_rejects_any_terminal_parts

private theorem upgrade_continues_rejects_taking_early_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.takesEarly Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 [true, true, true, true, true]
  have wrong :
      (Process.takesEarly Session.process).takeover [true, true, true, true, true] =
        .run .take := rfl
  have right : Takeover.next [true, true, true, true, true] = .run .stop := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_taking_early :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.takesEarly Session.process) App.client exec :=
  upgrade_continues_rejects_taking_early_parts

private theorem upgrade_continues_rejects_killing_first_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.killsFirst Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 [true, true, true, true, true, true, true, true]
  have wrong :
      (Process.killsFirst Session.process).takeover
          [true, true, true, true, true, true, true, true] =
        .run .kill := rfl
  have right : Takeover.next [true, true, true, true, true, true, true, true] = .run .take := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_killing_first :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.killsFirst Session.process) App.client exec :=
  upgrade_continues_rejects_killing_first_parts

private theorem upgrade_continues_rejects_leaving_stopped_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.leavesStopped Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 [true, true, true, true, true, true, false]
  have wrong :
      (Process.leavesStopped Session.process).takeover [true, true, true, true, true, true, false] =
        .quit := rfl
  have right : Takeover.next [true, true, true, true, true, true, false] = .resume := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_leaving_stopped :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.leavesStopped Session.process) App.client exec :=
  upgrade_continues_rejects_leaving_stopped_parts

private theorem upgrade_continues_rejects_continuing_others_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.continuesOthers Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 [false]
  have wrong : (Process.continuesOthers Session.process).takeover [false] = .resume := rfl
  have right : Takeover.next [false] = .quit := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_continuing_others :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.continuesOthers Session.process) App.client exec :=
  upgrade_continues_rejects_continuing_others_parts

private theorem upgrade_continues_rejects_giving_up_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.givesUp Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step := congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1 []
  have wrong : (Process.givesUp Session.process).takeover [] = .quit := rfl
  have right : Takeover.next [] = .run .user := rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_giving_up :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.givesUp Session.process) App.client exec :=
  upgrade_continues_rejects_giving_up_parts

private theorem upgrade_continues_rejects_reading_late_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save (Process.readsLate Session.process) App.client exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have step :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.1
      [true, true, true, true, true, true, true, true, true, true]
  have wrong :
      (Process.readsLate Session.process).takeover
          [true, true, true, true, true, true, true, true, true, true] =
        .run .kill := rfl
  have right :
      Takeover.next [true, true, true, true, true, true, true, true, true, true] = .run .ready :=
    rfl
  rw [wrong, right] at step
  simp at step

theorem upgrade_continues_rejects_reading_late :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl (Process.readsLate Session.process) App.client exec :=
  upgrade_continues_rejects_reading_late_parts

private theorem upgrade_continues_rejects_stranding_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.strands App.client) exec := by
  intro h
  have taken :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.attach .writable []) 1 [] true).2.1.mpr
      ⟨rfl, by decide⟩
  exact absurd taken (by decide)

theorem upgrade_continues_rejects_stranding :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.strands App.client) exec :=
  upgrade_continues_rejects_stranding_parts

private theorem upgrade_continues_rejects_takes_listing_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.takesListing App.client) exec := by
  intro h
  have listed :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.list .summary) 1 [] true).2.1.mp
      (by decide)
  exact absurd listed.1 (by decide)

theorem upgrade_continues_rejects_takes_listing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.takesListing App.client) exec :=
  upgrade_continues_rejects_takes_listing_parts

private theorem upgrade_continues_rejects_takes_handing_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.takesHanding App.client) exec := by
  intro h
  have handed :=
    ((h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)).2.2.2.2.2.1
          (.attach .writable []) 1 [("handoff", Nat.repr Handoff.version), ("build", Nat.repr 0)]
          true).1.mpr
      ⟨rfl, by
        rw [reported]; decide, by
        rw [reported]; decide⟩
  revert handed
  simp only [App.Client.takesHanding, App.Handover.takesHanding]
  split <;> simp

theorem upgrade_continues_rejects_takes_handing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.takesHanding App.client) exec :=
  upgrade_continues_rejects_takes_handing_parts

private theorem upgrade_continues_rejects_running_any_words_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.runsAnyWords App.client) exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have ran :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.2
      { reach := .older, verified := true, argv := some ["rename", "a", "b"], id := "a",
        misread := false, self := false, images := true }
  exact absurd ran (by decide)

theorem upgrade_continues_rejects_running_any_words :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.runsAnyWords App.client) exec :=
  upgrade_continues_rejects_running_any_words_parts

private theorem upgrade_continues_rejects_running_itself_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.runsItself App.client) exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have ran :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.2
      { reach := .newer, verified := true, argv := some ["ls"], id := "a",
        misread := false, self := true, images := true }
  exact absurd ran (by decide)

theorem upgrade_continues_rejects_running_itself :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.runsItself App.client) exec :=
  upgrade_continues_rejects_running_itself_parts

private theorem upgrade_continues_rejects_running_unverified_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.runsUnverified App.client) exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have ran :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.2
      { reach := .newer, verified := false, argv := some ["ls"], id := "a",
        misread := false, self := false, images := true }
  exact absurd ran (by decide)

theorem upgrade_continues_rejects_running_unverified :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.runsUnverified App.client) exec :=
  upgrade_continues_rejects_running_unverified_parts

private theorem upgrade_continues_rejects_running_misread_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.runsMisread App.client) exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have ran :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.2
      { reach := .older, verified := true, argv := some ["attach", "a"], id := "a",
        misread := true, self := false, images := true }
  exact absurd ran (by decide)

theorem upgrade_continues_rejects_running_misread :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.runsMisread App.client) exec :=
  upgrade_continues_rejects_running_misread_parts

private theorem upgrade_continues_rejects_running_nothing_parts :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            State.boot Handoff.load Session.step Handoff.save Session.process (App.Client.runsNothing App.client) exec := by
  intro h
  have parts := h (fun pid children kept => (pid, children, kept)) (fun _ _ _ => rfl)
  have ran :=
    congrFun parts.2.2.2.2.2.2.2.2.2.2.2.2
      { reach := .older, verified := true, argv := some ["attach", "a"], id := "a",
        misread := false, self := false, images := true }
  exact absurd ran (by decide)

theorem upgrade_continues_rejects_running_nothing :
    ¬∀ (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat),
        Os.Exec.Keeps exec →
          App.UpgradeContinues.of Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable
            Session.impl Session.process (App.Client.runsNothing App.client) exec :=
  upgrade_continues_rejects_running_nothing_parts

private theorem resume_restores_parts :
    App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
      (fun s => (Session.snapshot s).cwd) Import.impl := by
  rw [App.ResumeRestores, App.client_recover, App.client_shows]
  refine
    ⟨fun c live metaKv => ?_, App.Recovery.recovery_exact, Import.Resurrect.checkpoint_metadata,
      App.Capture.shows_exact, fun _ => rfl, Session.snapshot_cwd,
      Import.Resurrect.checkpoint_notice, Import.Resurrect.captureBytes_eq,
      Import.Resurrect.checkpoint_fields⟩
  have loaded :
    Checkpoint.loadBytes (Checkpoint.saveBytes c) = some { c with vt := c.vt.quiesce } :=
    Checkpoint.loadBytes_saveBytes_live c live
  have restored := (Session.boot_observed c.vt.quiesce c.fields metaKv).2.1
  obtain ⟨-, -, terminal, -, labels, -⟩ :=
    Session.boot_observed (Session.renewed Terminal.ops c.vt.quiesce) c.fields metaKv
  simp only [store_load, store_save, loaded, Option.map_some, Option.getD_some, restored]
  exact ⟨terminal, labels⟩

theorem resume_restores :
    App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl :=
  resume_restores_parts

private theorem resume_restores_rejects_fresh_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step (fun (_ : Option Vt.Vt) => Vt.Vt.init 1 1)
        State.terminal State.fieldList (fun s => (Session.snapshot s).cwd) Import.impl := by
  intro h
  have fresh := (h.1 ⟨Vt.Vt.init 2 1, "", [], none⟩ (.init 2 1) []).1
  obtain ⟨-, -, terminal, -, -, -⟩ :=
    Session.boot_observed (Vt.Vt.init 1 1)
      (((Checkpoint.loadBytes (Checkpoint.saveBytes ⟨Vt.Vt.init 2 1, "", [], none⟩)).map (·.fields)).getD
        [])
      []
  simp only [store_load, store_save] at fresh
  rw [terminal] at fresh
  exact absurd (congrArg Vt.Vt.colCount fresh) (by decide +kernel)

theorem resume_restores_rejects_fresh :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.bootsBlank (Vt.Vt.init 1 1) Session.impl) Import.impl :=
  resume_restores_rejects_fresh_parts

private theorem resume_restores_rejects_forgetful_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) (fun vt _ metaKv => State.boot vt [] metaKv) Session.step Session.bootVt
        State.terminal State.fieldList (fun s => (Session.snapshot s).cwd) Import.impl := by
  intro h
  have kept := (h.1 ⟨Vt.Vt.init 1 1, "", [("started_by", "a")], none⟩ (.init 1 1) []).2
  rw [(Session.boot_observed _ _ _).2.2.2.2.1] at kept
  exact absurd kept (by decide)

theorem resume_restores_rejects_forgetful :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.forgetsFields Session.impl) Import.impl :=
  resume_restores_rejects_forgetful_parts

private theorem resume_restores_rejects_missing_parts :
    ¬App.ResumeRestores (App.Client.damagedAsMissing App.client Session.store) Session.store
        Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step
        Session.bootVt State.terminal State.fieldList (fun s => (Session.snapshot s).cwd)
        Import.impl := by
  intro h
  have empty : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have taken := h.2.1 true (.found ByteArray.empty)
  simp [App.Client.damagedAsMissing, empty] at taken

theorem resume_restores_rejects_missing :
    ¬App.ResumeRestores.of (App.Client.damagedAsMissing App.client Session.store) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl :=
  resume_restores_rejects_missing_parts

private theorem resume_restores_rejects_unread_parts :
    ¬App.ResumeRestores (App.Client.unreadAsMissing App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step
        Session.bootVt State.terminal State.fieldList (fun s => (Session.snapshot s).cwd)
        Import.impl := by
  intro h
  have taken := h.2.1 true (.failed "")
  simp [App.Client.unreadAsMissing, App.client_recover, App.Recovery.recovery_exact] at taken

theorem resume_restores_rejects_unread :
    ¬App.ResumeRestores.of (App.Client.unreadAsMissing App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl :=
  resume_restores_rejects_unread_parts

private theorem resume_restores_rejects_unread_capture_parts :
    ¬App.ResumeRestores (App.Client.unreadAsNoCheckpoint App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step
        Session.bootVt State.terminal State.fieldList (fun s => (Session.snapshot s).cwd)
        Import.impl := by
  intro h
  have shown := h.2.2.2.1 (.failed "") .missing
  simp [App.Client.unreadAsNoCheckpoint, App.client_shows, App.Capture.shows_exact] at shown

theorem resume_restores_rejects_unread_capture :
    ¬App.ResumeRestores.of (App.Client.unreadAsNoCheckpoint App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl :=
  resume_restores_rejects_unread_capture_parts

private theorem resume_restores_rejects_blank_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd)
        (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) := by
  intro h
  exact absurd (h.2.2.1 { name := "a", dir := "x", line := 0 } none).1 (by decide)

theorem resume_restores_rejects_blank :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl (Import.Importer.blank Import.impl (Vt.Vt.init 1 1)) :=
  resume_restores_rejects_blank_parts

private theorem resume_restores_rejects_saved_as_command_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd)
        (Import.Importer.savedAsCommand Import.impl) := by
  intro h
  have named :=
    (h.2.2.1
        { name := "a", dir := "x", line := 0,
          details := { command := "vim", savedCommand := "vim notes" } }
        none).2.1
  exact absurd named (by decide)

theorem resume_restores_rejects_saved_as_command :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl (Import.Importer.savedAsCommand Import.impl) :=
  resume_restores_rejects_saved_as_command_parts

private theorem resume_restores_rejects_command_as_saved_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd)
        (Import.Importer.commandAsSaved Import.impl) := by
  intro h
  have saved :=
    (h.2.2.1
        { name := "a", dir := "x", line := 0,
          details := { command := "vim", savedCommand := "vim notes" } }
        none).2.2.1
  exact absurd saved (by decide)

theorem resume_restores_rejects_command_as_saved :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl (Import.Importer.commandAsSaved Import.impl) :=
  resume_restores_rejects_command_as_saved_parts

private theorem resume_restores_rejects_always_captured_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd)
        (Import.Importer.alwaysCaptured Import.impl) := by
  intro h
  exact absurd (h.2.2.1 { name := "a", dir := "x", line := 0 } none).2.2.2 (by decide)

theorem resume_restores_rejects_always_captured :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl (Import.Importer.alwaysCaptured Import.impl) :=
  resume_restores_rejects_always_captured_parts

private theorem resume_restores_rejects_final_first_parts :
    ¬App.ResumeRestores (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt
        State.terminal State.fieldList (fun s => (Session.snapshot s).cwd) Import.impl := by
  intro h
  have empty : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have loaded := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", [], none⟩ (.init 1 1)
  have shown :=
    h.2.2.2.1 (.found ByteArray.empty) (.found (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩))
  simp [App.Client.finalFirst, App.client_shows, App.Capture.shows_exact, empty, loaded] at shown

theorem resume_restores_rejects_final_first :
    ¬App.ResumeRestores.of (App.Client.finalFirst App.client) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl :=
  resume_restores_rejects_final_first_parts

private theorem resume_restores_rejects_checkpoint_only_parts :
    ¬App.ResumeRestores (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init Vt.Vt.feed
        Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt
        State.terminal State.fieldList (fun s => (Session.snapshot s).cwd) Import.impl := by
  intro h
  have loaded := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", [], none⟩ (.init 1 1)
  have shown := h.2.2.2.1 .missing (.found (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩))
  simp [App.Client.checkpointOnly, App.client_shows, App.Capture.shows_exact, loaded] at shown

theorem resume_restores_rejects_checkpoint_only :
    ¬App.ResumeRestores.of (App.Client.checkpointOnly App.client) Session.store Vt.Vt.init
        Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl Import.impl :=
  resume_restores_rejects_checkpoint_only_parts

private theorem resume_restores_rejects_tiny_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step
        (fun (restored : Option Vt.Vt) =>
          (restored.map fun v => Session.bootVt (some v)).getD (Vt.Vt.init 1 1)) State.terminal
        State.fieldList (fun s => (Session.snapshot s).cwd) Import.impl := by
  intro h
  have fresh := congrArg Vt.Vt.colCount (h.2.2.2.2.1 none)
  revert fresh
  decide

theorem resume_restores_rejects_tiny :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.freshFrom (Vt.Vt.init 1 1) Session.impl)
        Import.impl :=
  resume_restores_rejects_tiny_parts

private theorem resume_restores_rejects_as_left_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step
        (fun (restored : Option Vt.Vt) => restored.getD (Session.bootVt none)) State.terminal
        State.fieldList (fun s => (Session.snapshot s).cwd) Import.impl := by
  intro h
  have pasted :=
    congrArg (·.getModes.bracketedPaste)
      (h.2.2.2.2.1 (some ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x30, 0x34, 0x68])))
  revert pasted
  decide +kernel

theorem resume_restores_rejects_as_left :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops)
        (Session.Machine.resumesAsLeft Session.impl) Import.impl :=
  resume_restores_rejects_as_left_parts

private theorem resume_restores_rejects_dirless_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun (_ : State) => "") Import.impl := by
  intro h
  have saved := h.2.2.2.2.2.1 (Vt.Vt.init 1 1) [] [("start_dir", "/x")] []
  exact absurd saved (by decide)

theorem resume_restores_rejects_dirless :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) (Session.Machine.dirless Session.impl) Import.impl :=
  resume_restores_rejects_dirless_parts

private theorem resume_restores_rejects_blank_screens_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd)
        (Import.Importer.blankScreens Import.impl Vt.Vt.init) := by
  intro h
  have screen :=
    congrArg Vt.Vt.cursorPos
      (h.2.2.2.2.2.2.1 { name := "a", dir := "x", line := 0, details := { cols := 2, rows := 1 } }
        (some "x"))
  revert screen
  decide +kernel

theorem resume_restores_rejects_blank_screens :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl
        (Import.Importer.blankScreens Import.impl Vt.Vt.init) :=
  resume_restores_rejects_blank_screens_parts

private theorem resume_restores_rejects_uncaptured_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd) (Import.Importer.uncaptured Import.impl) := by
  intro h
  have input := h.2.2.2.2.2.2.2.1 "x"
  revert input
  decide +kernel

theorem resume_restores_rejects_uncaptured :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl (Import.Importer.uncaptured Import.impl) :=
  resume_restores_rejects_uncaptured_parts

private theorem resume_restores_rejects_unlabelled_parts :
    ¬App.ResumeRestores App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
        Vt.Vt.Decodable (Session.renewed Terminal.ops) State.boot Session.step Session.bootVt State.terminal State.fieldList
        (fun s => (Session.snapshot s).cwd) (Import.Importer.unlabelled Import.impl) := by
  intro h
  have fields :=
    congrArg (List.lookup "tmux.title")
      (h.2.2.2.2.2.2.2.2 { name := "a", dir := "x", line := 0, details := { title := "t" } } none)
  revert fields
  decide +kernel

theorem resume_restores_rejects_unlabelled :
    ¬App.ResumeRestores.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
        Vt.Vt.quiesce Vt.Vt.Decodable (Session.renewed Terminal.ops) Session.impl (Import.Importer.unlabelled Import.impl) :=
  resume_restores_rejects_unlabelled_parts

theorem command_held : Session.Offer.Held Terminal.ops Session.offer := Session.Offer.holds_holds

theorem command_held_rejects_entered :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.enters Session.offer) := fun h =>
  absurd (show some "a\r" = some "a" from h (Vt.Vt.init 1 1) { last := some "a" }) (by decide)

theorem command_held_rejects_forgotten :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.forgets Session.offer) := fun h =>
  absurd (show none = some "a" from h (Vt.Vt.init 1 1) { last := some "a" }) (by decide)

theorem command_held_rejects_ended :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.clings Session.offer) := fun h =>
  absurd (show some "a" = none from h (Vt.Vt.init 1 1) { front := .shell, last := some "a" })
    (by decide)

theorem command_held_rejects_unquoted :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.unquoted Session.offer) := by
  intro h
  obtain ⟨line, held, -, read⟩ :
    ∃ line, some "a b" = some line ∧ _ ∧ Session.Offer.words line = some ["a b"] :=
    h (Vt.Vt.init 1 1) { front := .program ["a b"] }
  obtain rfl := Option.some.inj held
  exact absurd read (by decide)

theorem command_held_rejects_forgetful :
    ¬Session.Offer.Held Terminal.ops (Session.Offer.Offers.forgetful Session.offer) := by
  intro h
  obtain ⟨line, held, -, read⟩ :
    ∃ line, some "a -c" = some line ∧ _ ∧ Session.Offer.words line = some ["a", "-r", "7"] :=
    h (Vt.Vt.init 1 1)
      { front := .program ["a", "-c"],
        talk :=
          some
            ({ name := "a", resume := ["-r"], chooses := ["-c"], flags := [], singles := [] },
              "7", ["a", "-c"]) }
  obtain rfl := Option.some.inj held
  exact absurd read (by decide)

theorem command_held_rejects_believed :
    ¬Session.Offer.Held Terminal.ops
        (Session.Offer.Offers.believes Terminal.ops Session.offer) := by
  intro h
  have held :
    (Session.Offer.Offers.believes Terminal.ops Session.offer).holds
        ((Vt.Vt.init 2 1).feed "a".toUTF8.toList) {} =
      none :=
    h _ {}
  revert held
  decide +kernel

theorem command_offered : Session.Offer.Offered Terminal.ops Session.offer :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem command_offered_rejects_eager :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.eager Session.offer) := fun h =>
  absurd (h.1 (Vt.Vt.init 1 1) [{ id := 1, attached := true }] { line := "a" }) (by decide +kernel)

theorem command_offered_rejects_repeated :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.repeats Session.offer) := fun h =>
  absurd
    (h.1 ((Vt.Vt.init 1 1).feed "\x1b[?2004h".toUTF8.toList) [{ id := 1, attached := true }]
      { line := "a" })
    (by decide +kernel)

theorem command_offered_rejects_late :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.lingers Session.offer) := fun h =>
  absurd (h.1 (Vt.Vt.init 1 1) [] { line := "a", prompted := true }) (by decide +kernel)

theorem command_offered_rejects_overtyped :
    ¬Session.Offer.Offered Terminal.ops (Session.Offer.Offers.overtypes Session.offer) := fun h =>
  absurd (h.2 true [0]) (by decide)

theorem unloaded_told : App.UnloadedTold App.client :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem unloaded_told_rejects_kill : ¬App.UnloadedTold (App.Client.suggestsKill App.client) := by
  intro h
  exact absurd (h.1 .checkpoint "a" "p" .missing) (by decide)

theorem unloaded_told_rejects_newer_as_damaged :
    ¬App.UnloadedTold (App.Client.newerAsDamaged App.client) := by
  intro h
  exact absurd (h.1 .checkpoint "a" "p" (.found ⟨#[0x4C, 0x4E, 0x47, 0x52, 14]⟩)) (by decide)

theorem unloaded_told_rejects_unresolved_missing :
    ¬App.UnloadedTold (App.Client.unresolvedAsMissing App.client) := by
  intro h
  exact absurd (h.2 "a" "d" (.empty "a")) (by decide)

end Linger
