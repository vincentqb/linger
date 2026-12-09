module

public import Linger.App.CoreCode.Capture
public import Linger.App.CoreSpec
public import Linger.Import.CoreCode.Resurrect
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Claim
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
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
import all Linger.Session.Proofs.Bounds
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

/-! # Part 6 of `Challenge.lean`, bounded and clean: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem locks_named (records : Session.Records) (name : String)
    (before : ∀ held ∈ records.locks, held = name ∨ records.holds held = true) :
    (Session.Locks.release records name).sockets = records.sockets ∧
      (Session.Locks.release records name).notifies = records.notifies ∧
      (Session.Locks.release records name).checkpoints = records.checkpoints ∧
      (Session.Locks.release records name).endings = records.endings ∧
      (∀ held ∈ records.locks,
        records.holds held = true → held ∈ (Session.Locks.release records name).locks) ∧
      ∀ held ∈ (Session.Locks.release records name).locks,
        (Session.Locks.release records name).holds held = true :=
  Session.Locks.release_named records name before

theorem locks_named_rejects_kept :
    ¬∀ (records : Session.Records) (name : String),
        (∀ held ∈ records.locks, held = name ∨ records.holds held = true) →
          ((fun (records : Session.Records) (_ : String) => records) records name).sockets =
              records.sockets ∧
            ((fun (records : Session.Records) (_ : String) => records) records name).notifies =
              records.notifies ∧
            ((fun (records : Session.Records) (_ : String) => records) records name).checkpoints =
              records.checkpoints ∧
            ((fun (records : Session.Records) (_ : String) => records) records name).endings =
              records.endings ∧
            (∀ held ∈ records.locks,
              records.holds held = true →
                held ∈
                  ((fun (records : Session.Records) (_ : String) => records) records name).locks) ∧
            ∀ held ∈ ((fun (records : Session.Records) (_ : String) => records) records name).locks,
              ((fun (records : Session.Records) (_ : String) => records) records name).holds held =
                true := by
  intro h
  have :=
    (h { sockets := [], checkpoints := [], endings := [], locks := ["a"] } "a" (by simp)).2.2.2.2.2
      "a" (by simp)
  simp [Session.Records.holds] at this

theorem bounded :
    App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
      State.nextTick Session.pollTimeout Offloop.ask Offloop.done App.Capture.phases
      App.Capture.plan Import.Resurrect.captureBytes Import.Resurrect.captureLimit :=
  ⟨Session.bounds_holds Handoff.load fun _ _ _ loaded => (Handoff.load_valid loaded).1,
    Offloop.coalesces_holds, App.Capture.locks_to_read_holds, Session.pollTimeout_timeoutOf,
    Import.Resurrect.captureBytes_bounded⟩

theorem bounded_rejects_crowded :
    ¬App.Bounded State.boot Handoff.load Session.step State.client?
        (fun (_ : State) => List.replicate (maxClients + 1) ({ id := 0 } : Client)) State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done App.Capture.phases
        App.Capture.plan Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  intro h
  -- a roster that holds one connection more than the cap, from the boot on
  have crowded := (h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
  simp only [List.length_replicate] at crowded
  omega

theorem bounded_rejects_overfull :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster
        (fun st =>
          if st.terminal.colCount = 80 then [] else List.replicate (maxFields + 1) ("", ""))
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done App.Capture.phases
        App.Capture.plan Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  intro h
  -- a record that holds one field more than the cap, unless the screen is 80 columns wide
  obtain ⟨-, -, narrow, -, -, -⟩ := Session.boot_observed (Vt.Vt.init 1 1) [] []
  have overfull :=
    (h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.1
  simp only [narrow] at overfull
  exact absurd overfull (by decide +kernel)

theorem bounded_rejects_oversize :
    ¬App.Bounded State.boot Handoff.load
        (fun (s : State) (_ : Event) =>
          (s,
            ([.send 0 (.output (List.replicate (Wire.maxPayload + 1) 0))] :
              List (Effect Replay.Plan))))
        State.client? State.roster State.fieldList State.nextTick Session.pollTimeout Offloop.ask
        Offloop.done App.Capture.phases App.Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  intro h
  -- a frame one byte longer than a frame's payload, at every event
  have oversize :=
    (h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.1 (.tick 0)
      _ (List.mem_singleton_self _)
  simp only [Effect.Fits, Wire.Msg.Fits, List.length_replicate] at oversize
  omega

theorem bounded_rejects_twice :
    ¬App.Bounded State.boot Handoff.load
        (fun (s : State) (_ : Event) =>
          (s, ([.resizePty 1 1, .resizePty 1 1] : List (Effect Replay.Plan))))
        State.client? State.roster State.fieldList State.nextTick Session.pollTimeout Offloop.ask
        Offloop.done App.Capture.phases App.Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  intro h
  -- two resizes of the pty for a read from a connection that is not attached
  obtain ⟨-, none⟩ := Session.connected_client_witness
  have twice :=
    ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.1 1 []).2
      (by simp [none])
  exact absurd twice (by decide)

theorem bounded_rejects_poll :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        (fun (_ : State) => (some 0 : Option Nat)) Session.pollTimeout Offloop.ask Offloop.done
        App.Capture.phases App.Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  intro h
  -- a session that asks for a tick at every state, however many it was given
  exact
    absurd
      ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.2 0 0
        rfl)
      (by simp)

theorem bounded_rejects_polling :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick (fun (_ : Nat) (_ : List Nat) => (100 : Int32)) Offloop.ask Offloop.done
        App.Capture.phases App.Capture.plan Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  intro h
  -- a poll that wakes every 100 ms though the daemon holds no deadline
  exact absurd (h.2.2.2.1 0 []) (by decide)

theorem bounded_rejects_eager :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.eager Offloop.done App.Capture.phases
        App.Capture.plan Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  intro h
  -- two writes asked for at once both start, neither waiting for the other
  have twice := (h.2.1 (W := Unit) [] () 0).2 [.ask (), .ask ()]
  simp [Offloop.cycle, Offloop.eager, Offloop.Op.isDone] at twice

theorem bounded_rejects_held :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done (fun steps => [.locked steps])
        App.Capture.plan Import.Resurrect.captureBytes Import.Resurrect.captureLimit := by
  intro h
  -- a shell that holds the locks through every step, the write included
  exact absurd (h.2.2.1.1 [.write]) (by decide)

theorem bounded_rejects_inside :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done App.Capture.phases
        [.acquire, .load, .render, .write, .release] Import.Resurrect.captureBytes
        Import.Resurrect.captureLimit := by
  intro h
  -- the write runs holding the locks, and it waits on whoever reads it
  exact absurd (h.2.2.1.2.2.2 .write (by decide)) (by decide)

theorem bounded_rejects_unbounded :
    ¬App.Bounded State.boot Handoff.load Session.step State.client? State.roster State.fieldList
        State.nextTick Session.pollTimeout Offloop.ask Offloop.done App.Capture.phases
        App.Capture.plan
        (fun (_ : String) => List.replicate (2 * Import.Resurrect.captureLimit + 1) (0 : UInt8))
        Import.Resurrect.captureLimit := by
  intro h
  -- a capture one byte longer than twice the cap, whatever the pane holds
  exact absurd (h.2.2.2.2 "") (by simp)

end Linger
