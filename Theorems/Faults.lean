module

public import Linger.App.CoreCode.Client
public import Linger.App.CoreCode.Recovery
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Checkpoint
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.Session.CoreCode.Process
public import Linger.App.CoreSpec.Session
public import Linger.App.CoreSpec.Wrong
public import Linger.Session.WorldSpec
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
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
import all Linger.Session.Proofs.Disk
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

/-! # Part 10 of `Challenge.lean`, graceful under load and faults: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem crash_resumes (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) (create synced : Bool) (old new : Checkpoint.Ckpt Vt.Vt)
    (hold : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable old.vt)
    (hnew : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable new.vt) :
    ∃ c,
      App.Recovery.decide create
            (afterCrash (some (Checkpoint.saveBytes old)) (Checkpoint.saveBytes new) synced) =
          .resume c ∧
        (c = { new with vt := new.vt.quiesce } ∨
          synced = false ∧ c = { old with vt := old.vt.quiesce }) := by
  have resumes (c : Checkpoint.Ckpt Vt.Vt)
    (h : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable c.vt) :
    App.Recovery.decide create (some (Checkpoint.saveBytes c)) =
      .resume { c with vt := c.vt.quiesce } := by
    rw [App.Recovery.recovery_exact create _]
    simp only [Option.map_some, Option.getD_some]
    rw [Checkpoint.loadBytes_saveBytes_live c h]
    rfl
  obtain ⟨kept, torn⟩ := durable (some (Checkpoint.saveBytes old)) (Checkpoint.saveBytes new)
  cases synced with
  | true => exact ⟨_, by rw [kept, resumes new hnew], .inl rfl⟩
  | false =>
    rcases torn with found | found
    · exact ⟨_, by rw [found, resumes old hold], .inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, by rw [found, resumes new hnew], .inl rfl⟩

theorem unsaved_due (vt : Vt.Vt) (fields metaKv : List (String × String)) (pre post : List Event)
    (ev : Event) :
    Session.Trace.unended (pre ++ ev :: post) = true →
      (Session.step (Session.trace Session.step (State.boot vt fields metaKv) pre).1
              ev).1.terminal ≠
          (Session.trace Session.step (State.boot vt fields metaKv) pre).1.terminal ∨
        (Session.step (Session.trace Session.step (State.boot vt fields metaKv) pre).1
              ev).1.fieldList ≠
          (Session.trace Session.step (State.boot vt fields metaKv) pre).1.fieldList →
      Effect.checkpoint ∉
        (Session.trace Session.step (Session.trace Session.step (State.boot vt fields metaKv) pre).1
            (ev :: post)).2 →
      ∃ due,
        due ≤ Session.clock pre + ckptIntervalMs ∧
          (∃ wake,
            (Session.trace Session.step
                    (Session.trace Session.step (State.boot vt fields metaKv) pre).1
                    (ev :: post)).1.nextTick =
                some wake ∧
              wake ≤ due) ∧
          ∀ now,
            due ≤ now →
              Effect.checkpoint ∈
                (Session.step
                    (Session.trace Session.step
                        (Session.trace Session.step (State.boot vt fields metaKv) pre).1
                        (ev :: post)).1
                    (.tick now)).2 := by
  intro quiet changed unsaved
  simp only [Session.Trace.unended, List.all_append, Bool.and_eq_true] at quiet
  exact
    Session.unsaved_due _ ev post (Session.boot_lastCkptMs_le vt fields metaKv pre)
      (Session.trace_unended vt fields metaKv pre (List.all_eq_true.mp quiet.1)) quiet.2 changed
      unsaved

theorem failed_due (vt : Vt.Vt) (fields metaKv : List (String × String)) (pre post : List Event) :
    Session.Trace.unended (pre ++ .checkpointFailed :: post) = true →
      Effect.checkpoint ∉
        (Session.trace Session.step (Session.trace Session.step (State.boot vt fields metaKv) pre).1
            (.checkpointFailed :: post)).2 →
      ∃ due,
        due ≤ Session.clock pre + ckptIntervalMs ∧
          (∃ wake,
            (Session.trace Session.step
                    (Session.trace Session.step (State.boot vt fields metaKv) pre).1
                    (.checkpointFailed :: post)).1.nextTick =
                some wake ∧
              wake ≤ due) ∧
          ∀ now,
            due ≤ now →
              Effect.checkpoint ∈
                (Session.step
                    (Session.trace Session.step
                        (Session.trace Session.step (State.boot vt fields metaKv) pre).1
                        (.checkpointFailed :: post)).1
                    (.tick now)).2 := by
  intro quiet unsaved
  simp only [Session.Trace.unended, List.all_append, Bool.and_eq_true] at quiet
  exact
    Session.failed_due _ post (Session.boot_lastCkptMs_le vt fields metaKv pre)
      (Session.trace_unended vt fields metaKv pre (List.all_eq_true.mp quiet.1)) quiet.2 unsaved

theorem boot_due (vt : Vt.Vt) (fields metaKv : List (String × String)) (post : List Event) :
    Session.Trace.unended post = true →
      Effect.checkpoint ∉ (Session.trace Session.step (State.boot vt fields metaKv) post).2 →
      ∃ due,
        due ≤ Session.clock [] + ckptIntervalMs ∧
          (∃ wake,
            (Session.trace Session.step (State.boot vt fields metaKv) post).1.nextTick = some wake ∧
              wake ≤ due) ∧
          ∀ now,
            due ≤ now →
              Effect.checkpoint ∈
                (Session.step (Session.trace Session.step (State.boot vt fields metaKv) post).1
                    (.tick now)).2 := by
  intro quiet unsaved
  simpa [Session.clock] using Session.boot_due vt fields metaKv post quiet unsaved

/-- A disk that keeps every save whole, which `Disk.Durable` allows: a fault's kill needs one. -/
private theorem keeps_new :
    Disk.Durable (fun (_ : Option ByteArray) (new : ByteArray) (_ : Bool) => some new) := fun _ _ =>
  ⟨rfl, .inr rfl⟩

private theorem crash_costs_last_save_parts
    (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) :
    App.CrashCostsLastSave App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
      Vt.Vt.Decodable Session.step State.boot State.terminal State.fieldList State.nextTick
      afterCrash := by
  rw [App.CrashCostsLastSave, App.client_recover]
  exact ⟨crash_resumes afterCrash durable, boot_due, unsaved_due, failed_due⟩

theorem crash_costs_last_save (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray)
    (durable : Disk.Durable afterCrash) :
    App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
      Vt.Vt.quiesce Vt.Vt.Decodable Session.impl afterCrash :=
  crash_costs_last_save_parts afterCrash durable

private theorem crash_costs_last_save_rejects_fresh_parts :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave (App.Client.alwaysFresh App.client) Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.step State.boot
            State.terminal State.fieldList State.nextTick afterCrash := by
  intro h
  -- a command that starts a new session whatever the checkpoint's path holds
  obtain ⟨_, fresh, -⟩ :=
    (h _ keeps_new).1 true true ⟨Vt.Vt.init 1 1, "", []⟩ ⟨Vt.Vt.init 1 1, "", []⟩ (.init 1 1)
      (.init 1 1)
  cases fresh

theorem crash_costs_last_save_rejects_fresh :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of (App.Client.alwaysFresh App.client) Session.store Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable Session.impl afterCrash :=
  crash_costs_last_save_rejects_fresh_parts

/-- A booted session's first printed byte changes its terminal: the cursor moves. -/
private theorem printed_moves :
    (Session.step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [0x41])).1.terminal ≠
      (State.boot (Vt.Vt.init 2 1) [] []).terminal := by
  intro same
  have printed :
    (Session.step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [0x41])).1.terminal =
      (Vt.Vt.init 2 1).feed [0x41] :=
    Session.step_ptyOut_vt _ _
  have moved : ((Vt.Vt.init 2 1).feed [0x41]).cursorPos = (1, 0) := by decide +kernel
  have home : (Vt.Vt.init 2 1).cursorPos = (0, 0) := by decide +kernel
  have := congrArg Vt.Vt.cursorPos same
  change
    ((Session.step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [0x41])).1.terminal).cursorPos =
      (State.boot (Vt.Vt.init 2 1) [] []).terminal.cursorPos at this
  rw [printed, moved] at this
  exact absurd (this.trans home) (by decide)

private theorem crash_costs_last_save_rejects_unsaved_parts :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.without Effect.saves Session.step) State.boot
            State.terminal State.fieldList State.nextTick afterCrash := by
  intro h
  -- a daemon that saves no checkpoint, so a printed screen is never saved
  obtain ⟨due, -, -, saved⟩ :=
    (h _ keeps_new).2.2.1 (Vt.Vt.init 2 1) [] [] [] [] (.ptyOut [0x41]) rfl (.inl printed_moves)
      (by simp [Session.trace, Session.without, Effect.saves])
  have kept := saved due (Nat.le_refl _)
  simp [Session.without, Effect.saves] at kept

theorem crash_costs_last_save_rejects_unsaved :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray), Disk.Durable afterCrash → App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.without Effect.saves Session.impl) afterCrash :=
  crash_costs_last_save_rejects_unsaved_parts

private theorem crash_costs_last_save_rejects_never_parts :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable Session.step State.boot State.terminal State.fieldList
            (fun _ => none) afterCrash := by
  intro h
  -- a session that never asks to be woken, so the tick that saves a printed screen never comes
  have quiet :
    Effect.checkpoint ∉ (Session.step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [0x41])).2 := by
    rw [Session.step_ptyOut_effects]
    simp [Session.broadcast, Session.State.boot]
  obtain ⟨_, -, ⟨_, asleep, -⟩, -⟩ :=
    (h _ keeps_new).2.2.1 (Vt.Vt.init 2 1) [] [] [] [] (.ptyOut [0x41]) rfl (.inl printed_moves)
      (by simpa [Session.trace] using quiet)
  cases asleep

theorem crash_costs_last_save_rejects_never :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray), Disk.Durable afterCrash → App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.neverWakes Session.impl) afterCrash :=
  crash_costs_last_save_rejects_never_parts

theorem crash_costs_last_save_rejects_clean_boot :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.cleanBoot Session.impl) afterCrash := by
  intro h
  -- a boot that asks for no tick, so the tick that saves a session whose program never writes
  -- never comes
  obtain ⟨_, -, ⟨_, asleep, -⟩, -⟩ :=
    (h _ keeps_new).2.1 (Vt.Vt.init 1 1) [] [] [] rfl (by simp [Session.trace])
  cases asleep

private theorem crash_costs_last_save_rejects_unretried_parts :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.failDeaf Session.step) State.boot
            State.terminal State.fieldList State.nextTick afterCrash := by
  intro h
  -- the save a fresh session's tick a minute in asks fails: the wrong daemon takes no note, and
  -- its session, clean since that save, never asks to be woken for the save it lost
  obtain ⟨_, -, ⟨_, asleep, -⟩, -⟩ :=
    (h _ keeps_new).2.2.2 (Vt.Vt.init 1 1) [] [] [.tick ckptIntervalMs] [] rfl
      (by simp [Session.trace, Session.failDeaf])
  cases asleep

theorem crash_costs_last_save_rejects_unretried :
    ¬∀ (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray),
        Disk.Durable afterCrash →
          App.CrashCostsLastSave.of App.client Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable (Session.Machine.failDeaf Session.impl) afterCrash :=
  crash_costs_last_save_rejects_unretried_parts

theorem late_disk_told : Session.Disk.Told Session.process := Session.Disk.told_holds

theorem late_disk_told_rejects_silent :
    ¬Session.Disk.Told (Process.proceedsSilently Session.process) := by
  intro h
  -- an ending told as if its final screen had landed, when it missed its deadline
  have told := (h .tell [.final] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).1
  exact absurd told (by decide +kernel)

theorem late_disk_told_rejects_waiting :
    ¬Session.Disk.Told (Process.waitsOnDisk Session.process) := by
  intro h
  -- a fence that never tells, since it never hears its deadline pass
  have told := (h .tell [.final] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).1
  exact absurd told (by decide +kernel)

theorem late_disk_told_rejects_failure_ignored :
    ¬Session.Disk.Told (Process.ignoresFailures Session.process) := by
  intro h
  -- a start that runs its program after its first save failed
  have told := (h .begin [.checkpoint] 0 [.fails .checkpoint] fun k => by
    cases k <;> decide +kernel).1
  exact absurd told (by decide +kernel)

theorem late_disk_told_rejects_given_up :
    ¬Session.Disk.Told (Process.givesUpName Session.process) := by
  intro h
  -- a release that gives the name up while its end record is still in flight
  have released := (h .release [.record] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).2.2.1
  exact absurd released (by decide +kernel)

theorem late_disk_told_rejects_kept :
    ¬Session.Disk.Told (Process.keepsLateWrites Session.process) := by
  intro h
  -- a refused upgrade that keeps the handoff that landed after its deadline
  have undone := (h .replace [.handoff] 0 [.tick Session.Disk.waitMs, .lands .handoff] fun k => by
    cases k <;> decide +kernel).2.1 .handoff
  exact absurd undone (by decide +kernel)

theorem late_disk_told_rejects_early :
    ¬Session.Disk.Told (Process.undoesEarly Session.process) := by
  intro h
  -- a failed start that undoes its first save before it landed
  have undone := (h .begin [.checkpoint] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).2.1 .checkpoint
  exact absurd undone (by decide +kernel)

theorem late_disk_told_rejects_unbarred :
    ¬Session.Disk.Told (Process.barsNothing Session.process) := by
  intro h
  -- a fence that decided late and lets an upgrade through while its write is in flight
  have barred := (h .tell [.final] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).2.2.2.2
  exact absurd barred (by decide +kernel)

theorem late_writes_undone : Session.Disk.Undone Session.process := Session.Disk.undone_holds

theorem late_writes_undone_rejects_kept :
    ¬Session.Disk.Undone (Process.keepsLateWrites Session.process) := by
  intro h
  -- a refused upgrade whose handoff, landed late, stays on disk
  have kept :=
    h .replace [.handoff] 0 [.tick Session.Disk.waitMs, .lands .handoff] (fun _ => none)
      (fun _ => some [1]) (by decide +kernel) (fun k => by cases k <;> decide +kernel) .handoff
      (by decide +kernel)
  exact absurd kept (by decide +kernel)

theorem late_writes_undone_rejects_always :
    ¬Session.Disk.Undone (Process.undoesAlways Session.process) := by
  intro h
  -- a final screen that landed in time and is undone all the same
  have undone :=
    h .tell [.final] 0 [.lands .final] (fun _ => none) (fun _ => some [1]) (by decide +kernel)
      (fun k => by cases k <;> decide +kernel) .final (by decide +kernel)
  exact absurd undone (by decide +kernel)

end Linger
