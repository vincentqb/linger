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
import all Linger.Session.Proofs.Lines
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Shown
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
            (Os.Found.ofOption
              (afterCrash (some (Checkpoint.saveBytes old)) (Checkpoint.saveBytes new) synced)) =
          .resume c ∧
        (c = { new with vt := new.vt.quiesce } ∨
          synced = false ∧ c = { old with vt := old.vt.quiesce }) := by
  have resumes (c : Checkpoint.Ckpt Vt.Vt)
    (h : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable c.vt) :
    App.Recovery.decide create (Os.Found.ofOption (some (Checkpoint.saveBytes c))) =
      .resume { c with vt := c.vt.quiesce } := by
    rw [App.Recovery.recovery_exact create _]
    simp only [Os.Found.ofOption]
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
  obtain ⟨_, fresh, -⟩ :=
    (h _ keeps_new).1 true true ⟨Vt.Vt.init 1 1, "", [], none⟩ ⟨Vt.Vt.init 1 1, "", [], none⟩
      (.init 1 1) (.init 1 1)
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

theorem saves_told : Session.SavesTold.of Session.impl :=
  ⟨fun vt fields metadata => boot_saves vt fields metadata, fun _ _ s _ =>
    ⟨infoFields_saves s, step_saves s⟩⟩

theorem saves_told_rejects_untold :
    ¬Session.SavesTold.of (Session.Machine.savesUntold Session.impl) := by
  intro h
  obtain ⟨rest, record, told⟩ :=
    (h.2 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
  have untold : rest.filter (fun kv => Saves.keys.contains kv.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro kv mem
    have kept :
      kv ∈ (Session.Machine.savesUntold Session.impl).record (State.boot (Vt.Vt.init 1 1) [] []) := by
      rw [record]
      exact List.mem_append_right _ mem
    simp only [Session.Machine.savesUntold, List.mem_filter] at kept
    simpa using kept.2
  rw [untold] at told
  simp [Saves.fields] at told

theorem saves_told_rejects_deaf :
    ¬Session.SavesTold.of (Session.Machine.savesDeaf Session.impl) := by
  intro h
  have told := (h.2 (.boot (Vt.Vt.init 1 1) [] []) [] _ rfl).2 .checkpointFailed
  exact absurd (congrArg Saves.failed told) (by decide +kernel)

theorem saves_told_rejects_sticky :
    ¬Session.SavesTold.of (Session.Machine.savesSticky Session.impl) := by
  intro h
  have told :=
    (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.checkpointFailed] _ rfl).2 (.checkpointSaved 7)
  exact absurd (congrArg Saves.failed told) (by decide +kernel)

theorem saves_told_rejects_kept_late :
    ¬Session.SavesTold.of (Session.Machine.savesKeepLate Session.impl) := by
  intro h
  have told := (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.checkpointLate] _ rfl).2 (.checkpointSaved 7)
  exact absurd (congrArg Saves.late told) (by decide +kernel)

theorem saves_told_rejects_ticked_late :
    ¬Session.SavesTold.of (Session.Machine.savesTickLate Session.impl) := by
  intro h
  have told := (h.2 (.boot (Vt.Vt.init 1 1) [] []) [] _ rfl).2 (.tick 0)
  exact absurd (congrArg Saves.late told) (by decide +kernel)

theorem saves_told_rejects_sampled :
    ¬Session.SavesTold.of (Session.Machine.savesSampled Session.impl) := by
  intro h
  have told :=
    (h.2 (.boot (Vt.Vt.init 1 1) [] []) [] _ rfl).2
      (.observed { nowMs := 0, wallS := 0, login := false, foreground := none })
  exact absurd (congrArg Saves.landed told) (by decide +kernel)

theorem saves_told_rejects_refreshed :
    ¬Session.SavesTold.of (Session.Machine.savesRefreshed Session.impl) := by
  intro h
  have told := (h.2 (.boot (Vt.Vt.init 1 1) [] []) [.checkpointFailed] _ rfl).2 (.msg 0 .info)
  exact absurd (congrArg Saves.failed told) (by decide +kernel)

theorem saves_told_rejects_dated_at_ask :
    ¬Session.SavesTold.of (Session.Machine.savesDatedAtAsk Session.impl) := by
  intro h
  have told := (h.2 (.boot (Vt.Vt.init 1 1) [] []) [] _ rfl).2 (.tick ckptIntervalMs)
  exact absurd (congrArg Saves.landed told) (by decide +kernel)

theorem saves_told_rejects_boot_saved :
    ¬Session.SavesTold.of (Session.Machine.savesAtBoot Session.impl) :=
  fun h => absurd (h.1 (Vt.Vt.init 1 1) [] []) (by decide +kernel)

theorem saves_shown : Session.SavesShown.of Session.impl := saves_shown_holds

theorem saves_shown_rejects_unshown :
    ¬Session.SavesShown.of (Session.Machine.savesUnshown Session.impl) := by
  intro h
  have k := h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] _ rfl (.msg 1 (.attach .writable 1 1)) 1
  exact absurd k (by decide +kernel)

theorem saves_shown_rejects_unshown_at_attach :
    ¬Session.SavesShown.of (Session.Machine.savesUnshownAtAttach Session.impl) := by
  intro h
  have k := h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] _ rfl (.msg 1 (.attach .writable 1 1)) 1
  exact absurd k (by decide +kernel)

theorem saves_shown_rejects_each_tick :
    ¬Session.SavesShown.of (Session.Machine.savesShownEachTick Session.impl) := by
  intro h
  have k :=
    h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 1 1)] _ rfl (.tick 0) 1
  exact absurd k (by decide +kernel)

theorem saves_shown_rejects_to_all :
    ¬Session.SavesShown.of (Session.Machine.savesShownToAll Session.impl) := by
  intro h
  have k := h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] _ rfl .checkpointFailed 1
  exact absurd k (by decide +kernel)

theorem saves_shown_rejects_stale :
    ¬Session.SavesShown.of (Session.Machine.savesShownStale Session.impl) := by
  intro h
  have k :=
    h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 1 1)] _ rfl
      .checkpointFailed 1
  exact absurd k (by decide +kernel)

theorem saves_shown_rejects_after_end :
    ¬Session.SavesShown.of (Session.Machine.savesShownAfterEnd Session.impl) := by
  intro h
  have k :=
    h (.boot (Vt.Vt.init 1 1) [] []) [.connected 1, .msg 1 (.attach .writable 1 1), .signal 15] _
      rfl .checkpointFailed 1
  exact absurd k (by decide +kernel)

theorem late_disk_told : Session.Disk.Told Session.process := Session.Disk.told_holds

theorem late_disk_told_rejects_silent :
    ¬Session.Disk.Told (Process.proceedsSilently Session.process) := by
  intro h
  have told := (h .tell [.final] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).1
  exact absurd told (by decide +kernel)

theorem late_disk_told_rejects_waiting :
    ¬Session.Disk.Told (Process.waitsOnDisk Session.process) := by
  intro h
  have told := (h .tell [.final] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).1
  exact absurd told (by decide +kernel)

theorem late_disk_told_rejects_failure_ignored :
    ¬Session.Disk.Told (Process.ignoresFailures Session.process) := by
  intro h
  have told := (h .begin [.checkpoint] 0 [.fails .checkpoint] fun k => by
    cases k <;> decide +kernel).1
  exact absurd told (by decide +kernel)

theorem late_disk_told_rejects_given_up :
    ¬Session.Disk.Told (Process.givesUpName Session.process) := by
  intro h
  have released := (h .release [.record] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).2.2.1
  exact absurd released (by decide +kernel)

theorem late_disk_told_rejects_kept :
    ¬Session.Disk.Told (Process.keepsLateWrites Session.process) := by
  intro h
  have undone := (h .replace [.handoff] 0 [.tick Session.Disk.waitMs, .lands .handoff] fun k => by
    cases k <;> decide +kernel).2.1 .handoff
  exact absurd undone (by decide +kernel)

theorem late_disk_told_rejects_early :
    ¬Session.Disk.Told (Process.undoesEarly Session.process) := by
  intro h
  have undone := (h .begin [.checkpoint] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).2.1 .checkpoint
  exact absurd undone (by decide +kernel)

theorem late_disk_told_rejects_unbarred :
    ¬Session.Disk.Told (Process.barsNothing Session.process) := by
  intro h
  have barred := (h .tell [.final] 0 [.tick Session.Disk.waitMs] fun k => by
    cases k <;> decide +kernel).2.2.2.2
  exact absurd barred (by decide +kernel)

theorem late_writes_undone : Session.Disk.Undone Session.process := Session.Disk.undone_holds

theorem late_writes_undone_rejects_kept :
    ¬Session.Disk.Undone (Process.keepsLateWrites Session.process) := by
  intro h
  have kept :=
    h .replace [.handoff] 0 [.tick Session.Disk.waitMs, .lands .handoff] (fun _ => none)
      (fun _ => some [1]) (by decide +kernel) (fun k => by cases k <;> decide +kernel) .handoff
      (by decide +kernel)
  exact absurd kept (by decide +kernel)

theorem late_writes_undone_rejects_always :
    ¬Session.Disk.Undone (Process.undoesAlways Session.process) := by
  intro h
  have undone :=
    h .tell [.final] 0 [.lands .final] (fun _ => none) (fun _ => some [1]) (by decide +kernel)
      (fun k => by cases k <;> decide +kernel) .final (by decide +kernel)
  exact absurd undone (by decide +kernel)

theorem flushes_follow : Session.Disk.FlushesFollow Session.process := rfl

theorem flushes_follow_rejects_tell :
    ¬Session.Disk.FlushesFollow (Process.flushesToTell Session.process) := by
  intro h
  exact absurd (congrFun (congrFun h .tell) .final) (by decide)

theorem flushes_follow_rejects_begin :
    ¬Session.Disk.FlushesFollow (Process.flushesToBegin Session.process) := by
  intro h
  exact absurd (congrFun (congrFun h .begin) .record) (by decide)

theorem flushes_follow_rejects_unflushed :
    ¬Session.Disk.FlushesFollow (Process.releasesUnflushed Session.process) := by
  intro h
  exact absurd (congrFun (congrFun h .release) .final) (by decide)

theorem failures_survived : Session.Failures.Survived Session.process :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem failures_survived_rejects_spins :
    ¬Session.Failures.Survived (Process.spinsOnFailure Session.process) := by
  intro h
  exact absurd h.1 (by decide)

theorem failures_survived_rejects_gives_up :
    ¬Session.Failures.Survived (Process.givesUpOnFailure Session.process) := by
  intro h
  exact absurd h.2.2.2 (by decide)

theorem failures_survived_rejects_floods_log :
    ¬Session.Failures.Survived (Process.floodsLog Session.process) := by
  intro h
  exact absurd h.2.2.1 (by decide)

theorem loop_off_disk : Session.Loop.OffDisk Session.process := Session.Loop.off_disk_holds

/-- A process whose loop makes the call `c` itself has no writer for it. -/
private theorem loop_off_disk_rejects_on_loop (c : Session.Loop.Call) :
    ¬Session.Loop.OffDisk (Process.callsOnLoop c Session.process) := by
  intro h
  obtain ⟨w, _, e⟩ := h.1 c
  simp [Process.callsOnLoop] at e

theorem loop_off_disk_rejects_saves :
    ¬Session.Loop.OffDisk (Process.savesOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop (.write .checkpoint)

theorem loop_off_disk_rejects_records :
    ¬Session.Loop.OffDisk (Process.recordsOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop (.write .record)

theorem loop_off_disk_rejects_finals :
    ¬Session.Loop.OffDisk (Process.finalsOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop (.write .final)

theorem loop_off_disk_rejects_handoffs :
    ¬Session.Loop.OffDisk (Process.handsOffOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop (.write .handoff)

theorem loop_off_disk_rejects_logs :
    ¬Session.Loop.OffDisk (Process.logsOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop (.write .log)

theorem loop_off_disk_rejects_refreshes :
    ¬Session.Loop.OffDisk (Process.refreshesOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop .refresh

theorem loop_off_disk_rejects_names :
    ¬Session.Loop.OffDisk (Process.namesOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop .name

theorem loop_off_disk_rejects_looks :
    ¬Session.Loop.OffDisk (Process.looksOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop .look

theorem loop_off_disk_rejects_probes :
    ¬Session.Loop.OffDisk (Process.probesOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop .probe

theorem loop_off_disk_rejects_places :
    ¬Session.Loop.OffDisk (Process.placesOnLoop Session.process) :=
  loop_off_disk_rejects_on_loop .place

theorem loop_off_disk_rejects_no_writers :
    ¬Session.Loop.OffDisk (Process.startsNoWriters Session.process) := by
  intro h
  obtain ⟨w, mem, _⟩ := h.1 .refresh
  simp [Process.startsNoWriters] at mem

theorem loop_off_disk_rejects_looks_behind_saves :
    ¬Session.Loop.OffDisk (Process.looksBehindSaves Session.process) := by
  intro h
  exact h.2.1 .look (.write .checkpoint) (by decide) rfl

theorem loop_off_disk_rejects_looks_behind_log :
    ¬Session.Loop.OffDisk (Process.looksBehindLog Session.process) := by
  intro h
  exact h.2.1 .look (.write .log) (by decide) rfl

theorem loop_off_disk_rejects_places_behind_saves :
    ¬Session.Loop.OffDisk (Process.placesBehindSaves Session.process) := by
  intro h
  exact h.2.1 .place (.write .checkpoint) (by decide) rfl

theorem loop_off_disk_rejects_waits_on_log :
    ¬Session.Loop.OffDisk (Process.waitsOnLog Session.process) := by
  intro h
  exact absurd (h.2.2.1 (.write .log)) (by decide +kernel)

theorem loop_off_disk_rejects_looks_long :
    ¬Session.Loop.OffDisk (Process.looksLong Session.process) := by
  intro h
  exact absurd (h.2.2.1 .look) (by decide +kernel)

theorem loop_off_disk_rejects_restarts_at_once :
    ¬Session.Loop.OffDisk (Process.restartsAtOnce Session.process) := by
  intro h
  exact absurd (congrFun h.2.2.2 none) (by decide +kernel)

theorem loop_off_disk_rejects_restarts_uncapped :
    ¬Session.Loop.OffDisk (Process.restartsUncapped Session.process) := by
  intro h
  exact absurd (congrFun h.2.2.2 (some Session.Failures.napCapMs)) (by decide +kernel)

theorem placement_apart : Session.Loop.PlacementApart Session.process := fun _ => rfl

theorem placement_apart_rejects_as_saves :
    ¬Session.Loop.PlacementApart (Process.placesAsSaves Session.process) := by
  intro h
  exact absurd (h .tell) (by decide)

theorem placement_apart_rejects_saves_placed :
    ¬Session.Loop.PlacementApart (Process.savesAsPlacements Session.process) := by
  intro h
  exact absurd (h .release) (by decide)

/-- A corollary of `placement_apart` and `loop_off_disk`: an ending is told behind no flush. No
call that may wait on the device its saves flush to goes to the thread of the placement that
telling an ending waits for. -/
theorem told_behind_no_flush (c : Session.Loop.Call) (onDisk : c.writer = .disk) :
    Session.process.callOn c ≠ Session.process.callOn (Session.process.finalCall .tell) := by
  have placed : Session.process.finalCall .tell = .place := placement_apart .tell
  rw [placed]
  exact loop_off_disk.2.1 c .place (by rw [onDisk]; decide)

theorem log_lines_told : Session.Loop.LinesTold Session.process := Session.Loop.lines_told_holds

theorem log_lines_told_rejects_hoarding :
    ¬Session.Loop.LinesTold (Process.hoardsLines Session.process) := by
  intro h
  exact absurd (h.2.1 (L := Unit) (fun _ => Session.Loop.logCap + 1) [.offer ()]).1
    (by decide +kernel)

theorem log_lines_told_rejects_silent :
    ¬Session.Loop.LinesTold (Process.dropsSilently Session.process) := by
  intro h
  exact absurd (h.2.1 (L := Unit) (fun _ => Session.Loop.logCap + 1) [.offer ()]).2.2
    (by decide +kernel)

theorem log_lines_told_rejects_miscount :
    ¬Session.Loop.LinesTold (Process.miscountsDrops Session.process) := by
  intro h
  exact absurd (h.2.1 (L := Unit) (fun _ => Session.Loop.logCap + 1) [.offer ()]).2.2
    (by decide +kernel)

theorem log_lines_told_rejects_room :
    ¬Session.Loop.LinesTold (Process.dropsWithRoom Session.process) := by
  intro h
  exact absurd (h.2.1 (L := Unit) (fun _ => Session.Loop.logCap) [.offer ()]).2.2
    (by decide +kernel)

theorem log_lines_told_rejects_eviction :
    ¬Session.Loop.LinesTold (Process.evictsQueued Session.process) := by
  intro h
  exact absurd (h.2.1 (L := Unit) (fun _ => Session.Loop.logCap) [.offer (), .offer ()]).2.2
    (by decide +kernel)

theorem log_lines_told_rejects_zero_note :
    ¬Session.Loop.LinesTold (Process.notesNone Session.process) := by
  intro h
  exact absurd (h.2.1 (L := Unit) (fun _ => 1) [.offer (), .take]).2.1 (by decide +kernel)

theorem log_lines_told_rejects_exec :
    ¬Session.Loop.LinesTold (Process.execsBeforeLog Session.process) := by
  intro h
  exact absurd (congrFun (congrFun h.2.2.1 .replace) .log) (by decide)

theorem log_lines_told_rejects_release :
    ¬Session.Loop.LinesTold (Process.releasesAfterLog Session.process) := by
  intro h
  exact absurd (congrFun (congrFun h.2.2.1 .release) .log) (by decide)

theorem log_lines_told_rejects_exit :
    ¬Session.Loop.LinesTold (Process.exitsUndrained Session.process) := by
  intro h
  exact absurd h.2.2.2 (by decide)

theorem log_lines_told_rejects_before_final :
    ¬Session.Loop.LinesTold (Process.releasesBeforeFinal Session.process) := by
  intro h
  exact absurd (congrFun (congrFun h.2.2.1 .release) .final) (by decide)

/-- A corollary of `log_lines_told`, which states the writes each fence waits for: a fence waits
for each save it flushes (`Disk.flushes`), so that the name and the image are given up only once
the device holds each save flushed for them, the flushed saves that follow what an ending and a
start told among them (`flushes_follow`). -/
theorem flushed_awaited (f : Session.Disk.Fence) (k : Session.Disk.Kind)
    (flushed : Session.Disk.flushes f k = true) : Session.process.fenceWaits f k = true := by
  rw [log_lines_told.2.2.1]
  revert flushed
  cases f <;> cases k <;> decide

end Linger
