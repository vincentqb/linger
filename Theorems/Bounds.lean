module

public import Linger.App.CoreCode.Client
public import Linger.App.CoreSpec
public import Os.WorldSpec
public import Linger.Session.WorldSpec
public import Linger.App.CoreSpec.Wrong
public import Linger.Import.CoreCode.Resurrect
public import Linger.Import.CoreSpec.Wrong
public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Names
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec.Wrong
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreCode.Machine
public import Linger.App.CoreSpec.Session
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
import all Linger.Session.Proofs.Bounds
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Process
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Ending
import all Linger.Session.Proofs.Lines
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Asked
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

/-! # Part 7 of `Challenge.lean`, bounds: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem bounded : App.Bounded.of Session.impl Session.process App.client Import.impl :=
  ⟨Session.bounds_holds Handoff.load fun _ _ _ loaded => (Handoff.load_valid loaded).1,
    Offloop.coalesces_holds, fun _ _ => Offloop.ask_askOf, by
    rw [App.client_phases, App.client_capture]; exact App.Capture.locks_to_read_holds,
    Session.pollTimeout_timeoutOf, Import.Resurrect.captureBytes_bounded, rfl, rfl, rfl,
    fun _ _ _ step => (Start.handedStep_holds step).2, Start.polls_capped, rfl, rfl, rfl, fun _ =>
    rfl⟩

private theorem bounded_rejects_crowded_parts :
    ¬App.Bounded State.boot Handoff.load Session.step
        (fun (_ : State) => List.replicate (maxClients + 1) ({ id := 0 } : Peer)) State.fieldList
        State.nextTick Session.process App.client Import.impl := by
  intro h
  have crowded := (h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
  simp only [List.length_replicate] at crowded
  omega

theorem bounded_rejects_crowded :
    ¬App.Bounded.of (Session.Machine.crowded Session.impl) Session.process App.client Import.impl :=
  bounded_rejects_crowded_parts

private theorem bounded_rejects_overfull_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers
        (fun st =>
          if st.terminal.colCount = 80 then [] else List.replicate (maxFields + 1) ("", ""))
        State.nextTick Session.process App.client Import.impl := by
  intro h
  obtain ⟨-, -, narrow, -, -, -⟩ := Session.boot_observed (Vt.Vt.init 1 1) [] []
  have overfull :=
    (h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.1
  simp only [narrow] at overfull
  exact absurd overfull (by decide +kernel)

theorem bounded_rejects_overfull :
    ¬App.Bounded.of (Session.Machine.overfull Vt.Vt.colCount Session.impl) Session.process App.client Import.impl :=
  bounded_rejects_overfull_parts

private theorem bounded_rejects_oversize_parts :
    ¬App.Bounded State.boot Handoff.load
        (fun (s : State) (_ : Event) =>
          (s,
            ([.send 0 (.output (List.replicate (Wire.maxPayload + 1) 0))] :
              List (Effect Replay.Plan))))
        State.peers State.fieldList State.nextTick Session.process App.client
        Import.impl := by
  intro h
  have oversize :=
    (h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.1 (.tick 0)
      _ (List.mem_singleton_self _)
  simp only [Effect.Fits, Wire.Msg.Fits, List.length_replicate] at oversize
  omega

theorem bounded_rejects_oversize :
    ¬App.Bounded.of (Session.Machine.oversends Session.impl) Session.process App.client Import.impl :=
  bounded_rejects_oversize_parts

private theorem bounded_rejects_late_parts :
    ¬App.Bounded State.boot Handoff.load (Session.repliesLate Session.step) State.peers
        State.fieldList State.nextTick Session.process App.client Import.impl := by
  intro h
  have reached :
      reach State.boot Handoff.load (Session.repliesLate Session.step)
          (.boot (Vt.Vt.init 1 1) [] []) [.connected 0] =
        some (trace Session.step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 0]).1 := by
    rw [reach_boot, trace_states Session.step (Session.repliesLate Session.step) fun _ _ => rfl]
  exact
    Session.not_oneReply_of_last_rendered (by decide +kernel)
      ((h.1 _ _ _ reached).2.2.2.1 0 .screen).1

theorem bounded_rejects_late :
    ¬App.Bounded.of (Session.Machine.repliesLate Session.impl) Session.process App.client
        Import.impl :=
  bounded_rejects_late_parts

private theorem bounded_rejects_twice_parts :
    ¬App.Bounded State.boot Handoff.load
        (fun (s : State) (_ : Event) =>
          (s, ([.resizePty 1 1, .resizePty 1 1] : List (Effect Replay.Plan))))
        State.peers State.fieldList State.nextTick Session.process App.client
        Import.impl := by
  intro h
  have twice :=
    ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.1 1
        .info).2
  exact absurd twice (by decide)

theorem bounded_rejects_twice :
    ¬App.Bounded.of (Session.Machine.resizesTwice Session.impl) Session.process App.client Import.impl :=
  bounded_rejects_twice_parts

private theorem bounded_rejects_poll_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        (fun (_ : State) => (some 0 : Option Nat)) Session.process App.client Import.impl := by
  intro h
  exact
    absurd
      ((h.1 (.boot (Vt.Vt.init 1 1) [] []) [] (State.boot (Vt.Vt.init 1 1) [] []) rfl).2.2.2.2 0 0
        rfl)
      (by simp)

theorem bounded_rejects_poll :
    ¬App.Bounded.of (Session.Machine.polls Session.impl) Session.process App.client Import.impl :=
  bounded_rejects_poll_parts

private theorem bounded_rejects_polling_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.polling Session.process) App.client Import.impl := by
  intro h
  exact absurd (h.2.2.2.2.1 0 []) (by decide)

theorem bounded_rejects_polling :
    ¬App.Bounded.of Session.impl (Process.polling Session.process) App.client Import.impl :=
  bounded_rejects_polling_parts

private theorem bounded_rejects_skipping_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.skipsBusy Session.process) App.client Import.impl := by
  intro h
  have last := (h.2.1 (W := Bool) [.ask false] true 0).1
  revert last
  decide

theorem bounded_rejects_skipping :
    ¬App.Bounded.of Session.impl (Process.skipsBusy Session.process) App.client Import.impl :=
  bounded_rejects_skipping_parts

private theorem bounded_rejects_eager_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.eager Session.process) App.client Import.impl := by
  intro h
  have twice := (h.2.1 (W := Unit) [] () 0).2 [.ask (), .ask ()]
  simp [Process.eager, Offloop.cycle, Offloop.eager, Offloop.Op.isDone] at twice

theorem bounded_rejects_eager :
    ¬App.Bounded.of Session.impl (Process.eager Session.process) App.client Import.impl :=
  bounded_rejects_eager_parts

private theorem bounded_rejects_waiting_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.waitsAlways Session.process) App.client Import.impl := by
  intro h
  have waited := congrArg Prod.snd (h.2.2.1 Unit Unit {} ())
  simp [Process.waitsAlways, Offloop.waitsAlways, Offloop.askOf] at waited

theorem bounded_rejects_waiting :
    ¬App.Bounded.of Session.impl (Process.waitsAlways Session.process) App.client Import.impl :=
  bounded_rejects_waiting_parts

private theorem bounded_rejects_held_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.heldThrough App.client) Import.impl := by
  intro h
  exact absurd (h.2.2.2.1.1 [.write]) (by decide)

theorem bounded_rejects_held :
    ¬App.Bounded.of Session.impl Session.process (App.Client.heldThrough App.client) Import.impl :=
  bounded_rejects_held_parts

private theorem bounded_rejects_unwritten_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.writesNothing App.client) Import.impl := by
  intro h
  exact absurd h.2.2.2.1.2.1 (by decide)

theorem bounded_rejects_unwritten :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesNothing App.client)
        Import.impl :=
  bounded_rejects_unwritten_parts

private theorem bounded_rejects_unlocked_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.readsUnlocked App.client) Import.impl := by
  intro h
  exact absurd h.2.2.2.1.2.2.1 (by decide)

theorem bounded_rejects_unlocked :
    ¬App.Bounded.of Session.impl Session.process (App.Client.readsUnlocked App.client)
        Import.impl :=
  bounded_rejects_unlocked_parts

private theorem bounded_rejects_inside_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.writesInside App.client) Import.impl := by
  intro h
  exact absurd (h.2.2.2.1.2.2.2 .write (by decide)) (by decide)

theorem bounded_rejects_inside :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesInside App.client) Import.impl :=
  bounded_rejects_inside_parts

private theorem bounded_rejects_unbounded_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process App.client (Import.Importer.uncapped Import.impl) := by
  intro h
  exact absurd (h.2.2.2.2.2.1 "") (by simp [Import.Importer.uncapped])

theorem bounded_rejects_unbounded :
    ¬App.Bounded.of Session.impl Session.process App.client (Import.Importer.uncapped Import.impl) :=
  bounded_rejects_unbounded_parts

private theorem bounded_rejects_keeps_nothing_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process App.client (Import.Importer.keepsNothing Import.impl) := by
  intro h
  exact absurd h.2.2.2.2.2.2.1 (by decide)

theorem bounded_rejects_keeps_nothing :
    ¬App.Bounded.of Session.impl Session.process App.client
        (Import.Importer.keepsNothing Import.impl) :=
  bounded_rejects_keeps_nothing_parts

private theorem bounded_rejects_reads_no_handed_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.readsNoHanded Session.process) App.client Import.impl := by
  intro h
  exact absurd h.2.2.2.2.2.2.2.1 (by decide)

theorem bounded_rejects_reads_no_handed :
    ¬App.Bounded.of Session.impl (Process.readsNoHanded Session.process) App.client Import.impl :=
  bounded_rejects_reads_no_handed_parts

private theorem bounded_rejects_holds_no_answer_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.holdsNoAnswer Session.process) App.client Import.impl := by
  intro h
  exact absurd h.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

theorem bounded_rejects_holds_no_answer :
    ¬App.Bounded.of Session.impl (Process.holdsNoAnswer Session.process) App.client Import.impl :=
  bounded_rejects_holds_no_answer_parts

private theorem bounded_rejects_reads_no_answer_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.readsNoAnswer Session.process) App.client Import.impl := by
  intro h
  have first := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.1 ByteArray.empty
  exact absurd first (by decide)

theorem bounded_rejects_reads_no_answer :
    ¬App.Bounded.of Session.impl (Process.readsNoAnswer Session.process) App.client Import.impl :=
  bounded_rejects_reads_no_answer_parts

private theorem bounded_rejects_drops_answer_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.dropsAnswer Session.process) App.client Import.impl := by
  intro h
  have kept := congrArg (Option.map ByteArray.size)
    (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ByteArray.empty) ⟨#[54]⟩)
  simp [Process.dropsAnswer, Upgrade.gather, Upgrade.answerCap, ByteArray.size] at kept

theorem bounded_rejects_drops_answer :
    ¬App.Bounded.of Session.impl (Process.dropsAnswer Session.process) App.client Import.impl :=
  bounded_rejects_drops_answer_parts

private theorem bounded_rejects_gathers_all_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.gathersAll Session.process) App.client Import.impl := by
  intro h
  have held :=
    congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨Array.replicate 4096 0⟩) ⟨#[0]⟩
  simp [Process.gathersAll, Upgrade.gather, Upgrade.answerCap, ByteArray.size] at held

theorem bounded_rejects_gathers_all :
    ¬App.Bounded.of Session.impl (Process.gathersAll Session.process) App.client Import.impl :=
  bounded_rejects_gathers_all_parts

private theorem bounded_rejects_waits_on_handed_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.waitsOnHanded Session.process) App.client Import.impl := by
  intro h
  have polls := h.2.2.2.2.2.2.2.2.2.2.1 (List.replicate (Start.handedCap + 2) none)
  rw [Start.polls_waiting _ (fun _ => rfl)] at polls
  change Start.handedCap + 2 ≤ Start.handedCap + 1 at polls
  omega

theorem bounded_rejects_waits_on_handed :
    ¬App.Bounded.of Session.impl (Process.waitsOnHanded Session.process) App.client
        Import.impl :=
  bounded_rejects_waits_on_handed_parts

private theorem bounded_rejects_takes_all_handed_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.takesAllHanded Session.process) App.client Import.impl := by
  intro h
  let chunk : ByteArray := ⟨Array.replicate (Start.handedCap + 1) 0⟩
  have long : chunk.size = Start.handedCap + 1 := Array.size_replicate
  have step :
      (Process.takesAllHanded Session.process).handedStep ByteArray.empty (some chunk) =
        .holds (ByteArray.empty ++ chunk) := by
    simp only [Process.takesAllHanded, Option.map_some, Option.getD_some, long,
      Nat.add_one_ne_zero, ↓reduceIte]
  have held := h.2.2.2.2.2.2.2.2.2.1 _ _ _ step
  simp only [Process.takesAllHanded, process_handedCap, ByteArray.size_append, long] at held
  omega

theorem bounded_rejects_takes_all_handed :
    ¬App.Bounded.of Session.impl (Process.takesAllHanded Session.process) App.client
        Import.impl :=
  bounded_rejects_takes_all_handed_parts

private theorem bounded_rejects_reads_ahead_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.readsAhead Session.process) App.client Import.impl := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Attach.holdCap) (by decide)

theorem bounded_rejects_reads_ahead :
    ¬App.Bounded.of Session.impl (Process.readsAhead Session.process) App.client Import.impl :=
  bounded_rejects_reads_ahead_parts

theorem handed_fits (starts : List (List UInt8) → List (List UInt8) → Bool)
    (within : Os.Exec.Within Os.Exec.argCap starts) : App.HandedFits starts Session.process :=
  ⟨Start.handEnvironment_size, fun argv entries ok =>
    Start.handEnvironment_fits argv entries (within argv entries ok)⟩

theorem handed_fits_rejects_reads_no_handed :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.readsNoHanded Session.process) := by
  intro h
  have fits :=
    (h (fun argv entries => argv.isEmpty && entries.isEmpty) (by
        intro argv entries ok
        cases argv <;> cases entries <;> simp at ok ⊢)).2 [] [] rfl
  change (Start.handEnvironment []).size ≤ 0 at fits
  rw [Start.handEnvironment_size] at fits
  omega

theorem handed_fits_rejects_caps_at_args :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.capsAtArgs Session.process) := by
  intro h
  have fits :=
    (h (fun argv entries => decide (((argv ++ entries).map (·.length + 1)).sum ≤ Os.Exec.argCap))
        (fun _ _ ok => of_decide_eq_true ok)).2 [] [List.replicate (Os.Exec.argCap - 1) 65]
      (by
        rw [decide_eq_true_eq, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_replicate]
        have : 0 < Os.Exec.argCap := by decide
        omega)
  simp only [Process.capsAtArgs, process_handEnvironment] at fits
  rw [Start.handEnvironment_size, Start.header_size, List.length_singleton, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate] at fits
  have : 0 < Os.Exec.argCap := by decide
  omega

theorem handed_fits_rejects_hands_nothing :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.handsNothing Session.process) := by
  intro h
  have size := (h (fun _ _ => false) (fun _ _ ok => absurd ok Bool.false_ne_true)).1 []
  change 0 = _ at size
  omega

theorem patient :
    App.Patient Session.process Session.names App.client Import.impl Display.listing := by
  refine
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => ?_, ?_,
          fun _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [process_claimWaitMs, process_probeMs, process_handedWaitMs, process_replyMs,
      names_lockWaitMs, App.client_summaryMs, App.client_startWaitMs, App.client_socketWaitCapMs,
      App.client_takenWaitMs, App.client_upgradeWaitMs, App.client_heldNameMs, Import.impl_exportMs,
      Import.impl_commandMs, process_drainTimeoutMs, process_connectWaitMs, process_dial,
      process_ending, names_onLock, Claim.move_eq_moveOf, listing_held]
  all_goals first | decide | rfl

theorem patient_rejects_brief_claim :
    ¬App.Patient (Process.claimsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_probe :
    ¬App.Patient (Process.probesBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_handed :
    ¬App.Patient (Process.briefHanded Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_reply :
    ¬App.Patient (Process.repliesBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_lock :
    ¬App.Patient Session.process (Names.Directory.locksBriefly Session.names) App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_summary :
    ¬App.Patient Session.process Session.names (App.Client.summarizesBriefly App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_start :
    ¬App.Patient Session.process Session.names (App.Client.startsBriefly App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_socket :
    ¬App.Patient Session.process Session.names (App.Client.listensBriefly App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_upgrade :
    ¬App.Patient Session.process Session.names (App.Client.upgradesBriefly App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_look :
    ¬App.Patient Session.process Session.names (App.Client.looksBriefly App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_export :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.exportsBriefly Import.impl) Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_command :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.commandsBriefly Import.impl) Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_drain :
    ¬App.Patient (Process.drainsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_stop :
    ¬App.Patient (Process.stopsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_connect :
    ¬App.Patient (Process.connectsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_waits_out_owner :
    ¬App.Patient Session.process (Names.Directory.waitsOutOwner Session.names) App.client
        Import.impl Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, moves, -⟩ := h
  exact absurd (moves (some .daemon) false) (by
    simp only [Names.Directory.waitsOutOwner, names_onLock, Option.map_some, Claim.move_eq_moveOf]
    decide)

theorem patient_rejects_unheld :
    ¬App.Patient Session.process Session.names App.client Import.impl
        (Display.Listings.unheld Display.listing) := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, held⟩ := h
  exact absurd (held (fun _ => ⟨.none, .unknown⟩) (some [("a", .asked)])
    [[("name", "a"), ("state", "live")]]) (by decide)

theorem patient_rejects_hour_claim :
    ¬App.Patient (Process.claimsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_probe :
    ¬App.Patient (Process.probesForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_handed :
    ¬App.Patient (Process.handedForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_reply :
    ¬App.Patient (Process.repliesForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_lock :
    ¬App.Patient Session.process (Names.Directory.locksForAnHour Session.names) App.client
        Import.impl Display.listing := by
  intro h
  obtain ⟨-, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_summary :
    ¬App.Patient Session.process Session.names (App.Client.summarizesForAnHour App.client)
        Import.impl Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_start :
    ¬App.Patient Session.process Session.names (App.Client.startsForAnHour App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_socket :
    ¬App.Patient Session.process Session.names (App.Client.listensForAnHour App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_taken :
    ¬App.Patient Session.process Session.names (App.Client.waitsOnTakerForAnHour App.client)
        Import.impl Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_upgrade :
    ¬App.Patient Session.process Session.names (App.Client.upgradesForAnHour App.client)
        Import.impl Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_export :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.exportsForAnHour Import.impl) Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_command :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.commandsForAnHour Import.impl) Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_drain :
    ¬App.Patient (Process.drainsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_connect :
    ¬App.Patient (Process.connectsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_dials_forever :
    ¬App.Patient (Process.dialsForever Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dial, -⟩ := h
  exact absurd (dial 0 Os.hangMs .busy) (by decide)

theorem patient_rejects_dials_absent :
    ¬App.Patient (Process.dialsAbsent Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dial, -⟩ := h
  exact absurd (dial 0 0 .busy) (by decide)

theorem disk_waits_bounded : App.DiskWaitsBounded Session.process App.client := by
  refine ⟨process_diskWaitMs, fun f => ?_⟩
  cases f <;> decide

theorem disk_waits_bounded_rejects_hour :
    ¬App.DiskWaitsBounded (Process.waitsForAnHour Session.process) App.client := by
  intro h
  exact absurd h.1 (by decide)

theorem disk_waits_bounded_rejects_brief :
    ¬App.DiskWaitsBounded (Process.waitsBriefly Session.process) App.client := by
  intro h
  exact absurd h.1 (by decide)

theorem disk_waits_bounded_rejects_stop_patience :
    ¬App.DiskWaitsBounded Session.process (App.Client.holdsForTheStop App.client) := by
  intro h
  exact absurd (h.2 .tell) (by decide)

theorem disk_waits_bounded_rejects_brief_look :
    ¬App.DiskWaitsBounded Session.process (App.Client.looksBriefly App.client) := by
  intro h
  exact absurd (h.2 .release) (by decide)

theorem disk_waits_bounded_rejects_brief_upgrade :
    ¬App.DiskWaitsBounded Session.process (App.Client.upgradesBriefly App.client) := by
  intro h
  exact absurd (h.2 .replace) (by decide)

theorem disk_waits_bounded_rejects_brief_start :
    ¬App.DiskWaitsBounded Session.process (App.Client.startsBriefly App.client) := by
  intro h
  exact absurd (h.2 .begin) (by decide)

theorem disk_waits_bounded_rejects_brief_socket :
    ¬App.DiskWaitsBounded Session.process (App.Client.listensBriefly App.client) := by
  intro h
  exact absurd (h.2 .begin) (by decide)

theorem disk_waits_bounded_rejects_brief_taken :
    ¬App.DiskWaitsBounded Session.process (App.Client.waitsOnTakerBriefly App.client) := by
  intro h
  exact absurd (h.2 .begin) (by decide)

theorem disk_waits_bounded_rejects_hour_drain :
    ¬App.DiskWaitsBounded (Process.drainsForAnHour Session.process) App.client := by
  intro h
  exact absurd (h.2 .release) (by decide)

theorem disk_waits_bounded_rejects_hour_probe :
    ¬App.DiskWaitsBounded (Process.probesForAnHour Session.process) App.client := by
  intro h
  exact absurd (h.2 .replace) (by decide)

theorem disk_waits_bounded_rejects_hour_claim :
    ¬App.DiskWaitsBounded (Process.claimsForAnHour Session.process) App.client := by
  intro h
  exact absurd (h.2 .begin) (by decide)

theorem patient_rejects_hour_look :
    ¬App.Patient Session.process Session.names (App.Client.looksForAnHour App.client) Import.impl
        Display.listing := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

private theorem kill_told_within_parts (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) :
    App.KillTold State.boot Handoff.load Session.step State.client? State.peers Session.process
      gone member reaches := by
  refine
    ⟨by decide, fun since now failure dial => ?_, Session.Loop.off_disk_holds.1,
      fun c probe ms upTo => ?_, by decide, fun program alive members => ?_,
      fun o pre id m s quiet reached kills => ?_⟩
  · rw [process_dial] at dial
    rw [process_connectWaitMs]
    cases failure <;> simp [Start.dialOf] at dial
    exact ⟨rfl, by omega⟩
  · rw [Session.Loop.off_disk_holds.2.2.1 c] at upTo
    cases c with
    | write k => simp [Session.Loop.awaitsOf] at upTo
    | place => simp [Session.Loop.awaitsOf] at upTo
    | refresh => simp [Session.Loop.awaitsOf] at upTo
    | name => simp [Session.Loop.awaitsOf] at upTo
    | look =>
      simp only [Session.Loop.awaitsOf, Session.Loop.Await.upTo.injEq] at upTo
      subst upTo
      decide
    | probe => exact absurd rfl probe
  · exact
      Session.ending_clean gone ends member reaches group program alive
        (List.all_eq_true.mp members)
  · have unended := Session.reach_unended (fun _ _ _ h => Handoff.load_unended h) quiet reached
    rw [Session.step_kill_msg s id m unended kills]
    exact
      ⟨by simp [Kill.only], fun outcome =>
        Session.step_ending_effects s (.stopped outcome) unended rfl⟩

theorem kill_told_within (gone : UInt32 → Nat → Nat → Bool) (ends : Signal.Ends gone)
    (member reaches : Nat → Nat → Bool) (group : Os.Signal.Group member reaches) :
    App.KillTold.of Session.impl Session.process gone member reaches :=
  kill_told_within_parts gone ends member reaches group

private theorem kill_told_host {V Plan : Type} {M : Session.Machine V Plan} {P : Session.Process}
    (h :
      ∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches → App.KillTold.of M P gone member reaches) :
    App.KillTold.of M P (fun _ _ _ => true) (fun _ _ => true) (fun _ _ => true) :=
  h _ (fun _ _ _ => rfl) _ _ (fun _ _ _ => rfl)

theorem kill_told_within_rejects_hour_connect :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.connectsForAnHour Session.process) gone member
                reaches := by
  intro h
  exact absurd (kill_told_host h).1 (by decide)

theorem kill_told_within_rejects_hour_reply :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.repliesForAnHour Session.process) gone member
                reaches := by
  intro h
  exact absurd (kill_told_host h).1 (by decide)

theorem kill_told_within_rejects_hour_fence :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.waitsForAnHour Session.process) gone member
                reaches := by
  intro h
  exact absurd (kill_told_host h).1 (by decide)

theorem kill_told_within_rejects_hour_stop :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.stopsForAnHour Session.process) gone member
                reaches := by
  intro h
  exact absurd (kill_told_host h).1 (by decide)

theorem kill_told_within_rejects_dials_forever :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.dialsForever Session.process) gone member
                reaches := by
  intro h
  exact absurd ((kill_told_host h).2.1 0 Os.hangMs .busy rfl).2 (by decide)

theorem kill_told_within_rejects_saves_on_loop :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.savesOnLoop Session.process) gone member
                reaches := by
  intro h
  obtain ⟨w, -, on⟩ := (kill_told_host h).2.2.1 (.write .checkpoint)
  simp [Process.savesOnLoop, Process.callsOnLoop] at on

theorem kill_told_within_rejects_looks_long :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.looksLong Session.process) gone member
                reaches := by
  intro h
  exact
    absurd ((kill_told_host h).2.2.2.1 .look (by simp) Os.hangMs (by simp [Process.looksLong]))
      (by decide)

theorem kill_told_within_rejects_hour_nap :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.napsForAnHour Session.process) gone member
                reaches := by
  intro h
  exact absurd (kill_told_host h).2.2.2.2.1 (by decide)

theorem kill_told_within_rejects_pid :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of Session.impl (Process.pidOnly Session.process) gone member
                reaches := by
  intro h
  exact absurd ((kill_told_host h).2.2.2.2.2.1 0 [1] rfl) (by decide)

theorem kill_told_within_rejects_exits :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of (Session.Machine.killExits Session.impl) Session.process gone member
                reaches := by
  intro h
  exact
    absurd
      ((kill_told_host h).2.2.2.2.2.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] 1 .kill
          (Session.trace (Session.killExits Session.step) (State.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1]).1
          rfl rfl (by decide +kernel)).1
      (by decide +kernel)

theorem kill_told_within_rejects_untold :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of (Session.Machine.without Effect.tells Session.impl) Session.process
                gone member reaches := by
  intro h
  have kills :
      (Event.msg 1 .kill).kills
          (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1, .msg 1 (.attach .writable 80 24)]).1.client? =
        true := by
    simp [Event.kills, Session.attached_client_witness, Kill.reached]
  have told :=
    ((kill_told_host h).2.2.2.2.2.2 (.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 80 24)] 1 .kill
          (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1, .msg 1 (.attach .writable 80 24)]).1
          rfl
          (congrArg some
            (Session.trace_states Session.step (Session.without Effect.tells Session.step)
              (fun _ _ => rfl) _ _))
          kills).2
      .unknown
  have attached := Session.attached_peer_witness
  generalize
    (Session.trace Session.step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)]).1 =
      s at told attached kills
  change
    (Session.without Effect.tells Session.step
          (Session.without Effect.tells Session.step s (.msg 1 .kill)).1 (.stopped .unknown)).2 =
      Ending.effects (.stopped .unknown)
        (Session.without Effect.tells Session.step s (.msg 1 .kill)).1.peers
        ((Session.without Effect.tells Session.step
              (Session.without Effect.tells Session.step s (.msg 1 .kill)).1
              (.stopped .unknown)).2.filter
          Effect.isOutput) at told
  rw [show (Session.without Effect.tells Session.step s (.msg 1 .kill)).1 = s from
      Session.step_kill_state s 1 .kill kills] at told
  have mem :
      Effect.send 1 (.ended .unknown) ∈
        (Session.without Effect.tells Session.step s (.stopped .unknown)).2 := by
    rw [told, Session.Ending.effects_of _ _ _ rfl]
    exact
      List.mem_append_left _ <|
        List.mem_append_left _ <|
          List.mem_append_right _ <|
            List.mem_flatMap.mpr
              ⟨_, List.mem_filter.mpr ⟨attached, rfl⟩,
                List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩
  simp [Session.without, Effect.tells] at mem

theorem kill_told_within_rejects_recorded_early :
    ¬∀ (gone : UInt32 → Nat → Nat → Bool),
        Signal.Ends gone →
          ∀ (member reaches : Nat → Nat → Bool),
            Os.Signal.Group member reaches →
              App.KillTold.of (Session.Machine.recordsAlways Session.impl) Session.process gone
                member reaches := by
  intro h
  exact
    absurd
      ((kill_told_host h).2.2.2.2.2.2 (.boot (Vt.Vt.init 1 1) [] []) [.connected 1] 1 .kill
          (Session.trace (Session.recordsAlways Session.step) (State.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1]).1
          rfl rfl (by decide +kernel)).1
      (by decide +kernel)

end Linger
