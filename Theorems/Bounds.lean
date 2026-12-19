module

public import Linger.App.CoreCode.Client
public import Linger.App.CoreSpec
public import Os.WorldSpec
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
    fun _ _ _ step => (Start.handedStep_holds step).2, Start.polls_capped, rfl, rfl, rfl⟩

private theorem bounded_rejects_crowded_parts :
    ¬App.Bounded State.boot Handoff.load Session.step
        (fun (_ : State) => List.replicate (maxClients + 1) ({ id := 0 } : Peer)) State.fieldList
        State.nextTick Session.process App.client Import.impl := by
  intro h
  -- a roster that holds one connection more than the cap, from the boot on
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
  -- a record that holds one field more than the cap, unless the screen is 80 columns wide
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
  -- a frame one byte longer than a frame's payload, at every event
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
  -- a capture's `done` goes out ahead of the frames it ends, so that its last effect is a frame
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
  -- two resizes of the pty for one message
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
  -- a session that asks for a tick at every state, however many it was given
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
  -- a poll that wakes every 100 ms though the daemon holds no deadline
  exact absurd (h.2.2.2.2.1 0 []) (by decide)

theorem bounded_rejects_polling :
    ¬App.Bounded.of Session.impl (Process.polling Session.process) App.client Import.impl :=
  bounded_rejects_polling_parts

private theorem bounded_rejects_skipping_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.skipsBusy Session.process) App.client Import.impl := by
  intro h
  -- a write asked for while another runs is dropped: the first starts last, and none waits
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
  -- two writes asked for at once both start, neither waiting for the other
  have twice := (h.2.1 (W := Unit) [] () 0).2 [.ask (), .ask ()]
  simp [Process.eager, Offloop.cycle, Offloop.eager, Offloop.Op.isDone] at twice

theorem bounded_rejects_eager :
    ¬App.Bounded.of Session.impl (Process.eager Session.process) App.client Import.impl :=
  bounded_rejects_eager_parts

private theorem bounded_rejects_waiting_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.waitsAlways Session.process) App.client Import.impl := by
  intro h
  -- a write asked for while none runs waits, where it should start at once
  have waited := congrArg Prod.snd (h.2.2.1 Unit Unit {} ())
  simp [Process.waitsAlways, Offloop.waitsAlways, Offloop.askOf] at waited

theorem bounded_rejects_waiting :
    ¬App.Bounded.of Session.impl (Process.waitsAlways Session.process) App.client Import.impl :=
  bounded_rejects_waiting_parts

private theorem bounded_rejects_held_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.heldThrough App.client) Import.impl := by
  intro h
  -- a shell that holds the locks through every step, the write included
  exact absurd (h.2.2.2.1.1 [.write]) (by decide)

theorem bounded_rejects_held :
    ¬App.Bounded.of Session.impl Session.process (App.Client.heldThrough App.client) Import.impl :=
  bounded_rejects_held_parts

private theorem bounded_rejects_unwritten_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.writesNothing App.client) Import.impl := by
  intro h
  -- a capture that loads and renders, and writes nothing
  exact absurd h.2.2.2.1.2.1 (by decide)

theorem bounded_rejects_unwritten :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesNothing App.client)
        Import.impl :=
  bounded_rejects_unwritten_parts

private theorem bounded_rejects_unlocked_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.readsUnlocked App.client) Import.impl := by
  intro h
  -- a capture that loads the checkpoint holding none of the locks
  exact absurd h.2.2.2.1.2.2.1 (by decide)

theorem bounded_rejects_unlocked :
    ¬App.Bounded.of Session.impl Session.process (App.Client.readsUnlocked App.client)
        Import.impl :=
  bounded_rejects_unlocked_parts

private theorem bounded_rejects_inside_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process (App.Client.writesInside App.client) Import.impl := by
  intro h
  -- the write runs holding the locks, and it waits on whoever reads it
  exact absurd (h.2.2.2.1.2.2.2 .write (by decide)) (by decide)

theorem bounded_rejects_inside :
    ¬App.Bounded.of Session.impl Session.process (App.Client.writesInside App.client) Import.impl :=
  bounded_rejects_inside_parts

private theorem bounded_rejects_unbounded_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process App.client (Import.Importer.uncapped Import.impl) := by
  intro h
  -- a capture one byte longer than twice the cap, whatever the pane holds
  exact absurd (h.2.2.2.2.2.1 "") (by simp [Import.Importer.uncapped])

theorem bounded_rejects_unbounded :
    ¬App.Bounded.of Session.impl Session.process App.client (Import.Importer.uncapped Import.impl) :=
  bounded_rejects_unbounded_parts

private theorem bounded_rejects_keeps_nothing_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick Session.process App.client (Import.Importer.keepsNothing Import.impl) := by
  intro h
  -- an import that keeps no byte of any pane's capture
  exact absurd h.2.2.2.2.2.2.1 (by decide)

theorem bounded_rejects_keeps_nothing :
    ¬App.Bounded.of Session.impl Session.process App.client
        (Import.Importer.keepsNothing Import.impl) :=
  bounded_rejects_keeps_nothing_parts

private theorem bounded_rejects_reads_no_handed_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.readsNoHanded Session.process) App.client Import.impl := by
  intro h
  -- a daemon that reads no byte of the environment handed to it
  exact absurd h.2.2.2.2.2.2.2.1 (by decide)

theorem bounded_rejects_reads_no_handed :
    ¬App.Bounded.of Session.impl (Process.readsNoHanded Session.process) App.client Import.impl :=
  bounded_rejects_reads_no_handed_parts

private theorem bounded_rejects_holds_no_answer_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.holdsNoAnswer Session.process) App.client Import.impl := by
  intro h
  -- a daemon that holds no byte of a probe's answer
  exact absurd h.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

theorem bounded_rejects_holds_no_answer :
    ¬App.Bounded.of Session.impl (Process.holdsNoAnswer Session.process) App.client Import.impl :=
  bounded_rejects_holds_no_answer_parts

private theorem bounded_rejects_reads_no_answer_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.readsNoAnswer Session.process) App.client Import.impl := by
  intro h
  -- the first read of a probe's answer, which the wrong daemon asks no byte of
  have first := congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.1 ByteArray.empty
  exact absurd first (by decide)

theorem bounded_rejects_reads_no_answer :
    ¬App.Bounded.of Session.impl (Process.readsNoAnswer Session.process) App.client Import.impl :=
  bounded_rejects_reads_no_answer_parts

private theorem bounded_rejects_drops_answer_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.dropsAnswer Session.process) App.client Import.impl := by
  intro h
  -- a probe's first byte, which the wrong daemon does not keep
  have kept := congrArg (Option.map ByteArray.size)
    (congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2 ByteArray.empty) ⟨#[54]⟩)
  simp [Process.dropsAnswer, Upgrade.gather, Upgrade.answerCap, ByteArray.size] at kept

theorem bounded_rejects_drops_answer :
    ¬App.Bounded.of Session.impl (Process.dropsAnswer Session.process) App.client Import.impl :=
  bounded_rejects_drops_answer_parts

private theorem bounded_rejects_gathers_all_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.gathersAll Session.process) App.client Import.impl := by
  intro h
  -- a byte past a full answer, which the wrong daemon holds
  have held := congrFun (congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨Array.replicate 4096 0⟩) ⟨#[0]⟩
  simp [Process.gathersAll, Upgrade.gather, Upgrade.answerCap, ByteArray.size] at held

theorem bounded_rejects_gathers_all :
    ¬App.Bounded.of Session.impl (Process.gathersAll Session.process) App.client Import.impl :=
  bounded_rejects_gathers_all_parts

private theorem bounded_rejects_waits_on_handed_parts :
    ¬App.Bounded State.boot Handoff.load Session.step State.peers State.fieldList
        State.nextTick (Process.waitsOnHanded Session.process) App.client Import.impl := by
  intro h
  -- a command stopped before it handed a byte, which the wrong daemon waits on past the cap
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
  -- a part a byte longer than the cap, which the wrong daemon holds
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

theorem handed_fits (starts : List (List UInt8) → List (List UInt8) → Bool)
    (within : Os.Exec.Within Os.Exec.argCap starts) : App.HandedFits starts Session.process :=
  ⟨Start.handEnvironment_size, fun argv entries ok =>
    Start.handEnvironment_fits argv entries (within argv entries ok)⟩

theorem handed_fits_rejects_reads_no_handed :
    ¬∀ starts : List (List UInt8) → List (List UInt8) → Bool,
        Os.Exec.Within Os.Exec.argCap starts →
          App.HandedFits starts (Process.readsNoHanded Session.process) := by
  intro h
  -- an exec of no word and no variable, whose handoff, its header and a NUL, the wrong daemon
  -- reads none of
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
  -- a variable as long as an exec takes, whose handoff is longer by its header and a NUL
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
  -- an empty environment, whose handoff is its header and a NUL, of which the wrong command hands
  -- no byte
  have size := (h (fun _ _ => false) (fun _ _ ok => absurd ok Bool.false_ne_true)).1 []
  change 0 = _ at size
  omega

theorem patient :
    App.Patient Session.process Session.names App.client Import.impl Display.listing := by
  refine
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_,
          fun _ _ _ => ?_⟩ <;>
    simp only [process_claimWaitMs, process_probeMs, process_handedWaitMs, process_replyMs,
      names_lockWaitMs, App.client_summaryMs, App.client_startWaitMs, App.client_socketWaitCapMs,
      App.client_takenWaitMs, App.client_upgradeWaitMs, App.client_heldNameMs, Import.impl_exportMs,
      Import.impl_commandMs, process_drainTimeoutMs, process_ending, names_onLock,
      Claim.move_eq_moveOf, listing_held]
  all_goals first | decide | rfl

theorem patient_rejects_brief_claim :
    ¬App.Patient (Process.claimsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a starting daemon that gives up on its name's locks after a second
  obtain ⟨brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_probe :
    ¬App.Patient (Process.probesBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a daemon that refuses an upgrade whose probe took a second
  obtain ⟨-, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_handed :
    ¬App.Patient (Process.briefHanded Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a daemon that refuses a command a loaded host slowed between two parts of its environment
  obtain ⟨-, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_reply :
    ¬App.Patient (Process.repliesBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a command that takes a daemon silent for two seconds as hung
  obtain ⟨-, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_lock :
    ¬App.Patient Session.process (Names.Directory.locksBriefly Session.names) App.client Import.impl
        Display.listing := by
  intro h
  -- a rename that refuses once another has held the names lock a second
  obtain ⟨-, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_summary :
    ¬App.Patient Session.process Session.names (App.Client.summarizesBriefly App.client) Import.impl
        Display.listing := by
  intro h
  -- a summary that counts nothing of a daemon a quarter of a second late
  obtain ⟨-, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_start :
    ¬App.Patient Session.process Session.names (App.Client.startsBriefly App.client) Import.impl
        Display.listing := by
  intro h
  -- a start that waits a second for its daemon's report
  obtain ⟨-, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_socket :
    ¬App.Patient Session.process Session.names (App.Client.listensBriefly App.client) Import.impl
        Display.listing := by
  intro h
  -- a command that waits a second for a spawned daemon's socket
  obtain ⟨-, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_upgrade :
    ¬App.Patient Session.process Session.names (App.Client.upgradesBriefly App.client) Import.impl
        Display.listing := by
  intro h
  -- an upgrade that waits a second for its daemon's answer
  obtain ⟨-, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_look :
    ¬App.Patient Session.process Session.names (App.Client.looksBriefly App.client) Import.impl
        Display.listing := by
  intro h
  -- a command that answers that a name is held once an offline reader has held it a second
  obtain ⟨-, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_export :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.exportsBriefly Import.impl) Display.listing := by
  intro h
  -- an export that refuses a live daemon two seconds late
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_command :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.commandsBriefly Import.impl) Display.listing := by
  intro h
  -- an import that says a command timed out after a second
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_drain :
    ¬App.Patient (Process.drainsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a daemon that cuts a connection off once it has drained it for three seconds
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_brief_stop :
    ¬App.Patient (Process.stopsBriefly Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- an ending that gives the session's processes a second after each signal
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, brief, -⟩ := h
  exact absurd brief (by decide)

theorem patient_rejects_waits_out_owner :
    ¬App.Patient Session.process (Names.Directory.waitsOutOwner Session.names) App.client
        Import.impl Display.listing := by
  intro h
  -- a process that finds a daemon holding a session's lock would wait for it until its deadline,
  -- though the daemon holds it for its life
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, moves, -⟩ := h
  exact absurd (moves (some .daemon) false) (by
    simp only [Names.Directory.waitsOutOwner, names_onLock, Option.map_some, Claim.move_eq_moveOf]
    decide)

theorem patient_rejects_unheld :
    ¬App.Patient Session.process Session.names App.client Import.impl
        (Display.Listings.unheld Display.listing) := by
  intro h
  -- a live row whose daemon gave no answer, which the sample before counted as asking, would
  -- count nothing
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, held⟩ := h
  exact absurd (held (fun _ => ⟨.none, .unknown⟩) (some [("a", .asked)])
    [[("name", "a"), ("state", "live")]]) (by decide)

theorem patient_rejects_hour_claim :
    ¬App.Patient (Process.claimsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a starting daemon that waits an hour for its name's locks
  obtain ⟨hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_probe :
    ¬App.Patient (Process.probesForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a daemon that waits an hour for each probe of an upgrade's binary
  obtain ⟨-, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_handed :
    ¬App.Patient (Process.handedForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a daemon that waits an hour for each part of its environment
  obtain ⟨-, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_reply :
    ¬App.Patient (Process.repliesForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a command that waits an hour in silence for a daemon's reply
  obtain ⟨-, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_lock :
    ¬App.Patient Session.process (Names.Directory.locksForAnHour Session.names) App.client
        Import.impl Display.listing := by
  intro h
  -- a rename that waits an hour for the names lock
  obtain ⟨-, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_summary :
    ¬App.Patient Session.process Session.names (App.Client.summarizesForAnHour App.client)
        Import.impl Display.listing := by
  intro h
  -- a summary that waits an hour for the daemons it asks
  obtain ⟨-, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_start :
    ¬App.Patient Session.process Session.names (App.Client.startsForAnHour App.client) Import.impl
        Display.listing := by
  intro h
  -- a start that waits an hour for its daemon's report
  obtain ⟨-, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_socket :
    ¬App.Patient Session.process Session.names (App.Client.listensForAnHour App.client) Import.impl
        Display.listing := by
  intro h
  -- a command that waits up to an hour for a spawned daemon's socket
  obtain ⟨-, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_taken :
    ¬App.Patient Session.process Session.names (App.Client.waitsOnTakerForAnHour App.client)
        Import.impl Display.listing := by
  intro h
  -- a command that waits an hour more for a daemon that took its request and has not said
  obtain ⟨-, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_upgrade :
    ¬App.Patient Session.process Session.names (App.Client.upgradesForAnHour App.client)
        Import.impl Display.listing := by
  intro h
  -- a command that waits an hour for the answer of the daemon it hands over
  obtain ⟨-, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_export :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.exportsForAnHour Import.impl) Display.listing := by
  intro h
  -- an export that waits an hour for a live daemon
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_command :
    ¬App.Patient Session.process Session.names App.client
        (Import.Importer.commandsForAnHour Import.impl) Display.listing := by
  intro h
  -- an import that lets a command run an hour
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem patient_rejects_hour_drain :
    ¬App.Patient (Process.drainsForAnHour Session.process) Session.names App.client Import.impl
        Display.listing := by
  intro h
  -- a daemon that lets a connection it closes drain for an hour
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

theorem disk_waits_bounded : App.DiskWaitsBounded Session.process App.client := by
  refine ⟨process_diskWaitMs, fun f => ?_⟩
  cases f <;> decide

theorem disk_waits_bounded_rejects_hour :
    ¬App.DiskWaitsBounded (Process.waitsForAnHour Session.process) App.client := by
  intro h
  -- a fence that waits an hour for its writes
  exact absurd h.1 (by decide)

theorem disk_waits_bounded_rejects_brief :
    ¬App.DiskWaitsBounded (Process.waitsBriefly Session.process) App.client := by
  intro h
  -- a fence that gives up on its writes after a second
  exact absurd h.1 (by decide)

theorem disk_waits_bounded_rejects_stop_patience :
    ¬App.DiskWaitsBounded Session.process (App.Client.holdsForTheStop App.client) := by
  intro h
  -- a look at a held name that covers the stop and the drain, not the final screen's fence
  exact absurd (h.2 .tell) (by decide)

theorem disk_waits_bounded_rejects_brief_look :
    ¬App.DiskWaitsBounded Session.process (App.Client.looksBriefly App.client) := by
  intro h
  -- a look at a held name that gives up after a second, before an ending's release
  exact absurd (h.2 .release) (by decide)

theorem disk_waits_bounded_rejects_brief_upgrade :
    ¬App.DiskWaitsBounded Session.process (App.Client.upgradesBriefly App.client) := by
  intro h
  -- a command that hands its daemon over and gives up on its answer after a second
  exact absurd (h.2 .replace) (by decide)

theorem disk_waits_bounded_rejects_brief_start :
    ¬App.DiskWaitsBounded Session.process (App.Client.startsBriefly App.client) := by
  intro h
  -- a start that gives up on its daemon's report after a second, before its first save's fence
  exact absurd (h.2 .begin) (by decide)

theorem disk_waits_bounded_rejects_brief_socket :
    ¬App.DiskWaitsBounded Session.process (App.Client.listensBriefly App.client) := by
  intro h
  -- an attach that gives up on its daemon's socket after a second
  exact absurd (h.2 .begin) (by decide)

theorem disk_waits_bounded_rejects_brief_taken :
    ¬App.DiskWaitsBounded Session.process (App.Client.waitsOnTakerBriefly App.client) := by
  intro h
  -- a command that waits a second more on a daemon that took its request, less than its fence
  exact absurd (h.2 .begin) (by decide)

theorem disk_waits_bounded_rejects_hour_drain :
    ¬App.DiskWaitsBounded (Process.drainsForAnHour Session.process) App.client := by
  intro h
  -- a daemon whose connections drain for an hour before it releases its name
  exact absurd (h.2 .release) (by decide)

theorem disk_waits_bounded_rejects_hour_probe :
    ¬App.DiskWaitsBounded (Process.probesForAnHour Session.process) App.client := by
  intro h
  -- a daemon whose probes of a new binary wait an hour before it answers an upgrade
  exact absurd (h.2 .replace) (by decide)

theorem disk_waits_bounded_rejects_hour_claim :
    ¬App.DiskWaitsBounded (Process.claimsForAnHour Session.process) App.client := by
  intro h
  -- a starting daemon that waits an hour for its name's locks before it reports
  exact absurd (h.2 .begin) (by decide)

theorem patient_rejects_hour_look :
    ¬App.Patient Session.process Session.names (App.Client.looksForAnHour App.client) Import.impl
        Display.listing := by
  intro h
  -- a command that looks at a held name for an hour
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hour, -⟩ := h
  exact absurd hour (by decide)

end Linger
