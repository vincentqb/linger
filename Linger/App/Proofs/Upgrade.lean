module

public import Linger.App.CoreSpec
public import Linger.App.CoreCode.Client
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Process
public import Os.WorldSpec
import all Linger.App.Proofs.Client
import Linger.App.Proofs.Handover
import Linger.Session.Proofs.Process
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Program

/-! # What an upgrade carries over

A daemon saves a handoff exactly when its session is unended, the new image loads the very state the
old one saved and so goes on as it would on every later trace, the binary's own load tells whether
it takes one, the exec keeps every descriptor the handoff names, a command hands a daemon over
exactly when it must speak the session's wire and may, reaches it and says why it refuses one as the
spec's do, and the probe prints and a daemon reads it as the spec's do (`App.UpgradeContinues`).
`upgrade_continues` takes the place of the headlines that stated the probe, the exec and an attach's
plan alone, which are derived here of any parts that meet it, as is that the new image goes on as
the old one would, and that a daemon upgrades to every binary of its own build; and of any parts
that meet `bounded`, that a daemon holds no more of a probe's answer than the cap (`App.Bounded`).
-/

public section

namespace Linger.App

open Linger.Session

/-- **A handoff a daemon saves loads back as the very state it saved** (`Handoff.saveAt_load`), and
the world it saved it with: no connection of a state it runs holds more of a paste than a paste's
bytes (`reach_held_bounded`). -/
theorem saveAt_loads {o : Origin Terminal.Vt.Vt} {pre : List Event} {w : Handoff.World}
    {b : List UInt8}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Terminal.Vt.LiveReachableVt vt)
    (saved : saveAt State.boot Handoff.load step Handoff.save o pre w = some b) :
    Handoff.load b = (reach State.boot Handoff.load step o pre).map fun s => (s, w) := by
  obtain ⟨s, reached, loaded⟩ :=
    Handoff.saveAt_load live
      (fun _ reached =>
        reach_held_bounded (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.1)
          (fun _ _ _ loaded => (Handoff.load_valid loaded).2.2.2.2) reached)
      saved
  rw [reached, loaded]
  rfl

/-- **An upgrade carries linger's session over, whole, at any instant** (`upgrade_continues`),
whatever exec keeps what it is asked to keep, as the world claim `Os.Exec.Keeps` says. -/
theorem upgrade_continues_holds {exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat}
    (keeps : Os.Exec.Keeps exec) :
    UpgradeContinues Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
      Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable State.boot Handoff.load step Handoff.save
      process client exec := by
  rw [UpgradeContinues, client_handover, process_takes, process_proceeds, process_kept]
  refine
    ⟨fun o pre w => Handoff.saveAt_isSome o pre w, fun o live pre w b saved => ?_, Upgrade.takes_eq,
      Upgrade.proceeds_iff, fun pid w => ?_, fun act b info took =>
      ⟨Handover.plan_eq_handOver act b info, Handover.plan_eq_takeOver act b info,
        Handover.after_plan act b info took⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine saveAt_loads (fun vt fields metadata booted => ?_) saved
    subst booted
    exact live
  · rw [keeps]
    exact List.all_eq_true.mpr fun fd mem => List.contains_iff_mem.mpr (Handoff.fds_kept w fd mem)

/-- **A daemon holds no more of a probe's answer than the cap, and reads it a byte past the cap at
most**, of any parts that meet `bounded`: what it holds once it has read a chunk is at most
`Q.answerCap` bytes, and what it reads next of an answer that fits the cap reaches a byte past it
and no further. -/
theorem Bounded.answer_held {V S H Pl : Type}
    {boot : V → List (String × String) → List (String × String) → S}
    {load : List UInt8 → Option (S × H)} {step : S → Event → S × List (Effect Pl)}
    {peers : S → List Peer} {fields : S → List (String × String)} {nextTick : S → Option Nat}
    {Q : Process} {K : Client.Policy V} {I : Import.Importer V}
    (h : Bounded boot load step peers fields nextTick Q K I) :
    (∀ held chunk next, Q.gather held chunk = some next → next.size ≤ Q.answerCap) ∧
      ∀ held : ByteArray, held.size ≤ Q.answerCap → held.size + Q.room held = Q.answerCap + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, answerCap, room, gather, -⟩ := h
  rw [answerCap, room, gather]
  exact ⟨Upgrade.gather_size, Upgrade.room_add⟩

variable {V S F : Type} {init : Nat → Nat → V} {feed : V → List UInt8 → V}
  {resize : V → Nat → Nat → V} {quiesce : V → V} {decodable : V → Prop}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × Handoff.World)} {step : S → Event → S × List F}
  {save : S → Handoff.World → Option (List UInt8)} {P : Process} {K : Client.Policy V}
  {exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat}

/-- **The new image goes on as the old one would**, of any parts that meet `upgrade_continues`: from
a boot whose terminal a live session can hold, or from a handoff, the image that loads the bytes a
state saves asks on every later trace for the effects the old image would ask for after it, and
reaches the state the old image would reach. -/
theorem UpgradeContinues.goes_on
    (h : UpgradeContinues init feed resize quiesce decodable boot load step save P K exec)
    {o : Origin V} (live : o.holds (Terminal.Vt.Live init feed resize quiesce decodable))
    {pre : List Event} {w : Handoff.World} {b : List UInt8}
    (saved : saveAt boot load step save o pre w = some b) (rest : List Event) :
    traceAfter boot load step (.handed b) [] rest = traceAfter boot load step o pre rest ∧
      reach boot load step (.handed b) rest = reach boot load step o (pre ++ rest) := by
  have loaded := h.2.1 o live pre w b saved
  have handed : reach boot load step (.handed b) [] = reach boot load step o pre := by
    rw [reach, Origin.start, loaded]
    cases reach boot load step o pre <;> rfl
  refine ⟨by simp only [traceAfter, handed], ?_⟩
  rw [reach_append, ← handed, ← reach_append]
  rfl

/-- **An upgrade's exec keeps the daemon's process, its program and every descriptor its handoff
names**, of any parts that meet `upgrade_continues`, by any exec that keeps what it is asked to
keep: the headline `upgrade_keeps` it took the place of. -/
theorem UpgradeContinues.upgrade_keeps
    (h : UpgradeContinues init feed resize quiesce decodable boot load step save P K exec)
    (keeps : Os.Exec.Keeps exec) (pid : Nat) (w : Handoff.World) :
    (exec pid [w.childPid] (P.kept w)).1 = pid ∧
      (exec pid [w.childPid] (P.kept w)).2.1 = [w.childPid] ∧
      ∀ fd ∈ w.fds, fd ∈ (exec pid [w.childPid] (P.kept w)).2.2 := by
  have all := h.2.2.2.2.1 pid w
  rw [keeps] at all ⊢
  exact ⟨rfl, rfl, fun fd mem => List.contains_iff_mem.mp (List.all_eq_true.mp all fd mem)⟩

/-- **A binary takes a handoff exactly when its own load resumes a session from it, and an upgrade
proceeds exactly when the binary names the format this version writes**, of any parts that meet
`upgrade_continues`: the headline `upgrade_probes` it took the place of. -/
theorem UpgradeContinues.upgrade_probes
    (h : UpgradeContinues init feed resize quiesce decodable boot load step save P K exec)
    (bytes : List UInt8) (reported : Option (List Nat)) :
    P.takes bytes = (load bytes).isSome ∧
      (P.proceeds reported = true ↔
        ∃ formats, reported = some formats ∧ Handoff.version ∈ formats) :=
  ⟨h.2.2.1 bytes, h.2.2.2.1 reported⟩

/-- **A command hands a daemon over exactly when it must speak the session's wire and may, and
takes the session over exactly when it must and the daemon hands nothing over**, of any parts that
meet `upgrade_continues`: the headline `attach_upgrades` it took the place of, of every request's
transition. -/
theorem UpgradeContinues.attach_upgrades
    (h : UpgradeContinues init feed resize quiesce decodable boot load step save P K exec)
    (act : Api.Act) (b : Nat) (info : List (String × String)) (took : Bool) :
    (K.handover act b info = .handOver ↔
        act.needsWire = true ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (K.handover act b info = .takeOver ↔
        act.needsWire = true ∧ Handover.Reach.of b info = .older) ∧
      (act.needsWire = true →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (K.handover act b info) took (Handover.Daemon.ofInfo info) b = some n ∧
              b ≤ n) ∨
          K.handover act b info = .handOver ∧
            took = false ∧
            Handover.after (K.handover act b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build) := h.2.2.2.2.2.1 act b info took

/-- **A listing, a capture, a detach, a resize, a wait and a kill never hand a daemon over, nor
take its session over**, of any parts that meet `upgrade_continues`: their transitions read a
daemon at any wire level alike, so they plan to keep it, whatever its build and its handoff. -/
theorem UpgradeContinues.reads_keep
    (h : UpgradeContinues init feed resize quiesce decodable boot load step save P K exec)
    (act : Api.Act) (b : Nat) (info : List (String × String)) (reads : act.needsWire = false) :
    K.handover act b info = .keep := by
  cases planned : K.handover act b info with
  | handOver =>
    have wire := ((h.attach_upgrades act b info false).1.mp planned).1
    rw [reads] at wire
    exact absurd wire (by decide)
  | takeOver =>
    have wire := ((h.attach_upgrades act b info false).2.1.mp planned).1
    rw [reads] at wire
    exact absurd wire (by decide)
  | keep => rfl

/-- **A daemon upgrades to every binary of its own build**, of any parts that meet
`upgrade_continues`: one whose probe prints what `P`'s prints, the line of the formats it reads,
which the daemon reads in its UTF-8. -/
theorem UpgradeContinues.same_build_proceeds
    (h : UpgradeContinues init feed resize quiesce decodable boot load step save P K exec) :
    P.proceeds (P.readFormats (P.formatsText ++ "\n").toUTF8) = true := by
  obtain ⟨-, -, -, proceeds, -, -, -, -, formatsText, readFormats, -⟩ := h
  rw [formatsText, readFormats, Upgrade.readFormats_formatsText, proceeds]
  exact ⟨_, rfl, by simp [Handoff.formats_eq, Handoff.version]⟩

end Linger.App
