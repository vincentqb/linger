module

public import Linger.App.CoreSpec
public import Linger.App.CoreCode.Client
public import Linger.Session.CoreCode.Handoff
public import Os.WorldSpec
import all Linger.App.Proofs.Client
import Linger.App.Proofs.Handover
import all Linger.Session.Proofs.Handoff

/-! # What an upgrade carries over

A daemon saves a handoff exactly when it loses nothing, the new image loads the very state the
old one saved and so goes on as it would on every later trace, the probes answer by the binary's
own load, the exec keeps every descriptor the handoff names, and an attach hands a daemon over
exactly when it may (`App.UpgradeContinues`). `upgrade_continues` takes the place of the
headlines that stated the probes, the exec and an attach's plan alone, which are derived here of
any parts that meet it. -/

public section

namespace Linger.App

open Linger.Session

/-- **An upgrade carries linger's session over, and its new image goes on as the old one
would** (`upgrade_continues`), whatever exec keeps what it is asked to keep, as the world claim
`Os.Exec.Keeps` says. -/
theorem upgrade_continues_holds {exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat}
    (keeps : Os.Exec.Keeps exec) :
    UpgradeContinues Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
      Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable Terminal.Vt.Vt.quiet State.boot Handoff.load
      step Handoff.save State.terminal State.fieldList infoFields State.seen State.roster
      State.nextTick State.scanner Upgrade.takes Upgrade.proceeds Handoff.kept client exec := by
  rw [UpgradeContinues, client_handover]
  refine
    ⟨fun o pre w => Handoff.saveAt_isSome o pre w, fun o live pre rest w => ?_, Upgrade.takes_eq,
      Upgrade.proceeds_iff, fun pid w => ?_, fun mode b info took =>
      ⟨Handover.plan_eq_handOver mode b info, Handover.after_plan mode b info took⟩⟩
  · have boots :
      ∀ vt fields metadata, o = .boot vt fields metadata → Terminal.Vt.LiveReachableVt vt := by
      intro vt fields metadata booted
      subst booted
      exact live
    cases saved : saveAt State.boot Handoff.load step Handoff.save o pre w with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some b =>
      obtain ⟨s, -, loaded⟩ := Handoff.saveAt_load boots saved
      obtain ⟨effects, states⟩ := Handoff.saveAt_continues boots saved rest
      simp only [Option.map_some, loaded, effects, states, and_self]
  · rw [keeps]
    exact List.all_eq_true.mpr fun fd mem => List.contains_iff_mem.mpr (Handoff.fds_kept w fd mem)

variable {V S F : Type} {init : Nat → Nat → V} {feed : V → List UInt8 → V}
  {resize : V → Nat → Nat → V} {quiesce : V → V} {decodable : V → Prop} {quiet : V → Bool}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × Handoff.World)} {step : S → Event → S × List F}
  {save : S → Handoff.World → Option (List UInt8)} {terminal : S → V}
  {fieldList infoFields : S → List (String × String)} {seen : S → Seen} {roster : S → List Client}
  {nextTick : S → Option Nat} {scanner : S → Terminal.Mediation.Scan} {takes : List UInt8 → Bool}
  {proceeds : Option (List Nat) → Option Bool → Bool} {kept : Handoff.World → List Nat}
  {K : Client.Policy V} {exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat}

/-- **An upgrade's exec keeps the daemon's process, its program and every descriptor its handoff
names**, of any parts that meet `upgrade_continues`, by any exec that keeps what it is asked to
keep: the headline `upgrade_keeps` it took the place of. -/
theorem UpgradeContinues.upgrade_keeps
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner takes proceeds kept K exec)
    (keeps : Os.Exec.Keeps exec) (pid : Nat) (w : Handoff.World) :
    (exec pid [w.childPid] (kept w)).1 = pid ∧
      (exec pid [w.childPid] (kept w)).2.1 = [w.childPid] ∧
      ∀ fd ∈ w.fds, fd ∈ (exec pid [w.childPid] (kept w)).2.2 := by
  have all := h.2.2.2.2.1 pid w
  rw [keeps] at all ⊢
  exact ⟨rfl, rfl, fun fd mem => List.contains_iff_mem.mp (List.all_eq_true.mp all fd mem)⟩

/-- **A binary takes a handoff exactly when its own load resumes a session from it, and an upgrade
proceeds exactly on both probes' yes**, of any parts that meet `upgrade_continues`: the headline
`upgrade_probes` it took the place of. -/
theorem UpgradeContinues.upgrade_probes
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner takes proceeds kept K exec)
    (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool) :
    takes bytes = (load bytes).isSome ∧
      (proceeds reported taken = true ↔
        (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧ taken = some true) :=
  ⟨h.2.2.1 bytes, h.2.2.2.1 reported taken⟩

/-- **An attach hands a daemon over exactly when it may**, of any parts that meet
`upgrade_continues`: the headline `attach_upgrades` it took the place of. -/
theorem UpgradeContinues.attach_upgrades
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner takes proceeds kept K exec)
    (mode : Mode) (b : Nat) (info : List (String × String)) (took : Bool) :
    (K.handover mode b info = .handOver ↔
        mode = .writable ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (mode = .writable →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (K.handover mode b info) took (Handover.Daemon.ofInfo info) b = some n ∧
              b ≤ n) ∨
          K.handover mode b info = .handOver ∧
            took = false ∧
            Handover.after (K.handover mode b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build) := h.2.2.2.2.2 mode b info took

end Linger.App
