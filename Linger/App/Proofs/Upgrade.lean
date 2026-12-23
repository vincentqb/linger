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

A daemon saves a handoff exactly when it loses nothing, its scanner is outside any sequence whenever
its terminal is quiet and the session unended, from an origin that starts the scanner in step with
the terminal, the new image loads the very state the old one saved and so goes on as it would on
every later trace, the probes answer by the binary's own load, the exec keeps every descriptor the
handoff names, a command hands a daemon over exactly when it must speak the session's wire and may,
reaches it and says why it refuses one as the spec's do, and the probes print and a daemon reads
them as the spec's do (`App.UpgradeContinues`). `upgrade_continues` takes the place of the headlines
that stated the probes, the exec and an attach's plan alone, which are derived here of any parts
that meet it, as is that a daemon upgrades to a binary of its own build exactly when that build's
load resumes the handoff; and of any parts that meet `bounded`, that a daemon holds no more of a
probe's answer than the cap (`App.Bounded`). -/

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
      step Handoff.save State.terminal State.fieldList infoFields State.seen State.peers
      State.nextTick State.scanner process client exec := by
  rw [UpgradeContinues, client_handover, process_takes, process_proceeds, process_kept]
  refine
    ⟨fun o pre w => Handoff.saveAt_isSome o pre w, fun _ ins _ _ reached unended quiet =>
      reach_scanner_ground ins reached unended quiet, fun o live pre rest w => ?_, Upgrade.takes_eq,
      Upgrade.proceeds_iff, fun pid w => ?_, fun act b info took =>
      ⟨Handover.plan_eq_handOver act b info, Handover.plan_eq_takeOver act b info,
        Handover.after_plan act b info took⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  {resize : V → Nat → Nat → V} {quiesce : V → V} {decodable : V → Prop} {quiet : V → Bool}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × Handoff.World)} {step : S → Event → S × List F}
  {save : S → Handoff.World → Option (List UInt8)} {terminal : S → V}
  {fieldList infoFields : S → List (String × String)} {seen : S → Seen} {roster : S → List Peer}
  {nextTick : S → Option Nat} {scanner : S → Terminal.Mediation.Scan} {P : Process}
  {K : Client.Policy V} {exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat}

/-- **An upgrade's exec keeps the daemon's process, its program and every descriptor its handoff
names**, of any parts that meet `upgrade_continues`, by any exec that keeps what it is asked to
keep: the headline `upgrade_keeps` it took the place of. -/
theorem UpgradeContinues.upgrade_keeps
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner P K exec)
    (keeps : Os.Exec.Keeps exec) (pid : Nat) (w : Handoff.World) :
    (exec pid [w.childPid] (P.kept w)).1 = pid ∧
      (exec pid [w.childPid] (P.kept w)).2.1 = [w.childPid] ∧
      ∀ fd ∈ w.fds, fd ∈ (exec pid [w.childPid] (P.kept w)).2.2 := by
  have all := h.2.2.2.2.2.1 pid w
  rw [keeps] at all ⊢
  exact ⟨rfl, rfl, fun fd mem => List.contains_iff_mem.mp (List.all_eq_true.mp all fd mem)⟩

/-- **A binary takes a handoff exactly when its own load resumes a session from it, and an upgrade
proceeds exactly on both probes' yes**, of any parts that meet `upgrade_continues`: the headline
`upgrade_probes` it took the place of. -/
theorem UpgradeContinues.upgrade_probes
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner P K exec)
    (bytes : List UInt8) (reported : Option (List Nat)) (taken : Option Bool) :
    P.takes bytes = (load bytes).isSome ∧
      (P.proceeds reported taken = true ↔
        (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧ taken = some true) :=
  ⟨h.2.2.2.1 bytes, h.2.2.2.2.1 reported taken⟩

/-- **A command hands a daemon over exactly when it must speak the session's wire and may, and
takes the session over exactly when it must and the daemon hands nothing over**, of any parts that
meet `upgrade_continues`: the headline `attach_upgrades` it took the place of, of every request's
transition. -/
theorem UpgradeContinues.attach_upgrades
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner P K exec)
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
              (Handover.Daemon.ofInfo info).build) := h.2.2.2.2.2.2.1 act b info took

/-- **A listing, a capture, a detach, a resize, a wait and a kill never hand a daemon over, nor
take its session over**, of any parts that meet `upgrade_continues`: their transitions read a
daemon at any wire level alike, so they plan to keep it, whatever its build and its handoff. -/
theorem UpgradeContinues.reads_keep
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner P K exec)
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

/-- **A daemon upgrades to a binary of its own build exactly when that build's load resumes the
handoff**, of any parts that meet `upgrade_continues`: a binary whose probes print what `P`'s
print, the line of the formats it reads and the line of whether it takes the handoff `bytes`,
which the daemon reads in their UTF-8, is one the daemon hands its session to exactly when `load`
resumes a session from `bytes`. -/
theorem UpgradeContinues.same_build_proceeds
    (h :
      UpgradeContinues init feed resize quiesce decodable quiet boot load step save terminal
        fieldList infoFields seen roster nextTick scanner P K exec)
    (bytes : List UInt8) :
    P.proceeds (P.readFormats (P.formatsText ++ "\n").toUTF8)
        (P.readTakes (P.takesLine (P.takes bytes)).toUTF8) =
      (load bytes).isSome := by
  obtain
    ⟨-, -, -, takes, proceeds, -, -, -, -, formatsText, readFormats, takesLine, readTakes, -, -⟩ :=
    h
  rw [formatsText, readFormats, takesLine, readTakes, Upgrade.readFormats_formatsText,
    Upgrade.readTakes_takesLine, takes bytes]
  apply Bool.eq_iff_iff.mpr
  rw [proceeds]
  simp [Handoff.formats_eq, Handoff.version]

end Linger.App
