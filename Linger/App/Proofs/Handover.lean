module

public import Linger.App.CoreCode.Handover
import all Linger.App.CoreCode.Handover
import Std.Data.DTreeMap.Internal.Operations

public section

/-! # Whether a command hands the session's daemon over, proved

`plan` hands the daemon over exactly when the request's transition must speak the session's wire,
the daemon writes a handoff format this binary reads and its build is lower or unreported
(`plan_eq_handOver`), takes the session over exactly when the transition must speak the wire and
this linger reaches the daemon as `.older` (`plan_eq_takeOver`), so after such a transition to a
daemon that can hand its session over, the daemon's build is at least the command's binary's
unless it refused the handoff (`after_plan`). -/

namespace Linger.App.Handover

/-- A command hands the daemon over exactly when its transition must speak the session's wire, the
daemon writes a handoff format this binary reads, and the daemon's build is lower than `b` or not
reported. -/
theorem plan_eq_handOver (act : Api.Act) (b : Nat) (fields : List (String × String)) :
    plan act b fields = .handOver ↔
      act.needsWire = true ∧
        (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true := by
  unfold plan
  by_cases wire : act.needsWire = true <;> by_cases hands : (Daemon.ofInfo fields).hands = true <;>
    by_cases older : (Daemon.ofInfo fields).older b = true <;>
    by_cases reach : Reach.of b fields = .older <;>
    simp_all

/-- A daemon that can hand its session to this binary and is of an older build is never reached
as `.older`. -/
theorem reach_of_handing (b : Nat) (fields : List (String × String))
    (hands : (Daemon.ofInfo fields).hands = true) (older : (Daemon.ofInfo fields).older b = true) :
    Reach.of b fields ≠ .older := by
  unfold Reach.of
  simp only [hands, older, Bool.and_self]
  split
  · split
    · simp
    · split <;> simp
  · simp

/-- A command takes the session over exactly when its transition must speak the session's wire and
this linger reaches the daemon as `.older`. -/
theorem plan_eq_takeOver (act : Api.Act) (b : Nat) (fields : List (String × String)) :
    plan act b fields = .takeOver ↔ act.needsWire = true ∧ Reach.of b fields = .older := by
  unfold plan
  by_cases wire : act.needsWire = true <;> by_cases hands : (Daemon.ofInfo fields).hands = true <;>
    by_cases older : (Daemon.ofInfo fields).older b = true
  · have reach := reach_of_handing b fields hands older
    simp_all
  all_goals simp_all

/-- After a transition that must speak the session's wire to a daemon that can hand its session
over, the daemon's build is at least the command's binary's, or the command handed it over and
the daemon refused, keeping its own. -/
theorem after_plan (act : Api.Act) (b : Nat) (fields : List (String × String)) (took : Bool)
    (wire : act.needsWire = true) (hands : (Daemon.ofInfo fields).hands = true) :
    (∃ n, after (plan act b fields) took (Daemon.ofInfo fields) b = some n ∧ b ≤ n) ∨
      plan act b fields = .handOver ∧
        took = false ∧
        after (plan act b fields) took (Daemon.ofInfo fields) b = (Daemon.ofInfo fields).build := by
  by_cases older : (Daemon.ofInfo fields).older b = true
  · have handed : plan act b fields = .handOver :=
      (plan_eq_handOver act b fields).mpr ⟨wire, hands, older⟩
    rw [handed]
    cases took
    · exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨b, rfl, Nat.le_refl b⟩
  · have notHanded : plan act b fields ≠ .handOver := fun handed =>
      older ((plan_eq_handOver act b fields).mp handed).2.2
    simp only [Daemon.older, Bool.not_eq_true, Option.all_eq_false] at older
    obtain ⟨n, built, lower⟩ := older
    cases planned : plan act b fields with
    | handOver => exact absurd planned notHanded
    | takeOver =>
      cases took
      · exact .inl ⟨n, by simp [after, built], by simpa using lower⟩
      · exact .inl ⟨b, rfl, Nat.le_refl b⟩
    | keep => exact .inl ⟨n, by simp [after, built], by simpa using lower⟩

end Linger.App.Handover
