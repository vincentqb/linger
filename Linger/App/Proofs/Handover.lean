module

public import Linger.App.CoreCode.Handover
import all Linger.App.CoreCode.Handover
import Std.Data.DTreeMap.Internal.Operations

public section

/-! # Whether a command hands the session's daemon over, proved

`plan` hands the daemon over exactly when the request's transition must speak the session's wire,
the daemon writes a handoff format this binary reads and its build is lower or unreported
(`plan_eq_handOver`), so after such a transition to a daemon that can hand its session over, the
daemon's build is at least the command's binary's unless it refused the handoff (`after_plan`). -/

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
    simp_all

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
  · have kept : plan act b fields = .keep := by
      unfold plan
      simp [older]
    rw [kept]
    simp only [Daemon.older, Bool.not_eq_true, Option.all_eq_false] at older
    obtain ⟨n, built, lower⟩ := older
    exact .inl ⟨n, by simp [after, built], by simpa using lower⟩

end Linger.App.Handover
