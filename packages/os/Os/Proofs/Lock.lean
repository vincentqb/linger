module

public import Os.CoreSpec
import all Os.CoreCode.Lock

/-! # A lock is kept only of the file its path names, within a bounded number of attempts -/

namespace Os.Lock

/-- **A lock is kept exactly when the path names the held file**, and another attempt follows
only within the bound. -/
theorem next_named (attempt : Nat) (named : Bool) :
    (next attempt named = .hold ↔ named = true) ∧
      (next attempt named = .again → attempt + 1 < attempts) := by
  unfold next Next.of
  cases named
  · simp only [Bool.false_eq_true, ite_false]
    split <;> simp_all
  · simp

/-- **A lock attempt decides as the specification does** of `attempts` attempts. -/
theorem next_of (attempt : Nat) (named : Bool) :
    next attempt named = Next.of attempts attempt named := rfl

/-- **A take locks again at least once, and at most the hang bound's number of times.** -/
theorem attempts_within : 1 < attempts ∧ attempts ≤ Os.hangMs := by decide

end Os.Lock
