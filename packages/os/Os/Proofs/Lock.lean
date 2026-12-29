module

import all Os.CoreCode.Lock

namespace Os.Lock

theorem next_named (attempt : Nat) (named : Bool) :
    (next attempt named = .hold ↔ named = true) ∧
      (next attempt named = .again → attempt + 1 < attempts) := by
  unfold next Next.of
  cases named
  · simp only [Bool.false_eq_true, ite_false]
    split <;> simp_all
  · simp

theorem next_of (attempt : Nat) (named : Bool) :
    next attempt named = Next.of attempts attempt named := rfl

theorem attempts_within : 1 < attempts ∧ attempts ≤ Os.hangMs := by decide

end Os.Lock
