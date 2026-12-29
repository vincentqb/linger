module

import Os.CoreSpec
import Os.WorldSpec
import all Os.CoreCode.Wait

namespace Os.Wait

theorem next_eq_none_iff (deadline step now : Nat) :
    next deadline step now = none ↔ deadline ≤ now := by
  unfold next
  split <;> simp_all

theorem next_some {deadline step now ms : Nat} (h : next deadline step now = some ms) :
    0 < ms ∧ ms ≤ max step 1 ∧ now + ms ≤ deadline := by
  unfold next at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    omega

theorem ends_within {after : Nat → Nat → Nat} (lasts : Lasts after) (deadline step : Nat) :
    ∀ now, ∃ looks, looks ≤ deadline - now + 1 ∧ Ends (next deadline step) after now looks := by
  suffices key :
    ∀ k now,
      deadline - now ≤ k →
        ∃ looks, looks ≤ deadline - now + 1 ∧ Ends (next deadline step) after now looks
    from fun now => key _ now (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro now hk
    have hn : next deadline step now = none := (next_eq_none_iff _ _ _).mpr (by omega)
    exact ⟨1, by omega, .missed hn⟩
  | succ k ih =>
    intro now hk
    cases hn : next deadline step now with
    | none => exact ⟨1, by omega, .missed hn⟩
    | some ms =>
      obtain ⟨hpos, -, hle⟩ := next_some hn
      have hafter := lasts now ms
      obtain ⟨looks, hlooks, hends⟩ := ih (after now ms) (by omega)
      exact ⟨looks + 1, by omega, .slept hn hends⟩

end Os.Wait
