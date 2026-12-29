module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Process
import all Linger.Session.CoreCode.Disk

namespace Linger.Session.Disk

theorem inFlight_eq_zero_iff (f : Fence) (w : Kind → Stands) :
    inFlight f w = 0 ↔ ∀ k, waitsFor f k = true → w k ≠ .running := by
  have all : ∀ k, k ∈ kinds := fun k => by cases k <;> decide
  simp only [inFlight, List.countP_eq_zero, Bool.and_eq_true, beq_iff_eq, not_and]
  exact ⟨fun h k => h k (all k), fun h k _ => h k⟩

theorem decides_isSome_iff (f : Fence) (w : Kind → Stands) :
    (decides f w).isSome = true ↔ ∀ k, waitsFor f k = true → w k ≠ .running := by
  rw [← inFlight_eq_zero_iff]
  unfold decides
  split <;> simp_all

theorem decides_failed (f : Fence) (w : Kind → Stands) (over : inFlight f w = 0)
    (failed : anyFailed f w = true) : decides f w = some (survives f) := by
  simp [decides, over, failed]

theorem refused_leaves_nothing_holds : RefusedLeavesNothing process := by
  intro f ahead w before writes k
  show (if w k = .landed ∧ putsBack f ahead k = false then writes k else before k) = _
  cases ahead <;> simp [putsBack]

end Linger.Session.Disk
