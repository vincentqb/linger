module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Process
import all Linger.Session.CoreCode.Disk

/-! # What a fence decides of its writes, and what a refusal leaves

A fence decides exactly once none of the writes it waits for is in flight (`decides_isSome_iff`), of
how they ended alone; and once a daemon refused what a fence guards, the disk holds, of each of that
step's own writes, what it held before it (`refused_leaves_nothing_holds`). -/

namespace Linger.Session.Disk

/-- None of the writes a fence waits for is in flight exactly when no kind it waits for has one. -/
theorem inFlight_eq_zero_iff (f : Fence) (w : Kind → Stands) :
    inFlight f w = 0 ↔ ∀ k, waitsFor f k = true → w k ≠ .running := by
  have all : ∀ k, k ∈ kinds := fun k => by cases k <;> decide
  simp only [inFlight, List.countP_eq_zero, Bool.and_eq_true, beq_iff_eq, not_and]
  exact ⟨fun h k => h k (all k), fun h k _ => h k⟩

/-- **A fence decides exactly once its last write is over**: while one it waits for is in flight,
however long that one takes, it decides nothing. -/
theorem decides_isSome_iff (f : Fence) (w : Kind → Stands) :
    (decides f w).isSome = true ↔ ∀ k, waitsFor f k = true → w k ≠ .running := by
  rw [← inFlight_eq_zero_iff]
  unfold decides
  split <;> simp_all

/-- A write that failed refuses only what does not survive it: a program's start and an upgrade's
exec. -/
theorem decides_failed (f : Fence) (w : Kind → Stands) (over : inFlight f w = 0)
    (failed : anyFailed f w = true) : decides f w = some (survives f) := by
  simp [decides, over, failed]

/-- What a daemon's fence refused leaves nothing of that step's own on disk, and nothing else is put
back. -/
theorem refused_leaves_nothing_holds : RefusedLeavesNothing process := by
  intro f ahead w before writes k
  show (if w k = .landed ∧ putsBack f ahead k = false then writes k else before k) = _
  cases ahead <;> simp [putsBack]

end Linger.Session.Disk
