module

public import Os.CoreSpec
public import Os.CoreSpec.Wrong
public import Os.WorldSpec
public import Os.CoreCode.Wait
public import Os.CoreCode.Write
public import Os.CoreCode.Lock
public import Os.CoreCode.Tool
import all Os.Proofs.Wait
import all Os.Proofs.Write
import all Os.Proofs.Lock
import all Os.Proofs.Listen
import all Os.Proofs.Tool

/-! The OS boundary's headline theorems, proved of the package: `lake comparator` checks that
these are exactly the statements of `Challenge.lean`. Of what a process listens on, the package
proves only how a report reads the system's words (`Os.Listen.mem_report`); that the words are
exact is the world claim `Os.Listen.Reports`, which its check tests. -/

public section

namespace Os

theorem wait_ends (after : Nat → Nat → Nat) (lasts : Os.Wait.Lasts after) (deadline step : Nat) :
    (∀ now, Os.Wait.next deadline step now = none ↔ deadline ≤ now) ∧
      (∀ now ms,
        Os.Wait.next deadline step now = some ms → 0 < ms ∧ ms ≤ max step 1 ∧ now + ms ≤ deadline) ∧
      ∀ now,
        ∃ looks,
          looks ≤ deadline - now + 1 ∧ Os.Wait.Ends (Os.Wait.next deadline step) after now looks :=
  ⟨Os.Wait.next_eq_none_iff deadline step, fun _ _ h => Os.Wait.next_some h,
    Os.Wait.ends_within lasts deadline step⟩

theorem wait_ends_rejects_endless :
    ¬∀ (after : Nat → Nat → Nat),
        Os.Wait.Lasts after →
          ∀ (deadline step : Nat),
            (∀ now,
                (fun (_ _ _ : Nat) => (some 1 : Option Nat)) deadline step now = none ↔
                  deadline ≤ now) ∧
              (∀ now ms,
                (fun (_ _ _ : Nat) => (some 1 : Option Nat)) deadline step now = some ms →
                  0 < ms ∧ ms ≤ max step 1 ∧ now + ms ≤ deadline) ∧
              ∀ now,
                ∃ looks,
                  looks ≤ deadline - now + 1 ∧
                    Os.Wait.Ends ((fun (_ _ _ : Nat) => (some 1 : Option Nat)) deadline step) after
                      now looks := by
  intro h
  -- a clock that keeps exact time, and a wait whose deadline has already passed
  have gives := (h (fun now ms => now + ms) (fun _ _ => Nat.le_refl _) 0 1).1 0
  simp at gives

theorem wait_ends_rejects_floorless :
    ¬∀ (after : Nat → Nat → Nat),
        Os.Wait.Lasts after →
          ∀ (deadline step : Nat),
            (∀ now,
                Os.Wait.naps .floorless Os.Wait.next deadline step now = none ↔ deadline ≤ now) ∧
              (∀ now ms,
                Os.Wait.naps .floorless Os.Wait.next deadline step now = some ms →
                  0 < ms ∧ ms ≤ max step 1 ∧ now + ms ≤ deadline) ∧
              ∀ now,
                ∃ looks,
                  looks ≤ deadline - now + 1 ∧
                    Os.Wait.Ends (Os.Wait.naps .floorless Os.Wait.next deadline step) after now
                      looks := by
  intro h
  -- a step of 0, a millisecond before the deadline: with no floor, the wait naps 0 ms
  obtain ⟨ms, sleeps⟩ :=
    Option.ne_none_iff_exists'.mp (mt (Os.Wait.next_eq_none_iff 1 0 0).mp (by omega))
  exact
    Nat.lt_irrefl 0
      ((h (fun now ms => now + ms) (fun _ _ => Nat.le_refl _) 1 0).2.1 0 0
          (by simp [Os.Wait.naps, Os.Wait.Nap.ms, sleeps])).1

theorem wait_ends_rejects_to_deadline :
    ¬∀ (after : Nat → Nat → Nat),
        Os.Wait.Lasts after →
          ∀ (deadline step : Nat),
            (∀ now,
                Os.Wait.naps .toDeadline Os.Wait.next deadline step now = none ↔ deadline ≤ now) ∧
              (∀ now ms,
                Os.Wait.naps .toDeadline Os.Wait.next deadline step now = some ms →
                  0 < ms ∧ ms ≤ max step 1 ∧ now + ms ≤ deadline) ∧
              ∀ now,
                ∃ looks,
                  looks ≤ deadline - now + 1 ∧
                    Os.Wait.Ends (Os.Wait.naps .toDeadline Os.Wait.next deadline step) after now
                      looks := by
  intro h
  -- a step of 1 with 3 ms left: napping to the deadline naps all 3
  obtain ⟨ms, sleeps⟩ :=
    Option.ne_none_iff_exists'.mp (mt (Os.Wait.next_eq_none_iff 3 1 0).mp (by omega))
  have long :=
    ((h (fun now ms => now + ms) (fun _ _ => Nat.le_refl _) 3 1).2.1 0 3
        (by simp [Os.Wait.naps, Os.Wait.Nap.ms, sleeps])).2.1
  simp at long

theorem wait_ends_rejects_past_deadline :
    ¬∀ (after : Nat → Nat → Nat),
        Os.Wait.Lasts after →
          ∀ (deadline step : Nat),
            (∀ now,
                Os.Wait.naps .pastDeadline Os.Wait.next deadline step now = none ↔ deadline ≤ now) ∧
              (∀ now ms,
                Os.Wait.naps .pastDeadline Os.Wait.next deadline step now = some ms →
                  0 < ms ∧ ms ≤ max step 1 ∧ now + ms ≤ deadline) ∧
              ∀ now,
                ∃ looks,
                  looks ≤ deadline - now + 1 ∧
                    Os.Wait.Ends (Os.Wait.naps .pastDeadline Os.Wait.next deadline step) after now
                      looks := by
  intro h
  -- a step of 2 with 1 ms left: napping the step passes the deadline by 1 ms
  obtain ⟨ms, sleeps⟩ :=
    Option.ne_none_iff_exists'.mp (mt (Os.Wait.next_eq_none_iff 1 2 0).mp (by omega))
  have past :=
    ((h (fun now ms => now + ms) (fun _ _ => Nat.le_refl _) 1 2).2.1 0 2
        (by simp [Os.Wait.naps, Os.Wait.Nap.ms, sleeps])).2.2
  simp at past

theorem write_full_waits (size off : Nat) (r : Os.Write.Result) :
    (Os.Write.next size off r = .gone ↔ r = .gone) ∧
      (Os.Write.next size off r = .await ↔ r = .full ∨ r = .wrote 0 ∧ off < size) ∧
      (Os.Write.next size off r = .done ↔ ∃ n, r = .wrote n ∧ size ≤ off + n) ∧
      ∀ to,
        Os.Write.next size off r = .write to ↔ ∃ n, r = .wrote n ∧ 0 < n ∧ to = off + n ∧ to < size :=
  Os.Write.next_iff size off r

theorem write_full_waits_rejects_gone :
    ¬∀ (size off : Nat) (r : Os.Write.Result),
        (Os.Write.fullGone size off r =
              .gone ↔
            r = .gone) ∧
          (Os.Write.fullGone size off r =
              .await ↔
            r = .full ∨ r = .wrote 0 ∧ off < size) ∧
          (Os.Write.fullGone size off r =
              .done ↔
            ∃ n, r = .wrote n ∧ size ≤ off + n) ∧
          ∀ to,
            Os.Write.fullGone size off r =
              .write to ↔
            ∃ n, r = .wrote n ∧ 0 < n ∧ to = off + n ∧ to < size := by
  intro h
  -- a full descriptor, which a decision that takes it for a gone reader stops the write for
  have stops := (h 1 0 .full).1
  simp [Os.Write.fullGone] at stops

theorem write_full_waits_rejects_zero_done :
    ¬∀ (size off : Nat) (r : Os.Write.Result),
        (Os.Write.zeroDone size off r = .gone ↔ r = .gone) ∧
          (Os.Write.zeroDone size off r = .await ↔ r = .full ∨ r = .wrote 0 ∧ off < size) ∧
          (Os.Write.zeroDone size off r = .done ↔ ∃ n, r = .wrote n ∧ size ≤ off + n) ∧
          ∀ to,
            Os.Write.zeroDone size off r = .write to ↔
              ∃ n, r = .wrote n ∧ 0 < n ∧ to = off + n ∧ to < size := by
  intro h
  -- an attempt that wrote nothing of one byte, after which a full write waits
  have waits := (h 1 0 (.wrote 0)).2.1
  simp [Os.Write.zeroDone] at waits

theorem write_full_waits_rejects_from_count :
    ¬∀ (size off : Nat) (r : Os.Write.Result),
        (Os.Write.fromCount size off r = .gone ↔ r = .gone) ∧
          (Os.Write.fromCount size off r = .await ↔ r = .full ∨ r = .wrote 0 ∧ off < size) ∧
          (Os.Write.fromCount size off r = .done ↔ ∃ n, r = .wrote n ∧ size ≤ off + n) ∧
          ∀ to,
            Os.Write.fromCount size off r = .write to ↔
              ∃ n, r = .wrote n ∧ 0 < n ∧ to = off + n ∧ to < size := by
  intro h
  -- an attempt from offset 1 that wrote 2 of 10 bytes, after which a full write goes on from 3
  have goes := (h 10 1 (.wrote 2)).2.2.2 2
  simp [Os.Write.fromCount] at goes

theorem lock_named (reads : Bool → Bool) (tells : Os.Lock.Tells reads) (attempt : Nat)
    (named : Bool) :
    (Os.Lock.next attempt (reads named) = .hold ↔ named = true) ∧
      (Os.Lock.next attempt (reads named) = .again → attempt + 1 < Os.Lock.attempts) ∧
      Os.Lock.next attempt (reads named) = Os.Lock.Next.of Os.Lock.attempts attempt named ∧
      1 < Os.Lock.attempts ∧ Os.Lock.attempts ≤ Os.hangMs := by
  rw [tells named]
  exact
    ⟨(Os.Lock.next_named attempt named).1, (Os.Lock.next_named attempt named).2,
      Os.Lock.next_of attempt named, Os.Lock.attempts_within⟩

theorem lock_named_rejects_unchecked :
    ¬∀ (reads : Bool → Bool),
        Os.Lock.Tells reads →
          ∀ (attempt : Nat) (named : Bool),
            ((fun (_ : Nat) (_ : Bool) => Os.Lock.Next.hold) attempt (reads named) = .hold ↔
                named = true) ∧
              ((fun (_ : Nat) (_ : Bool) => Os.Lock.Next.hold) attempt (reads named) = .again →
                attempt + 1 < Os.Lock.attempts) ∧
              (fun (_ : Nat) (_ : Bool) => Os.Lock.Next.hold) attempt (reads named) =
                Os.Lock.Next.of Os.Lock.attempts attempt named ∧
              1 < Os.Lock.attempts ∧ Os.Lock.attempts ≤ Os.hangMs := by
  intro h
  -- a lock kept of a file the path no longer names
  cases ((h id (fun _ => rfl) 0 false).1.mp rfl)

theorem lock_named_rejects_forever :
    ¬∀ (reads : Bool → Bool),
        Os.Lock.Tells reads →
          ∀ (attempt : Nat) (named : Bool),
            (Os.Lock.retriesForever attempt (reads named) = .hold ↔ named = true) ∧
              (Os.Lock.retriesForever attempt (reads named) = .again →
                attempt + 1 < Os.Lock.attempts) ∧
              Os.Lock.retriesForever attempt (reads named) =
                Os.Lock.Next.of Os.Lock.attempts attempt named ∧
              1 < Os.Lock.attempts ∧ Os.Lock.attempts ≤ Os.hangMs := by
  intro h
  -- the last attempt, of a file the path no longer names
  have more := (h id (fun _ => rfl) (Os.Lock.attempts - 1) false).2.1 rfl
  omega

theorem lock_named_rejects_never_again :
    ¬∀ (reads : Bool → Bool),
        Os.Lock.Tells reads →
          ∀ (attempt : Nat) (named : Bool),
            (Os.Lock.neverAgain attempt (reads named) = .hold ↔ named = true) ∧
              (Os.Lock.neverAgain attempt (reads named) = .again → attempt + 1 < Os.Lock.attempts) ∧
              Os.Lock.neverAgain attempt (reads named) =
                Os.Lock.Next.of Os.Lock.attempts attempt named ∧
              1 < Os.Lock.attempts ∧ Os.Lock.attempts ≤ Os.hangMs := by
  intro h
  -- the first attempt, of a file the path no longer names, which the specification locks again
  have same := (h id (fun _ => rfl) 0 false).2.2.1
  simp [Os.Lock.neverAgain, Os.Lock.Next.of, Os.Lock.attempts_within.1] at same

theorem lock_named_rejects_no_attempts :
    ¬∀ (reads : Bool → Bool),
        Os.Lock.Tells reads →
          ∀ (attempt : Nat) (named : Bool),
            (Os.Lock.next attempt (reads named) = .hold ↔ named = true) ∧
              (Os.Lock.next attempt (reads named) = .again → attempt + 1 < 0) ∧
              Os.Lock.next attempt (reads named) = Os.Lock.Next.of 0 attempt named ∧
              1 < 0 ∧ 0 ≤ Os.hangMs := by
  intro h
  -- no attempt to lock again
  have more := (h id (fun _ => rfl) 0 false).2.2.2.1
  omega

theorem lock_named_rejects_spinning :
    ¬∀ (reads : Bool → Bool),
        Os.Lock.Tells reads →
          ∀ (attempt : Nat) (named : Bool),
            (Os.Lock.next attempt (reads named) = .hold ↔ named = true) ∧
              (Os.Lock.next attempt (reads named) = .again → attempt + 1 < Os.hangMs + 1) ∧
              Os.Lock.next attempt (reads named) = Os.Lock.Next.of (Os.hangMs + 1) attempt named ∧
              1 < Os.hangMs + 1 ∧ Os.hangMs + 1 ≤ Os.hangMs := by
  intro h
  -- one attempt more than the hang bound's number
  have cap := (h id (fun _ => rfl) 0 false).2.2.2.2
  omega

theorem tool_patient : Os.hangMs ≤ Os.Tool.patienceMs := Os.Tool.patient

theorem tool_patient_rejects_brief : ¬Os.hangMs ≤ (1000 : Nat) := by decide

end Os
