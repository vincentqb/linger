module

public import Linger.Session.CoreSpec.Values
public import Linger.App.CoreSpec.Commands
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Wait
import all Linger.Session.CoreCode

namespace Linger.App.Wait

theorem wait_ending (deadline heldSince : Option Nat) (now : Nat) (e : Linger.Session.Ending) :
    decide heldNameMs deadline heldSince now (.ended e) = .answer (.ended e) ∧
      decide heldNameMs deadline heldSince now (.recorded (some e)) = .answer (.ended e) :=
  ⟨rfl, rfl⟩

theorem saved_answer (signal : UInt8) :
    (Linger.Session.Ending.saved signal).answer = .saved signal := rfl

theorem heldNameMs_eq : heldNameMs = 30000 := rfl

theorem outcome_failed (o : Linger.Session.Outcome) : o.answer = .failed ↔ o = .unknown := by
  cases o <;> simp [Linger.Session.Outcome.answer]

theorem ending_failed (e : Linger.Session.Ending) : e.answer = .failed ↔ e = .program .unknown := by
  cases e with
  | program o => simp [Linger.Session.Ending.answer, outcome_failed]
  | saved signal => simp [Linger.Session.Ending.answer]
  | dismissed => simp [Linger.Session.Ending.answer]

theorem outcome_answer_ne_notFound (outcome : Linger.Session.Outcome) :
    outcome.answer ≠ .notFound := by cases outcome <;> simp [Linger.Session.Outcome.answer]

theorem wait_held (deadline heldSince : Option Nat) (now : Nat) (heard : Heard) :
    ((decide heldNameMs deadline heldSince now heard).told = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + heldNameMs) →
        decide heldNameMs deadline heldSince now heard = .again (some (heldSince.getD now))) := by
  refine ⟨?_, ?_⟩
  · cases heard with
    | ended e => simp [decide, Next.told, Api.Found.answer, ending_failed]
    | silent =>
      simp only [decide]; split <;> simp [Next.told, Api.Found.answer]
    | elsewhere =>
      simp only [decide]; split <;> simp [Next.told, Api.Found.answer]
    | refused => simp [decide, Next.told, Api.Found.answer]
    | recorded r =>
      cases r with
      | none => simp [decide, Next.told, Api.Found.answer]
      | some e => simp [decide, Next.told, Api.Found.answer, ending_failed]
    | held =>
      simp only [decide]
      cases heldSince with
      | none =>
        have : ¬now + heldNameMs ≤ now := by simp [heldNameMs_eq]
        simp only [Option.getD_none, this, ↓reduceIte]
        split <;> simp [Next.told, Api.Found.answer]
      | some since =>
        by_cases late : since + heldNameMs ≤ now
        · simp [late, Next.told, Api.Found.answer]
        · simp only [Option.getD_some, late, ↓reduceIte]
          split <;> simp [late, Next.told, Api.Found.answer]
  · rintro rfl early within
    simp only [decide]
    have notLate : ¬heldSince.getD now + heldNameMs ≤ now := by
      cases heldSince with
      | none => simp [heldNameMs_eq]
      | some since => simpa using within since rfl
    have notDue : ¬deadline.any (· ≤ now) = true := by
      cases deadline with
      | none => simp
      | some due => simpa using early due rfl
    simp [notLate, notDue]

theorem wait_elsewhere (deadline heldSince : Option Nat) (now : Nat)
    (early : ∀ due, deadline = some due → now < due) :
    decide heldNameMs deadline heldSince now .elsewhere = .again none := by
  have notDue : ¬deadline.any (· ≤ now) = true := by
    cases deadline with
    | none => simp
    | some due => simpa using early due rfl
  simp [decide, notDue]

end Linger.App.Wait
