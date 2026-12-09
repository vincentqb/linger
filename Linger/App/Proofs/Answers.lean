module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Kill
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Wait
import Linger.Import.CoreCode.Resurrect
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Record
import Linger.Session.WorldSpec
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Wait
import all Linger.Import.Proofs.Resurrect
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session

/-! # Answers are true

`answers_true` states that what linger says of an ending is what happened, as
`Linger.App.AnswersTrue`: how a dismissal's record and a wait read it, what a wait and a kill
answer for every look, what a visit does with a name's record and the fields an ending shows. The
headlines it took the place of are derived here of any parts that meet it, and it is proved of
linger's own. -/

public section

namespace Linger.App

variable {V W : Type} {store : Session.Checkpoint.Store V} {I : Import.Importer W}
  {wait : Option Nat → Option Nat → Nat → Wait.Heard → Wait.Next} {patience drainMs : Nat}
  {ending : List Session.Stop.Send} {kill : Nat → Nat → Kill.Heard → Kill.Next}
  {visit : Bool → Option (List UInt8) → List Visit.Step}
  {outcomeFields : Session.Outcome → List (String × String)}
  {endingFields : Session.Ending → List (String × String)}
  {afterSave : List UInt8 → Option (List UInt8)}

/-- **`dismissal_happened`, which `answers_true` replaced**: of any parts whose answers are true, a
dismissal's record reads back as one, and a wait that reads it answers that no session has the
name. -/
theorem AnswersTrue.dismissal_happened
    (h :
      AnswersTrue store I wait patience drainMs ending kill visit outcomeFields endingFields
        afterSave)
    (deadline heldSince : Option Nat) (now : Nat) :
    store.readRecord (afterSave (store.writeRecord I.dismissal)) = some .dismissed ∧
      Wait.Next.told
          (wait deadline heldSince now
            (.recorded (store.readRecord (afterSave (store.writeRecord I.dismissal))))) =
        some .notFound := h.1 deadline heldSince now

/-- **`visit_result`, which `answers_true` replaced**: of any parts whose answers are true, a visit
shows, tells and discards an ended session's record, and resumes, or shows when read-only, a saved
or running session, or a name with no record. -/
theorem AnswersTrue.visit_result
    (h :
      AnswersTrue store I wait patience drainMs ending kill visit outcomeFields endingFields
        afterSave)
    (readOnly : Bool) (o : Session.Outcome) (n : UInt8) (seen : Option Session.Seen) :
    visit readOnly (afterSave (store.writeRecord (.ended o))) = [.show, .tell o, .discard] ∧
      visit readOnly (afterSave (store.writeRecord (.saved n))) =
        (if readOnly then [.show] else [.resume]) ∧
      visit readOnly (afterSave (store.writeRecord (.running seen))) =
        (if readOnly then [.show] else [.resume]) ∧
      visit readOnly none = (if readOnly then [.show] else [.resume]) := h.2.1 readOnly o n seen

/-- **`wait_ending`, which `answers_true` replaced**: of any parts whose answers are true, a wait
answers an ending it hears or reads as that ending. -/
theorem AnswersTrue.wait_ending
    (h :
      AnswersTrue store I wait patience drainMs ending kill visit outcomeFields endingFields
        afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (e : Session.Ending) :
    wait deadline heldSince now (.ended e) = .answer (.ended e) ∧
      wait deadline heldSince now (.recorded (some e)) = .answer (.ended e) :=
  h.2.2.1 deadline heldSince now e

/-- **`wait_held`, which `answers_true` replaced**: of any parts whose answers are true, a wait
fails exactly on an ending linger did not see or on a name held with no daemon answering for
`patience`, looks again on a held name while it may, and never fails while the whole stop sequence
could still be ending. -/
theorem AnswersTrue.wait_held
    (h :
      AnswersTrue store I wait patience drainMs ending kill visit outcomeFields endingFields
        afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard) :
    (Wait.Next.told (wait deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + patience ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + patience) →
        wait deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
      (heard = .held →
        ∀ since,
          heldSince = some since →
            now < since + (drainMs + (ending.map (·.wait)).sum) →
            Wait.Next.told (wait deadline heldSince now heard) ≠ some .failed) :=
  h.2.2.2.1 deadline heldSince now heard

/-- **`kill_answers`, which `answers_true` replaced**: of any parts whose answers are true, a kill
answers done exactly when the session it asked gave the name up, not done or failed only once
`patience` passed since its request was taken, looks again until then, and answers nothing else
while the stop sequence could still be ending. -/
theorem AnswersTrue.kill_answers
    (h :
      AnswersTrue store I wait patience drainMs ending kill visit outcomeFields endingFields
        afterSave)
    (taken now : Nat) (heard : Kill.Heard) :
    (Kill.Next.told (kill taken now heard) = some .done ↔ heard = .free ∨ heard = .newer) ∧
      (Kill.Next.told (kill taken now heard) = some .notDone ↔
        heard = .asked ∧ taken + patience ≤ now) ∧
      (Kill.Next.told (kill taken now heard) = some .failed ↔
        heard = .held ∧ taken + patience ≤ now) ∧
      (Kill.Next.told (kill taken now heard) = none ↔
        (heard = .asked ∨ heard = .held) ∧ now < taken + patience) ∧
      (now < taken + (drainMs + (ending.map (·.wait)).sum) →
        Kill.Next.told (kill taken now heard) = some .done ∨
          Kill.Next.told (kill taken now heard) = none) := h.2.2.2.2.1 taken now heard

/-- **`endingFields_injective`, which `answers_true` replaced**: of any parts whose answers are
true, the fields of a program's ending are its outcome's, and distinct endings show distinct
fields. -/
theorem AnswersTrue.endingFields_injective
    (h :
      AnswersTrue store I wait patience drainMs ending kill visit outcomeFields endingFields
        afterSave) :
    (∀ o, endingFields (.program o) = outcomeFields o) ∧
      ∀ e₁ e₂, endingFields e₁ = endingFields e₂ → e₁ = e₂ := ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end Linger.App

end

namespace Linger.App

/-! ## linger's answers -/

/-- **A dismissal's record reads back as one, and a wait that reads it answers that no session has
the name**, on a file system that keeps every record whole. -/
theorem dismissal_answer (afterSave : List UInt8 → Option (List UInt8))
    (kept : Session.Record.Kept afterSave) (deadline heldSince : Option Nat) (now : Nat) :
    Session.Record.answer (afterSave (Session.Record.encode Import.Resurrect.dismissal)) =
        some .dismissed ∧
      Wait.Next.told
          (Wait.decide deadline heldSince now
            (.recorded
              (Session.Record.answer
                (afterSave (Session.Record.encode Import.Resurrect.dismissal))))) =
        some .notFound := by
  have read :
    Session.Record.answer (afterSave (Session.Record.encode Import.Resurrect.dismissal)) =
      some .dismissed := by
    rw [kept]; rfl
  exact
    ⟨read, by
      rw [read]; rfl⟩

/-- **A wait never fails while the whole stop sequence could still be ending**, and it fails
exactly on an ending linger did not see or on a name held with no daemon answering for
`heldNameMs`, looking again on a held name while it may. -/
theorem wait_patient (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard) :
    (Wait.Next.told (Wait.decide deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + Wait.heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + Wait.heldNameMs) →
        Wait.decide deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
      (heard = .held →
        ∀ since,
          heldSince = some since →
            now < since + (Session.drainTimeoutMs + (Session.ending.map (·.wait)).sum) →
            Wait.Next.told (Wait.decide deadline heldSince now heard) ≠ some .failed) := by
  refine
    ⟨(Wait.wait_held deadline heldSince now heard).1,
      (Wait.wait_held deadline heldSince now heard).2, ?_⟩
  intro held since named ending failed
  have := (Wait.wait_held deadline heldSince now heard).1.mp failed
  subst held
  rcases this with h | h | ⟨-, since', named', late⟩
  · cases h
  · cases h
  · rw [named] at named'
    cases named'
    have := Wait.held_covers_ending
    omega

/-- linger's answers are true, on a file system that keeps every record whole. -/
theorem answers_true_holds (afterSave : List UInt8 → Option (List UInt8))
    (kept : Session.Record.Kept afterSave) :
    AnswersTrue Session.store Import.impl Wait.decide Wait.heldNameMs Session.drainTimeoutMs
      Session.ending Kill.decide Recovery.visit Session.outcomeFields Session.endingFields
      afterSave :=
  ⟨fun deadline heldSince now => by
    rw [Import.impl_dismissal]
    exact dismissal_answer afterSave kept deadline heldSince now, fun readOnly o n seen => by
    rw [kept, kept, kept]
    exact
      ⟨Recovery.visit_ended readOnly o, Recovery.visit_saved readOnly n,
        Recovery.visit_running readOnly seen, Recovery.visit_none readOnly⟩,
    Wait.wait_ending, wait_patient, fun taken now heard =>
    ⟨(Kill.kill_answers taken now heard).1, (Kill.kill_answers taken now heard).2.1,
      (Kill.kill_answers taken now heard).2.2.1, (Kill.kill_answers taken now heard).2.2.2,
      Kill.kill_patient taken now heard⟩,
    Session.endingFields_program, fun _ _ h => Session.endingFields_injective h⟩

end Linger.App
