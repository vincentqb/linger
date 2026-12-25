module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Kill
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Wait
import Linger.Import.CoreCode.Resurrect
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Record
import Linger.Session.WorldSpec
import all Linger.App.Proofs.Client
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Send
import all Linger.App.Proofs.Wait
import all Linger.Import.Proofs.Resurrect
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session

/-! # Answers are true

`answers_true` states that what linger says of an ending, and of a send, is what happened, as
`Linger.App.AnswersTrue`: how a dismissal's record and a wait read it, what a wait and a kill
answer for every look, what a send answers of what it heard, what a visit does with a name's
record and the fields an ending shows. The
headlines it took the place of are derived here of any parts that meet it, and it is proved of
linger's own. -/

public section

namespace Linger.App

variable {V W : Type} {store : Session.Checkpoint.Store V} {I : Import.Importer W}
  {K : Client.Policy V} {outcomeFields : Session.Outcome → List (String × String)}
  {endingFields : Session.Ending → List (String × String)}
  {afterSave : List UInt8 → Option (List UInt8)}

/-- **`dismissal_happened`, which `answers_true` replaced**: of any parts whose answers are true, a
dismissal's record decodes back as one, a name that keeps it alone keeps nothing, since a kill
discarded what it kept, and a wait that reads what it keeps answers that no session has the
name. -/
theorem AnswersTrue.dismissal_happened
    (h : AnswersTrue store I K outcomeFields endingFields afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (pane : Bool) :
    (afterSave (store.writeRecord I.dismissal)).bind Session.Record.decode = some .dismissed ∧
      K.kept (afterSave (store.writeRecord I.dismissal)) false false pane = .nothing true ∧
      Wait.Next.told
          (K.wait deadline heldSince now
            (.recorded
              (K.kept (afterSave (store.writeRecord I.dismissal)) false false pane).answer)) =
        some .notFound := h.1 deadline heldSince now pane

/-- **`visit_result`, which `answers_true` replaced**: of any parts whose answers are true, a
watcher's visit shows a session, telling how its program ended when its record says, and discards
nothing; a writer's resumes a saved or running session, a name with no record and a session whose
program a signal ended or whose end linger did not see, and shows a program's exit and tells it,
which only a typist's then discards. -/
theorem AnswersTrue.visit_result (h : AnswersTrue store I K outcomeFields endingFields afterSave)
    (viewer : Visit.Viewer) (o : Session.Outcome) (n : UInt8) (seen : Option Session.Seen) :
    K.visit viewer (afterSave (store.writeRecord (.ended o))) =
        (if viewer = .watcher then [.show, .tell o]
        else
          if o.interrupts = true then [.resume]
          else if viewer = .typist then [.show, .tell o, .discard] else [.show, .tell o]) ∧
      K.visit viewer (afterSave (store.writeRecord (.saved n))) =
        (if viewer = .watcher then [.show] else [.resume]) ∧
      K.visit viewer (afterSave (store.writeRecord (.running seen))) =
        (if viewer = .watcher then [.show] else [.resume]) ∧
      K.visit viewer none = (if viewer = .watcher then [.show] else [.resume]) :=
  h.2.1 viewer o n seen

/-- **`wait_ending`, which `answers_true` replaced**: of any parts whose answers are true, a wait
answers an ending it hears or reads as that ending. -/
theorem AnswersTrue.wait_ending (h : AnswersTrue store I K outcomeFields endingFields afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (e : Session.Ending) :
    K.wait deadline heldSince now (.ended e) = .answer (.ended e) ∧
      K.wait deadline heldSince now (.recorded (some e)) = .answer (.ended e) :=
  h.2.2.1 deadline heldSince now e

/-- **`wait_held`, which `answers_true` replaced**: of any parts whose answers are true, a wait
fails exactly on an ending linger did not see or on a name held with no daemon answering for
`K.heldNameMs`, looks again on a held name while it may, and looks again, until its deadline, at a
name a daemon of another runtime directory holds. -/
theorem AnswersTrue.wait_held (h : AnswersTrue store I K outcomeFields endingFields afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard) :
    (Wait.Next.told (K.wait deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + K.heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + K.heldNameMs) →
        K.wait deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
      (heard = .elsewhere →
        (∀ due, deadline = some due → now < due) →
        K.wait deadline heldSince now heard = .again none) := h.2.2.2.1 deadline heldSince now heard

/-- **`kill_answers`, which `answers_true` replaced**: of any parts whose answers are true, a kill
answers done exactly when the session it asked gave the name up or its daemon says that its session
ended, and otherwise looks again, whatever the time, and what it says of a look is `Kill.says`. -/
theorem AnswersTrue.kill_answers (h : AnswersTrue store I K outcomeFields endingFields afterSave)
    (heard : Kill.Heard) :
    K.kill heard =
        (if heard = .free ∨ heard = .newer ∨ heard = .ended then .answer .done else .again) ∧
      ∀ name, K.killSays name heard = Kill.says name heard := h.2.2.2.2.1 heard

/-- **`endingFields_injective`, which `answers_true` replaced**: of any parts whose answers are
true, the fields of a program's ending are its outcome's, and distinct endings show distinct
fields. -/
theorem AnswersTrue.endingFields_injective
    (h : AnswersTrue store I K outcomeFields endingFields afterSave) :
    (∀ o, endingFields (.program o) = outcomeFields o) ∧
      ∀ e₁ e₂, endingFields e₁ = endingFields e₂ → e₁ = e₂ :=
  ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

end Linger.App

end

namespace Linger.App

/-! ## linger's answers -/

/-- **A dismissal's record decodes back as one, a name that keeps it alone keeps nothing, and a
wait that reads what it keeps answers that no session has the name**, whether or not the latest
tmux-resurrect save has a pane of the name, on a file system that keeps every record whole. -/
theorem dismissal_answer (afterSave : List UInt8 → Option (List UInt8))
    (kept : Session.Record.Kept afterSave) (deadline heldSince : Option Nat) (now : Nat)
    (pane : Bool) :
    (afterSave (Session.Record.encode Import.Resurrect.dismissal)).bind Session.Record.decode =
        some .dismissed ∧
      Kept.of (afterSave (Session.Record.encode Import.Resurrect.dismissal)) false false pane =
        .nothing true ∧
      Wait.Next.told
          (Wait.decide Wait.heldNameMs deadline heldSince now
            (.recorded
              (Kept.of (afterSave (Session.Record.encode Import.Resurrect.dismissal)) false false
                  pane).answer)) =
        some .notFound := by
  rw [kept]
  exact ⟨rfl, rfl, rfl⟩

/-- linger's answers are true, on a file system that keeps every record whole. -/
theorem answers_true_holds (afterSave : List UInt8 → Option (List UInt8))
    (kept : Session.Record.Kept afterSave) :
    AnswersTrue Session.store Import.impl client Session.outcomeFields Session.endingFields
      afterSave := by
  rw [AnswersTrue, client_wait, client_heldNameMs, client_kill, client_killSays, client_send,
    client_sendSays, client_unconnected, client_unconnectedSays, client_unsentSays, client_visit,
    client_kept]
  exact
    ⟨fun deadline heldSince now pane => by
      rw [Import.impl_dismissal]
      exact dismissal_answer afterSave kept deadline heldSince now pane, fun viewer o n seen => by
      rw [kept, kept, kept]
      exact
        ⟨Recovery.visit_ended viewer o, Recovery.visit_saved viewer n,
          Recovery.visit_running viewer seen, Recovery.visit_none viewer⟩,
      Wait.wait_ending, fun deadline heldSince now heard =>
      ⟨(Wait.wait_held deadline heldSince now heard).1,
        (Wait.wait_held deadline heldSince now heard).2, fun elsewhere early => by
        subst elsewhere
        exact Wait.wait_elsewhere deadline heldSince now early⟩,
      fun heard => ⟨Kill.kill_answers heard, fun _ => rfl⟩,
      ⟨Send.decide_answers.1, Send.decide_answers.2.1, Send.decide_answers.2.2.1,
        Send.decide_answers.2.2.2.1, Send.decide_answers.2.2.2.2.1, Send.decide_answers.2.2.2.2.2,
        fun _ _ _ => rfl⟩,
      ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, Session.endingFields_program, fun _ _ h =>
      Session.endingFields_injective h, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

end Linger.App
