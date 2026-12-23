module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Kill
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Wait
import Linger.Import.CoreCode.Resurrect
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Process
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
  {K : Client.Policy V} {P : Session.Process}
  {outcomeFields : Session.Outcome → List (String × String)}
  {endingFields : Session.Ending → List (String × String)}
  {afterSave : List UInt8 → Option (List UInt8)}

/-- **`dismissal_happened`, which `answers_true` replaced**: of any parts whose answers are true, a
dismissal's record decodes back as one, a name that keeps it alone keeps nothing, since a kill
discarded what it kept, and a wait that reads what it keeps answers that no session has the
name. -/
theorem AnswersTrue.dismissal_happened
    (h : AnswersTrue store I K P outcomeFields endingFields afterSave)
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
theorem AnswersTrue.visit_result (h : AnswersTrue store I K P outcomeFields endingFields afterSave)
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
theorem AnswersTrue.wait_ending (h : AnswersTrue store I K P outcomeFields endingFields afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (e : Session.Ending) :
    K.wait deadline heldSince now (.ended e) = .answer (.ended e) ∧
      K.wait deadline heldSince now (.recorded (some e)) = .answer (.ended e) :=
  h.2.2.1 deadline heldSince now e

/-- **`wait_held`, which `answers_true` replaced**: of any parts whose answers are true, a wait
fails exactly on an ending linger did not see or on a name held with no daemon answering for
`K.heldNameMs`, looks again on a held name while it may, never fails while the path to the name's
release could still be running, and looks again, until its deadline, at a name a daemon of another
runtime directory holds. -/
theorem AnswersTrue.wait_held (h : AnswersTrue store I K P outcomeFields endingFields afterSave)
    (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard) :
    (Wait.Next.told (K.wait deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + K.heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + K.heldNameMs) →
        K.wait deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
      (heard = .held →
        ∀ since,
          heldSince = some since →
            now < since + Disk.path P .release →
            Wait.Next.told (K.wait deadline heldSince now heard) ≠ some .failed) ∧
      (heard = .elsewhere →
        (∀ due, deadline = some due → now < due) →
        K.wait deadline heldSince now heard = .again none) := h.2.2.2.1 deadline heldSince now heard

/-- **`kill_answers`, which `answers_true` replaced**: of any parts whose answers are true, a kill
answers done exactly when the session it asked gave the name up or its daemon says that its session
ended, not done or failed only once `K.heldNameMs` passed since its request was taken, looks again
until then, and answers nothing else while the path to the name's release could still be
running. -/
theorem AnswersTrue.kill_answers (h : AnswersTrue store I K P outcomeFields endingFields afterSave)
    (taken now : Nat) (heard : Kill.Heard) :
    (Kill.Next.told (K.kill taken now heard) = some .done ↔
        heard = .free ∨ heard = .newer ∨ heard = .ended) ∧
      (Kill.Next.told (K.kill taken now heard) = some .notDone ↔
        heard = .asked ∧ taken + K.heldNameMs ≤ now) ∧
      (Kill.Next.told (K.kill taken now heard) = some .failed ↔
        heard = .held ∧ taken + K.heldNameMs ≤ now) ∧
      (Kill.Next.told (K.kill taken now heard) = none ↔
        (heard = .asked ∨ heard = .held) ∧ now < taken + K.heldNameMs) ∧
      (now < taken + Disk.path P .release →
        Kill.Next.told (K.kill taken now heard) = some .done ∨
          Kill.Next.told (K.kill taken now heard) = none) := h.2.2.2.2.1 taken now heard

/-- **`endingFields_injective`, which `answers_true` replaced**: of any parts whose answers are
true, the fields of a program's ending are its outcome's, and distinct endings show distinct
fields. -/
theorem AnswersTrue.endingFields_injective
    (h : AnswersTrue store I K P outcomeFields endingFields afterSave) :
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

/-- **An ending daemon's longest path to its name's release fits `wait`'s and `kill`'s patience**:
the waits of its ending's signals, the fence that waits for its final screen, its drain and the
fence that waits for its last writes. -/
theorem release_covered : Disk.path Session.process .release ≤ Wait.heldNameMs := by decide

/-- **A wait never fails while the path to the name's release could still be running**, and it
fails exactly on an ending linger did not see or on a name held with no daemon answering for
`heldNameMs`, looking again on a held name while it may and, until its deadline, on a name a
daemon of another runtime directory holds. -/
theorem wait_patient (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard) :
    (Wait.Next.told (Wait.decide Wait.heldNameMs deadline heldSince now heard) = some .failed ↔
        heard = .ended (.program .unknown) ∨
          heard = .recorded (some (.program .unknown)) ∨
          heard = .held ∧ ∃ since, heldSince = some since ∧ since + Wait.heldNameMs ≤ now) ∧
      (heard = .held →
        (∀ due, deadline = some due → now < due) →
        (∀ since, heldSince = some since → now < since + Wait.heldNameMs) →
        Wait.decide Wait.heldNameMs deadline heldSince now heard =
          .again (some (heldSince.getD now))) ∧
      (heard = .held →
        ∀ since,
          heldSince = some since →
            now < since + Disk.path Session.process .release →
            Wait.Next.told (Wait.decide Wait.heldNameMs deadline heldSince now heard) ≠
              some .failed) ∧
      (heard = .elsewhere →
        (∀ due, deadline = some due → now < due) →
        Wait.decide Wait.heldNameMs deadline heldSince now heard = .again none) := by
  refine
    ⟨(Wait.wait_held deadline heldSince now heard).1,
      (Wait.wait_held deadline heldSince now heard).2, ?_, fun elsewhere early => by
      subst elsewhere
      exact Wait.wait_elsewhere deadline heldSince now early⟩
  intro held since named ending failed
  have := (Wait.wait_held deadline heldSince now heard).1.mp failed
  subst held
  rcases this with h | h | ⟨-, since', named', late⟩
  · cases h
  · cases h
  · rw [named] at named'
    cases named'
    have := release_covered
    omega

/-- linger's answers are true, on a file system that keeps every record whole. -/
theorem answers_true_holds (afterSave : List UInt8 → Option (List UInt8))
    (kept : Session.Record.Kept afterSave) :
    AnswersTrue Session.store Import.impl client Session.process Session.outcomeFields
      Session.endingFields afterSave := by
  rw [AnswersTrue, client_wait, client_heldNameMs, client_kill, client_send, client_sendSays,
    client_unconnected, client_unconnectedSays, client_unsentSays, client_visit, client_kept]
  exact
    ⟨fun deadline heldSince now pane => by
      rw [Import.impl_dismissal]
      exact dismissal_answer afterSave kept deadline heldSince now pane, fun viewer o n seen => by
      rw [kept, kept, kept]
      exact
        ⟨Recovery.visit_ended viewer o, Recovery.visit_saved viewer n,
          Recovery.visit_running viewer seen, Recovery.visit_none viewer⟩,
      Wait.wait_ending, wait_patient, fun taken now heard =>
      ⟨(Kill.kill_answers taken now heard).1, (Kill.kill_answers taken now heard).2.1,
        (Kill.kill_answers taken now heard).2.2.1, (Kill.kill_answers taken now heard).2.2.2,
        Kill.kill_patient taken now _ heard release_covered⟩,
      ⟨Send.decide_answers.1, Send.decide_answers.2.1, Send.decide_answers.2.2.1,
        Send.decide_answers.2.2.2.1, Send.decide_answers.2.2.2.2.1, Send.decide_answers.2.2.2.2.2,
        fun _ _ _ => rfl⟩,
      ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, Session.endingFields_program, fun _ _ h =>
      Session.endingFields_injective h, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

end Linger.App
