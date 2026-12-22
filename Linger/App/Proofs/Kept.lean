module

public import Linger.App.CoreSpec.Commands
import all Linger.App.CoreSpec
import Linger.App.CoreCode.Client
import all Linger.App.CoreCode.Capture
import all Linger.App.CoreCode.Kill
import all Linger.App.CoreCode.Named
import all Linger.App.Proofs.Client
import Linger.Session.Proofs.Process
import all Linger.Session.Proofs.Start

/-! # What a name keeps, every command reads alike

linger's client reads what a name no daemon answers for keeps as `Kept.of` does and discards the
newest of it as `Kill.discard` says, and `ls NAME`, `wait`, `resume` and `capture` each act on
that reading as a kill would discard it (`App.KeptAlike`). Of any parts that meet it, a wait tells
that a signal saved a session only of a name whose save `resume` runs again
(`KeptAlike.saved_resumes`). -/

namespace Linger.App

/-- A name with a checkpoint keeps a session whose program ended unseen, or a save. -/
theorem Kept.of_checkpoint (record : Option (List UInt8)) (final pane : Bool) :
    (∃ outcome, Kept.of record true final pane = .unseen outcome) ∨
      ∃ signal, Kept.of record true final pane = .save signal := by
  simp only [Kept.of, ↓reduceIte]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- A name with a final screen and no checkpoint keeps that screen. -/
theorem Kept.of_final (record : Option (List UInt8)) (pane : Bool) :
    ∃ outcome, Kept.of record false true pane = .screen outcome := by
  simp only [Kept.of, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A name with neither a checkpoint nor a final screen keeps how a program ended, a pane, which
it keeps only of a pane the save has, or nothing. -/
theorem Kept.of_bare (record : Option (List UInt8)) (pane : Bool) :
    (∃ outcome, Kept.of record false false pane = .ending outcome) ∨
      (Kept.of record false false pane = .pane ∧ pane = true) ∨
      ∃ dismissed, Kept.of record false false pane = .nothing dismissed := by
  simp only [Kept.of, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inl ⟨_, rfl⟩
  · split
    · exact .inl ⟨_, rfl⟩
    · split
      · rename_i present
        exact .inr (.inl ⟨rfl, present⟩)
      · exact .inr (.inr ⟨_, rfl⟩)

/-- What a name keeps reads the latest tmux-resurrect save's pane only when it keeps nothing else,
so a reader that finds something else kept need not read the save. -/
theorem Kept.of_pane (record : Option (List UInt8)) (checkpoint final pane : Bool)
    (other : Kept.of record checkpoint final false ≠ .nothing false) :
    Kept.of record checkpoint final pane = Kept.of record checkpoint final false := by
  cases checkpoint
  · cases final
    · revert other
      simp only [Kept.of, Bool.false_eq_true, ↓reduceIte]
      cases record.bind Linger.Session.Record.decode with
      | none => cases record <;> cases pane <;> simp
      | some decoded => cases decoded <;> simp
    · rfl
  · rfl

/-- No program's ending answers that no session has the name. -/
theorem outcome_answer_ne_notFound (outcome : Session.Outcome) : outcome.answer ≠ .notFound := by
  cases outcome <;> simp [Session.Outcome.answer]

/-- linger's session process resumes a name no daemon answers for exactly when it has a
checkpoint. -/
theorem process_resumes_nobody (checkpoint : Bool) :
    Session.process.resumes .nobody checkpoint = .resume ↔ checkpoint = true := by
  rw [Session.process_resumes, Session.Start.resumePlan_resume_iff]
  simp

/-- **Every command reads what a name keeps alike, and a kill discards the newest of it**
(`kept_alike`): linger's client reads a name no daemon answers for as `Kept.of` does and discards
as `Kill.discard` says; linger's process resumes exactly a name with a checkpoint, a save or the
checkpoint of a session whose program ended unseen; a capture shows a screen exactly of a name
with a checkpoint or a final screen; a wait finds no session exactly of a name that keeps nothing
or a pane; and `ls NAME` of a name with neither a checkpoint nor a pane lists a row exactly of one
that keeps how a program ended. -/
theorem kept_alike_holds : KeptAlike client Session.process := by
  refine
    ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
      ?_, ?_, ?_, ?_⟩
  · intro record checkpoint final pane
    rw [process_resumes_nobody]
    cases checkpoint
    · cases final
      · rcases Kept.of_bare record pane with ⟨_, kept⟩ | ⟨kept, _⟩ | ⟨_, kept⟩ <;>
          simp [kept, Kill.discard]
      · obtain ⟨_, kept⟩ := Kept.of_final record pane
        simp [kept, Kill.discard]
    · rcases Kept.of_checkpoint record final pane with ⟨_, kept⟩ | ⟨_, kept⟩ <;>
        simp [kept, Kill.discard]
  · intro record saved final pane
    rcases saved with _ | bytes
    · rcases final with _ | bytes
      · have shown : Capture.shows .missing .missing = .missing := rfl
        simp only [client_shows, Os.Found.ofOption, Option.isSome_none, shown, true_iff]
        rcases Kept.of_bare record pane with ⟨_, kept⟩ | ⟨kept, _⟩ | ⟨_, kept⟩ <;>
          simp [kept, Kill.discard]
      · have shown : Capture.shows .missing (.found bytes) ≠ .missing := by
          simp only [Capture.shows]
          cases Session.Checkpoint.loadBytes bytes <;> simp
        obtain ⟨_, kept⟩ := Kept.of_final record pane
        simp [kept, Kill.discard, shown, Os.Found.ofOption]
    · have shown : ∀ final, Capture.shows (.found bytes) final ≠ .missing := by
        intro final
        simp only [Capture.shows]
        cases Session.Checkpoint.loadBytes bytes <;> simp
      simp only [Option.isSome_some]
      rcases Kept.of_checkpoint record final.isSome pane with ⟨_, kept⟩ | ⟨_, kept⟩ <;>
        simp [kept, Kill.discard, shown, Os.Found.ofOption]
  · intro record checkpoint final pane deadline heldSince now
    have told :
      ∀ answer : Option Session.Ending,
        Wait.Next.told (Wait.decide Wait.heldNameMs deadline heldSince now (.recorded answer)) =
          some
            (match answer with
            | none => .notFound
            | some ending => ending.answer) := by
      intro answer
      cases answer <;> rfl
    simp only [client_wait, client_kept, client_discard]
    rw [told]
    cases checkpoint
    · cases final
      · rcases Kept.of_bare record pane with ⟨_, kept⟩ | ⟨kept, _⟩ | ⟨dismissed, kept⟩
        · simp [kept, Kept.answer, Kill.discard, Session.Ending.answer, outcome_answer_ne_notFound]
        · simp [kept, Kept.answer, Kill.discard]
        · cases dismissed <;> simp [kept, Kept.answer, Kill.discard, Session.Ending.answer]
      · obtain ⟨_, kept⟩ := Kept.of_final record pane
        simp [kept, Kept.answer, Kill.discard, Session.Ending.answer, outcome_answer_ne_notFound]
    · rcases Kept.of_checkpoint record final pane with ⟨_, kept⟩ | ⟨signal, kept⟩
      · simp [kept, Kept.answer, Kill.discard, Session.Ending.answer, outcome_answer_ne_notFound]
      · cases signal <;>
          simp [kept, Kept.answer, Kill.discard, Session.Ending.answer, Session.Outcome.answer]
  · intro name record final
    simp only [client_named, client_kept, client_discard]
    cases final
    · rcases Kept.of_bare record false with ⟨_, kept⟩ | ⟨_, present⟩ | ⟨dismissed, kept⟩
      · simp [kept, Kept.answer, Kill.discard, Named.decide]
      · exact absurd present (by decide)
      · cases dismissed <;> simp [kept, Kept.answer, Kill.discard, Named.decide]
    · obtain ⟨_, kept⟩ := Kept.of_final record false
      simp [kept, Kept.answer, Kill.discard, Named.decide]

/-- **A wait tells that a signal saved a session only of a name whose save `resume` runs again**:
of any parts that meet `kept_alike`, a name no daemon answers for whose files say that a signal
saved its session has a checkpoint, which `resume` runs. -/
theorem KeptAlike.saved_resumes {V : Type} {K : Client.Policy V} {P : Session.Process}
    (h : KeptAlike K P) (record : Option (List UInt8)) (checkpoint final pane : Bool)
    (signal : UInt8) (saved : (K.kept record checkpoint final pane).answer = some (.saved signal)) :
    P.resumes .nobody checkpoint = .resume := by
  obtain ⟨kept, save, -, -, -, -, -, resumes, -⟩ := h
  refine (resumes record checkpoint final pane).2 (.inl ?_)
  rw [kept] at saved ⊢
  generalize Kept.of record checkpoint final pane = held at saved ⊢
  cases held with
  | save given => exact save given
  | unseen _ => simp [Kept.answer] at saved
  | screen _ => simp [Kept.answer] at saved
  | ending _ => simp [Kept.answer] at saved
  | pane => simp [Kept.answer] at saved
  | nothing dismissed => cases dismissed <;> simp [Kept.answer] at saved

end Linger.App
