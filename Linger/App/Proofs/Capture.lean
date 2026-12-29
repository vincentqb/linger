module

public import Linger.App.CoreSpec.Commands
import all Linger.App.CoreCode.Capture

namespace Linger.App.Capture

theorem phasesFrom_work (held : Option (List Step)) (steps : List Step) :
    (phasesFrom held steps).flatMap Phase.work =
      ((held.map fun inside => inside.map (·, true)).getD []) ++ work steps held.isSome := by
  induction steps generalizing held with
  | nil => cases held <;> simp [phasesFrom, work, Phase.work]
  | cons step rest ih => cases step <;> cases held <;> simp [phasesFrom, work, Phase.work, ih]

theorem phases_work (steps : List Step) : (phases steps).flatMap Phase.work = work steps false := by
  simpa [phases] using phasesFrom_work none steps

theorem waits_unlocked :
    (work plan false).map Prod.fst = [.load, .render, .write] ∧
      (.load, true) ∈ work plan false ∧
      ∀ step, (step, true) ∈ work plan false → step.waitsOutside = false := by
  refine ⟨by decide, by decide, fun step held => ?_⟩
  simp only [plan, work, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at held
  rcases held with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩ | h
  · rfl
  · rfl
  · cases h
  · exact h.elim

theorem locks_to_read_holds : LocksToRead phases plan := ⟨phases_work, waits_unlocked⟩

theorem shows_exact (saved final : Os.Found ByteArray) :
    shows saved final =
      match saved with
      | .found bytes =>
        ((Linger.Session.Checkpoint.loadBytes bytes).map fun c => Shown.screen c.vt).getD
          (.damaged .checkpoint)
      | .failed why => .unread .checkpoint why
      | .missing =>
        match final with
        | .found bytes =>
          ((Linger.Session.Checkpoint.loadBytes bytes).map fun c => Shown.screen c.vt).getD
            (.damaged .finalScreen)
        | .failed why => .unread .finalScreen why
        | .missing => .missing := by
  cases saved <;> cases final <;> rfl

end Linger.App.Capture
