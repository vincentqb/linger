module

public import Linger.App.CoreSpec.Commands
import all Linger.App.CoreCode.Capture

/-! # What `capture` of a saved session waits on while it holds the name

The shell runs each step holding the name's locks exactly when `work` says it does, whatever the
plan; and the plan loads, renders and writes, in that order, loads holding the locks, and takes
no step holding them that waits on a party outside linger (`locks_to_read_holds`). What it shows
is the checkpoint when one loads, a read that failed showing that it could not be read, and
otherwise the final screen (`shows_exact`). -/

namespace Linger.App.Capture

/-- The phases run what `work` reads, from any steps gathered since an unmatched `acquire`. -/
theorem phasesFrom_work (held : Option (List Step)) (steps : List Step) :
    (phasesFrom held steps).flatMap Phase.work =
      ((held.map fun inside => inside.map (·, true)).getD []) ++ work steps held.isSome := by
  induction steps generalizing held with
  | nil => cases held <;> simp [phasesFrom, work, Phase.work]
  | cons step rest ih => cases step <;> cases held <;> simp [phasesFrom, work, Phase.work, ih]

/-- **The shell holds the locks exactly where `work` says.** -/
theorem phases_work (steps : List Step) : (phases steps).flatMap Phase.work = work steps false := by
  simpa [phases] using phasesFrom_work none steps

/-- **The locks are let go before the write.** -/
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

/-- **A capture holds the name's locks only to read** (`LocksToRead`): the shell holds them where
`work` says, and the plan lets them go before it writes. -/
theorem locks_to_read_holds : LocksToRead phases plan := ⟨phases_work, waits_unlocked⟩

/-- **A capture shows the checkpoint when one loads, and otherwise the final screen** its program
left: what it shows of what its reads of the name's checkpoint and of its final screen found, a
file that does not load showing that it is damaged, and one whose read failed that it could not
be read. -/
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
