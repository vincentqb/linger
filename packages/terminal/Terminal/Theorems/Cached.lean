module

public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Replay
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Refit

/-! # Part 9 of `Challenge.lean`: the replay with a cache

The proofs of its headline theorem, from `Replay.nextWith_eq`, and of its kills. `Challenge.lean`
states them, and `Terminal.Solution` gathers every part for `lake comparator`. -/

public section

namespace Terminal

theorem replay_cached (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan) :
    Replay.nextWith cache budget p = Replay.next budget p := Replay.nextWith_eq cache budget p

theorem replay_cached_rejects_overrun :
    ¬∀ (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan),
        (fun (_ : Replay.Cache) (budget : Nat) (p : Replay.Plan) => Replay.next (budget + 1) p)
            cache budget p =
          Replay.next budget p := by
  intro h
  obtain ⟨p, hp⟩ := Replay.next_widens
  exact hp (h Replay.Cache.empty 1 p)

theorem replay_cached_rejects_stopped :
    ¬∀ (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan),
        (fun (_ : Replay.Cache) (_ : Nat) (_ : Replay.Plan) =>
              (none : Option (Render.Bytes × Replay.Plan)))
            cache budget p =
          Replay.next budget p := by
  intro h
  obtain ⟨p, hp⟩ := Replay.next_steps
  exact hp (h Replay.Cache.empty 1 p).symm

theorem replay_cached_rejects_cleared :
    ¬∀ (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan),
        Replay.nextWith cache budget p = Replay.clearingHistory Replay.next budget p := by
  intro h
  obtain ⟨p, hp⟩ := Replay.next_cleared
  exact hp ((Replay.nextWith_eq Replay.Cache.empty 4096 p).symm.trans (h Replay.Cache.empty 4096 p))

end Terminal
