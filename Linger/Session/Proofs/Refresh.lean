module

public import Linger.Session.CoreCode.Process
public import Linger.Session.WorldSpec
import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Refresh
import all Linger.Session.CoreCode.Sockets
import Linger.Session.Proofs.Process

public section

namespace Linger.Session

theorem pollTimeout_within (now d : Nat) (deadlines : List Nat) (held : d ∈ deadlines) :
    0 ≤ (pollTimeout now deadlines).toInt ∧
      (pollTimeout now deadlines).toInt ≤ ((d - now : Nat) : Int) := by
  unfold pollTimeout
  cases h : deadlines.min? with
  | none =>
    simp [List.min?_eq_none_iff] at h
    simp [h] at held
  | some m =>
    have le : m ≤ d := (List.le_min?_iff h).1 (Nat.le_refl m) d held
    have small : min (m - now) 2147483647 < 2 ^ 31 := by omega
    simp only [Option.map_some, Option.getD_some, Int32.toInt_ofNat_of_lt small]
    omega

theorem Refresh.outlasts_holds (removes : Nat → Cleaner.Entry → Bool)
    (ages : Cleaner.Ages removes) : Refresh.Outlasts removes process := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun now _ deadlines held => ?_, ?_⟩
  · exact pollTimeout_within now _ deadlines held
  · intro now e full young
    cases h : removes now e with
    | false => rfl
    | true =>
      rcases ages now e h with empty | aged
      · simp [full] at empty
      · simp only [process_refreshMs, refreshMs, Cleaner.leastAge] at young aged
        omega

end Linger.Session
