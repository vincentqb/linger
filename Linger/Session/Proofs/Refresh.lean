module

public import Linger.Session.CoreCode.Process
public import Linger.Session.WorldSpec
import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Refresh
import all Linger.Session.CoreCode.Sockets
import Linger.Session.Proofs.Process

/-! # A live daemon's files outlast the cleaners of shared directories

linger's session process refreshes the times of its daemon's sockets and locks, the files
`Refresh.filesOf` lists, in its first poll round and then once `refreshMs`, an hour, has passed
since the last (`refreshDue`); its poll waits no longer than until any deadline it holds, the next
refresh's among them (`pollTimeout_within`); and a cleaner `Cleaner.Ages` admits, which takes only
what has aged six hours, takes nothing refreshed within the hour and the second whole seconds may
lose (`Refresh.outlasts_holds`). -/

public section

namespace Linger.Session

/-- A daemon's poll waits, and no longer than until any deadline it holds: of deadlines that hold
`d`, `pollTimeout` waits no less than nothing and no longer than until `d`. -/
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

/-- **linger's daemon keeps fresh what it keeps where a cleaner may clean**, as
`files_outlast_cleaners` states it: it refreshes the times of the files `Refresh.filesOf` lists,
in its first round and then every hour, its poll never sleeps past the next refresh
(`pollTimeout_within`), and a cleaner `Cleaner.Ages` admits, which takes only what has aged six
hours, takes nothing refreshed within the hour. -/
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
