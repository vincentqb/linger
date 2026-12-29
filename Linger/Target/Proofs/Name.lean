module

public import Linger.Target.CoreCode.Name
public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
import all Linger.Target.CoreCode.Name
import all Linger.Target.CoreCode.Remote

public section

namespace Linger.Target.Name

theorem defaultName_canonical : defaultName = "main" ∧ sanitize defaultName = defaultName := by
  decide

theorem okChar_no_slash (c : Char) (h : okChar c = true) : c ≠ '/' := by
  rintro rfl
  simp [okChar] at h

theorem okChar_no_nul (c : Char) (h : okChar c = true) : c ≠ '\x00' := by
  rintro rfl
  simp [okChar] at h

theorem okChar_no_at (c : Char) (h : okChar c = true) : c ≠ '@' := by
  rintro rfl
  simp [okChar] at h

theorem mapChar_ok (c : Char) : okChar (if okChar c then c else '_') = true := by
  by_cases h : okChar c <;> simp [h]; decide

theorem sanitize_valid (s : String) : Valid (sanitize s) := by
  unfold sanitize Valid
  simp only [String.toList_ofList]
  split
  · simp [maxLen, okChar]
  · grind [mapChar_ok, List.length_map, List.length_take, okChar]

theorem sanitize_eq_self_of_valid (s : String) (h : Valid s) : sanitize s = s := by
  obtain ⟨hne, hlen, hok, hhead⟩ := h
  have hm : s.toList.map (fun c => if okChar c then c else '_') = s.toList := by
    calc
      _ = s.toList.map id := List.map_congr_left (fun c hc => by simp [hok c hc])
      _ = _ := List.map_id s.toList
  unfold sanitize
  rw [List.take_of_length_le hlen, hm]
  cases hs : s.toList with
  | nil => simp [hs] at hne
  | cons c cs =>
    have hdot : c ≠ '.' := by simpa [hs] using hhead
    simp [hdot, ← hs]

theorem sanitize_eq_self_iff (s : String) : sanitize s = s ↔ Valid s := by
  constructor
  · intro h
    rw [← h]
    exact sanitize_valid s
  · exact sanitize_eq_self_of_valid s

theorem check_eq_some_iff (s result : String) : check s = some result ↔ result = s ∧ Valid s := by
  simp only [check, impl, exactKey]
  split
  · rename_i h
    have valid : Valid s := (sanitize_eq_self_iff s).mp (by simpa using h)
    simp [valid, eq_comm]
  · rename_i h
    have invalid : ¬Valid s := by simpa [sanitize_eq_self_iff] using h
    simp [invalid]

theorem check_no_alias {a b name : String}
    (ha : check a = some name) (hb : check b = some name) : a = b :=
  ((check_eq_some_iff a name).mp ha).1.symm.trans ((check_eq_some_iff b name).mp hb).1

theorem sanitize_idempotent (s : String) : sanitize (sanitize s) = sanitize s :=
  sanitize_eq_self_of_valid _ (sanitize_valid s)

theorem sanitize_no_escape (s : String) : ∀ c ∈ (sanitize s).toList, c ≠ '/' ∧ c ≠ '\x00' := by
  intro c hc
  obtain ⟨-, -, hok, -⟩ := sanitize_valid s
  exact ⟨okChar_no_slash c (hok c hc), okChar_no_nul c (hok c hc)⟩

theorem sanitize_no_at (s : String) : ∀ c ∈ (sanitize s).toList, c ≠ '@' := by
  intro c hc
  obtain ⟨-, -, hok, -⟩ := sanitize_valid s
  exact okChar_no_at c (hok c hc)

theorem sanitize_length_le (s : String) : (sanitize s).toList.length ≤ maxLen :=
  (sanitize_valid s).2.1

theorem usable_iff (s : String) : usable s = true ↔ Usable s := by
  simp [usable, Usable, List.all_eq_true, and_assoc]

theorem check_isSome_iff (s : String) : (check s).isSome = true ↔ Valid s := by
  cases h : check s with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro v
    have := (check_eq_some_iff s s).mpr ⟨rfl, v⟩
    rw [h] at this
    cases this
  | some r => simpa using ((check_eq_some_iff s r).mp h).2

theorem accept_eq_some_iff (s result : String) :
    accept s = some result ↔ result = s ∧ Accepted s := by
  have exact : accept s = if usable s || (check s).isSome then some s else none := rfl
  rw [exact]
  unfold Accepted
  rw [← usable_iff, ← check_isSome_iff]
  constructor
  · intro h
    split at h
    · rename_i ok
      exact ⟨(Option.some.inj h).symm, by simpa using ok⟩
    · cases h
  · rintro ⟨rfl, h⟩
    have ok : (usable result || (check result).isSome) = true := by simpa using h
    simp only [ok, ↓reduceIte]

theorem freshName_eq_some_iff (s result : String) :
    freshName s = some result ↔ result = s ∧ Usable s := by
  unfold freshName
  rw [← usable_iff]
  by_cases clean : usable s = true
  · simp [clean, eq_comm]
  · simp [clean]

theorem accept_eq_accepting : accept = accepting := by
  funext s
  unfold accepting
  split
  next h => exact (accept_eq_some_iff s s).mpr ⟨rfl, h⟩
  next h =>
    cases taken : accept s with
    | none => rfl
    | some r => exact absurd ((accept_eq_some_iff s r).mp taken).2 h

theorem accepted_no_at (s : String) (h : Accepted s) : ∀ c ∈ s.toList, c ≠ '@' := by
  intro c hc heq
  subst heq
  rcases h with h | h
  · have := h.2.2.1 '@' hc
    simp [textChar, bidiControl] at this
  · exact okChar_no_at '@' (h.2.2.1 '@' hc) rfl

end Linger.Target.Name
