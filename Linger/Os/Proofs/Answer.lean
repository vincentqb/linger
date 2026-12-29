module

public import Linger.Os.CoreSpec
import all Linger.Os.CoreSpec
import all Linger.Os.CoreCode.Answer

namespace Linger.Os.Answer

theorem code_documented (status : UInt32) (signal : UInt8) :
    code .done = 0 ∧
      code .notDone = 1 ∧
      code .usage = 2 ∧
      code .timedOut = 124 ∧
      code .failed = 125 ∧
      code .cannotRun = 126 ∧
      code .notFound = 127 ∧
      code .cancelled = 130 ∧
      code (.stopped signal) = 128 + signal.toUInt32 ∧
      code (.saved signal) = 128 + signal.toUInt32 ∧ code (.program status) = status := by
  simp [code]

theorem listed_once : listed.Nodup ∧ ∀ a, a ∈ listed ↔ a.Own := by
  refine ⟨by decide, fun a => ?_⟩
  cases a <;> simp [listed, Answer.Own]

theorem listed_codes_nodup : (listed.map code).Nodup := by decide

theorem code_eq_standard (a : Answer) : a.code = a.standard := by cases a <;> rfl

theorem standard_ofCode (status : UInt32) : (ofCode status).standard = status := by
  unfold ofCode
  cases h : listed.find? (·.standard == status) with
  | none => rfl
  | some a => simpa using List.find?_some h

theorem code_ofCode (status : UInt32) : (ofCode status).code = status := by
  rw [code_eq_standard, standard_ofCode]

theorem ofCode_code (a : Answer) (own : a.Own) : ofCode a.code = a := by
  cases a <;>
    first
    | rfl
    | exact absurd own (by simp [Answer.Own])

end Linger.Os.Answer
