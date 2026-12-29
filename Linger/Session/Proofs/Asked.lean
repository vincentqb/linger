module

public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec
import Linger.Session.CoreSpec.Wrong
import Os.WorldSpec
import Linger.Session.CoreCode.Process
import all Linger.Session.CoreCode.Start
import all Linger.Session.Proofs.Start
import all Terminal.CoreCode.Mediation

public section

namespace Linger.Session.Start

variable {P : Process}

theorem RunsWhatWasAsked.start_runs (h : RunsWhatWasAsked P)
    (start :
      String → String → Array String → List (List UInt8) → Spawn.Reset → Option Spawn.Started)
    (runs : Spawn.Runs start) (dir shell : String) (argv : List String) (envp : List (List UInt8))
    {program : Spawn.Started}
    (ok :
      start dir (P.programOf shell argv).1 (P.programOf shell argv).2 envp P.reset = some program) :
    program.argv = argv.headD shell :: argv.drop 1 ∧ program.dir = dir := by
  obtain ⟨hargv, hdir⟩ := runs _ _ _ _ _ _ ok
  rw [h.1] at hargv
  exact ⟨by simpa using hargv, hdir⟩

theorem RunsWhatWasAsked.start_clean (h : RunsWhatWasAsked P)
    (start :
      String → String → Array String → List (List UInt8) → Spawn.Reset → Option Spawn.Started)
    (clean : Spawn.Clean start) (dir shell : String) (argv : List String) (envp : List (List UInt8))
    {program : Spawn.Started}
    (ok :
      start dir (P.programOf shell argv).1 (P.programOf shell argv).2 envp P.reset = some program) :
    (∀ sig, program.ignored sig = false) ∧
      (∀ sig, program.blocked sig = false) ∧
      (∀ fd, program.descriptor fd = if fd < 3 then some .terminal else none) ∧
      program.hugePages = true := by
  obtain ⟨terminal, ignored, blocked, closed, huge⟩ := clean _ _ _ _ _ _ ok
  rw [h.2.1] at ignored blocked closed huge
  refine ⟨ignored rfl, blocked rfl, fun fd => ?_, huge rfl⟩
  by_cases low : fd < 3
  · rw [ite_eq_left low]
    exact terminal fd low
  · rw [ite_eq_right low]
    exact closed rfl fd (Nat.le_of_not_lt low)

theorem metadataOf_dirs (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ metadataOf name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ metadataOf name pid created cmd dir saved ↔
          saved = some d ∧ d ≠ dir := by
  refine ⟨by simp [metadataOf], fun d => ?_⟩
  cases saved with
  | none => simp [metadataOf]
  | some s =>
    by_cases same : s = dir
    · subst same
      simp [metadataOf]
    · simp [metadataOf, Option.filter, same]
      constructor
      · intro e
        subst e
        exact ⟨rfl, same⟩
      · rintro ⟨rfl, _⟩
        rfl

theorem RunsWhatWasAsked.metadata_dirs (h : RunsWhatWasAsked P) (name pid created cmd dir : String)
    (saved : Option String) :
    ("start_dir", dir) ∈ P.metadata name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ P.metadata name pid created cmd dir saved ↔
          saved = some d ∧ d ≠ dir := by
  rw [h.2.2.1]
  exact metadataOf_dirs name pid created cmd dir saved

end Linger.Session.Start

end

namespace Linger.Session.Start

theorem metadata_metadataOf (name pid created cmd dir : String) (saved : Option String) :
    metadata name pid created cmd dir saved = metadataOf name pid created cmd dir saved := by
  unfold metadata metadataOf
  cases saved with
  | none => rfl
  | some s =>
    by_cases same : s = dir
    · simp [same]
    · simp [same, Option.filter]

theorem digit_bytes (c : Char) (digit : c.isDigit = true) :
    String.utf8EncodeChar c = [c.val.toUInt8] ∧
      48 ≤ c.val.toUInt8.toNat ∧ c.val.toUInt8.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at digit
  obtain ⟨lo, hi⟩ := digit
  have lo' : 48 ≤ c.val.toNat := UInt32.le_iff_toNat_le.1 lo
  have hi' : c.val.toNat ≤ 57 := UInt32.le_iff_toNat_le.1 hi
  have small : c.val.toUInt8.toNat = c.val.toNat := by
    rw [UInt32.toNat_toUInt8]
    omega
  refine ⟨String.utf8EncodeChar_eq_singleton ?_, ?_, ?_⟩
  · have le : c.val ≤ UInt32.ofNatLT 127 (by decide) :=
      UInt32.le_iff_toNat_le.2
        (by
          rw [UInt32.toNat_ofNatLT]; omega)
    unfold Char.utf8Size
    simp only [le, ite_true]
  · rw [small]
    omega
  · rw [small]
    omega

theorem digits_bytes (n : Nat) :
    (toString n).toUTF8.data.toList = (Nat.toDigits 10 n).map fun c => c.val.toUInt8 := by
  rw [Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray, String.toByteArray_ofList,
    List.utf8Encode]
  show (Nat.toDigits 10 n).flatMap String.utf8EncodeChar = _
  have digits := fun c (h : c ∈ Nat.toDigits 10 n) =>
    (digit_bytes c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)).1
  generalize Nat.toDigits 10 n = l at digits
  induction l with
  | nil => rfl
  | cons c rest
    ih =>
    rw [List.flatMap_cons, digits c (by simp), ih (fun d h => digits d (by simp [h]))]
    rfl

theorem header_bytes (n : Nat) :
    (handedHeader n).toUTF8.data.toList =
      "linger-env 1 ".toUTF8.data.toList ++ (Nat.toDigits 10 n).map fun c => c.val.toUInt8 := by
  have text : handedHeader n = "linger-env 1 " ++ toString n := by
    simp only [handedHeader]
    rfl
  rw [text, String.toUTF8_eq_toByteArray, String.toByteArray_append, ByteArray.data_append,
    Array.toList_append, ← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray,
    digits_bytes]

theorem header_nul (n : Nat) : 0 ∉ (handedHeader n).toUTF8.data.toList := by
  rw [header_bytes]
  intro mem
  rcases List.mem_append.1 mem with lit | dig
  · revert lit
    decide
  · obtain ⟨c, hc, eq⟩ := List.mem_map.1 dig
    have := (digit_bytes c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)).2.1
    rw [eq] at this
    simp at this

theorem header_size (n : Nat) : (handedHeader n).toUTF8.size = 13 + (Nat.toDigits 10 n).length := by
  rw [← ByteArray.size_data, ← Array.length_toList, header_bytes, List.length_append,
    List.length_map]
  rfl

theorem header_ne_nil (n : Nat) : (handedHeader n).toUTF8.data.toList ≠ [] := by
  intro empty
  have := header_size n
  rw [← ByteArray.size_data, ← Array.length_toList, empty] at this
  rw [List.length_nil] at this
  omega

theorem nulEnded_ended (parts : List (List UInt8)) (part l rest : List UInt8) (clean : 0 ∉ l) :
    nulEnded parts part (l ++ 0 :: rest) = nulEnded ((part.reverse ++ l) :: parts) [] rest := by
  induction l generalizing part with
  | nil => simp [nulEnded]
  | cons b l ih =>
    have nz : b ≠ 0 := fun h => clean (h ▸ List.mem_cons_self)
    rw [List.cons_append, nulEnded]
    simp only [nz, ↓reduceIte]
    rw [ih (b :: part) (fun h => clean (List.mem_cons_of_mem _ h))]
    simp

theorem nulEnded_flat (parts : List (List UInt8)) (entries : List (List UInt8))
    (clean : Handable entries) :
    nulEnded parts [] (entries.flatMap (· ++ [0])) = some (parts.reverse ++ entries) := by
  induction entries generalizing parts with
  | nil => simp [nulEnded]
  | cons e rest
    ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      nulEnded_ended _ _ _ _ (clean e List.mem_cons_self),
      ih _ (fun x hx => clean x (List.mem_cons_of_mem _ hx))]
    simp

theorem nulEnded_some (parts : List (List UInt8)) (part l : List UInt8) (result : List (List UInt8))
    (ok : nulEnded parts part l = some result) :
    ∃ rest, result = parts.reverse ++ rest ∧ rest.flatMap (· ++ [0]) = part.reverse ++ l := by
  induction l generalizing parts part with
  | nil =>
    unfold nulEnded at ok
    split at ok
    · rename_i empty
      simp at ok empty
      subst empty
      exact ⟨[], by simp [ok], by simp⟩
    · simp at ok
  | cons b l ih =>
    unfold nulEnded at ok
    split at ok
    · rename_i zero
      obtain ⟨rest, eq, flat⟩ := ih _ _ ok
      refine ⟨part.reverse :: rest, by simp [eq], ?_⟩
      simp [List.flatMap_cons, flat, zero]
    · obtain ⟨rest, eq, flat⟩ := ih _ _ ok
      exact ⟨rest, eq, by simp [flat]⟩

theorem toByteArray_toList (bytes : ByteArray) : bytes.data.toList.toByteArray = bytes :=
  ByteArray.ext (by simp)

theorem takeEnvironment_handEnvironment (entries : List (List UInt8)) (clean : Handable entries) :
    takeEnvironment (handEnvironment entries) = some entries := by
  unfold takeEnvironment handEnvironment
  rw [List.toList_data_toByteArray, nulEnded_ended _ _ _ _ (header_nul _), nulEnded_flat _ _ clean]
  simp

theorem handEnvironment_takeEnvironment (bytes : ByteArray) (entries : List (List UInt8))
    (ok : takeEnvironment bytes = some entries) : handEnvironment entries = bytes := by
  unfold takeEnvironment at ok
  split at ok
  · rename_i header rest found
    split at ok
    · rename_i named
      simp at ok
      subst ok
      obtain ⟨parts, eq, flat⟩ := nulEnded_some _ _ _ _ found
      simp at eq
      subst eq
      unfold handEnvironment
      rw [← named, ← toByteArray_toList bytes]
      congr 1
      simpa [List.flatMap_cons] using flat
    · simp at ok
  · simp at ok

theorem handEnvironment_size (entries : List (List UInt8)) :
    (handEnvironment entries).size =
      (handedHeader entries.length).toUTF8.size + 1 + (entries.map (·.length + 1)).sum := by
  have flat :
    ∀ es : List (List UInt8), (es.flatMap (· ++ [0])).length = (es.map (·.length + 1)).sum := by
    intro es
    induction es with
    | nil => rfl
    | cons e rest ih =>
      simp [List.flatMap_cons, ih]; omega
  rw [handEnvironment, List.size_toByteArray, List.length_append, List.length_cons, flat, ←
    ByteArray.size_data, ← Array.length_toList]
  omega

theorem handEnvironment_fits (argv entries : List (List UInt8))
    (within : ((argv ++ entries).map (·.length + 1)).sum ≤ Os.Exec.argCap) :
    (handEnvironment entries).size ≤ handedCap := by
  have counted : ∀ es : List (List UInt8), es.length ≤ (es.map (·.length + 1)).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e rest ih =>
      simp; omega
  rw [List.map_append, List.sum_append] at within
  have entered := counted entries
  have digits :=
    (Nat.length_toDigits_le_iff (b := 10) (k := 7) (n := entries.length) (by decide) (by decide)).2
      (by
        simp only [Nat.reducePow, Os.Exec.argCap] at within ⊢; omega)
  rw [handEnvironment_size, header_size]
  simp only [Os.Exec.argCap, handedCap] at within ⊢
  omega

theorem handedStep_holds {held bytes : ByteArray} {seen : Option ByteArray}
    (step : handedStep held seen = .holds bytes) :
    held.size < bytes.size ∧ bytes.size ≤ handedCap := by
  cases seen with
  | none => simp [handedStep] at step
  | some chunk =>
    by_cases empty : chunk.size = 0
    · simp [handedStep, empty] at step
    · by_cases fits : held.size + chunk.size ≤ handedCap
      · simp only [handedStep, empty, fits, ↓reduceIte, Handed.holds.injEq] at step
        subst step
        rw [ByteArray.size_append]
        omega
      · simp [handedStep, empty, fits] at step

theorem polls_le (held : ByteArray) (seen : List (Option ByteArray))
    (fits : held.size ≤ handedCap) :
    Handed.polls handedStep held seen + held.size ≤ handedCap + 1 := by
  induction seen generalizing held with
  | nil =>
    simp only [Handed.polls]
    omega
  | cons s rest ih =>
    unfold Handed.polls
    split
    · rename_i bytes step
      have ⟨grew, capped⟩ := handedStep_holds step
      have := ih bytes capped
      omega
    · omega

theorem polls_capped (seen : List (Option ByteArray)) :
    Handed.polls handedStep ByteArray.empty seen ≤ handedCap + 1 := by
  have := polls_le ByteArray.empty seen (by simp [handedCap])
  omega

theorem polls_waiting (step : ByteArray → Option ByteArray → Handed)
    (waits : ∀ held, step held none = .holds held) (held : ByteArray) (k : Nat) :
    Handed.polls step held (List.replicate k none) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, Handed.polls, waits, ih]

theorem programEnv_length (version id notify : String) (command : List (List UInt8)) :
    (programEnv version id notify command).length = (command.filter (!replaced ·)).length + 6 := by
  simp [programEnv, sessionVars]

theorem takeEnvironment_empty : takeEnvironment ByteArray.empty = none := by
  simp [takeEnvironment, nulEnded]

theorem takeEnvironment_nul : takeEnvironment [0].toByteArray = none := by
  have read : nulEnded [] [] ([0].toByteArray).data.toList = some [[]] := by
    rw [List.toList_data_toByteArray]
    rfl
  unfold takeEnvironment
  rw [read]
  show (if ([] : List UInt8) = (handedHeader 0).toUTF8.data.toList then some [] else none) = none
  exact ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (header_ne_nil 0)))

theorem headless_nul : headless [0].toByteArray = some [] := by
  have read : nulEnded [] [] ([0].toByteArray).data.toList = some [[]] := by
    rw [List.toList_data_toByteArray]
    rfl
  unfold headless
  rw [read]
  rfl

theorem runs_what_was_asked_holds : RunsWhatWasAsked process :=
  ⟨programOf_exact, rfl, metadata_metadataOf, fun _ => rfl, rfl, rfl,
    takeEnvironment_handEnvironment, handEnvironment_takeEnvironment⟩

theorem programEnv_handable (version id notify : String) (entries : List (List UInt8))
    (clean : Handable entries) (cleanVersion : 0 ∉ version.toUTF8.data.toList)
    (cleanId : 0 ∉ id.toUTF8.data.toList) (cleanNotify : 0 ∉ notify.toUTF8.data.toList) :
    Handable (programEnv version id notify entries) := by
  intro entry mem
  rcases List.mem_append.1 mem with kept | set
  · exact clean entry (List.mem_filter.1 kept).1
  · obtain ⟨var, listed, rfl⟩ := List.mem_map.1 set
    simp only [sessionVars, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [entryOf, List.mem_append, List.mem_cons, not_or]
      refine ⟨?_, by decide, ?_⟩
    all_goals
      first
      | decide
      | assumption

theorem version_clean : 0 ∉ Terminal.Mediation.versionNumber.toUTF8.data.toList := by decide

theorem environment_exact_holds (listed : List (List UInt8) → List (List UInt8))
    (lists : Os.Env.Lists listed) :
    EnvironmentExact Terminal.Mediation.versionNumber listed process := by
  refine
    ⟨rfl, fun id notify entries clean cleanId cleanNotify => ?_,
      fun id notify entries clean cleanId cleanNotify => ?_⟩
  · exact lists _ (programEnv_handable _ _ _ _ clean version_clean cleanId cleanNotify)
  · show (takeEnvironment (handEnvironment entries)).map _ = _
    rw [takeEnvironment_handEnvironment _ clean, Option.map_some]
    exact
      congrArg some (lists _ (programEnv_handable _ _ _ _ clean version_clean cleanId cleanNotify))

end Linger.Session.Start
