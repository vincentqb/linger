module

import all Linger.Display.CoreCode.Title
import Linger.Display.CoreSpec
import Terminal.Proofs.Title

namespace Linger.Display.Title

open Linger.Target

theorem compose_quiet (session : String) (capacity : Nat) :
    compose session "" "" capacity = Name.shown session := by
  have ht (n : Nat) : (("".take n).copy.map Linger.Display.drawnChar) = "" := by
    apply String.toList_injective
    simp
  simp [compose, ht]

theorem compose_parts (session application summary : String) (capacity : Nat) :
    let suffix := if summary.isEmpty then "" else " · " ++ summary
    let clipped :=
      (application.take (capacity - (Name.shown session).length - suffix.length - 3)).copy.map
        Linger.Display.drawnChar
    compose session application summary capacity =
      String.intercalate " · " (Name.shown session :: [clipped, summary].filter (!·.isEmpty)) := by
  dsimp only [compose]
  generalize
    (application.take
          (capacity - (Name.shown session).length -
            (if summary.isEmpty then "" else " · " ++ summary).length -
            3)).copy.map
      Linger.Display.drawnChar =
    clipped
  cases hc : clipped.isEmpty <;> cases hs : summary.isEmpty <;> simp [hc, hs, String.append_assoc]

/-- Empty or fully clipped application titles leave no dangling separator. -/
theorem compose_context (session application : String) (capacity : Nat) :
    let clipped :=
      (application.take (capacity - (Name.shown session).length - 3)).copy.map
        Linger.Display.drawnChar
    compose session application "" capacity =
      if clipped.isEmpty then Name.shown session else Name.shown session ++ " · " ++ clipped := by
  dsimp only
  unfold compose
  simp only [show ("".isEmpty) = true from rfl, ite_true, String.length_empty, Nat.sub_zero,
    String.append_empty]
  generalize
    (application.take (capacity - (Name.shown session).length - 3)).copy.map
      Linger.Display.drawnChar =
    clipped
  cases clipped.isEmpty <;> simp [String.append_assoc]

/-- Attention receives its space before the application title is clipped,
then appends to the context. No attention means no reserved separator. -/
theorem compose_attention_last (session application summary : String) (capacity : Nat) :
    let suffix := if summary.isEmpty then "" else " · " ++ summary
    compose session application summary capacity =
      compose session application "" (capacity - suffix.length) ++ suffix := by
  dsimp only
  unfold compose
  simp only [show ("".isEmpty) = true from rfl, ite_true, String.length_empty, Nat.sub_zero,
    String.append_empty]
  rw [Nat.sub_right_comm capacity _ (Name.shown session).length]

/-- If the session and attention fit, application text cannot overflow the
encoder's budget. This also covers budgets that leave no room for a separator. -/
theorem compose_bound (session application summary : String) (capacity : Nat)
    (h :
      (Name.shown session).length + (if summary.isEmpty then "" else " · " ++ summary).length ≤
        capacity) :
    (compose session application summary capacity).length ≤ capacity := by
  let suffix := if summary.isEmpty then "" else " · " ++ summary
  let clipped :=
    (application.take (capacity - (Name.shown session).length - suffix.length - 3)).copy.map
      Linger.Display.drawnChar
  have hb : clipped.length ≤ capacity - (Name.shown session).length - suffix.length - 3 := by
    dsimp only [clipped]
    rw [String.length_map, ← String.length_toList, String.toList_copy_take]
    exact List.length_take_le _ _
  change (Name.shown session).length + suffix.length ≤ capacity at h
  change
    (Name.shown session ++ (if clipped.isEmpty then "" else " · " ++ clipped) ++ suffix).length ≤
      capacity
  by_cases he : clipped.isEmpty
  · simpa [he] using h
  · have hn : clipped ≠ "" := by simpa only [String.isEmpty_iff] using he
    have hp : clipped.length ≠ 0 := fun hz => hn (String.length_eq_zero_iff.mp hz)
    simp only [ite_eq_right he, String.length_append]
    change (Name.shown session).length + (3 + clipped.length) + suffix.length ≤ capacity
    omega

/-- The actual OSC payload retains the attention suffix, including when the
application is arbitrarily long. Controls still pass through the safe encoder. -/
theorem compose_payload_attention_last (session application summary : String)
    (hs : summary.isEmpty = false)
    (h : (Name.shown session).length + (" · " ++ summary).length ≤ Terminal.Title.maxChars) :
    Terminal.Title.payload (compose session application summary Terminal.Title.maxChars) =
      Terminal.Title.payload
          (compose session application "" (Terminal.Title.maxChars - (" · " ++ summary).length)) ++
        Terminal.Title.payload (" · " ++ summary) := by
  have hb :=
    compose_bound session application summary Terminal.Title.maxChars (by simpa [hs] using h)
  rw [compose_attention_last] at hb ⊢
  simp only [hs, Bool.false_eq_true, ite_false] at hb ⊢
  apply Terminal.Title.payload_append
  simpa only [String.length_append] using hb

/-- A string's first `n` characters, copied, are the string of its first `n` characters. -/
theorem copy_take (s : String) (n : Nat) : (s.take n).copy = String.ofList (s.toList.take n) := by
  apply String.toList_inj.mp
  rw [String.toList_copy_take, String.toList_ofList]

/-- A string of characters, each mapped, is the string of the mapped characters. -/
theorem map_ofList (f : Char → Char) (cs : List Char) :
    (String.ofList cs).map f = String.ofList (cs.map f) := by
  apply String.toList_inj.mp
  rw [String.toList_map, String.toList_ofList, String.toList_ofList]

/-- A name as a title shows it holds no bidirectional control: it shows each as `_`. -/
theorem shown_bidi (session : String) :
    ∀ c ∈ (Name.shown session).toList, Name.bidiControl c = false := by
  intro c hc
  simp only [Name.shown, String.toList_ofList, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  split
  · rename_i h
    cases hb : Name.bidiControl d
    · rfl
    · exfalso
      have ht : Name.textChar d = false := by simp [Name.textChar, hb]
      have hat : d ≠ '@' := by
        rintro rfl
        exact absurd hb (by decide)
      simp [ht, hat] at h
  · decide

/-- A character as linger draws it is no bidirectional control. -/
theorem drawnChar_bidi (c : Char) : Name.bidiControl (Linger.Display.drawnChar c) = false := by
  unfold Linger.Display.drawnChar
  split
  · decide
  · rename_i h
    simpa using h

theorem mem_ite_toList {p : Prop} [Decidable p] {a b : String} {c : Char}
    (h : c ∈ (if p then a else b).toList) : c ∈ a.toList ∨ c ∈ b.toList := by
  split at h
  · exact .inl h
  · exact .inr h

/-- **A title linger composes holds no bidirectional control when its summary holds none**: the
name shows each as `_`, and the application's title each as U+FFFD. -/
theorem compose_bidi (session application summary : String) (capacity : Nat)
    (free : ∀ c ∈ summary.toList, Name.bidiControl c = false) :
    ∀ c ∈ (compose session application summary capacity).toList, Name.bidiControl c = false := by
  have hsep : ∀ c ∈ " · ".toList, Name.bidiControl c = false := by decide
  intro c hc
  simp only [compose, String.toList_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact shown_bidi session c hc
  · rcases mem_ite_toList hc with hc | hc
    · simp at hc
    · rw [String.toList_append, List.mem_append, String.toList_map] at hc
      rcases hc with hc | hc
      · exact hsep c hc
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact drawnChar_bidi d
  · rcases mem_ite_toList hc with hc | hc
    · simp at hc
    · rw [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · exact hsep c hc
      · exact free c hc

/-- **A title is the one the specification states** (`composed`): the session's name as a title
shows it, then as much of the application's title as leaves room for the summary, each
bidirectional control as U+FFFD, then the summary. -/
theorem compose_eq (session application summary : String) (capacity : Nat) :
    compose session application summary capacity =
      composed session application summary capacity := by
  unfold compose composed
  simp only [copy_take, map_ofList]

end Linger.Display.Title
