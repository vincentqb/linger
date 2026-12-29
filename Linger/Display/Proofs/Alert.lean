module

import all Linger.Display.CoreCode.Alert
import all Linger.Display.Proofs.Clean
import all Terminal.CoreCode.Title
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Title

namespace Linger.Display.Alert

theorem mem_announce (since : Nat) (known : List (String × Nat))
    (current : List (String × Option Nat)) (own name : String) :
    name ∈ announce since known current own ↔
      name ≠ own ∧
        ∃ start,
          (name, some start) ∈ current ∧
            since < start ∧ ∀ before, (name, before) ∈ known → before < start := by
  simp only [announce, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨n, _ | began⟩, ⟨mem, p⟩, rfl⟩
    · simp at p
    · simp only [Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true] at p
      obtain ⟨other, lt, newer⟩ := p
      exact ⟨other, began, mem, lt, fun before knew => (newer _ knew).resolve_left (by simp)⟩
  · rintro ⟨other, began, mem, lt, newer⟩
    refine ⟨(name, some began), ⟨mem, ?_⟩, rfl⟩
    simp only [Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨other, lt, fun ⟨k, t⟩ knew => ?_⟩
    by_cases same : k = name
    · subst same
      exact Or.inr (newer t knew)
    · exact Or.inl same

theorem announce_nodup (since : Nat) (known : List (String × Nat))
    (current : List (String × Option Nat)) (own : String) (distinct : (current.map (·.1)).Nodup) :
    (announce since known current own).Nodup := (List.filter_sublist.map _).nodup distinct

theorem announce_sublist (since : Nat) (known : List (String × Nat))
    (current : List (String × Option Nat)) (own : String) :
    (announce since known current own).Sublist (current.map (·.1)) := List.filter_sublist.map _

theorem known_length (before : List (String × Nat)) (current : List (String × Option Nat)) :
    (known before current).length ≤ current.length := List.length_filterMap_le _ _

theorem notification_drawn (name notice : String) : Drawn (notification name notice) := by
  refine drawn_piece ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact drawnChar_printable (Terminal.Title.payload_safe _ d hd)
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    exact drawnChar_bidi d

theorem notification_clean (name notice : String) : Clean (notification name notice) :=
  (notification_drawn name notice).clean

theorem notification_eq (name notice : String) :
    notification name notice = (Piece.notify (noticeText name notice)).bytes := by
  simp only [notification, text, noticeText, Terminal.Title.payload_shown]

end Linger.Display.Alert
