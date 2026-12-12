module

public import Fuzzy.CoreCode
public import Fuzzy.CoreSpec.Wrong
import all Fuzzy.Proofs

/-! The fuzzy matcher's headline theorems, proved of the matcher: `lake comparator` checks that
these are exactly the statements of `Challenge.lean`. -/

public section

namespace Fuzzy

theorem align_exact (query target : String) :
    ((Fuzzy.align query target).isSome = true ↔
        (query.toList.map Char.toLower).Sublist (target.toList.map Char.toLower)) ∧
      ∀ a,
        Fuzzy.align query target = some a →
          a.marks.length = target.length ∧
            ((target.toList.zip a.marks).filterMap fun p =>
                if p.2 then some p.1.toLower else none) =
              query.toList.map Char.toLower :=
  ⟨Fuzzy.align_isSome_iff_sublist query target, fun a found =>
    ⟨Fuzzy.align_marks_length query target a found, Fuzzy.align_spells query target a found⟩⟩

theorem align_exact_rejects_none :
    ¬∀ (query target : String),
        (((fun (_ _ : String) => (none : Option Fuzzy.Alignment)) query target).isSome = true ↔
            (query.toList.map Char.toLower).Sublist (target.toList.map Char.toLower)) ∧
          ∀ a,
            (fun (_ _ : String) => (none : Option Fuzzy.Alignment)) query target = some a →
              a.marks.length = target.length ∧
                ((target.toList.zip a.marks).filterMap fun p =>
                    if p.2 then some p.1.toLower else none) =
                  query.toList.map Char.toLower := by
  intro h
  exact absurd ((h "" "").1.mpr (by simp)) (by simp)

theorem align_exact_rejects_overmarks :
    ¬∀ (query target : String),
        ((Fuzzy.overmarks Fuzzy.align query target).isSome = true ↔
            (query.toList.map Char.toLower).Sublist (target.toList.map Char.toLower)) ∧
          ∀ a,
            Fuzzy.overmarks Fuzzy.align query target = some a →
              a.marks.length = target.length ∧
                ((target.toList.zip a.marks).filterMap fun p =>
                    if p.2 then some p.1.toLower else none) =
                  query.toList.map Char.toLower := by
  intro h
  -- an empty query against an empty target, whose alignment it marks past the target's end
  obtain ⟨a, found⟩ :=
    Option.isSome_iff_exists.mp ((Fuzzy.align_isSome_iff_sublist "" "").mpr (by simp))
  have := ((h "" "").2 { a with marks := a.marks ++ [false] } (by simp [Fuzzy.overmarks, found])).1
  simp at this

theorem align_exact_rejects_unmarked :
    ¬∀ (query target : String),
        ((Fuzzy.unmarked Fuzzy.align query target).isSome = true ↔
            (query.toList.map Char.toLower).Sublist (target.toList.map Char.toLower)) ∧
          ∀ a,
            Fuzzy.unmarked Fuzzy.align query target = some a →
              a.marks.length = target.length ∧
                ((target.toList.zip a.marks).filterMap fun p =>
                    if p.2 then some p.1.toLower else none) =
                  query.toList.map Char.toLower := by
  intro h
  -- a query of one character against itself, whose alignment then marks nothing
  obtain ⟨a, found⟩ :=
    Option.isSome_iff_exists.mp ((Fuzzy.align_isSome_iff_sublist "a" "a").mpr (List.Sublist.refl _))
  have :=
    ((h "a" "a").2 { a with marks := a.marks.map fun _ => false }
        (by simp [Fuzzy.unmarked, found])).2
  simp only [List.zip_map_right, List.filterMap_map, Function.comp_def, Prod.map_snd] at this
  rw [List.filterMap_eq_nil_iff.mpr fun _ _ => by simp] at this
  simp at this

end Fuzzy
