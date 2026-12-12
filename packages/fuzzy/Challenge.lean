module

public import Fuzzy.CoreSpec
public import Fuzzy.CoreSpec.Wrong
meta import SoftwareChallenge

public section

def Fuzzy.align : String → String → Option Fuzzy.Alignment := sorry

namespace Fuzzy

theorem align_exact (query target : String) :
    ((Fuzzy.align query target).isSome = true ↔
        (query.toList.map Char.toLower).Sublist (target.toList.map Char.toLower)) ∧
      ∀ a,
        Fuzzy.align query target = some a →
          a.marks.length = target.length ∧
            ((target.toList.zip a.marks).filterMap fun p =>
                if p.2 then some p.1.toLower else none) =
              query.toList.map Char.toLower := by
  sorry

@[kills align_exact]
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
  sorry

@[kills align_exact]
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
  sorry

@[kills align_exact]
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
  sorry

end Fuzzy
