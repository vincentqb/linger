module

public import Terminal.CoreCode.Vt
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Vt

/-! # Part 9 of `Challenge.lean`: the three field updates

The proofs of its headline theorems, that `Vt.Vt.withShape`, `Vt.Vt.withSavedOrigin` and
`Vt.Vt.withTitle` set only what they name, and of their kills. `Challenge.lean` states them, and
`Terminal.Solution` gathers every part for `lake comparator`. -/

public section

namespace Terminal

theorem shape_sets (v : Vt.Vt) (k : Fin 7) :
    Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
        Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
        Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
        (v.withShape k) ∧
      (v.withShape k).getModes = { v.getModes with cursorShape := k } ∧
      (v.withShape k).savedCursor = v.savedCursor ∧
      (v.withShape k).stashedCursor = v.stashedCursor :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem shape_sets_rejects_unset :
    ¬∀ (v : Vt.Vt) (k : Fin 7),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.unset v k) ∧
          (Vt.Ref.unset v k).getModes = { v.getModes with cursorShape := k } ∧
          (Vt.Ref.unset v k).savedCursor = v.savedCursor ∧
          (Vt.Ref.unset v k).stashedCursor = v.stashedCursor := by
  intro h
  exact absurd (congrArg (fun m => m.cursorShape) (h (Vt.Vt.init 1 1) 1).2.1) (by decide +kernel)

theorem shape_sets_rejects_reset :
    ¬∀ (v : Vt.Vt) (k : Fin 7),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k) ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k).getModes =
            { v.getModes with cursorShape := k } ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k).savedCursor =
            v.savedCursor ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k).stashedCursor =
            v.stashedCursor := by
  intro h
  exact absurd (h ((Vt.Vt.init 2 1).feed [0x41]) 0).1.2.2.2.2.1 (by decide +kernel)

theorem saved_origin_sets (v : Vt.Vt) (origin : Bool) :
    Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
        Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
        Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
        (v.withSavedOrigin origin) ∧
      (v.withSavedOrigin origin).getModes = v.getModes ∧
      (v.withSavedOrigin origin).savedCursor = Vt.Ref.Saved.plain origin v.savedCursor ∧
      (v.withSavedOrigin origin).stashedCursor =
        v.stashedCursor.map (Vt.Ref.Saved.plain origin) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  · simp only [Vt.stick, Vt.Vt.withSavedOrigin, Option.isSome_map]
  · show Option.map _ (Option.map _ v.altGrid) = Option.map _ (Option.map _ v.altGrid)
    cases v.altGrid <;> rfl

theorem saved_origin_sets_rejects_unset :
    ¬∀ (v : Vt.Vt) (origin : Bool),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.unset v origin) ∧
          (Vt.Ref.unset v origin).getModes = v.getModes ∧
          (Vt.Ref.unset v origin).savedCursor = Vt.Ref.Saved.plain origin v.savedCursor ∧
          (Vt.Ref.unset v origin).stashedCursor =
            v.stashedCursor.map (Vt.Ref.Saved.plain origin) := by
  intro h
  exact absurd (congrArg (fun s => s.origin) (h (Vt.Vt.init 1 1) true).2.2.1) (by decide +kernel)

theorem saved_origin_sets_rejects_reset :
    ¬∀ (v : Vt.Vt) (origin : Bool),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v origin) ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v origin).getModes =
            v.getModes ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v origin).savedCursor =
            Vt.Ref.Saved.plain origin v.savedCursor ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v
                origin).stashedCursor =
            v.stashedCursor.map (Vt.Ref.Saved.plain origin) := by
  intro h
  exact absurd (h ((Vt.Vt.init 2 1).feed [0x41]) false).1.2.2.2.2.1 (by decide +kernel)

theorem title_sets (v : Vt.Vt) (title : String) :
    Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
        Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
        Vt.Vt.historyEnds Vt.stick (fun _ => "") Vt.Vt.repeats Vt.Vt.atBoundary v
        (v.withTitle title) ∧
      (v.withTitle title).windowTitle = title ∧
      (v.withTitle title).getModes = v.getModes ∧
      (v.withTitle title).savedCursor = v.savedCursor ∧
      (v.withTitle title).stashedCursor = v.stashedCursor :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem title_sets_rejects_unset :
    ¬∀ (v : Vt.Vt) (title : String),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick (fun _ => "") Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.unset v title) ∧
          (Vt.Ref.unset v title).windowTitle = title ∧
          (Vt.Ref.unset v title).getModes = v.getModes ∧
          (Vt.Ref.unset v title).savedCursor = v.savedCursor ∧
          (Vt.Ref.unset v title).stashedCursor = v.stashedCursor := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) "a").2.1 (by decide +kernel)

theorem title_sets_rejects_reset :
    ¬∀ (v : Vt.Vt) (title : String),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick (fun _ => "") Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title) ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).windowTitle = title ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).getModes =
            v.getModes ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).savedCursor =
            v.savedCursor ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).stashedCursor =
            v.stashedCursor := by
  intro h
  exact absurd (h ((Vt.Vt.init 2 1).feed [0x41]) "").1.2.2.2.2.1 (by decide +kernel)

end Terminal
