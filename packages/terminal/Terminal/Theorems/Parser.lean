module

public import Terminal.CoreCode.Parser
public import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Parser
import all Terminal.Proofs.Parser

/-! # Part 8 of `Challenge.lean`: the parser alone

The proofs of its headline theorem, from `Vt.Parser.of_feed`, and of its kills. `Challenge.lean`
states them, and `Terminal.Solution` gathers every part for `lake comparator`. -/

public section

namespace Terminal

theorem parser_agrees (v : Vt.Vt) (chunks : List (List UInt8)) :
    (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).atBoundary =
        (chunks.foldl Vt.Vt.feed v).atBoundary ∧
      (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).windowTitle =
        (chunks.foldl Vt.Vt.feed v).windowTitle := by
  have same :
    ∀ w : Vt.Vt,
      chunks.foldl Vt.Parser.feed (Vt.Parser.of w) = Vt.Parser.of (chunks.foldl Vt.Vt.feed w) := by
    induction chunks with
    | nil => exact fun _ => rfl
    | cons c rest ih =>
      intro w
      rw [List.foldl_cons, List.foldl_cons, ← Vt.Parser.of_feed, ih]
  rw [same v]
  exact ⟨Vt.Parser.atBoundary_of _, Vt.Parser.windowTitle_of _⟩

theorem parser_agrees_rejects_oscless :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.oscless Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.oscless Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x07]]).2 (by decide +kernel)

theorem parser_agrees_rejects_undecoded :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.undecoded Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.undecoded Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) [[0xE2]]).1 (by decide +kernel)

theorem parser_agrees_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.unkept .endUnseen Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.unkept .endUnseen Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x1B, 0x5C]]).1 (by decide +kernel)

theorem parser_agrees_rejects_uncancelled :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.uncancelled Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.uncancelled Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x18]]).1 (by decide +kernel)

theorem parser_agrees_rejects_c1_dropped :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.c1Dropped Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.c1Dropped Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5B, 0x9C, 0x0A]]).1 (by decide +kernel)

theorem parser_agrees_rejects_link_titles :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.unkept .linkTitles Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.unkept .linkTitles Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5D, 0x38, 0x3B, 0x3B, 0x75, 0x07]]).2 (by decide +kernel)

theorem parser_agrees_rejects_ris_untitles :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.risUntitles Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.risUntitles Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x07], [0x1B, 0x63]]).2
      (by decide +kernel)

theorem parser_agrees_rejects_fresh :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.fresh (Vt.Parser.of (Vt.Vt.init 1 1)) Vt.Parser.feed)
                (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.fresh (Vt.Parser.of (Vt.Vt.init 1 1)) Vt.Parser.feed)
                (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) [[0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x07], []]).2 (by decide +kernel)

end Terminal
