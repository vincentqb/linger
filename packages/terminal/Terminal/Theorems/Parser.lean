module

public import Terminal.CoreCode.Parser
public import Terminal.CoreSpec.Modes
public import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Parser
import all Terminal.Proofs.Parser

/-! # Part 8 of `Challenge.lean`: the parser alone

The proofs of its headline theorems, from `Vt.Parser.of_feed`, and of their kills. `Challenge.lean`
states them, and `Terminal.Solution` gathers every part for `lake comparator`. -/

public section

namespace Terminal

theorem parser_agrees (v : Vt.Vt) (chunks : List (List UInt8)) :
    (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).atBoundary =
        (chunks.foldl Vt.Vt.feed v).atBoundary ∧
      (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).windowTitle =
        (chunks.foldl Vt.Vt.feed v).windowTitle := by
  rw [Vt.Parser.of_feeds]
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

theorem parser_key_modes (v : Vt.Vt) (chunks : List (List UInt8)) :
    (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).keyModes =
      (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  rw [Vt.Parser.of_feeds]
  exact Vt.Parser.keyModes_of _

theorem parser_key_modes_rejects_unrestored :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl
              (Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2004] 0x72).bytes [] Vt.Parser.feed)
              (Vt.Parser.of v)).keyModes =
          (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  intro h
  exact
    absurd
      (h (Vt.Vt.init 1 1)
        [(Vt.Ref.Seq.set .paste true).bytes, (Vt.Ref.Seq.save [2004]).bytes,
          (Vt.Ref.Seq.set .paste false).bytes, (Stream.Token.csi (some 0x3F) [2004] 0x72).bytes])
      (by decide +kernel)

theorem parser_key_modes_rejects_soft_kept :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr) [] Vt.Parser.feed)
              (Vt.Parser.of v)).keyModes =
          (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) [(Vt.Ref.Seq.set .keys true).bytes, (Vt.Ref.Seq.bytes .decstr)])
      (by decide +kernel)

theorem parser_key_modes_rejects_fresh :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.fresh (Vt.Parser.of (Vt.Vt.init 1 1)) Vt.Parser.feed)
              (Vt.Parser.of v)).keyModes =
          (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  intro h
  exact absurd (h (Vt.Vt.init 1 1) [(Vt.Ref.Seq.set .keys true).bytes, []]) (by decide +kernel)

end Terminal
