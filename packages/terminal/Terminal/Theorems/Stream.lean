module

public import Terminal.CoreCode.Mediation
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
public import Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Cut
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Unfinished
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Shows
import all Terminal.Proofs.Later
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Title
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Controls
import all Terminal.Proofs.Decode
import all Terminal.Proofs.Held
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Lockstep
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden
import all Terminal.Proofs.SyncReport
import all Terminal.Proofs.Clips

/-! # Part 6 of `Challenge.lean`: the stream's tokens

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem title_source (v : Vt.Vt) (ts : List Stream.Token) (between : v.atBoundary = true)
    (ok : ∀ t ∈ ts, t.Ok) :
    (v.feed (ts.flatMap Stream.Token.bytes)).windowTitle =
        ts.foldl Stream.Token.retitle v.windowTitle ∧
      (v.feed (ts.flatMap Stream.Token.bytes)).atBoundary = true :=
  Mediation.title_sent between ts ok

theorem title_source_rejects_icon :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Stream.iconAsTitle Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Stream.iconAsTitle Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  -- OSC 1 names the icon; taken for the title, it sets one
  intro h
  have :=
    (h (Vt.Vt.init 2 1) [.osc [0x31, 0x3B, 0x78] false] (by decide +kernel)
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd this (by decide +kernel)

theorem title_source_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  intro h
  -- an empty APC string, whose ST the wrong emulator leaves without its backslash
  have boundary :=
    (h (Vt.Vt.init 2 1) [.str 0x5F []] (by decide +kernel)
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2
  exact absurd boundary (by decide +kernel)

theorem title_source_rejects_reset_clears :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Vt.Ref.readsAs [0x1B, 0x63] ([0x1B, 0x63] ++ [0x1B, 0x5D, 0x32, 0x3B, 0x07]) Vt.Vt.feed)
                  v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Vt.Ref.readsAs [0x1B, 0x63] ([0x1B, 0x63] ++ [0x1B, 0x5D, 0x32, 0x3B, 0x07])
                    Vt.Vt.feed)
                  v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  intro h
  -- a titled terminal, whose title RIS keeps and a RIS that also clears it loses
  have :=
    (h ((Vt.Vt.init 2 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) [.esc 0x63] (by decide +kernel)
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd this (by decide +kernel)

theorem title_cut (v : Vt.Vt) (between : v.atBoundary = true) (both st : Bool) (title : String)
    (plain : ∀ c ∈ title.toList, Vt.Ref.titleStop c = false) :
    (v.feed
          (Stream.Token.osc ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
              st).bytes).windowTitle =
      String.ofList (Vt.Ref.titleCut title.toList) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.Vt.atBoundary at between
    simpa using between
  rw [Cut.toUTF8_eq]
  exact Vt.Held.title_long_feed hg hu both st title.toList plain

private theorem title_bytes (n : Nat) (pts : List Nat) :
    (Stream.Token.osc
          ((if false then 0x30 else 0x32) ::
            0x3B :: (String.ofList (List.replicate n 'a' ++ pts.map Char.ofNat)).toUTF8.data.toList)
          false).bytes =
      [0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate n 0x61 ++ Vt.Ref.utf8 pts ++ [0x07] := by
  have ha : ∀ k, (List.replicate k 'a').flatMap String.utf8EncodeChar = List.replicate k 0x61 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (List.cons 0x61) ih
  rw [Cut.toUTF8_eq, String.toList_ofList, List.flatMap_append, ha]
  rfl

theorem title_cut_rejects_split_flag :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (both st : Bool) (title : String),
            (∀ c ∈ title.toList, Vt.Ref.titleStop c = false) →
              ((Vt.Ref.readsAs
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB, 0x1F1F7] ++
                        [0x07])
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB] ++
                        [0x07])
                      Vt.Vt.feed)
                    v
                    (Stream.Token.osc
                        ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
                        st).bytes).windowTitle =
                String.ofList (Vt.Ref.titleCut title.toList) := by
  intro h
  have e :=
    h (Vt.Vt.init 1 1) (by decide +kernel) false false
      (String.ofList (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat))
      (by
        rw [String.toList_ofList]; decide +kernel)
  rw [title_bytes, Vt.Ref.readsAs, ite_eq_left rfl, ← title_bytes 2038 [0x1F1EB],
    title_cut (Vt.Vt.init 1 1) (by decide +kernel) false false
      (String.ofList (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat))
      (by
        rw [String.toList_ofList]; decide +kernel)] at e
  have hc := congrArg String.toList e
  simp only [String.toList_ofList, Vt.Ref.titleCut, ← Cut.glyphs_eq] at hc
  exact absurd hc (by decide +kernel)

theorem title_cut_rejects_stripped_vs16 :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (both st : Bool) (title : String),
            (∀ c ∈ title.toList, Vt.Ref.titleStop c = false) →
              ((Vt.Ref.readsAs
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2039 0x61 ++
                        Vt.Ref.utf8 [0x2764, 0xFE0F] ++
                        [0x07])
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2039 0x61 ++
                        Vt.Ref.utf8 [0x2764] ++
                        [0x07])
                      Vt.Vt.feed)
                    v
                    (Stream.Token.osc
                        ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
                        st).bytes).windowTitle =
                String.ofList (Vt.Ref.titleCut title.toList) := by
  intro h
  have e :=
    h (Vt.Vt.init 1 1) (by decide +kernel) false false
      (String.ofList (List.replicate 2039 'a' ++ [0x2764, 0xFE0F].map Char.ofNat))
      (by
        rw [String.toList_ofList]; decide +kernel)
  rw [title_bytes, Vt.Ref.readsAs, ite_eq_left rfl, ← title_bytes 2039 [0x2764],
    title_cut (Vt.Vt.init 1 1) (by decide +kernel) false false
      (String.ofList (List.replicate 2039 'a' ++ [0x2764].map Char.ofNat))
      (by
        rw [String.toList_ofList]; decide +kernel)] at e
  have hc := congrArg String.toList e
  simp only [String.toList_ofList, Vt.Ref.titleCut, ← Cut.glyphs_eq] at hc
  exact absurd hc (by decide +kernel)

theorem title_cut_rejects_ignored :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (both st : Bool) (title : String),
            (∀ c ∈ title.toList, Vt.Ref.titleStop c = false) →
              ((Vt.Ref.readsAs
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB, 0x1F1F7] ++
                        [0x07])
                      [] Vt.Vt.feed)
                    v
                    (Stream.Token.osc
                        ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
                        st).bytes).windowTitle =
                String.ofList (Vt.Ref.titleCut title.toList) := by
  intro h
  have e :=
    h (Vt.Vt.init 1 1) (by decide +kernel) false false
      (String.ofList (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat))
      (by
        rw [String.toList_ofList]; decide +kernel)
  rw [title_bytes, Vt.Ref.readsAs, ite_eq_left rfl,
    show (Vt.Vt.feed (Vt.Vt.init 1 1) []).windowTitle = "" from rfl] at e
  have hl := congrArg String.length e
  rw [String.length_empty, String.length_ofList, String.toList_ofList, Vt.Ref.titleCut, ←
    Cut.glyphs_eq] at hl
  exact absurd hl (by decide +kernel)

theorem asks_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).vt =
        v.feed (ts.flatMap Stream.Token.bytes) ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).asks = ts.any Stream.Token.asks ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).notice = Stream.notice ts :=
  Mediation.heard_sent v ts ok

theorem asks_exact_rejects_ending :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  -- the BEL that ends a title rings no bell
  intro h
  have :=
    (h (Vt.Vt.init 2 1) [.osc [0x32, 0x3B, 0x78] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2.1
  exact absurd this (by decide +kernel)

theorem asks_exact_rejects_progress :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.progressAsks Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.progressAsks Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.progressAsks Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  -- ConEmu's progress report posts no notification
  intro h
  have :=
    (h (Vt.Vt.init 2 1) [.osc [0x39, 0x3B, 0x34, 0x3B, 0x31] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2.1
  exact absurd this (by decide +kernel)

theorem asks_exact_rejects_unfed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  intro h
  -- a printed character, which moves the cursor of a terminal fed it
  have fed :=
    (h (Vt.Vt.init 2 1) [.text 'a']
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd (congrArg Vt.Vt.cursorPos fed) (by decide +kernel)

theorem asks_exact_rejects_noticeless :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  intro h
  -- a notification, OSC 9, whose text is `x`
  have notice :=
    (h (Vt.Vt.init 2 1) [.osc [0x39, 0x3B, 0x78] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).2.2
  exact absurd notice (by decide +kernel)

theorem clips_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).clips =
        ts.filterMap Stream.Token.clip ∧
      (∀ (p : List UInt8) (st : Bool),
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (Mediation.feed v .ground (Stream.Token.osc p st).bytes).clips =
              (Stream.Token.osc p st).clip.toList ∧
            (Mediation.feed v .ground (Stream.Token.raised (.osc p st) 1).bytes).clips =
              (Stream.Token.osc p st).clip.toList) ∧
      (∀ p : List UInt8,
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
            (Stream.Token.osc p true).clip.toList) ∧
      ∀ (p : List UInt8) (b : UInt8),
        (∀ c ∈ p, c ≠ 0x07 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) →
          (Mediation.feed v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
            (b = 0x18 ∨ b = 0x1A →
              (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ [b])).clips = []) ∧
            (b ≠ 0x5C →
              b ≠ 0xDC →
              b ≠ 0x07 → (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips = []) :=
  ⟨Mediation.Clips.stream_clips v ts ok, fun p st h => Mediation.Clips.osc_clips v p st h,
    fun p h => Mediation.Clips.esc_bel_clips v p h, fun p b h =>
    Mediation.Clips.unended_clips v p b h⟩

theorem clips_exact_rejects_clipless :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.clipless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).clips =
              ts.filterMap Stream.Token.clip ∧
            (∀ (p : List UInt8) (st : Bool),
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.clipless Mediation.feed) v .ground (Stream.Token.osc p st).bytes).clips =
                    (Stream.Token.osc p st).clip.toList ∧
                  ((Stream.clipless Mediation.feed) v .ground
                        (Stream.Token.raised (.osc p st) 1).bytes).clips =
                    (Stream.Token.osc p st).clip.toList) ∧
            (∀ p : List UInt8,
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.clipless Mediation.feed) v .ground
                      ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
                  (Stream.Token.osc p true).clip.toList) ∧
            ∀ (p : List UInt8) (b : UInt8),
              (∀ c ∈ p, c ≠ 0x07 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) →
                ((Stream.clipless Mediation.feed) v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
                  (b = 0x18 ∨ b = 0x1A →
                    ((Stream.clipless Mediation.feed) v .ground ([0x1B, 0x5D] ++ p ++ [b])).clips =
                      []) ∧
                  (b ≠ 0x5C →
                    b ≠ 0xDC →
                    b ≠ 0x07 →
                    ((Stream.clipless Mediation.feed) v .ground
                          ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips =
                      []) := by
  intro h
  have told :=
    (h (Vt.Vt.init 1 1) [.osc [0x35, 0x32, 0x3B, 0x63, 0x3B, 0x61] false]
        (by
          intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)).1
  exact absurd told (by decide +kernel)

theorem clips_exact_rejects_unheld_untold :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.unheldUntold Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).clips =
              ts.filterMap Stream.Token.clip ∧
            (∀ (p : List UInt8) (st : Bool),
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.unheldUntold Mediation.feed) v .ground
                        (Stream.Token.osc p st).bytes).clips =
                    (Stream.Token.osc p st).clip.toList ∧
                  ((Stream.unheldUntold Mediation.feed) v .ground
                        (Stream.Token.raised (.osc p st) 1).bytes).clips =
                    (Stream.Token.osc p st).clip.toList) ∧
            (∀ p : List UInt8,
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.unheldUntold Mediation.feed) v .ground
                      ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
                  (Stream.Token.osc p true).clip.toList) ∧
            ∀ (p : List UInt8) (b : UInt8),
              (∀ c ∈ p, c ≠ 0x07 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) →
                ((Stream.unheldUntold Mediation.feed) v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
                  (b = 0x18 ∨ b = 0x1A →
                    ((Stream.unheldUntold Mediation.feed) v .ground
                          ([0x1B, 0x5D] ++ p ++ [b])).clips =
                      []) ∧
                  (b ≠ 0x5C →
                    b ≠ 0xDC →
                    b ≠ 0x07 →
                    ((Stream.unheldUntold Mediation.feed) v .ground
                          ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips =
                      []) := by
  intro h
  have plain :
    ∀ b ∈ (0x35 :: 0x32 :: 0x3B :: List.replicate 65533 0x61 : List UInt8),
      b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
    intro b hb
    simp only [List.mem_cons, List.mem_replicate] at hb
    rcases hb with rfl | rfl | rfl | ⟨-, rfl⟩ <;> decide
  have hl : (0x35 :: 0x32 :: 0x3B :: List.replicate 65533 (0x61 : UInt8)).length = 65536 := by
    simp only [List.length_cons, List.length_replicate]
  have hb :
    Mediation.clipBegins (0x35 :: 0x32 :: 0x3B :: List.replicate 65533 (0x61 : UInt8)) = true := by
    simp only [Mediation.clipBegins, List.all_eq_true]
    intro b hb
    rw [List.eq_of_mem_replicate hb]
    decide
  have long :
    (Stream.Token.osc (0x35 :: 0x32 :: 0x3B :: List.replicate 65533 0x61) false).clip =
      some none := by
    rw [Stream.Token.clip,
      Mediation.Clips.clipOf_long
        (by
          rw [hl]; decide),
      ite_eq_left (Mediation.Whole.clipBegins_take hb)]
  have told := ((h (Vt.Vt.init 1 1) [] (by simp)).2.1 _ false plain).1
  have whole := (Mediation.Clips.osc_clips (Vt.Vt.init 1 1) _ false plain).1
  rw [Stream.unheldUntold, whole, long] at told
  exact absurd told (by decide)

theorem progress_source (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok)
    (p : Option Mediation.Progress) :
    ((Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).progress).getD p =
      ts.foldl Stream.Token.reprogress p := Mediation.progress_sent v ts ok p

theorem progress_source_rejects_title :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ∀ (p : Option Mediation.Progress),
            (((Stream.titleProgress Vt.Vt.windowTitle Mediation.feed) v .ground
                      (ts.flatMap Stream.Token.bytes)).progress).getD
                p =
              ts.foldl Stream.Token.reprogress p := by
  -- a title declares nothing; heard as work, it would
  intro h
  have :=
    h (Vt.Vt.init 2 1) [.osc [0x32, 0x3B, 0x78] false]
      (by
        intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide)
      none
  exact absurd this (by decide +kernel)

theorem stream_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
        (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
          Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
            Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
        Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
          Vt.stick Mediation.versionNumber v ts ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).marks =
        ts.filterMap Stream.Token.mark := Mediation.stream_sent v ts ok

theorem stream_exact_rejects_silent :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- a printed character, which a mediator that releases nothing keeps from every client
  have ok : ∀ t ∈ [Stream.Token.text 'A'], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_mute :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- a primary device attributes request, which a mediator that answers nothing leaves unanswered
  have ok : ∀ t ∈ [Stream.Token.csi none [] 0x63], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).2.1
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unmarked :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- a shell's prompt mark, OSC 133 ; A, which a mediator that drops marks never hears
  have ok : ∀ t ∈ [Stream.Token.osc [0x31, 0x33, 0x33, 0x3B, 0x41] false], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).2.2
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unversioned :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick "" v ts ∧
            (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- xterm's version query, which the terminal answers with its version, not an empty one
  have ok : ∀ t ∈ [Stream.Token.csi (some 0x3E) [] 0x71], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).2.1
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unrepeated :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unrepeated Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.unrepeated Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unrepeated Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- `A` and a REP, which the terminal shows as a second `A`, and which a mediator that passes
  -- REP on raw would leave to a client that holds no character for it
  have ok : ∀ t ∈ [Stream.Token.text 'A', .csi none [] 0x62], t.Ok := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> (unfold Stream.Token.Ok; decide)
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_uncut :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.showsAs (Vt.Ref.csi [5] 0x62) ([0x78] ++ Vt.Ref.csi [4] 0x62) Mediation.feed)
                    v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.showsAs (Vt.Ref.csi [5] 0x62) ([0x78] ++ Vt.Ref.csi [4] 0x62) Mediation.feed) v
                  .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.showsAs (Vt.Ref.csi [5] 0x62) ([0x78] ++ Vt.Ref.csi [4] 0x62) Mediation.feed) v
                  .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- `x` on a screen four columns wide, then a REP of 5, which the terminal prints three times to
  -- the row's end and twice on the next, shown as the character and one REP of the other four,
  -- which a client whose REP stops at the line's end prints twice
  have ok : ∀ t ∈ [Stream.Token.csi none [5] 0x62], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h ((Vt.Vt.init 4 2).feed [0x78]) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_sub_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.subPassed Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.subPassed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.subPassed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- SUB, which the mediator releases as CAN and the `␦` the terminal draws for it, where one that
  -- passed SUB on would leave each client to draw it as it may
  have ok : ∀ t ∈ [Stream.Token.control 0x1A], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_unfolded :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- SGR with its final byte written as 0xED, which the mediator releases folded, as the terminal
  -- reads it, where one that released it as it came would leave a client that does not fold it
  -- to read another sequence
  have ok : ∀ t ∈ [Stream.Token.raised (.csi none [] 0x6D) 2], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok Stream.Token.Raisable
    unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_capped :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- SGR 1 padded with zeros past what the scanner holds, which the mediator shows as `CSI 1 m`,
  -- what the terminal reads, where one that dropped such a sequence would show clients nothing
  have ok : ∀ t ∈ [Stream.Token.seq (List.replicate 200 0x30 ++ [0x31]) [] 0x6D], t.Ok := by
    intro t ht; rw [List.mem_singleton.1 ht]; unfold Stream.Token.Ok; decide +kernel
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_respelled :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.respelled Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.respelled Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.respelled Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- xterm's setting of its key modifiers, `CSI > 4 ; 2 m`, padded with zeros past what the
  -- scanner holds, which the mediator withholds, where one that showed such a sequence written
  -- short, as the terminal reads it, would let it reach every client
  have ok :
    ∀ t ∈ [Stream.Token.seq ([0x3E] ++ List.replicate 200 0x30 ++ [0x34, 0x3B, 0x32]) [] 0x6D],
      t.Ok := by
    intro t ht; rw [List.mem_singleton.1 ht]; unfold Stream.Token.Ok; decide +kernel
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_mode_report_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x70 Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x70 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x70 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- DECRQM, which the terminal answers itself, where a mediator that passed it on would have each
  -- client answer it too
  have ok : ∀ t ∈ [Stream.Token.seq [0x3F, 0x31] [0x24] 0x70], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_restore_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x72 Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x72 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x72 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- XTRESTORE, which clients are shown as the modes it restores in the terminal, where a mediator
  -- that passed it on would have each client restore what it saved itself
  have ok : ∀ t ∈ [Stream.Token.seq [0x3F, 0x31] [] 0x72], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_encoding_reset_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x6C Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x6C Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x6C Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  -- DECRST 1006 with no encoding selected, which clients are shown as nothing, where a mediator
  -- that passed it on would reset a client's own encoding
  have ok : ∀ t ∈ [Stream.Token.seq [0x3F, 0x31, 0x30, 0x30, 0x36] [] 0x6C], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_meta_unrecognized :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.answersAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]
                      [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x30, 0x24, 0x79]
                      Mediation.feed)
                    v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.answersAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x30, 0x24, 0x79]
                    Mediation.feed)
                  v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.answersAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x30, 0x24, 0x79]
                    Mediation.feed)
                  v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  have ok : ∀ t ∈ [Stream.Token.seq [0x3F, 0x31, 0x30, 0x33, 0x34] [0x24] 0x70], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  exact absurd (h (Vt.Vt.init 2 1) _ ok).2.1 (by decide +kernel)

theorem stream_exact_rejects_shape_several_withheld :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.withholds [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v
                    .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  have ok : ∀ t ∈ [Stream.Token.seq [0x31, 0x3B, 0x32] [0x20] 0x71], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem stream_exact_rejects_scorc_parameter_withheld :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.withholds [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  intro h
  have ok : ∀ t ∈ [Stream.Token.csi none [1] 0x75], t.Ok := by
    intro t ht; simp at ht; subst ht; unfold Stream.Token.Ok; decide
  have := (h (Vt.Vt.init 2 1) _ ok).1 (Or.inl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem resize_ends_update (v : Vt.Vt) (cols rows : Nat)
    (resized : Vt.clampDim cols ≠ v.colCount ∨ Vt.clampDim rows ≠ v.rowCount) :
    (Mediation.feed (v.resize cols rows) .ground Render.syncAsk).replies = Render.syncReset :=
  Mediation.resize_ends_update v cols rows resized

theorem resize_ends_update_rejects_holds :
    ¬∀ (v : Vt.Vt) (cols rows : Nat),
        Vt.clampDim cols ≠ v.colCount ∨ Vt.clampDim rows ≠ v.rowCount →
          (Mediation.feed (Vt.resizeHolds Vt.Vt.feed Vt.Vt.resize Vt.Vt.getModes v cols rows)
                .ground Render.syncAsk).replies =
            Render.syncReset := by
  intro h
  -- a terminal of one cell with an update open, widened to two columns, whose update the wrong
  -- resize opens again, so that it answers DECRQM with the mode set
  exact
    absurd (h ((Vt.Vt.init 1 1).feed Render.syncBegin) 2 1 (.inl (by decide +kernel)))
      (by decide +kernel)

theorem passes_listed (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (shown : (Mediation.feed v .ground t.bytes).visible = t.bytes) :
    t.passes = true ∨
      t.verdict = .widens ∧
        Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
          false := Mediation.passes_of_visible v between t ok shown

theorem passes_listed_rejects_transparent :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.transparent Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.control 0x05)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_scorc_parameter :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.csi none [1] 0x75)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_underline_semicolons :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x35, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D]
                      Mediation.feed)
                    v .ground t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.csi none [58, 5, 1] 0x6D)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_underline_space :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases
                      [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x32, 0x3A, 0x30, 0x3A, 0x31, 0x3A, 0x32, 0x3A,
                        0x33, 0x6D]
                      Mediation.feed)
                    v .ground t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel)
      (.seq [0x35, 0x38, 0x3A, 0x32, 0x3A, 0x30, 0x3A, 0x31, 0x3A, 0x32, 0x3A, 0x33] [] 0x6D)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_meta_shown :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68] Mediation.feed) v
                    .ground t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.csi (some 0x3F) [1034] 0x68)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_shape_none :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x20, 0x71] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.seq [] [0x20] 0x71)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_shape_several :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.seq [0x31, 0x3B, 0x32] [0x20] 0x71)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_lock_shown :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x6C] Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.esc 0x6C)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem passes_listed_rejects_unlock_shown :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x6D] Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  intro h
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.esc 0x6D)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  rcases this with h1 | ⟨h2, -⟩
  · exact absurd h1 (by decide +kernel)
  · exact
      nomatch
        Mediation.widens_char
          (by
            unfold Stream.Token.Ok; decide)
          h2

theorem listed_passes (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (listed : t.passes = true) : (Mediation.feed v .ground t.bytes).visible = t.bytes :=
  Mediation.visible_of_passes v between t ok listed

theorem listed_passes_rejects_silent :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.passes = true →
              ((Stream.silent Mediation.feed) v .ground t.bytes).visible = t.bytes := by
  intro h
  -- a printed character, which passes and which a mediator that releases nothing keeps
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel) (.text 'A')
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem listed_passes_rejects_clipboard :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.passes = true →
              ((Stream.withholds [0x1B, 0x5D, 0x35, 0x32] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes := by
  intro h
  -- a clipboard set, OSC 52 ; c ; YQ==, which passes and which a mediator that withholds OSC 52
  -- keeps from its clients
  have :=
    h (Vt.Vt.init 2 1) (by decide +kernel)
      (.osc [0x35, 0x32, 0x3B, 0x63, 0x3B, 0x59, 0x51, 0x3D, 0x3D] false)
      (by
        unfold Stream.Token.Ok; decide)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem vt_reads (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (ss : List Vt.Ref.Seq) (ok : t.Ok)
    (reads : t.reads = some ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed t.bytes = v.feed (ss.flatMap Vt.Ref.Seq.bytes) :=
  Vt.Reads.reads_feed hv between t ss ok reads

theorem vt_reads_rejects_erase_all :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (ss : List Vt.Ref.Seq),
            t.Ok →
              t.reads = some ss →
              (∀ s ∈ ss, s.Ok) ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                    (ss.flatMap Vt.Ref.Seq.bytes) := by
  intro h
  -- ED with no parameter, which erases below the cursor, read as ED 2: from a terminal that holds
  -- `A` before its cursor
  have ok : (Stream.Token.csi none [] 0x4A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 2 1) [0x41]) (by decide +kernel) (.csi none [] 0x4A) [.ed 0] ok rfl).2
  exact absurd this (by decide +kernel)

theorem vt_reads_rejects_second_count :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
              Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (ss : List Vt.Ref.Seq),
            t.Ok →
              t.reads = some ss →
              (∀ s ∈ ss, s.Ok) ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
                      Vt.Vt.feed)
                    v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
                      Vt.Vt.feed)
                    v (ss.flatMap Vt.Ref.Seq.bytes) := by
  intro h
  -- CUU counted by its second parameter instead of its first: from the bottom row of three, up two
  -- rows instead of one, where a `B` then lands on the top row
  have ok : (Stream.Token.seq [0x31, 0x3B, 0x32] [] 0x41).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => (w.feed [0x42]).getRow 0)
      (h _ (.feed (.init 2 3) [0x0A, 0x0A]) (by decide +kernel) (.seq [0x31, 0x3B, 0x32] [] 0x41)
          [.cuu 1] ok rfl).2
  exact absurd this (by decide +kernel)

theorem vt_repeats (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    (Vt.Ref.Seq.rep t.repCount).Ok ∧ v.feed t.bytes = v.feed (Vt.Ref.Seq.rep t.repCount).bytes :=
  Vt.Reads.repeats_feed between t ok repeated

theorem vt_repeats_rejects_zero_none :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              (Vt.Ref.Seq.rep t.repCount).Ok ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x30, 0x62] [] Vt.Vt.feed) v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x30, 0x62] [] Vt.Vt.feed) v
                    (Vt.Ref.Seq.rep t.repCount).bytes := by
  intro h
  -- REP with a zero count, which repeats once, read as nothing: from a terminal that holds `A`
  have ok : (Stream.Token.csi none [0] 0x62).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel) (.csi none [0] 0x62) ok
          ((Mediation.csi_verdict_rep ok).2 ⟨rfl, rfl⟩)).2
  exact absurd this (by decide +kernel)

theorem vt_repeats_rejects_last_count :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              (Vt.Ref.Seq.rep t.repCount).Ok ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x62] [0x1B, 0x5B, 0x32, 0x62]
                      Vt.Vt.feed)
                    v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x62] [0x1B, 0x5B, 0x32, 0x62]
                      Vt.Vt.feed)
                    v (Vt.Ref.Seq.rep t.repCount).bytes := by
  intro h
  -- REP counted by its last parameter instead of its first: twice instead of once
  have ok : (Stream.Token.csi none [1, 2] 0x62).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 3 1).feed [0x41]) (by decide +kernel) (.csi none [1, 2] 0x62) ok
          ((Mediation.csi_verdict_rep ok).2 ⟨rfl, rfl⟩)).2
  exact absurd this (by decide +kernel)

theorem rep_carries (v y : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (held : y.atBoundary = true)
    (same : y.feed [0x7F] = v.feed [0x7F]) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick (v.feed t.bytes)
      (y.feed (Mediation.feed v .ground t.bytes).visible) :=
  Render.rep_carries hv between held same t ok repeated

theorem rep_carries_rejects_written :
    ¬∀ (v y : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          y.atBoundary = true →
          y.feed [0x7F] = v.feed [0x7F] →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                (v.feed t.bytes)
                (y.feed ((Stream.unrepeated Mediation.feed) v .ground t.bytes).visible) := by
  intro h
  -- `A`, then a REP, which the terminal shows as a second `A`, where a client that holds no
  -- character for REP, as one may after a repaint, shown the REP as written, shows none
  have hb : ((Vt.Vt.init 2 1).feed [0x41]).atBoundary = true := by decide +kernel
  have hb' : (((Vt.Vt.init 2 1).feed [0x41]).feed [0x7F]).atBoundary = true := by decide +kernel
  obtain ⟨hg, hu⟩ := Vt.Conform.boundary hb
  have del2 :
    ∀ w : Vt.Vt,
      w.pstate = .ground → w.u8need = 0 → (w.feed [0x7F]).feed [0x7F] = w.feed [0x7F] := by
    intro w hw hn
    rw [Vt.Conform.del_feed hw hn]
    exact Vt.Conform.del_feed (v := { w with last := none }) hw hn
  have same := del2 ((Vt.Vt.init 2 1).feed [0x41]) hg hu
  have ok : (Stream.Token.csi none [] 0x62).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    (h ((Vt.Vt.init 2 1).feed [0x41]) (((Vt.Vt.init 2 1).feed [0x41]).feed [0x7F])
          (.feed (.init 2 1) [0x41]) hb hb' same (.csi none [] 0x62) ok
          ((Mediation.csi_verdict_rep ok).2 ⟨rfl, rfl⟩)).2.2.1
      0 (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem rep_bounded (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    (Mediation.feed v .ground t.bytes).visible.length ≤
      (if v.repeats.any Vt.Ref.regional then 16 else 12) *
        (Stream.repRuns Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes v v.repeats
            (min t.repCount (v.colCount * v.rowCount))).length := by
  obtain ⟨vis, e1, -, -, -, -, e3⟩ := Mediation.token_sent v t ok
  have hvis : (Mediation.feed v .ground t.bytes).visible = vis := congrArg Mediation.Told.visible e1
  rw [hvis, e3 between repeated]
  exact
    Mediation.repSeen_length v v.repeats t.repCount _
      (Vt.Reads.repeats_feed between t ok repeated).1

theorem rep_bounded_rejects_expanded :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              ((Stream.showsAs (Vt.Ref.csi [13] 0x62) (List.replicate 13 0x78) Mediation.feed) v
                    .ground t.bytes).visible.length ≤
                (if v.repeats.any Vt.Ref.regional then 16 else 12) *
                  (Stream.repRuns Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes v
                      v.repeats (min t.repCount (v.colCount * v.rowCount))).length := by
  intro h
  -- `x` on a row fourteen columns wide, then a REP of 13, which the row takes whole, written out as
  -- thirteen `x`s: thirteen bytes for one row, where twelve bound it
  have ok : (Stream.Token.csi none [13] 0x62).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    h ((Vt.Vt.init 14 1).feed [0x78]) (by decide +kernel) (.csi none [13] 0x62) ok
      ((Mediation.csi_verdict_rep ok).2 ⟨rfl, rfl⟩)
  exact absurd this (by decide +kernel)

theorem vt_rewrites (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (bytes : List UInt8) (ok : t.Ok)
    (rewrites : t.verdict = .rewrites bytes) :
    (v.feed bytes).feed [0x7F] = (v.feed t.bytes).feed [0x7F] :=
  Vt.Hidden.rewrites_feed hv between t bytes ok rewrites

theorem vt_rewrites_rejects_uk_graphics :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  intro h
  -- `ESC ( A`, the United Kingdom set, which linger rewrites as `ESC ( B`, ASCII, read as
  -- `ESC ( 0`, DEC's line drawing: a `q` then prints as a line instead of as itself
  have ok : (Stream.Token.escSeq [0x28] 0x41).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => (w.feed [0x71]).getRow 0)
      (h _ (.init 2 1) (by decide +kernel) (.escSeq [0x28] 0x41) [0x1B, 0x28, 0x42] ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_sub_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) ((Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) v t.bytes) [0x7F] := by
  intro h
  -- SUB, which linger rewrites as CAN then `␦`, read as nothing: the terminal then shows no `␦`
  have ok : (Stream.Token.control 0x1A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.init 2 1) (by decide +kernel) (.control 0x1A) ([0x18] ++ String.utf8EncodeChar '␦') ok
        rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_padding_dropped :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) [] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  -- CUF 1 written with 190 leading zeros, longer than linger passes as written, which it rewrites
  -- as `CSI 1 C`, read as nothing: an `A` then lands in the first column instead of the second.
  -- The rewriting spells its count with `Vt.Ref.dec`, which recurses on a measure, so the kernel
  -- computes the verdict.
  have ok : (Stream.Token.seq (List.replicate 190 0x30 ++ [0x31]) [] 0x43).Ok := by
    unfold Stream.Token.Ok; decide +kernel
  have hv :
    (Stream.Token.seq (List.replicate 190 0x30 ++ [0x31]) [] 0x43).verdict =
      .rewrites [0x1B, 0x5B, 0x31, 0x43] := by
    have key :
      (match (Stream.Token.seq (List.replicate 190 0x30 ++ [0x31]) [] 0x43).verdict with
        | .rewrites b => b == [0x1B, 0x5B, 0x31, 0x43]
        | _ => false) =
        true := by
      decide +kernel
    revert key
    generalize (Stream.Token.seq (List.replicate 190 0x30 ++ [0x31]) [] 0x43).verdict = x
    cases x <;> simp
  have :=
    congrArg (fun w : Vt.Vt => (w.feed [0x41]).getRow 0)
      (h _ (.init 2 1) (by decide +kernel) (.seq (List.replicate 190 0x30 ++ [0x31]) [] 0x43)
        [0x1B, 0x5B, 0x31, 0x43] ok hv)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_keypad_mode_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] := by
  intro h
  -- DECNKM (`CSI ? 66 h`), which linger rewrites as DECKPAM (`ESC =`), read as DEL: the keypad
  -- then stays numeric
  have ok : (Stream.Token.seq [0x3F, 0x36, 0x36] [] 0x68).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes.appKeypad)
      (h _ (.init 1 1) (by decide +kernel) (.seq [0x3F, 0x36, 0x36] [] 0x68) [0x1B, 0x3D] ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_shape_seven_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  intro h
  -- DECSCUSR 7, xterm's cursor as its resources set it, which linger rewrites as `0 SP q` then
  -- `?12l`, read as DEL, as a terminal ignores a DECSCUSR it does not know: from a terminal that
  -- holds a steady bar (`CSI 6 SP q`), which stays a bar instead of becoming the terminal's own
  -- shape
  have ok : (Stream.Token.seq [0x37] [0x20] 0x71).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes)
      (h _ (.feed (.init 2 1) [0x1B, 0x5B, 0x36, 0x20, 0x71]) (by decide +kernel)
        (.seq [0x37] [0x20] 0x71)
        ((Vt.Ref.Seq.shape 0).bytes ++ (Vt.Ref.Seq.set .blink false).bytes) ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_shape_none_one :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71]
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71]
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  have ok : (Stream.Token.seq [] [0x20] 0x71).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes)
      (h _ (.init 2 1) (by decide +kernel) (.seq [] [0x20] 0x71) (Vt.Ref.Seq.shape 0).bytes ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_shape_several_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed) v
                    bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] := by
  intro h
  have ok : (Stream.Token.seq [0x31, 0x3B, 0x32] [0x20] 0x71).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes)
      (h _ (.init 2 1) (by decide +kernel) (.seq [0x31, 0x3B, 0x32] [0x20] 0x71)
        (Vt.Ref.Seq.shape 1).bytes ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_bottom_zero_refused :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] := by
  intro h
  -- DECSTBM from the second row with a bottom of 0, which the terminal reads as its last row and
  -- linger rewrites as `CSI 2 r`, read as DEL, as VTE and tmux, which refuse the region, read it as
  -- written: the scroll region then stays the whole screen instead of starting at the second row
  have ok : (Stream.Token.seq [0x32, 0x3B, 0x30] [] 0x72).Ok := by
    unfold Stream.Token.Ok; decide
  have hv :
    (Stream.Token.seq [0x32, 0x3B, 0x30] [] 0x72).verdict = .rewrites [0x1B, 0x5B, 0x32, 0x72] := by
    have key :
      (match (Stream.Token.seq [0x32, 0x3B, 0x30] [] 0x72).verdict with
        | .rewrites b => b == [0x1B, 0x5B, 0x32, 0x72]
        | _ => false) =
        true := by
      decide +kernel
    revert key
    generalize (Stream.Token.seq [0x32, 0x3B, 0x30] [] 0x72).verdict = x
    cases x <;> simp
  have :=
    congrArg (fun w : Vt.Vt => (Vt.stick w).top)
      (h _ (.init 2 3) (by decide +kernel) (.seq [0x32, 0x3B, 0x30] [] 0x72)
        [0x1B, 0x5B, 0x32, 0x72] ok hv)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_underline_short :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] [] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] [] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] []
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] []
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  -- `58:5;1`, the underline's palette colour with too few sub-parameters, skipped with them, then
  -- bold, which linger rewrites as bold, read as nothing: the pen then stays plain
  have ok : (Stream.Token.seq [0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).Ok := by
    unfold Stream.Token.Ok; decide
  have hv :
    (Stream.Token.seq [0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).verdict =
      .rewrites [0x1B, 0x5B, 0x31, 0x6D] := by
    have key :
      (match (Stream.Token.seq [0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).verdict with
        | .rewrites b => b == [0x1B, 0x5B, 0x31, 0x6D]
        | _ => false) =
        true := by
      decide +kernel
    revert key
    generalize (Stream.Token.seq [0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).verdict = x
    cases x <;> simp
  have :=
    congrArg (fun w : Vt.Vt => w.getPen)
      (h _ (.init 2 1) (by decide +kernel) (.seq [0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D)
        [0x1B, 0x5B, 0x31, 0x6D] ok hv)
  exact absurd this (by decide +kernel)

theorem vt_rewrites_rejects_index_short :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
              [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                    [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                      [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                    [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                      [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  -- `38:5;1`, a palette colour with too few sub-parameters, skipped with them, then bold, which
  -- linger rewrites as bold, read as `38;5;1`, the palette's colour 1: the pen then is not bold
  have ok : (Stream.Token.seq [0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).Ok := by
    unfold Stream.Token.Ok; decide
  have hv :
    (Stream.Token.seq [0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).verdict =
      .rewrites [0x1B, 0x5B, 0x31, 0x6D] := by
    have key :
      (match (Stream.Token.seq [0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).verdict with
        | .rewrites b => b == [0x1B, 0x5B, 0x31, 0x6D]
        | _ => false) =
        true := by
      decide +kernel
    revert key
    generalize (Stream.Token.seq [0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D).verdict = x
    cases x <;> simp
  have :=
    congrArg (fun w : Vt.Vt => w.getPen)
      (h _ (.init 2 1) (by decide +kernel) (.seq [0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31] [] 0x6D)
        [0x1B, 0x5B, 0x31, 0x6D] ok hv)
  exact absurd this (by decide +kernel)

theorem vt_restates (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token)
    (r : Stream.Restate) (ok : t.Ok) (restates : t.verdict = .restates r) :
    (v.feed (r.bytes v.getModes v.getSlots)).feed [0x7F] = (v.feed t.bytes).feed [0x7F] :=
  Render.restates_del between t ok (Mediation.unowned_restates restates)

theorem vt_restates_rejects_restore_resets :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token) (r : Stream.Restate),
            t.Ok →
              t.verdict = .restates r →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                      Vt.Vt.feed)
                    v (r.bytes v.getModes v.getSlots))
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  -- application cursor keys set and saved by XTSAVE: XTRESTORE keeps them set, where a terminal
  -- that reads it as their reset clears them
  have ok : (Stream.Token.seq [0x3F, 0x31] [] 0x72).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes.appCursor)
      (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x68, 0x1B, 0x5B, 0x3F, 0x31, 0x73])
        (by decide +kernel) (.seq [0x3F, 0x31] [] 0x72) (.restore [1]) ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_restates_rejects_restore_ignored :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token) (r : Stream.Restate),
            t.Ok →
              t.verdict = .restates r →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed) v
                    (r.bytes v.getModes v.getSlots))
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  intro h
  -- application cursor keys set, saved by XTSAVE and reset: XTRESTORE sets them again, where a
  -- terminal that ignores it leaves them reset
  have ok : (Stream.Token.seq [0x3F, 0x31] [] 0x72).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes.appCursor)
      (h
        ((Vt.Vt.init 1 1).feed
          [0x1B, 0x5B, 0x3F, 0x31, 0x68, 0x1B, 0x5B, 0x3F, 0x31, 0x73, 0x1B, 0x5B, 0x3F, 0x31,
            0x6C])
        (by decide +kernel) (.seq [0x3F, 0x31] [] 0x72) (.restore [1]) ok rfl)
  exact absurd this (by decide +kernel)

theorem vt_restates_rejects_reset_any_encoding :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token) (r : Stream.Restate),
            t.Ok →
              t.verdict = .restates r →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                    (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                      (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                    v (r.bytes v.getModes v.getSlots))
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                    (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                      (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  intro h
  -- urxvt's encoding (1015) selected: DECRST 1006 keeps it, as xterm resets an encoding only
  -- when it is the one selected, where a terminal that resets any encoding drops it
  have ok : (Stream.Token.seq [0x3F, 0x31, 0x30, 0x30, 0x36] [] 0x6C).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes.mouseEncoding)
      (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x31, 0x35, 0x68])
        (by decide +kernel) (.seq [0x3F, 0x31, 0x30, 0x30, 0x36] [] 0x6C) (.resets [] [.sgr]) ok
        rfl)
  exact absurd this (by decide +kernel)

theorem vt_ignores (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (hidden :
      t.verdict = .withheld ∨
        t.verdict = .owned ∨
        t.verdict = .widens ∧
          Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
            true) :
    (v.feed t.bytes).feed [0x7F] = v.feed [0x7F] := Vt.Hidden.ignores_feed hv between t ok hidden

theorem vt_ignores_rejects_erase_past :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                  [0x7F] := by
  intro h
  -- ED 4, past ED's last kind, which the terminal ignores, read as ED 2: from a terminal that
  -- holds `A`, which ED 2 erases
  have ok : (Stream.Token.seq [0x34] [] 0x4A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 2 1) [0x41]) (by decide +kernel) (.seq [0x34] [] 0x4A) ok (.inl rfl))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_thirty_one_parameters :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
              [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                        [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                    [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                      [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                    [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                  v [0x7F] := by
  intro h
  -- DECSTR with thirty-one parameters, one more than the terminal keeps, so that it ignores the
  -- sequence, read as DECSTR: from a terminal whose pen is bold, which DECSTR resets
  have ok : (Stream.Token.seq (List.replicate 30 0x3B) [0x21] 0x70).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getPen)
      (h _ (.feed (.init 2 1) [0x1B, 0x5B, 0x31, 0x6D]) (by decide +kernel)
        (.seq (List.replicate 30 0x3B) [0x21] 0x70) ok (.inl rfl))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_decid_reset :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) v t.bytes) [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) v [0x7F] := by
  intro h
  -- DECID, which linger answers, read as RIS: from a terminal that holds `A`, which RIS erases
  have ok : (Stream.Token.esc 0x5A).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 2 1) [0x41]) (by decide +kernel) (.esc 0x5A) ok (.inr (.inl rfl)))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_vs16_read :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed)
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed) v
                  [0x7F] := by
  intro h
  have ok : (Stream.Token.char '\uFE0F').Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h _ (.feed (.init 1 1) [0x41]) (by decide +kernel) (.char '\uFE0F') ok
        (.inr (.inr ⟨rfl, by decide +kernel⟩)))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_meta_kept :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
              [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                        [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                      [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                  v [0x7F] := by
  intro h
  have ok : (Stream.Token.seq [0x3F, 0x31, 0x30, 0x33, 0x34] [] 0x68).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => w.getModes.appCursor)
      (h _ (.init 2 1) (by decide +kernel) (.seq [0x3F, 0x31, 0x30, 0x33, 0x34] [] 0x68) ok
        (.inl rfl))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_lock_moves :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed) v
                  [0x7F] := by
  intro h
  have ok : (Stream.Token.esc 0x6C).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => (Vt.stick w).top)
      (h _ (.feed (.init 1 3) [0x1B, 0x5B, 0x3F, 0x36, 0x68, 0x0A]) (by decide +kernel) (.esc 0x6C)
        ok (.inl rfl))
  exact absurd this (by decide +kernel)

theorem vt_ignores_rejects_unlock_moves :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed) v
                  [0x7F] := by
  intro h
  have ok : (Stream.Token.esc 0x6D).Ok := by
    unfold Stream.Token.Ok; decide
  have :=
    congrArg (fun w : Vt.Vt => (Vt.stick w).top)
      (h _ (.feed (.init 1 3) (Vt.Ref.Seq.bytes (.decstbm 2 3))) (by decide +kernel) (.esc 0x6D) ok
        (.inl rfl))
  exact absurd this (by decide +kernel)

end Terminal
