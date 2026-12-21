module

public import Terminal.CoreCode.Vt
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
public import Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Vt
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
import all Terminal.Proofs.Lockstep
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden

/-! # Part 3 of `Challenge.lean`: output within an unfinished sequence, string or character

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem controls_kept (v : Vt.Vt) (body : List UInt8) (c f : UInt8) (between : v.atBoundary = true)
    (control : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) :
    ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
        0x30 ≤ f ∧ f ≤ 0x7E →
        Vt.Ref.Ends body f → v.feed (0x1B :: body ++ [c, f]) = v.feed (c :: 0x1B :: body ++ [f])) ∧
      ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
        0x40 ≤ f ∧ f ≤ 0x7E →
        f ≠ 0x62 →
        v.feed (0x1B :: 0x5B :: body ++ [c, f]) = v.feed (c :: 0x1B :: 0x5B :: body ++ [f])) :=
  ⟨fun intermediate final ends =>
    Vt.Controls.controls_kept v body c f between intermediate control final ends,
    fun hbody final notRep =>
    Vt.Held.csi_controls_kept v body c f between hbody control final notRep⟩

theorem controls_kept_rejects_dropped :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v (0x1B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- `a`, then ESC, CR and `7`: the terminal executes the CR within the escape sequence, returning
  -- the cursor, where one that dropped it would leave the cursor after the `a`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 3 1).feed [0x61]) [] 0x0D 0x37 (by decide +kernel) (by decide)).1 (by simp)
        (by decide)
        (Or.inr
          (by
            unfold Stream.Token.Ok; decide)))
  exact absurd same (by decide +kernel)

theorem controls_kept_rejects_aborted :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v (0x1B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- ESC, CR and `7`: the terminal executes the CR and goes on to `ESC 7`, where one that
  -- abandoned the escape sequence at CR would print the `7`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h (Vt.Vt.init 3 1) [] 0x0D 0x37 (by decide +kernel) (by decide)).1 (by simp) (by decide)
        (Or.inr
          (by
            unfold Stream.Token.Ok; decide)))
  exact absurd same (by decide +kernel)

theorem controls_kept_rejects_lost_parameter :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- `a`, then BS within `CSI 2 C`: the terminal backs up a column and CUF moves two, as after a BS
  -- before the sequence, where one that lost the parameter as REP held `a` would move one
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 4 1).feed [0x61]) [0x32] 0x08 0x43 (by decide +kernel) (by decide)).2
        (by decide) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem controls_kept_rejects_dropped_inside :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  intro h
  -- `a`, then BS within `CSI 2 C`: the terminal backs up a column and CUF moves two, as after a BS
  -- before the sequence, where one that dropped the BS as REP held `a` would end a column further
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 4 1).feed [0x61]) [0x32] 0x08 0x43 (by decide +kernel) (by decide)).2
        (by decide) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem resize_amid (v : Vt.Vt) (pre : List UInt8) (cols rows : Nat) (between : v.atBoundary = true)
    (held : Vt.Unfinished pre) : (v.feed pre).resize cols rows = (v.resize cols rows).feed pre :=
  Vt.resize_unfinished between held cols rows

theorem resize_amid_rejects_reset :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (cols rows : Nat),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.resetsParser Vt.Vt.resize Vt.Vt.quiesce (v.feed pre) cols rows =
            (Vt.resetsParser Vt.Vt.resize Vt.Vt.quiesce v cols rows).feed pre := by
  intro h
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 1 1) [0x1B] 1 1 (by decide +kernel) (.inl ⟨[], rfl, by simp⟩))
  exact absurd same (by decide +kernel)

theorem string_controls (v : Vt.Vt) (pre data : List UInt8) (c : UInt8)
    (between : v.atBoundary = true) :
    (Vt.OpenString pre →
        (c < 0x20 ∨ c = 0x7F) →
        c ≠ 0x18 →
        c ≠ 0x1A →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        v.feed (pre ++ [0x1B, c, 0x5C]) = v.feed (c :: pre ++ [0x1B, 0x5C])) ∧
      (Vt.OpenCommand pre →
        (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        v.feed (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
          v.feed (0x07 :: pre ++ data ++ [0x1B, 0x5C])) :=
  Vt.Controls.string_controls v pre data c between

theorem string_controls_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  intro h
  -- `a`, then `ESC _` and ESC, CR and `\`: the terminal executes the CR between the ESC and the
  -- `\` of ST, returning the cursor, where one that dropped it would leave the cursor after the `a`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 3 1).feed [0x61]) [0x1B, 0x5F] [] 0x0D (by decide +kernel)).1
        (Or.inr ⟨0x5F, [], rfl, Or.inr (Or.inr (Or.inr rfl)), by simp⟩) (Or.inl (by decide))
        (by decide) (by decide) (fun _ => by decide))
  exact absurd same (by decide +kernel)

theorem string_controls_rejects_cancelled :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  intro h
  -- `OSC 2 ; x`, then ESC, CR and `\`: the OSC ends at ST and sets the title, where a terminal
  -- that read the ESC as CAN would cancel it
  have same :=
    congrArg Vt.Vt.windowTitle
      ((h (Vt.Vt.init 3 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] [] 0x0D (by decide +kernel)).1
        (Or.inl ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩) (Or.inl (by decide)) (by decide) (by decide)
        (fun _ => by decide))
  exact absurd same (by decide +kernel)

theorem string_controls_rejects_silent_bell :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  intro h
  -- `ESC P`, BEL and ST: the BEL rings the bell, where a terminal that dropped it would ring none
  have same :=
    congrArg (·.bell)
      ((h (Vt.Vt.init 2 1) [0x1B, 0x50] [] 0x0D (by decide +kernel)).2
        ⟨0x50, [], rfl, Or.inl rfl, by simp⟩ (by simp))
  exact absurd same (by decide +kernel)

theorem osc_escape_bell (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (inside : Vt.OpenOsc pre) : v.feed (pre ++ [0x1B, 0x07]) = v.feed (pre ++ [0x1B, 0x5C]) :=
  Vt.Controls.osc_escape_bell v pre between inside

theorem osc_escape_bell_rejects_open :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.OpenOsc pre →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x07]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x5C]) := by
  intro h
  -- `OSC 2 ; x`, then ESC and BEL: BEL ends the OSC as ST would, where a terminal that left the
  -- OSC open would still be in it
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] (by decide +kernel)
        ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩)
  exact absurd same (by decide +kernel)

theorem osc_escape_bell_rejects_rung :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.OpenOsc pre →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x5C, 0x07] Vt.Vt.feed v (pre ++ [0x1B, 0x07]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x5C, 0x07] Vt.Vt.feed v
              (pre ++ [0x1B, 0x5C]) := by
  intro h
  -- `OSC 2 ; x`, then ESC and BEL: BEL ends the OSC and rings no bell, where a terminal that read
  -- it after ST would ring it
  have same :=
    congrArg (·.bell)
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] (by decide +kernel)
        ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩)
  exact absurd same (by decide +kernel)

theorem escape_inside (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true) :
    (Vt.OpenSequence pre → v.feed (pre ++ [0x1B]) = v.feed [0x1B]) ∧
      (Vt.OpenString pre → v.feed (pre ++ [0x1B, 0x1B]) = v.feed (pre ++ [0x1B])) :=
  Vt.Held.escape_inside v pre between

theorem escape_inside_rejects_ignored :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v [0x1B]) ∧
            (Vt.OpenString pre →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B, 0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B])) := by
  intro h
  -- `ESC [ 1`, then ESC and `C`: the ESC abandons the sequence, and `ESC C` moves nothing, where
  -- a terminal that ignored the ESC would read `CSI 1 C` and move the cursor
  have same :=
    congrArg (fun w => (Vt.Vt.feed w [0x43]).cursorPos)
      ((h (Vt.Vt.init 2 1) [0x1B, 0x5B, 0x31] (by decide +kernel)).1
        (.inr ⟨[0x31], rfl, by decide⟩))
  exact absurd same (by decide +kernel)

theorem escape_inside_rejects_abandoned :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v [0x1B]) ∧
            (Vt.OpenString pre →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B])) := by
  intro h
  -- `ESC ]`, its ESC and another ESC, then BEL: the OSC still waits on its ST, which BEL ends,
  -- where a terminal that began an escape sequence at the second ESC would ring the bell
  have same :=
    congrArg (fun w => (Vt.Vt.feed w [0x07]).bell)
      ((h (Vt.Vt.init 2 1) [0x1B, 0x5D] (by decide +kernel)).2 (.inl ⟨[], rfl, by simp⟩))
  exact absurd same (by decide +kernel)

theorem del_inside (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) : v.feed (pre ++ [0x7F]) = v.feed pre :=
  Vt.Held.del_inside v pre between opening

theorem del_inside_rejects_ended :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x7F] [0x7F] Vt.Vt.feed v (pre ++ [0x7F]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x7F] [0x7F] Vt.Vt.feed v pre := by
  intro h
  -- `ESC [`, then DEL: the terminal ignores DEL and stays in the sequence, where one that ended
  -- the sequence there would be between sequences
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5B] (by decide +kernel) (.inr (.inl ⟨[], rfl, by simp⟩)))
  exact absurd same (by decide +kernel)

theorem controls_inside (v : Vt.Vt) (pre : List UInt8) (c : UInt8) (between : v.atBoundary = true) :
    (Vt.OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (v.feed (pre ++ [c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [c]) = v.feed (c :: pre))) ∧
      (Vt.OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        (v.feed (pre ++ [0x1B, c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x1B, c]) = v.feed (c :: pre ++ [0x1B]))) ∧
      (Vt.OpenCommand pre →
        (v.feed (pre ++ [0x07])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x07]) = v.feed (0x07 :: pre))) :=
  Vt.Held.controls_inside v pre c between

theorem controls_inside_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `ESC [`, then BEL: the terminal rings the bell within the sequence, as it would before it,
  -- where one that dropped BEL there would not
  have same :=
    congrArg (·.bell)
      (((h (Vt.Vt.init 2 1) [0x1B, 0x5B] 0x07 (by decide +kernel)).1 (.inr ⟨[], rfl, by simp⟩)
            (by decide) (by decide) (by decide) (by decide)).2
        (by decide +kernel))
  exact absurd same (by decide +kernel)

theorem controls_inside_rejects_escape_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `ESC P` and an ESC, then BEL: the terminal rings the bell after the string's ESC, as it would
  -- before the string, where one that dropped BEL there would not
  have same :=
    congrArg (·.bell)
      (((h (Vt.Vt.init 2 1) [0x1B, 0x50] 0x07 (by decide +kernel)).2.1
            (.inr ⟨0x50, [], rfl, .inl rfl, by simp⟩) (by decide) (by decide) (by decide)
            (by decide) (fun ⟨_, e, _⟩ => by simp at e)).2
        (by decide +kernel))
  exact absurd same (by decide +kernel)

theorem controls_inside_rejects_silent_bell :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `ESC P`, then BEL: the terminal rings the bell within the string, as it would before it,
  -- where one that kept the string silent would not
  have same :=
    congrArg (·.bell)
      (((h (Vt.Vt.init 2 1) [0x1B, 0x50] 0x07 (by decide +kernel)).2.2
            ⟨0x50, [], rfl, .inl rfl, by simp⟩).2
        (by decide +kernel))
  exact absurd same (by decide +kernel)

theorem controls_inside_rejects_repeatless :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  intro h
  -- `x`, then `ESC [` and a line feed within it: the line feed keeps the `x` that REP repeats,
  -- as one before the sequence would, where a terminal that dropped it there would repeat nothing
  have same :=
    ((h ((Vt.Vt.init 2 1).feed [0x78]) [0x1B, 0x5B] 0x0A (by decide +kernel)).1
        (.inr ⟨[], rfl, by simp⟩) (by decide) (by decide) (by decide) (by decide)).1
  exact absurd same (by decide +kernel)

theorem controls_between (v : Vt.Vt) (pre : List UInt8) (c : UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) :
    (Vt.OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.Vt.quiesce (v.feed (pre ++ [c]))).feed [0x7F] = v.feed [c] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [c]))).feed pre = v.feed (pre ++ [c])) ∧
      (Vt.OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        (Vt.Vt.quiesce (v.feed (pre ++ [0x1B, c]))).feed [0x7F] = v.feed [c] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [0x1B, c]))).feed (pre ++ [0x1B]) =
            v.feed (pre ++ [0x1B, c])) ∧
      (Vt.OpenCommand pre →
        (Vt.Vt.quiesce (v.feed (pre ++ [0x07]))).feed [0x7F] = v.feed [0x07] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [0x07]))).feed pre = v.feed (pre ++ [0x07])) :=
  Vt.Held.controls_between v pre c hv between

theorem controls_between_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [c])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [c])) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x1B, c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x1B, c])))
                    (pre ++ [0x1B]) =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [0x1B, c])) ∧
            (Vt.OpenCommand pre →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x07])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    [0x07] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x07])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [0x07])) := by
  intro h
  -- `a`, then `ESC [` and BS: the terminal backs up a column within the sequence, as BS does
  -- between sequences, where one that dropped the BS as REP held `a` would leave the cursor after
  -- the `a`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h _ [0x1B, 0x5B] 0x08 (.feed (.init 3 1) [0x61]) (by decide +kernel)).1
          (.inr ⟨[], rfl, by simp⟩) (by decide) (by decide) (by decide) (by decide)).1
  exact absurd same (by decide +kernel)

theorem controls_between_rejects_lost_parameter :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [c])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [c])) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x1B, c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x1B, c])))
                    (pre ++ [0x1B]) =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [0x1B, c])) ∧
            (Vt.OpenCommand pre →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x07])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [0x07] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x07])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [0x07])) := by
  intro h
  -- `a`, then `ESC [ 2` and BS: quiesced and fed `ESC [ 2` again, the terminal holds the parameter
  -- that it held after the BS, by which CUF moves the cursor, where one that lost the parameter at
  -- the BS as REP held `a` would move it one column
  have same :=
    congrArg (fun (w : Vt.Vt) => (w.feed [0x43]).cursorPos)
      ((h _ [0x1B, 0x5B, 0x32] 0x08 (.feed (.init 3 1) [0x61]) (by decide +kernel)).1
          (.inr ⟨[0x32], rfl, by decide⟩) (by decide) (by decide) (by decide) (by decide)).2
  exact absurd same (by decide +kernel)

theorem feed_decodes (v : Vt.Vt) (bytes : List UInt8) (b : UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (high : ∀ x ∈ bytes, 0x80 ≤ x) (ascii : b < 0x80) :
    v.feed (bytes ++ [b]) = v.feed ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) :=
  Vt.Decode.feed_decodes v bytes b hv between high ascii

theorem feed_decodes_rejects_overlong :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- C1 81, an overlong `A`, then `A`: C1 begins no character, so each byte reads as U+FFFD, where
  -- a terminal that decoded the overlong form would print a second `A`
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0xC1, 0x81] 0x41 (.init 4 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_decodes_rejects_truncated_dropped :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- E2 82, the start of `€`, cut short by `A`: the two bytes read as one U+FFFD, where a terminal
  -- that dropped them would print `A` alone
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0xE2, 0x82] 0x41 (.init 4 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_decodes_rejects_continuations_merged :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- two continuation bytes alone, then `A`: each reads as a U+FFFD of its own, where a terminal
  -- that merged them would print one
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0x80, 0x80] 0x41 (.init 4 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_decodes_rejects_surrogate_merged :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              (bytes ++ [b]) =
            Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  intro h
  -- ED A0 80, a surrogate's UTF-8 form, then `A`: A0 cannot follow ED, so the three bytes read as
  -- three U+FFFD, where a terminal that merged them would print one
  have same :=
    congrArg Vt.Vt.cursorPos
      (h _ [0xED, 0xA0, 0x80] 0x41 (.init 5 1) (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem char_cut (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre)
    (cut : Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b]) :
    v.feed (pre ++ [b]) = v.feed [0xEF, 0xBF, 0xBD, b] :=
  Vt.Held.char_cut v pre b between unfinished cut

theorem char_cut_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b] →
          Vt.Ref.readsAs [0xC2, 0x41] [0x41] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0xC2, 0x41] [0x41] Vt.Vt.feed v [0xEF, 0xBF, 0xBD, b] := by
  intro h
  -- C2, which begins a character of two bytes, then `A`: the terminal draws U+FFFD and then the
  -- `A`, where one that dropped the C2 would draw the `A` alone
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 3 1) [0xC2] 0x41 (by decide +kernel)
        (.inr (.inr (.inr (.inr ⟨'\u0080', 1, by decide, by decide, by decide⟩)))) (by decide))
  exact absurd same (by decide +kernel)

theorem char_cut_rejects_lead_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b] →
          Vt.Ref.readsAs [0xC2, 0xC2] [0xC2] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0xC2, 0xC2] [0xC2] Vt.Vt.feed v [0xEF, 0xBF, 0xBD, b] := by
  intro h
  -- C2, then C2 again: the second cuts the first short, for which the terminal draws U+FFFD, where
  -- one that dropped the first would draw nothing yet
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 3 1) [0xC2] 0xC2 (by decide +kernel)
        (.inr (.inr (.inr (.inr ⟨'\u0080', 1, by decide, by decide, by decide⟩)))) (by decide))
  exact absurd same (by decide +kernel)

theorem vt_holds (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre) : v.feed pre = v.feed (Vt.Ref.held pre) :=
  Vt.Held.vt_holds v pre between unfinished

theorem vt_holds_rejects_newest :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.oscNewest Vt.Vt.feed v pre = Vt.Ref.oscNewest Vt.Vt.feed v (Vt.Ref.held pre) := by
  intro h
  -- an OSC whose payload is `1` and then 2048 `0`s: the terminal keeps the first 2048 bytes, the
  -- `1` among them, where one that kept the newest would hold only `0`s
  have hok :
    ∀ x ∈ (0x31 :: List.replicate 2048 0x30 : List UInt8),
      x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rw [List.eq_of_mem_replicate hx]
      decide
  have same :=
    congrArg (·.pstate)
      (h (Vt.Vt.init 1 1) (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30) (by decide +kernel)
        (.inr (.inr (.inl ⟨_, [], (List.append_nil _).symm, hok, .inl rfl⟩))))
  have hl :
    Vt.Ref.oscNewest Vt.Vt.feed (Vt.Vt.init 1 1)
        (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30) =
      (Vt.Vt.init 1 1).feed (0x1B :: 0x5D :: 0x30 :: List.replicate 2047 0x30) := by
    unfold Vt.Ref.oscNewest
    rw [ite_eq_left (by decide +kernel)]
    exact congrArg _ (by decide +kernel)
  have hr :
    Vt.Ref.oscNewest Vt.Vt.feed (Vt.Vt.init 1 1)
        (Vt.Ref.held (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30)) =
      (Vt.Vt.init 1 1).feed (0x1B :: 0x5D :: 0x31 :: List.replicate 2047 0x30) := by
    have hheld :
      Vt.Ref.held (0x1B :: 0x5D :: 0x31 :: List.replicate 2048 0x30) =
        0x1B :: 0x5D :: 0x31 :: List.replicate 2047 0x30 := by
      decide +kernel
    rw [hheld]
    unfold Vt.Ref.oscNewest
    rw [ite_eq_right (by decide +kernel)]
  rw [hl, hr] at same
  have hg : (Vt.Vt.init 1 1).pstate = .ground := rfl
  have hu : (Vt.Vt.init 1 1).u8need = 0 := rfl
  have hok0 :
    ∀ x ∈ (0x30 :: List.replicate 2047 0x30 : List UInt8),
      x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A := by
    intro x hx
    obtain rfl : x = 0x30 := by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact List.eq_of_mem_replicate hx
    decide
  have hok1 :
    ∀ x ∈ (0x31 :: List.replicate 2047 0x30 : List UInt8),
      x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A :=
    fun x hx =>
    hok x
      (by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact
            List.mem_cons_of_mem _
              (List.mem_replicate.mpr ⟨by omega, (List.eq_of_mem_replicate hx)⟩))
  obtain ⟨a0, t0, h0, e0⟩ := Vt.Held.osc_first _ hg hu 0x30 _ hok0
  obtain ⟨a1, t1, h1, e1⟩ := Vt.Held.osc_first _ hg hu 0x31 _ hok1
  rw [h0, h1] at same
  have hacc : a0 = a1 := by injection same
  rw [hacc, e1] at e0
  exact absurd (List.cons.inj e0).1 (by decide)

end Terminal
