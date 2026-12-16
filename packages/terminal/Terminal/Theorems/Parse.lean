module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Mediation
public import Terminal.CoreCode.Title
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

/-! # Part 2 of `Challenge.lean`: what output does from a boundary

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem feed_inert (v : Vt.Vt) (bytes : List UInt8) (between : v.atBoundary = true)
    (nonempty : bytes ≠ [])
    (inert : ∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) :
    v.feed bytes = v.feed [0x7F] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  -- between sequences, each inert byte clears REP's character and keeps the rest, as DEL does
  have step (w : Vt.Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) (b : UInt8)
    (hb : b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) :
    w.step b = { w with last := none } := by
    have hosc : ∀ acc e, w.pstate ≠ .osc acc e := by
      intro acc e
      rw [hg]
      simp
    have hstr : ∀ sos, w.pstate ≠ .str sos true := by
      intro sos
      rw [hg]
      simp
    have hc1 : ∀ p, w.pstate ≠ .c1 p := by
      intro p
      rw [hg]
      simp
    refine Eq.trans ?_ (Vt.settle_false hg hu)
    rcases hb with del | low | ⟨above, below, notEsc, notSub⟩
    · subst del
      exact Vt.step_del_inert hu hosc hstr hc1
    · have below : b < 0x20 := by
        simp only [UInt8.lt_iff_toNat_lt] at low ⊢
        simp only [UInt8.reduceToNat] at low ⊢
        omega
      have notEsc : b ≠ 0x1B := by
        rintro rfl
        exact absurd low (by decide)
      have notCan : b ≠ 0x18 := by
        rintro rfl
        exact absurd low (by decide)
      have notSub : b ≠ 0x1A := by
        rintro rfl
        exact absurd low (by decide)
      exact Vt.step_c0_inert below (.inl low) notEsc notCan notSub hu hosc hstr hc1
    · by_cases can : b = 0x18
      · -- CAN, with no sequence to cancel, does nothing
        subst can
        rw [Vt.step_of_ground 0x18 hg, Vt.abortUtf8_idle 0x18 hu,
          Vt.prints_ctl w (.inl (by decide))]
        rfl
      · exact Vt.step_c0_inert below (.inr above) notEsc can notSub hu hosc hstr hc1
  -- once it is cleared, further inert bytes change nothing
  have rest :
    ∀ l : List UInt8,
      (∀ b ∈ l, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
        l.foldl Vt.Vt.step { v with last := none } = { v with last := none } := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons b l ih =>
      intro hl
      rw [List.foldl_cons, step { v with last := none } ground.1 ground.2 b (hl b (by simp))]
      exact ih (fun b hb => hl b (by simp [hb]))
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  show l.foldl Vt.Vt.step (v.step b) = v.step 0x7F
  rw [step v ground.1 ground.2 b (inert b (by simp)), step v ground.1 ground.2 0x7F (.inl rfl)]
  exact rest l (fun b' hb' => inert b' (by simp [hb']))

theorem feed_inert_rejects_print :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        v.atBoundary = true →
          bytes ≠ [] →
          (∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
          (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x7F then 0x3F else b))
              v bytes =
            (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x7F then 0x3F else b))
              v [0x7F] := by
  intro h
  -- a NUL, which moves no cursor, where the `?` the wrong part prints for DEL moves it
  have same :=
    congrArg Vt.Vt.cursorPos (h (Vt.Vt.init 2 2) [0x00] (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem feed_inert_rejects_sub :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        v.atBoundary = true →
          bytes ≠ [] →
          (∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
          (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x18 then 0x1A else b))
              v bytes =
            (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x18 then 0x1A else b))
              v [0x7F] := by
  intro h
  -- a CAN, which moves no cursor, where the SUB the wrong part reads draws `␦` and moves it
  have same :=
    congrArg Vt.Vt.cursorPos (h (Vt.Vt.init 2 2) [0x18] (by decide +kernel) (by decide) (by decide))
  exact absurd same (by decide +kernel)

theorem del_forgets (v : Vt.Vt) (between : v.atBoundary = true) :
    (v.feed [0x7F]).repeats = none ∧
      Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (v.feed [0x7F]) ∧
      (v.feed [0x7F]).getPen = v.getPen ∧
      (v.feed [0x7F]).getModes = v.getModes ∧
      (v.feed [0x7F]).scrollback = v.scrollback ∧
      (v.feed [0x7F]).windowTitle = v.windowTitle ∧
      (v.feed [0x7F]).atBoundary = true ∧
      (v.repeats = none → v.feed [0x7F] = v) ∧
      ∀ b : UInt8, b < 0x80 → b ≠ 0x1B → (v.feed [0x7F]).feed [b] = v.feed [b] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  rw [Vt.Conform.del_feed ground.1 ground.2]
  refine
    ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, between, fun h => ?_,
      fun b low notEsc => ?_⟩
  · exact (Vt.settle_false ground.1 ground.2).symm.trans (Vt.settle_of_none false h)
  · -- a byte below 0x80 but ESC leaves, from ground, the terminal it leaves whatever character
    -- REP held
    have hb : b.toNat < 128 := UInt8.lt_iff_toNat_lt.mp low
    have he : ¬b.toNat = 27 := fun e => notEsc (UInt8.toNat_inj.mp e)
    rw [Render.feed1, Render.feed1]
    exact (Vt.ground_low (v := v) ground.1 hb he).symm

theorem del_forgets_rejects_kept :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).repeats = none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]) ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).getPen = v.getPen ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).getModes = v.getModes ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).scrollback = v.scrollback ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).windowTitle = v.windowTitle ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).atBoundary = true ∧
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F] = v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F])
                    [b] =
                  Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [b] := by
  intro h
  -- a printed `A`, which DEL takes from REP and a DEL read as nothing leaves it
  exact absurd (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel)).1 (by decide +kernel)

theorem del_forgets_rejects_backspace :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).repeats = none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]) ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).getPen = v.getPen ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).getModes = v.getModes ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).scrollback = v.scrollback ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).windowTitle = v.windowTitle ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).atBoundary = true ∧
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F] = v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed
                    (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]) [b] =
                  Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [b] := by
  intro h
  -- a printed `A` leaves the cursor after it, where DEL leaves it and a backspace moves it back
  exact
    absurd (h ((Vt.Vt.init 2 1).feed [0x41]) (by decide +kernel)).2.1.2.2.2.1 (by decide +kernel)

theorem del_forgets_rejects_tabless :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).repeats =
              none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                [0x7F]) ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).getPen =
              v.getPen ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).getModes =
              v.getModes ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).scrollback =
              v.scrollback ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).windowTitle =
              v.windowTitle ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).atBoundary =
              true ∧
            (v.repeats = none →
              Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F] =
                v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats
                      v [0x7F])
                    [b] =
                  Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                    [b] := by
  intro h
  -- `a` on a screen ten columns wide, then DEL and a TAB: the TAB stops at column 8 as it would
  -- after the `a` alone, where one that cleared the tab stops at DEL as REP held `a` would send it
  -- to the margin
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h ((Vt.Vt.init 10 1).feed [0x61]) (by decide +kernel)).2.2.2.2.2.2.2.2 0x09 (by decide)
        (by decide))
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8)
    (between : v.atBoundary = true) (unimplemented : Vt.Unimplemented marker params final) :
    v.feed (Stream.Token.csi marker params final).bytes = v.feed [0x7F] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  obtain ⟨h1, h2, ⟨k, rfl, hk1, hk2, hn⟩ | ⟨rfl, rfl, hlen⟩⟩ := unimplemented
  · exact Vt.Marked.marked_keeps ground.1 ground.2 hk1 hk2 params h1 h2 hn
  · exact Vt.Marked.himouse_keeps ground.1 ground.2 params hlen

theorem unimplemented_keeps_rejects_unmarked :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.markerless Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.markerless Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.scrollback.length)
      (h ((Vt.Vt.init 1 2).feed [0x78]) (some 0x3F) [1, 1, 0] 0x53 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3F, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_graphics_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
              (Vt.Ref.csi [1, 1, 0] 0x53) Vt.Vt.feed v
              (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
              (Vt.Ref.csi [1, 1, 0] 0x53) Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.scrollback.length)
      (h ((Vt.Vt.init 1 2).feed [0x78]) (some 0x3F) [1, 1, 0] 0x53 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3F, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_title_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x54).bytes (Vt.Ref.csi [] 0x54)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x54).bytes (Vt.Ref.csi [] 0x54)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 2).feed [0x78]) (some 0x3E) [] 0x54 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_cursor_save :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1] 0x73).bytes (Vt.Ref.csi [] 0x73)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1] 0x73).bytes (Vt.Ref.csi [] 0x73)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => (w.feed [0x1B, 0x38]).cursorPos)
      (h ((Vt.Vt.init 2 1).feed [0x41]) (some 0x3F) [1] 0x73 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3F, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_margins_down :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x65).bytes (Vt.Ref.csi [] 0x65)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x65).bytes (Vt.Ref.csi [] 0x65)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 1 2) (some 0x3E) [] 0x65 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_format_home :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x66).bytes (Vt.Ref.csi [] 0x66)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x66).bytes (Vt.Ref.csi [] 0x66)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.cursorPos
      (h ((Vt.Vt.init 2 1).feed [0x41]) (some 0x3E) [] 0x66 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_format_tabs :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [3] 0x67).bytes (Vt.Ref.csi [3] 0x67)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [3] 0x67).bytes (Vt.Ref.csi [3] 0x67)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => (w.feed [0x09]).cursorPos)
      (h (Vt.Vt.init 10 1) (some 0x3E) [3] 0x67 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_marked_erase :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [2] 0x4A).bytes (Vt.Ref.csi [2] 0x4A)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [2] 0x4A).bytes (Vt.Ref.csi [2] 0x4A)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 1).feed [0x78]) (some 0x3E) [2] 0x4A (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_marked_insert :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [4] 0x68).bytes (Vt.Ref.csi [4] 0x68)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [4] 0x68).bytes (Vt.Ref.csi [4] 0x68)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.getModes
      (h (Vt.Vt.init 1 1) (some 0x3E) [4] 0x68 (by decide +kernel)
        ⟨by decide, by decide, Or.inl ⟨0x3E, rfl, by decide, by decide, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem unimplemented_keeps_rejects_mouse_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi none [1, 1, 1, 1, 2] 0x54).bytes (Vt.Ref.csi [1] 0x54)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi none [1, 1, 1, 1, 2] 0x54).bytes (Vt.Ref.csi [1] 0x54)
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 2).feed [0x78]) none [1, 1, 1, 1, 2] 0x54 (by decide +kernel)
        ⟨by decide, by decide, Or.inr ⟨rfl, rfl, by decide⟩⟩)
  exact absurd same (by decide +kernel)

theorem selective_erase (v : Vt.Vt) (params : List Nat) (final : UInt8)
    (between : v.atBoundary = true) (erases : final = 0x4A ∨ final = 0x4B) :
    v.feed (Stream.Token.csi (some 0x3F) params final).bytes =
      v.feed (Stream.Token.csi none params final).bytes := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  exact Vt.Marked.selective_feed ground.1 ground.2 params erases

theorem selective_erase_rejects_decsed_ignored :
    ¬∀ (v : Vt.Vt) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          (final = 0x4A ∨ final = 0x4B) →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4A).bytes [] Vt.Vt.feed v
              (Stream.Token.csi (some 0x3F) params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4A).bytes [] Vt.Vt.feed v
              (Stream.Token.csi none params final).bytes := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 1).feed [0x78]) [2] 0x4A (by decide +kernel) (.inl rfl))
  exact absurd same (by decide +kernel)

theorem selective_erase_rejects_decsel_ignored :
    ¬∀ (v : Vt.Vt) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          (final = 0x4A ∨ final = 0x4B) →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4B).bytes [] Vt.Vt.feed v
              (Stream.Token.csi (some 0x3F) params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4B).bytes [] Vt.Vt.feed v
              (Stream.Token.csi none params final).bytes := by
  intro h
  have same :=
    congrArg (fun w : Vt.Vt => w.getRow 0)
      (h ((Vt.Vt.init 1 1).feed [0x78]) [2] 0x4B (by decide +kernel) (.inr rfl))
  exact absurd same (by decide +kernel)

theorem late_marker_keeps (v : Vt.Vt) (body : List UInt8) (final : UInt8)
    (between : v.atBoundary = true) (late : Vt.LateMarked body)
    (ends : 0x40 ≤ final ∧ final ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [final]) = v.feed [0x7F] := by
  have ground : v.pstate = .ground ∧ v.u8need = 0 := by simpa [Vt.Vt.atBoundary] using between
  exact Vt.Marked.late_marked_keeps ground.1 ground.2 late ends.1 ends.2

theorem late_marker_keeps_rejects_remarked :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (final : UInt8),
        v.atBoundary = true →
          Vt.LateMarked body →
          0x40 ≤ final ∧ final ≤ 0x7E →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x3E, 0x31, 0x3F, 0x68] [0x1B, 0x5B, 0x3F, 0x31, 0x68]
              Vt.Vt.feed v ([0x1B, 0x5B] ++ body ++ [final]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x3E, 0x31, 0x3F, 0x68] [0x1B, 0x5B, 0x3F, 0x31, 0x68]
              Vt.Vt.feed v [0x7F] := by
  intro h
  have same :=
    congrArg Vt.Vt.getModes
      (h (Vt.Vt.init 1 1) [0x3E, 0x31, 0x3F] 0x68 (by decide +kernel)
        ⟨by decide, [0x3E, 0x31], 0x3F, [], rfl, by simp, by decide, by decide⟩
        ⟨by decide, by decide⟩)
  exact absurd same (by decide +kernel)

theorem feed_cancels (v : Vt.Vt) (pre : List UInt8) (k : UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre) (escaped : pre.head? = some 0x1B)
    (cancels : k = 0x18 ∨ k = 0x1A) : v.feed (pre ++ [k]) = v.feed [k] :=
  Vt.Controls.feed_cancels v pre k between unfinished escaped cancels

theorem feed_cancels_rejects_csi_kept :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x18] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x18] [0x1B, 0x5B] Vt.Vt.feed v [k] := by
  intro h
  -- `ESC [` and CAN: CAN ends the control sequence, which a terminal that kept it would still be
  -- in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5B] 0x18 (by decide +kernel) (Or.inr (Or.inl ⟨[], rfl, by simp⟩))
        rfl (Or.inl rfl))
  exact absurd same (by decide +kernel)

theorem feed_cancels_rejects_osc_kept :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x1A] [0x1B, 0x5D] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x1A] [0x1B, 0x5D] Vt.Vt.feed v [k] := by
  intro h
  -- `ESC ]` and SUB: SUB ends the OSC, which a terminal that kept it would still be in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D] 0x1A (by decide +kernel)
        (Or.inr (Or.inr (Or.inl ⟨[], [], rfl, by simp, Or.inl rfl⟩))) rfl (Or.inr rfl))
  exact absurd same (by decide +kernel)

theorem feed_cancels_rejects_printed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x18] [0x5B, 0x31] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x18] [0x5B, 0x31] Vt.Vt.feed v [k] := by
  intro h
  -- `ESC [ 1` and CAN: the sequence prints nothing, where a terminal that printed what followed
  -- its ESC would move the cursor past `[1`
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 3 1) [0x1B, 0x5B, 0x31] 0x18 (by decide +kernel)
        (Or.inr (Or.inl ⟨[0x31], rfl, by decide⟩)) rfl (Or.inl rfl))
  exact absurd same (by decide +kernel)

theorem c1_ignored (v : Vt.Vt) (c : Char)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (c1 : 0x80 ≤ c.toNat ∧ c.toNat < 0xA0) :
    v.feed (String.utf8EncodeChar c) = v.feed [0x7F] := Vt.Controls.c1_ignored v c hv between c1

theorem c1_ignored_rejects_replaced :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed v [0x7F] := by
  intro h
  -- U+009B, CSI's C1 form, which the terminal ignores, where one that replaced it would print
  -- U+FFFD
  have same := congrArg Vt.Vt.cursorPos (h _ '\u009B' (.init 3 1) (by decide +kernel) (by decide))
  exact absurd same (by decide +kernel)

theorem c1_ignored_rejects_executed :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed v [0x7F] := by
  intro h
  -- U+0085, NEL's C1 form, which the terminal ignores, where one that executed it would move the
  -- cursor to the next line
  have same := congrArg Vt.Vt.cursorPos (h _ '\u0085' (.init 2 2) (by decide +kernel) (by decide))
  exact absurd same (by decide +kernel)

theorem c1_ignored_rejects_skipped :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `a`, then U+0080, which the terminal ignores as it ignores DEL, leaving REP no character,
  -- where one that skipped it would still repeat the `a`
  have same :=
    congrArg Vt.Vt.repeats (h _ '\u0080' (.feed (.init 3 1) [0x61]) (by decide +kernel) (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) (high : 0xA0 ≤ b ∧ b < 0xFF) :
    v.feed (pre ++ [b]) = v.feed (pre ++ [b - 0x80]) :=
  Vt.Controls.high_folded v pre b between opening high

theorem high_folded_rejects_csi_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  intro h
  -- `ESC [` and C2, which the terminal reads as `B`, ending the sequence, which a terminal that
  -- dropped C2 would still be in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 2) [0x1B, 0x5B] 0xC2 (by decide +kernel) (Or.inr (Or.inl ⟨[], rfl, by simp⟩))
        (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded_rejects_csi_cancelled :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B, 0x18] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B, 0x18] Vt.Vt.feed v
              (pre ++ [b - 0x80]) := by
  intro h
  -- `ESC [` and C2, which the terminal reads as `B`, CUD, moving the cursor down, where one that
  -- read C2 as CAN would cancel the sequence
  have same :=
    congrArg Vt.Vt.cursorPos
      (h (Vt.Vt.init 2 2) [0x1B, 0x5B] 0xC2 (by decide +kernel) (Or.inr (Or.inl ⟨[], rfl, by simp⟩))
        (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded_rejects_esc_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0xC2] [0x1B] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0xC2] [0x1B] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  intro h
  -- ESC and C2, which the terminal reads as `B`, ending the escape sequence, which a terminal
  -- that dropped C2 would still be in
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B] 0xC2 (by decide +kernel) (Or.inl ⟨[], rfl, by simp⟩) (by decide))
  exact absurd same (by decide +kernel)

theorem high_folded_rejects_inter_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x28, 0xB0] [0x1B, 0x28] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x28, 0xB0] [0x1B, 0x28] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  intro h
  -- `ESC (` and B0, which the terminal reads as `0`, designating DEC Special Graphics, where one
  -- that dropped B0 would still be in the escape sequence
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x28] 0xB0 (by decide +kernel) (Or.inl ⟨[0x28], rfl, by decide⟩)
        (by decide))
  exact absurd same (by decide +kernel)

theorem c1_inside (v : Vt.Vt) (pre : List UInt8) (c b : UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) (c1 : 0x80 ≤ c ∧ c < 0xA0) :
    (0x21 ≤ b ∧ b ≤ 0x7F → v.feed (pre ++ [c, b]) = v.feed (pre ++ [b])) ∧
      (¬(0x21 ≤ b ∧ b ≤ 0x7F) → v.feed (pre ++ [c, b]) = v.feed [b]) ∧
      v.feed (pre ++ [0xFF]) = v.feed [0x7F] := Vt.Controls.c1_inside v pre c b between opening c1

theorem c1_inside_rejects_aborted :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `ESC [`, 9B and `m`: the sequence goes on past the C1 byte to SGR 0, where a terminal that
  -- abandoned it at 9B would print the `m`
  have same :=
    congrArg Vt.Vt.cursorPos
      ((h (Vt.Vt.init 3 1) [0x1B, 0x5B] 0x9B 0x6D (by decide +kernel)
            (Or.inr (Or.inl ⟨[], rfl, by simp⟩)) (by decide)).1
        (by decide))
  exact absurd same (by decide +kernel)

theorem c1_inside_rejects_resumed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `ESC [`, 9B and a space: the space leaves the sequence and prints, where a terminal that went
  -- on with the sequence would read it as an intermediate byte
  have same :=
    congrArg Vt.Vt.atBoundary
      ((h (Vt.Vt.init 3 1) [0x1B, 0x5B] 0x9B 0x20 (by decide +kernel)
            (Or.inr (Or.inl ⟨[], rfl, by simp⟩)) (by decide)).2.1
        (by decide))
  exact absurd same (by decide +kernel)

theorem c1_inside_rejects_ff_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v [0x7F] := by
  intro h
  -- `ESC [` and FF, which leaves the sequence, where a terminal that dropped FF would still be in
  -- it
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 3 1) [0x1B, 0x5B] 0x80 0x41 (by decide +kernel)
          (Or.inr (Or.inl ⟨[], rfl, by simp⟩)) (by decide)).2.2
  exact absurd same (by decide +kernel)

theorem escape_ends (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (inside : Vt.OpenString pre) (escape : 0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C) :
    v.feed (pre ++ [0x1B, b]) = v.feed [0x1B, b] :=
  Vt.Controls.escape_ends v pre b between inside escape

theorem escape_ends_rejects_absorbed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x37] [0x1B, 0x5D] Vt.Vt.feed v (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x37] [0x1B, 0x5D] Vt.Vt.feed v [0x1B, b] := by
  intro h
  -- `ESC ]`, then `ESC 7`: the escape ends the OSC and saves the cursor, where a terminal that
  -- absorbed it would still be in the OSC
  have same :=
    congrArg Vt.Vt.atBoundary
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D] 0x37 (by decide +kernel) (Or.inl ⟨[], rfl, by simp⟩)
        (by decide))
  exact absurd same (by decide +kernel)

theorem escape_ends_rejects_terminated :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x37]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07, 0x1B, 0x37] Vt.Vt.feed v (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x37]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07, 0x1B, 0x37] Vt.Vt.feed v [0x1B, b] := by
  intro h
  -- `OSC 2 ; x`, then `ESC 7`: the escape abandons the OSC, which sets no title, where a terminal
  -- that took the escape for its end would set it
  have same :=
    congrArg Vt.Vt.windowTitle
      (h (Vt.Vt.init 2 1) [0x1B, 0x5D, 0x32, 0x3B, 0x78] 0x37 (by decide +kernel)
        (Or.inl ⟨[0x32, 0x3B, 0x78], rfl, by decide⟩) (by decide))
  exact absurd same (by decide +kernel)

theorem escape_ends_rejects_sos_rings :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x58, 0x07, 0x1B, 0x37] [0x07, 0x1B, 0x58, 0x1B, 0x37] Vt.Vt.feed v
              (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x58, 0x07, 0x1B, 0x37] [0x07, 0x1B, 0x58, 0x1B, 0x37] Vt.Vt.feed
              v [0x1B, b] := by
  intro h
  -- `ESC X` and BEL, then `ESC 7`: BEL is data in SOS, which rings no bell, where a terminal that
  -- rang it would
  have same :=
    congrArg (·.bell)
      (h (Vt.Vt.init 2 1) [0x1B, 0x58, 0x07] 0x37 (by decide +kernel)
        (Or.inr ⟨0x58, [0x07], rfl, Or.inr (Or.inl rfl), by decide⟩) (by decide))
  exact absurd same (by decide +kernel)

end Terminal
