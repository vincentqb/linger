module

import all Terminal.CoreCode.Mediation
public import Linger.Session.CoreSpec
import Linger.Session.Proofs.Machine

/-! # A connection outside the string the scanner passes

A connection that attached while the scanner passed a string (`Output.passes`) reads the rest of
the program's output as the scanner outside the string does (`Output.outside`). From the scanner
outside a string, a step leads to the outside of the scanner's own next state (`advance_outside`):
that state again while the string goes on, and the scanner's own once it ends. So over any bytes
the scanner outside a string stays the outside of the scanner's own while the string goes on
through them, and is the scanner's own from its end (`feed_outside`): the two differ after a chunk
exactly when the string went on through all of it (`continues_ptyOut`). -/

namespace Linger.Session.Outside

open Terminal Terminal.Mediation Terminal.Vt

/-- A scanner that passes no string is its own outside. -/
theorem outside_self (s : Scan) (h : Output.passes s = false) : Output.outside s = s := by
  induction s with
  | c1 inner ih =>
    simp only [Output.passes] at h
    simp only [Output.outside, ih h]
  | oscPass => simp [Output.passes] at h
  | strPass => simp [Output.passes] at h
  | _ => rfl

/-- A scanner that passes a string is not its own outside. -/
theorem outside_ne (s : Scan) (h : Output.passes s = true) : Output.outside s ≠ s := by
  induction s with
  | c1 inner ih =>
    simp only [Output.passes] at h
    simp only [Output.outside, ne_eq, Scan.c1.injEq]
    exact ih h
  | oscPass => simp [Output.outside]
  | strPass => simp [Output.outside]
  | _ => simp [Output.passes] at h

/-- The scanner outside a string passes none. -/
theorem passes_outside (s : Scan) : Output.passes (Output.outside s) = false := by
  induction s with
  | c1 inner ih => simpa [Output.outside, Output.passes] using ih
  | _ => simp [Output.outside, Output.passes]

/-- An escape's next state passes no string: it begins one at most. -/
theorem passes_escStep (b : UInt8) : Output.passes (escStep b).scan = false := by
  unfold escStep
  repeat' split
  all_goals simp [Output.passes]

/-- A byte in ground leads to no string. -/
theorem passes_groundStep (idle : Bool) (b : UInt8) :
    Output.passes (groundStep idle b).scan = false := by
  unfold groundStep
  repeat' split
  all_goals simp [Output.passes]

/-- Outside a string or within it, a byte read as it came leads to the outside of the next state of
the scanner within it. -/
theorem stepLow_outside (u v : Vt) (b : UInt8) (s : Scan) (h : Output.passes s = true) :
    (Scan.stepLow (Output.outside s) u v b).scan = Output.outside (Scan.stepLow s u v b).scan := by
  cases s with
  | oscPass escSeen =>
    cases escSeen
    · simp only [Output.outside, Scan.stepLow]
      repeat' split
      all_goals simp_all [Output.outside]
    · simp only [Output.outside, Scan.stepLow]
      repeat' split
      all_goals simp_all [Output.outside, outside_self _ (passes_escStep _)]
  | strPass escSeen rang =>
    cases escSeen
    · simp only [Output.outside, Scan.stepLow]
      repeat' split
      all_goals simp_all [Output.outside]
    · simp only [Output.outside, Scan.stepLow]
      repeat' split
      all_goals simp_all [Output.outside, outside_self _ (passes_escStep _)]
  | c1 inner => rfl
  | _ => simp [Output.passes] at h

/-- Outside a string or within it, a step leads to the outside of the next state of the scanner
within it: a CAN or SUB, a C1 byte or a byte read folded as the scanner within it reads it. -/
theorem step_outside (u v : Vt) (b : UInt8) (s : Scan) (h : Output.passes s = true) :
    (Scan.step (Output.outside s) u v b).scan = Output.outside (Scan.step s u v b).scan := by
  cases s with
  | c1 inner =>
    simp only [Output.passes] at h
    simp only [Output.outside, Scan.step]
    split
    · simp [Scan.cancel, Output.outside]
    · split
      · exact stepLow_outside u v b inner h
      · simp [outside_self _ (passes_groundStep _ _)]
  | oscPass escSeen =>
    simp only [Output.outside, Scan.step]
    split
    · simp [Scan.cancel, Output.outside]
    · cases escSeen
      · simp only [Scan.folds, Bool.false_eq_true, ↓reduceIte]
        exact stepLow_outside u v b (.oscPass false) rfl
      · simp only [Scan.folds, ↓reduceIte]
        by_cases hf : 128 ≤ fold b
        · by_cases hb : b < 160
          · simp [hf, hb, Output.outside]
          · simp [hf, hb, Output.outside]
        · simp only [hf, ↓reduceIte]
          exact stepLow_outside u v (fold b) (.oscPass true) rfl
  | strPass escSeen rang =>
    simp only [Output.outside, Scan.step]
    split
    · simp [Scan.cancel, Output.outside]
    · cases escSeen
      · simp only [Scan.folds, Bool.false_eq_true, ↓reduceIte]
        exact stepLow_outside u v b (.strPass false rang) rfl
      · simp only [Scan.folds, ↓reduceIte]
        by_cases hf : 128 ≤ fold b
        · by_cases hb : b < 160
          · simp [hf, hb, Output.outside]
          · simp [hf, hb, Output.outside]
        · simp only [hf, ↓reduceIte]
          exact stepLow_outside u v (fold b) (.strPass true rang) rfl
  | _ => simp [Output.passes] at h

/-- A state that is no control sequence a REP could end leaves the step as it is. -/
theorem advance_eq_step (u v : Vt) (b : UInt8) (s : Scan) (hc : ∀ rev, s.resumed b ≠ .csi rev)
    (hl : s.resumed b ≠ .csiLong) : Scan.advance s u v b = Scan.step s u v b := by
  unfold Scan.advance
  split
  · rename_i e _
    exact absurd e (hc _)
  · rename_i e _
    exact absurd e hl
  · rfl

/-- What a held C1 byte resumes within a string, or within the scanner outside it, is no control
sequence. -/
theorem resumed_not_csi (b : UInt8) (s : Scan) (h : Output.passes s = true) :
    ((∀ rev, s.resumed b ≠ .csi rev) ∧ s.resumed b ≠ .csiLong) ∧
      (∀ rev, (Output.outside s).resumed b ≠ .csi rev) ∧
      (Output.outside s).resumed b ≠ .csiLong := by
  cases s with
  | c1 inner =>
    simp only [Output.passes] at h
    simp only [Output.outside, Scan.resumed]
    cases inner <;> simp_all [Output.passes, Output.outside] <;> split <;> simp
  | oscPass => simp [Scan.resumed, Output.outside]
  | strPass => simp [Scan.resumed, Output.outside]
  | _ => simp [Output.passes] at h

/-- **A step outside a string leads to the outside of the step within it**: while the string goes
on, the scanner outside it again, and once it ends, the scanner's own next state. -/
theorem advance_outside (u v : Vt) (b : UInt8) (s : Scan) (h : Output.passes s = true) :
    (Scan.advance (Output.outside s) u v b).scan = Output.outside (Scan.advance s u v b).scan := by
  obtain ⟨⟨c, l⟩, ⟨c', l'⟩⟩ := resumed_not_csi b s h
  rw [advance_eq_step u v b s c l, advance_eq_step u v b _ c' l']
  exact step_outside u v b s h

/-- **The scanner outside a string over bytes**: the outside of the scanner's own while the string
goes on through them, the scanner passing a string before each byte and after the last, and the
scanner's own from the string's end. -/
theorem feed_outside (v : Vt) (s : Scan) (bytes : List UInt8) :
    (feed v (Output.outside s) bytes).scan =
      if
          (List.range (bytes.length + 1)).all fun k =>
            Output.passes (feed v s (bytes.take k)).scan then
        Output.outside (feed v s bytes).scan
      else (feed v s bytes).scan := by
  induction bytes generalizing v s with
  | nil =>
    cases h : Output.passes s
    · simp [feed, h, outside_self s h]
    · simp [feed, h]
  | cons b bs ih =>
    cases h : Output.passes s
    · have range :
        ((List.range ((b :: bs).length + 1)).all fun k =>
            Output.passes (feed v s ((b :: bs).take k)).scan) =
          false := by
        rw [List.range_succ_eq_map, List.all_cons]
        simp [feed, h]
      rw [range, outside_self s h]
      rfl
    · have range :
        ((List.range ((b :: bs).length + 1)).all fun k =>
            Output.passes (feed v s ((b :: bs).take k)).scan) =
          (List.range (bs.length + 1)).all fun k =>
            Output.passes
              (feed (v.step b) (Scan.advance s v (v.step b) b).scan (bs.take k)).scan := by
        rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
        simp only [List.take_zero, feed, h, Bool.true_and]
        rfl
      show
        (feed (v.step b) (Scan.advance (Output.outside s) v (v.step b) b).scan bs).scan =
          if _ then Output.outside (feed (v.step b) (Scan.advance s v (v.step b) b).scan bs).scan
          else (feed (v.step b) (Scan.advance s v (v.step b) b).scan bs).scan
      rw [advance_outside v (v.step b) b s h, ih, range]

/-- **Through a chunk of output, a string goes on exactly when the scanner outside it differs from
the scanner's own after the chunk** (`Output.continues`): the scanner outside it stays its outside
while it goes on, which differs from it, and is the scanner's own once it ends. -/
theorem continues_ptyOut (v : Vt) (s : Scan) (chunk : List UInt8) :
    Output.continues feed (v, s) (.ptyOut chunk) =
      ((feed v (Output.outside s) chunk).scan != (feed v s chunk).scan) := by
  simp only [Output.continues]
  rw [feed_outside]
  split
  · rename_i on
    have passes : Output.passes (feed v s chunk).scan = true := by
      have := List.all_eq_true.mp on chunk.length (List.mem_range.mpr (Nat.lt_succ_self _))
      simpa [List.take_length] using this
    simp [on, outside_ne _ passes]
  · rename_i off
    simp [off]

/-- **Once the scanner passes no string after bytes, the scanner outside a string reads them to the
scanner's own state**: whatever string they held has ended. -/
theorem feed_outside_quiet (v : Vt) (s : Scan) (bytes : List UInt8)
    (quiet : Output.passes (feed v s bytes).scan = false) :
    (feed v (Output.outside s) bytes).scan = (feed v s bytes).scan := by
  rw [feed_outside]
  split
  · exact outside_self _ quiet
  · rfl

end Linger.Session.Outside
