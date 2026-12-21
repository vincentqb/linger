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
import all Terminal.Proofs.Whole

/-! # Part 7 of `Challenge.lean`: reads and the mediator's scanner

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem vt_append (v : Vt.Vt) (a b : List UInt8) : v.feed (a ++ b) = (v.feed a).feed b :=
  Vt.feed_append v a b

theorem vt_append_rejects_dropped :
    ¬∀ (v : Vt.Vt) (a b : List UInt8),
        Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v (a ++ b) =
          Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v a) b := by
  intro h
  -- `a`, then `ESC [`, BS and `C` in one read: BS backs up a column and CUF moves one, where one
  -- that dropped a BS ending a read as REP held `a` would end a column further when `C` came in
  -- the next
  have same := congrArg Vt.Vt.cursorPos (h ((Vt.Vt.init 3 1).feed [0x61]) [0x1B, 0x5B, 0x08] [0x43])
  exact absurd same (by decide +kernel)

theorem feed_append (v : Vt.Vt) (s : Mediation.Scan) (a b : Render.Bytes) :
    Mediation.feed v s (a ++ b) =
      (Mediation.feed v s a).append
        (Mediation.feed (Mediation.feed v s a).vt (Mediation.feed v s a).scan b) :=
  Mediation.feed_append v s a b

theorem feed_append_rejects_unscanned :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (a b : Render.Bytes),
        (Stream.unscanned Mediation.feed) v s (a ++ b) =
          ((Stream.unscanned Mediation.feed) v s a).append
            ((Stream.unscanned Mediation.feed) ((Stream.unscanned Mediation.feed) v s a).vt
              ((Stream.unscanned Mediation.feed) v s a).scan b) := by
  intro h
  -- a primary device attributes request split after its ESC, which a mediator that forgets
  -- where its scanner stood no longer answers
  have := congrArg Mediation.Result.replies (h (Vt.Vt.init 2 1) .ground [0x1B] [0x5B, 0x63])
  exact absurd this (by decide +kernel)

theorem cancel_released (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8)
    (cancels : k = 0x18 ∨ k = 0x1A) :
    (Mediation.feed v s [k]).vt = v.feed [k] ∧
      (Mediation.feed v s [k]).scan = .ground ∧
      (Mediation.feed v s [k]).visible =
        s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
      (Mediation.feed v s [k]).replies = [] ∧
      (Mediation.feed v s [k]).asks = false ∧
      (Mediation.feed v s [k]).notice = none ∧
      (Mediation.feed v s [k]).marks = [] ∧ (Mediation.feed v s [k]).progress = none :=
  Vt.Controls.cancel_released v s k cancels

theorem cancel_released_rejects_ignored :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).progress = none := by
  intro h
  -- CAN, which the mediator releases, where one that ignored it would keep it from every client
  have := (h (Vt.Vt.init 2 1) .ground 0x18 (Or.inl rfl)).2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_alone :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.cancelsAlone Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).asks = false ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).notice = none ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).progress = none := by
  intro h
  -- an ESC held, then CAN: the mediator releases the ESC before CAN, where one that released CAN
  -- alone would keep the ESC from every client
  have := (h (Vt.Vt.init 2 1) .esc 0x18 (Or.inl rfl)).2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_answered :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).progress = none := by
  intro h
  -- `ESC [ 5` held, then CAN: the request is cancelled and goes unanswered, where a mediator that
  -- read CAN as `n` would answer the status report
  have := (h (Vt.Vt.init 2 1) (.csi [0x35, 0x5B, 0x1B]) 0x18 (Or.inl rfl)).2.2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_notified :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).progress = none := by
  intro h
  -- `OSC 9 ; x` held, then CAN: the notification is cancelled, where a mediator that read CAN as
  -- BEL would post it
  have :=
    (h (Vt.Vt.init 2 1) (.osc [0x78, 0x3B, 0x39, 0x5D, 0x1B] false) 0x18 (Or.inl rfl)).2.2.2.2.2.1
  exact absurd this (by decide +kernel)

theorem cancel_released_rejects_sub_passed :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.subPassed Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.subPassed Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.subPassed Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).asks = false ∧
            ((Stream.subPassed Mediation.feed) v s [k]).notice = none ∧
            ((Stream.subPassed Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).progress = none := by
  intro h
  -- SUB, which the mediator releases as CAN and the `␦` the terminal draws for it, where one that
  -- passed SUB on would leave each client to draw it as it may
  have := (h (Vt.Vt.init 2 1) .ground 0x1A (Or.inr rfl)).2.2.1
  exact absurd this (by decide +kernel)

theorem escape_released (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8)
    (escaped : Mediation.EscapedString s)
    (escape : 0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C) :
    Mediation.feed v s [b] =
      Mediation.Result.append
        { vt := v, scan := .esc,
          visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed, replies := [] }
        (Mediation.feed v .esc [b]) := Vt.Controls.escape_released v s b escaped escape

theorem escape_released_rejects_uncancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.escapeUncancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.escapeUncancelled Mediation.feed) v .esc [b]) := by
  intro h
  -- a passed OSC with its ESC held, then `7`: the mediator releases CAN, which ends the string for
  -- a client in it, where one that released no CAN would leave the client in the string
  have :=
    congrArg Mediation.Result.visible
      (h (Vt.Vt.init 2 1) (.oscPass true) 0x37 rfl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem escape_released_rejects_terminated :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.readsAs [0x37] [0x5C] Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.readsAs [0x37] [0x5C] Mediation.feed) v .esc [b]) := by
  intro h
  -- a passed OSC with its ESC held, then `7`: the ESC abandons the string, which the mediator ends
  -- with CAN, where one that read the `7` as the `\` of ST would end it as ST does
  have :=
    congrArg Mediation.Result.visible
      (h (Vt.Vt.init 2 1) (.oscPass true) 0x37 rfl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem escape_released_rejects_held_cancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.heldCancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.heldCancelled Mediation.feed) v .esc [b]) := by
  intro h
  -- an OSC held whole with its ESC, then `7`: clients were shown nothing of it, and the mediator
  -- shows them `ESC 7` alone, where one that wrote CAN first would show them a CAN in ground
  have :=
    congrArg Mediation.Result.visible
      (h (Vt.Vt.init 2 1) (.oscHeld .control [0x1B, 0x5D] 2 true) 0x37 rfl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem escape_released_rejects_withheld_cancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.withheldCancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.withheldCancelled Mediation.feed) v .esc [b]) := by
  intro h
  -- a withheld APC with its ESC, then `7`: clients were shown nothing of it, and the mediator
  -- shows them `ESC 7` alone, where one that wrote CAN first would show them a CAN in ground
  have :=
    congrArg Mediation.Result.visible
      (h (Vt.Vt.init 2 1) (.strDrop false true false false) 0x37 rfl (by decide +kernel))
  exact absurd this (by decide +kernel)

theorem scan_capped (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes)
    (within : s.capped = s) :
    (Mediation.feed v s bytes).scan.capped = (Mediation.feed v s bytes).scan :=
  Mediation.scan_capped v s bytes within

theorem scan_capped_rejects_hoarding :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes),
        s.capped = s →
          (Stream.hoarding Mediation.feed v s bytes).scan.capped =
            (Stream.hoarding Mediation.feed v s bytes).scan := by
  intro h
  -- an OSC of 255 payload bytes, one more than the scanner holds of one with its `ESC ]` in the
  -- state that holds one within `oscCap`: a scanner that held it there would hold more than that
  -- state's cap
  have same := h (Vt.Vt.init 1 1) .ground ([0x1B, 0x5D] ++ List.replicate 255 0x41) rfl
  exact absurd same (by decide +kernel)

theorem scan_capped_rejects_nested :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes),
        s.capped = s →
          (Stream.nested Mediation.feed v s bytes).scan.capped =
            (Stream.nested Mediation.feed v s bytes).scan := by
  intro h
  -- ESC, then CSI's C1 byte: the scanner holds the C1 byte within the escape sequence, and one
  -- that held it within another would hold two
  have same := h (Vt.Vt.init 1 1) .ground [0x1B, 0x9B] rfl
  exact absurd same (by decide +kernel)

theorem osc_whole (v : Vt.Vt) (p t : List UInt8)
    (plain : ∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A)
    (ends : t = [0x07] ∨ t = [0x1B, 0x5C])
    (fits : p.length + t.length + 2 ≤ Mediation.holdCap + 1) :
    (∀ k,
        k < p.length + t.length + 2 →
          (Mediation.feed v .ground (([0x1B, 0x5D] ++ p ++ t).take k)).visible = []) ∧
      (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ t)).visible =
        if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
          if (Stream.oscVerdict (Stream.titleKept (p.take Vt.oscKept))).written then
            [0x1B, 0x5D] ++ Stream.titleKept (p.take Vt.oscKept) ++ t
          else []
        else if (Stream.oscVerdict p).written then [0x1B, 0x5D] ++ p ++ t else [] :=
  Mediation.Whole.osc_whole_of v p t plain ends fits

theorem osc_whole_rejects_streaming :
    ¬∀ (v : Vt.Vt) (p t : List UInt8),
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (t = [0x07] ∨ t = [0x1B, 0x5C]) →
          p.length + t.length + 2 ≤ Mediation.holdCap + 1 →
          (∀ k,
              k < p.length + t.length + 2 →
                ((Stream.streamsLong Mediation.feed) v .ground
                      (([0x1B, 0x5D] ++ p ++ t).take k)).visible =
                  []) ∧
            ((Stream.streamsLong Mediation.feed) v .ground ([0x1B, 0x5D] ++ p ++ t)).visible =
              if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
                if (Stream.oscVerdict (Stream.titleKept (p.take Vt.oscKept))).written then
                  [0x1B, 0x5D] ++ Stream.titleKept (p.take Vt.oscKept) ++ t
                else []
              else if (Stream.oscVerdict p).written then [0x1B, 0x5D] ++ p ++ t else [] := by
  intro h
  -- a clipboard's set of 300 bytes, `52;c;` and 300 `A`s, then BEL: the mediator shows clients
  -- nothing of it before its end, where one that streamed an OSC longer than `oscCap` would show
  -- them its first 258 bytes before the rest came
  have :=
    (h (Vt.Vt.init 1 1) ([0x35, 0x32, 0x3B, 0x63, 0x3B] ++ List.replicate 300 0x41) [0x07]
          (by decide +kernel) (.inl rfl) (by decide +kernel)).1
      258 (by decide +kernel)
  exact absurd this (by decide +kernel)

private theorem split_flag_bytes (pts : List Nat) :
    [0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 pts =
      0x32 ::
        0x3B :: (List.replicate 2038 'a' ++ pts.map Char.ofNat).flatMap String.utf8EncodeChar := by
  rw [List.flatMap_append, Cut.utf8_as, Vt.Ref.utf8]
  rfl

private theorem split_flag_plain (pts : List Nat)
    (h : ∀ b ∈ Vt.Ref.utf8 pts, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    ∀ b ∈ [0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 pts,
      b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    · rw [List.eq_of_mem_replicate hb]
      decide
  · exact h b hb

private theorem split_flag_fits (pts : List Nat) (h : (Vt.Ref.utf8 pts).length ≤ 8) :
    ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 pts).length +
        ([0x07] : List UInt8).length +
        2 ≤
      Mediation.holdCap + 1 := by
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    Mediation.holdCap]
  omega

private theorem split_flag_cut :
    Stream.titleKept
        (List.take Vt.oscKept
          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB, 0x1F1F7])) =
      0x32 :: 0x3B :: List.replicate 2038 0x61 := by
  have hl :
    ((List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat).flatMap
          String.utf8EncodeChar).length =
      Vt.Ref.titleCap + 4 := by
    rw [List.flatMap_append, Cut.utf8_as, List.length_append, List.length_replicate]
    decide +kernel
  have hk :
    (0x32 ::
          0x3B ::
          (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat).flatMap
            String.utf8EncodeChar).length ≤
      Vt.oscKept := by
    rw [List.length_cons, List.length_cons, hl]
    decide
  rw [split_flag_bytes, List.take_of_length_le hk, ← List.take_of_length_le (Nat.le_of_eq hl),
    Cut.titleKept_take, Cut.titleCut_flag, Cut.utf8_as]

private theorem split_flag_kept :
    Stream.titleKept
        (List.take Vt.oscKept ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB])) =
      [0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB] := by
  have hl :
    ((List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat).flatMap String.utf8EncodeChar).length =
      Vt.Ref.titleCap := by
    rw [List.flatMap_append, Cut.utf8_as, List.length_append, List.length_replicate]
    decide +kernel
  have hk :
    (0x32 ::
          0x3B ::
          (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat).flatMap
            String.utf8EncodeChar).length ≤
      Vt.oscKept := by
    rw [List.length_cons, List.length_cons, hl]
    decide
  have hd :
    (List.drop 2
          (0x32 ::
            0x3B ::
            (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat).flatMap
              String.utf8EncodeChar)).length ≤
      Vt.Ref.titleCap :=
    Nat.le_of_eq hl
  rw [split_flag_bytes, List.take_of_length_le hk, ← Cut.kept_eq, Cut.kept_short hd]

private theorem two_number (rest : List UInt8) :
    Stream.oscNumber (0x32 :: 0x3B :: rest) = some 2 := rfl

private theorem two_verdict (rest : List UInt8) :
    Stream.oscVerdict (0x32 :: 0x3B :: rest) = Stream.titleVerdict false (0x32 :: 0x3B :: rest) :=
  rfl

private theorem split_flag_written :
    (Stream.oscVerdict
          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB])).written =
      true := by
  have hl :
    ¬(0x32 ::
            0x3B ::
            (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat).flatMap
              String.utf8EncodeChar).length =
        1 := by
    rw [List.length_cons, List.length_cons]
    omega
  have hd :
    List.drop 2
        (0x32 ::
          0x3B ::
          (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat).flatMap String.utf8EncodeChar) =
      (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat).flatMap String.utf8EncodeChar :=
    rfl
  rw [split_flag_bytes, two_verdict]
  unfold Stream.titleVerdict
  rw [ite_eq_right hl, hd, Cut.fromUTF8?_enc]
  rfl

private theorem split_flag_reads :
    (Mediation.feed (Vt.Vt.init 1 1) .ground
          ([0x1B, 0x5D] ++ ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) ++
            [0x07])).visible =
      [0x1B, 0x5D] ++ ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) ++
        [0x07] := by
  have hn :
    Stream.oscNumber ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) =
      some 2 := by
    rw [split_flag_bytes]
    exact two_number _
  rw [(osc_whole (Vt.Vt.init 1 1)
        ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) [0x07]
        (split_flag_plain [0x1F1EB] (by decide +kernel)) (.inl rfl)
        (split_flag_fits [0x1F1EB] (by decide +kernel))).2,
    ite_eq_left (Or.inr hn), split_flag_kept, ite_eq_left split_flag_written]

theorem osc_whole_rejects_split_flag :
    ¬∀ (v : Vt.Vt) (p t : List UInt8),
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (t = [0x07] ∨ t = [0x1B, 0x5C]) →
          p.length + t.length + 2 ≤ Mediation.holdCap + 1 →
          (∀ k,
              k < p.length + t.length + 2 →
                ((Stream.readsAs
                        ([0x1B, 0x5D] ++
                          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                            Vt.Ref.utf8 [0x1F1EB, 0x1F1F7]) ++
                          [0x07])
                        ([0x1B, 0x5D] ++
                          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) ++
                          [0x07])
                        Mediation.feed)
                      v .ground (([0x1B, 0x5D] ++ p ++ t).take k)).visible =
                  []) ∧
            ((Stream.readsAs
                    ([0x1B, 0x5D] ++
                      ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB, 0x1F1F7]) ++
                      [0x07])
                    ([0x1B, 0x5D] ++
                      ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) ++
                      [0x07])
                    Mediation.feed)
                  v .ground ([0x1B, 0x5D] ++ p ++ t)).visible =
              if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
                if (Stream.oscVerdict (Stream.titleKept (p.take Vt.oscKept))).written then
                  [0x1B, 0x5D] ++ Stream.titleKept (p.take Vt.oscKept) ++ t
                else []
              else if (Stream.oscVerdict p).written then [0x1B, 0x5D] ++ p ++ t else [] := by
  intro h
  have e :=
    (h (Vt.Vt.init 1 1) ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB, 0x1F1F7])
        [0x07] (split_flag_plain [0x1F1EB, 0x1F1F7] (by decide +kernel)) (.inl rfl)
        (split_flag_fits [0x1F1EB, 0x1F1F7] (by decide +kernel))).2
  rw [Stream.readsAs, ite_eq_left rfl, split_flag_reads] at e
  split at e
  next =>
    rw [split_flag_cut] at e
    split at e <;> exact absurd (congrArg List.length e) (by decide +kernel)
  next
    hne =>
    have hn :
      Stream.oscNumber
          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB, 0x1F1F7]) =
        some 2 := by
      rw [split_flag_bytes]
      exact two_number _
    exact absurd (Or.inr hn) hne

theorem lines_exact (v : Vt.Vt) (bytes : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (kept : Vt.mayErase bytes = false)
    (fits : (v.feed bytes).scrollback.length < Vt.sbCap) :
    (Mediation.feed v .ground bytes).lines =
      decide (v.scrollback.length < (v.feed bytes).scrollback.length) := by
  have room : (v.feed bytes).sb.data.size < Vt.sbCap := by
    rw [← Vt.ring_toList_length]
    exact fits
  rw [Mediation.feed_lines (Vt.good_of_liveReachable hv)
      (Vt.tracks_ground ((Vt.atBoundary_iff v).mp between).1 .outside) .ground bytes kept room]
  rw [show v.scrollback.length = v.sb.data.size from Vt.ring_toList_length _,
    show (v.feed bytes).scrollback.length = (v.feed bytes).sb.data.size from
      Vt.ring_toList_length _]

theorem lines_exact_rejects_lineless :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          (v.feed bytes).scrollback.length < Vt.sbCap →
          ((Stream.lineless Mediation.feed) v .ground bytes).lines =
            decide (v.scrollback.length < (v.feed bytes).scrollback.length) := by
  intro h
  -- a line feed on the one row of a fresh terminal, which moves that row into the history
  have :=
    h (Vt.Vt.init 2 1) [0x0A] (.init 2 1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  exact absurd this (by decide +kernel)

theorem lines_pushed (v : Vt.Vt) (bytes : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (kept : Vt.mayErase bytes = false)
    (lead : v.repeats = none ∨ Vt.repLed bytes = false) :
    (Mediation.feed v .ground bytes).lines =
      decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  -- the rows the output pushes onto `v`'s history it pushes onto the empty history `CSI 3 J`
  -- leaves, which then holds them: `CSI 3 J` also clears REP's character, which output that
  -- opens with no REP does not read, and which `v` may hold none of
  obtain ⟨rows, hl, hsb⟩ :=
    Mediation.feed_pushes (Vt.good_of_liveReachable hv)
      (Vt.tracks_ground ((Vt.atBoundary_iff v).mp between).1 .outside) .ground bytes kept {} v.title
      v.bell (Vt.mice v)
  have e :
    (Vt.Vt.feed
          { v with
            sb := {}, last := none }
          bytes).sb =
      ((Vt.alike v {} v.title v.bell (Vt.mice v)).feed bytes).sb := by
    rcases lead with hr | hr
    · rw [Vt.eq_of_unrep (x :=
          { v with
            sb := {}, last := none })
          (y := Vt.alike v {} v.title v.bell (Vt.mice v)) rfl hr.symm]
    · exact
        Vt.sb_of_unrep
          (Vt.feed_unrep bytes .ground
            { v with
              sb := {}, last := none }
            (Vt.alike v {} v.title v.bell (Vt.mice v)) ((Vt.atBoundary_iff v).mp between).1 rfl hr)
  rw [hl, Vt.feed_append, Vt.Conform.feed_eraseSaved between, Vt.scrollback_eq, e, hsb.toList,
    Vt.ring_toList_pushAll {} rows (by decide)]
  refine decide_eq_decide.mpr ((Vt.newest_ne_nil (rows.map Prod.fst)).trans ?_).symm
  simp

theorem lines_pushed_rejects_lineless :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          v.repeats = none ∨ Vt.repLed bytes = false →
          ((Stream.lineless Mediation.feed) v .ground bytes).lines =
            decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  intro h
  -- a line feed on the one row of a fresh terminal, which moves that row into the history
  have :=
    h (Vt.Vt.init 2 1) [0x0A] (.init 2 1) (by decide +kernel) (by decide +kernel) (.inr (by decide))
  exact absurd this (by decide +kernel)

theorem lines_pushed_rejects_counted :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          v.repeats = none ∨ Vt.repLed bytes = false →
          ((Stream.counted Vt.Vt.scrollback Mediation.feed) v .ground bytes).lines =
            decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  intro h
  -- a line feed on a terminal of one cell whose history is full: the row it pushes drops the
  -- oldest, so the history pushed a row but did not grow
  obtain ⟨E, hfull⟩ := Vt.feed_lineFeeds_cell 10000
  have hb : ((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)).atBoundary = true := by
    rw [hfull]
    rfl
  have hrhs :
    decide
        ((((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)).feed
              (Vt.Ref.eraseSaved ++ [0x0A])).scrollback ≠
          []) =
      true := by
    rw [Vt.feed_append, Vt.Conform.feed_eraseSaved hb, hfull]
    obtain ⟨E', hE'⟩ := Vt.step_lineFeed_cell {} E
    show
      decide
          ((Vt.Vt.step
                { Vt.Vt.init 1 1 with
                  sb := {}, ends := E }
                0x0A).scrollback ≠
            []) =
        true
    rw [hE']
    exact decide_eq_true (List.cons_ne_nil _ _)
  have hlhs :
    (Stream.counted Vt.Vt.scrollback Mediation.feed
          ((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)) .ground [0x0A]).lines =
      false := by
    -- stated of every terminal and every output, so that no step of this proof makes the
    -- kernel run the ten thousand line feeds
    have hc :
      ∀ (w : Vt.Vt) (bytes : List UInt8),
        (Stream.counted Vt.Vt.scrollback Mediation.feed w .ground bytes).lines =
          decide
            ((Vt.Vt.scrollback w).length <
              (Vt.Vt.scrollback (Mediation.feed w .ground bytes).vt).length) :=
      fun _ _ => rfl
    have hs :
      ∀ (r : Vt.Ring) (E : Array Vt.End),
        (Vt.Vt.scrollback
              { Vt.Vt.init 1 1 with
                sb := r, ends := E }).length =
          r.data.size :=
      fun r _ => Vt.ring_toList_length r
    have hA :
      (Vt.Ring.pushAll {} (List.replicate 10000 (Vt.blankRow 1 {}, Vt.End.hard))).data.size =
        10000 := by
      rw [Vt.ring_size_pushAll {} _ (by decide), List.length_replicate]
      rfl
    have hB :
      (Vt.Ring.pushAll {} (List.replicate (10000 + 1) (Vt.blankRow 1 {}, Vt.End.hard))).data.size =
        10000 := by
      rw [Vt.ring_size_pushAll {} _ (by decide), List.length_replicate]
      rfl
    obtain ⟨E1, h1⟩ := Vt.feed_lineFeeds_cell (10000 + 1)
    rw [hc, Mediation.feed_vt, ← Vt.feed_append, ← List.replicate_succ', h1, hfull, hs, hs]
    simp only [hA, hB]
    decide
  have :=
    h ((Vt.Vt.init 1 1).feed (List.replicate 10000 0x0A)) [0x0A] (.feed (.init 1 1) _) hb
      (by decide) (.inr (by decide))
  exact Bool.false_ne_true (hlhs.symm.trans (this.trans hrhs))

end Terminal
