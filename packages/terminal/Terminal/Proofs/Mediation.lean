module

import all Terminal.CoreCode.Mediation
public import Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Render
import all Terminal.Proofs.Conform.Parse

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # Owned terminal queries without client dependence

The mediator is a pure stream transducer. These theorems pin its replies, its full-result chunk
law, its unchanged `Vt.feed` projection, and the bound on all retained candidate bytes, with no C1
byte held within a C1 byte's sequence (`scan_capped`).
Presentation-client state does not occur in any statement or input.
-/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-! ## Replies -/

/-- DECID is answered as DA1 is: a VT100 with advanced video. -/
theorem da1Reply_eq (s : Stream.Seen) :
    Stream.csiReply versionNumber s [ESC, 0x5B, 0x63] = da1Reply := by
  simp [Stream.csiReply, da1Reply, ESC]

/-- A control sequence's end returns the scanner to ground. -/
theorem csiEnd_scan (u v : Vt) (rev : Bytes) (f : UInt8) : (csiEnd u v rev f).scan = .ground := by
  unfold csiEnd
  split <;> rfl

/-- …and so does the end of one longer than `csiCap` bytes, -/
theorem csiLongEnd_scan (u : Vt) (f : UInt8) : (csiLongEnd u f).scan = .ground := by
  unfold csiLongEnd
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- …and writes the child nothing, -/
theorem csiLongEnd_replies (u : Vt) (f : UInt8) : (csiLongEnd u f).replies = [] := by
  unfold csiLongEnd
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- …and so does an OSC's. -/
theorem oscEnd_scan (seq p : Bytes) : (oscEnd seq p).scan = .ground := by
  unfold oscEnd
  split <;> rfl

/-! ## REP, as clients see it

A REP the terminal acts on is released as `repRelease` writes it, and any other byte as
`Scan.step` releases it; either way the scanner moves on as `Scan.step` moves it, since REP's final
byte ends the sequence it held (`advance_scan`), and a REP's release writes the child nothing. -/

/-- A byte released as REP's reads as REP's final byte, folded (`fold`). -/
theorem repRelease_final {u : Vt} {b : UInt8} {out : Bytes} (h : repRelease u b = some out) :
    fold b = 0x62 := by
  unfold repRelease at h
  split at h
  · split at h
    · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.1.1
    · cases h
  · cases h

/-- REP's final byte is `b` itself or the byte 0x80 above it. -/
theorem fold_eq_rep {b : UInt8} (h : fold b = 0x62) : b = 0x62 ∨ b = 0xE2 := by
  unfold fold at h
  split at h
  · next hr =>
      right
      obtain ⟨h1, -⟩ := hr
      have hn := congrArg UInt8.toNat h
      simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1
      rw [UInt8.toNat_sub_of_le _ _
          (by
            simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega)] at hn
      simp only [UInt8.reduceToNat] at hn
      exact
        UInt8.toNat_inj.mp
          (by
            simp only [UInt8.reduceToNat]; omega)
  · exact .inl h

/-- Away from REP's final byte, nothing is released as REP's, -/
theorem repRelease_none {u : Vt} {b : UInt8} (hb : fold b ≠ 0x62) : repRelease u b = none := by
  cases h : repRelease u b with
  | none => rfl
  | some out => exact absurd (repRelease_final h) hb

/-- …so the scanner steps there as `Scan.step` does, -/
theorem advance_of_ne_rep (s : Scan) (u v : Vt) {b : UInt8} (hb : fold b ≠ 0x62) :
    s.advance u v b = s.step u v b := by
  unfold Scan.advance
  rw [repRelease_none hb]
  cases s.resumed b <;> rfl

/-- …and so it does outside a control sequence and a C1 byte held within a sequence. -/
theorem advance_of_ne {s : Scan} (u v : Vt) (b : UInt8) (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hl : s ≠ .csiLong) : s.advance u v b = s.step u v b := by
  cases s
  case csi rev => exact absurd rfl (h rev)
  case c1 inner => exact absurd rfl (hc inner)
  case csiLong => exact absurd rfl hl
  all_goals rfl

/-- Where the scanner releases no REP, it steps as `Scan.step` does. -/
theorem advance_of_release_none (s : Scan) {u : Vt} (v : Vt) {b : UInt8}
    (h : repRelease u b = none) : s.advance u v b = s.step u v b := by
  unfold Scan.advance
  rw [h]
  cases s.resumed b <;> rfl

/-- Where it releases one within a control sequence, it ends the sequence with what
`repRelease` writes. -/
theorem advance_release (rev : Bytes) {u : Vt} (v : Vt) {b : UInt8} {out : Bytes}
    (h : repRelease u b = some out) :
    (Scan.csi rev).advance u v b = { scan := .ground, visible := out } := by
  unfold Scan.advance
  rw [h]
  rfl

/-- The scanner moves on as `Scan.step` moves it, whatever the byte releases: REP's final byte
ends the sequence it held. -/
theorem advance_scan (s : Scan) (u v : Vt) (b : UInt8) :
    (s.advance u v b).scan = (s.step u v b).scan := by
  unfold Scan.advance
  split
  · next rev out hres hrep =>
      have hb := fold_eq_rep (repRelease_final hrep)
      show Scan.ground = _
      cases s with
      | csi r =>
        rw [show (Scan.csi r).resumed b = .csi r from rfl] at hres
        cases hres
        rcases hb with rfl | rfl <;> simp [Scan.step, Scan.folds, Scan.stepLow, fold, csiEnd_scan]
      | c1 inner =>
        simp only [Scan.resumed] at hres
        split at hres
        · next hin =>
            subst hres
            rcases hb with rfl | rfl
            · simp [Scan.step, Scan.stepLow, csiEnd_scan]
            · simp at hin
        · cases hres
      | _ => simp [Scan.resumed] at hres
  · next out hres hrep =>
      have hb := fold_eq_rep (repRelease_final hrep)
      show Scan.ground = _
      cases s with
      | csiLong =>
        rcases hb with rfl | rfl <;>
          simp [Scan.step, Scan.folds, Scan.stepLow, fold, csiLongEnd_scan]
      | c1 inner =>
        simp only [Scan.resumed] at hres
        split at hres
        · next hin =>
            subst hres
            rcases hb with rfl | rfl
            · simp [Scan.step, Scan.stepLow, csiLongEnd_scan]
            · simp at hin
        · cases hres
      | _ => simp [Scan.resumed] at hres
  · rfl

/-- A REP's release writes the child nothing, and any other byte what `Scan.step` writes. -/
theorem advance_replies (s : Scan) (u v : Vt) (b : UInt8) :
    (s.advance u v b).replies = [] ∨ (s.advance u v b).replies = (s.step u v b).replies := by
  unfold Scan.advance
  split
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

/-- A byte from SP is neither CAN nor SUB. -/
theorem not_cancel_of_ge {b : UInt8} (h : 0x20 ≤ b) : (b == 0x18 || b == 0x1A) = false := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  constructor <;> (rintro rfl; exact absurd h (by decide))

/-! ## No reply linger writes to the child can commit a line

A terminal query's reply is written straight into the child's own input
(`Session.step .ptyOut` routes `replies` to `.writePty`), and the child's
output is untrusted — a `cat` of a hostile file, an ssh stream, a log tail. The
one reply that echoes child bytes, XTGETTCAP, would carry a CR and a shell
command if it echoed them verbatim; on a cooked-mode tty the CR commits a line, so
the untrusted output would run a command.

The invariant that closes it: **no reply contains a line terminator** (`0x0D`
CR or `0x0A` LF). Every fixed reply satisfies it by inspection; a cursor position report and
the text area's size carry only digits; and `Stream.dcsReply` filters its echo to the XTGETTCAP
alphabet (`Stream.capByte`: hex and `;`), none of which is a terminator. Proved over the whole
`feed` stream, so a future reply builder that reintroduced an echo would fail here rather than
ship. -/

/-- A byte stream that cannot terminate a line in the child's input. -/
def NoNl (bs : Bytes) : Prop := ∀ b ∈ bs, b ≠ 0x0D ∧ b ≠ 0x0A

theorem NoNl.nil : NoNl [] := by
  intro b hb; simp at hb

theorem NoNl.append {a b : Bytes} (ha : NoNl a) (hb : NoNl b) : NoNl (a ++ b) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

/-- The filter alphabet is line-terminator-free by construction. -/
theorem capByte_no_nl (b : UInt8) (h : Stream.capByte b = true) : b ≠ 0x0D ∧ b ≠ 0x0A :=
  ⟨by
    rintro rfl; revert h; decide, by
    rintro rfl; revert h; decide⟩

/-- Digits are `0x30…0x39`, well above either terminator. -/
theorem noNl_digits (n : Nat) : NoNl (digits n) := fun b hb =>
  let h := (digits_range n b hb).1
  ⟨by
    rintro rfl; exact absurd h (by decide), by
    rintro rfl; exact absurd h (by decide)⟩

/-- …as the model writes a number. -/
theorem noNl_dec (n : Nat) : NoNl (Ref.dec n) := by
  rw [Conform.dec_eq_digits]
  exact noNl_digits n

/-- A concrete literal reply carries no terminator — the workhorse for the fixed
rows. -/
theorem noNl_lit {bs : Bytes} (h : bs.all (fun b => b != 0x0D && b != 0x0A) = true) : NoNl bs := by
  intro b hb
  have := List.all_eq_true.1 h b hb
  simp only [Bool.and_eq_true, bne_iff_ne] at this
  exact this

/-- The echoed payload survives the filter only within the safe alphabet. -/
theorem noNl_filter (payload : Bytes) : NoNl (payload.filter Stream.capByte) := fun b hb =>
  capByte_no_nl b (List.mem_filter.1 hb).2

/-- Every reply to a control sequence is terminator-free. -/
theorem noNl_csiReply (s : Stream.Seen) (seq : Bytes) :
    NoNl (Stream.csiReply versionNumber s seq) := by
  unfold Stream.csiReply
  repeat' split
  all_goals repeat' apply NoNl.append
  all_goals
    first
    | exact noNl_dec _
    | exact noNl_lit (by decide)

/-- …and so is every answer to a control sequence, DECRPM's among them, -/
theorem noNl_csiAnswer (s : Stream.Seen) (body : Bytes) (f : UInt8) :
    NoNl (Stream.csiAnswer versionNumber s body f) := by
  unfold Stream.csiAnswer
  split
  · next
      h =>
      have hm :
        (Stream.Csi.read body).marker = none ∨ (Stream.Csi.read body).marker = some 0x3F := by
        unfold Stream.Csi.modeAsked at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        exact h.2
      unfold Stream.modeReply
      repeat' apply NoNl.append
      all_goals
        first
        | exact noNl_dec _
        | exact noNl_lit (by decide)
        | rcases hm with h | h <;> rw [h] <;> exact noNl_lit (by decide)
  · exact noNl_csiReply _ _

/-- …and so is every reply to an OSC query, -/
theorem noNl_oscReply (p : Bytes) : NoNl (Stream.oscReply p) := by
  unfold Stream.oscReply Stream.colourReply
  repeat' split
  all_goals exact noNl_lit (by decide)

/-- …and to a DCS request. -/
theorem noNl_dcsReply (k : UInt8) (payload : Bytes) : NoNl (Stream.dcsReply k payload) := by
  unfold Stream.dcsReply
  split
  · repeat' apply NoNl.append
    all_goals
      first
      | exact noNl_filter _
      | exact noNl_lit (by decide)
  · exact noNl_lit (by decide)

/-- An escape's step replies only to DECID, with DA1's reply. -/
theorem escStep_noNl (b : UInt8) : NoNl (escStep b).replies := by
  unfold escStep
  repeat' split
  all_goals
    first
    | exact NoNl.nil
    | exact noNl_lit (by decide)

/-- A control sequence's end replies as `Stream.csiAnswer` does, or not at all. -/
theorem csiEnd_noNl (u v : Vt) (rev : Bytes) (f : UInt8) : NoNl (csiEnd u v rev f).replies := by
  unfold csiEnd
  split
  · exact noNl_csiAnswer _ _ _
  · exact NoNl.nil

/-- An OSC's end replies as `Stream.oscReply` does, or not at all. -/
theorem oscEnd_noNl (seq p : Bytes) : NoNl (oscEnd seq p).replies := by
  unfold oscEnd
  split
  · exact noNl_oscReply _
  · exact NoNl.nil

/-- A byte in ground replies nothing. -/
theorem groundStep_replies (idle : Bool) (b : UInt8) : (groundStep idle b).replies = [] := by
  unfold groundStep
  repeat' split
  all_goals rfl

/-- A DCS's head's end replies nothing. -/
theorem dcsHeadEnd_replies (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).replies = [] := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals rfl

/-- A step of a byte read as it came, or folded, never emits a line terminator. -/
theorem stepLow_reply_noNl (s : Scan) (u v : Vt) (b : UInt8) : NoNl (s.stepLow u v b).replies := by
  cases s <;> simp only [Scan.stepLow]
  all_goals repeat' split
  all_goals try simp only [groundStep_replies, dcsHeadEnd_replies, csiLongEnd_replies]
  all_goals
    first
    | exact NoNl.nil
    | exact escStep_noNl _
    | exact csiEnd_noNl _ _ _ _
    | exact oscEnd_noNl _ _
    | exact noNl_dcsReply _ _

/-- One scanner step never emits a line terminator, from any state and any byte: CAN and SUB,
a held C1 byte and a byte that drops a sequence reply nothing, and every other byte replies as
`Scan.stepLow` does. -/
theorem step_reply_noNl (s : Scan) (u v : Vt) (b : UInt8) : NoNl (s.step u v b).replies := by
  unfold Scan.step
  repeat' split
  all_goals try simp only [groundStep_replies, Scan.cancel]
  all_goals
    first
    | exact NoNl.nil
    | exact stepLow_reply_noNl _ u v _

/-- …and so does a byte the scanner releases as REP's, which writes none. -/
theorem advance_reply_noNl (s : Scan) (u v : Vt) (b : UInt8) : NoNl (s.advance u v b).replies := by
  rcases advance_replies s u v b with h | h
  · rw [h]
    exact NoNl.nil
  · rw [h]
    exact step_reply_noNl s u v b

/-- One version for `linger --version`, the child's `TERM_PROGRAM_VERSION` and XTVERSION. -/
theorem versionNumber_eq : versionNumber = "0.1.0" := rfl

/-- **linger never writes a line terminator into the child.** The reply stream of
any child output, from any scanner state, contains no CR or LF — so untrusted
output cannot commit a command line through a query reply. It is the child's half of
the mediator's independence from clients, and the guard against reply injection. -/
theorem feed_replies_noNl (v : Vt) (s : Scan) (bs : Bytes) : NoNl (feed v s bs).replies := by
  induction bs generalizing v s with
  | nil =>
    intro b hb; simp [feed] at hb
  | cons c cs ih =>
    simp only [feed]
    exact NoNl.append (advance_reply_noNl s v (v.step c) c) (ih (v.step c) _)

/-! ## Stream laws -/

/-- The full chunk law: re-chunking preserves the final VT and scanner, concatenates visible
bytes, child replies, marks and clipboard writes in order, asks when either part asks, and keeps
the later part's last notification, else the earlier one's, and its last progress report, else the
earlier one's; it adds lines to the history when either part does. -/
theorem feed_append (v : Vt) (s : Scan) (a b : Bytes) :
    feed v s (a ++ b) =
      let first := feed v s a
      let second := feed first.vt first.scan b
      { vt := second.vt, scan := second.scan, visible := first.visible ++ second.visible,
        replies := first.replies ++ second.replies, asks := first.asks || second.asks,
        notice := second.notice.or first.notice, marks := first.marks ++ second.marks,
        progress := second.progress.or first.progress, lines := first.lines || second.lines,
        clips := first.clips ++ second.clips } := by
  induction a generalizing v s with
  | nil => simp [feed, Option.or_none]
  | cons x xs ih =>
    simp only [List.cons_append, feed]
    rw [ih]
    simp only [List.append_assoc, Bool.or_assoc, Option.or_assoc]

/-- The mediator observes every byte but does not alter emulator semantics. -/
theorem feed_vt (v : Vt) (s : Scan) (bytes : Bytes) : (feed v s bytes).vt = v.feed bytes := by
  induction bytes generalizing v s with
  | nil => rfl
  | cons b bs ih =>
    simp only [feed, Vt.feed, List.foldl_cons]
    exact ih (v := v.step b) (s := (s.advance v (v.step b) b).scan)

/-! ## Exact passthrough for string protocols -/

/-- A string body the scanner passes byte for byte: no ESC, which may begin its terminator, no
BEL, which a string holds or rings, and no CAN or SUB, which cancel it. -/
def StrBody (body : Bytes) : Prop := ∀ b ∈ body, b ≠ ESC ∧ b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- A byte of a string body steps a passed string in place, released as it came. -/
theorem step_strPass_body (u v : Vt) (rang : Bool) {b : UInt8}
    (h : b ≠ ESC ∧ b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    (Scan.strPass false rang).step u v b = { scan := .strPass false rang, visible := [b] } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [Scan.step, Scan.folds, Scan.stepLow, h1, h2, h3, h4]

/-- A passthrough string body is emitted byte-for-byte, produces no reply, and leaves the
scanner where it was. -/
theorem feed_strPass_free (v : Vt) (rang : Bool) (body : Bytes) (h : StrBody body) :
    let r := feed v (.strPass false rang) body
    r.scan = .strPass false rang ∧ r.visible = body ∧ r.replies = [] := by
  induction body generalizing v with
  | nil => simp [feed]
  | cons b bs
    ih =>
    have hr := ih (v := v.step b) (fun c hc => h c (List.mem_cons_of_mem b hc))
    have hs := step_strPass_body v (v.step b) rang (h b List.mem_cons_self)
    simp only at hr ⊢
    simp [feed, advance_of_ne, hs, hr]

/-- Appending ST to a passthrough string body emits the complete string exactly and returns to
ground. -/
theorem feed_strPass_st (v : Vt) (body : Bytes) (h : StrBody body) :
    let r := feed v (.strPass false false) (body ++ [ESC, STFinal])
    r.scan = .ground ∧ r.visible = body ++ [ESC, STFinal] ∧ r.replies = [] := by
  have hf := feed_strPass_free v false body h
  rw [feed_append]
  simp only at hf ⊢
  obtain ⟨hs, hv, hr⟩ := hf
  rw [hs, hv, hr]
  simp [feed, advance_of_ne, Scan.step, Scan.folds, Scan.stepLow, Scan.owed, fold, ESC, STFinal]

/-- `ESC _ G` from ground opens a kitty graphics command, shown as it came. -/
theorem feed_apc_open (v : Vt) :
    (feed v .ground [ESC, 0x5F, 0x47]).scan = .strPass false false ∧
      (feed v .ground [ESC, 0x5F, 0x47]).visible = [ESC, 0x5F, 0x47] ∧
      (feed v .ground [ESC, 0x5F, 0x47]).replies = [] := ⟨rfl, rfl, rfl⟩

/-- `ESC P q` from ground opens a sixel image, shown as it came. -/
theorem feed_sixel_open (v : Vt) :
    (feed v .ground [ESC, 0x50, 0x71]).scan = .strPass false false ∧
      (feed v .ground [ESC, 0x50, 0x71]).visible = [ESC, 0x50, 0x71] ∧
      (feed v .ground [ESC, 0x50, 0x71]).replies = [] := ⟨rfl, rfl, rfl⟩

/-- A string opened as `head` from ground, shown as it came, then a string body and ST, is shown
exactly and returns to ground. -/
theorem feed_head_passthrough (v : Vt) (head payload : Bytes) (h : StrBody payload)
    (o1 : (feed v .ground head).scan = .strPass false false)
    (o2 : (feed v .ground head).visible = head) (o3 : (feed v .ground head).replies = []) :
    let bytes := head ++ payload ++ [ESC, STFinal]
    let r := feed v .ground bytes
    r.scan = .ground ∧ r.visible = bytes ∧ r.replies = [] := by
  have hp := feed_strPass_st (feed v .ground head).vt payload h
  dsimp only at hp ⊢
  rw [List.append_assoc, feed_append]
  dsimp only
  rw [o1, o2, o3]
  obtain ⟨p1, p2, p3⟩ := hp
  rw [p1, p2, p3]
  exact ⟨rfl, rfl, rfl⟩

/-- A kitty graphics command, `APC G`, its payload arbitrary apart from its terminator, a BEL
and the cancelling CAN and SUB, passes byte for byte and cannot trigger owned CSI queries
inside the payload. -/
theorem apc_passthrough (v : Vt) (payload : Bytes) (h : StrBody payload) :
    let bytes := [ESC, 0x5F, 0x47] ++ payload ++ [ESC, STFinal]
    let r := feed v .ground bytes
    r.scan = .ground ∧ r.visible = bytes ∧ r.replies = [] :=
  let ⟨o1, o2, o3⟩ := feed_apc_open v
  feed_head_passthrough v _ payload h o1 o2 o3

/-- A sixel image, `DCS q`, streams in constant memory once its head's final byte shows it is
one. -/
theorem sixel_passthrough (v : Vt) (payload : Bytes) (h : StrBody payload) :
    let bytes := [ESC, 0x50, 0x71] ++ payload ++ [ESC, STFinal]
    let r := feed v .ground bytes
    r.scan = .ground ∧ r.visible = bytes ∧ r.replies = [] :=
  let ⟨o1, o2, o3⟩ := feed_sixel_open v
  feed_head_passthrough v _ payload h o1 o2 o3

/-! ## Scanner bound -/

/-- An escape's step leaves the scanner within its caps. -/
theorem escStep_bounded (b : UInt8) : (escStep b).scan.Bounded := by
  unfold escStep
  repeat' split
  all_goals simp [Scan.Bounded, csiCap, oscCap]

/-- …and so does a byte in ground, -/
theorem groundStep_bounded (idle : Bool) (b : UInt8) : (groundStep idle b).scan.Bounded := by
  unfold groundStep
  repeat' split
  all_goals
    first
    | trivial
    | simp [Scan.Bounded]

/-- …a control sequence's end, -/
theorem csiEnd_bounded (u v : Vt) (rev : Bytes) (f : UInt8) : (csiEnd u v rev f).scan.Bounded := by
  rw [csiEnd_scan]
  trivial

/-- …one longer than `csiCap` bytes, -/
theorem csiLongEnd_bounded (u : Vt) (f : UInt8) : (csiLongEnd u f).scan.Bounded := by
  rw [csiLongEnd_scan]
  trivial

/-- …an OSC's, -/
theorem oscEnd_bounded (seq p : Bytes) : (oscEnd seq p).scan.Bounded := by
  rw [oscEnd_scan]
  trivial

/-- …and a DCS's head's. -/
theorem dcsHeadEnd_bounded (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).scan.Bounded := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals simp [Scan.Bounded, dcsCap]

/-- One byte read as it came, or folded, preserves the candidate-buffer caps. -/
theorem Scan.Bounded.stepLow {s : Scan} {u v : Vt} {b : UInt8} (h : s.Bounded) :
    (s.stepLow u v b).scan.Bounded := by
  cases s <;> unfold Scan.stepLow <;> dsimp only
  all_goals repeat' split
  all_goals
    first
    | with_reducible exact escStep_bounded _
    | with_reducible exact groundStep_bounded _ _
    | with_reducible exact csiEnd_bounded _ _ _ _
    | with_reducible exact csiLongEnd_bounded _ _
    | with_reducible exact oscEnd_bounded _ _
    | with_reducible exact dcsHeadEnd_bounded _ _
    | trivial
    | (simp_all [Scan.Bounded, dcsCap]; done)
    | (simp_all [Scan.Bounded, oscCap, holdCap]; omega)

/-- One byte preserves the candidate-buffer caps. -/
theorem Scan.Bounded.step {s : Scan} {u v : Vt} {b : UInt8} (h : s.Bounded) :
    (s.step u v b).scan.Bounded := by
  unfold Scan.step
  split
  · trivial
  · cases s
    case c1 inner =>
      dsimp only
      split
      · exact Scan.Bounded.stepLow (s := inner) h
      · exact groundStep_bounded _ _
    all_goals
      dsimp only
      split
      · split
        · split
          · exact h
          · trivial
        · exact Scan.Bounded.stepLow h
      · exact Scan.Bounded.stepLow h

/-- …and so does a byte the scanner releases as REP's. -/
theorem Scan.Bounded.advance {s : Scan} {u v : Vt} {b : UInt8} (h : s.Bounded) :
    (s.advance u v b).scan.Bounded := by
  rw [advance_scan]
  exact h.step

/-- Every finite child-output stream preserves the candidate-buffer caps. -/
theorem feed_bounded (v : Vt) (s : Scan) (bytes : Bytes) (h : s.Bounded) :
    (feed v s bytes).scan.Bounded := by
  induction bytes generalizing v s with
  | nil => simpa [feed] using h
  | cons b bs ih =>
    simp only [feed]
    exact ih (v := v.step b) (s := (s.advance v (v.step b) b).scan) h.advance

/-! ### No C1 byte within a C1 byte's sequence -/

/-- Whether a scanner state holds a C1 byte. -/
def Scan.isC1 : Scan → Bool
  | .c1 _ => true
  | _ => false

/-- A scanner state holds no C1 byte within a held C1 byte's sequence. -/
def Scan.Flat : Scan → Prop
  | .c1 inner => inner.isC1 = false
  | _ => True

/-- A state that holds no C1 byte holds none within a C1 byte's sequence. -/
theorem flat_of_isC1 {s : Scan} (h : s.isC1 = false) : s.Flat := by
  cases s <;> simp_all [Scan.isC1, Scan.Flat]

/-- A list is its own first `k` elements exactly when it has at most `k`. -/
theorem take_eq_self {α : Type} (l : List α) (k : Nat) : l.take k = l ↔ l.length ≤ k := by
  constructor
  · intro h
    have := congrArg List.length h
    simp only [List.length_take] at this
    omega
  · exact List.take_of_length_le

/-- A state that holds no C1 byte is within its caps exactly when capping keeps it. -/
theorem capped_eq_low {s : Scan} (h : s.isC1 = false) : s.capped = s ↔ s.Bounded := by
  cases s <;> simp_all [Scan.isC1, Scan.capped, Scan.Bounded, take_eq_self]
  case dcs kind payloadRev escSeen => cases escSeen <;> simp [dcsCap]
  case oscHeld kind rev count escSeen =>
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

/-- A state is its own cut exactly when it is within its caps and holds no C1 byte within a C1
byte's sequence. -/
theorem capped_eq_iff (s : Scan) : s.capped = s ↔ s.Bounded ∧ s.Flat := by
  by_cases h : s.isC1 = false
  · rw [capped_eq_low h]
    exact ⟨fun hb => ⟨hb, flat_of_isC1 h⟩, fun hb => hb.1⟩
  · cases s with
    | c1 inner =>
      by_cases hi : inner.isC1 = false
      · have hc : (Scan.c1 inner).capped = .c1 inner.capped := by
          cases inner <;> simp_all [Scan.isC1, Scan.capped]
        rw [hc, Scan.c1.injEq, capped_eq_low hi]
        simp [Scan.Bounded, Scan.Flat, hi]
      · obtain ⟨t, rfl⟩ : ∃ t, inner = .c1 t := by cases inner <;> simp_all [Scan.isC1]
        simp [Scan.capped, Scan.Flat, Scan.isC1]
    | _ => simp [Scan.isC1] at h

/-- An escape's step leaves the scanner holding no C1 byte, -/
theorem escStep_low (b : UInt8) : (escStep b).scan.isC1 = false := by
  unfold escStep
  repeat' split
  all_goals rfl

/-- …and so does a byte in ground, -/
theorem groundStep_low (idle : Bool) (b : UInt8) : (groundStep idle b).scan.isC1 = false := by
  unfold groundStep
  repeat' split
  all_goals rfl

/-- …and a DCS's head's end. -/
theorem dcsHeadEnd_low (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).scan.isC1 = false := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals rfl

/-- A byte read as it came, or folded, by a state that holds no C1 byte, leaves one that holds
none. -/
theorem stepLow_low {s : Scan} {u v : Vt} {b : UInt8} (h : s.isC1 = false) :
    (s.stepLow u v b).scan.isC1 = false := by
  cases s <;> unfold Scan.stepLow <;> dsimp only
  all_goals repeat' split
  all_goals
    first
    | exact escStep_low _
    | exact groundStep_low _ _
    | (rw [csiEnd_scan]; rfl)
    | (rw [csiLongEnd_scan]; rfl)
    | (rw [oscEnd_scan]; rfl)
    | exact dcsHeadEnd_low _ _
    | rfl
    | simp_all [Scan.isC1]

/-- One byte keeps the scanner from holding a C1 byte within a held C1 byte's sequence. -/
theorem step_flat {s : Scan} {u v : Vt} {b : UInt8} (h : s.Flat) : (s.step u v b).scan.Flat := by
  unfold Scan.step
  split
  · unfold Scan.cancel
    trivial
  · cases s
    case c1 inner =>
      dsimp only
      split
      · exact flat_of_isC1 (stepLow_low (s := inner) h)
      · exact flat_of_isC1 (groundStep_low _ _)
    all_goals
      dsimp only
      split
      · split
        · split
          · rfl
          · trivial
        · exact flat_of_isC1 (stepLow_low rfl)
      · exact flat_of_isC1 (stepLow_low rfl)

/-- …and so does a byte the scanner releases as REP's. -/
theorem advance_flat {s : Scan} {u v : Vt} {b : UInt8} (h : s.Flat) :
    (s.advance u v b).scan.Flat := by
  rw [advance_scan]
  exact step_flat h

/-- Every finite child-output stream keeps the scanner from holding a C1 byte within a C1 byte's
sequence. -/
theorem feed_flat (v : Vt) (s : Scan) (bytes : Bytes) (h : s.Flat) :
    (feed v s bytes).scan.Flat := by
  induction bytes generalizing v s with
  | nil => simpa [feed] using h
  | cons b bs ih =>
    simp only [feed]
    exact ih (v := v.step b) (s := (s.advance v (v.step b) b).scan) (advance_flat h)

/-- **The scanner stays its own cut**: within its caps, and holding no C1 byte within a C1 byte's
sequence, for every finite child-output stream. -/
theorem scan_capped (v : Vt) (s : Scan) (bytes : Bytes) (capped : s.capped = s) :
    (feed v s bytes).scan.capped = (feed v s bytes).scan := by
  obtain ⟨hb, hf⟩ := (capped_eq_iff s).mp capped
  exact (capped_eq_iff _).mpr ⟨feed_bounded v s bytes hb, feed_flat v s bytes hf⟩

/-- `finish` emits what the scanner holds as `Scan.atEnd` gives it and always resets to a
bounded scanner. It cannot emit a child reply because its type has no reply field. -/
theorem finish_exact (s : Scan) : finish s = (s.atEnd, .ground) := by rfl

/-- What clients are shown as the output ends is at most what the scanner holds: nothing of a
UTF-8 character, and the bytes of a sequence. -/
theorem Scan.atEnd_le_held (s : Scan) : s.atEnd.length ≤ s.held.length := by
  cases s <;> simp [Scan.atEnd]

theorem finish_bounded (s : Scan) : (finish s).2.Bounded := by simp [finish, Scan.Bounded]

/-! ### The caps, as a bound on emitted bytes

`Scan.Bounded` names all three caps, and `feed_bounded` preserves it — but `Bounded` is a
`def` over the *stored* field, so nothing so far states what the caps buy a **client**.
`Scan.held` bounds the run `finish` flushes into the broadcast (`Scan.atEnd`), so these turn the
invariant into a bound on bytes that actually leave the daemon. -/

/-- **The caps bound the retained run**, from any bounded scanner. -/
theorem Scan.held_le_caps {s : Scan} (h : s.Bounded) :
    s.held.length ≤ max csiCap (max oscCap dcsCap) := by
  induction s with
  | c1 inner ih => exact ih h
  | dcs kind payloadRev escSeen =>
    exact Nat.le_trans h (Nat.le_trans (Nat.le_max_right oscCap dcsCap) (Nat.le_max_right csiCap _))
  | oscPass escSeen => cases escSeen <;> simp [Scan.held, csiCap, oscCap, dcsCap]
  | strPass escSeen rang => cases escSeen <;> simp [Scan.held, csiCap, oscCap, dcsCap]
  | _ => simp_all [Scan.Bounded, Scan.held, csiCap, oscCap, dcsCap] <;> omega

/-- **…for every finite child-output stream.** However many megabytes of hostile output the
child writes, the scanner is holding at most one cap's worth when the stream stops. -/
theorem feed_held_le_caps (v : Vt) (s : Scan) (bs : Bytes) (h : s.Bounded) :
    (feed v s bs).scan.held.length ≤ max csiCap (max oscCap dcsCap) :=
  Scan.held_le_caps (feed_bounded v s bs h)

/-- **…and the flush the daemon broadcasts on child exit is bounded by the same.** This is
the one a client can observe, which is why the chain ends here rather than at `Bounded`. -/
theorem finish_held_le_caps (s : Scan) (h : s.Bounded) :
    (finish s).1.length ≤ max csiCap (max oscCap dcsCap) := by
  rw [finish_exact]
  exact Nat.le_trans (Scan.atEnd_le_held s) (Scan.held_le_caps h)

/-! ## A program that asks for someone

What `Scan.hears` hears, byte by byte: a BEL rings where a terminal executes it, and nowhere
else, and an OSC string asks exactly when it posts a notification. Over a whole stream: plain
output asks nothing, a bell asks, and an OSC within the cap, ended by BEL or ST, asks exactly
when its payload posts a notification, with that notification's text, whatever the chunks. A
notification's text is never longer than the OSC buffer's cap. -/

/-- A BEL in ground rings: it asks, with no notification. -/
theorem hears_bell : Scan.ground.hears BEL = { asks := true } := by simp [Scan.hears, BEL]

/-- …as it does after ESC and within a control sequence, where a terminal executes a control. -/
theorem hears_bell_sequence (rev : Bytes) (cancels : Bool) :
    Scan.esc.hears BEL = { asks := true } ∧
      (Scan.csi rev).hears BEL = { asks := true } ∧
      (Scan.csiDrop cancels).hears BEL = { asks := true } := by
  simp [Scan.hears, BEL]

/-- Outside a string, every other byte asks nothing. -/
theorem hears_outside (b : UInt8) (h : b ≠ BEL) (rev : Bytes) (cancels : Bool) :
    Scan.ground.hears b = {} ∧
      Scan.esc.hears b = {} ∧
      (Scan.csi rev).hears b = {} ∧ (Scan.csiDrop cancels).hears b = {} := by
  simp [Scan.hears, h]

/-- A byte within a DCS, SOS, PM or APC string, or within an OSC string the scanner streams or
withholds, asks nothing but a BEL. -/
theorem hears_string (sos escSeen cancels rang : Bool) (kind : UInt8) (rev payloadRev : Bytes)
    (b : UInt8) (h : b ≠ BEL) :
    (Scan.strPass escSeen rang).hears b = {} ∧
      (Scan.strDrop sos escSeen cancels rang).hears b = {} ∧
      (Scan.dcsHead rev).hears b = {} ∧
      Scan.apcIntro.hears b = {} ∧
      (Scan.dcs kind payloadRev escSeen).hears b = {} ∧
      (Scan.oscPass escSeen).hears b = {} ∧ (Scan.oscDrop escSeen cancels).hears b = {} := by
  simp [Scan.hears, h]

/-- A BEL rings within a DCS, PM or APC string, and after a string's ESC, where a terminal
executes it; it asks nothing within SOS, whose data it is, nor where it ends an OSC the scanner
streams, a data string past `holdCap`. -/
theorem hears_string_bell (escSeen cancels rang : Bool) (kind : UInt8) (payloadRev : Bytes) :
    (Scan.strPass escSeen rang).hears BEL = { asks := true } ∧
      (Scan.strDrop false escSeen cancels rang).hears BEL = { asks := true } ∧
      (Scan.strDrop true true cancels rang).hears BEL = { asks := true } ∧
      (Scan.strDrop true false cancels rang).hears BEL = {} ∧
      (Scan.dcs kind payloadRev escSeen).hears BEL = { asks := true } ∧
      (Scan.oscPass escSeen).hears BEL = {} := by
  simp [Scan.hears, BEL]

/-- The BEL that ends an OSC string rings no bell: the string asks only when it posts a
notification. -/
theorem hears_osc_end (rev : Bytes) (escSeen : Bool) :
    (Scan.osc rev escSeen).hears BEL = heardOsc (heldPayload rev) := by
  cases escSeen <;> simp [Scan.hears, fold, BEL]

/-- What an OSC payload tells is a notification exactly when it posts one. -/
theorem heardOsc_eq (payload : Bytes) :
    heardOsc payload =
      { asks := (noticeOf payload).isSome, notice := noticeOf payload,
        progress := progressOf payload } := rfl

/-- An OSC 9 payload posts its text, unless that is a ConEmu sub-command. -/
theorem noticeOf_osc9 (text : Bytes) :
    noticeOf (0x39 :: 0x3B :: text) = if subcommand text then none else some text := rfl

/-- ConEmu's progress report, `9;4;…`, posts nothing. -/
theorem noticeOf_progress (rest : Bytes) :
    noticeOf (0x39 :: 0x3B :: 0x34 :: 0x3B :: rest) = none := by simp [noticeOf, subcommand]

/-- Feeding a byte, then the rest, asks when the byte or the rest asks, and posts the rest's last
notification, else the byte's. -/
theorem hears_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).asks =
        ((s.hears b).asks || (feed (v.step b) (s.step v (v.step b) b).scan bs).asks) ∧
      (feed v s (b :: bs)).notice =
        (feed (v.step b) (s.step v (v.step b) b).scan bs).notice.or (s.hears b).notice := by
  simp only [feed, advance_scan, and_self]

/-- Feeding a byte, then the rest, leaves the scanner where the rest leaves it from the byte's
step. -/
theorem scan_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).scan = (feed (v.step b) (s.step v (v.step b) b).scan bs).scan := by
  simp only [feed, advance_scan]

/-- One byte asks as `Scan.hears` hears it, and posts what it hears. -/
theorem feed_single (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).asks = (s.hears b).asks ∧
      (feed v s [b]).notice = (s.hears b).notice ∧
      (feed v s [b]).scan = (s.step v (v.step b) b).scan := by
  simp [feed, advance_scan]

/-- `feed_append`, read through what the chunk tells of asking and where it leaves the
scanner. -/
theorem feed_append_heard (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).asks =
        ((feed v s a).asks || (feed (feed v s a).vt (feed v s a).scan b).asks) ∧
      (feed v s (a ++ b)).notice =
        (feed (feed v s a).vt (feed v s a).scan b).notice.or (feed v s a).notice ∧
      (feed v s (a ++ b)).scan = (feed (feed v s a).vt (feed v s a).scan b).scan := by
  rw [feed_append]
  exact ⟨rfl, rfl, rfl⟩

/-- Outside every sequence: in ground, or within a UTF-8 character. -/
def Outside (s : Scan) : Prop := s = .ground ∨ ∃ rev, s = .lead rev

/-- In ground, every byte but ESC leaves the scanner outside every sequence. -/
theorem groundStep_outside (idle : Bool) {b : UInt8} (h : b ≠ ESC) :
    Outside (groundStep idle b).scan := by
  unfold groundStep
  simp only [beq_iff_eq, h, ↓reduceIte]
  repeat' split
  all_goals simp [Outside]

/-- Outside every sequence, every byte but ESC leaves the scanner outside every sequence. -/
theorem outside_step (u v : Vt) {s : Scan} (hs : Outside s) {b : UInt8} (h : b ≠ ESC) :
    Outside (s.step u v b).scan := by
  rcases hs with rfl | ⟨rev, rfl⟩
  all_goals
    unfold Scan.step
    split
    · simp [Scan.cancel, Outside]
    · simp only [Scan.folds, Bool.false_eq_true, ↓reduceIte, Scan.stepLow]
      repeat' split
      all_goals
        first
        | exact groundStep_outside _ h
        | simp [Outside]

/-- Outside every sequence, a byte asks just when it is BEL. -/
theorem hears_of_outside {s : Scan} (hs : Outside s) (b : UInt8) :
    (s.hears b).asks = (b == BEL) ∧ (s.hears b).notice = none := by
  rcases hs with rfl | ⟨rev, rfl⟩
  all_goals
    unfold Scan.hears
    split
    · rename_i hc
      have : b ≠ BEL := by
        intro hb
        subst hb
        simp [BEL] at hc
      simp [this]
    · simp

/-- **Plain output asks nothing**: bytes with no BEL and no ESC, fed from outside every sequence,
ring no bell and post no notification. -/
theorem feed_plain_quiet (v : Vt) (s : Scan) (hs : Outside s) (bs : Bytes)
    (h : ∀ b ∈ bs, b ≠ BEL ∧ b ≠ ESC) :
    (feed v s bs).asks = false ∧ (feed v s bs).notice = none := by
  induction bs generalizing v s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨hbel, hesc⟩ := h b List.mem_cons_self
    have hrest :=
      ih (v.step b) (s.step v (v.step b) b).scan (outside_step v (v.step b) hs hesc) fun c hc =>
        h c (List.mem_cons_of_mem b hc)
    obtain ⟨ha, hn⟩ := hears_of_outside hs b
    rw [(hears_feed_cons v s b bs).1, (hears_feed_cons v s b bs).2, ha, hn, hrest.1, hrest.2]
    simp [hbel]

/-- **A bell asks**: a chunk that holds a BEL outside every sequence asks, wherever it is in the
chunk. -/
theorem feed_bell (v : Vt) (before after : Bytes) (h : ∀ b ∈ before, b ≠ ESC) :
    (feed v .ground (before ++ BEL :: after)).asks = true := by
  suffices ∀ (v : Vt) (s : Scan), Outside s → (feed v s (before ++ BEL :: after)).asks = true from
    this v .ground (Or.inl rfl)
  induction before with
  | nil =>
    intro v s hs
    rw [List.nil_append, (hears_feed_cons v s BEL after).1, (hears_of_outside hs BEL).1]
    rfl
  | cons b bs ih =>
    intro v s hs
    have hesc := h b List.mem_cons_self
    rw [List.cons_append, (hears_feed_cons v s b _).1,
      ih (fun c hc => h c (List.mem_cons_of_mem b hc)) (v.step b) _
        (outside_step v (v.step b) hs hesc),
      Bool.or_true]

/-- Payload bytes an OSC holds as it reads them: none ends the string, begins its terminator or
cancels it. -/
def Plain (payload : Bytes) : Prop := ∀ b ∈ payload, b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- An OSC within its cap reads plain payload bytes into its buffer, and hears nothing yet. -/
theorem feed_osc_plain (v : Vt) (rev payload : Bytes) (h : Plain payload)
    (fits : rev.length + payload.length ≤ oscCap) :
    (feed v (.osc rev false) payload).scan = .osc (payload.reverse ++ rev) false ∧
      (feed v (.osc rev false) payload).asks = false ∧
      (feed v (.osc rev false) payload).notice = none := by
  induction payload generalizing v rev with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨hbel, hesc, hcan, hsub⟩ := h b List.mem_cons_self
    simp only [List.length_cons] at fits
    have hfit : rev.length < oscCap := by omega
    have hstep : ((Scan.osc rev false).step v (v.step b) b).scan = .osc (b :: rev) false := by
      simp [Scan.step, Scan.folds, Scan.stepLow, hbel, hfit, hesc, hcan, hsub]
    have hheard : (Scan.osc rev false).hears b = {} := by simp [Scan.hears, hbel, hcan, hsub]
    have hrest :=
      ih (v.step b) (b :: rev) (fun c hc => h c (List.mem_cons_of_mem b hc))
        (by
          simp only [List.length_cons]; omega)
    have hscan :
      (feed v (.osc rev false) (b :: bs)).scan =
        (feed (v.step b) ((Scan.osc rev false).step v (v.step b) b).scan bs).scan :=
      rfl
    rw [hscan, (hears_feed_cons v _ b bs).1, (hears_feed_cons v _ b bs).2, hstep, hheard]
    simp [hrest.1, hrest.2.1, hrest.2.2]

/-- The payload of an OSC buffer that holds `ESC ]` and plain payload bytes is those bytes, with
or without the ESC that begins ST after them. -/
theorem heldPayload_plain (payload : Bytes) (h : Plain payload) :
    heldPayload (payload.reverse ++ [0x5D, ESC]) = payload ∧
      heldPayload (ESC :: (payload.reverse ++ [0x5D, ESC])) = payload := by
  have hopen : heldPayload (payload.reverse ++ [0x5D, ESC]) = payload := by
    unfold heldPayload
    cases hp : payload.reverse with
    | nil =>
      have : payload = [] := List.reverse_eq_nil_iff.mp hp
      subst this
      rfl
    | cons last
      front =>
      have hlast : last ≠ ESC := by
        have hm : last ∈ payload := by
          rw [← List.mem_reverse, hp]
          exact List.mem_cons_self
        exact (h last hm).2.1
      rw [List.cons_append, List.dropWhile_cons_of_neg (by simpa using hlast), ← List.cons_append, ←
        hp, List.reverse_append, List.reverse_reverse]
      rfl
  refine ⟨hopen, ?_⟩
  have hesc : ∀ held : Bytes, heldPayload (ESC :: held) = heldPayload held := by
    intro held
    simp [heldPayload]
  exact (hesc _).trans hopen

/-- `ESC ]` from ground opens an OSC and hears nothing. -/
theorem feed_osc_open (v : Vt) :
    (feed v .ground [ESC, 0x5D]).scan = .osc [0x5D, ESC] false ∧
      (feed v .ground [ESC, 0x5D]).asks = false ∧ (feed v .ground [ESC, 0x5D]).notice = none :=
  ⟨rfl, rfl, rfl⟩

/-- **A notification is heard as its string ends**: an OSC with a plain payload, within its cap
and ended by BEL or by ST, asks exactly when the payload posts a notification, with that
notification's text. ST needs one byte of the buffer more, for its ESC. -/
theorem feed_osc_notice (v : Vt) (payload : Bytes) (h : Plain payload)
    (fits : payload.length + 3 ≤ oscCap) (ending : Bytes)
    (ends : ending = [BEL] ∨ ending = [ESC, STFinal]) :
    (feed v .ground ([ESC, 0x5D] ++ payload ++ ending)).asks = (noticeOf payload).isSome ∧
      (feed v .ground ([ESC, 0x5D] ++ payload ++ ending)).notice = noticeOf payload := by
  obtain ⟨o1, o2, o3⟩ := feed_osc_open v
  obtain ⟨a1, a2, -⟩ := feed_append_heard v .ground [ESC, 0x5D] (payload ++ ending)
  obtain ⟨b1, b2, -⟩ :=
    feed_append_heard (feed v .ground [ESC, 0x5D]).vt (feed v .ground [ESC, 0x5D]).scan payload
      ending
  rw [List.append_assoc, a1, a2, b1, b2, o1, o2, o3]
  generalize (feed v .ground [ESC, 0x5D]).vt = w
  obtain ⟨p1, p2, p3⟩ :=
    feed_osc_plain w [0x5D, ESC] payload h
      (by
        simp only [List.length_cons, List.length_nil]; omega)
  rw [p1, p2, p3]
  generalize (feed w (.osc [0x5D, ESC] false) payload).vt = u
  have hfit : payload.length + 2 < oscCap := by omega
  rcases ends with rfl | rfl
  · obtain ⟨e1, e2, -⟩ := feed_single u (.osc (payload.reverse ++ [0x5D, ESC]) false) BEL
    rw [e1, e2, hears_osc_end, (heldPayload_plain payload h).1, heardOsc_eq]
    simp
  · have hesc : (Scan.osc (payload.reverse ++ [0x5D, ESC]) false).hears ESC = {} := by
      simp [Scan.hears, ESC, BEL]
    have hstep :
      ((Scan.osc (payload.reverse ++ [0x5D, ESC]) false).step u (u.step ESC) ESC).scan =
        .osc (ESC :: (payload.reverse ++ [0x5D, ESC])) true := by
      simp [Scan.step, Scan.folds, Scan.stepLow, hfit, ESC, BEL]
    have hst :
      (Scan.osc (ESC :: (payload.reverse ++ [0x5D, ESC])) true).hears STFinal =
        heardOsc payload := by
      simp [Scan.hears, fold, STFinal, BEL, (heldPayload_plain payload h).2]
    obtain ⟨c1, c2⟩ := hears_feed_cons u (.osc (payload.reverse ++ [0x5D, ESC]) false) ESC [STFinal]
    rw [c1, c2, hstep, hesc]
    obtain ⟨e1, e2, -⟩ :=
      feed_single (u.step ESC) (.osc (ESC :: (payload.reverse ++ [0x5D, ESC])) true) STFinal
    rw [e1, e2, hst, heardOsc_eq]
    simp

/-- A notification's text is no longer than the payload it comes from. -/
theorem noticeOf_length (payload text : Bytes) (h : noticeOf payload = some text) :
    text.length ≤ payload.length := by
  unfold noticeOf at h
  split at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [List.length_cons]
      omega
  · simp only [Option.some.injEq] at h
    subst h
    rename_i rest
    have whole :=
      congrArg List.length
        (List.takeWhile_append_dropWhile (p := (· != (0x3B : UInt8))) (l := rest))
    simp only [List.length_append] at whole
    simp only [List.length_cons]
    split
    · simp only [List.length_drop]
      omega
    · split
      · omega
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]
        omega
  · simp at h

/-- The payload of an OSC buffer is shorter than the buffer by the `ESC ]` it opens with. -/
theorem heldPayload_length (rev : Bytes) : (heldPayload rev).length ≤ rev.length - 2 := by
  unfold heldPayload
  simp only [List.length_drop, List.length_reverse]
  have := (List.dropWhile_suffix (l := rev) (p := (· == ESC))).length_le
  omega

/-- **A notification's text fits the OSC buffer's cap**: from a scanner within its caps, what
any byte posts is at most `oscCap` bytes. -/
theorem hears_notice_le {s : Scan} (hs : s.Bounded) (b : UInt8) (text : Bytes)
    (h : (s.hears b).notice = some text) : text.length ≤ oscCap := by
  induction s with
  | osc rev escSeen =>
    simp only [Scan.Bounded] at hs
    unfold Scan.hears at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · split at h
        · rw [heardOsc_eq] at h
          have := noticeOf_length _ _ h
          have := heldPayload_length rev
          omega
        · simp at h
      · split at h
        · rw [heardOsc_eq] at h
          have := noticeOf_length _ _ h
          have := heldPayload_length rev
          omega
        · simp at h
  | oscHeld kind rev count
    escSeen =>
    have hkept : ∀ t, noticeOf (keptPayload rev) = some t → t.length ≤ oscCap := fun t ht => by
      have := noticeOf_length _ _ ht
      have : (keptPayload rev).length ≤ oscCap - 2 := by
        unfold keptPayload
        simp only [List.length_take]
        omega
      omega
    unfold Scan.hears at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · split at h
        · rw [heardOsc_eq] at h
          exact hkept _ h
        · simp at h
      · split at h
        · rw [heardOsc_eq] at h
          exact hkept _ h
        · simp at h
  | c1 inner ih =>
    unfold Scan.hears at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · exact ih hs h
      · simp at h
  | _ =>
    unfold Scan.hears at h; split at h <;> simp at h

/-- …over any stream from a scanner within its caps. -/
theorem feed_notice_le (v : Vt) (s : Scan) (bs : Bytes) (hs : s.Bounded) (text : Bytes)
    (h : (feed v s bs).notice = some text) : text.length ≤ oscCap := by
  induction bs generalizing v s with
  | nil => simp [feed] at h
  | cons b bs ih =>
    rw [(hears_feed_cons v s b bs).2] at h
    cases hrest : (feed (v.step b) (s.step v (v.step b) b).scan bs).notice with
    | some t =>
      rw [hrest, Option.some_or] at h
      cases h
      exact ih (v.step b) _ hs.step hrest
    | none =>
      rw [hrest, Option.none_or] at h
      exact hears_notice_le hs b text h

/-! ## A shell's marks

What `Scan.mark` hears, byte by byte: a mark only where an OSC the scanner holds ends, as BEL
or ST completes it, read from its first `oscCap` bytes when the scanner held it whole
(`Scan.oscHeld`). Over a whole stream: an OSC within the cap, with a plain payload and ended by
BEL or ST, completes exactly the mark its payload is, whatever the chunks; and the command line a
mark gives is never longer than the OSC buffer's cap. -/

/-- Feeding a byte, then the rest, completes the byte's mark, then the rest's. -/
theorem marks_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).marks =
      (s.mark b).toList ++ (feed (v.step b) (s.step v (v.step b) b).scan bs).marks := by
  simp only [feed, advance_scan]

/-- `feed_append`, read through the marks. -/
theorem feed_append_marks (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).marks =
      (feed v s a).marks ++ (feed (feed v s a).vt (feed v s a).scan b).marks := by
  rw [feed_append]

/-- One byte completes the mark `Scan.mark` hears. -/
theorem feed_single_mark (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).marks = (s.mark b).toList := by simp [feed]

/-- `ESC ]` from ground opens an OSC and completes no mark. -/
theorem feed_osc_open_marks (v : Vt) : (feed v .ground [ESC, 0x5D]).marks = [] := rfl

/-- An OSC within its cap reads plain payload bytes and completes no mark yet. -/
theorem feed_osc_plain_marks (v : Vt) (rev payload : Bytes) (h : Plain payload)
    (fits : rev.length + payload.length ≤ oscCap) :
    (feed v (.osc rev false) payload).marks = [] := by
  induction payload generalizing v rev with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hbel, hesc, hcan, hsub⟩ := h b List.mem_cons_self
    simp only [List.length_cons] at fits
    have hfit : rev.length < oscCap := by omega
    have hstep : ((Scan.osc rev false).step v (v.step b) b).scan = .osc (b :: rev) false := by
      simp [Scan.step, Scan.folds, Scan.stepLow, hbel, hfit, hesc, hcan, hsub]
    have hmark : (Scan.osc rev false).mark b = none := by simp [Scan.mark, hbel, hcan, hsub]
    rw [marks_feed_cons, hstep, hmark,
      ih (v.step b) (b :: rev) (fun c hc => h c (List.mem_cons_of_mem b hc))
        (by
          simp only [List.length_cons]; omega)]
    rfl

/-- **A mark is heard as its string ends**: an OSC with a plain payload, within its cap and ended
by BEL or by ST, completes exactly the mark its payload is, read as a whole payload. ST needs one
byte of the buffer more, for its ESC. -/
theorem feed_osc_mark (v : Vt) (payload : Bytes) (h : Plain payload)
    (fits : payload.length + 3 ≤ oscCap) (ending : Bytes)
    (ends : ending = [BEL] ∨ ending = [ESC, STFinal]) :
    (feed v .ground ([ESC, 0x5D] ++ payload ++ ending)).marks = (markOf payload true).toList := by
  rw [List.append_assoc, feed_append_marks, feed_osc_open_marks, List.nil_append,
    (feed_osc_open v).1]
  generalize (feed v .ground [ESC, 0x5D]).vt = w
  rw [feed_append_marks,
    feed_osc_plain_marks w [0x5D, ESC] payload h
      (by
        simp only [List.length_cons, List.length_nil]; omega),
    List.nil_append,
    (feed_osc_plain w [0x5D, ESC] payload h
        (by
          simp only [List.length_cons, List.length_nil]; omega)).1]
  generalize (feed w (.osc [0x5D, ESC] false) payload).vt = u
  have hfit : payload.length + 2 < oscCap := by omega
  rcases ends with rfl | rfl
  · rw [feed_single_mark]
    simp [Scan.mark, BEL, (heldPayload_plain payload h).1]
  · have hesc : (Scan.osc (payload.reverse ++ [0x5D, ESC]) false).mark ESC = none := by
      simp [Scan.mark, ESC, BEL]
    have hstep :
      ((Scan.osc (payload.reverse ++ [0x5D, ESC]) false).step u (u.step ESC) ESC).scan =
        .osc (ESC :: (payload.reverse ++ [0x5D, ESC])) true := by
      simp [Scan.step, Scan.folds, Scan.stepLow, hfit, ESC, BEL]
    rw [marks_feed_cons, hesc, hstep, feed_single_mark]
    simp [Scan.mark, fold, STFinal, BEL, (heldPayload_plain payload h).2]

/-- A %-decoded value is no longer than the bytes it is read from. -/
theorem urlValue_length (bs : Bytes) : (urlValue bs).1.length ≤ bs.length := by
  fun_induction urlValue bs <;> simp_all
  omega

/-- …nor is a `printf %q` word. -/
theorem wordValue_length (q : Quoting) (bs : Bytes) : (wordValue q bs).1.length ≤ bs.length := by
  fun_induction wordValue q bs <;> simp_all <;> omega

/-- A command line is no longer than the parameters it is read from. -/
theorem cmdlineOf_length (whole : Bool) (params : Bytes) :
    (cmdlineOf whole params).bytes.length ≤ params.length := by
  fun_induction cmdlineOf whole params
  · simp
  · exact
      Nat.le_trans (urlValue_length _)
        (by
          simp only [List.length_drop, List.length_cons]; omega)
  · exact
      Nat.le_trans (wordValue_length .bare _)
        (by
          simp only [List.length_drop, List.length_cons]; omega)
  all_goals
    simp only [List.length_cons]
    omega

/-- The command line a mark gives is no longer than its payload. -/
theorem markOf_cmdline_le (payload : Bytes) (whole : Bool) (cmdline : Cmdline)
    (h : markOf payload whole = some (.runs cmdline)) : cmdline.bytes.length ≤ payload.length := by
  unfold markOf at h
  split at h
  · rename_i letter params
    repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq, Mark.runs.injEq] at h
    subst h
    have := cmdlineOf_length whole params
    simp only [List.length_cons]
    omega
  · simp at h

/-- **A command line fits the OSC buffer's cap**: from a scanner within its caps, the command
line any byte's mark gives is at most `oscCap` bytes. -/
theorem mark_cmdline_le {s : Scan} (hs : s.Bounded) (b : UInt8) (cmdline : Cmdline)
    (h : s.mark b = some (.runs cmdline)) : cmdline.bytes.length ≤ oscCap := by
  induction s with
  | osc rev escSeen =>
    simp only [Scan.Bounded] at hs
    unfold Scan.mark at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · split at h
        · have := markOf_cmdline_le _ _ _ h
          have := heldPayload_length rev
          omega
        · simp at h
      · split at h
        · have := markOf_cmdline_le _ _ _ h
          have := heldPayload_length rev
          omega
        · simp at h
  | oscHeld kind rev count
    escSeen =>
    have hkept : (keptPayload rev).length ≤ oscCap - 2 := by
      unfold keptPayload
      simp only [List.length_take]
      omega
    unfold Scan.mark at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · split at h
        · have := markOf_cmdline_le _ _ _ h
          omega
        · simp at h
      · split at h
        · have := markOf_cmdline_le _ _ _ h
          omega
        · simp at h
  | c1 inner ih =>
    unfold Scan.mark at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · exact ih hs h
      · simp at h
  | _ =>
    unfold Scan.mark at h; split at h <;> simp at h

/-- …over any stream from a scanner within its caps. -/
theorem feed_cmdline_le (v : Vt) (s : Scan) (bs : Bytes) (hs : s.Bounded) (cmdline : Cmdline)
    (h : .runs cmdline ∈ (feed v s bs).marks) : cmdline.bytes.length ≤ oscCap := by
  induction bs generalizing v s with
  | nil => simp [feed] at h
  | cons b bs ih =>
    rw [marks_feed_cons, List.mem_append] at h
    rcases h with h | h
    · exact mark_cmdline_le hs b cmdline (Option.mem_toList.mp h)
    · exact ih (v.step b) _ hs.step h

/-! ## A program's progress

What the mediator hears of a program's progress report, ConEmu's OSC `9;4`, byte by byte: only
where the scanner lets go of an OSC, as `Scan.hears` hears a notification. Over a whole stream:
an OSC within the cap, with a plain payload and ended by BEL or ST, reports exactly the progress
its payload is, whatever the chunks. -/

/-- Feeding a byte, then the rest, reports the rest's last progress, else the byte's. -/
theorem progress_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).progress =
      (feed (v.step b) (s.step v (v.step b) b).scan bs).progress.or (s.hears b).progress := by
  simp only [feed, advance_scan]

/-- `feed_append`, read through the progress. -/
theorem feed_append_progress (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).progress =
      (feed (feed v s a).vt (feed v s a).scan b).progress.or (feed v s a).progress := by
  rw [feed_append]

/-- One byte reports the progress `Scan.hears` hears. -/
theorem feed_single_progress (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).progress = (s.hears b).progress := by simp [feed]

/-- `ESC ]` from ground opens an OSC and reports no progress. -/
theorem feed_osc_open_progress (v : Vt) : (feed v .ground [ESC, 0x5D]).progress = none := rfl

/-- An OSC within its cap reads plain payload bytes and reports no progress yet. -/
theorem feed_osc_plain_progress (v : Vt) (rev payload : Bytes) (h : Plain payload)
    (fits : rev.length + payload.length ≤ oscCap) :
    (feed v (.osc rev false) payload).progress = none := by
  induction payload generalizing v rev with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hbel, hesc, hcan, hsub⟩ := h b List.mem_cons_self
    simp only [List.length_cons] at fits
    have hfit : rev.length < oscCap := by omega
    have hstep : ((Scan.osc rev false).step v (v.step b) b).scan = .osc (b :: rev) false := by
      simp [Scan.step, Scan.folds, Scan.stepLow, hbel, hfit, hesc, hcan, hsub]
    have hheard : (Scan.osc rev false).hears b = {} := by simp [Scan.hears, hbel, hcan, hsub]
    rw [progress_feed_cons, hstep, hheard,
      ih (v.step b) (b :: rev) (fun c hc => h c (List.mem_cons_of_mem b hc))
        (by
          simp only [List.length_cons]; omega)]
    rfl

/-- **A progress report is heard as its string ends**: an OSC with a plain payload, within its
cap and ended by BEL or by ST, reports exactly the progress its payload is. ST needs one byte of
the buffer more, for its ESC. -/
theorem feed_osc_progress (v : Vt) (payload : Bytes) (h : Plain payload)
    (fits : payload.length + 3 ≤ oscCap) (ending : Bytes)
    (ends : ending = [BEL] ∨ ending = [ESC, STFinal]) :
    (feed v .ground ([ESC, 0x5D] ++ payload ++ ending)).progress = progressOf payload := by
  rw [List.append_assoc, feed_append_progress, feed_osc_open_progress, Option.or_none,
    (feed_osc_open v).1]
  generalize (feed v .ground [ESC, 0x5D]).vt = w
  rw [feed_append_progress,
    feed_osc_plain_progress w [0x5D, ESC] payload h
      (by
        simp only [List.length_cons, List.length_nil]; omega),
    Option.or_none,
    (feed_osc_plain w [0x5D, ESC] payload h
        (by
          simp only [List.length_cons, List.length_nil]; omega)).1]
  generalize (feed w (.osc [0x5D, ESC] false) payload).vt = u
  have hfit : payload.length + 2 < oscCap := by omega
  rcases ends with rfl | rfl
  · rw [feed_single_progress, hears_osc_end, (heldPayload_plain payload h).1, heardOsc_eq]
  · have hesc : (Scan.osc (payload.reverse ++ [0x5D, ESC]) false).hears ESC = {} := by
      simp [Scan.hears, ESC, BEL]
    have hstep :
      ((Scan.osc (payload.reverse ++ [0x5D, ESC]) false).step u (u.step ESC) ESC).scan =
        .osc (ESC :: (payload.reverse ++ [0x5D, ESC])) true := by
      simp [Scan.step, Scan.folds, Scan.stepLow, hfit, ESC, BEL]
    rw [progress_feed_cons, hesc, hstep, feed_single_progress]
    simp [Scan.hears, fold, STFinal, BEL, (heldPayload_plain payload h).2, heardOsc_eq]

end Terminal.Mediation
