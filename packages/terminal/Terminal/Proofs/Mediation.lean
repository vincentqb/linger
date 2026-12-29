module

import all Terminal.CoreCode.Mediation
public import Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Render
import all Terminal.Proofs.Conform.Parse

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

theorem da1Reply_eq (s : Stream.Seen) :
    Stream.csiReply versionNumber s [ESC, 0x5B, 0x63] = da1Reply := by
  simp [Stream.csiReply, da1Reply, ESC]

theorem csiEnd_scan (u v : Vt) (rev : Bytes) (f : UInt8) : (csiEnd u v rev f).scan = .ground := by
  unfold csiEnd
  split <;> rfl

theorem csiLongEnd_scan (u : Vt) (f : UInt8) : (csiLongEnd u f).scan = .ground := by
  unfold csiLongEnd
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem csiLongEnd_replies (u : Vt) (f : UInt8) : (csiLongEnd u f).replies = [] := by
  unfold csiLongEnd
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem oscEnd_scan (seq p : Bytes) : (oscEnd seq p).scan = .ground := by
  unfold oscEnd
  split <;> rfl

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

theorem repRelease_none {u : Vt} {b : UInt8} (hb : fold b ≠ 0x62) : repRelease u b = none := by
  cases h : repRelease u b with
  | none => rfl
  | some out => exact absurd (repRelease_final h) hb

theorem advance_of_ne_rep (s : Scan) (u v : Vt) {b : UInt8} (hb : fold b ≠ 0x62) :
    s.advance u v b = s.step u v b := by
  unfold Scan.advance
  rw [repRelease_none hb]
  cases s.resumed b <;> rfl

theorem advance_of_ne {s : Scan} (u v : Vt) (b : UInt8) (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hl : s ≠ .csiLong) : s.advance u v b = s.step u v b := by
  cases s
  case csi rev => exact absurd rfl (h rev)
  case c1 inner => exact absurd rfl (hc inner)
  case csiLong => exact absurd rfl hl
  all_goals rfl

theorem advance_of_release_none (s : Scan) {u : Vt} (v : Vt) {b : UInt8}
    (h : repRelease u b = none) : s.advance u v b = s.step u v b := by
  unfold Scan.advance
  rw [h]
  cases s.resumed b <;> rfl

theorem advance_release (rev : Bytes) {u : Vt} (v : Vt) {b : UInt8} {out : Bytes}
    (h : repRelease u b = some out) :
    (Scan.csi rev).advance u v b = { scan := .ground, visible := out } := by
  unfold Scan.advance
  rw [h]
  rfl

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

theorem advance_replies (s : Scan) (u v : Vt) (b : UInt8) :
    (s.advance u v b).replies = [] ∨ (s.advance u v b).replies = (s.step u v b).replies := by
  unfold Scan.advance
  split
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

theorem not_cancel_of_ge {b : UInt8} (h : 0x20 ≤ b) : (b == 0x18 || b == 0x1A) = false := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  constructor <;> (rintro rfl; exact absurd h (by decide))

def NoNl (bs : Bytes) : Prop := ∀ b ∈ bs, b ≠ 0x0D ∧ b ≠ 0x0A

theorem NoNl.nil : NoNl [] := by
  intro b hb; simp at hb

theorem NoNl.append {a b : Bytes} (ha : NoNl a) (hb : NoNl b) : NoNl (a ++ b) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem capByte_no_nl (b : UInt8) (h : Stream.capByte b = true) : b ≠ 0x0D ∧ b ≠ 0x0A :=
  ⟨by
    rintro rfl; revert h; decide, by
    rintro rfl; revert h; decide⟩

theorem noNl_digits (n : Nat) : NoNl (digits n) := fun b hb =>
  let h := (digits_range n b hb).1
  ⟨by
    rintro rfl; exact absurd h (by decide), by
    rintro rfl; exact absurd h (by decide)⟩

theorem noNl_dec (n : Nat) : NoNl (Ref.dec n) := by
  rw [Conform.dec_eq_digits]
  exact noNl_digits n

theorem noNl_lit {bs : Bytes} (h : bs.all (fun b => b != 0x0D && b != 0x0A) = true) : NoNl bs := by
  intro b hb
  have := List.all_eq_true.1 h b hb
  simp only [Bool.and_eq_true, bne_iff_ne] at this
  exact this

theorem noNl_filter (payload : Bytes) : NoNl (payload.filter Stream.capByte) := fun b hb =>
  capByte_no_nl b (List.mem_filter.1 hb).2

theorem noNl_csiReply (s : Stream.Seen) (seq : Bytes) :
    NoNl (Stream.csiReply versionNumber s seq) := by
  unfold Stream.csiReply
  repeat' split
  all_goals repeat' apply NoNl.append
  all_goals
    first
    | exact noNl_dec _
    | exact noNl_lit (by decide)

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

theorem noNl_oscReply (p : Bytes) : NoNl (Stream.oscReply p) := by
  unfold Stream.oscReply Stream.colourReply
  repeat' split
  all_goals exact noNl_lit (by decide)

theorem noNl_dcsReply (k : UInt8) (payload : Bytes) : NoNl (Stream.dcsReply k payload) := by
  unfold Stream.dcsReply
  split
  · repeat' apply NoNl.append
    all_goals
      first
      | exact noNl_filter _
      | exact noNl_lit (by decide)
  · exact noNl_lit (by decide)

theorem escStep_noNl (b : UInt8) : NoNl (escStep b).replies := by
  unfold escStep
  repeat' split
  all_goals
    first
    | exact NoNl.nil
    | exact noNl_lit (by decide)

theorem csiEnd_noNl (u v : Vt) (rev : Bytes) (f : UInt8) : NoNl (csiEnd u v rev f).replies := by
  unfold csiEnd
  split
  · exact noNl_csiAnswer _ _ _
  · exact NoNl.nil

theorem oscEnd_noNl (seq p : Bytes) : NoNl (oscEnd seq p).replies := by
  unfold oscEnd
  split
  · exact noNl_oscReply _
  · exact NoNl.nil

theorem groundStep_replies (b : UInt8) : (groundStep b).replies = [] := by
  unfold groundStep
  repeat' split
  all_goals rfl

theorem dcsHeadEnd_replies (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).replies = [] := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals rfl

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

theorem step_reply_noNl (s : Scan) (u v : Vt) (b : UInt8) : NoNl (s.step u v b).replies := by
  unfold Scan.step
  repeat' split
  all_goals try simp only [groundStep_replies, Scan.cancel]
  all_goals
    first
    | exact NoNl.nil
    | exact stepLow_reply_noNl _ u v _

theorem advance_reply_noNl (s : Scan) (u v : Vt) (b : UInt8) : NoNl (s.advance u v b).replies := by
  rcases advance_replies s u v b with h | h
  · rw [h]
    exact NoNl.nil
  · rw [h]
    exact step_reply_noNl s u v b

theorem versionNumber_eq : versionNumber = "0.1.0" := rfl

theorem feed_replies_noNl (v : Vt) (s : Scan) (bs : Bytes) : NoNl (feed v s bs).replies := by
  induction bs generalizing v s with
  | nil =>
    intro b hb; simp [feed] at hb
  | cons c cs ih =>
    simp only [feed]
    exact NoNl.append (advance_reply_noNl s v (v.step c) c) (ih (v.step c) _)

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

theorem feed_vt (v : Vt) (s : Scan) (bytes : Bytes) : (feed v s bytes).vt = v.feed bytes := by
  induction bytes generalizing v s with
  | nil => rfl
  | cons b bs ih =>
    simp only [feed, Vt.feed, List.foldl_cons]
    exact ih (v := v.step b) (s := (s.advance v (v.step b) b).scan)

def StrBody (body : Bytes) : Prop := ∀ b ∈ body, b ≠ ESC ∧ b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A

theorem step_strPass_body (u v : Vt) (rang : Bool) {b : UInt8}
    (h : b ≠ ESC ∧ b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    (Scan.strPass false rang).step u v b = { scan := .strPass false rang, visible := [b] } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [Scan.step, Scan.folds, Scan.stepLow, h1, h2, h3, h4]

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

theorem feed_strPass_st (v : Vt) (body : Bytes) (h : StrBody body) :
    let r := feed v (.strPass false false) (body ++ [ESC, STFinal])
    r.scan = .ground ∧ r.visible = body ++ [ESC, STFinal] ∧ r.replies = [] := by
  have hf := feed_strPass_free v false body h
  rw [feed_append]
  simp only at hf ⊢
  obtain ⟨hs, hv, hr⟩ := hf
  rw [hs, hv, hr]
  simp [feed, advance_of_ne, Scan.step, Scan.folds, Scan.stepLow, Scan.owed, fold, ESC, STFinal]

theorem feed_apc_open (v : Vt) :
    (feed v .ground [ESC, 0x5F, 0x47]).scan = .strPass false false ∧
      (feed v .ground [ESC, 0x5F, 0x47]).visible = [ESC, 0x5F, 0x47] ∧
      (feed v .ground [ESC, 0x5F, 0x47]).replies = [] := ⟨rfl, rfl, rfl⟩

theorem feed_sixel_open (v : Vt) :
    (feed v .ground [ESC, 0x50, 0x71]).scan = .strPass false false ∧
      (feed v .ground [ESC, 0x50, 0x71]).visible = [ESC, 0x50, 0x71] ∧
      (feed v .ground [ESC, 0x50, 0x71]).replies = [] := ⟨rfl, rfl, rfl⟩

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

theorem apc_passthrough (v : Vt) (payload : Bytes) (h : StrBody payload) :
    let bytes := [ESC, 0x5F, 0x47] ++ payload ++ [ESC, STFinal]
    let r := feed v .ground bytes
    r.scan = .ground ∧ r.visible = bytes ∧ r.replies = [] :=
  let ⟨o1, o2, o3⟩ := feed_apc_open v
  feed_head_passthrough v _ payload h o1 o2 o3

theorem sixel_passthrough (v : Vt) (payload : Bytes) (h : StrBody payload) :
    let bytes := [ESC, 0x50, 0x71] ++ payload ++ [ESC, STFinal]
    let r := feed v .ground bytes
    r.scan = .ground ∧ r.visible = bytes ∧ r.replies = [] :=
  let ⟨o1, o2, o3⟩ := feed_sixel_open v
  feed_head_passthrough v _ payload h o1 o2 o3

theorem escStep_bounded (b : UInt8) : (escStep b).scan.Bounded := by
  unfold escStep
  repeat' split
  all_goals simp [Scan.Bounded, csiCap, oscCap]

theorem groundStep_bounded (b : UInt8) : (groundStep b).scan.Bounded := by
  unfold groundStep
  repeat' split
  all_goals
    first
    | trivial
    | simp [Scan.Bounded]

theorem csiEnd_bounded (u v : Vt) (rev : Bytes) (f : UInt8) : (csiEnd u v rev f).scan.Bounded := by
  rw [csiEnd_scan]
  trivial

theorem csiLongEnd_bounded (u : Vt) (f : UInt8) : (csiLongEnd u f).scan.Bounded := by
  rw [csiLongEnd_scan]
  trivial

theorem oscEnd_bounded (seq p : Bytes) : (oscEnd seq p).scan.Bounded := by
  rw [oscEnd_scan]
  trivial

theorem dcsHeadEnd_bounded (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).scan.Bounded := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals simp [Scan.Bounded, dcsCap]

theorem Scan.Bounded.stepLow {s : Scan} {u v : Vt} {b : UInt8} (h : s.Bounded) :
    (s.stepLow u v b).scan.Bounded := by
  cases s <;> unfold Scan.stepLow <;> dsimp only
  all_goals repeat' split
  all_goals
    first
    | with_reducible exact escStep_bounded _
    | with_reducible exact groundStep_bounded _
    | with_reducible exact csiEnd_bounded _ _ _ _
    | with_reducible exact csiLongEnd_bounded _ _
    | with_reducible exact oscEnd_bounded _ _
    | with_reducible exact dcsHeadEnd_bounded _ _
    | trivial
    | (simp_all [Scan.Bounded, dcsCap]; done)
    | (simp_all [Scan.Bounded, oscCap, holdCap]; omega)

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
      · exact groundStep_bounded _
    all_goals
      dsimp only
      split
      · split
        · split
          · exact h
          · trivial
        · exact Scan.Bounded.stepLow h
      · exact Scan.Bounded.stepLow h

theorem Scan.Bounded.advance {s : Scan} {u v : Vt} {b : UInt8} (h : s.Bounded) :
    (s.advance u v b).scan.Bounded := by
  rw [advance_scan]
  exact h.step

theorem feed_bounded (v : Vt) (s : Scan) (bytes : Bytes) (h : s.Bounded) :
    (feed v s bytes).scan.Bounded := by
  induction bytes generalizing v s with
  | nil => simpa [feed] using h
  | cons b bs ih =>
    simp only [feed]
    exact ih (v := v.step b) (s := (s.advance v (v.step b) b).scan) h.advance

def Scan.isC1 : Scan → Bool
  | .c1 _ => true
  | _ => false

def Scan.Flat : Scan → Prop
  | .c1 inner => inner.isC1 = false
  | _ => True

theorem flat_of_isC1 {s : Scan} (h : s.isC1 = false) : s.Flat := by
  cases s <;> simp_all [Scan.isC1, Scan.Flat]

theorem take_eq_self {α : Type} (l : List α) (k : Nat) : l.take k = l ↔ l.length ≤ k := by
  constructor
  · intro h
    have := congrArg List.length h
    simp only [List.length_take] at this
    omega
  · exact List.take_of_length_le

theorem capped_eq_low {s : Scan} (h : s.isC1 = false) : s.capped = s ↔ s.Bounded := by
  cases s <;> simp_all [Scan.isC1, Scan.capped, Scan.Bounded, take_eq_self]
  case dcs kind payloadRev escSeen => cases escSeen <;> simp [dcsCap]
  case oscHeld kind rev count escSeen =>
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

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

theorem escStep_low (b : UInt8) : (escStep b).scan.isC1 = false := by
  unfold escStep
  repeat' split
  all_goals rfl

theorem groundStep_low (b : UInt8) : (groundStep b).scan.isC1 = false := by
  unfold groundStep
  repeat' split
  all_goals rfl

theorem dcsHeadEnd_low (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).scan.isC1 = false := by
  unfold dcsHeadEnd
  dsimp only
  repeat' split
  all_goals rfl

theorem stepLow_low {s : Scan} {u v : Vt} {b : UInt8} (h : s.isC1 = false) :
    (s.stepLow u v b).scan.isC1 = false := by
  cases s <;> unfold Scan.stepLow <;> dsimp only
  all_goals repeat' split
  all_goals
    first
    | exact escStep_low _
    | exact groundStep_low _
    | (rw [csiEnd_scan]; rfl)
    | (rw [csiLongEnd_scan]; rfl)
    | (rw [oscEnd_scan]; rfl)
    | exact dcsHeadEnd_low _ _
    | rfl
    | simp_all [Scan.isC1]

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
      · exact flat_of_isC1 (groundStep_low _)
    all_goals
      dsimp only
      split
      · split
        · split
          · rfl
          · trivial
        · exact flat_of_isC1 (stepLow_low rfl)
      · exact flat_of_isC1 (stepLow_low rfl)

theorem advance_flat {s : Scan} {u v : Vt} {b : UInt8} (h : s.Flat) :
    (s.advance u v b).scan.Flat := by
  rw [advance_scan]
  exact step_flat h

theorem feed_flat (v : Vt) (s : Scan) (bytes : Bytes) (h : s.Flat) :
    (feed v s bytes).scan.Flat := by
  induction bytes generalizing v s with
  | nil => simpa [feed] using h
  | cons b bs ih =>
    simp only [feed]
    exact ih (v := v.step b) (s := (s.advance v (v.step b) b).scan) (advance_flat h)

theorem scan_capped (v : Vt) (s : Scan) (bytes : Bytes) (capped : s.capped = s) :
    (feed v s bytes).scan.capped = (feed v s bytes).scan := by
  obtain ⟨hb, hf⟩ := (capped_eq_iff s).mp capped
  exact (capped_eq_iff _).mpr ⟨feed_bounded v s bytes hb, feed_flat v s bytes hf⟩

theorem finish_exact (s : Scan) : finish s = (s.atEnd, .ground) := by rfl

theorem Scan.atEnd_le_held (s : Scan) : s.atEnd.length ≤ s.held.length := by
  cases s <;> simp [Scan.atEnd]

theorem finish_bounded (s : Scan) : (finish s).2.Bounded := by simp [finish, Scan.Bounded]

theorem Scan.held_le_caps {s : Scan} (h : s.Bounded) :
    s.held.length ≤ max csiCap (max oscCap dcsCap) := by
  induction s with
  | c1 inner ih => exact ih h
  | dcs kind payloadRev escSeen =>
    exact Nat.le_trans h (Nat.le_trans (Nat.le_max_right oscCap dcsCap) (Nat.le_max_right csiCap _))
  | oscPass escSeen => cases escSeen <;> simp [Scan.held, csiCap, oscCap, dcsCap]
  | strPass escSeen rang => cases escSeen <;> simp [Scan.held, csiCap, oscCap, dcsCap]
  | _ => simp_all [Scan.Bounded, Scan.held, csiCap, oscCap, dcsCap] <;> omega

theorem feed_held_le_caps (v : Vt) (s : Scan) (bs : Bytes) (h : s.Bounded) :
    (feed v s bs).scan.held.length ≤ max csiCap (max oscCap dcsCap) :=
  Scan.held_le_caps (feed_bounded v s bs h)

theorem finish_held_le_caps (s : Scan) (h : s.Bounded) :
    (finish s).1.length ≤ max csiCap (max oscCap dcsCap) := by
  rw [finish_exact]
  exact Nat.le_trans (Scan.atEnd_le_held s) (Scan.held_le_caps h)

theorem hears_bell : Scan.ground.hears BEL = { asks := true } := by simp [Scan.hears, BEL]

theorem hears_bell_sequence (rev : Bytes) :
    Scan.esc.hears BEL = { asks := true } ∧ (Scan.csi rev).hears BEL = { asks := true } := by
  simp [Scan.hears, BEL]

theorem hears_outside (b : UInt8) (h : b ≠ BEL) (rev : Bytes) :
    Scan.ground.hears b = {} ∧ Scan.esc.hears b = {} ∧ (Scan.csi rev).hears b = {} := by
  simp [Scan.hears, h]

theorem hears_string (sos escSeen rang : Bool) (kind : UInt8) (rev payloadRev : Bytes) (b : UInt8)
    (h : b ≠ BEL) :
    (Scan.strPass escSeen rang).hears b = {} ∧
      (Scan.strDrop sos escSeen).hears b = {} ∧
      (Scan.dcsHead rev).hears b = {} ∧
      Scan.apcIntro.hears b = {} ∧
      (Scan.dcs kind payloadRev escSeen).hears b = {} ∧
      (Scan.oscPass escSeen).hears b = {} ∧ (Scan.oscDrop escSeen).hears b = {} := by
  simp [Scan.hears, h]

theorem hears_string_bell (escSeen rang : Bool) (kind : UInt8) (payloadRev : Bytes) :
    (Scan.strPass escSeen rang).hears BEL = { asks := true } ∧
      (Scan.strDrop false escSeen).hears BEL = { asks := true } ∧
      (Scan.strDrop true true).hears BEL = { asks := true } ∧
      (Scan.strDrop true false).hears BEL = {} ∧
      (Scan.dcs kind payloadRev escSeen).hears BEL = { asks := true } ∧
      (Scan.oscPass escSeen).hears BEL = {} := by
  simp [Scan.hears, BEL]

theorem hears_osc_end (rev : Bytes) (escSeen : Bool) :
    (Scan.osc rev escSeen).hears BEL = heardOsc (heldPayload rev) := by
  cases escSeen <;> simp [Scan.hears, fold, BEL]

theorem heardOsc_eq (payload : Bytes) :
    heardOsc payload =
      { asks := (noticeOf payload).isSome, notice := noticeOf payload,
        progress := progressOf payload } := rfl

theorem noticeOf_osc9 (text : Bytes) :
    noticeOf (0x39 :: 0x3B :: text) = if subcommand text then none else some text := rfl

theorem noticeOf_progress (rest : Bytes) :
    noticeOf (0x39 :: 0x3B :: 0x34 :: 0x3B :: rest) = none := by simp [noticeOf, subcommand]

theorem hears_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).asks =
        ((s.hears b).asks || (feed (v.step b) (s.step v (v.step b) b).scan bs).asks) ∧
      (feed v s (b :: bs)).notice =
        (feed (v.step b) (s.step v (v.step b) b).scan bs).notice.or (s.hears b).notice := by
  simp only [feed, advance_scan, and_self]

theorem scan_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).scan = (feed (v.step b) (s.step v (v.step b) b).scan bs).scan := by
  simp only [feed, advance_scan]

theorem feed_single (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).asks = (s.hears b).asks ∧
      (feed v s [b]).notice = (s.hears b).notice ∧
      (feed v s [b]).scan = (s.step v (v.step b) b).scan := by
  simp [feed, advance_scan]

theorem feed_append_heard (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).asks =
        ((feed v s a).asks || (feed (feed v s a).vt (feed v s a).scan b).asks) ∧
      (feed v s (a ++ b)).notice =
        (feed (feed v s a).vt (feed v s a).scan b).notice.or (feed v s a).notice ∧
      (feed v s (a ++ b)).scan = (feed (feed v s a).vt (feed v s a).scan b).scan := by
  rw [feed_append]
  exact ⟨rfl, rfl, rfl⟩

def Outside (s : Scan) : Prop := s = .ground ∨ ∃ rev, s = .lead rev

theorem groundStep_outside {b : UInt8} (h : b ≠ ESC) : Outside (groundStep b).scan := by
  unfold groundStep
  simp only [beq_iff_eq, h, ↓reduceIte]
  repeat' split
  all_goals simp [Outside]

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
        | exact groundStep_outside h
        | simp [Outside]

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

def Plain (payload : Bytes) : Prop := ∀ b ∈ payload, b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A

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

theorem feed_osc_open (v : Vt) :
    (feed v .ground [ESC, 0x5D]).scan = .osc [0x5D, ESC] false ∧
      (feed v .ground [ESC, 0x5D]).asks = false ∧ (feed v .ground [ESC, 0x5D]).notice = none :=
  ⟨rfl, rfl, rfl⟩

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

theorem heldPayload_length (rev : Bytes) : (heldPayload rev).length ≤ rev.length - 2 := by
  unfold heldPayload
  simp only [List.length_drop, List.length_reverse]
  have := (List.dropWhile_suffix (l := rev) (p := (· == ESC))).length_le
  omega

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

theorem marks_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).marks =
      (s.mark b).toList ++ (feed (v.step b) (s.step v (v.step b) b).scan bs).marks := by
  simp only [feed, advance_scan]

theorem feed_append_marks (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).marks =
      (feed v s a).marks ++ (feed (feed v s a).vt (feed v s a).scan b).marks := by
  rw [feed_append]

theorem feed_single_mark (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).marks = (s.mark b).toList := by simp [feed]

theorem feed_osc_open_marks (v : Vt) : (feed v .ground [ESC, 0x5D]).marks = [] := rfl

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

theorem urlValue_length (bs : Bytes) : (urlValue bs).1.length ≤ bs.length := by
  fun_induction urlValue bs <;> simp_all
  omega

theorem wordValue_length (q : Quoting) (bs : Bytes) : (wordValue q bs).1.length ≤ bs.length := by
  fun_induction wordValue q bs <;> simp_all <;> omega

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

theorem feed_cmdline_le (v : Vt) (s : Scan) (bs : Bytes) (hs : s.Bounded) (cmdline : Cmdline)
    (h : .runs cmdline ∈ (feed v s bs).marks) : cmdline.bytes.length ≤ oscCap := by
  induction bs generalizing v s with
  | nil => simp [feed] at h
  | cons b bs ih =>
    rw [marks_feed_cons, List.mem_append] at h
    rcases h with h | h
    · exact mark_cmdline_le hs b cmdline (Option.mem_toList.mp h)
    · exact ih (v.step b) _ hs.step h

theorem progress_feed_cons (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).progress =
      (feed (v.step b) (s.step v (v.step b) b).scan bs).progress.or (s.hears b).progress := by
  simp only [feed, advance_scan]

theorem feed_append_progress (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).progress =
      (feed (feed v s a).vt (feed v s a).scan b).progress.or (feed v s a).progress := by
  rw [feed_append]

theorem feed_single_progress (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).progress = (s.hears b).progress := by simp [feed]

theorem feed_osc_open_progress (v : Vt) : (feed v .ground [ESC, 0x5D]).progress = none := rfl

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
