module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Held
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Whole

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The clipboard writes an OSC asks for

From ground, from any terminal, a stream of whole tokens asks for each token's clipboard write, in
order (`stream_clips`), and an OSC with a plain payload asks for the clipboard write its
payload asks for in the bytes it takes (`clipOf`), as BEL, ST or ESC BEL ends it, its `]` raised
to 8 bits or not (`osc_clips`, `esc_bel_clips`), and none while it lasts, when CAN or SUB cancels
it, or when the byte after its ESC ends nothing (`unended_clips`). Past `holdCap` the scanner reads
the write from what the terminal's collector holds of the payload, its first `oscKept` bytes
(`collect_plain`), as the scanner decides on its first `oscCap - 2` (`oscAt`). -/

namespace Terminal.Mediation.Clips

open Terminal.Vt Terminal.Render Terminal.Mediation.Whole

/-! ## What the terminal's collector holds -/

/-- A terminal record with the parser state it already has is itself. -/
theorem pstate_self {w : Vt} {p : PState} (h : w.pstate = p) : { w with pstate := p } = w := by
  subst h
  rfl

/-- From any terminal, `ESC ]`, its `]` raised to 8 bits or not, opens an OSC with an empty
collector and no character pending. -/
theorem esc_open_osc (v : Vt) {b : UInt8} (hb : b = 0x5D ∨ b = 0xDD) :
    ((v.step 0x1B).step b).u8need = 0 ∧ ((v.step 0x1B).step b).pstate = .osc #[] false := by
  have hc : ¬((b == 0x18 || b == 0x1A) = true) := by rcases hb with rfl | rfl <;> decide
  obtain ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩⟩ := Conform.step_esc_any v
  · rw [step_of_esc_quiet b he hz]
    rcases hb with rfl | rfl <;> exact ⟨hz, rfl⟩
  · rw [step_of_osc_quiet b he hz, Conform.stepOsc_esc _ _ hc]
    rcases hb with rfl | rfl <;> exact ⟨hz, rfl⟩
  · rw [step_of_str b he, abortUtf8_of_uz b hz, Conform.stepStr_esc _ _ hc]
    rcases hb with rfl | rfl <;> exact ⟨hz, rfl⟩

/-- Bytes pushed below the collector's cap are held whole. -/
theorem oscPush_toList :
    ∀ (bs : Bytes) (acc : Array UInt8),
      acc.size + bs.length ≤ 2048 → (bs.foldl Held.oscPush acc).toList = acc.toList ++ bs
  | [], acc, _ => by simp
  | b :: bs, acc, h => by
    have hs : ¬2048 ≤ acc.size := by
      simp at h
      omega
    rw [List.foldl_cons, show Held.oscPush acc b = acc.push b from ite_eq_right hs,
      oscPush_toList bs (acc.push b)
        (by
          simp at h ⊢; omega)]
    simp

/-- A plain payload leaves an open OSC's collector holding its first `oscKept` bytes, with no
character pending. -/
theorem collect_plain {w : Vt} (hw : w.pstate = .osc #[] false) (hu : w.u8need = 0) {q : Bytes}
    (hq : Plain q) :
    (w.feed q).u8need = 0 ∧
      ∃ acc, (w.feed q).pstate = .osc acc false ∧ acc.toList = q.take oscKept := by
  rw [← pstate_self hw, Held.osc_run w hu q #[] hq]
  refine ⟨hu, _, rfl, ?_⟩
  rw [Held.oscPush_take q #[] (by simp),
    oscPush_toList _ #[]
      (by
        simp; omega)]
  rfl

/-- An OSC's ESC keeps its collector. -/
theorem collect_esc {u : Vt} {acc : Array UInt8} (hu : u.pstate = .osc acc false)
    (hz : u.u8need = 0) : (u.step 0x1B).pstate = .osc acc true := by
  rw [step_of_osc_quiet 0x1B hu hz]
  rfl

/-! ## The scanner within an OSC's payload -/

/-- The scanner's state once it has read, from ground, `ESC ]` and the plain payload bytes `q`:
within `holdCap` as `oscAfter` has it, and past it a title to its first `oscKept` payload bytes,
a data string that streams, or one withheld, as what its first `oscCap` bytes are. -/
def oscAt (q : Bytes) : Scan :=
  if q.length + 2 ≤ holdCap then oscAfter q
  else
    match Stream.oscKind (q.take (oscCap - 2)) with
    | some .title => oscAfter q
    | some .data => .oscPass false
    | _ => .oscDrop false false

/-- The state of a payload within `holdCap`… -/
theorem oscAt_fit {q : Bytes} (h : q.length + 2 ≤ holdCap) : oscAt q = oscAfter q := by
  unfold oscAt
  rw [ite_eq_left h]

/-- …and of a title of any length… -/
theorem oscAt_title {q : Bytes} (hk : Stream.oscKind (q.take (oscCap - 2)) = some .title) :
    oscAt q = oscAfter q := by
  unfold oscAt
  split
  · rfl
  · simp [hk]

/-- …and past it, of a data string… -/
theorem oscAt_data {q : Bytes} (h : ¬q.length + 2 ≤ holdCap)
    (hk : Stream.oscKind (q.take (oscCap - 2)) = some .data) : oscAt q = .oscPass false := by
  unfold oscAt
  rw [ite_eq_right h]
  simp [hk]

/-- …and of any other. -/
theorem oscAt_cut {q : Bytes} (h : ¬q.length + 2 ≤ holdCap)
    (hd : Stream.oscKind (q.take (oscCap - 2)) ≠ some .data)
    (ht : Stream.oscKind (q.take (oscCap - 2)) ≠ some .title) : oscAt q = .oscDrop false false := by
  unfold oscAt
  rw [ite_eq_right h]
  split
  · next heq => exact absurd heq ht
  · next heq => exact absurd heq hd
  · rfl

/-- An OSC that streams shows clients each plain byte as it comes… -/
theorem pass_stay (u w : Vt) {b : UInt8} (hb : b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    ((Scan.oscPass false).advance u w b).scan = .oscPass false := by
  obtain ⟨hbel, hesc, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hesc]

/-- …and holds the ESC that may begin ST. -/
theorem pass_esc (u w : Vt) : ((Scan.oscPass false).advance u w ESC).scan = .oscPass true := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  simp [Scan.stepLow, esc_ne_bel]

/-- A data string held whole to `holdCap` streams from its next byte… -/
theorem held_pass (u w : Vt) {rev : Bytes} {b : UInt8}
    (hb : b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    ((Scan.oscHeld .data rev holdCap false).advance u w b).scan = .oscPass false := by
  obtain ⟨hbel, hesc, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hesc]

/-- …and from an ESC there, which may begin ST… -/
theorem held_pass_esc (u w : Vt) {rev : Bytes} :
    ((Scan.oscHeld .data rev holdCap false).advance u w ESC).scan = .oscPass true := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  simp [Scan.stepLow, esc_ne_bel]

/-- …and any other OSC held whole to `holdCap` is withheld from its next byte. -/
theorem held_cut (u w : Vt) {kind : Held} {rev : Bytes} {b : UInt8} (hk : kind ≠ .data)
    (hb : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    ((Scan.oscHeld kind rev holdCap false).advance u w b).scan = .oscDrop (b == ESC) false := by
  obtain ⟨hbel, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  cases kind
  · simp [Scan.stepLow, hbel]
  · exact absurd rfl hk
  · simp [Scan.stepLow, hbel]

/-- A plain payload byte moves the scanner on to the state of the payload with it. -/
theorem oscAt_step (u w : Vt) {q : Bytes} {b : UInt8}
    (hb : b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    ((oscAt q).advance u w b).scan = oscAt (q ++ [b]) := by
  have hb' : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A := ⟨hb.1, hb.2.2⟩
  have hesc : (b == ESC) = false := beq_false_of_ne hb.2.1
  have hcap : oscCap = 256 := rfl
  have hhold : holdCap = 65535 := rfl
  have hkept : oscKept = 2048 := rfl
  have hl : (q ++ [b]).length = q.length + 1 := by simp
  by_cases h1 : q.length + 3 ≤ holdCap
  · rw [oscAt_fit (by omega), oscAt_fit (by omega), oscAfter_step u w hb h1]
  · have htake : (q ++ [b]).take (oscCap - 2) = q.take (oscCap - 2) :=
      List.take_append_of_le_length (by omega)
    have hlong : ¬(q ++ [b]).length + 2 ≤ holdCap := by omega
    have hshort : ¬q.length + 2 ≤ oscCap := by omega
    cases hk : Stream.oscKind (q.take (oscCap - 2)) with
    | none =>
      have hk' : Stream.oscKind ((q ++ [b]).take (oscCap - 2)) = none := by rw [htake, hk]
      rw [oscAt_cut hlong (by simp [hk']) (by simp [hk'])]
      by_cases h2 : q.length + 2 ≤ holdCap
      · rw [oscAt_fit h2, oscAfter_none hshort hk, drop_stay u w hb]
      · rw [oscAt_cut h2 (by simp [hk]) (by simp [hk]), drop_stay u w hb]
    | some
      kind =>
      have hk' : Stream.oscKind ((q ++ [b]).take (oscCap - 2)) = some kind := by rw [htake, hk]
      cases kind with
      | title =>
        rw [oscAt_title hk, oscAt_title hk', oscAfter_title hshort hk,
          oscAfter_title (by omega) hk', held_stay u w hb (by omega) (by omega),
          List.take_append_of_le_length (by omega), hl,
          show min (q.length + 1) oscKept = min q.length oscKept by omega]
      | data =>
        rw [oscAt_data hlong hk']
        by_cases h2 : q.length + 2 ≤ holdCap
        · rw [oscAt_fit h2, oscAfter_whole hshort hk (by simp),
            show q.length + 2 = holdCap by omega, held_pass u w hb]
        · rw [oscAt_data h2 hk, pass_stay u w hb]
      | control =>
        rw [oscAt_cut hlong (by simp [hk']) (by simp [hk'])]
        by_cases h2 : q.length + 2 ≤ holdCap
        · rw [oscAt_fit h2, oscAfter_whole hshort hk (by simp),
            show q.length + 2 = holdCap by omega, held_cut u w (by simp) hb', hesc]
        · rw [oscAt_cut h2 (by simp [hk]) (by simp [hk]), drop_stay u w hb]

/-! ## The clipboard writes the scanner hears -/

/-- No byte that cancels completes a clipboard write. -/
theorem clip_cancel (s : Scan) (u : Vt) {b : UInt8} (hb : b = 0x18 ∨ b = 0x1A) :
    s.clip u b = none := by
  unfold Scan.clip
  rcases hb with rfl | rfl <;> rfl

/-- An OSC withheld hears no clipboard write. -/
theorem clip_drop (e c : Bool) (u : Vt) (b : UInt8) : (Scan.oscDrop e c).clip u b = none := by
  unfold Scan.clip
  split <;> rfl

/-- Within an OSC's payload, no byte but BEL, or one that cancels, completes a clipboard write. -/
theorem oscAt_clip (u : Vt) (q : Bytes) {b : UInt8} (hb : b ≠ BEL) : (oscAt q).clip u b = none := by
  by_cases hc : (b == 0x18 || b == 0x1A) = true
  · exact clip_cancel _ u (by simpa using hc)
  · have hbel : (b == BEL) = false := beq_false_of_ne hb
    unfold oscAt oscAfter
    repeat' split
    all_goals simp [Scan.clip, hc, hbel]

/-- What a clipboard write a byte after an ESC completes is, from what the OSC asks for: none when
the byte cancels, the OSC's when it folds to BEL or ST's final byte, and none otherwise. -/
def ended (t : UInt8) (c : Option (Option Clip)) : Option (Option Clip) :=
  if (t == 0x18 || t == 0x1A) = true then none
  else if (fold t == BEL || fold t == STFinal) = true then c else none

/-- An ESC that may end nothing asks for nothing. -/
theorem ended_none (t : UInt8) : ended t none = none := by
  unfold ended
  split
  · rfl
  · split <;> rfl

/-- ST's final byte ends an OSC… -/
theorem ended_st (c : Option (Option Clip)) : ended STFinal c = c := rfl

/-- …and so does BEL after its ESC… -/
theorem ended_bel (c : Option (Option Clip)) : ended BEL c = c := rfl

/-- …and nothing else. -/
theorem ended_other {t : UInt8} (h1 : t ≠ 0x5C) (h2 : t ≠ 0xDC) (h3 : t ≠ 0x07)
    (c : Option (Option Clip)) : ended t c = none := by
  have e1 : t.toNat ≠ 0x5C := fun h => h1 (UInt8.toNat_inj.mp h)
  have e2 : t.toNat ≠ 0xDC := fun h => h2 (UInt8.toNat_inj.mp h)
  have e3 : t.toNat ≠ 0x07 := fun h => h3 (UInt8.toNat_inj.mp h)
  have hf : (fold t).toNat ≠ 0x07 ∧ (fold t).toNat ≠ 0x5C := by
    unfold fold
    by_cases h : 0xA0 ≤ t ∧ t < 0xFF
    · rw [ite_eq_left h, UInt8.toNat_sub]
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at h
      simp only [UInt8.reduceToNat, Nat.reducePow]
      omega
    · rw [ite_eq_right h]
      exact ⟨e3, e1⟩
  have hn : (fold t == BEL || fold t == STFinal) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact
      ⟨fun h =>
        hf.1
          (by
            rw [h]; rfl),
        fun h =>
        hf.2
          (by
            rw [h]; rfl)⟩
  unfold ended
  split
  · rfl
  · rw [hn]
    rfl

/-- The clipboard write an OSC held after its ESC hears… -/
theorem clip_osc_esc (rev : Bytes) (u : Vt) (t : UInt8) :
    (Scan.osc rev true).clip u t = ended t (clipOf (heldPayload rev) (rev.length + 1)) := rfl

/-- …and one held whole… -/
theorem clip_held_esc (kind : Held) (rev : Bytes) (count : Nat) (u : Vt) (t : UInt8) :
    (Scan.oscHeld kind rev count true).clip u t = ended t (clipOf (heldPayload rev) (count + 1)) :=
  rfl

/-- …and one that streams. -/
theorem clip_pass_esc (u : Vt) (t : UInt8) :
    (Scan.oscPass true).clip u t = ended t (passedClip u) := rfl

/-- A terminal whose collector holds a payload's first `oscCap - 2` bytes reads the write too long
to hold an OSC 52 asks for as they begin it. -/
theorem passedClip_of {u : Vt} {p : Bytes}
    (hu : ∃ acc e, u.pstate = .osc acc e ∧ acc.toList.take (oscCap - 2) = p.take (oscCap - 2)) :
    passedClip u = if clipBegins (p.take (oscCap - 2)) then some none else none := by
  obtain ⟨acc, e, he, ht⟩ := hu
  unfold passedClip
  simp only [he, ht]

/-! ## What an OSC's payload asks for -/

/-- An OSC whose size passes `holdCap` asks for a write too long to hold, when its first
`oscCap - 2` payload bytes begin a set. -/
theorem clipOf_long {p : Bytes} {n : Nat} (h : ¬n ≤ holdCap + 1) :
    clipOf p n = if clipBegins (p.take (oscCap - 2)) then some none else none := by
  unfold clipOf
  rw [ite_eq_right h]

/-- An OSC whose first `oscCap - 2` payload bytes begin no set asks for nothing, whatever its
size. -/
theorem clipOf_unbegun {p : Bytes} (hb : clipBegins (p.take (oscCap - 2)) = false) (n : Nat) :
    clipOf p n = none := by
  have hs : clipSets p = false := by
    cases hs : clipSets p
    · rfl
    · rw [clipBegins_take (clipSets_begins hs)] at hb
      cases hb
  unfold clipOf
  rw [hs, hb]
  split <;> rfl

/-- Bytes that begin a set are what the scanner holds as a data string… -/
theorem begins_data {x : Bytes} (h : clipBegins x = true) : Stream.oscKind x = some .data := by
  have hn : Stream.oscNumber x = some 52 := by
    unfold clipBegins at h
    split at h
    · rfl
    · cases h
  have hq : ¬(Stream.oscNumber x = some 0 ∨ Stream.oscNumber x = some 2) := by simp [hn]
  unfold Stream.oscKind
  rw [ite_eq_right hq]
  simp [h]

/-- …so bytes the scanner holds as anything else begin none. -/
theorem kind_unbegun {x : Bytes} (hk : Stream.oscKind x ≠ some .data) : clipBegins x = false := by
  cases h : clipBegins x
  · rfl
  · exact absurd (begins_data h) hk

/-- A title's first `oscKept` payload bytes begin no set either. -/
theorem kept_unbegun {p : Bytes} (hk : Stream.oscKind (p.take (oscCap - 2)) = some .title) :
    clipBegins ((p.take oscKept).take (oscCap - 2)) = false := by
  rw [List.take_take, show min (oscCap - 2) oscKept = oscCap - 2 from rfl]
  exact
    kind_unbegun
      (by
        rw [hk]; simp)

/-- **BEL ends an OSC's plain payload asking for the clipboard write it asks for**, from a terminal
whose collector holds the payload's first `oscCap - 2` bytes. -/
theorem oscAt_bel (u : Vt) {p : Bytes} (h : Plain p)
    (hu : ∃ acc e, u.pstate = .osc acc e ∧ acc.toList.take (oscCap - 2) = p.take (oscCap - 2)) :
    (oscAt p).clip u BEL = clipOf p (p.length + 3) := by
  have hcap : oscCap = 256 := rfl
  have hhold : holdCap = 65535 := rfl
  have hkept : oscKept = 2048 := rfl
  have hp := heldPayload_plain p h
  have hpk := heldPayload_plain (p.take oscKept) (fun b hb => h b (List.mem_of_mem_take hb))
  by_cases h1 : p.length + 2 ≤ oscCap
  · rw [oscAt_fit (by omega), oscAfter_short h1]
    show clipOf (heldPayload (p.reverse ++ [0x5D, ESC])) ((p.reverse ++ [0x5D, ESC]).length + 1) = _
    rw [hp.1]
    simp
  · cases hk : Stream.oscKind (p.take (oscCap - 2)) with
    | none =>
      rw [clipOf_unbegun
          (kind_unbegun
            (by
              rw [hk]; simp))]
      by_cases h2 : p.length + 2 ≤ holdCap
      · rw [oscAt_fit h2, oscAfter_none h1 hk]
        exact clip_drop _ _ u BEL
      · rw [oscAt_cut h2 (by simp [hk]) (by simp [hk])]
        exact clip_drop _ _ u BEL
    | some kind =>
      cases kind with
      | title =>
        rw [oscAt_title hk, oscAfter_title h1 hk,
          clipOf_unbegun
            (kind_unbegun
              (by
                rw [hk]; simp))]
        show clipOf (heldPayload ((p.take oscKept).reverse ++ [0x5D, ESC])) _ = none
        rw [hpk.1]
        exact clipOf_unbegun (kept_unbegun hk) _
      | data =>
        by_cases h2 : p.length + 2 ≤ holdCap
        · rw [oscAt_fit h2, oscAfter_whole h1 hk (by simp)]
          show clipOf (heldPayload (p.reverse ++ [0x5D, ESC])) (p.length + 2 + 1) = _
          rw [hp.1]
        · rw [oscAt_data h2 hk, clipOf_long (by omega)]
          exact passedClip_of hu
      | control =>
        by_cases h2 : p.length + 2 ≤ holdCap
        · rw [oscAt_fit h2, oscAfter_whole h1 hk (by simp)]
          show clipOf (heldPayload (p.reverse ++ [0x5D, ESC])) (p.length + 2 + 1) = _
          rw [hp.1]
        · rw [oscAt_cut h2 (by simp [hk]) (by simp [hk]),
            clipOf_unbegun
              (kind_unbegun
                (by
                  rw [hk]; simp))]
          exact clip_drop _ _ u BEL

/-- **The byte after an OSC's ESC completes the clipboard write its plain payload asks for**, as
it ends the OSC (`ended`), from a terminal whose collector holds the payload's first `oscCap - 2`
bytes. -/
theorem oscAt_esc (x y : Vt) {p : Bytes} (h : Plain p)
    (hy : ∃ acc e, y.pstate = .osc acc e ∧ acc.toList.take (oscCap - 2) = p.take (oscCap - 2))
    (t : UInt8) :
    ((oscAt p).advance x y ESC).scan.clip y t = ended t (clipOf p (p.length + 4)) := by
  have hcap : oscCap = 256 := rfl
  have hhold : holdCap = 65535 := rfl
  have hkept : oscKept = 2048 := rfl
  have hp := heldPayload_plain p h
  have hpk := heldPayload_plain (p.take oscKept) (fun b hb => h b (List.mem_of_mem_take hb))
  have hesc : ESC ≠ BEL ∧ ESC ≠ 0x18 ∧ ESC ≠ 0x1A := by decide
  have title :
    Stream.oscKind (p.take (oscCap - 2)) = some .title →
      ¬p.length + 2 ≤ oscCap →
      ((oscAt p).advance x y ESC).scan.clip y t = ended t (clipOf p (p.length + 4)) := by
    intro hk h1
    rw [oscAt_title hk, oscAfter_title h1 hk, held_esc x y (by omega), clip_held_esc, hpk.2,
      clipOf_unbegun (kept_unbegun hk),
      clipOf_unbegun
        (kind_unbegun
          (by
            rw [hk]; simp))]
  by_cases h1 : p.length + 3 ≤ oscCap
  · rw [oscAt_fit (by omega), oscAfter_short (by omega),
      osc_push x y hesc
        (by
          simp; omega),
      beq_self_eq_true, clip_osc_esc, hp.2]
    simp
  · by_cases h2 : p.length + 2 = oscCap
    · have hdrop : (p.reverse ++ [0x5D, ESC]).reverse.drop 2 = p := by simp
      have htake : p.take (oscCap - 2) = p := List.take_of_length_le (by omega)
      have hfull : ¬(p.reverse ++ [0x5D, ESC]).length < oscCap := by
        simp; omega
      rw [oscAt_fit (by omega), oscAfter_short (by omega)]
      cases hk : Stream.oscKind p with
      | none =>
        rw [osc_drop x y hesc hfull
            (by
              rw [hdrop]; exact hk),
          clip_drop,
          clipOf_unbegun
            (kind_unbegun
              (by
                rw [htake, hk]; simp)),
          ended_none]
      | some
        kind =>
        rw [osc_hold x y hesc hfull
            (by
              rw [hdrop]; exact hk),
          beq_self_eq_true, clip_held_esc, hp.2]
        simp
    · have h3 : ¬p.length + 2 ≤ oscCap := by omega
      cases hk : Stream.oscKind (p.take (oscCap - 2)) with
      | none =>
        rw [clipOf_unbegun
            (kind_unbegun
              (by
                rw [hk]; simp)),
          ended_none]
        by_cases h4 : p.length + 2 ≤ holdCap
        · rw [oscAt_fit h4, oscAfter_none h3 hk, drop_esc]
          exact clip_drop _ _ y t
        · rw [oscAt_cut h4 (by simp [hk]) (by simp [hk]), drop_esc]
          exact clip_drop _ _ y t
      | some kind =>
        cases kind with
        | title => exact title hk h3
        | data =>
          by_cases h4 : p.length + 3 ≤ holdCap
          · rw [oscAt_fit (by omega), oscAfter_whole h3 hk (by simp), held_esc x y (by omega),
              clip_held_esc, hp.2]
          · by_cases h5 : p.length + 2 ≤ holdCap
            · rw [oscAt_fit h5, oscAfter_whole h3 hk (by simp),
                show p.length + 2 = holdCap by omega, held_pass_esc, clip_pass_esc,
                passedClip_of hy, clipOf_long (by omega)]
            · rw [oscAt_data h5 hk, pass_esc, clip_pass_esc, passedClip_of hy,
                clipOf_long (by omega)]
        | control =>
          by_cases h4 : p.length + 3 ≤ holdCap
          · rw [oscAt_fit (by omega), oscAfter_whole h3 hk (by simp), held_esc x y (by omega),
              clip_held_esc, hp.2]
          · rw [clipOf_unbegun
                (kind_unbegun
                  (by
                    rw [hk]; simp)),
              ended_none]
            by_cases h5 : p.length + 2 ≤ holdCap
            · rw [oscAt_fit h5, oscAfter_whole h3 hk (by simp),
                show p.length + 2 = holdCap by omega, held_cut x y (by simp) hesc]
              exact clip_drop _ _ y t
            · rw [oscAt_cut h5 (by simp [hk]) (by simp [hk]), drop_esc]
              exact clip_drop _ _ y t

/-! ## An OSC fed whole -/

/-- What a byte and the bytes after it ask for. -/
theorem feed_cons_clips (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).clips =
      (s.clip v b).toList ++ (feed (v.step b) (s.advance v (v.step b) b).scan bs).clips := rfl

/-- No bytes ask for nothing. -/
theorem feed_nil_clips (v : Vt) (s : Scan) : (feed v s []).clips = [] := rfl

/-- What two runs of bytes ask for. -/
theorem feed_append_clips (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).clips =
      (feed v s a).clips ++ (feed (feed v s a).vt (feed v s a).scan b).clips := by
  rw [feed_append]

/-- A plain payload moves the scanner on to the state of the payload with it, and asks for no
clipboard write. -/
theorem feed_oscAt (v : Vt) (q rest : Bytes) (h : Plain rest) :
    (feed v (oscAt q) rest).scan = oscAt (q ++ rest) ∧ (feed v (oscAt q) rest).clips = [] := by
  induction rest generalizing v q with
  | nil => exact ⟨by simp [feed], rfl⟩
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have hrest := ih (v.step b) (q ++ [b]) (fun c hc => h c (List.mem_cons_of_mem b hc))
    rw [feed_cons_scan, feed_cons_clips, oscAt_step v (v.step b) hb, oscAt_clip v q hb.1,
      show q ++ b :: bs = (q ++ [b]) ++ bs by simp]
    exact ⟨hrest.1, hrest.2⟩

/-- From ground, from any terminal, `ESC ]`, its `]` raised to 8 bits or not, and a plain payload
ask for no clipboard write, and leave the scanner in the state of the payload and the terminal in
the OSC, its collector holding the payload's first `oscKept` bytes, with no character pending. -/
theorem feed_payload (v : Vt) {i : UInt8} (hi : i = 0x5D ∨ i = 0xDD) {p : Bytes} (h : Plain p) :
    (feed v .ground ([0x1B, i] ++ p)).scan = oscAt p ∧
      (feed v .ground ([0x1B, i] ++ p)).clips = [] ∧
      (v.feed ([0x1B, i] ++ p)).u8need = 0 ∧
      ∃ acc, (v.feed ([0x1B, i] ++ p)).pstate = .osc acc false ∧ acc.toList = p.take oscKept := by
  have hopen :
    (feed v .ground [0x1B, i]).scan = oscAt [] ∧ (feed v .ground [0x1B, i]).clips = [] := by
    rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨hz, hw⟩ := esc_open_osc v hi
  have hrest := feed_oscAt (feed v .ground [0x1B, i]).vt [] p h
  obtain ⟨hz', hc⟩ := collect_plain hw hz h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [feed_append_scan, hopen.1, hrest.1, List.nil_append]
  · rw [feed_append_clips, hopen.2, hopen.1, hrest.2]
    rfl
  · rw [Vt.feed_append]
    exact hz'
  · rw [Vt.feed_append]
    exact hc

/-- The terminal after a payload, its collector holding the payload's first `oscKept` bytes, holds
its first `oscCap - 2`, after an ESC as before it. -/
theorem collect_take {u : Vt} {p : Bytes} {acc : Array UInt8} (hu : u.pstate = .osc acc false)
    (hz : u.u8need = 0) (hc : acc.toList = p.take oscKept) :
    (∃ acc e, u.pstate = .osc acc e ∧ acc.toList.take (oscCap - 2) = p.take (oscCap - 2)) ∧
      ∃ acc e,
        (u.step 0x1B).pstate = .osc acc e ∧ acc.toList.take (oscCap - 2) = p.take (oscCap - 2) := by
  have ht : acc.toList.take (oscCap - 2) = p.take (oscCap - 2) := by
    rw [hc, List.take_take]
    rfl
  exact ⟨⟨acc, false, hu, ht⟩, ⟨acc, true, collect_esc hu hz, ht⟩⟩

/-- **An OSC with a plain payload asks for the clipboard write its payload asks for**, ended by BEL
or ST, its `]` raised to 8 bits or not. -/
theorem osc_clips (v : Vt) (p : Bytes) (st : Bool) (h : Plain p) :
    (feed v .ground (Stream.Token.osc p st).bytes).clips = (Stream.Token.osc p st).clip.toList ∧
      (feed v .ground (Stream.Token.raised (.osc p st) 1).bytes).clips =
        (Stream.Token.osc p st).clip.toList := by
  have hend :
    ∀ i,
      i = 0x5D ∨ i = 0xDD →
        (feed v .ground ([0x1B, i] ++ p ++ (if st then [0x1B, 0x5C] else [0x07]))).clips =
          (Stream.Token.osc p st).clip.toList := by
    intro i hi
    obtain ⟨hs, hc, hz, acc, hu, ha⟩ := feed_payload v hi h
    obtain ⟨h1, h2⟩ := collect_take hu hz ha
    rw [feed_append_clips, hc, hs, feed_vt, List.nil_append]
    cases st with
    | false =>
      show (feed (v.feed ([0x1B, i] ++ p)) (oscAt p) [0x07]).clips = _
      rw [feed_cons_clips, oscAt_bel _ h h1, feed_nil_clips, List.append_nil]
      rfl
    | true =>
      show (feed (v.feed ([0x1B, i] ++ p)) (oscAt p) [0x1B, 0x5C]).clips = _
      rw [feed_cons_clips, oscAt_clip _ p esc_ne_bel, feed_cons_clips, oscAt_esc _ _ h h2, ended_st,
        feed_nil_clips, Option.toList_none, List.nil_append, List.append_nil]
      rfl
  exact ⟨hend 0x5D (.inl rfl), hend 0xDD (.inr rfl)⟩

/-- **An OSC with a plain payload ended by ESC BEL asks for what one ended by ST does.** -/
theorem esc_bel_clips (v : Vt) (p : Bytes) (h : Plain p) :
    (feed v .ground ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
      (Stream.Token.osc p true).clip.toList := by
  obtain ⟨hs, hc, hz, acc, hu, ha⟩ := feed_payload v (.inl rfl) h
  obtain ⟨-, h2⟩ := collect_take hu hz ha
  rw [feed_append_clips, hc, hs, feed_vt, List.nil_append, feed_cons_clips,
    oscAt_clip _ p esc_ne_bel, feed_cons_clips, oscAt_esc _ _ h h2, ended_bel, feed_nil_clips,
    Option.toList_none, List.nil_append, List.append_nil]
  rfl

/-- **An OSC asks for no clipboard write while its plain payload lasts, when CAN or SUB cancels
it, or when the byte after its ESC ends nothing.** -/
theorem unended_clips (v : Vt) (p : Bytes) (b : UInt8) (h : Plain p) :
    (feed v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
      (b = 0x18 ∨ b = 0x1A → (feed v .ground ([0x1B, 0x5D] ++ p ++ [b])).clips = []) ∧
      (b ≠ 0x5C →
        b ≠ 0xDC → b ≠ 0x07 → (feed v .ground ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips = []) := by
  obtain ⟨hs, hc, hz, acc, hu, ha⟩ := feed_payload v (.inl rfl) h
  obtain ⟨-, h2⟩ := collect_take hu hz ha
  refine ⟨hc, fun hb => ?_, fun h1 h2' h3 => ?_⟩
  · rw [feed_append_clips, hc, hs, feed_cons_clips, clip_cancel _ _ hb]
    rfl
  · rw [feed_append_clips, hc, hs, feed_vt, List.nil_append, feed_cons_clips,
      oscAt_clip _ p esc_ne_bel, feed_cons_clips, oscAt_esc _ _ h h2, ended_other h1 h2' h3]
    rfl

/-! ## A stream of whole tokens -/

/-- **The clipboard writes a stream of whole tokens asks for, fed from ground from any terminal**:
each token's, in order. -/
theorem stream_clips (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).clips = ts.filterMap Stream.Token.clip := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨vis, ht, -⟩ := token_sent v t (ok t List.mem_cons_self)
    have hr := ih (v.feed t.bytes) fun t' h => ok t' (List.mem_cons_of_mem _ h)
    have hs : (feed v .ground t.bytes).scan = .ground := by
      rw [← told_scan, ht]; rfl
    rw [List.flatMap_cons]
    show (feed v .ground (t.bytes ++ ts.flatMap Stream.Token.bytes)).told.clips = _
    rw [told_append, ht, hs]
    simp only [Told.append, tokenTold]
    rw [show
        (feed (v.feed t.bytes) .ground (ts.flatMap Stream.Token.bytes)).told.clips =
          ts.filterMap Stream.Token.clip
        from hr]
    cases h : t.clip <;> simp [h]

end Terminal.Mediation.Clips
