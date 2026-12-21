module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Sent
public import Terminal.CoreSpec.Classes

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # An OSC clients are shown whole

The scanner holds an OSC that clients are shown and that outgrows `oscCap` whole
(`Scan.oscHeld`), to its end within `holdCap` bytes, and shows clients nothing of it before its end
(`osc_whole_of`). Its end shows it as the whole payload's verdict has it, a clipboard's set without
its format effectors, as it shows a shorter one, but for a title, which clients are shown as the
terminal keeps it, its first `oscKept` payload bytes. What the scanner reads of an OSC's first
`oscCap` bytes (`Stream.oscKind`) names a title exactly when the whole payload's number does
(`kind_title`), and withholds an OSC only where the whole payload's verdict withholds it too
(`kind_none`), so that an OSC the scanner withholds whole past `oscCap` is one clients are not
shown.
-/

namespace Terminal.Mediation.Whole

open Terminal.Vt Terminal.Render

/-- Closes a goal about bytes by reading them, and the bytes the hypotheses bound, as numbers. -/
local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ESC, BEL, STFinal, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true,
              Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not, Bool.not_eq_true, not_and,
              not_or] at *) <;>
        omega))

/-! ## An OSC's number -/

/-- The number decimal digits `ds` write, as `Stream.oscNumber` reads the digits a payload begins
with: none unless they are digits, with no leading zero. -/
def numOf (ds : Bytes) : Option Nat :=
  if ds = [] ∨ (ds.length ≠ 1 ∧ ds.head? = some 0x30) ∨ ds.any (fun b => b < 0x30 || 0x39 < b) then
    none
  else some (ds.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0)

/-- An OSC's number is the number its digits write, up to its first `;`. -/
theorem oscNumber_eq (p : Bytes) : Stream.oscNumber p = numOf (p.takeWhile (· != 0x3B)) := rfl

/-- Each digit read multiplies what was read before by ten. -/
theorem digits_fold_ge (rest : Bytes) (init : Nat) :
    init * 10 ^ rest.length ≤ rest.foldl (fun n b => n * 10 + (b.toNat - 0x30)) init := by
  induction rest generalizing init with
  | nil => simp
  | cons b rest
    ih =>
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (10 ^ rest.length) 10, ←
      Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (ih _)

/-- A number of two digits or more, with no leading zero, is at least ten to the power of one
fewer. -/
theorem numOf_ge {ds : Bytes} {v : Nat} (h : numOf ds = some v) (hl : 2 ≤ ds.length) :
    10 ^ (ds.length - 1) ≤ v := by
  match ds, hl, h with
  | a :: rest, hl, h =>
    unfold numOf at h
    split at h
    · cases h
    · next hc =>
        cases h
        simp only [List.length_cons, Nat.add_sub_cancel, List.foldl_cons]
        simp only [List.length_cons] at hl
        have ha : 1 ≤ a.toNat - 0x30 := by
          simp only [reduceCtorEq, List.length_cons, ne_eq, List.head?_cons, Option.some.injEq,
            List.any_cons, Bool.or_eq_true, not_or, not_and] at hc
          have h0 := hc.2.1 (by omega)
          have h1 := hc.2.2.1
          u8
        calc
          10 ^ rest.length ≤ (0 * 10 + (a.toNat - 0x30)) * 10 ^ rest.length := by
            rw [Nat.zero_mul, Nat.zero_add]
            exact Nat.le_mul_of_pos_left _ ha
          _ ≤ _ := digits_fold_ge rest _

/-- Two digits or more write no title's number… -/
theorem numOf_ten {ds : Bytes} {v : Nat} (h : numOf ds = some v) (hl : 2 ≤ ds.length) : 10 ≤ v := by
  have := numOf_ge h hl
  have : 10 ^ 1 ≤ 10 ^ (ds.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- …and five or more none that a verdict names. -/
theorem numOf_big {ds : Bytes} {v : Nat} (h : numOf ds = some v) (hl : 5 ≤ ds.length) :
    10000 ≤ v := by
  have := numOf_ge h (by omega)
  have : 10 ^ 4 ≤ 10 ^ (ds.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- An OSC's first `oscCap` bytes name a title exactly when its whole payload does. -/
theorem number_take_title (p : Bytes) :
    (Stream.oscNumber (p.take (oscCap - 2)) = some 0 ∨
        Stream.oscNumber (p.take (oscCap - 2)) = some 2) ↔
      (Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2) := by
  rw [oscNumber_eq, oscNumber_eq, ← List.take_takeWhile]
  by_cases hl : (p.takeWhile (· != 0x3B)).length ≤ oscCap - 2
  · rw [List.take_of_length_le hl]
  · have hcap : oscCap = 256 := rfl
    have small : ∀ ds : Bytes, 2 ≤ ds.length → ¬(numOf ds = some 0 ∨ numOf ds = some 2) := by
      intro ds hds h
      rcases h with h | h <;> have := numOf_ten h hds <;> omega
    constructor
    · intro h
      exact
        absurd h
          (small _
            (by
              simp only [List.length_take]; omega))
    · intro h
      exact absurd h (small _ (by omega))

/-! ## What an OSC's first `oscCap` bytes tell of it -/

/-- What the scanner reads of an OSC is a title exactly when its number names one. -/
theorem oscKind_title (q : Bytes) :
    Stream.oscKind q = some .title ↔
      (Stream.oscNumber q = some 0 ∨ Stream.oscNumber q = some 2) := by
  unfold Stream.oscKind
  by_cases h : Stream.oscNumber q = some 0 ∨ Stream.oscNumber q = some 2
  · simp [h]
  · rw [ite_eq_right h]
    simp only [h, iff_false]
    repeat' split
    all_goals simp

/-- An OSC's first `oscCap` bytes are a title's exactly when its whole payload is. -/
theorem kind_title (p : Bytes) :
    Stream.oscKind (p.take (oscCap - 2)) = some .title ↔
      (Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2) :=
  (oscKind_title _).trans (number_take_title p)

/-- An OSC whose number is past every one its verdict names is withheld. -/
theorem verdict_big {p : Bytes} {v : Nat} (hn : Stream.oscNumber p = some v) (hv : 3008 < v) :
    Stream.oscVerdict p = .withheld := by
  unfold Stream.oscVerdict
  rw [hn]
  split
  all_goals simp only [Option.some.injEq, reduceCtorEq] at *
  all_goals
    first
    | omega
    | (subst_vars; rw [ite_eq_right (by omega), ite_eq_right (by omega)])

/-- The keys of iTerm2's OSC 1337 that its verdict shows are short. -/
theorem iterm_len {key : Bytes} (h : (Stream.itermVerdict key).written = true) :
    key.length ≤ 23 := by
  unfold Stream.itermVerdict at h
  split at h
  · next hk => rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  · split at h
    · next hk => rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    · cases h

/-- An OSC 52 that sets a clipboard begins as one does… -/
theorem clipSets_begins {p : Bytes} (h : Mediation.clipSets p = true) :
    Mediation.clipBegins p = true := by
  unfold Mediation.clipSets at h
  split at h
  · simp only [Bool.and_eq_true] at h
    simp only [Mediation.clipBegins]
    exact h.2
  · cases h

/-- …and so do its first `oscCap - 2` bytes. -/
theorem clipBegins_take {p : Bytes} (h : Mediation.clipBegins p = true) :
    Mediation.clipBegins (p.take (oscCap - 2)) = true := by
  unfold Mediation.clipBegins at h
  split at h
  · rename_i rest
    rw [show oscCap - 2 = 251 + 1 + 1 + 1 from rfl, List.take_succ_cons, List.take_succ_cons,
      List.take_succ_cons]
    simp only [Mediation.clipBegins, List.all_eq_true] at h ⊢
    exact fun b hb => h b (List.mem_of_mem_take hb)
  · cases h

/-- An OSC 52 holding a `?` sets no clipboard. -/
theorem clipSets_asked {p : Bytes} (hm : 0x3F ∈ p) : Mediation.clipSets p = false := by
  unfold Mediation.clipSets
  split
  · rename_i rest
    have hr : (0x3F : UInt8) ∈ rest := by simpa using hm
    have hall :
      (rest.all fun b => 0x20 ≤ b && b < 0x7F && b != 0x3F || Mediation.formatEffector b) = false :=
      List.all_eq_false.mpr ⟨_, hr, by decide⟩
    rw [hall, Bool.and_false]
  · rfl

/-- A payload that begins with bytes setting a clipboard is an OSC 52… -/
theorem clip_number {p q : Bytes} (h : Mediation.clipSets q = true) (hq : q <+: p) :
    Stream.oscNumber p = some 52 := by
  obtain ⟨r, rfl⟩ := hq
  unfold Mediation.clipSets at h
  split at h
  · rfl
  · cases h

/-- …so that clients are shown a title's payload, and any of its first bytes, as written. -/
theorem shown_title {p q : Bytes} (hq : q <+: p)
    (h : Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2) :
    Mediation.shownPayload q = q := by
  unfold Mediation.shownPayload
  cases hc : Mediation.clipSets q
  · rfl
  · rw [clip_number hc hq] at h
    simp at h

/-- A verdict that shows an OSC by its number, a `?` it lacks and its iTerm2 key shows one with
the same number, that lacks a `?` too and has the same key, unless the number names a title or a
clipboard. -/
theorem verdict_mono {p q : Bytes} {n : Nat} (hp : Stream.oscNumber p = some n)
    (hq : Stream.oscNumber q = some n) (h0 : n ≠ 0) (h2 : n ≠ 2) (h52 : n ≠ 52)
    (hc : p.contains 0x3F = false → q.contains 0x3F = false)
    (hk :
      (Stream.itermVerdict ((p.drop 5).takeWhile fun b => b != 0x3D)).written = true →
        (q.drop 5).takeWhile (fun b => b != 0x3D) = (p.drop 5).takeWhile fun b => b != 0x3D)
    (hw : (Stream.oscVerdict p).written = true) : (Stream.oscVerdict q).written = true := by
  unfold Stream.oscVerdict at hw ⊢
  rw [hp] at hw
  rw [hq]
  split at hw
  all_goals simp only [Option.some.injEq, reduceCtorEq] at *
  all_goals
    first
    | omega
    | exact hw
    | (rw [hk hw]; exact hw)
    | (cases hpc : List.contains p 63 <;> simp_all [Stream.Verdict.written]; done)
    | (cases hpc : List.contains p 63 <;> split <;> simp_all [Stream.Verdict.written])

/-- Bytes a prefix holds, its whole holds. -/
theorem contains_take {p : Bytes} (k : Nat) {b : UInt8} (h : p.contains b = false) :
    (p.take k).contains b = false := by
  rcases Bool.eq_false_or_eq_true ((p.take k).contains b) with hc | hc
  · rw [List.contains_iff_mem] at hc
    rw [List.contains_iff_mem.mpr (List.mem_of_mem_take hc)] at h
    cases h
  · exact hc

/-- An OSC whose first `oscCap` bytes the scanner withholds is one whose whole payload's verdict
withholds it. -/
theorem kind_none (p : Bytes) (hk : Stream.oscKind (p.take (oscCap - 2)) = none) :
    (Stream.oscVerdict p).written = false := by
  have hq :
    ¬(Stream.oscNumber (p.take (oscCap - 2)) = some 0 ∨
        Stream.oscNumber (p.take (oscCap - 2)) = some 2) := by
    intro h
    rw [(oscKind_title _).mpr h] at hk
    cases hk
  have hb : Mediation.clipBegins (p.take (oscCap - 2)) = false := by
    unfold Stream.oscKind at hk
    rw [ite_eq_right hq] at hk
    cases hc : Mediation.clipBegins (p.take (oscCap - 2))
    · rfl
    · simp [hc] at hk
  have hqw : (Stream.oscVerdict (p.take (oscCap - 2))).written = false := by
    unfold Stream.oscKind at hk
    simp only [ite_eq_right hq, hb, Bool.false_eq_true, ↓reduceIte] at hk
    revert hk
    cases Stream.oscVerdict (p.take (oscCap - 2)) with
    | departs d => cases d <;> simp [Stream.Verdict.written]
    | _ => simp [Stream.Verdict.written]
  rcases Bool.eq_false_or_eq_true (Stream.oscVerdict p).written with hw | hw
  · cases hn : Stream.oscNumber p with
    | none => simp [Stream.oscVerdict, hn, Stream.Verdict.written] at hw
    | some n =>
      by_cases h52 : n = 52
      · subst h52
        have hs : Mediation.clipSets p = true := by
          cases hs : Mediation.clipSets p
          · simp [Stream.oscVerdict, hn, hs, Stream.Verdict.written] at hw
          · rfl
        rw [clipBegins_take (clipSets_begins hs)] at hb
        cases hb
      by_cases hl : (p.takeWhile (· != 0x3B)).length ≤ oscCap - 2
      · have hnq : Stream.oscNumber (p.take (oscCap - 2)) = some n := by
          rw [oscNumber_eq, ← List.take_takeWhile, List.take_of_length_le hl, ← oscNumber_eq, hn]
        have h0 : n ≠ 0 := fun h => hq (.inl (h ▸ hnq))
        have h2 : n ≠ 2 := fun h => hq (.inr (h ▸ hnq))
        have key :
          (Stream.itermVerdict ((p.drop 5).takeWhile fun b => b != 0x3D)).written = true →
            ((p.take (oscCap - 2)).drop 5).takeWhile (fun b => b != 0x3D) =
              (p.drop 5).takeWhile fun b => b != 0x3D := by
          intro hi
          rw [List.drop_take, ← List.take_takeWhile]
          apply List.take_of_length_le
          have := iterm_len hi
          simp only [oscCap]
          omega
        have := verdict_mono hn hnq h0 h2 h52 (contains_take _) key hw
        rw [hqw] at this
        cases this
      · have hcap : oscCap = 256 := rfl
        have hbig : 10000 ≤ n :=
          numOf_big
            (by
              rw [← oscNumber_eq]; exact hn)
            (by omega)
        rw [verdict_big hn (by omega)] at hw
        cases hw
  · exact hw

/-! ## What an OSC's end shows -/

/-- An OSC's verdict never rewrites it, so its end shows it as written or not at all. -/
theorem release_osc (p seq : Bytes) :
    release (Stream.oscVerdict p) seq = if (Stream.oscVerdict p).written then seq else [] := by
  cases h : Stream.oscVerdict p with
  | rewrites bs => exact (osc_rewrites h).elim
  | _ => rfl

/-- A clipboard's query holds a `?`… -/
theorem selectionAsked_mem : ∀ {rest : Bytes}, Stream.selectionAsked rest = true → 0x3F ∈ rest
  | [], h => by simp [Stream.selectionAsked] at h
  | b :: rest, h => by
    unfold Stream.selectionAsked at h
    split at h
    · simp only [beq_iff_eq] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (selectionAsked_mem h)

/-- …and so does a colour's… -/
theorem digitsAsked_mem : ∀ {rest : Bytes}, Stream.digitsAsked rest = true → 0x3F ∈ rest
  | [], h => by simp [Stream.digitsAsked] at h
  | b :: rest, h => by
    unfold Stream.digitsAsked at h
    split at h
    · simp only [beq_iff_eq] at h
      simp [h]
    · simp only [Bool.and_eq_true] at h
      exact List.mem_cons_of_mem _ (digitsAsked_mem h.2)

/-- …by its index. -/
theorem indexAsked_mem {rest : Bytes} (h : Stream.indexAsked rest = true) : 0x3F ∈ rest := by
  match rest, h with
  | b :: rest, h =>
    simp only [Stream.indexAsked, Bool.and_eq_true] at h
    exact List.mem_cons_of_mem _ (digitsAsked_mem h.2)

/-- A colour's or a clipboard's OSC holding a `?` is withheld. -/
theorem verdict_asked {p : Bytes} {n : Nat} (hn : Stream.oscNumber p = some n)
    (hr : n = 52 ∨ n = 4 ∨ n = 5 ∨ (10 ≤ n ∧ n ≤ 19)) (hm : 0x3F ∈ p) :
    (Stream.oscVerdict p).written = false := by
  have :
    n = 52 ∨
      n = 4 ∨
      n = 5 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Stream.oscVerdict, hn, hm, clipSets_asked hm, Stream.Verdict.written]

/-- A query the terminal owns is withheld by its verdict too. -/
theorem query_unwritten (p : Bytes) (h : (Stream.oscQuery p || Stream.oscAsks p) = true) :
    (Stream.oscVerdict p).written = false := by
  rcases Bool.or_eq_true_iff.mp h with hq | ha
  · unfold Stream.oscQuery at hq
    split at hq
    · exact verdict_asked rfl (.inl rfl) (by simp [selectionAsked_mem hq])
    · exact verdict_asked rfl (.inr (.inl rfl)) (by simp [indexAsked_mem hq])
    · exact verdict_asked rfl (.inr (.inr (.inl rfl))) (by simp [indexAsked_mem hq])
    · next
        d =>
        have :
          d = 0x30 ∨
            d = 0x31 ∨
            d = 0x32 ∨
            d = 0x33 ∨ d = 0x34 ∨ d = 0x35 ∨ d = 0x36 ∨ d = 0x37 ∨ d = 0x38 ∨ d = 0x39 := by
          u8
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · cases hq
  · cases hn : Stream.oscNumber p with
    | none => simp [Stream.oscAsks, hn] at ha
    | some n =>
      simp only [Stream.oscAsks, hn, Option.getD_some] at ha
      have : n = 60 ∨ n = 61 ∨ n = 62 := by simpa using ha
      rcases this with rfl | rfl | rfl <;> simp [Stream.oscVerdict, hn, Stream.Verdict.written]

/-- A title is no query the terminal owns. -/
theorem title_unasked {p : Bytes} (h : Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2) :
    (Stream.oscQuery p || Stream.oscAsks p) = false := by
  have ha : Stream.oscAsks p = false := by rcases h with h | h <;> simp [Stream.oscAsks, h]
  rw [ha, Bool.or_false]
  unfold Stream.oscQuery
  split
  · rcases h with h | h <;> simp [oscNumber_eq, numOf] at h
  · rcases h with h | h <;> simp [oscNumber_eq, numOf] at h
  · rcases h with h | h <;> simp [oscNumber_eq, numOf] at h
  · next d =>
      cases hd : (0x30 ≤ d && d ≤ 0x39)
      · rfl
      · exfalso
        have hne : (d != 0x3B) = true := by u8
        have ht : [0x31, d, 0x3B, 0x3F].takeWhile (· != 0x3B) = [0x31, d] := by simp [hne]
        rcases h with h | h <;> rw [oscNumber_eq, ht] at h <;> have := numOf_ten h (by simp) <;>
          omega
  · rfl

/-- The title clients are shown of a title's payload begins the payload. -/
theorem titleKept_prefix (p : Bytes) : Stream.titleKept p <+: p := by
  unfold Stream.titleKept
  split
  · next text he =>
      obtain ⟨cut, -, henc⟩ := Cut.titleText_some he
      obtain ⟨rest, hrest⟩ : Ref.titleCut text <+: text := by
        unfold Ref.titleCut
        rw [← Cut.glyphs_eq]
        exact Cut.glyphs_prefix _ _ _
      have h1 :
        (Ref.titleCut text).flatMap String.utf8EncodeChar <+: text.flatMap String.utf8EncodeChar :=
        ⟨rest.flatMap String.utf8EncodeChar, by rw [← List.flatMap_append, hrest]⟩
      have h2 : text.flatMap String.utf8EncodeChar <+: p.drop 2 := by
        rw [henc]
        exact List.take_prefix _ _
      have hcut := h1.trans h2
      have hall := (List.prefix_append_right_inj (p.take 2)).mpr hcut
      rwa [List.take_append_drop] at hall
  · exact List.prefix_refl p

/-- An OSC's end shows a title as the terminal keeps it and any other OSC as written, a clipboard's
set without its format effectors, each exactly when its verdict does, and otherwise nothing. -/
theorem oscEnd_visible (p t : Bytes) :
    (oscEnd p t).visible =
      if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
        if (Stream.oscVerdict (Stream.titleKept p)).written then
          [ESC, 0x5D] ++ Stream.titleKept p ++ t
        else []
      else
        if (Stream.oscVerdict p).written then [ESC, 0x5D] ++ Mediation.shownPayload p ++ t
        else [] := by
  unfold oscEnd
  split
  · next hq =>
      by_cases hn : Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2
      · rw [title_unasked hn] at hq
        cases hq
      · simp [hn, query_unwritten p hq]
  · dsimp only
    by_cases hn : Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2
    · rw [ite_eq_left hn, ite_eq_left hn, Cut.kept_eq, shown_title (titleKept_prefix p) hn]
      exact release_osc _ _
    · rw [ite_eq_right hn, ite_eq_right hn]
      exact release_osc _ _

/-! ## The scanner's steps within an OSC -/

/-- ESC is not BEL. -/
theorem esc_ne_bel : ESC ≠ BEL := by decide

/-- A byte neither CAN nor SUB steps a state that folds nothing, outside a control sequence and a
C1 byte, as `Scan.stepLow` does… -/
theorem advance_low {s : Scan} (u w : Vt) (hs : s.folds = false) (hc : ∀ inner, s ≠ .c1 inner)
    (hcsi : ∀ rev, s ≠ .csi rev) (hl : s ≠ .csiLong) {b : UInt8}
    (hb : (b == 0x18 || b == 0x1A) = false) : s.advance u w b = s.stepLow u w b := by
  rw [advance_of_ne u w b hcsi hc hl, step_plain u w hc hs hb]

/-- …and ST's final byte steps a string's state after its ESC as `Scan.stepLow` does. -/
theorem advance_st {s : Scan} (u w : Vt) (hs : s.folds = true) (hc : ∀ inner, s ≠ .c1 inner)
    (hcsi : ∀ rev, s ≠ .csi rev) (hl : s ≠ .csiLong) :
    s.advance u w STFinal = s.stepLow u w STFinal := by
  rw [advance_of_ne u w STFinal hcsi hc hl, step_folds u w hc hs (by decide) (by decide)]
  rfl

/-- Within `oscCap`, an OSC holds its next payload byte… -/
theorem osc_push (u w : Vt) {rev : Bytes} {b : UInt8} (hb : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A)
    (hr : rev.length < oscCap) :
    (Scan.osc rev false).advance u w b = { scan := .osc (b :: rev) (b == ESC) } := by
  obtain ⟨hbel, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hr]

/-- …and past it holds it whole, as what its first `oscCap` bytes are (`Stream.oscKind`)… -/
theorem osc_hold (u w : Vt) {rev : Bytes} {b : UInt8} {kind : Held}
    (hb : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (hr : ¬rev.length < oscCap)
    (hk : Stream.oscKind (rev.reverse.drop 2) = some kind) :
    (Scan.osc rev false).advance u w b =
      { scan := .oscHeld kind (b :: rev) (rev.length + 1) (b == ESC) } := by
  obtain ⟨hbel, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hr, hk]

/-- …or withholds it, where those bytes are withheld. -/
theorem osc_drop (u w : Vt) {rev : Bytes} {b : UInt8} (hb : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A)
    (hr : ¬rev.length < oscCap) (hk : Stream.oscKind (rev.reverse.drop 2) = none) :
    (Scan.osc rev false).advance u w b = { scan := .oscDrop (b == ESC) false } := by
  obtain ⟨hbel, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hr, hk]

/-- An OSC held whole holds its next byte, but for a title past the bytes the terminal keeps of
it… -/
theorem held_push (u w : Vt) {kind : Held} {rev : Bytes} {count : Nat} {b : UInt8}
    (hb : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (hc : count < holdCap)
    (ht : (kind == .title && decide (oscKept + 2 ≤ count)) = false) :
    (Scan.oscHeld kind rev count false).advance u w b =
      { scan := .oscHeld kind (b :: rev) (count + 1) (b == ESC) } := by
  obtain ⟨hbel, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hc, ht]

/-- …which holds no more of its payload… -/
theorem held_stay (u w : Vt) {rev : Bytes} {count : Nat} {b : UInt8}
    (hb : b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (hc : count < holdCap)
    (ht : oscKept + 2 ≤ count) :
    (Scan.oscHeld .title rev count false).advance u w b =
      { scan := .oscHeld .title rev count false } := by
  obtain ⟨hbel, hesc, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hesc, hc, ht]

/-- …and an ESC, which may begin ST, in every case. -/
theorem held_esc (u w : Vt) {kind : Held} {rev : Bytes} {count : Nat} (hc : count < holdCap) :
    (Scan.oscHeld kind rev count false).advance u w ESC =
      { scan := .oscHeld kind (ESC :: rev) (count + 1) true } := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  cases ht : (kind == .title && decide (oscKept + 2 ≤ count)) <;>
    simp [Scan.stepLow, hc, ht, esc_ne_bel]

/-- An OSC withheld whole holds none of its payload… -/
theorem drop_stay (u w : Vt) {b : UInt8} (hb : b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    (Scan.oscDrop false false).advance u w b = { scan := .oscDrop false false } := by
  obtain ⟨hbel, hesc, hcan, hsub⟩ := hb
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by simp [hcan, hsub])]
  simp [Scan.stepLow, hbel, hesc]

/-- …but the ESC that may begin ST… -/
theorem drop_esc (u w : Vt) :
    (Scan.oscDrop false false).advance u w ESC = { scan := .oscDrop true false } := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  simp [Scan.stepLow, esc_ne_bel]

/-- …and BEL ends it, showing clients nothing… -/
theorem drop_bel (u w : Vt) : (Scan.oscDrop false false).advance u w BEL = { scan := .ground } := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  simp [Scan.stepLow]

/-- …as ST does. -/
theorem drop_st (u w : Vt) :
    (Scan.oscDrop true false).advance u w STFinal = { scan := .ground } := by
  rw [advance_st u w rfl (by simp) (by simp) (by simp)]
  simp [Scan.stepLow]

/-- BEL ends an OSC within `oscCap` from what the scanner holds of it… -/
theorem osc_bel (u w : Vt) (rev : Bytes) :
    (Scan.osc rev false).advance u w BEL = oscEnd (rev.reverse.drop 2) [BEL] := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  simp [Scan.stepLow]

/-- …and one held whole… -/
theorem held_bel (u w : Vt) (kind : Held) (rev : Bytes) (count : Nat) :
    (Scan.oscHeld kind rev count false).advance u w BEL = oscEnd (rev.reverse.drop 2) [BEL] := by
  rw [advance_low u w rfl (by simp) (by simp) (by simp) (by decide)]
  simp [Scan.stepLow]

/-- …and so does ST after its ESC. -/
theorem osc_st (u w : Vt) (rev : Bytes) :
    (Scan.osc rev true).advance u w STFinal = oscEnd (heldPayload rev) [ESC, STFinal] := by
  rw [advance_st u w rfl (by simp) (by simp) (by simp)]
  simp [Scan.stepLow]

/-- …in both. -/
theorem held_st (u w : Vt) (kind : Held) (rev : Bytes) (count : Nat) :
    (Scan.oscHeld kind rev count true).advance u w STFinal =
      oscEnd (heldPayload rev) [ESC, STFinal] := by
  rw [advance_st u w rfl (by simp) (by simp) (by simp)]
  simp [Scan.stepLow]

/-! ## An OSC's payload -/

/-- The scanner's state once it has read, from ground, `ESC ]` and the plain payload bytes `q`
within `holdCap`: an OSC within `oscCap`, and past it one held whole, a title to its first
`oscKept` payload bytes, or one withheld, as what its first `oscCap` bytes are
(`Stream.oscKind`). -/
def oscAfter (q : Bytes) : Scan :=
  if q.length + 2 ≤ oscCap then .osc (q.reverse ++ [0x5D, ESC]) false
  else
    match Stream.oscKind (q.take (oscCap - 2)) with
    | some .title =>
      .oscHeld .title ((q.take oscKept).reverse ++ [0x5D, ESC]) (min q.length oscKept + 2) false
    | some kind => .oscHeld kind (q.reverse ++ [0x5D, ESC]) (q.length + 2) false
    | none => .oscDrop false false

/-- The state of a payload within `oscCap`… -/
theorem oscAfter_short {q : Bytes} (h : q.length + 2 ≤ oscCap) :
    oscAfter q = .osc (q.reverse ++ [0x5D, ESC]) false := by simp [oscAfter, h]

/-- …and past it, of a title… -/
theorem oscAfter_title {q : Bytes} (h : ¬q.length + 2 ≤ oscCap)
    (hk : Stream.oscKind (q.take (oscCap - 2)) = some .title) :
    oscAfter q =
      .oscHeld .title ((q.take oscKept).reverse ++ [0x5D, ESC]) (min q.length oscKept + 2)
        false := by
  simp [oscAfter, h, hk]

/-- …of any other OSC held whole… -/
theorem oscAfter_whole {q : Bytes} {kind : Held} (h : ¬q.length + 2 ≤ oscCap)
    (hk : Stream.oscKind (q.take (oscCap - 2)) = some kind) (ht : kind ≠ .title) :
    oscAfter q = .oscHeld kind (q.reverse ++ [0x5D, ESC]) (q.length + 2) false := by
  cases kind
  · exact absurd rfl ht
  · simp [oscAfter, h, hk]
  · simp [oscAfter, h, hk]

/-- …and of one withheld. -/
theorem oscAfter_none {q : Bytes} (h : ¬q.length + 2 ≤ oscCap)
    (hk : Stream.oscKind (q.take (oscCap - 2)) = none) : oscAfter q = .oscDrop false false := by
  simp [oscAfter, h, hk]

/-- A plain payload byte within `holdCap` moves the scanner on to the state of the payload with
it, and shows clients nothing. -/
theorem oscAfter_step (u w : Vt) {q : Bytes} {b : UInt8}
    (hb : b ≠ BEL ∧ b ≠ ESC ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (hfit : q.length + 3 ≤ holdCap) :
    (oscAfter q).advance u w b = { scan := oscAfter (q ++ [b]) } := by
  have hb' : b ≠ BEL ∧ b ≠ 0x18 ∧ b ≠ 0x1A := ⟨hb.1, hb.2.2⟩
  have hesc : (b == ESC) = false := beq_false_of_ne hb.2.1
  have hcap : oscCap = 256 := rfl
  have hhold : holdCap = 65535 := rfl
  have hkept : oscKept = 2048 := rfl
  have hl : (q ++ [b]).length = q.length + 1 := by simp
  have hrev : (q ++ [b]).reverse ++ [0x5D, ESC] = b :: (q.reverse ++ [0x5D, ESC]) := by simp
  by_cases h1 : q.length + 2 ≤ oscCap
  · rw [oscAfter_short h1]
    by_cases h2 : q.length + 3 ≤ oscCap
    · rw [oscAfter_short (by omega), hrev,
        osc_push u w hb'
          (by
            simp; omega),
        hesc]
    · have hq : q.length = oscCap - 2 := by omega
      have hdrop : (q.reverse ++ [0x5D, ESC]).reverse.drop 2 = q := by simp
      have htake : (q ++ [b]).take (oscCap - 2) = q := by rw [← hq, List.take_append_length]
      have hfull : ¬(q.reverse ++ [0x5D, ESC]).length < oscCap := by
        simp; omega
      cases hk : Stream.oscKind q with
      | none =>
        rw [osc_drop u w hb' hfull
            (by
              rw [hdrop]; exact hk),
          hesc,
          oscAfter_none (by omega)
            (by
              rw [htake]; exact hk)]
      | some
        kind =>
        rw [osc_hold u w hb' hfull
            (by
              rw [hdrop]; exact hk),
          hesc]
        cases kind with
        | title =>
          rw [oscAfter_title (by omega)
              (by
                rw [htake]; exact hk),
            List.take_of_length_le (by omega), hrev]
          simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
          congr 2
          omega
        | data =>
          rw [oscAfter_whole (by omega)
              (by
                rw [htake]; exact hk)
              (by simp), hrev]
          simp
        | control =>
          rw [oscAfter_whole (by omega)
              (by
                rw [htake]; exact hk)
              (by simp), hrev]
          simp
  · have htake : (q ++ [b]).take (oscCap - 2) = q.take (oscCap - 2) :=
      List.take_append_of_le_length (by omega)
    cases hk : Stream.oscKind (q.take (oscCap - 2)) with
    | none =>
      rw [oscAfter_none h1 hk,
        oscAfter_none (by omega)
          (by
            rw [htake]; exact hk)]
      exact drop_stay u w hb
    | some kind =>
      cases kind with
      | title =>
        rw [oscAfter_title h1 hk,
          oscAfter_title (by omega)
            (by
              rw [htake]; exact hk)]
        by_cases h3 : oscKept ≤ q.length
        · rw [held_stay u w hb (by omega) (by omega), List.take_append_of_le_length (by omega)]
          congr 3
          omega
        · rw [held_push u w hb' (by omega)
              (by
                simp; omega),
            hesc, List.take_of_length_le (by omega),
            List.take_of_length_le
              (by
                simp; omega),
            hrev]
          congr 2
          omega
      | data =>
        rw [oscAfter_whole h1 hk (by simp),
          oscAfter_whole (by omega)
            (by
              rw [htake]; exact hk)
            (by simp),
          held_push u w hb' (by omega) (by simp), hesc, hrev, hl]
      | control =>
        rw [oscAfter_whole h1 hk (by simp),
          oscAfter_whole (by omega)
            (by
              rw [htake]; exact hk)
            (by simp),
          held_push u w hb' (by omega) (by simp), hesc, hrev, hl]

/-- What clients are shown of a byte and the bytes after it… -/
theorem feed_cons_visible (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).visible =
      (s.advance v (v.step b) b).visible ++
        (feed (v.step b) (s.advance v (v.step b) b).scan bs).visible := rfl

/-- …and where they leave the scanner… -/
theorem feed_cons_scan (v : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed v s (b :: bs)).scan = (feed (v.step b) (s.advance v (v.step b) b).scan bs).scan := rfl

/-- …and of two runs of bytes… -/
theorem feed_append_visible (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).visible =
      (feed v s a).visible ++ (feed (feed v s a).vt (feed v s a).scan b).visible := by
  rw [feed_append]

/-- …and where they leave the scanner. -/
theorem feed_append_scan (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).scan = (feed (feed v s a).vt (feed v s a).scan b).scan := by
  rw [feed_append]

/-- A plain payload within `holdCap` moves the scanner on to the state of the payload with it, and
shows clients nothing. -/
theorem feed_oscAfter (v : Vt) (q rest : Bytes) (h : Plain rest)
    (hfit : q.length + rest.length + 2 ≤ holdCap) :
    (feed v (oscAfter q) rest).scan = oscAfter (q ++ rest) ∧
      (feed v (oscAfter q) rest).visible = [] := by
  induction rest generalizing v q with
  | nil => exact ⟨by simp [feed], rfl⟩
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have hstep :=
      oscAfter_step v (v.step b) (q := q) hb
        (by
          simp at hfit; omega)
    have hrest :=
      ih (v.step b) (q ++ [b]) (fun c hc => h c (List.mem_cons_of_mem b hc))
        (by
          simp at hfit ⊢; omega)
    rw [feed_cons_scan, feed_cons_visible, hstep]
    rw [show q ++ b :: bs = (q ++ [b]) ++ bs by simp]
    exact ⟨hrest.1, by simp [hrest.2]⟩

/-! ## An OSC's end -/

/-- What clients are shown of an OSC with the payload `p` ended by `t` (`osc_whole_of`): a title as
the terminal keeps it of its first `oscKept` payload bytes (`Stream.titleKept`), and any other
whole, a clipboard's set without its format effectors (`Mediation.shownPayload`), each as its
verdict has it. -/
def shownWhole (p t : Bytes) : Bytes :=
  if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
    if (Stream.oscVerdict (Stream.titleKept (p.take oscKept))).written then
      [ESC, 0x5D] ++ Stream.titleKept (p.take oscKept) ++ t
    else []
  else if (Stream.oscVerdict p).written then [ESC, 0x5D] ++ Mediation.shownPayload p ++ t else []

/-- An OSC within the bytes the terminal keeps of a title is shown as its end shows it… -/
theorem shownWhole_short {p : Bytes} (t : Bytes) (h : p.length ≤ oscKept) :
    shownWhole p t = (oscEnd p t).visible := by
  rw [oscEnd_visible]
  unfold shownWhole
  rw [List.take_of_length_le h]

/-- …a title past them as the end of their OSC shows it… -/
theorem shownWhole_title {p : Bytes} (t : Bytes)
    (hk : Stream.oscKind (p.take (oscCap - 2)) = some .title) :
    shownWhole p t = (oscEnd (p.take oscKept) t).visible := by
  have hle : oscCap - 2 ≤ oscKept := by decide
  have hn :=
    (kind_title (p.take oscKept)).mp
      (by
        rw [List.take_take, Nat.min_eq_left hle]; exact hk)
  rw [oscEnd_visible]
  unfold shownWhole
  rw [ite_eq_left ((kind_title p).mp hk), ite_eq_left hn]

/-- …any other OSC as its end shows it… -/
theorem shownWhole_other {p : Bytes} (t : Bytes)
    (hk : Stream.oscKind (p.take (oscCap - 2)) ≠ some .title) :
    shownWhole p t = (oscEnd p t).visible := by
  have hn := fun h => hk ((kind_title p).mpr h)
  rw [oscEnd_visible]
  unfold shownWhole
  rw [ite_eq_right hn, ite_eq_right hn]

/-- …and one whose first `oscCap` bytes are withheld not at all. -/
theorem shownWhole_none {p : Bytes} (t : Bytes) (hk : Stream.oscKind (p.take (oscCap - 2)) = none) :
    shownWhole p t = [] := by
  have hn : ¬(Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2) := fun h => by
    have := (kind_title p).mpr h
    rw [hk] at this
    cases this
  unfold shownWhole
  rw [ite_eq_right hn, kind_none p hk]
  rfl

/-- BEL ends an OSC as `osc_whole_of` states. -/
theorem oscAfter_bel (v : Vt) (p : Bytes) :
    (feed v (oscAfter p) [BEL]).visible = shownWhole p [BEL] := by
  have hcap : oscCap = 256 := rfl
  have hkept : oscKept = 2048 := rfl
  rw [feed_cons_visible, show (feed _ _ []).visible = [] from rfl, List.append_nil]
  by_cases h1 : p.length + 2 ≤ oscCap
  · rw [oscAfter_short h1, osc_bel, shownWhole_short _ (by omega)]
    simp
  · cases hk : Stream.oscKind (p.take (oscCap - 2)) with
    | none => rw [oscAfter_none h1 hk, drop_bel, shownWhole_none _ hk]
    | some kind =>
      cases kind with
      | title =>
        rw [oscAfter_title h1 hk, held_bel, shownWhole_title _ hk]
        simp
      | data =>
        rw [oscAfter_whole h1 hk (by simp), held_bel,
          shownWhole_other _
            (by
              rw [hk]; simp)]
        simp
      | control =>
        rw [oscAfter_whole h1 hk (by simp), held_bel,
          shownWhole_other _
            (by
              rw [hk]; simp)]
        simp

/-- ST ends an OSC as `osc_whole_of` states, and its ESC shows clients nothing. -/
theorem oscAfter_st (v : Vt) (p : Bytes) (h : Plain p) (hfit : p.length + 3 ≤ holdCap) :
    (feed v (oscAfter p) [ESC]).visible = [] ∧
      (feed v (oscAfter p) [ESC, STFinal]).visible = shownWhole p [ESC, STFinal] := by
  have hcap : oscCap = 256 := rfl
  have hhold : holdCap = 65535 := rfl
  have hkept : oscKept = 2048 := rfl
  have hv :
    ∀ s : Scan,
      (feed v s [ESC]).visible = (s.advance v (v.step ESC) ESC).visible ∧
        (feed v s [ESC, STFinal]).visible =
          (s.advance v (v.step ESC) ESC).visible ++
            ((s.advance v (v.step ESC) ESC).scan.advance (v.step ESC) ((v.step ESC).step STFinal)
                STFinal).visible :=
    fun s => ⟨by simp [feed], by simp [feed]⟩
  have hp := heldPayload_plain p h
  have hpk := heldPayload_plain (p.take oscKept) (fun b hb => h b (List.mem_of_mem_take hb))
  by_cases h1 : p.length + 2 ≤ oscCap
  · rw [oscAfter_short h1]
    by_cases h2 : p.length + 2 < oscCap
    · rw [(hv _).1, (hv _).2,
        osc_push _ _ (by decide)
          (by
            simp; omega)]
      refine ⟨rfl, ?_⟩
      rw [beq_self_eq_true, osc_st, hp.2, shownWhole_short _ (by omega)]
      simp
    · have hq : p.length = oscCap - 2 := by omega
      have hdrop : (p.reverse ++ [0x5D, ESC]).reverse.drop 2 = p := by simp
      have hfull : ¬(p.reverse ++ [0x5D, ESC]).length < oscCap := by
        simp; omega
      have htake : p.take (oscCap - 2) = p := List.take_of_length_le (by omega)
      cases hk : Stream.oscKind p with
      | none =>
        rw [(hv _).1, (hv _).2,
          osc_drop _ _ (by decide) hfull
            (by
              rw [hdrop]; exact hk)]
        refine ⟨rfl, ?_⟩
        rw [beq_self_eq_true, drop_st,
          shownWhole_none _
            (by
              rw [htake]; exact hk)]
        rfl
      | some
        kind =>
        rw [(hv _).1, (hv _).2,
          osc_hold _ _ (by decide) hfull
            (by
              rw [hdrop]; exact hk)]
        refine ⟨rfl, ?_⟩
        rw [beq_self_eq_true, held_st, hp.2, shownWhole_short _ (by omega)]
        simp
  · cases hk : Stream.oscKind (p.take (oscCap - 2)) with
    | none =>
      rw [oscAfter_none h1 hk, (hv _).1, (hv _).2, drop_esc]
      refine ⟨rfl, ?_⟩
      rw [drop_st, shownWhole_none _ hk]
      rfl
    | some kind =>
      cases kind with
      | title =>
        rw [oscAfter_title h1 hk, (hv _).1, (hv _).2, held_esc _ _ (by omega)]
        refine ⟨rfl, ?_⟩
        rw [held_st, hpk.2, shownWhole_title _ hk]
        simp
      | data =>
        rw [oscAfter_whole h1 hk (by simp), (hv _).1, (hv _).2, held_esc _ _ (by omega)]
        refine ⟨rfl, ?_⟩
        rw [held_st, hp.2,
          shownWhole_other _
            (by
              rw [hk]; simp)]
        simp
      | control =>
        rw [oscAfter_whole h1 hk (by simp), (hv _).1, (hv _).2, held_esc _ _ (by omega)]
        refine ⟨rfl, ?_⟩
        rw [held_st, hp.2,
          shownWhole_other _
            (by
              rw [hk]; simp)]
        simp

/-! ## An OSC held whole -/

/-- `ESC ]` from ground opens an OSC, and shows clients nothing. -/
theorem feed_open (v : Vt) :
    (feed v .ground [ESC, 0x5D]).scan = oscAfter [] ∧ (feed v .ground [ESC, 0x5D]).visible = [] :=
  ⟨rfl, rfl⟩

/-- **An OSC clients are shown is shown whole**: from ground, `ESC ]`, a plain payload `p` and BEL
or ST, within `holdCap` bytes and one more, show clients nothing before the end, and then the OSC
as its whole payload's verdict has it, a clipboard's set without its format effectors and a title
to the bytes the terminal keeps of it, its first `oscKept` payload bytes. -/
theorem osc_whole_of (v : Vt) (p t : Bytes) (plain : Plain p)
    (ends : t = [BEL] ∨ t = [ESC, STFinal]) (fits : p.length + t.length + 2 ≤ holdCap + 1) :
    (∀ k,
        k < p.length + t.length + 2 →
          (feed v .ground (([ESC, 0x5D] ++ p ++ t).take k)).visible = []) ∧
      (feed v .ground ([ESC, 0x5D] ++ p ++ t)).visible = shownWhole p t := by
  have hopen := feed_open v
  have ht : 1 ≤ t.length := by rcases ends with rfl | rfl <;> simp
  -- what the payload's first `j` bytes show and where they leave the scanner, after `ESC ]`
  have hpay :
    ∀ j,
      j ≤ p.length →
        (feed v .ground ([ESC, 0x5D] ++ p.take j)).visible = [] ∧
          (feed v .ground ([ESC, 0x5D] ++ p.take j)).scan = oscAfter (p.take j) := by
    intro j hj
    have hrest :=
      feed_oscAfter (feed v .ground [ESC, 0x5D]).vt [] (p.take j)
        (fun b hb => plain b (List.mem_of_mem_take hb))
        (by
          simp; omega)
    rw [feed_append_visible, feed_append_scan, hopen.1, hopen.2, hrest.2, hrest.1, List.nil_append]
    exact ⟨rfl, rfl⟩
  have hwhole := hpay p.length (Nat.le_refl _)
  rw [List.take_length] at hwhole
  constructor
  · intro k hk
    by_cases hk2 : k ≤ 2
    · rw [List.append_assoc, List.take_append_of_le_length (by simpa using hk2)]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by omega⟩
      rw [List.append_assoc, show 2 + j = [ESC, 0x5D].length + j from rfl,
        List.take_length_add_append]
      by_cases hj : j ≤ p.length
      · rw [List.take_append_of_le_length hj]
        exact (hpay j hj).1
      · obtain ⟨i, rfl⟩ : ∃ i, j = p.length + i := ⟨j - p.length, by omega⟩
        rw [List.take_length_add_append, ← List.append_assoc, feed_append_visible, hwhole.2,
          hwhole.1, List.nil_append]
        rcases ends with rfl | rfl
        · simp at hk
          omega
        · obtain rfl : i = 1 := by
            simp at hk; omega
          exact
            (oscAfter_st _ p plain
                (by
                  simp at fits; omega)).1
  · rw [feed_append_visible, hwhole.2, hwhole.1, List.nil_append]
    rcases ends with rfl | rfl
    · exact oscAfter_bel _ p
    · exact
        (oscAfter_st _ p plain
            (by
              simp at fits; omega)).2

end Terminal.Mediation.Whole
