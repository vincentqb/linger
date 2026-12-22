module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Controls
import all Terminal.CoreSpec.Keys
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Shows
import all Terminal.Proofs.Render.Tabs
import all Terminal.Proofs.Leave

/-! # A repaint and the handback keep a client's history

A client that moves its screen into its history at the erases in display a predicate takes
(`Vt.keeping`) is fed bytes as linger's terminal is when the predicate refuses each erase they
end (`keeping_eq_feed`). The bytes of a repaint leave the reading in text and end only the clean
slates' ED 1 and, for a session with history, one ED 3 (`Erases.silent_synced`), so such a client
is fed the repaint as linger's terminal is (`keeping_synced`): a repaint of a session with no
history keeps its history, from a history of its own or from an empty one (`synced_sb_keeps`),
and one of a session with history writes its ED 3 with the client's main screen shown
(`Erases.altErases_synced`), erases the client's history once and pushes each of the session's
history rows once (`synced_counts`). The handback ends no erase (`Erases.silent_leaveFrom`) and
keeps the client's history but for what the CAN before it moves (`leave_history_holds`).

The repaint is assembled from one lemma per construct over `Erases.Silent`, as `Fine` is in
`packages/terminal/Terminal/Proofs/Joined.lean`. -/

namespace Terminal.Render.Erases

open Terminal.Vt

/-! ## The reading over a stream -/

/-- Where the reading stands after `bytes`, from `s`. -/
def after : Erasing → Bytes → Erasing
  | s, [] => s
  | s, b :: bs => after (s.step b).1 bs

/-- The bytes between CSI and the final byte of each erase in display `bytes` end, read from
`s`. -/
def finds : Erasing → Bytes → List (List UInt8)
  | _, [] => []
  | s, b :: bs => (s.step b).2.toList ++ finds (s.step b).1 bs

theorem after_append : ∀ (s : Erasing) (a b : Bytes), after s (a ++ b) = after (after s a) b
  | _, [], _ => rfl
  | s, x :: a, b => after_append (s.step x).1 a b

theorem finds_append :
    ∀ (s : Erasing) (a b : Bytes), finds s (a ++ b) = finds s a ++ finds (after s a) b
  | _, [], _ => rfl
  | s, x :: a, b => by
    show
      (s.step x).2.toList ++ finds (s.step x).1 (a ++ b) =
        ((s.step x).2.toList ++ finds (s.step x).1 a) ++ finds (after (s.step x).1 a) b
    rw [finds_append (s.step x).1 a b, List.append_assoc]

/-- A client fed bytes whose erases its predicate refuses each is fed them as `feed` feeds
them, when `feed` feeds a byte at a time. -/
theorem keeping_eq_feed {V : Type} (keeps : Stream.Csi → Bool) (keep : V → V)
    (feed : V → List UInt8 → V) (hnil : ∀ v, feed v [] = v)
    (hcons : ∀ v b bs, feed v (b :: bs) = feed (feed v [b]) bs) :
    ∀ (s : Erasing) (v : V) (bytes : Bytes),
      (∀ ps ∈ finds s bytes, keeps (Stream.Csi.read ps) = false) →
        Erasing.keeping keeps keep feed s v bytes = feed v bytes
  | _, v, [], _ => (hnil v).symm
  | s, v, b :: bs, h => by
    have hnone : ((s.step b).2.any fun ps => keeps (Stream.Csi.read ps)) = false := by
      cases hs : (s.step b).2 with
      | none => rfl
      | some ps =>
        have := h ps (by simp [finds, hs])
        simpa using this
    have hrest : ∀ ps ∈ finds (s.step b).1 bs, keeps (Stream.Csi.read ps) = false := fun ps hps =>
      h ps (List.mem_append_right _ hps)
    show
      Erasing.keeping keeps keep feed (s.step b).1
          (feed (if ((s.step b).2.any fun ps => keeps (Stream.Csi.read ps)) then keep v else v) [b])
          bs =
        _
    rw [hnone, hcons v b bs]
    exact keeping_eq_feed keeps keep feed hnil hcons (s.step b).1 (feed v [b]) bs hrest

/-! ## Bytes that end only erases a predicate takes: `Silent` -/

/-- Bytes that leave the reading in text, from text, and end only erases in display whose bytes
between CSI and the final byte `ok` takes. Closed under `++`, so the repaint's stages assemble it
from one lemma per construct. -/
def Silent (ok : List UInt8 → Prop) (bytes : Bytes) : Prop :=
  after .text bytes = .text ∧ ∀ ps ∈ finds .text bytes, ok ps

theorem Silent.nil {ok : List UInt8 → Prop} : Silent ok [] := ⟨rfl, fun _ h => by simp [finds] at h⟩

theorem Silent.append {ok : List UInt8 → Prop} {a b : Bytes} (ha : Silent ok a) (hb : Silent ok b) :
    Silent ok (a ++ b) := by
  refine ⟨by rw [after_append, ha.1, hb.1], fun ps hps => ?_⟩
  rw [finds_append, ha.1, List.mem_append] at hps
  exact hps.elim (ha.2 ps) (hb.2 ps)

theorem Silent.streamPred {ok : List UInt8 → Prop} : StreamPred (Silent ok) :=
  ⟨Silent.nil, Silent.append⟩

/-- Bytes the reading takes from text to text, ending no erase. -/
theorem Silent.of_eval {ok : List UInt8 → Prop} {bytes : Bytes} (h1 : after .text bytes = .text)
    (h2 : finds .text bytes = []) : Silent ok bytes := ⟨h1, fun ps hps => by simp [h2] at hps⟩

/-- A client fed `Silent` bytes of erases its predicate refuses is fed them as linger's terminal
is. -/
theorem keeping_of_silent {keeps : Stream.Csi → Bool} {bytes : Bytes}
    (h : Silent (fun ps => keeps (Stream.Csi.read ps) = false) bytes) (keep : Vt → Vt) (w : Vt) :
    Vt.keeping keeps keep Vt.feed w bytes = w.feed bytes :=
  keeping_eq_feed keeps keep Vt.feed (fun _ => rfl) (fun _ _ _ => rfl) .text w bytes h.2

/-! ## One byte at a time -/

theorem toNat_eq {b c : UInt8} : b = c ↔ b.toNat = c.toNat := UInt8.toNat_inj.symm

/-- A byte but ESC and `C2`, in text, leaves the reading in text and ends no erase. -/
theorem step_text {b : UInt8} (h1 : b ≠ 0x1B) (h2 : b ≠ 0xC2) :
    Erasing.text.step b = (.text, none) := by
  show Erasing.text.plain b = _
  unfold Erasing.plain
  rw [ite_eq_right h1, ite_eq_right h2]
  split <;> rfl

/-- A parameter or intermediate byte inside a control sequence is collected. -/
theorem step_csi_param (rev : Bytes) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    (Erasing.csi rev).step b = (.csi (b :: rev), none) := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2
  have e1 : ¬(b = 0x18 ∨ b = 0x1A) := by
    simp only [toNat_eq, UInt8.reduceToNat]; omega
  have e2 : b ≠ 0x1B := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e3 : b ≠ 0xC2 := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e4 : ¬(b < 0x20 ∨ b = 0x7F ∨ 0x80 ≤ b) := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, toNat_eq, UInt8.reduceToNat]; omega
  have e5 : b < 0x40 := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega
  show (Erasing.csi rev).plain b = _
  unfold Erasing.plain
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  show (if b < 0x20 ∨ b = 0x7F ∨ 0x80 ≤ b then _ else _) = _
  rw [ite_eq_right e4, ite_eq_left e5]

/-- A final byte ends a control sequence, and the erase in display it ends when it is `J`. -/
theorem step_csi_final (rev : Bytes) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) :
    (Erasing.csi rev).step f = (.text, if f = 0x4A then some rev.reverse else none) := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2
  have e1 : ¬(f = 0x18 ∨ f = 0x1A) := by
    simp only [toNat_eq, UInt8.reduceToNat]; omega
  have e2 : f ≠ 0x1B := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e3 : f ≠ 0xC2 := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e4 : ¬(f < 0x20 ∨ f = 0x7F ∨ 0x80 ≤ f) := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, toNat_eq, UInt8.reduceToNat]; omega
  have e5 : ¬f < 0x40 := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega
  show (Erasing.csi rev).plain f = _
  unfold Erasing.plain
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  show (if f < 0x20 ∨ f = 0x7F ∨ 0x80 ≤ f then _ else _) = _
  rw [ite_eq_right e4, ite_eq_right e5]

/-- After an ESC, a final byte but `[` ends the sequence. -/
theorem step_esc_final {inter : Bool} {f : UInt8} (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E)
    (h3 : ¬(f = 0x5B ∧ inter = false)) : (Erasing.esc inter).step f = (.text, none) := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2
  have e1 : ¬(f = 0x18 ∨ f = 0x1A) := by
    simp only [toNat_eq, UInt8.reduceToNat]; omega
  have e2 : f ≠ 0x1B := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e3 : f ≠ 0xC2 := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e4 : ¬(f < 0x20 ∨ f = 0x7F ∨ 0x80 ≤ f) := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, toNat_eq, UInt8.reduceToNat]; omega
  have e5 : ¬f < 0x30 := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega
  show (Erasing.esc inter).plain f = _
  unfold Erasing.plain
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  show (if f < 0x20 ∨ f = 0x7F ∨ 0x80 ≤ f then _ else _) = _
  rw [ite_eq_right e4, ite_eq_right e5, ite_eq_right h3]

/-- After an ESC, an intermediate byte continues the sequence. -/
theorem step_esc_inter {inter : Bool} {i : UInt8} (h1 : 0x20 ≤ i) (h2 : i ≤ 0x2F) :
    (Erasing.esc inter).step i = (.esc true, none) := by
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2
  have e1 : ¬(i = 0x18 ∨ i = 0x1A) := by
    simp only [toNat_eq, UInt8.reduceToNat]; omega
  have e2 : i ≠ 0x1B := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e3 : i ≠ 0xC2 := by
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e4 : ¬(i < 0x20 ∨ i = 0x7F ∨ 0x80 ≤ i) := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, toNat_eq, UInt8.reduceToNat]; omega
  have e5 : i < 0x30 := by
    simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]; omega
  show (Erasing.esc inter).plain i = _
  unfold Erasing.plain
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  show (if i < 0x20 ∨ i = 0x7F ∨ 0x80 ≤ i then _ else _) = _
  rw [ite_eq_right e4, ite_eq_left e5]

/-- The second byte of a character from U+00A0 to U+00BF returns the reading to where it stood
before its `C2`. -/
theorem step_lead_tail (was : Erasing) {x : UInt8} (h1 : 0xA0 ≤ x) (h2 : x < 0xC0) :
    (Erasing.lead was).step x = (was, none) := by
  have e1 : x ≠ 0x9B := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1
    simp only [ne_eq, toNat_eq, UInt8.reduceToNat]; omega
  have e2 : ¬(0x80 ≤ x ∧ x < 0xA0) := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  show (if x = 0x9B then _ else _) = _
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left ⟨h1, h2⟩]

/-! ## The constructs a repaint writes -/

section

variable {ok : List UInt8 → Prop}

/-- A byte but ESC and `C2`. -/
theorem silent_byte {b : UInt8} (h1 : b ≠ 0x1B) (h2 : b ≠ 0xC2) : Silent ok [b] :=
  Silent.of_eval (by simp [after, step_text h1 h2]) (by simp [finds, step_text h1 h2])

/-- Bytes but ESC and `C2`. -/
theorem silent_bytes : ∀ {bs : Bytes}, (∀ b ∈ bs, b ≠ 0x1B ∧ b ≠ 0xC2) → Silent ok bs
  | [], _ => Silent.nil
  | b :: bs, h =>
    Silent.append (a := [b]) (silent_byte (h b (by simp)).1 (h b (by simp)).2)
      (silent_bytes fun x hx => h x (by simp [hx]))

/-- `C2` and a byte from `A0` to `BF`: a character from U+00A0 to U+00BF. -/
theorem silent_lead {x : UInt8} (h1 : 0xA0 ≤ x) (h2 : x < 0xC0) : Silent ok [0xC2, x] := by
  have hc : Erasing.text.step 0xC2 = (.lead .text, none) := by decide
  exact
    Silent.of_eval (by simp [after, hc, step_lead_tail .text h1 h2])
      (by simp [finds, hc, step_lead_tail .text h1 h2])

/-- The parameter bytes of a control sequence leave it collecting, and end no erase. -/
theorem csi_params :
    ∀ (rev ps : Bytes),
      (∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F) →
        after (.csi rev) ps = .csi (ps.reverse ++ rev) ∧ finds (.csi rev) ps = []
  | rev, [], _ => ⟨rfl, rfl⟩
  | rev, b :: ps, h => by
    have hs := step_csi_param rev (h b (by simp)).1 (h b (by simp)).2
    obtain ⟨h1, h2⟩ := csi_params (b :: rev) ps fun x hx => h x (by simp [hx])
    refine ⟨?_, ?_⟩
    · show after ((Erasing.csi rev).step b).1 ps = _
      rw [hs]
      exact h1.trans (by simp)
    · show ((Erasing.csi rev).step b).2.toList ++ finds ((Erasing.csi rev).step b).1 ps = []
      rw [hs]
      exact h2

/-- A parameter byte is a parameter or intermediate byte of a control sequence. -/
theorem paramBytes_range {ps : Bytes} (h : ParamBytes ps) : ∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F :=
  fun b hb => by
  have := h b hb
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at this ⊢
  simp only [UInt8.reduceToNat] at this ⊢
  omega

/-- A control sequence: `CSI`, parameter and intermediate bytes, a final byte, which ends an
erase that `ok` takes when it is `J`. -/
theorem silent_csi (ps : Bytes) (f : UInt8) (hps : ∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F) (hf1 : 0x40 ≤ f)
    (hf2 : f ≤ 0x7E) (hok : f = 0x4A → ok ps) : Silent ok (csiB ++ ps ++ [f]) := by
  have hb : after .text csiB = .csi [] := by decide
  have hbf : finds .text csiB = [] := by decide
  obtain ⟨h1, h2⟩ := csi_params [] ps hps
  have hs := step_csi_final (ps.reverse ++ []) hf1 hf2
  have ha : after .text (csiB ++ ps ++ [f]) = .text := by
    rw [after_append, after_append, hb, h1]
    show ((Erasing.csi (ps.reverse ++ [])).step f).1 = _
    rw [hs]
  have hf : finds .text (csiB ++ ps ++ [f]) = (if f = 0x4A then some ps else none).toList := by
    rw [finds_append, finds_append, after_append, hb, hbf, h1, h2]
    show
      [] ++ [] ++
          (((Erasing.csi (ps.reverse ++ [])).step f).2.toList ++
            finds ((Erasing.csi (ps.reverse ++ [])).step f).1 []) =
        _
    rw [hs]
    simp [finds]
  refine ⟨ha, fun x hx => ?_⟩
  rw [hf] at hx
  by_cases hj : f = 0x4A
  · rw [ite_eq_left hj] at hx
    simp only [Option.toList_some, List.mem_singleton] at hx
    subst hx
    exact hok hj
  · rw [ite_eq_right hj] at hx
    simp at hx

/-- A control sequence whose final byte is not `J`. -/
theorem silent_csi_ne (ps : Bytes) (f : UInt8) (hps : ∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F)
    (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) (hne : f ≠ 0x4A) : Silent ok (csiB ++ ps ++ [f]) :=
  silent_csi ps f hps hf1 hf2 fun h => absurd h hne

theorem silent_csiNum (n : Nat) (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) (hne : f ≠ 0x4A) :
    Silent ok (csiNum n f) := silent_csi_ne _ f (paramBytes_range (paramBytes_digits n)) hf1 hf2 hne

theorem silent_csiNum2 (a b : Nat) (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) (hne : f ≠ 0x4A) :
    Silent ok (csiNum2 a b f) := by
  have h :=
    silent_csi_ne (ok := ok) (digits a ++ [0x3B] ++ digits b) f
      (paramBytes_range (paramBytes_digits2 a b)) hf1 hf2 hne
  unfold csiNum2
  simpa only [List.append_assoc] using h

theorem silent_csiPriv (n : Nat) (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) (hne : f ≠ 0x4A) :
    Silent ok (csiPriv n f) := by
  have h :=
    silent_csi_ne (ok := ok) ([0x3F] ++ digits n) f
      (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · rw [List.mem_singleton.mp hb]; decide
        · exact paramBytes_range (paramBytes_digits n) b hb)
      hf1 hf2 hne
  unfold csiPriv
  simpa only [List.append_assoc] using h

theorem silent_modeSet (n : Nat) (on : Bool) : Silent ok (modeSet n on) := by
  unfold modeSet
  cases on
  · exact silent_csiPriv n _ (by decide) (by decide) (by decide)
  · exact silent_csiPriv n _ (by decide) (by decide) (by decide)

theorem silent_csiPlain (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) (hne : f ≠ 0x4A) :
    Silent ok (csiPlain f) := by
  have h := silent_csi_ne (ok := ok) [] f (by simp) hf1 hf2 hne
  unfold csiPlain
  simpa only [List.append_nil] using h

theorem silent_cup (a b : Nat) : Silent ok (csiNum2 a b 0x48) :=
  silent_csiNum2 a b _ (by decide) (by decide) (by decide)

/-- The clean slate, `CUP 9999;9999`, `ED 1` and `CUP`: its one erase, ED 1, is one `ok` takes
when it takes `1`. -/
theorem silent_cleanAnsi (h : ok [0x31]) : Silent ok cleanAnsi := by
  have hed : Silent ok (csiNum 1 0x4A) :=
    silent_csi _ _ (paramBytes_range (paramBytes_digits 1)) (by decide) (by decide) fun _ => by
      rw [show digits 1 = [0x31] by decide +kernel]
      exact h
  unfold cleanAnsi
  exact
    ((silent_cup 9999 9999).append hed).append
      (silent_csiPlain 0x48 (by decide) (by decide) (by decide))

theorem silent_shapeAnsi (n : Nat) : Silent ok (shapeAnsi n) := by
  have h :=
    silent_csi_ne (ok := ok) (digits n ++ [0x20]) 0x71
      (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact paramBytes_range (paramBytes_digits n) b hb
        · rw [List.mem_singleton.mp hb]; decide)
      (by decide) (by decide) (by decide)
  unfold shapeAnsi
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem silent_sgrOf (codes : List Nat) : Silent ok (sgrOf codes) :=
  silent_csi_ne _ _ (paramBytes_range (paramBytes_joinSemi codes)) (by decide) (by decide)
    (by decide)

theorem silent_penSgr (p : Pen) : Silent ok (penSgr p) := by
  have color : ∀ c isFg, Silent ok (sgrColorSeq c isFg) := by
    intro c isFg
    unfold sgrColorSeq
    split
    · exact Silent.nil
    · exact silent_sgrOf _
  exact Silent.streamPred.append3 (silent_sgrOf _) (color _ _) (color _ _)

/-- `ESC` and a final byte but `[`. -/
theorem silent_escSeq (f : UInt8) (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E) (hne : f ≠ 0x5B) :
    Silent ok (escSeq f) := by
  have he : Erasing.text.step 0x1B = (.esc false, none) := by decide
  have hf := step_esc_final (inter := false) h1 h2 fun h => hne h.1
  exact
    Silent.of_eval (by simp [escSeq, escB, after, he, hf]) (by simp [escSeq, escB, finds, he, hf])

/-- `ESC`, one intermediate byte and a final byte: a designation. -/
theorem silent_escCharset (i x : UInt8) (hi1 : 0x20 ≤ i) (hi2 : i ≤ 0x2F) (hx1 : 0x30 ≤ x)
    (hx2 : x ≤ 0x7E) : Silent ok (escCharset i x) := by
  have he : Erasing.text.step 0x1B = (.esc false, none) := by decide
  have hi := step_esc_inter (inter := false) hi1 hi2
  have hx := step_esc_final (inter := true) hx1 hx2 fun h => Bool.noConfusion h.2
  exact
    Silent.of_eval (by simp [escCharset, escB, after, he, hi, hx])
      (by simp [escCharset, escB, finds, he, hi, hx])

theorem silent_charsets (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hx : x = 0x30 ∨ x = 0x42) :
    Silent ok (escCharset i x) := by
  rcases hi with rfl | rfl <;> rcases hx with rfl | rfl <;>
    exact silent_escCharset _ _ (by decide) (by decide) (by decide) (by decide)

/-- A control byte but ESC. -/
theorem silent_ctl (b : UInt8) (h1 : b < 0x20) (h2 : b ≠ 0x1B) : Silent ok [b] :=
  silent_byte h2 fun e => by
    subst e; exact absurd h1 (by decide)

theorem silent_crlf : Silent ok [0x0D, 0x0A] :=
  Silent.append (a := [0x0D]) (silent_ctl 0x0D (by decide) (by decide))
    (silent_ctl 0x0A (by decide) (by decide))

/-- A printable character's UTF-8 leaves the reading in text: a lead `C2` is followed by a byte
from `A0` to `BF`, since a printable character is no C1 control. -/
theorem silent_utf8 {c : Char} (hp : Printable c) : Silent ok (utf8 c) := by
  obtain ⟨h0, h7, h1⟩ := hp
  have hle := char_le c
  have byte :
    ∀ m : Nat, m < 256 → m ≠ 0x1B → m ≠ 0xC2 → UInt8.ofNat m ≠ 0x1B ∧ UInt8.ofNat m ≠ 0xC2 := by
    intro m hm1 hm2 hm3
    have htn : (UInt8.ofNat m).toNat = m := by simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hm1]
    refine ⟨fun e => hm2 ?_, fun e => hm3 ?_⟩
    · have := congrArg UInt8.toNat e
      simp only [htn, UInt8.reduceToNat] at this
      exact this
    · have := congrArg UInt8.toNat e
      simp only [htn, UInt8.reduceToNat] at this
      exact this
  have bytes :
    ∀ ms : List Nat,
      (∀ m ∈ ms, m < 256 ∧ m ≠ 0x1B ∧ m ≠ 0xC2) → Silent ok (ms.map UInt8.ofNat) := by
    intro ms h
    refine silent_bytes fun b hb => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
    exact byte m (h m hm).1 (h m hm).2.1 (h m hm).2.2
  unfold utf8
  dsimp only
  rw [show min c.toNat 0x10FFFF = c.toNat by omega]
  split
  · exact
      bytes [c.toNat] fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  · split
    · by_cases hc2 : c.toNat / 64 = 2
      · have hlead : UInt8.ofNat (0xC0 + c.toNat / 64) = 0xC2 := by
          rw [hc2]; rfl
        have hx : (UInt8.ofNat (0x80 + c.toNat % 64)).toNat = 0x80 + c.toNat % 64 := by
          simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show 0x80 + c.toNat % 64 < 256 by omega)]
        rw [hlead]
        refine silent_lead ?_ ?_
        · simp only [UInt8.le_iff_toNat_le, hx, UInt8.reduceToNat]; omega
        · simp only [UInt8.lt_iff_toNat_lt, hx, UInt8.reduceToNat]; omega
      · exact
          bytes [0xC0 + c.toNat / 64, 0x80 + c.toNat % 64] fun m hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    · split
      · exact
          bytes [0xE0 + c.toNat / 4096, 0x80 + c.toNat / 64 % 64, 0x80 + c.toNat % 64] fun m hm =>
            by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      · exact
          bytes
            [0xF0 + c.toNat / 262144, 0x80 + c.toNat / 4096 % 64, 0x80 + c.toNat / 64 % 64,
              0x80 + c.toNat % 64]
            fun m hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega

theorem silent_utf8s (cs : List Char) : Silent ok (utf8s cs) :=
  Silent.streamPred.flatMap fun c => silent_utf8 (safeChar_printable c)

theorem silent_cellText (c : Cell) : Silent ok (cellText c) :=
  Silent.append (silent_utf8 (safeChar_printable _)) (silent_utf8s _)

/-- A title, as OSC 2 ended by BEL: its text is read as text, and holds no ESC. -/
theorem silent_title (cs : List Char) :
    Silent ok (escB ++ [0x5D, 0x32, 0x3B] ++ utf8s cs ++ [0x07]) :=
  Silent.streamPred.append3 (Silent.of_eval (by decide) (by decide)) (silent_utf8s cs)
    (silent_ctl 0x07 (by decide) (by decide))

/-- The end of a hyperlink, `OSC 8 ; ;` and ST. -/
theorem silent_unlink : Silent ok Write.unlink.bytes :=
  Silent.of_eval (by decide +kernel) (by decide +kernel)

/-- The pop of kitty's keyboard flags, `CSI < 99 u`. -/
theorem silent_pop : Silent ok Keys.pop.bytes := by
  rw [show Keys.pop.bytes = csiB ++ [0x3C, 0x39, 0x39] ++ [0x75] by decide +kernel]
  exact silent_csi_ne _ _ (by decide) (by decide) (by decide) (by decide)

/-- The reset of xterm's modifyOtherKeys, `CSI > 4 m`. -/
theorem silent_reset : Silent ok Keys.reset.bytes := by
  rw [show Keys.reset.bytes = csiB ++ [0x3E, 0x34] ++ [0x6D] by decide +kernel]
  exact silent_csi_ne _ _ (by decide) (by decide) (by decide) (by decide)

/-- What a repaint writes first: ST, the margins off, the main screen, the end of a hyperlink and
keyboard quiet. -/
theorem silent_lead_writes : Silent ok (lead.flatMap Write.bytes) := by
  rw [lead_eq]
  exact
    Silent.append
      (Silent.append
        (Silent.append
          (Silent.append
            (Silent.append (silent_escSeq 0x5C (by decide) (by decide) (by decide))
              (silent_modeSet 69 false))
            (silent_modeSet 1049 false))
          silent_unlink)
        silent_reset)
      silent_pop

/-! ## The repaint -/

theorem silent_rowAnsi (row : Row) (p : Pen) : Silent ok (rowAnsi row p).1 :=
  Silent.streamPred.rowAnsi silent_penSgr (fun _ => silent_utf8 (safeChar_printable _)) silent_utf8s
    row p

/-- CHA, the cursor's move to a column. -/
theorem silent_cha (n : Nat) : Silent ok (csiNum n 0x47) :=
  silent_csiNum n 0x47 (by decide) (by decide) (by decide)

/-- The cells a row holds back, each written at its column in its pen. -/
theorem silent_heldAnsi (row : Row) (p : Pen) : Silent ok (heldAnsi row p).1 :=
  Silent.streamPred.heldAnsi silent_cha silent_penSgr silent_cellText row p

/-- A row's paint: the row with the cells it holds back blank, then those cells. -/
theorem silent_rowPaint (row : Row) (p : Pen) : Silent ok (rowPaint row p).1 :=
  Silent.streamPred.rowPaint silent_penSgr (fun _ => silent_utf8 (safeChar_printable _))
    silent_utf8s silent_cha row p

theorem silent_gridAnsi (grid : Array Row) : Silent ok (gridAnsi grid) :=
  Silent.streamPred.gridAnsi (silent_csiNum 0 0x6D (by decide) (by decide) (by decide))
    (by simpa [csiPlain] using silent_csiPlain (ok := ok) 0x48 (by decide) (by decide) (by decide))
    silent_crlf silent_rowPaint grid

theorem silent_historyPaint (ls : List (Row × End)) :
    Silent ok (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint ls {})) :=
  Silent.streamPred.historyPaint (silent_csiNum 0 0x6D (by decide) (by decide) (by decide))
    (by simpa [csiPlain] using silent_csiPlain (ok := ok) 0x48 (by decide) (by decide) (by decide))
    silent_crlf silent_rowPaint ls

/-- ED 3, the erase in display of the history, which `ok` takes when it takes `3`. -/
theorem silent_ed3 (h : ok [0x33]) : Silent ok (csiNum 3 0x4A) :=
  silent_csi _ _ (paramBytes_range (paramBytes_digits 3)) (by decide) (by decide) fun _ => by
    rw [show digits 3 = [0x33] by decide +kernel]
    exact h

/-- The CRLFs that scroll a history's last rows off the screen. -/
theorem silent_crlfs (n : Nat) : Silent ok (List.replicate n crlfB).flatten := by
  induction n with
  | zero => exact Silent.nil
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact Silent.append silent_crlf ih

/-- The history's replay: the modes it sets, after, for a session with history, ED 3, which `ok`
takes when it takes `3`, the history's rows and the CRLFs that scroll them off the screen. -/
theorem silent_scrollbackAnsi (v : Vt) (h3 : (sbRows v).isEmpty = true ∨ ok [0x33]) :
    Silent ok (scrollbackAnsi v) := by
  unfold scrollbackAnsi
  refine
    Silent.streamPred.append4 ?_ (silent_csiNum 4 0x6C (by decide) (by decide) (by decide))
      (silent_modeSet 6 false) (silent_modeSet 7 true)
  by_cases hne : (sbRows v).isEmpty = true
  · rw [ite_eq_left hne]
    exact Silent.nil
  · rw [ite_eq_right hne]
    exact
      ((silent_ed3 (h3.resolve_left hne)).append (silent_historyPaint _)).append (silent_crlfs _)

theorem silent_prologueAnsi (v : Vt) : Silent ok (prologueAnsi v) := by
  unfold prologueAnsi
  exact
    Silent.append
      (Silent.append
        (Silent.append
          (Silent.append
            (Silent.append
              (Silent.append
                (Silent.append silent_lead_writes
                  (silent_csiNum 4 0x6C (by decide) (by decide) (by decide)))
                (silent_modeSet _ _))
              (silent_modeSet _ _))
            (silent_csiNum2 _ _ 0x72 (by decide) (by decide) (by decide)))
          (silent_charsets _ _ (.inl rfl) (.inr rfl)))
        (silent_charsets _ _ (.inr rfl) (.inr rfl)))
      (silent_ctl 0x0F (by decide) (by decide))

theorem silent_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) :
    Silent ok (pendingAnsi cols grid cur row pen) :=
  Silent.streamPred.pendingAnsi silent_cup silent_penSgr silent_cellText (silent_modeSet 7) cols
    grid cur row pen

theorem silent_parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) :
    Silent ok (parkAnsi cols grid s) :=
  Silent.streamPred.parkAnsi (silent_modeSet 6 true) silent_penSgr silent_cup silent_pendingAnsi
    cols grid s

theorem silent_charsetsAround (s : Saved) {save : Bytes} (h : Silent ok save) :
    Silent ok (charsetsAround s save) :=
  Silent.streamPred.charsetsAround silent_charsets (silent_ctl 0x0E (by decide) (by decide))
    (silent_ctl 0x0F (by decide) (by decide)) s h

theorem silent_originOffAnsi (s : Saved) : Silent ok (originOffAnsi s) :=
  Silent.streamPred.originOffAnsi (silent_modeSet 6 false) s

/-- A slot's park and save, with the cells its row holds back erased before them and written
after them. -/
theorem silent_slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) {save : Bytes}
    (h : Silent ok (charsetsAround s save)) : Silent ok (slotAnsi cols grid s save) :=
  Silent.streamPred.slotAnsi silent_parkAnsi silent_originOffAnsi silent_cup
    (silent_csiNum 2 0x58 (by decide) (by decide) (by decide)) silent_heldAnsi cols grid s h

/-- The kept alternate screen's stage: its one erase is its clean slate's ED 1. -/
theorem silent_keptAnsi (v : Vt) (h : ok [0x31]) : Silent ok (keptAnsi v) :=
  Silent.streamPred.keptAnsi
    (fun _ hf => by
      rcases hf with rfl | rfl <;> exact silent_csiPriv 47 _ (by decide) (by decide) (by decide))
    (silent_csiNum 0 0x6D (by decide) (by decide) (by decide)) (silent_cleanAnsi h) silent_gridAnsi
    (fun _ _ s =>
      silent_slotAnsi _ _ _
        (silent_charsetsAround s (silent_escSeq 0x37 (by decide) (by decide) (by decide))))
    v

theorem silent_screensAnsi (v : Vt) (h3 : (sbRows v).isEmpty = true ∨ ok [0x33]) (h : ok [0x31]) :
    Silent ok (screensAnsi v) := by
  unfold screensAnsi
  refine Silent.append (silent_scrollbackAnsi v h3) ?_
  split
  · exact Silent.append (silent_keptAnsi v h) (silent_gridAnsi _)
  · exact
      Silent.append
        (Silent.append
          (Silent.append (Silent.append (silent_gridAnsi _) (silent_parkAnsi _ _ _))
            (silent_charsetsAround _
              (Silent.append (silent_csiPriv 1049 0x68 (by decide) (by decide) (by decide))
                silent_pop)))
          (silent_originOffAnsi _))
        (silent_gridAnsi _)

theorem silent_savedAnsi (v : Vt) : Silent ok (savedAnsi v) :=
  silent_slotAnsi _ _ _
    (silent_charsetsAround _ (silent_escSeq 0x37 (by decide) (by decide) (by decide)))

theorem silent_regionAnsi (v : Vt) : Silent ok (regionAnsi v) :=
  Silent.streamPred.regionAnsi (fun a b => silent_csiNum2 a b _ (by decide) (by decide) (by decide))
    v

theorem silent_tabsAnsi (v : Vt) : Silent ok (tabsAnsi v) :=
  Silent.streamPred.tabsAnsi (silent_csiNum 3 0x67 (by decide) (by decide) (by decide))
    (fun n => silent_csiNum n 0x47 (by decide) (by decide) (by decide))
    (silent_escSeq 0x48 (by decide) (by decide) (by decide)) v

theorem silent_titleAnsi (v : Vt) : Silent ok (titleAnsi v) := silent_title _

theorem silent_modesAnsi (v : Vt) : Silent ok (modesAnsi v) :=
  Silent.streamPred.modesAnsi v (fun _ _ _ => silent_modeSet _ _) (fun _ => silent_modeSet _ _)
    (silent_modeSet _ _) (silent_escSeq 0x3D (by decide) (by decide) (by decide))
    (silent_escSeq 0x3E (by decide) (by decide) (by decide))
    (fun on =>
      silent_csiNum 4 _ (by cases on <;> decide) (by cases on <;> decide) (by cases on <;> decide))
    (silent_shapeAnsi _)

theorem silent_charsetAnsi (v : Vt) : Silent ok (charsetAnsi v) :=
  Silent.streamPred.charsetAnsi silent_charsets (silent_ctl 0x0E (by decide) (by decide)) v

theorem silent_cursorAnsi (v : Vt) : Silent ok (cursorAnsi v) :=
  Silent.streamPred.cursorAnsi silent_cup v

theorem silent_pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) :
    Silent ok (pendingColAnsi cols grid cur pen) :=
  Silent.streamPred.pendingColAnsi silent_cha silent_penSgr silent_cellText (silent_modeSet 7) cols
    grid cur pen

/-- A cursor outside the scroll region, brought back from its slot, erases nothing. -/
theorem silent_outsideAnsi (v : Vt) : Silent ok (outsideAnsi v) :=
  Silent.streamPred.outsideAnsi (silent_escSeq 0x38 (by decide) (by decide) (by decide))
    (fun _ hf => by
      rcases hf with rfl | rfl <;> exact silent_csiPriv 47 _ (by decide) (by decide) (by decide))
    (fun n => silent_csiNum n 0x41 (by decide) (by decide) (by decide))
    (fun n => silent_csiNum n 0x42 (by decide) (by decide) (by decide)) silent_cha
    (silent_modeSet 7)
    (fun _ hf => by
      rcases hf with rfl | rfl <;> exact silent_csiNum 4 _ (by decide) (by decide) (by decide))
    silent_charsets (silent_ctl 0x0E (by decide) (by decide))
    (silent_ctl 0x0F (by decide) (by decide)) silent_penSgr silent_pendingColAnsi v

theorem silent_cursorPendingAnsi (v : Vt) : Silent ok (cursorPendingAnsi v) := by
  unfold cursorPendingAnsi
  split
  · refine
      Silent.append
        (Silent.append
          (Silent.append
            (Silent.append
              (Silent.append
                (Silent.append
                  (Silent.append
                    (Silent.append
                      (Silent.append (silent_modeSet _ _)
                        (silent_csiNum 4 0x6C (by decide) (by decide) (by decide)))
                      (silent_charsets _ _ (.inl rfl) (.inr rfl)))
                    (silent_charsets _ _ (.inr rfl) (.inr rfl)))
                  (silent_ctl 0x0F (by decide) (by decide)))
                (silent_pendingAnsi _ _ _ _ _))
              (silent_modeSet _ _))
            ?_)
          (silent_charsetAnsi v))
        (silent_penSgr _)
    split
    · exact silent_csiNum 4 _ (by decide) (by decide) (by decide)
    · exact silent_csiNum 4 _ (by decide) (by decide) (by decide)
  · exact silent_outsideAnsi v

/-- A repaint: its erases are the clean slates' ED 1 and, for a session with history, ED 3. -/
theorem silent_restore (v : Vt) (h3 : (sbRows v).isEmpty = true ∨ ok [0x33]) (h : ok [0x31]) :
    Silent ok (restore v) := by
  unfold restore restoreBody
  refine Silent.append (Silent.append ?_ (silent_cursorAnsi v)) (silent_cursorPendingAnsi v)
  refine Silent.append ?_ (silent_penSgr _)
  refine Silent.append ?_ (silent_charsetAnsi v)
  refine Silent.append ?_ (silent_modesAnsi v)
  refine Silent.append ?_ (silent_titleAnsi v)
  refine Silent.append ?_ (silent_tabsAnsi v)
  refine Silent.append ?_ (silent_regionAnsi v)
  refine Silent.append ?_ (silent_savedAnsi v)
  refine Silent.append ?_ (silent_screensAnsi v h3 h)
  exact
    Silent.append
      (Silent.append (silent_prologueAnsi v)
        (silent_csiNum 0 0x6D (by decide) (by decide) (by decide)))
      (silent_cleanAnsi h)

theorem silent_synced (v : Vt) (h3 : (sbRows v).isEmpty = true ∨ ok [0x33]) (h : ok [0x31]) :
    Silent ok (synced v) := by
  unfold synced
  refine Silent.append (Silent.append ?_ (silent_restore v h3 h)) ?_
  · exact
      silent_csi_ne [0x3F, 0x32, 0x30, 0x32, 0x36] 0x68 (by decide) (by decide) (by decide)
        (by decide)
  · exact
      silent_csi_ne [0x3F, 0x32, 0x30, 0x32, 0x36] 0x6C (by decide) (by decide) (by decide)
        (by decide)

/-! ## The handback -/

theorem silent_leaveHead : Silent ok leaveHead :=
  Silent.of_eval (by decide +kernel) (by decide +kernel)

theorem silent_leaveTail : Silent ok leaveTail :=
  Silent.of_eval (by decide +kernel) (by decide +kernel)

/-- The handback ends no erase in display and leaves the reading in text. -/
theorem silent_leaveAnsi (width : Nat) : Silent ok (leaveAnsi width) := by
  rw [leave_parts, tabStops_bytes]
  refine Silent.append (Silent.append silent_leaveHead ?_) silent_leaveTail
  exact
    Silent.append
      (Silent.streamPred.ite (fun _ => Silent.nil) fun _ =>
        Silent.append (silent_csiNum 3 0x67 (by decide) (by decide) (by decide))
          (Silent.streamPred.flatMap fun i =>
            Silent.append (silent_csiNum (i + 1) 0x47 (by decide) (by decide) (by decide))
              (silent_escSeq 0x48 (by decide) (by decide) (by decide))))
      (silent_csiPriv 5 0x57 (by decide) (by decide) (by decide))

/-- What a client writes to hand the terminal back ends no erase in display. -/
theorem silent_leaveFrom (b : Bool) (width : Nat) : Silent ok (leaveFrom b width) := by
  unfold leaveFrom
  refine Silent.append ?_ (silent_leaveAnsi width)
  cases b
  · exact silent_ctl 0x18 (by decide) (by decide)
  · exact Silent.nil

end

/-! ## Where a repaint erases the client's history -/

theorem keeping_append {V : Type} (keeps : Stream.Csi → Bool) (keep : V → V)
    (feed : V → List UInt8 → V) :
    ∀ (s : Erasing) (v : V) (a b : Bytes),
      Erasing.keeping keeps keep feed s v (a ++ b) =
        Erasing.keeping keeps keep feed (after s a) (Erasing.keeping keeps keep feed s v a) b
  | _, _, [], _ => rfl
  | s, _, x :: a, b => keeping_append keeps keep feed (s.step x).1 _ a b

/-- The mark `Vt.altErases` raises, over linger's terminal. -/
abbrev mark (p : Vt × Bool) : Vt × Bool := (p.1, p.2 || (stick p.1).alt)

/-- The feed `Vt.altErases` carries its mark through, over linger's terminal. -/
abbrev pfeed (p : Vt × Bool) (bs : Bytes) : Vt × Bool := (p.1.feed bs, p.2)

theorem marks_fst :
    ∀ (s : Erasing) (p : Vt × Bool) (bytes : Bytes),
      (Erasing.keeping erasesHistory mark pfeed s p bytes).1 = p.1.feed bytes
  | _, _, [] => rfl
  | s, p, b :: bs => by
    show
      (Erasing.keeping erasesHistory mark pfeed (s.step b).1
            (pfeed
              (if ((s.step b).2.any fun ps => erasesHistory (Stream.Csi.read ps)) then mark p
              else p)
              [b])
            bs).1 =
        _
    rw [marks_fst]
    split <;> rfl

theorem marks_silent {bytes : Bytes}
    (h : Silent (fun ps => erasesHistory (Stream.Csi.read ps) = false) bytes) (p : Vt × Bool) :
    Erasing.keeping erasesHistory mark pfeed .text p bytes = (p.1.feed bytes, p.2) :=
  keeping_eq_feed erasesHistory mark pfeed (fun _ => rfl) (fun _ _ _ => rfl) .text p bytes h.2

/-- Bytes from text to text that erase a client's history, read from `u`, only on its main
screen. -/
def MainErases (u : Vt) (bytes : Bytes) : Prop :=
  after .text bytes = .text ∧
    (Erasing.keeping erasesHistory mark pfeed .text (u, false) bytes).2 = false

theorem MainErases.of_silent {bytes : Bytes}
    (h : Silent (fun ps => erasesHistory (Stream.Csi.read ps) = false) bytes) (u : Vt) :
    MainErases u bytes := ⟨h.1, by rw [marks_silent h]⟩

theorem MainErases.append {u : Vt} {a b : Bytes} (ha : MainErases u a)
    (hb : MainErases (u.feed a) b) : MainErases u (a ++ b) := by
  refine ⟨by rw [after_append, ha.1, hb.1], ?_⟩
  rw [keeping_append, ha.1]
  have hp : Erasing.keeping erasesHistory mark pfeed .text (u, false) a = (u.feed a, false) :=
    Prod.ext (marks_fst .text (u, false) a) ha.2
  rw [hp]
  exact hb.2

theorem MainErases.ed3 {u : Vt} (h : (stick (u.feed [0x1B, 0x5B, 0x33])).alt = false) :
    MainErases u (csiNum 3 0x4A) := by
  refine ⟨by decide +kernel, ?_⟩
  rw [show csiNum 3 0x4A = [0x1B, 0x5B, 0x33, 0x4A] by decide +kernel]
  show (u.feed [0x1B, 0x5B, 0x33], false || (stick (u.feed [0x1B, 0x5B, 0x33])).alt).2 = false
  rw [h]
  rfl

/-- Where a client of the session's size stands at its history's ED 3, after the clean slate: on
its main screen, whichever it was on before the repaint. -/
theorem main_at_ed3 (v u : Vt) (hu : LiveReachableVt u) (hc : u.cols = v.cols)
    (hr : u.rows = v.rows) :
    (stick ((u.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)).feed [0x1B, 0x5B, 0x33])).alt =
      false := by
  have hpre :
    prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi =
      0x1B :: (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi).tail :=
    rfl
  have hab :
    u.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) =
      (u.abortUtf8 0x1B).feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) := by
    rw [hpre, feed_cons, feed_cons]
    rcases u8Ground_of_liveReachable hu with h0 | hg
    · rw [abortUtf8_idle 0x1B h0]
    · rw [step_esc_eq hg]
  have he :=
    paint_entry v (u.abortUtf8 0x1B) (Good.abortUtf8 0x1B (good_of_liveReachable hu))
      (renderable_abortUtf8 (renderable_of_liveReachable hu) 0x1B)
      ((congrArg Prod.fst (dims_abortUtf8 u 0x1B)).trans hc)
      ((congrArg Prod.snd (dims_abortUtf8 u 0x1B)).trans hr)
      (ua_abortUtf8_esc (u8Ok_of_liveReachable hu)) (un_abortUtf8_esc u)
  have hg := he.2.2.2.2.1
  have hun := he.2.2.2.2.2.1
  have hst := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hab]
  generalize (u.abortUtf8 0x1B).feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) =
    y at hg hun hst
  rw [show y.feed [0x1B, 0x5B, 0x33] = (y.feed [0x1B, 0x5B]).feed [0x33] from rfl,
    keeps_csi_open hg hun]
  obtain ⟨s', hs', -, -⟩ :=
    csi_param_run_marks [0x33] (v := { y with pstate := .csi {} }) rfl hun
      (fun b hb => by
        rw [List.mem_singleton.mp hb]; decide)
  rw [hs']
  show (stick y).alt = false
  rw [hst]

/-- **A repaint of a session with history erases a client's history only on its main screen**:
its one ED 3 follows the clean slate, which the prologue's `?1049l` leaves on the main screen. -/
theorem mainErases_synced (v w : Vt) (hw : LiveReachableVt w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hne : (sbRows v).isEmpty = false) : MainErases w (synced v) := by
  have refuse1 : erasesHistory (Stream.Csi.read [0x31]) = false := by decide
  obtain ⟨hc, hr, hlive⟩ := syncBegin_keeps w
  have halt := main_at_ed3 v (w.feed syncBegin) (hlive hw) (hc.trans hcols) (hr.trans hrows)
  unfold synced
  refine
    MainErases.append (MainErases.append (MainErases.of_silent ?_ w) ?_) (MainErases.of_silent ?_ _)
  · exact
      silent_csi_ne [0x3F, 0x32, 0x30, 0x32, 0x36] 0x68 (by decide) (by decide) (by decide)
        (by decide)
  rotate_left
  · exact
      silent_csi_ne [0x3F, 0x32, 0x30, 0x32, 0x36] 0x6C (by decide) (by decide) (by decide)
        (by decide)
  generalize w.feed syncBegin = u at halt
  unfold restore restoreBody
  refine
    MainErases.append (MainErases.append ?_ (.of_silent (silent_cursorAnsi v) _))
      (.of_silent (silent_cursorPendingAnsi v) _)
  refine MainErases.append ?_ (.of_silent (silent_penSgr _) _)
  refine MainErases.append ?_ (.of_silent (silent_charsetAnsi v) _)
  refine MainErases.append ?_ (.of_silent (silent_modesAnsi v) _)
  refine MainErases.append ?_ (.of_silent (silent_titleAnsi v) _)
  refine MainErases.append ?_ (.of_silent (silent_tabsAnsi v) _)
  refine MainErases.append ?_ (.of_silent (silent_regionAnsi v) _)
  refine MainErases.append ?_ (.of_silent (silent_savedAnsi v) _)
  refine
    MainErases.append
      (.of_silent
        ((Silent.append (silent_prologueAnsi v)
              (silent_csiNum 0 0x6D (by decide) (by decide) (by decide))).append
          (silent_cleanAnsi refuse1))
        _)
      ?_
  unfold screensAnsi
  refine MainErases.append ?_ (.of_silent ?_ _)
  · unfold scrollbackAnsi
    rw [ite_eq_right (by simp [hne])]
    refine
      MainErases.append
        (MainErases.append
          (MainErases.append ?_
            (.of_silent (silent_csiNum 4 0x6C (by decide) (by decide) (by decide)) _))
          (.of_silent (silent_modeSet 6 false) _))
        (.of_silent (silent_modeSet 7 true) _)
    exact
      MainErases.append
        (MainErases.append (MainErases.ed3 halt) (.of_silent (silent_historyPaint _) _))
        (.of_silent (silent_crlfs _) _)
  · split
    · exact Silent.append (silent_keptAnsi v refuse1) (silent_gridAnsi _)
    · exact
        Silent.append
          (Silent.append
            (Silent.append (Silent.append (silent_gridAnsi _) (silent_parkAnsi _ _ _))
              (silent_charsetsAround _
                (Silent.append (silent_csiPriv 1049 0x68 (by decide) (by decide) (by decide))
                  silent_pop)))
            (silent_originOffAnsi _))
          (silent_gridAnsi _)

theorem altErases_synced (v w : Vt) (hw : LiveReachableVt w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (hne : (sbRows v).isEmpty = false) :
    Vt.altErases (fun u => (stick u).alt) Vt.feed w (synced v) = false :=
  (mainErases_synced v w hw hcols hrows hne).2

end Erases

/-! ## The client's history -/

open Terminal.Vt

/-- **A client fed a repaint is fed it as linger's terminal is**, when it moves nothing into its
history at ED 1, the clean slates' erase in display, nor, for a session with history, at ED 3,
the repaint's only other one. -/
theorem keeping_synced (v w : Vt) (keeps : Stream.Csi → Bool) (keep : Vt → Vt)
    (above : keeps (Stream.Csi.read [0x31]) = false)
    (h3 : (sbRows v).isEmpty = true ∨ keeps (Stream.Csi.read [0x33]) = false) :
    Vt.keeping keeps keep Vt.feed w (synced v) = w.feed (synced v) :=
  Erases.keeping_of_silent (Erases.silent_synced v h3 above) keep w

/-- The opening bracket of a synchronized update keeps the history, between sequences. -/
theorem fixes_sb_syncBegin : Fixes (fun v : Vt => v.sb) syncBegin := by
  rw [show syncBegin = modeSet 2026 true by decide +kernel]
  exact fixes_sb_modeSet 2026 true

/-- **A repaint of a session with no history keeps the history of a receiver a session holds**,
of its size and fed it between sequences and characters: its rows, where they are. -/
theorem synced_sb_keeps (v w : Vt) (hw : LiveReachableVt w) (hv : LiveReachableVt v)
    (hb : w.atBoundary = true) (hcols : w.cols = v.cols) (hrows : w.rows = v.rows)
    (hne : (sbRows v).isEmpty = true) : (w.feed (synced v)).sb.Like w.sb := by
  obtain ⟨hc, hr, hlive⟩ := syncBegin_keeps w
  obtain ⟨hg, hu⟩ := (atBoundary_iff w).mp hb
  obtain ⟨hg', hu', hsb⟩ := fixes_sb_syncBegin w hg hu
  have hw' := hlive hw
  have h :=
    restore_sb_keeps_of_empty v (w.feed syncBegin) (good_of_liveReachable hw')
      (renderable_of_liveReachable hw') (good_of_liveReachable hv) (renderable_of_liveReachable hv)
      (hc.trans hcols) (hr.trans hrows) (u8Ok_of_liveReachable hw' hu') hu' hg' hne
  rw [feed_synced]
  generalize (w.feed syncBegin).feed (restore v) = U at h ⊢
  exact h.trans (.of_eq hsb)

/-- The opening bracket of a synchronized update counts nothing, between sequences. -/
theorem fixes_counts_syncBegin : Fixes counts syncBegin := by
  rw [show syncBegin = modeSet 2026 true by decide +kernel]
  exact fixes_counts_modeSet 2026 true

/-- **A repaint of a session with history erases a live receiver's history once and pushes each of
the session's history rows once**, when the receiver is of the session's size and reads the repaint
from between sequences and characters. -/
theorem synced_counts (v w : Vt) (hw : LiveReachableVt w) (hv : LiveReachableVt v)
    (hb : w.atBoundary = true) (hcols : w.cols = v.cols) (hrows : w.rows = v.rows)
    (hne : (sbRows v).isEmpty = false) :
    (w.feed (synced v)).erases = w.erases + 1 ∧
      (w.feed (synced v)).pushes = w.pushes + (sbRows v).size := by
  obtain ⟨hc, hr, hlive⟩ := syncBegin_keeps w
  obtain ⟨hg, hu⟩ := (atBoundary_iff w).mp hb
  obtain ⟨hg', hu', hcnt⟩ := fixes_counts_syncBegin w hg hu
  have hw' := hlive hw
  obtain ⟨h1, -, h3⟩ :=
    counts_eq
      (restore_counts_any v (w.feed syncBegin) (good_of_liveReachable hw')
        (renderable_of_liveReachable hw') (good_of_liveReachable hv)
        (renderable_of_liveReachable hv) (hc.trans hcols) (hr.trans hrows)
        (u8Ok_of_liveReachable hw' hu') hu' hg' hne)
  obtain ⟨c1, -, c3⟩ := counts_eq hcnt
  rw [feed_synced]
  generalize (w.feed syncBegin).feed (restore v) = U at h1 h3 ⊢
  exact ⟨h3.trans (congrArg (· + 1) c3), h1.trans (congrArg (· + (sbRows v).size) c1)⟩

/-! ## The handback keeps the client's history -/

/-- DECSTBM with no parameters leaves the ring alone. -/
theorem fixes_sb_stbm : Fixes (fun v : Vt => v.sb) (csiPlain 0x72) := by
  rw [show csiPlain 0x72 = csiB ++ [] ++ [0x72] from by simp [csiPlain]]
  exact
    fixes_csi_seq_plain psBlind_sb [] 0x72 ParamBytes.nil (by decide) (by decide)
      (fun w t _ => sb_csiDispatch_stbm w t)

/-- The empty title leaves the ring alone: its ESC ends no character, as nothing is half-decoded. -/
theorem fixes_sb_defaultTitleAnsi : Fixes (fun v : Vt => v.sb) defaultTitleAnsi := by
  intro v hg hu
  rw [defaultTitleAnsi_feed hg]
  refine ⟨rfl, un_abortUtf8_esc v, ?_⟩
  show (v.abortUtf8 0x1B).sb = v.sb
  unfold Vt.abortUtf8
  rw [ite_eq_right (by simp [hu])]

theorem fixes_sb_leaveHead : Fixes (fun v : Vt => v.sb) leaveHead := by
  unfold leaveHead
  exact
    ((((((((((fixes_sb_escSeq 0x5C (by decide)).append (fixes_sb_modeSet 69 false)).append
                                      (fixes_sb_modeSet 1049 true)).append
                                  (fixes_decst8c psBlind_sb)).append
                              (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75)
                                (by decide) (by decide) [99] (by decide) (by decide))).append
                          (fixes_sb_modeSet 1049 false)).append
                      (fixes_unlink psBlind_sb)).append
                  (fixes_colourReset psBlind_sb (.inl rfl))).append
              (fixes_colourReset psBlind_sb (.inr (.inl rfl)))).append
          (fixes_colourReset psBlind_sb (.inr (.inr (.inl rfl))))).append
      (fixes_colourReset psBlind_sb (.inr (.inr (.inr rfl))))

theorem fixes_sb_tabStops (width : Nat) :
    Fixes (fun v : Vt => v.sb) ((tabStops width).flatMap Write.bytes) := by
  rw [tabStops_bytes]
  exact
    ((Fixes.streamPred _).ite (fun _ => Fixes.nil _) fun _ =>
          (fixes_csiNum psBlind_sb 3 0x67 (by decide) (by decide) sb_csiDispatch_tbc).append
            ((Fixes.streamPred _).flatMap fun i =>
              (fixes_csiNum psBlind_sb (i + 1) 0x47 (by decide) (by decide)
                    sb_csiDispatch_cha).append
                (fixes_sb_escSeq 0x48 (by decide)))).append
      (fixes_decst8c psBlind_sb)

theorem fixes_sb_leaveTail : Fixes (fun v : Vt => v.sb) leaveTail := by
  unfold leaveTail
  refine Fixes.append ?_ fixes_sb_defaultTitleAnsi
  refine Fixes.append ?_ (fixes_csiNum psBlind_sb 0 0x6D (by decide) (by decide) sb_csiDispatch_sgr)
  refine
    Fixes.append ?_ (fixes_csiNum2 psBlind_sb 999 1 0x48 (by decide) (by decide) sb_csiDispatch_cup)
  refine Fixes.append ?_ fixes_sb_shiftIn
  refine Fixes.append ?_ (fixes_sb_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
  refine Fixes.append ?_ (fixes_sb_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
  refine Fixes.append ?_ fixes_sb_stbm
  refine Fixes.append ?_ (fixes_sb_modeSet 2026 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 7 true)
  refine Fixes.append ?_ (fixes_sb_modeSet 6 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 5 false)
  refine
    Fixes.append ?_
      (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75) (by decide) (by decide)
        [99] (by decide) (by decide))
  refine
    Fixes.append ?_
      (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3E) (final := 0x6D) (by decide) (by decide)
        [4] (by decide) (by decide))
  refine Fixes.append ?_ (fixes_sb_escSeq 0x3E (by decide))
  refine Fixes.append ?_ (fixes_sb_modeSet 1 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1004 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1016 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1015 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1006 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1005 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1003 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1002 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1001 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 1000 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 9 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 2004 false)
  refine Fixes.append ?_ (fixes_sb_modeSet 25 true)
  refine Fixes.append ?_ (fixes_shape7 fun _ _ _ => rfl)
  refine Fixes.append ?_ (fixes_shapeAnsi (fun _ _ _ => rfl) 0)
  exact (fixes_sb_irm false).append (fixes_sb_modeSet 12 false)

/-- **The handback leaves the ring alone**, from between sequences and characters: none of its
writes is an erase in display, a reset or a line feed of any kind, and its visit to the alternate
screen and its scroll region move no row. -/
theorem fixes_sb_leaveAnsi (width : Nat) : Fixes (fun v : Vt => v.sb) (leaveAnsi width) := by
  rw [leave_parts]
  exact (fixes_sb_leaveHead.append (fixes_sb_tabStops width)).append fixes_sb_leaveTail

/-- **The handback keeps the client's history**, on a client that moves its screen into its
history at the erases in display `keeps` takes: it ends none (`Erases.silent_leaveFrom`), so such a
client is fed it as linger's terminal is, whose history it keeps between sequences and characters
(`fixes_sb_leaveAnsi`), and, after the CAN that ends a sequence or a string the client was inside
(`can_grounds`), keeps as CAN left it, which moves a row into it only when CAN ends a character cut
short with U+FFFD, which wraps there. Rows tmux 3.8 moves into its history at the handback's
`?1049l` belong to the resize it put off while the alternate screen showed (`screen_alternate_off`,
screen.c), not to the handback. -/
theorem leave_history_holds (w : Vt) (keeps : Stream.Csi → Bool) (keep : Vt → Vt) (width : Nat) :
    (w.atBoundary = true →
        (Vt.keeping keeps keep Vt.feed w (leaveFrom w.atBoundary width)).scrollback =
          w.scrollback) ∧
      (w.atBoundary = false →
        (Vt.keeping keeps keep Vt.feed w (leaveFrom w.atBoundary width)).scrollback =
          (w.feed [0x18]).scrollback) := by
  rw [Erases.keeping_of_silent (Erases.silent_leaveFrom w.atBoundary width) keep w]
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨hg, hu⟩ := (atBoundary_iff w).mp hb
    rw [hb, scrollback_eq, scrollback_eq]
    exact congrArg Ring.toList (fixes_sb_leaveAnsi width w hg hu).2.2
  · obtain ⟨hg, hu, -⟩ := can_grounds w
    rw [hb, scrollback_eq, scrollback_eq]
    exact congrArg Ring.toList (fixes_sb_leaveAnsi width (w.step 0x18) hg hu).2.2

end Terminal.Render
