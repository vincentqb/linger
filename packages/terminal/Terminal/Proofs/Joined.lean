module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Controls
import all Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Replay
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Held
import all Terminal.Proofs.Decode
import all Terminal.Proofs.Replay

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # A repaint joins every mark to its glyph

`Render.MarksJoined` reads output as a terminal does, for whether a combining mark joins the
character before it. This module shows that a row's paint (`marksJoined_rowAnsi`) and a whole
repaint (`marksJoined_synced`) meet it, and gives the means to show that a stream does not: bytes
that begin with whole UTF-8 text the reading refuses (`not_marksJoined_of_prefix`), and the
first steps of a stream (`Replay.firstChunks`).

The repaint is assembled from one lemma per construct over `Fine`: bytes that leave the reading
in text, whatever follows them, and decode as a whole of their own. A cell's text is its base
glyph, which takes a column (`baseGlyph` writes U+FFFD for a base of no width), then its marks,
so the marks follow a character they join; everything else the repaint writes is a control
sequence, an escape sequence, a control or a title, after which the reading is back in text. -/

namespace Terminal.Render.Joined

open Terminal.Vt Terminal.Vt.Held Terminal.Vt.Decode

/-! ## Reading over an append -/

theorem run_cons (r : Reading) (c : Char) (cs : List Char) :
    r.run (c :: cs) = (r.read c).bind fun r => r.run cs := rfl

theorem run_append :
    ∀ (r : Reading) (a b : List Char), r.run (a ++ b) = (r.run a).bind fun r' => r'.run b
  | r, [], b => by simp [Reading.run]
  | r, c :: a, b => by
    rw [List.cons_append, run_cons, run_cons]
    cases r.read c with
    | none => rfl
    | some r' => exact run_append r' a b

theorem run_step {r r' : Reading} {c : Char} (h : r.read c = some r') (cs : List Char) :
    r.run (c :: cs) = r'.run cs := by
  rw [run_cons, h]; rfl

/-! ## The reference decoder over linger's bytes -/

theorem decode_nil : Ref.decode [] = [] := rfl

theorem decode_ascii {b : UInt8} (hb : b < 0x80) (ys : List UInt8) :
    Ref.decode (b :: ys) = Char.ofNat b.toNat :: Ref.decode ys := by
  show Ref.Decoding.idle.decode (b :: ys) = _
  conv =>
    lhs; unfold Ref.Decoding.decode
  simp [Ref.Decoding.idle, Ref.Decoding.lead, hb]
  rfl

theorem decode_last {d : Ref.Decoding} (h1 : d.need = 1) {x : UInt8} (hlo : d.lo ≤ x)
    (hhi : x ≤ d.hi) (ys : List UInt8) :
    d.decode (x :: ys) = Char.ofNat (d.acc * 64 + (x.toNat - 0x80)) :: Ref.decode ys := by
  conv =>
    lhs; unfold Ref.Decoding.decode
  rw [ite_eq_left ⟨by omega, hlo, hhi⟩, ite_eq_left h1]
  rfl

theorem char_ofNat_self (c : Char) : Char.ofNat c.toNat = c := Char.ofNat_toNat c

/-- A character's UTF-8, as linger writes it, decodes to the character. -/
theorem decode_utf8 (c : Char) (ys : List UInt8) :
    Ref.decode (utf8 c ++ ys) = c :: Ref.decode ys := by
  have hle := char_le c
  have hsur := char_not_surrogate c
  have hm : min c.toNat 0x10FFFF = c.toNat := by omega
  unfold utf8
  dsimp only
  rw [hm]
  by_cases h1 : c.toNat < 0x80
  · rw [ite_eq_left h1, List.cons_append, List.nil_append,
      decode_ascii
        (by
          rw [UInt8.lt_iff_toNat_lt, u8_ofNat_toNat _ (by omega)]; simpa using h1),
      u8_ofNat_toNat _ (by omega), char_ofNat_self]
  rw [ite_eq_right h1]
  by_cases h2 : c.toNat < 0x800
  · rw [ite_eq_left h2, List.cons_append, List.cons_append, List.nil_append,
      decode_lead (lead2 ⟨by omega, by omega⟩)]
    have h8 : (UInt8.ofNat (0x80 + c.toNat % 64)).toNat = 0x80 + c.toNat % 64 :=
      u8_ofNat_toNat _ (by omega)
    rw [decode_last rfl
        (by
          rw [UInt8.le_iff_toNat_le, h8]; simp)
        (by
          rw [UInt8.le_iff_toNat_le, h8]; simp; omega)]
    dsimp only
    rw [h8, show c.toNat / 64 * 64 + (0x80 + c.toNat % 64 - 0x80) = c.toNat from by omega,
      char_ofNat_self]
  rw [ite_eq_right h2]
  by_cases h3 : c.toNat < 0x10000
  · rw [ite_eq_left h3, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      decode_lead (lead3 (m := c.toNat / 4096) (by omega))]
    have h8 : (UInt8.ofNat (0x80 + c.toNat / 64 % 64)).toNat = 0x80 + c.toNat / 64 % 64 :=
      u8_ofNat_toNat _ (by omega)
    have h8' : (UInt8.ofNat (0x80 + c.toNat % 64)).toNat = 0x80 + c.toNat % 64 :=
      u8_ofNat_toNat _ (by omega)
    have hlo :
      (if c.toNat / 4096 = 0 then (0xA0 : UInt8) else 0x80) ≤
        UInt8.ofNat (0x80 + c.toNat / 64 % 64) := by
      rw [UInt8.le_iff_toNat_le, h8]
      split <;> simp
      omega
    have hhi :
      UInt8.ofNat (0x80 + c.toNat / 64 % 64) ≤
        (if c.toNat / 4096 = 0xD then (0x9F : UInt8) else 0xBF) := by
      rw [UInt8.le_iff_toNat_le, h8]
      split <;> simp <;> omega
    have hlo' : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat % 64) := by
      rw [UInt8.le_iff_toNat_le, h8']; simp
    have hhi' : UInt8.ofNat (0x80 + c.toNat % 64) ≤ (0xBF : UInt8) := by
      rw [UInt8.le_iff_toNat_le, h8']; simp; omega
    rw [decode_cont (by simp) hlo hhi]
    rw [decode_last rfl hlo' hhi']
    dsimp only
    rw [h8, h8',
      show
        (c.toNat / 4096 * 64 + (0x80 + c.toNat / 64 % 64 - 0x80)) * 64 +
            (0x80 + c.toNat % 64 - 0x80) =
          c.toNat
        from by omega,
      char_ofNat_self]
  rw [ite_eq_right h3]
  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    decode_lead (lead4 (m := c.toNat / 262144) (by omega))]
  have h8 : (UInt8.ofNat (0x80 + c.toNat / 4096 % 64)).toNat = 0x80 + c.toNat / 4096 % 64 :=
    u8_ofNat_toNat _ (by omega)
  have h8' : (UInt8.ofNat (0x80 + c.toNat / 64 % 64)).toNat = 0x80 + c.toNat / 64 % 64 :=
    u8_ofNat_toNat _ (by omega)
  have h8'' : (UInt8.ofNat (0x80 + c.toNat % 64)).toNat = 0x80 + c.toNat % 64 :=
    u8_ofNat_toNat _ (by omega)
  have hlo :
    (if c.toNat / 262144 = 0 then (0x90 : UInt8) else 0x80) ≤
      UInt8.ofNat (0x80 + c.toNat / 4096 % 64) := by
    rw [UInt8.le_iff_toNat_le, h8]
    split <;> simp
    omega
  have hhi :
    UInt8.ofNat (0x80 + c.toNat / 4096 % 64) ≤
      (if c.toNat / 262144 = 4 then (0x8F : UInt8) else 0xBF) := by
    rw [UInt8.le_iff_toNat_le, h8]
    split <;> simp <;> omega
  have hlo' : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat / 64 % 64) := by
    rw [UInt8.le_iff_toNat_le, h8']; simp
  have hhi' : UInt8.ofNat (0x80 + c.toNat / 64 % 64) ≤ (0xBF : UInt8) := by
    rw [UInt8.le_iff_toNat_le, h8']; simp; omega
  have hlo'' : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat % 64) := by
    rw [UInt8.le_iff_toNat_le, h8'']; simp
  have hhi'' : UInt8.ofNat (0x80 + c.toNat % 64) ≤ (0xBF : UInt8) := by
    rw [UInt8.le_iff_toNat_le, h8'']; simp; omega
  rw [decode_cont (by simp) hlo hhi]
  rw [decode_cont (by simp) hlo' hhi']
  rw [decode_last rfl hlo'' hhi'']
  dsimp only
  rw [h8, h8', h8'',
    show
      ((c.toNat / 262144 * 64 + (0x80 + c.toNat / 4096 % 64 - 0x80)) * 64 +
              (0x80 + c.toNat / 64 % 64 - 0x80)) *
            64 +
          (0x80 + c.toNat % 64 - 0x80) =
        c.toNat
      from by omega,
    char_ofNat_self]

/-- ASCII bytes decode one character each. -/
theorem decode_ascii_append :
    ∀ (as : List UInt8),
      (∀ b ∈ as, b < 0x80) →
        ∀ ys, Ref.decode (as ++ ys) = as.map (fun b => Char.ofNat b.toNat) ++ Ref.decode ys
  | [], _, ys => rfl
  | b :: as, h, ys => by
    rw [List.cons_append, decode_ascii (h b (by simp)),
      decode_ascii_append as (fun x hx => h x (by simp [hx])) ys]
    rfl

theorem decode_utf8s :
    ∀ (cs : List Char) (ys : List UInt8),
      Ref.decode (utf8s cs ++ ys) = cs.map safeChar ++ Ref.decode ys
  | [], ys => rfl
  | c :: cs, ys => by
    rw [utf8s_cons, List.append_assoc, decode_utf8, decode_utf8s cs ys]
    rfl

/-! ## The scanner on the bytes linger writes -/

theorem toNat_byte (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat :=
  toNat_ofNat_valid
    (by
      have := b.toNat_lt; omega)

theorem read_text_esc (j : Bool) :
    (Reading.text j).read (Char.ofNat (0x1B : UInt8).toNat) = some .esc := by cases j <;> rfl

theorem read_esc_csi : Reading.esc.read (Char.ofNat (0x5B : UInt8).toNat) = some .csi := rfl

theorem read_csi_param {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    Reading.csi.read (Char.ofNat b.toNat) = some .csi := by
  rw [UInt8.le_iff_toNat_le] at h1 h2
  simp only [UInt8.reduceToNat] at h1 h2
  unfold Reading.read
  dsimp only
  rw [toNat_byte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem read_csi_final {b : UInt8} (h1 : 0x40 ≤ b) (h2 : b ≤ 0x7E) :
    Reading.csi.read (Char.ofNat b.toNat) = some (.text false) := by
  rw [UInt8.le_iff_toNat_le] at h1 h2
  simp only [UInt8.reduceToNat] at h1 h2
  unfold Reading.read
  dsimp only
  rw [toNat_byte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

theorem run_csi_params :
    ∀ (ps : List UInt8),
      (∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F) →
        ∀ rest,
          Reading.csi.run (ps.map (fun b => Char.ofNat b.toNat) ++ rest) = Reading.csi.run rest
  | [], _, rest => rfl
  | b :: ps, h, rest => by
    rw [List.map_cons, List.cons_append,
      run_step (read_csi_param (h b (by simp)).1 (h b (by simp)).2)]
    exact run_csi_params ps (fun x hx => h x (by simp [hx])) rest

/-! ## Bytes that end where a mark could not join: `Fine`

`Fine bytes`: from any text state, the bytes leave the scanner in a text state, whatever follows
them, and they decode as a whole of their own. Closed under `++`, so the restore stages assemble
it from one lemma per construct. -/

def Fine (bytes : Bytes) : Prop :=
  ∀ (j : Bool) (ys : Bytes),
    ∃ j', (Reading.text j).run (Ref.decode (bytes ++ ys)) = (Reading.text j').run (Ref.decode ys)

theorem Fine.nil : Fine [] := fun j _ => ⟨j, rfl⟩

theorem Fine.append {a b : Bytes} (ha : Fine a) (hb : Fine b) : Fine (a ++ b) := fun j ys => by
  obtain ⟨j1, h1⟩ := ha j (b ++ ys)
  obtain ⟨j2, h2⟩ := hb j1 ys
  exact ⟨j2, by rw [List.append_assoc, h1, h2]⟩

theorem Fine.streamPred : StreamPred Fine := ⟨Fine.nil, Fine.append⟩

theorem marksJoined_of_fine {bytes : Bytes} (h : Fine bytes) : MarksJoined bytes := by
  obtain ⟨j, hj⟩ := h false []
  unfold MarksJoined
  rw [List.append_nil] at hj
  rw [hj]
  rfl

theorem ascii_of_le {bs : Bytes} {hi : UInt8} (h : ∀ b ∈ bs, b ≤ hi) (hhi : hi < 0x80) :
    ∀ b ∈ bs, b < 0x80 := fun b hb => by
  have := h b hb
  rw [UInt8.le_iff_toNat_le] at this
  rw [UInt8.lt_iff_toNat_lt] at hhi ⊢
  omega

/-- A control sequence: `CSI`, parameter and intermediate bytes, a final byte. -/
theorem fine_csi (ps : Bytes) (f : UInt8) (hps : ∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F) (hf1 : 0x40 ≤ f)
    (hf2 : f ≤ 0x7E) : Fine (csiB ++ ps ++ [f]) := by
  intro j ys
  refine ⟨false, ?_⟩
  have hascii : ∀ b ∈ csiB ++ ps ++ [f], b < 0x80 := by
    intro b hb
    simp only [csiB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hb | hb) | hb
    · rcases hb with rfl | rfl <;> decide
    · have := (hps b hb).2
      rw [UInt8.le_iff_toNat_le] at this
      rw [UInt8.lt_iff_toNat_lt]
      simp only [UInt8.reduceToNat] at this ⊢
      omega
    · subst hb
      rw [UInt8.le_iff_toNat_le] at hf2
      rw [UInt8.lt_iff_toNat_lt]
      simp only [UInt8.reduceToNat] at hf2 ⊢
      omega
  rw [decode_ascii_append _ hascii]
  simp only [csiB, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rw [run_step (read_text_esc j), run_step read_esc_csi, run_csi_params ps hps,
    run_step (read_csi_final hf1 hf2)]

theorem paramBytes_csi {ps : Bytes} (h : ParamBytes ps) : ∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F :=
  fun b hb => by
  have := h b hb
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at this ⊢
  simp only [UInt8.reduceToNat] at this ⊢
  omega

theorem fine_csiNum (n : Nat) (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) :
    Fine (csiNum n f) := fine_csi _ f (paramBytes_csi (paramBytes_digits n)) hf1 hf2

theorem fine_csiNum2 (a b : Nat) (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) :
    Fine (csiNum2 a b f) := by
  have h :=
    fine_csi (digits a ++ [0x3B] ++ digits b) f (paramBytes_csi (paramBytes_digits2 a b)) hf1 hf2
  unfold csiNum2
  simpa only [List.append_assoc] using h

theorem fine_csiPriv (n : Nat) (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) :
    Fine (csiPriv n f) := by
  have h :=
    fine_csi ([0x3F] ++ digits n) f
      (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · rw [List.mem_singleton.mp hb]; decide
        · exact paramBytes_csi (paramBytes_digits n) b hb)
      hf1 hf2
  unfold csiPriv
  simpa only [List.append_assoc] using h

/-- The pop of kitty's keyboard flags, `CSI < 99 u`. -/
theorem fine_pop : Fine Keys.pop.bytes := by
  rw [show Keys.pop.bytes = csiB ++ [0x3C, 0x39, 0x39] ++ [0x75] by decide +kernel]
  exact fine_csi _ _ (by decide) (by decide) (by decide)

/-- The reset of xterm's modifyOtherKeys, `CSI > 4 m`. -/
theorem fine_reset : Fine Keys.reset.bytes := by
  rw [show Keys.reset.bytes = csiB ++ [0x3E, 0x34] ++ [0x6D] by decide +kernel]
  exact fine_csi _ _ (by decide) (by decide) (by decide)

theorem fine_modeSet (n : Nat) (on : Bool) : Fine (modeSet n on) := by
  unfold modeSet
  cases on
  · exact fine_csiPriv n _ (by decide) (by decide)
  · exact fine_csiPriv n _ (by decide) (by decide)

theorem fine_csiPlain (f : UInt8) (hf1 : 0x40 ≤ f) (hf2 : f ≤ 0x7E) : Fine (csiPlain f) := by
  have h := fine_csi [] f (by simp) hf1 hf2
  unfold csiPlain
  simpa only [List.append_nil] using h

theorem fine_cleanAnsi : Fine cleanAnsi := by
  unfold cleanAnsi
  exact
    ((fine_csiNum2 9999 9999 0x48 (by decide) (by decide)).append
          (fine_csiNum 1 0x4A (by decide) (by decide))).append
      (fine_csiPlain 0x48 (by decide) (by decide))

theorem fine_shapeAnsi (n : Nat) : Fine (shapeAnsi n) := by
  have h :=
    fine_csi (digits n ++ [0x20]) 0x71
      (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact paramBytes_csi (paramBytes_digits n) b hb
        · rw [List.mem_singleton.mp hb]; decide)
      (by decide) (by decide)
  unfold shapeAnsi
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem fine_sgrOf (codes : List Nat) : Fine (sgrOf codes) :=
  fine_csi _ _ (paramBytes_csi (paramBytes_joinSemi codes)) (by decide) (by decide)

theorem fine_penSgr (p : Pen) : Fine (penSgr p) := by
  have color : ∀ c isFg, Fine (sgrColorSeq c isFg) := by
    intro c isFg
    unfold sgrColorSeq
    split
    · exact Fine.nil
    · exact fine_sgrOf _
  exact Fine.streamPred.append3 (fine_sgrOf _) (color _ _) (color _ _)

/-- `ESC` and a final byte that begins no sequence or string. -/
theorem fine_escSeq (f : UInt8) (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E)
    (hne : f ≠ 0x50 ∧ f ≠ 0x58 ∧ f ≠ 0x5B ∧ f ≠ 0x5D ∧ f ≠ 0x5E ∧ f ≠ 0x5F) : Fine (escSeq f) := by
  intro j ys
  refine ⟨false, ?_⟩
  have hf : f.toNat < 0x80 := by
    rw [UInt8.le_iff_toNat_le] at h2; simp only [UInt8.reduceToNat] at h2; omega
  rw [show escSeq f ++ ys = 0x1B :: f :: ys from rfl, decode_ascii (by decide),
    decode_ascii
      (by
        rw [UInt8.lt_iff_toNat_lt]; simpa using hf),
    run_step (read_text_esc j)]
  have hread : Reading.esc.read (Char.ofNat f.toNat) = some (.text false) := by
    rw [UInt8.le_iff_toNat_le] at h1 h2
    simp only [UInt8.reduceToNat] at h1 h2
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
    have m1 : f.toNat ≠ 0x50 := fun e => n1 (UInt8.toNat_inj.mp (by simpa using e))
    have m2 : f.toNat ≠ 0x58 := fun e => n2 (UInt8.toNat_inj.mp (by simpa using e))
    have m3 : f.toNat ≠ 0x5B := fun e => n3 (UInt8.toNat_inj.mp (by simpa using e))
    have m4 : f.toNat ≠ 0x5D := fun e => n4 (UInt8.toNat_inj.mp (by simpa using e))
    have m5 : f.toNat ≠ 0x5E := fun e => n5 (UInt8.toNat_inj.mp (by simpa using e))
    have m6 : f.toNat ≠ 0x5F := fun e => n6 (UInt8.toNat_inj.mp (by simpa using e))
    show Reading.afterEsc false (Char.ofNat f.toNat) = _
    unfold Reading.afterEsc
    rw [toNat_byte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [run_step hread]

/-- `ESC`, one intermediate byte and a final byte: a designation. -/
theorem fine_escCharset (i x : UInt8) (hi1 : 0x20 ≤ i) (hi2 : i ≤ 0x2F) (hx1 : 0x30 ≤ x)
    (hx2 : x ≤ 0x7E) : Fine (escCharset i x) := by
  intro j ys
  refine ⟨false, ?_⟩
  rw [UInt8.le_iff_toNat_le] at hi1 hi2 hx1 hx2
  simp only [UInt8.reduceToNat] at hi1 hi2 hx1 hx2
  rw [show escCharset i x ++ ys = 0x1B :: i :: x :: ys from rfl, decode_ascii (by decide),
    decode_ascii
      (by
        rw [UInt8.lt_iff_toNat_lt]; simp only [UInt8.reduceToNat]; omega),
    decode_ascii
      (by
        rw [UInt8.lt_iff_toNat_lt]; simp only [UInt8.reduceToNat]; omega),
    run_step (read_text_esc j)]
  have h1 : Reading.esc.read (Char.ofNat i.toNat) = some .escInter := by
    show Reading.afterEsc false _ = _
    unfold Reading.afterEsc
    rw [toNat_byte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  have h2 : Reading.escInter.read (Char.ofNat x.toNat) = some (.text false) := by
    show Reading.afterEsc true _ = _
    unfold Reading.afterEsc
    rw [toNat_byte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rw [run_step h1, run_step h2]

/-- A control byte but ESC. -/
theorem fine_ctl (b : UInt8) (h1 : b < 0x20) (h2 : b ≠ 0x1B) : Fine [b] := by
  intro j ys
  refine ⟨false, ?_⟩
  have hb : b.toNat < 0x20 := by
    rw [UInt8.lt_iff_toNat_lt] at h1; simpa using h1
  have hb' : b.toNat ≠ 0x1B := fun e => h2 (UInt8.toNat_inj.mp (by simpa using e))
  rw [List.cons_append, List.nil_append,
    decode_ascii
      (by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega)]
  have hread : (Reading.text j).read (Char.ofNat b.toNat) = some (.text false) := by
    unfold Reading.read
    dsimp only
    rw [toNat_byte, ite_eq_right hb', ite_eq_left (Or.inl hb)]
  rw [run_step hread]

theorem fine_crlf : Fine [0x0D, 0x0A] :=
  Fine.append (fine_ctl 0x0D (by decide) (by decide)) (fine_ctl 0x0A (by decide) (by decide))

/-- A printable character of some width: from any text state, one a mark may join. -/
theorem read_text_glyph (j : Bool) {c : Char} (hp : Printable c) (hw : Vt.Ref.width c ≠ 0) :
    (Reading.text j).read c = some (.text true) := by
  obtain ⟨h0, h7, h1⟩ := hp
  unfold Reading.read
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right hw]

/-- After a character, any printable character keeps a mark joinable. -/
theorem read_joins_printable {c : Char} (hp : Printable c) :
    (Reading.text true).read c = some (.text true) := by
  obtain ⟨h0, h7, h1⟩ := hp
  unfold Reading.read
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1]
  split <;> rfl

theorem run_joins_printable :
    ∀ (cs : List Char),
      (∀ c ∈ cs, Printable c) →
        ∀ rest, (Reading.text true).run (cs ++ rest) = (Reading.text true).run rest
  | [], _, rest => rfl
  | c :: cs, h, rest => by
    rw [List.cons_append, run_step (read_joins_printable (h c (by simp)))]
    exact run_joins_printable cs (fun x hx => h x (by simp [hx])) rest

/-- A glyph and its marks, as `cellText` writes them once its base has a width. -/
theorem fine_glyph_marks (b : Char) (hp : Printable b) (hw : Vt.Ref.width b ≠ 0) (ms : List Char) :
    Fine (utf8 b ++ utf8s ms) := by
  intro j ys
  refine ⟨true, ?_⟩
  rw [List.append_assoc, decode_utf8, decode_utf8s, run_step (read_text_glyph j hp hw),
    run_joins_printable _
      (fun c hc => by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hc
        exact safeChar_printable m)]

/-- A title, as OSC 2 ended by BEL, its text scrubbed. -/
theorem fine_title (cs : List Char) : Fine (escB ++ [0x5D, 0x32, 0x3B] ++ utf8s cs ++ [0x07]) := by
  intro j ys
  refine ⟨false, ?_⟩
  have hpay :
    ∀ (cs : List Char) (rest : List Char),
      (Reading.str true false).run (cs.map safeChar ++ rest) =
        (Reading.str true false).run rest := by
    intro cs
    induction cs with
    | nil =>
      intro rest; rfl
    | cons c cs ih =>
      intro rest
      obtain ⟨h0, h7, h1⟩ := safeChar_printable c
      have hread : (Reading.str true false).read (safeChar c) = some (.str true false) := by
        unfold Reading.read
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by simp),
          ite_eq_right
            (by
              simp; omega),
          ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by simp)]
      rw [List.map_cons, List.cons_append, run_step hread, ih]
  simp only [escB, List.cons_append, List.nil_append, List.append_assoc]
  rw [decode_ascii (by decide), decode_ascii (by decide), decode_ascii (by decide),
    decode_ascii (by decide), decode_utf8s, decode_ascii (by decide), run_step (read_text_esc j)]
  rw [run_step
      (show Reading.esc.read (Char.ofNat (0x5D : UInt8).toNat) = some (.str true false) from rfl),
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x32 : UInt8).toNat) = some (.str true false)
        from rfl),
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x3B : UInt8).toNat) = some (.str true false)
        from rfl),
    hpay,
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x07 : UInt8).toNat) = some (.text false)
        from rfl)]

theorem fine_flatten : ∀ (l : List Bytes), (∀ b ∈ l, Fine b) → Fine l.flatten
  | [], _ => Fine.nil
  | b :: l, h => by
    rw [List.flatten_cons]
    exact Fine.append (h b (by simp)) (fine_flatten l fun x hx => h x (by simp [hx]))

theorem fine_ite {c : Prop} [Decidable c] {a b : Bytes} (ha : Fine a) (hb : Fine b) :
    Fine (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem fine_cup (a b : Nat) : Fine (csiNum2 a b 0x48) := fine_csiNum2 a b _ (by decide) (by decide)

theorem fine_charsets (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hx : x = 0x30 ∨ x = 0x42) :
    Fine (escCharset i x) := by
  rcases hi with rfl | rfl <;> rcases hx with rfl | rfl <;>
    exact fine_escCharset _ _ (by decide) (by decide) (by decide) (by decide)

/-! ## A cell's text and a row's paint -/

theorem width_fffd : Vt.Ref.width '\uFFFD' = 1 := by decide +kernel

/-- The base a repaint writes for a cell is printable and takes a column. -/
theorem baseGlyph_glyph (b : Char) :
    Printable (safeChar (baseGlyph b)) ∧ Vt.Ref.width (safeChar (baseGlyph b)) ≠ 0 := by
  refine ⟨safeChar_printable _, ?_⟩
  unfold baseGlyph
  split
  · rw [safeChar_eq_self (by decide), width_fffd]; decide
  · rename_i h
    have hw : charWidth b ≠ 0 := by simpa using h
    unfold safeChar
    split
    · rw [width_fffd]; decide
    · exact hw

theorem fine_cellText (c : Cell) : Fine (cellText c) :=
  fine_glyph_marks _ (baseGlyph_glyph c.base).1 (baseGlyph_glyph c.base).2 c.marks

theorem fine_rowAnsi (row : Row) (p : Pen) : Fine (rowAnsi row p).1 := by
  unfold rowAnsi
  rw [← Array.foldl_toList]
  refine invariant_foldl (fun acc => Fine acc.1) _ ?_ row.toList ([], p) Fine.nil
  intro acc c hacc
  unfold rowSlot
  dsimp only
  split
  · exact hacc
  · refine Fine.append ?_ (fine_cellText c)
    split
    · exact hacc
    · exact Fine.append hacc (fine_penSgr _)

/-- CHA, the cursor's move to a column. -/
theorem fine_cha (n : Nat) : Fine (csiNum n 0x47) := fine_csiNum n 0x47 (by decide) (by decide)

/-- The cells a row holds back, each written at its column in its pen. -/
theorem fine_heldAnsi (row : Row) (p : Pen) : Fine (heldAnsi row p).1 :=
  Fine.streamPred.heldAnsi fine_cha fine_penSgr fine_cellText row p

/-- A row's paint: the row with the cells it holds back blank, then those cells. -/
theorem fine_rowPaint (row : Row) (p : Pen) : Fine (rowPaint row p).1 :=
  Fine.append (fine_rowAnsi _ _) (fine_heldAnsi _ _)

/-! ## The repaint -/

theorem fine_gridAnsi (grid : Array Row) : Fine (gridAnsi grid) :=
  Fine.streamPred.gridAnsi (fine_csiNum 0 0x6D (by decide) (by decide))
    (fine_csiPlain 0x48 (by decide) (by decide)) fine_crlf fine_rowPaint grid

theorem fine_historyPaint (ls : List (Row × End)) :
    Fine (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint ls {})) :=
  Fine.streamPred.historyPaint (fine_csiNum 0 0x6D (by decide) (by decide))
    (fine_csiPlain 0x48 (by decide) (by decide)) fine_crlf fine_rowPaint ls

theorem fine_scrollbackAnsi (v : Vt) : Fine (scrollbackAnsi v) := by
  unfold scrollbackAnsi
  refine
    Fine.append (Fine.append (Fine.append (fine_ite Fine.nil ?_) ?_) (fine_modeSet _ _))
      (fine_modeSet _ _)
  · refine
      Fine.append (Fine.append (fine_csiNum 3 0x4A (by decide) (by decide)) (fine_historyPaint _))
        (fine_flatten _ ?_)
    intro b hb
    rw [List.eq_of_mem_replicate hb]
    exact fine_crlf
  · exact fine_csiNum 4 0x6C (by decide) (by decide)

/-- The end of a hyperlink, `OSC 8 ; ;` and ST: an OSC, ended by its ST. -/
theorem fine_unlink : Fine Write.unlink.bytes := by
  intro j ys
  refine ⟨false, ?_⟩
  rw [show Write.unlink.bytes ++ ys = 0x1B :: 0x5D :: 0x38 :: 0x3B :: 0x3B :: 0x1B :: 0x5C :: ys
      from rfl,
    decode_ascii (by decide), decode_ascii (by decide), decode_ascii (by decide),
    decode_ascii (by decide), decode_ascii (by decide), decode_ascii (by decide),
    decode_ascii (by decide), run_step (read_text_esc j),
    run_step
      (show Reading.esc.read (Char.ofNat (0x5D : UInt8).toNat) = some (.str true false) from rfl),
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x38 : UInt8).toNat) = some (.str true false)
        from rfl),
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x3B : UInt8).toNat) = some (.str true false)
        from rfl),
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x3B : UInt8).toNat) = some (.str true false)
        from rfl),
    run_step
      (show (Reading.str true false).read (Char.ofNat (0x1B : UInt8).toNat) = some (.str true true)
        from rfl),
    run_step
      (show (Reading.str true true).read (Char.ofNat (0x5C : UInt8).toNat) = some (.text false) from
        rfl)]

/-- What a repaint writes first: ST, the margins off, the main screen, the end of a hyperlink and
keyboard quiet. -/
theorem fine_lead : Fine (lead.flatMap Write.bytes) := by
  rw [lead_eq]
  exact
    Fine.append
      (Fine.append
        (Fine.append
          (Fine.append
            (Fine.append (fine_escSeq 0x5C (by decide) (by decide) (by decide))
              (fine_modeSet 69 false))
            (fine_modeSet 1049 false))
          fine_unlink)
        fine_reset)
      fine_pop

theorem fine_prologueAnsi (v : Vt) : Fine (prologueAnsi v) := by
  unfold prologueAnsi
  refine
    Fine.append
      (Fine.append
        (Fine.append
          (Fine.append
            (Fine.append
              (Fine.append (Fine.append fine_lead (fine_csiNum 4 0x6C (by decide) (by decide)))
                (fine_modeSet _ _))
              (fine_modeSet _ _))
            (fine_csiNum2 _ _ _ (by decide) (by decide)))
          (fine_charsets _ _ (.inl rfl) (.inr rfl)))
        (fine_charsets _ _ (.inr rfl) (.inr rfl)))
      (fine_ctl 0x0F (by decide) (by decide))

theorem fine_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) :
    Fine (pendingAnsi cols grid cur row pen) :=
  Fine.streamPred.pendingAnsi fine_cup fine_penSgr fine_cellText (fine_modeSet 7) cols grid cur row
    pen

theorem fine_parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) : Fine (parkAnsi cols grid s) :=
  Fine.streamPred.parkAnsi (fine_modeSet 6 true) fine_penSgr fine_cup fine_pendingAnsi cols grid s

theorem fine_charsetsAround (s : Saved) {save : Bytes} (h : Fine save) :
    Fine (charsetsAround s save) :=
  Fine.streamPred.charsetsAround fine_charsets (fine_ctl 0x0E (by decide) (by decide))
    (fine_ctl 0x0F (by decide) (by decide)) s h

theorem fine_originOffAnsi (s : Saved) : Fine (originOffAnsi s) :=
  Fine.streamPred.originOffAnsi (fine_modeSet 6 false) s

/-- A slot's park and save, with the cells its row holds back erased before them and written
after them. -/
theorem fine_slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) {save : Bytes}
    (h : Fine (charsetsAround s save)) : Fine (slotAnsi cols grid s save) :=
  Fine.streamPred.slotAnsi fine_parkAnsi fine_originOffAnsi fine_cup
    (fine_csiNum 2 0x58 (by decide) (by decide)) fine_heldAnsi cols grid s h

theorem fine_keptAnsi (v : Vt) : Fine (keptAnsi v) :=
  Fine.streamPred.keptAnsi
    (fun _ hf => by rcases hf with rfl | rfl <;> exact fine_csiPriv 47 _ (by decide) (by decide))
    (fine_csiNum 0 0x6D (by decide) (by decide)) fine_cleanAnsi fine_gridAnsi
    (fun _ _ s =>
      fine_slotAnsi _ _ _
        (fine_charsetsAround s (fine_escSeq 0x37 (by decide) (by decide) (by decide))))
    v

theorem fine_screensAnsi (v : Vt) : Fine (screensAnsi v) := by
  unfold screensAnsi
  refine Fine.append (fine_scrollbackAnsi v) ?_
  split
  · exact Fine.append (fine_keptAnsi v) (fine_gridAnsi _)
  · exact
      Fine.append
        (Fine.append
          (Fine.append (Fine.append (fine_gridAnsi _) (fine_parkAnsi _ _ _))
            (fine_charsetsAround _
              (Fine.append (fine_csiPriv 1049 0x68 (by decide) (by decide)) fine_pop)))
          (fine_originOffAnsi _))
        (fine_gridAnsi _)

theorem fine_savedAnsi (v : Vt) : Fine (savedAnsi v) :=
  fine_slotAnsi _ _ _ (fine_charsetsAround _ (fine_escSeq 0x37 (by decide) (by decide) (by decide)))

theorem fine_regionAnsi (v : Vt) : Fine (regionAnsi v) :=
  Fine.streamPred.regionAnsi (fun a b => fine_csiNum2 a b _ (by decide) (by decide)) v

theorem fine_tabsAnsi (v : Vt) : Fine (tabsAnsi v) :=
  Fine.streamPred.tabsAnsi (fine_csiNum 3 0x67 (by decide) (by decide))
    (fun n => fine_csiNum n 0x47 (by decide) (by decide))
    (fine_escSeq 0x48 (by decide) (by decide) (by decide)) v

theorem fine_titleAnsi (v : Vt) : Fine (titleAnsi v) := fine_title _

theorem fine_modesAnsi (v : Vt) : Fine (modesAnsi v) :=
  Fine.streamPred.modesAnsi v (fun _ _ _ => fine_modeSet _ _) (fun _ => fine_modeSet _ _)
    (fine_modeSet _ _) (fine_escSeq 0x3D (by decide) (by decide) (by decide))
    (fine_escSeq 0x3E (by decide) (by decide) (by decide))
    (fun on => fine_csiNum 4 _ (by cases on <;> decide) (by cases on <;> decide)) (fine_shapeAnsi _)

theorem fine_charsetAnsi (v : Vt) : Fine (charsetAnsi v) :=
  Fine.streamPred.charsetAnsi fine_charsets (fine_ctl 0x0E (by decide) (by decide)) v

theorem fine_cursorAnsi (v : Vt) : Fine (cursorAnsi v) := Fine.streamPred.cursorAnsi fine_cup v

theorem fine_pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) :
    Fine (pendingColAnsi cols grid cur pen) :=
  Fine.streamPred.pendingColAnsi fine_cha fine_penSgr fine_cellText (fine_modeSet 7) cols grid cur
    pen

/-- A cursor outside the scroll region, brought back from its slot, joins no glyphs. -/
theorem fine_outsideAnsi (v : Vt) : Fine (outsideAnsi v) :=
  Fine.streamPred.outsideAnsi (fine_escSeq 0x38 (by decide) (by decide) (by decide))
    (fun _ hf => by rcases hf with rfl | rfl <;> exact fine_csiPriv 47 _ (by decide) (by decide))
    (fun n => fine_csiNum n 0x41 (by decide) (by decide))
    (fun n => fine_csiNum n 0x42 (by decide) (by decide)) fine_cha (fine_modeSet 7)
    (fun _ hf => by rcases hf with rfl | rfl <;> exact fine_csiNum 4 _ (by decide) (by decide))
    fine_charsets (fine_ctl 0x0E (by decide) (by decide)) (fine_ctl 0x0F (by decide) (by decide))
    fine_penSgr fine_pendingColAnsi v

theorem fine_cursorPendingAnsi (v : Vt) : Fine (cursorPendingAnsi v) := by
  unfold cursorPendingAnsi
  refine fine_ite ?_ (fine_outsideAnsi v)
  refine
    Fine.append
      (Fine.append
        (Fine.append
          (Fine.append
            (Fine.append
              (Fine.append
                (Fine.append
                  (Fine.append
                    (Fine.append (fine_modeSet _ _) (fine_csiNum 4 0x6C (by decide) (by decide)))
                    (fine_charsets _ _ (.inl rfl) (.inr rfl)))
                  (fine_charsets _ _ (.inr rfl) (.inr rfl)))
                (fine_ctl 0x0F (by decide) (by decide)))
              (fine_pendingAnsi _ _ _ _ _))
            (fine_modeSet _ _))
          ?_)
        (fine_charsetAnsi v))
      (fine_penSgr _)
  split
  · exact fine_csiNum 4 _ (by decide) (by decide)
  · exact fine_csiNum 4 _ (by decide) (by decide)

theorem fine_restore (v : Vt) : Fine (restore v) := by
  unfold restore restoreBody
  refine Fine.append (Fine.append ?_ (fine_cursorAnsi v)) (fine_cursorPendingAnsi v)
  refine Fine.append ?_ (fine_penSgr _)
  refine Fine.append ?_ (fine_charsetAnsi v)
  refine Fine.append ?_ (fine_modesAnsi v)
  refine Fine.append ?_ (fine_titleAnsi v)
  refine Fine.append ?_ (fine_tabsAnsi v)
  refine Fine.append ?_ (fine_regionAnsi v)
  refine Fine.append ?_ (fine_savedAnsi v)
  refine Fine.append ?_ (fine_screensAnsi v)
  exact
    Fine.append (Fine.append (fine_prologueAnsi v) (fine_csiNum 0 0x6D (by decide) (by decide)))
      fine_cleanAnsi

theorem fine_synced (v : Vt) : Fine (synced v) := by
  unfold synced
  refine Fine.append (Fine.append ?_ (fine_restore v)) ?_
  · exact fine_csi [0x3F, 0x32, 0x30, 0x32, 0x36] 0x68 (by decide) (by decide) (by decide)
  · exact fine_csi [0x3F, 0x32, 0x30, 0x32, 0x36] 0x6C (by decide) (by decide) (by decide)

end Joined

open Terminal.Vt

/-- **A row's paint joins every mark to its glyph.** -/
theorem marksJoined_rowAnsi (row : Row) (pen : Pen) : MarksJoined (rowAnsi row pen).1 :=
  Joined.marksJoined_of_fine (Joined.fine_rowAnsi row pen)

/-- **A repaint joins every mark to its glyph**, on both screens and in the history. -/
theorem marksJoined_synced (v : Vt) : MarksJoined (synced v) :=
  Joined.marksJoined_of_fine (Joined.fine_synced v)

/-- A character as Lean's encoder writes it decodes to the character. -/
theorem decode_utf8EncodeChar (c : Char) (ys : List UInt8) :
    Ref.decode (String.utf8EncodeChar c ++ ys) = c :: Ref.decode ys := by
  rw [← utf8_eq_utf8EncodeChar]
  exact Joined.decode_utf8 c ys

/-- Whole UTF-8 text decodes to its characters, whatever follows it. -/
theorem decode_flatMap_utf8 :
    ∀ (cs : List Char) (ys : List UInt8),
      Ref.decode (cs.flatMap String.utf8EncodeChar ++ ys) = cs ++ Ref.decode ys
  | [], _ => rfl
  | c :: cs, ys => by
    rw [List.flatMap_cons, List.append_assoc, decode_utf8EncodeChar, decode_flatMap_utf8 cs ys]
    rfl

/-- **Bytes that begin with whole UTF-8 text the reading refuses do not join every mark.** -/
theorem not_marksJoined_of_prefix {pre bytes : Bytes} (hp : pre <+: bytes)
    (henc : (Ref.decode pre).flatMap String.utf8EncodeChar = pre)
    (hrun : (Reading.text false).run (Ref.decode pre) = none) : ¬MarksJoined bytes := by
  obtain ⟨rest, rfl⟩ := hp
  intro h
  unfold MarksJoined at h
  rw [← henc, decode_flatMap_utf8, Joined.run_append, hrun] at h
  simp at h

end Terminal.Render

namespace Terminal.Replay

open Terminal.Vt

/-- The bytes of a stream's first `steps` steps, or of all of them if it ends before. -/
def firstChunks {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) :
    Nat → P → Render.Bytes
  | 0, _ => []
  | steps + 1, p =>
    match next budget p with
    | none => []
    | some (chunk, q) => chunk ++ firstChunks next budget steps q

/-- A stream begins with the bytes of its first steps. -/
theorem Emits.firstChunks_prefix {P : Type} {next : Nat → P → Option (Render.Bytes × P)}
    {budget : Nat} (steps : Nat) :
    ∀ {p : P} {bytes : Render.Bytes},
      Emits next budget p bytes → firstChunks next budget steps p <+: bytes := by
  induction steps with
  | zero =>
    intro _ _ _; exact List.nil_prefix
  | succ steps ih =>
    intro p bytes h
    cases h with
    | done h => simp [firstChunks, h]
    | step h _ more =>
      simp only [firstChunks, h]
      exact (List.prefix_append_right_inj _).mpr (ih more)

/-- A wrong step's stream ends where the replay's does: `Replay.chaPaired` changes a chunk's
bytes, within the budget, and never the plan the step leaves. -/
theorem emits_chaPaired (budget : Nat) (positive : 0 < budget) (p : Plan) :
    ∃ bytes, Emits (chaPaired next) budget p bytes := by
  match h : next budget p with
  | none => exact ⟨[], .done (by simp [chaPaired, h])⟩
  | some (bytes, q) =>
    obtain ⟨rest, hrest⟩ := emits_chaPaired budget positive q
    have hstep :
      chaPaired next budget p =
        some
          (if (Render.chaRespell bytes).length ≤ budget then Render.chaRespell bytes else bytes,
            q) := by
      simp [chaPaired, h]
    refine ⟨_, .step hstep ?_ hrest⟩
    split
    · assumption
    · exact next_bounded h
termination_by work p
decreasing_by exact next_progress positive h

/-- A wrong step's stream ends where the replay's does: `Replay.releading` changes a chunk's
bytes, within the budget, and never the plan the step leaves. -/
theorem emits_releading (wrong : List Render.Write) (budget : Nat) (positive : 0 < budget)
    (p : Plan) : ∃ bytes, Emits (releading wrong next) budget p bytes := by
  match h : next budget p with
  | none => exact ⟨[], .done (by simp [releading, h])⟩
  |
  some (bytes, q) =>
    obtain ⟨rest, hrest⟩ := emits_releading wrong budget positive q
    have hstep :
      releading wrong next budget p =
        some
          (if (Render.relead wrong bytes).length ≤ budget then Render.relead wrong bytes else bytes,
            q) := by
      simp [releading, h]
    refine ⟨_, .step hstep ?_ hrest⟩
    split
    · assumption
    · exact next_bounded h
termination_by work p
decreasing_by exact next_progress positive h

/-- A wide glyph, U+6F22, and a combining acute accent, U+0301, on a screen of three columns and one
row. -/
def wideMarked : Vt := (Vt.init 3 1).feed [0xE6, 0xBC, 0xA2, 0xCC, 0x81]

/-- The first ten steps of `wideMarked`'s replay with each wide glyph's marks between two CHAs
are whole UTF-8 text: the opening bracket, the stage before the kept alternate screen and its
row, and the stage before the screen and its row. -/
theorem wideMarked_encoded :
    (Ref.decode (firstChunks (chaPaired next) 4096 10 (start wideMarked))).flatMap
        String.utf8EncodeChar =
      firstChunks (chaPaired next) 4096 10 (start wideMarked) := by
  decide +kernel

/-- …which the reading refuses at the mark the CHA moved away from its glyph. -/
theorem wideMarked_refused :
    (Render.Reading.text false).run
        (Ref.decode (firstChunks (chaPaired next) 4096 10 (start wideMarked))) =
      none := by
  decide +kernel

end Terminal.Replay
