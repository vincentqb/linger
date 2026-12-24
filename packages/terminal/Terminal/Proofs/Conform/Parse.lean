module

public import Terminal.CoreSpec
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Quiet
import all Terminal.Proofs.Render.Ends

/-! # The reference's bytes, as the emulator parses them

Each sequence of `Vt.Ref.Seq`, fed between control sequences and characters, is one emulator
operation: the parser half of `vt_conforms`. -/

namespace Terminal.Vt.Conform

open Terminal.Vt Terminal.Render

theorem dec_unfold (n : Nat) :
    Ref.dec n =
      if n < 10 then [UInt8.ofNat (0x30 + n)]
      else Ref.dec (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)] := by
  rw [Ref.dec]

theorem dec_eq_digits (n : Nat) : Ref.dec n = digits n := by
  induction n using digits.induct with
  | case1 n h =>
    rw [dec_unfold, digits]; simp [h]
  | case2 n h ih =>
    rw [dec_unfold, digits]; simp [h, ih]

theorem params_eq_joinSemi : ∀ ps : List Nat, Ref.params ps = joinSemi ps
  | [] => rfl
  | [n] => by simp [Ref.params, joinSemi, dec_eq_digits]
  | n :: m :: ns => by simp only [Ref.params, joinSemi, params_eq_joinSemi (m :: ns), dec_eq_digits]

/-- A CSI with parameters, from a quiet ground state, is one dispatch of its parameters. -/
theorem csi_codes_feed {v : Vt} (codes : List Nat) (final : UInt8) (hne : codes ≠ [])
    (hcap : codes.length ≤ 30) (hle : ∀ n ∈ codes, n ≤ 65535) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0 ∧
        t.ignore = false ∧
        t.params.toList = codes.map (fun n => (n, false)) ∧
        v.feed (Ref.csi codes final) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  rw [show Ref.csi codes final = 0x1B :: 0x5B :: (joinSemi codes ++ [final]) from by
      simp [Ref.csi, params_eq_joinSemi]]
  rw [feed_cons, feed_cons, csi_open_feed hg hu, feed_append]
  obtain ⟨s1, hframe⟩ :=
    csi_param_run_frame (joinSemi codes) (v := { v with pstate := .csi {} }) rfl hu
      (paramBytes_joinSemi codes)
  obtain ⟨s', hs', hhave, hsub, hpriv, hinter, hign, hsize, hpush⟩ :=
    csi_joinSemi_feed codes (v := { v with pstate := .csi {} }) rfl rfl rfl rfl hne
      (by simpa using hcap)
  have hid : s1 = s' := by
    rw [hframe] at hs'
    exact PState.csi.inj hs'
  rw [hid] at hframe
  rw [hframe, show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl]
  rw [csi_final_step_eq (v := { v with pstate := .csi s' }) (s := s') final rfl hu
      (by simpa using hinter) h1 h2]
  unfold Vt.csiFinish
  dsimp only
  rw [ite_eq_left hhave,
    ite_eq_right
      (by
        simp; omega)]
  refine ⟨_, _, by simpa using hpriv, by simpa using hign, ?_, rfl⟩
  rw [hpush]
  simp only [List.nil_append]
  exact
    List.map_congr_left
      (fun n hn => by
        rw [show min n 65535 = n from by
            have := hle n hn; omega])

/-- `CSI final` with no parameter, from a quiet ground state, dispatches an empty collector. -/
theorem csi_bare_feed {v : Vt} (final : UInt8) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (Ref.csi [] final) =
      { Vt.csiDispatch { v with pstate := .csi {} } {} final with
        pstate := .ground, last := none } := by
  rw [show Ref.csi [] final = [0x1B, 0x5B] ++ [final] from rfl, feed_append, keeps_csi_open hg hu,
    show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl,
    csi_final_step_eq (v := { v with pstate := .csi {} }) (s := {}) final rfl hu rfl h1 h2]
  rfl

/-- A private CSI with one parameter, from a quiet ground state, is one dispatch of it. -/
theorem csi_priv_feed {v : Vt} (n : Nat) (final : UInt8) (hn : n ≤ 65535) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0x3F ∧
        t.ignore = false ∧
        t.params.toList = [(n, false)] ∧
        v.feed ([0x1B, 0x5B, 0x3F] ++ Ref.dec n ++ [final]) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  rw [dec_eq_digits, List.append_assoc, feed_append, csi_priv_open_eq hg hu,
    csi_digits_tail_eq n final h1 h2 (v := { v with pstate := .csi ({ priv := 0x3F } : CsiState) })
      (s := ({ priv := 0x3F } : CsiState)) rfl hu rfl rfl (by simp)]
  refine ⟨_, _, rfl, rfl, by simp [show min n 65535 = n from by omega], rfl⟩

/-- A private CSI with parameters, from a quiet ground state, is one dispatch of them. -/
theorem csi_priv_codes_feed {v : Vt} (codes : List Nat) (final : UInt8) (hne : codes ≠ [])
    (hcap : codes.length ≤ 30) (hle : ∀ n ∈ codes, n ≤ 65535) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0x3F ∧
        t.ignore = false ∧
        t.params.toList = codes.map (fun n => (n, false)) ∧
        v.feed ([0x1B, 0x5B, 0x3F] ++ Ref.params codes ++ [final]) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  rw [params_eq_joinSemi, List.append_assoc, feed_append, csi_priv_open_eq hg hu, feed_append]
  obtain ⟨s1, hframe⟩ :=
    csi_param_run_frame (joinSemi codes) (v :=
      { v with pstate := .csi ({ priv := 0x3F } : CsiState) }) rfl hu (paramBytes_joinSemi codes)
  obtain ⟨s', hs', hhave, hsub, hpriv, hinter, hign, hsize, hpush⟩ :=
    csi_joinSemi_feed codes (v := { v with pstate := .csi ({ priv := 0x3F } : CsiState) }) rfl rfl
      rfl rfl hne (by simpa using hcap)
  have hid : s1 = s' := by
    rw [hframe] at hs'
    exact PState.csi.inj hs'
  rw [hid] at hframe
  rw [hframe, show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl]
  rw [csi_final_step_eq (v := { v with pstate := .csi s' }) (s := s') final rfl hu
      (by simpa using hinter) h1 h2]
  unfold Vt.csiFinish
  dsimp only
  rw [ite_eq_left hhave,
    ite_eq_right
      (by
        simp; omega)]
  refine ⟨_, _, by simpa using hpriv, by simpa using hign, ?_, rfl⟩
  rw [hpush]
  simp only [List.nil_append]
  exact
    List.map_congr_left
      (fun n hn => by
        rw [show min n 65535 = n from by
            have := hle n hn; omega])

/-- A private CSI with no parameter, from a quiet ground state, dispatches the marker alone. -/
theorem csi_priv_bare_feed {v : Vt} (final : UInt8) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed ([0x1B, 0x5B, 0x3F] ++ Ref.params [] ++ [final]) =
      {
        Vt.csiDispatch { v with pstate := .csi ({ priv := 0x3F } : CsiState) }
          ({ priv := 0x3F } : CsiState) final with
        pstate := .ground, last := none } := by
  rw [show [0x1B, 0x5B, 0x3F] ++ Ref.params [] ++ [final] = [0x1B, 0x5B, 0x3F] ++ [final] from rfl,
    feed_append, csi_priv_open_eq hg hu,
    show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl,
    csi_final_step_eq (v := { v with pstate := .csi ({ priv := 0x3F } : CsiState) }) (s :=
      ({ priv := 0x3F } : CsiState)) final rfl hu rfl h1 h2]
  rfl

/-- An ESC sequence with a final byte, from a quiet ground state, is one `stepEsc`, settled:
REP's character is cleared when the sequence ends there. -/
theorem esc_feed {v : Vt} (b : UInt8) (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed [0x1B, b] = Vt.settle false (Vt.stepEsc { v with pstate := .esc } b) := by
  rw [feed_cons, esc_step_eq hg hu, feed_cons, feed_nil,
    step_of_esc_quiet (v := { v with pstate := .esc }) b rfl hu]

/-- An ESC sequence that ends at its final byte, from a quiet ground state, is one `stepEsc` that
clears REP's character. -/
theorem esc_feed_ground {v : Vt} (b : UInt8) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hb : (Vt.stepEsc { v with pstate := .esc } b).pstate = .ground)
    (hbu : (Vt.stepEsc { v with pstate := .esc } b).u8need = 0) :
    v.feed [0x1B, b] = { Vt.stepEsc { v with pstate := .esc } b with last := none } := by
  rw [esc_feed b hg hu]
  exact settle_false hb hbu

/-- A C0 control other than ESC, from a quiet ground state, is executed, and clears REP's
character. -/
theorem ctl_feed {v : Vt} (b : UInt8) (hb : b < 0x20) (he : b ≠ 0x1B) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) : v.feed [b] = { v.ctl b with last := none } := by
  rw [feed_cons, feed_nil, step_of_ground_quiet b hg hu, prints_ctl v (Or.inl hb)]
  have h : v.stepGround b = v.ctl b := by
    unfold Vt.stepGround
    rw [ite_eq_right (by simpa using he), ite_eq_left (by simpa using hb)]
  rw [h]
  exact settle_false ((ps_ctl v b).trans hg) ((un_ctl v b).trans hu)

/-- A printable ASCII byte, from a quiet ground state, prints. -/
theorem print_feed {v : Vt} (b : UInt8) (h1 : 0x20 ≤ b) (h2 : b < 0x7F) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) : v.feed [b] = v.acceptChar b.toNat := by
  rw [feed_cons, feed_nil, step_of_ground_quiet b hg hu,
    prints_of_toNat hg
      (Or.inl
        (by
          simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at h1 h2
          omega)),
    settle_true]
  unfold Vt.stepGround
  obtain ⟨e1, e2, e4, e3⟩ : (b == 0x1B) = false ∧ ¬b < 0x20 ∧ b < 0x80 ∧ (b == 0x7F) = false := by
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, beq_eq_false_iff_ne, ne_eq,
      ← UInt8.toNat_inj] at *
    simp at *
    omega
  rw [ite_eq_right (by simp [e1]), ite_eq_right e2, ite_eq_right (by simp [e3]), ite_eq_left e4]

/-- DEL, from a quiet ground state, is ignored, and it is no character: REP's is cleared. -/
theorem del_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed [0x7F] = { v with last := none } := by
  show v.step 0x7F = _
  rw [step_of_ground_quiet _ hg hu, prints_ctl v (Or.inr rfl)]
  have h : v.stepGround 0x7F = v := by
    unfold Vt.stepGround
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [h, settle_false hg hu]

/-- `! p` ends a collected CSI as DECSTR: the intermediate, then `csiInterEnd`. -/
theorem bang_p_feed_eq {w : Vt} {s : CsiState} (hg : w.pstate = .csi s) (hu : w.u8need = 0) :
    w.feed [0x21, 0x70] =
      { Vt.csiInterEnd { w with pstate := .csi (s.withInter 0x21) } (s.withInter 0x21) 0x70 with
        last := none } := by
  show (w.step 0x21).step 0x70 = _
  rw [step_of_csi_quiet 0x21 hg hu]
  have h1 : w.stepCsi s 0x21 = { w with pstate := .csi (s.withInter 0x21) } := by
    unfold Vt.stepCsi
    rw [show fold (0x21 : UInt8) = 0x21 by decide, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  have hi : ((s.withInter 0x21).inter != 0) = true := by
    unfold CsiState.withInter
    split <;> rfl
  rw [h1, settle_of_ps _ (by simp), step_of_csi_quiet 0x70 rfl (by simpa using hu)]
  have h2 :
    Vt.stepCsi { w with pstate := .csi (s.withInter 0x21) } (s.withInter 0x21) 0x70 =
      Vt.csiInterEnd { w with pstate := .csi (s.withInter 0x21) } (s.withInter 0x21) 0x70 := by
    unfold Vt.stepCsi
    rw [show fold (0x70 : UInt8) = 0x70 by decide, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide), ite_eq_left hi]
  rw [h2]
  refine settle_false ?_ ?_
  · unfold Vt.csiInterEnd Vt.softReset
    dsimp only
    split <;> rfl
  · rw [un_csiInterEnd]
    exact hu

/-- DECSTR (`CSI ! p`), from a quiet ground state, is the soft reset, and clears REP's character. -/
theorem decstr_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed [0x1B, 0x5B, 0x21, 0x70] =
      { v.softReset with
        pstate := .ground, last := none } := by
  rw [show ([0x1B, 0x5B, 0x21, 0x70] : List UInt8) = [0x1B, 0x5B] ++ [0x21, 0x70] from rfl,
    feed_append, keeps_csi_open hg hu,
    bang_p_feed_eq (w := { v with pstate := .csi {} }) (s := {}) rfl hu]
  unfold Vt.csiInterEnd
  dsimp only
  rw [ite_eq_left (by decide)]
  rfl

/-- An underline style, `CSI 4 : k m`, from a quiet ground state, is SGR 4 with the sub-parameter
`k`, and clears REP's character. -/
theorem underline_feed (k : Nat) (hk : k ≤ 65535) {v : Vt} (hg : v.pstate = .ground)
    (hu : v.u8need = 0) :
    v.feed ([0x1B, 0x5B, 0x34, 0x3A] ++ Ref.dec k ++ [0x6D]) =
      { v with
        pen := Vt.sgrSub v.pen 4 k, pstate := .ground, last := none } := by
  rw [dec_eq_digits,
    show
      ([0x1B, 0x5B, 0x34, 0x3A] : List UInt8) ++ digits k ++ [0x6D] =
        [0x1B, 0x5B] ++ ([0x34, 0x3A] ++ (digits k ++ [0x6D]))
      from by simp,
    feed_append, keeps_csi_open hg hu, feed_append]
  have e1 :
    Vt.stepCsi { v with pstate := .csi {} } {} 0x34 =
      { v with pstate := .csi { cur := 4, haveCur := true } } := by
    unfold Vt.stepCsi
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    exact (ite_eq_left (by decide)).trans rfl
  have e2 :
    Vt.stepCsi { v with pstate := .csi { cur := 4, haveCur := true } } { cur := 4, haveCur := true }
        0x3A =
      { v with
        pstate :=
          .csi { params := (#[] : Array (Nat × Bool)).push (4, false), curSub := true } } := by
    unfold Vt.stepCsi
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
    exact (ite_eq_left (by decide)).trans rfl
  have h4 :
    Vt.feed { v with pstate := .csi {} } [0x34, 0x3A] =
      { v with
        pstate :=
          .csi { params := (#[] : Array (Nat × Bool)).push (4, false), curSub := true } } := by
    rw [feed_cons, feed_cons, feed_nil,
      step_of_csi_quiet (v := { v with pstate := .csi {} }) (s := {}) 0x34 rfl hu, e1,
      settle_of_ps _ (by simp),
      step_of_csi_quiet (v := { v with pstate := .csi { cur := 4, haveCur := true } }) (s :=
        { cur := 4, haveCur := true }) 0x3A rfl hu,
      e2, settle_of_ps _ (by simp)]
  have hd :
    ∀ (w : Vt) (t : CsiState),
      t.ignore = false →
        t.priv = 0 →
        t.params.toList = [(4, false), (k, true)] →
        Vt.csiDispatch w t 0x6D = { w with pen := Vt.sgrSub w.pen 4 k } := by
    intro w t hi hp hl
    unfold Vt.csiDispatch
    rw [ite_eq_right (by simp [hi, CsiState.takes, hp])]
    show Vt.applySgr w t.params.toList = _
    rw [hl]
    simp [Vt.applySgr]
    have hnil : ∀ (p : Pen), Vt.applySgr.go p [] = p := by
      intro p
      conv =>
        lhs; unfold Vt.applySgr.go
    have hsub :
      ∀ (p : Pen) (a : Nat) (rest : List (Nat × Bool)),
        Vt.applySgr.go p ((a, true) :: rest) = Vt.applySgr.go p rest := by
      intro p a rest
      conv =>
        lhs; unfold Vt.applySgr.go
    have hcode :
      ∀ (p : Pen) (n : Nat),
        ¬(n = 38 ∨ n = 48 ∨ n = 58) →
          ∀ (j : Nat) (tail : List (Nat × Bool)),
            Vt.applySgr.go p ((n, false) :: (j, true) :: tail) =
              Vt.applySgr.go (Vt.sgrSub p n j) ((j, true) :: tail) := by
      intro p n hn j tail
      conv =>
        lhs; unfold Vt.applySgr.go
      dsimp only
      rw [ite_eq_right
          (by
            simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
    rw [hcode _ 4 (by omega), hsub, hnil]
  rw [h4,
    csi_digits_tail_eq k 0x6D (by decide) (by decide) (v :=
      { v with
        pstate := .csi { params := (#[] : Array (Nat × Bool)).push (4, false), curSub := true } })
      (s := { params := (#[] : Array (Nat × Bool)).push (4, false), curSub := true }) rfl hu rfl rfl
      (by simp),
    hd _ _ (by rfl) (by rfl) (by simp [Nat.min_eq_left hk])]

end Terminal.Vt.Conform
