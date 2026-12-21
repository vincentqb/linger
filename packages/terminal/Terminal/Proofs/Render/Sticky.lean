module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Modes

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The sticky bundle, and the cursor

`SMap` and `Vt.stick`: the scroll region, both charset designations, the shift
state and which screen is current — the restored fields whose proof cannot step
over the repaint, which `restore` installs (`restore_sticky_any`) and the hand-back resets
(`leave_canonical_all`) — plus the receiver-quantified cursor claim. -/

namespace Terminal.Render

open Terminal.Vt

/-! ## The sticky fields, restored: region, charsets, screen

The last group of restored fields, and the one whose emitters are *not* all in the
tail: the scroll region is set before the title, and the screen switch is set in
the middle of the repaint. So unlike the modes and the pen, these claims cannot
step over `gridAnsi` — they have to prove the repaint does not disturb them.

That is what `Vt.stick` buys. It is one bundled projection (the sticky receiver state
of `packages/terminal/Terminal/Proofs/Vt.lean`) rather than four `org_`-style families,
so `print` and `csiDispatch` —
the two operations frames could not cover — are paid for once. Here it gets the
stream layer: `SMap`, the `Quiet` shape with `Modes.origin` replaced by the
bundle, and no `u8need` side condition anywhere (an `ESC` drops a half-decoded
character, and nothing sticky rides on it).

The four transforms are exactly the four things in a restore stream that write a
sticky field: `?1049 h/l`, `CSI t;b r`, `ESC ( x` / `ESC ) x`, and `SO`/`SI`.
Everything else — the whole repaint included — is `SMap id`, but the saves that carry a
parked cursor's character sets (`charsetsAround`), which designate them with the last two and
leave ASCII behind them (`stAscii`), and `?1049 l`, which restores the stash's character sets
(`sput_leave1049`). -/

/-- From a ground parser, `bs` returns to ground and moves the sticky fields by
`f`. No `u8need` hypothesis: the CSI/ESC chunks clear it themselves at their
leading `ESC`, and a text run cannot touch a sticky field whatever is pending. -/
def SMap (f : Sticky → Sticky) (bs : Bytes) : Prop :=
  ∀ v : Vt, v.pstate = .ground → (v.feed bs).pstate = .ground ∧ stick (v.feed bs) = f (stick v)

theorem SMap.comp {f g : Sticky → Sticky} {a b : Bytes} (ha : SMap f a) (hb : SMap g b) :
    SMap (fun s => g (f s)) (a ++ b) := by
  intro v hg
  rw [feed_append]
  obtain ⟨h1, h2⟩ := ha v hg
  obtain ⟨h3, h4⟩ := hb _ h1
  exact ⟨h3, by rw [h4, h2]⟩

theorem SMap.nil : SMap id [] := fun _ hg => ⟨hg, rfl⟩

theorem SMap.congr {f g : Sticky → Sticky} {bs : Bytes} (h : SMap f bs) (hfg : ∀ s, f s = g s) :
    SMap g bs := by
  intro v hg; obtain ⟨a, b⟩ := h v hg; exact ⟨a, by rw [b, hfg]⟩

theorem SMap.append {a b : Bytes} (ha : SMap id a) (hb : SMap id b) : SMap id (a ++ b) :=
  (ha.comp hb).congr (fun _ => rfl)

theorem SMap.streamPred : StreamPred (SMap id) := ⟨SMap.nil, fun ha hb => SMap.append ha hb⟩

theorem SMap.ite {c : Prop} [Decidable c] {f g : Sticky → Sticky} {a b : Bytes} (ha : c → SMap f a)
    (hb : ¬c → SMap g b) : SMap (if c then f else g) (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact ha h
  · rw [ite_eq_right h, ite_eq_right h]; exact hb h

/-- **A text run cannot move a sticky field.** True here and false for `Keeps` —
printable bytes are exactly what writes cells — and the two excluded bytes are
`SO`/`SI`, which is why the shift state needs an emitter of its own. -/
theorem smap_ground_run :
    ∀ (bs : Bytes) (v : Vt),
      v.pstate = .ground →
        (∀ b ∈ bs, b ≠ 0x1B ∧ b ≠ 0x0E ∧ b ≠ 0x0F) →
        (v.feed bs).pstate = .ground ∧ stick (v.feed bs) = stick v
  | [], _, hg, _ => ⟨hg, rfl⟩
  | x :: xs, v, hg, h => by
    rw [feed_cons]
    obtain ⟨h1, h2, h3⟩ := h x (by simp)
    obtain ⟨hp, hs⟩ := smap_ground_run xs _ (ground_step x hg h1) (fun b hb => h b (by simp [hb]))
    exact ⟨hp, hs.trans (stick_step_of_ground x hg h2 h3)⟩

theorem SMap.text {bs : Bytes} (h : ∀ b ∈ bs, b ≠ 0x1B ∧ b ≠ 0x0E ∧ b ≠ 0x0F) : SMap id bs :=
  fun v hg => smap_ground_run bs v hg h

/-- Scrubbed glyph bytes are ≥ 0x20, so they are none of the three. -/
theorem smap_utf8s (cs : List Char) : SMap id (utf8s cs) :=
  SMap.text
    (fun b hb => by
      obtain ⟨hge, -⟩ := utf8s_no_ctl cs b hb
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;>
        (rw [he] at hge; exact absurd hge (by decide)))

theorem smap_utf8_safe (ch : Char) : SMap id (utf8 (safeChar ch)) :=
  SMap.text
    (fun b hb => by
      obtain ⟨hge, -⟩ := utf8_no_ctl (safeChar ch) (safeChar_ge ch).1 (safeChar_ge ch).2 b hb
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;>
        (rw [he] at hge; exact absurd hge (by decide)))

theorem smap_cellText (c : Cell) : SMap id (cellText c) := by
  unfold cellText
  exact (smap_utf8_safe _).append (smap_utf8s c.marks)

theorem smap_crlf : SMap id [0x0D, 0x0A] := SMap.text (by decide)

/-! ### The CSI and ESC walks at the sticky projection -/

theorem stick_csi_open {v : Vt} (hg : v.pstate = .ground) :
    (v.feed [0x1B, 0x5B]).pstate = .csi {} ∧
      (v.feed [0x1B, 0x5B]).u8need = 0 ∧ stick (v.feed [0x1B, 0x5B]) = stick v := by
  rw [show v.feed [(0x1B : UInt8), 0x5B] = (v.step 0x1B).step 0x5B from by simp [Vt.feed]]
  have he : (v.step 0x1B).pstate = .esc := esc_step hg
  refine ⟨csi_open_step he, uz_step 0x5B (by decide) (uz_step_esc v), ?_⟩
  exact
    (stick_step_of_esc 0x5B he (by decide)).trans
      (stick_step_of_ground 0x1B hg (by decide) (by decide))

/-- A marker-free `CSI … <final>` whose dispatch is transparent to the bundle. -/
theorem smap_id_csi_seq (params : Bytes) (final : UInt8) (hp : ParamBytes params)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hst : ∀ (w : Vt) (t : CsiState), stick (w.csiDispatch t final) = stick w) :
    SMap id (csiB ++ params ++ [final]) := by
  intro v hg
  rw [show (csiB ++ params ++ [final] : Bytes) = [0x1B, 0x5B] ++ (params ++ [final]) from by
      unfold csiB; simp]
  rw [feed_append]
  obtain ⟨hc, hcu, hcs⟩ := stick_csi_open hg
  obtain ⟨ht, hp', -⟩ := csi_tail_proj psBlind_stick params final hp h1 h2 hst hc hcu rfl
  exact
    ⟨hp', by
      rw [ht, hcs]; rfl⟩

theorem smap_id_sgrOf (codes : List Nat) : SMap id (sgrOf codes) := by
  exact
    smap_id_csi_seq _ 0x6D (paramBytes_joinSemi codes) (by decide) (by decide)
      (fun w t => stick_csiDispatch_sgr w t)

theorem smap_id_sgrColorSeq (c : Color) (isFg : Bool) : SMap id (sgrColorSeq c isFg) := by
  unfold sgrColorSeq
  split
  · exact SMap.nil
  · exact smap_id_sgrOf _

theorem smap_id_penSgr (p : Pen) : SMap id (penSgr p) := by
  unfold penSgr
  exact ((smap_id_sgrOf _).append (smap_id_sgrColorSeq _ _)).append (smap_id_sgrColorSeq _ _)

theorem smap_id_cup (a b : Nat) : SMap id (csiNum2 a b 0x48) := by
  rw [show csiNum2 a b 0x48 = csiB ++ (digits a ++ [0x3B] ++ digits b) ++ [0x48] from by
      simp [csiNum2]]
  exact
    smap_id_csi_seq _ 0x48
      (((paramBytes_digits a).append
            (ParamBytes.cons (by decide) (by decide) ParamBytes.nil)).append
        (paramBytes_digits b))
      (by decide) (by decide) (fun w t => stick_csiDispatch_cup w t)

theorem smap_id_home : SMap id (csiB ++ [0x48] : Bytes) := by
  rw [show (csiB ++ [0x48] : Bytes) = csiB ++ [] ++ [0x48] from by simp]
  exact
    smap_id_csi_seq [] 0x48 ParamBytes.nil (by decide) (by decide)
      (fun w t => stick_csiDispatch_cup w t)

theorem smap_id_cha (n : Nat) : SMap id (csiNum n 0x47) := by
  exact
    smap_id_csi_seq _ 0x47 (paramBytes_digits n) (by decide) (by decide)
      (fun w t => stick_csiDispatch_cha w t)

theorem smap_id_sgrNum (n : Nat) : SMap id (csiNum n 0x6D) := by
  exact
    smap_id_csi_seq _ 0x6D (paramBytes_digits n) (by decide) (by decide)
      (fun w t => stick_csiDispatch_sgr w t)

theorem smap_id_ed (n : Nat) : SMap id (csiNum n 0x4A) := by
  exact
    smap_id_csi_seq _ 0x4A (paramBytes_digits n) (by decide) (by decide)
      (fun w t => stick_csiDispatch_ed w t)

/-- The clean slate moves the cursor and erases cells, and sticks nothing. -/
theorem smap_id_cleanAnsi : SMap id cleanAnsi := by
  unfold cleanAnsi csiPlain
  exact ((smap_id_cup 9999 9999).append (smap_id_ed 1)).append smap_id_home

theorem smap_id_tbc (n : Nat) : SMap id (csiNum n 0x67) := by
  exact
    smap_id_csi_seq _ 0x67 (paramBytes_digits n) (by decide) (by decide)
      (fun w t => stick_csiDispatch_tbc w t)

theorem stick_csiDispatch_ech (v : Vt) (s : CsiState) : stick (v.csiDispatch s 0x58) = stick v := by
  by_cases hi : (s.ignore || !s.takes 0x58) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    show stick (v.eraseChars (s.arg 0 1)).clearPending = stick v
    rfl

theorem smap_id_ech (n : Nat) : SMap id (csiNum n 0x58) :=
  smap_id_csi_seq _ 0x58 (paramBytes_digits n) (by decide) (by decide)
    (fun w t => stick_csiDispatch_ech w t)

/-! ### The one-parameter CSI walk, for the sequences whose dispatch is NOT
transparent

`csi_tail_proj` discharges a sequence whose final byte cannot move the projection
whatever the collector holds. The mode sets are the other kind: `SM`/`RM` dispatch
to `setMode`, whose effect depends on the *parameter*. So this walk delivers the
closed collector's contents — marker as emitted, `ignore` clear, single parameter
`n` — and is written once for both markers, where `irm_feed_eq` and `modeSet_feed_eq`
each do it by hand. -/

/-- `arg` from the collector's parameter array, in the two shapes the walks
deliver: one parameter pushed onto nothing, and one pushed onto one. -/
theorem arg_of_one_of {t : CsiState} {n : Nat} {sub : Bool} (d : Nat)
    (h : t.params = (#[] : Array (Nat × Bool)).push (n, sub)) :
    t.arg 0 d = if n = 0 then d else n := by
  unfold CsiState.arg
  rw [h]
  cases n <;> simp

theorem arg_of_two_of {t : CsiState} {a b : Nat} {sa sb : Bool} (d : Nat)
    (h : t.params = (#[(a, sa)] : Array (Nat × Bool)).push (b, sb)) :
    (t.arg 0 d = if a = 0 then d else a) ∧ (t.arg 1 d = if b = 0 then d else b) := by
  constructor <;> (unfold CsiState.arg; rw [h])
  · cases a <;> simp
  · cases b <;> simp

theorem stick_csi_marker_step {v : Vt} {s : CsiState} (hg : v.pstate = .csi s) (hu : v.u8need = 0) :
    stick (v.step 0x3F) = stick v := by
  rw [step_of_csi_quiet 0x3F hg hu]
  rfl

theorem stick_priv_open {v : Vt} (hg : v.pstate = .ground) :
    (v.feed [0x1B, 0x5B, 0x3F]).pstate = .csi ({ priv := 0x3F } : CsiState) ∧
      (v.feed [0x1B, 0x5B, 0x3F]).u8need = 0 ∧ stick (v.feed [0x1B, 0x5B, 0x3F]) = stick v := by
  rw [show v.feed [(0x1B : UInt8), 0x5B, 0x3F] = ((v.step 0x1B).step 0x5B).step 0x3F from by
      simp [Vt.feed]]
  have he : (v.step 0x1B).pstate = .esc := esc_step hg
  have hb : ((v.step 0x1B).step 0x5B).pstate = .csi {} := csi_open_step he
  obtain ⟨hm, -⟩ := csi_marker_step hb (by decide)
  rw [CsiState.mark_fresh] at hm
  have hu2 : ((v.step 0x1B).step 0x5B).u8need = 0 := uz_step 0x5B (by decide) (uz_step_esc v)
  refine ⟨hm, uz_step 0x3F (by decide) hu2, ?_⟩
  exact
    ((stick_csi_marker_step hb hu2).trans (stick_step_of_esc 0x5B he (by decide))).trans
      (stick_step_of_ground 0x1B hg (by decide) (by decide))

theorem stick_csi_arg_tail (n : Nat) (final : UInt8) (f : Sticky → Sticky) (hn : 0 < n)
    (hlt : n < 65535) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) {s0 : CsiState} (hs0cur : s0.cur = 0)
    (hs0size : s0.params.size < 30) (hs0int : s0.inter = 0) (hs0ign : s0.ignore = false)
    (hst :
      ∀ (w : Vt) (t : CsiState),
        t.priv = s0.priv →
          t.ignore = false →
          t.params = s0.params.push (n, s0.curSub) → stick (w.csiDispatch t final) = f (stick w))
    {w : Vt} (hm : w.pstate = .csi s0) (hwu : w.u8need = 0) :
    stick (w.feed (digits n ++ [final])) = f (stick w) ∧
      (w.feed (digits n ++ [final])).pstate = .ground := by
  rw [csi_digits_tail_eq n final h1 h2 hm hwu hs0int hs0cur hs0size,
    show min n 65535 = n from by omega]
  exact ⟨hst _ _ rfl hs0ign rfl, rfl⟩

/-- The walk, both markers. `priv` picks `CSI ? <n> <final>` or `CSI <n> <final>`. -/
theorem smap_csi_one_arg (n : Nat) (final : UInt8) (priv : Bool) (f : Sticky → Sticky) (hn : 0 < n)
    (hlt : n < 65535) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hst :
      ∀ (w : Vt) (t : CsiState) (sub : Bool),
        t.priv = (if priv then (0x3F : UInt8) else 0) →
          t.ignore = false → t.params = #[(n, sub)] → stick (w.csiDispatch t final) = f (stick w)) :
    SMap f (if priv then csiPriv n final else csiNum n final) := by
  intro v hg
  cases priv
  · rw [ite_eq_right (by decide),
      show csiNum n final = [0x1B, 0x5B] ++ (digits n ++ [final]) from by simp [csiNum, csiB]]
    rw [feed_append]
    obtain ⟨hc, hcu, hcs⟩ := stick_csi_open hg
    obtain ⟨ht, hp⟩ :=
      stick_csi_arg_tail n final f hn hlt h1 h2 (s0 := ({} : CsiState)) rfl (by decide) rfl rfl
        (fun u t hpv hig hpar =>
          hst u t false
            (by
              rw [hpv]; rfl)
            hig (by simpa using hpar))
        hc hcu
    exact ⟨hp, by rw [ht, hcs]⟩
  · rw [ite_eq_left rfl,
      show csiPriv n final = [0x1B, 0x5B, 0x3F] ++ (digits n ++ [final]) from by
        simp [csiPriv, csiB]]
    rw [feed_append]
    obtain ⟨hc, hcu, hcs⟩ := stick_priv_open hg
    obtain ⟨ht, hp⟩ :=
      stick_csi_arg_tail n final f hn hlt h1 h2 (s0 := ({ priv := 0x3F } : CsiState)) rfl
        (by decide) rfl rfl
        (fun u t hpv hig hpar =>
          hst u t false
            (by
              rw [hpv]; rfl)
            hig (by simpa using hpar))
        hc hcu
    exact ⟨hp, by rw [ht, hcs]⟩

/-- **`?n h`/`l`: the screen-switch modes are the only ones that move a sticky
field**, and `stSetMode` says which. The cursor restores, `?1048 l` and `?1049 l`, restore the
character sets the saved cursor holds, which no sticky field does, and are left out (`hr`);
`smap_leave1049` states the second. -/
theorem smap_modeSet (n : Nat) (on : Bool) (hn : 0 < n) (hlt : n < 65535)
    (hr : on = false → n ≠ 1048 ∧ n ≠ 1049 := by decide) :
    SMap (stSetMode n on) (modeSet n on) := by
  have key :
    ∀ (w : Vt) (t : CsiState) (sub : Bool),
      t.priv = (0x3F : UInt8) →
        t.ignore = false →
        t.params = #[(n, sub)] →
        stick (w.csiDispatch t (if on then 0x68 else 0x6C)) = stSetMode n on (stick w) := by
    intro w t sub hpv hig hpar
    have hpb : (t.priv == 0x3F) = true := by
      rw [hpv]; rfl
    cases on
    · rw [show (if (false : Bool) then (0x68 : UInt8) else 0x6C) = 0x6C from rfl,
        csiDispatch_rm_one w t n sub hig hpar (CsiState.takes_mode (.inr hpv) (.inr rfl)), hpb]
      exact stick_setMode w n false hr
    · rw [show (if (true : Bool) then (0x68 : UInt8) else 0x6C) = 0x68 from rfl,
        csiDispatch_sm_one w t n sub hig hpar (CsiState.takes_mode (.inr hpv) (.inl rfl)), hpb]
      exact stick_setMode w n true hr
  have h :=
    smap_csi_one_arg n (if on then 0x68 else 0x6C) true (stSetMode n on) hn hlt
      (by cases on <;> decide) (by cases on <;> decide)
      (fun w t sub hpv hig hpar => key w t sub (by simpa using hpv) hig hpar)
  rw [ite_eq_left rfl] at h
  exact h

/-- `?1049 l` after the parameter's collector opened: the screen moves as `stAlt false` moves it,
keeping the region, and the character sets are the stash's, which no sticky field holds. -/
theorem stick_leave1049_tail {w : Vt} (hm : w.pstate = .csi ({ priv := 0x3F } : CsiState))
    (hwu : w.u8need = 0) :
    ∃ g0 g1 so : Bool,
      stick (w.feed (digits 1049 ++ [0x6C])) =
          { stAlt false (stick w) with
            g0, g1, so } ∧
        (w.feed (digits 1049 ++ [0x6C])).pstate = .ground := by
  rw [csi_digits_tail_eq 1049 0x6C (by decide) (by decide) hm hwu rfl rfl (by decide),
    show min 1049 65535 = 1049 from rfl]
  dsimp only
  rw [csiDispatch_rm_one _ _ 1049 false rfl rfl (CsiState.takes_mode (.inr rfl) (.inr rfl))]
  obtain ⟨g0, g1, so, h⟩ :=
    stick_leaveAlt_restore
      { w with
        pstate :=
          .csi
            { ({ priv := 0x3F } : CsiState) with
              cur := 1049, haveCur := true } }
  exact ⟨g0, g1, so, h, rfl⟩

/-- **`?1049 l` leaves the alternate screen and restores the stash's character sets**: from
ground, the region and the screen move as `stAlt false` moves them, and the character sets are
the stash's, which no sticky field holds. -/
theorem smap_leave1049 {v : Vt} (hg : v.pstate = .ground) :
    ∃ g0 g1 so : Bool,
      (v.feed (modeSet 1049 false)).pstate = .ground ∧
        stick (v.feed (modeSet 1049 false)) =
          { stAlt false (stick v) with
            g0, g1, so } := by
  rw [show modeSet 1049 false = [0x1B, 0x5B, 0x3F] ++ (digits 1049 ++ [0x6C]) from by
      simp [modeSet, csiPriv, csiB],
    feed_append]
  obtain ⟨hc, hcu, hcs⟩ := stick_priv_open hg
  obtain ⟨g0, g1, so, h, hp⟩ := stick_leave1049_tail hc hcu
  exact ⟨g0, g1, so, hp, by rw [h, hcs]⟩

/-- IRM is a *non*-private `CSI 4 h/l`, so its `setMode` cannot reach a screen
switch at all. -/
theorem smap_id_irm (on : Bool) : SMap id (csiNum 4 (if on then 0x68 else 0x6C)) := by
  have h :=
    smap_csi_one_arg 4 (if on then 0x68 else 0x6C) false id (by decide) (by decide)
      (by cases on <;> decide) (by cases on <;> decide)
      (fun w t sub hpv hig hpar => by
        cases on
        · rw [show (if (false : Bool) then (0x68 : UInt8) else 0x6C) = 0x6C from rfl,
            csiDispatch_rm_one w t 4 sub hig hpar
              (CsiState.takes_mode (.inl (by simpa using hpv)) (.inr rfl)),
            show (t.priv == 0x3F) = false from by
              rw [show t.priv = 0 from by simpa using hpv]; rfl]
          exact stick_setMode_plain w _ _
        · rw [show (if (true : Bool) then (0x68 : UInt8) else 0x6C) = 0x68 from rfl,
            csiDispatch_sm_one w t 4 sub hig hpar
              (CsiState.takes_mode (.inl (by simpa using hpv)) (.inl rfl)),
            show (t.priv == 0x3F) = false from by
              rw [show t.priv = 0 from by simpa using hpv]; rfl]
          exact stick_setMode_plain w _ _)
  rw [ite_eq_right (by decide)] at h
  exact h

/-- The reset form, stated literally: both the prologue and the hand-back emit
`CSI 4 l`, and a chain of `sput_step`s has to match the emitter's bytes
syntactically. -/
theorem smap_id_irm_reset : SMap id (csiNum 4 0x6C) := smap_id_irm false

/-- `ESC <final>` for the two-byte sequences the emitters use — DECSC, HTS, the
keypad pair, and `ST`. None writes a sticky field; `RIS` (`ESC c`), which would,
is not among them. -/
theorem smap_id_escSeq (b : UInt8) (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x48 ∨ b = 0x3E ∨ b = 0x5C) :
    SMap id (escSeq b) := by
  intro v hg
  refine ⟨ends_escSeq b hb v hg, ?_⟩
  rw [show escSeq b = [0x1B, b] from rfl,
    show v.feed [(0x1B : UInt8), b] = (v.step 0x1B).step b from by simp [Vt.feed]]
  have he : (v.step 0x1B).pstate = .esc := esc_step hg
  exact
    (stick_step_of_esc b he (by rcases hb with h | h | h | h | h <;> rw [h] <;> decide)).trans
      (stick_step_of_ground 0x1B hg (by decide) (by decide))

/-- A marked write with `<`, `=` or `>`, the keyboard quiet among them, writes no sticky field: its
leading `ESC` ends a character half decoded, printing U+FFFD, and the rest does what DEL does. -/
theorem smap_id_marked {k : UInt8} (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3E) (ps : List Nat) {final : UInt8}
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) : SMap id (Write.marked k ps final).bytes := by
  intro v hg
  have hg' : (v.abortUtf8 0x1B).pstate = .ground := (ps_abortUtf8 v 0x1B).trans hg
  have hlead :
    v.feed (Write.marked k ps final).bytes =
      (v.abortUtf8 0x1B).feed (Write.marked k ps final).bytes := by
    simp only [Write.bytes, List.cons_append, feed_cons, step_esc_eq hg]
  rw [hlead, Vt.Marked.feed_marked hg' (un_abortUtf8_esc v) hk1 hk2 ps h1 h2]
  exact ⟨hg', stick_abortUtf8 v 0x1B⟩

/-- xterm's modifyOtherKeys reset writes no sticky field (`smap_id_marked`). -/
theorem smap_id_reset : SMap id Keys.reset.bytes :=
  smap_id_marked (k := 0x3E) (final := 0x6D) (by decide) (by decide) [4] (by decide) (by decide)

/-- The pop of kitty's keyboard flags writes no sticky field (`smap_id_marked`). -/
theorem smap_id_pop : SMap id Keys.pop.bytes :=
  smap_id_marked (k := 0x3C) (final := 0x75) (by decide) (by decide) [99] (by decide) (by decide)

/-- A run of non-ESC, non-BEL bytes fed from an OSC state stays there and cannot
move a sticky field — the shape `fixes_osc` walks for any projection. -/
theorem stick_osc_run :
    ∀ (bs : Bytes) {v : Vt} {acc : Array UInt8},
      v.pstate = .osc acc false →
        (∀ b ∈ bs, b ≠ 0x1B ∧ b ≠ 0x07 ∧ b ≠ 0x18 ∧ b ≠ 0x1A) → stick (v.feed bs) = stick v
  | [], _, _, _, _ => rfl
  | x :: xs, v, acc, hg, h => by
    rw [feed_cons]
    obtain ⟨h1, h2, h3, h4⟩ := h x (by simp)
    obtain ⟨acc', hs⟩ := osc_accum_step x hg h1 h2 h3 h4
    exact
      (stick_osc_run xs hs (fun b hb => h b (by simp [hb]))).trans (stick_step_of_osc x hg nofun)

/-- The OSC title: everything from `ESC ]` to the `BEL` runs in a string state,
where no byte reaches a sticky field. -/
theorem smap_id_titleAnsi (v : Vt) : SMap id (titleAnsi v) := by
  intro g hg
  refine ⟨ends_titleAnsi v g hg, ?_⟩
  unfold titleAnsi
  rw [show
      (escB ++ [0x5D, 0x32, 0x3B] ++ utf8s v.title.toList ++ [0x07] : Bytes) =
        0x1B :: 0x5D :: 0x32 :: 0x3B :: (utf8s v.title.toList ++ [0x07])
      from by simp [escB]]
  rw [feed_cons, feed_cons, feed_cons, feed_cons]
  have he : (g.step 0x1B).pstate = .esc := esc_step hg
  have ho : ((g.step 0x1B).step 0x5D).pstate = .osc #[] false := osc_open_step he
  obtain ⟨acc2, ho2⟩ := osc_accum_step 0x32 ho (by decide) (by decide) (by decide) (by decide)
  obtain ⟨acc3, ho3⟩ := osc_accum_step 0x3B ho2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨acc4, ho4⟩ := osc_accum_feed (utf8s v.title.toList) ho3 (utf8s_no_esc_bel _)
  rw [show
      ∀ (u : Vt),
        u.feed (utf8s v.title.toList ++ [0x07]) = (u.feed (utf8s v.title.toList)).feed [0x07]
      from fun u => by simp [Vt.feed, List.foldl_append]]
  rw [show ∀ (u : Vt), u.feed [(0x07 : UInt8)] = u.step 0x07 from fun _ => rfl]
  rw [stick_step_of_osc 0x07 ho4 nofun,
    stick_osc_run (utf8s v.title.toList) ho3 (utf8s_no_esc_bel _), stick_step_of_osc 0x3B ho2 nofun,
    stick_step_of_osc 0x32 ho nofun, stick_step_of_esc 0x5D he (by decide),
    stick_step_of_ground 0x1B hg (by decide) (by decide)]
  rfl

/-! ### `CSI a ; b r` — the scroll-region setter, the only two-parameter walk -/

/-- `CSI a ;` — the collector after `;` closes the first parameter. The second
stage is `stick_csi_arg_tail` again, with a one-element collector, rather than a
second copy of the digit walk. -/
theorem stick_csi_semi_open (a : Nat) (halt : a < 65535) {g : Vt}
    (hg : g.pstate = .csi ({} : CsiState)) (hgu : g.u8need = 0) :
    ∃ sB : CsiState,
      (g.feed (digits a ++ [0x3B])).pstate = .csi sB ∧
        sB.cur = 0 ∧
        sB.haveCur = false ∧
        sB.params = #[(a, false)] ∧
        sB.curSub = false ∧
        sB.inter = 0 ∧
        sB.ignore = false ∧
        sB.priv = 0 ∧
        (g.feed (digits a ++ [0x3B])).u8need = 0 ∧
        stick (g.feed (digits a ++ [0x3B])) = stick g := by
  obtain ⟨sa, hfA, -⟩ := csi_param_run_inter (digits a) hg hgu (paramBytes_digits a)
  obtain ⟨sa', hpsA, hcurA, hhaveA, hparA, hintA, hignA, hsubA, hprivA⟩ :=
    csi_digits_value a hg rfl rfl
  have hsA : sa = sa' :=
    PState.csi.inj ((by rw [hfA] : (g.feed (digits a)).pstate = .csi sa).symm.trans hpsA)
  have hfeed : g.feed (digits a ++ [0x3B]) = { g with pstate := .csi (csiPush sa false) } := by
    rw [show ∀ (u : Vt), u.feed (digits a ++ [0x3B]) = (u.feed (digits a)).step 0x3B from fun u =>
        by simp [Vt.feed, List.foldl_append],
      hfA, step_of_csi_quiet 0x3B (v := { g with pstate := .csi sa }) rfl (by rw [hgu])]
    have e :
      Vt.stepCsi { g with pstate := .csi sa } sa 0x3B =
        { g with pstate := .csi (csiPush sa false) } := by
      show { g with pstate := .csi (csiPush sa false).late } = _
      rw [CsiState.late_push
          (by
            rw [hsA]; exact hintA)]
    rw [e]
    exact settle_of_ps _ (by simp)
  have hpush :
    csiPush sa false =
      { sa with
        params := sa.params.push (min sa.cur 65535, sa.curSub), cur := 0, curSub := false,
        haveCur := false } := by
    exact
      csiPush_of_lt sa false
        (by
          rw [hsA, hparA]; decide)
  refine
    ⟨csiPush sa false, by rw [hfeed], by rw [hpush], by rw [hpush], ?_, by rw [hpush], ?_, ?_, ?_,
      by
      rw [hfeed]; exact hgu, by
      rw [hfeed]; rfl⟩
  · rw [hpush]
    show sa.params.push (min sa.cur 65535, sa.curSub) = #[(a, false)]
    rw [hsA, hparA, hcurA, hsubA, show min (min a 65535) 65535 = a from by omega]
    rfl
  · rw [hpush]; show sa.inter = 0; rw [hsA]; exact hintA
  · rw [hpush]; show sa.ignore = false; rw [hsA]; exact hignA
  · rw [hpush]; show sa.priv = 0; rw [hsA]; exact hprivA

theorem smap_stbm (a b : Nat) (ha : 0 < a) (hb : 0 < b) (halt : a < 65535) (hblt : b < 65535) :
    SMap (fun s => stStbm (a - 1) (min b s.rows - 1) s) (csiNum2 a b 0x72) := by
  intro v hg
  rw [show csiNum2 a b 0x72 = [0x1B, 0x5B] ++ ((digits a ++ [0x3B]) ++ (digits b ++ [0x72])) from by
      simp [csiNum2, csiB, List.append_assoc]]
  rw [feed_append, feed_append]
  obtain ⟨hc, hcu, hcs⟩ := stick_csi_open hg
  obtain ⟨sB, hpB, hcurB, -, hparB, hsubB, hintB, hignB, hprivB, huB, hsB⟩ :=
    stick_csi_semi_open a halt hc hcu
  obtain ⟨ht, hp⟩ :=
    stick_csi_arg_tail b 0x72 (fun s => stStbm (a - 1) (min b s.rows - 1) s) hb hblt (by decide)
      (by decide) hcurB
      (by
        rw [hparB]; simp)
      hintB hignB
      (fun u t hpv hig hpar => by
        have hpar' : t.params = (#[(a, false)] : Array (Nat × Bool)).push (b, false) := by
          rw [hpar, hparB, hsubB]
        have hpv0 : t.priv = 0 := by
          rw [hpv]; exact hprivB
        show stick (u.csiDispatch t 0x72) = stStbm (a - 1) (min b (stick u).rows - 1) (stick u)
        rw [stick_csiDispatch_stbm u t hig hpv0, (arg_of_two_of 1 hpar').1,
          (arg_of_two_of u.rows hpar').2, ite_eq_right (by omega), ite_eq_right (by omega),
          stick_rows])
      hpB huB
  exact ⟨hp, by rw [ht, hsB, hcs]⟩

/-! ### The charset designations and the shift state -/

theorem smap_charset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x) (hhi : x ≤ 0x7E) :
    SMap (stCharset i x) (escCharset i x) := by
  intro v hg
  refine ⟨ends_escCharset i x hi hlo hhi v hg, ?_⟩
  rw [show escCharset i x = [0x1B] ++ [i, x] from rfl,
    show ∀ (w : Vt), w.feed ([0x1B] ++ [i, x]) = ((w.step 0x1B).step i).step x from fun w => by
      simp [Vt.feed]]
  have he : (v.step 0x1B).pstate = .esc := esc_step hg
  have hu1 : (v.step 0x1B).u8need = 0 := uz_step_esc v
  have hint : ((v.step 0x1B).step i).pstate = .escInter i := by
    rw [step_of_esc_quiet i he hu1]
    unfold Vt.stepEsc
    rcases hi with h | h <;> subst h <;> rfl
  rw [stick_step_of_escInter x hint hlo hhi,
    stick_step_of_esc i he (by rcases hi with h | h <;> rw [h] <;> decide),
    stick_step_of_ground 0x1B hg (by decide) (by decide)]

theorem smap_si : SMap (fun s => { s with so := false }) [0x0F] := by
  intro v hg
  rw [show v.feed [(0x0F : UInt8)] = v.step 0x0F from rfl]
  exact ⟨ground_step 0x0F hg (by decide), stick_step_si hg⟩

theorem smap_so : SMap (fun s => { s with so := true }) [0x0E] := by
  intro v hg
  rw [show v.feed [(0x0E : UInt8)] = v.step 0x0E from rfl]
  exact ⟨ground_step 0x0E hg (by decide), stick_step_so hg⟩

/-! ### The repaint preserves every sticky field

The rung the modes and pen claims did not need: the region, the charsets, the
shift state and the screen selection all have their emitters *around* the paint,
so these claims have to walk through `gridAnsi` rather than step over it. Printing
reads the charsets (translation) and the screen selection (scrollback eligibility)
and writes neither, which is `stick_print`. -/

theorem smap_id_rowAnsi (row : Row) (p : Pen) : SMap id (rowAnsi row p).1 :=
  SMap.streamPred.rowAnsi smap_id_penSgr smap_utf8_safe smap_utf8s row p

theorem smap_id_heldAnsi (row : Row) (p : Pen) : SMap id (heldAnsi row p).1 :=
  SMap.streamPred.heldAnsi smap_id_cha smap_id_penSgr smap_cellText row p

theorem smap_id_rowPaint (row : Row) (p : Pen) : SMap id (rowPaint row p).1 :=
  SMap.streamPred.rowPaint smap_id_penSgr smap_utf8_safe smap_utf8s smap_id_cha row p

theorem smap_id_gridAnsi (grid : Array Row) : SMap id (gridAnsi grid) :=
  SMap.streamPred.gridAnsi (smap_id_sgrNum 0) smap_id_home smap_crlf smap_id_rowPaint grid

theorem smap_id_historyPaint (ls : List (Row × End)) :
    SMap id (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint ls {})) :=
  SMap.streamPred.historyPaint (smap_id_sgrNum 0) smap_id_home smap_crlf smap_id_rowPaint ls

/-! ### The remaining constructs -/

theorem smap_id_cursorAnsi (v : Vt) : SMap id (cursorAnsi v) :=
  SMap.streamPred.cursorAnsi smap_id_cup v

theorem smap_id_tabsAnsi (v : Vt) : SMap id (tabsAnsi v) :=
  SMap.streamPred.tabsAnsi (smap_id_tbc 3) smap_id_cha (smap_id_escSeq 0x48 (by decide)) v

/-- A mode number other than the three screen switches leaves the sticky bundle alone. -/
theorem stSetMode_of_not_screen {n : Nat} (on : Bool) (s : Sticky)
    (h : (n == 47 || n == 1047 || n == 1049) = false := by decide) : stSetMode n on s = s := by
  simp [stSetMode, h]

/-- One of the three screen-switch mode numbers applies the screen switch. -/
theorem stSetMode_of_screen {n : Nat} (on : Bool) (s : Sticky)
    (h : (n == 47 || n == 1047 || n == 1049) = true := by decide) :
    stSetMode n on s = stAlt on s := by simp [stSetMode, h]

/-- **A private mode emit that is not a screen switch moves no sticky field.** `stSetMode`'s only
non-identity case is 47/1047/1049, and `?1048 l` restores the saved cursor's character sets, so
naming the four exclusions is the whole content. `smap_id_modesAnsi` and the scrollback stage's
`?6l`/`?7h` use it. -/
theorem smap_id_modeSet_safe (n : Nat) (on : Bool) (hn : 0 < n) (hlt : n < 65535) (h47 : n ≠ 47)
    (h1047 : n ≠ 1047) (h1048 : n ≠ 1048) (h1049 : n ≠ 1049) : SMap id (modeSet n on) :=
  (smap_modeSet n on hn hlt (fun _ => ⟨h1048, h1049⟩)).congr fun s =>
    stSetMode_of_not_screen on s (by simp [h47, h1047, h1049])

theorem smap_id_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) :
    SMap id (pendingAnsi cols grid cur row pen) :=
  SMap.streamPred.pendingAnsi smap_id_cup smap_id_penSgr smap_cellText
    (fun on =>
      smap_id_modeSet_safe 7 on (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))
    cols grid cur row pen

theorem smap_id_parkAnsi (cols : Nat) (grid : Array Row) (sv : Saved) :
    SMap id (parkAnsi cols grid sv) :=
  SMap.streamPred.parkAnsi
    (smap_id_modeSet_safe 6 true (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    smap_id_penSgr smap_id_cup smap_id_pendingAnsi cols grid sv

theorem smap_id_originOffAnsi (sv : Saved) : SMap id (originOffAnsi sv) :=
  SMap.streamPred.originOffAnsi
    (smap_id_modeSet_safe 6 false (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    sv

/-- A save that carries a parked cursor's character sets (`charsetsAround`) leaves both sets
ASCII and G0 shifted in when it designated the cursor's, and the sets as they were otherwise. -/
def stAscii (c : Bool) (s : Sticky) : Sticky :=
  if c then
    { s with
      g0 := false, g1 := false, so := false }
  else s

/-- `stAscii` leaves the sets a receiver that already holds ASCII, G0 shifted in, holds. -/
theorem stAscii_of {c : Bool} {s : Sticky} (h0 : s.g0 = false) (h1 : s.g1 = false)
    (hso : s.so = false) : stAscii c s = s := by
  unfold stAscii
  split
  · obtain ⟨r, t, b, g0, g1, so, a⟩ := s
    simp only at h0 h1 hso
    subst h0 h1 hso
    rfl
  · rfl

/-- **The character sets around a save** (`charsetsAround`): the parked cursor's sets are
designated and shifted before the save, and ASCII with G0 shifted in after it, when they are
not ASCII. `hf` asks the save's own transform to leave the character sets alone, as `ESC 7` and
`?1049 h` do. -/
theorem smap_charsetsAround (s : Saved) {save : Bytes} {f : Sticky → Sticky} (h : SMap f save)
    (hf :
      ∀ (t : Sticky) (a b c : Bool),
        f
            { t with
              g0 := a, g1 := b, so := c } =
          { f t with
            g0 := a, g1 := b, so := c }) :
    SMap (fun t => stAscii (s.g0Line || s.g1Line || s.shiftOut) (f t)) (charsetsAround s save) := by
  unfold charsetsAround
  by_cases hc : (s.g0Line || s.g1Line || s.shiftOut) = true
  · rw [ite_eq_left hc]
    have hd0 :
      SMap (fun t => { t with g0 := s.g0Line || t.g0 })
        (if s.g0Line then escCharset 0x28 0x30 else []) := by
      by_cases h0 : s.g0Line = true
      · rw [ite_eq_left h0]
        exact
          (smap_charset 0x28 0x30 (Or.inl rfl) (by decide) (by decide)).congr
            (fun t => by simp [stCharset, h0])
      · rw [ite_eq_right h0]
        exact SMap.nil.congr (fun t => by simp [show s.g0Line = false from by simpa using h0])
    have hd1 :
      SMap (fun t => { t with g1 := s.g1Line || t.g1 })
        (if s.g1Line then escCharset 0x29 0x30 else []) := by
      by_cases h1 : s.g1Line = true
      · rw [ite_eq_left h1]
        exact
          (smap_charset 0x29 0x30 (Or.inr rfl) (by decide) (by decide)).congr
            (fun t => by simp [stCharset, h1])
      · rw [ite_eq_right h1]
        exact SMap.nil.congr (fun t => by simp [show s.g1Line = false from by simpa using h1])
    have hd2 :
      SMap (fun t => { t with so := s.shiftOut || t.so }) (if s.shiftOut then [0x0E] else []) := by
      by_cases h2 : s.shiftOut = true
      · rw [ite_eq_left h2]
        exact smap_so.congr (fun t => by simp [h2])
      · rw [ite_eq_right h2]
        exact SMap.nil.congr (fun t => by simp [show s.shiftOut = false from by simpa using h2])
    refine
      ((((((hd0.comp hd1).comp hd2).comp h).comp
                    (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
                (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
            smap_si).congr
        (fun t => ?_)
    have e := hf t (s.g0Line || t.g0) (s.g1Line || t.g1) (s.shiftOut || t.so)
    dsimp only at e ⊢
    rw [e, hc]
    simp [stAscii, stCharset]
  · rw [ite_eq_right hc]
    exact
      h.congr
        (fun t => by
          simp [stAscii, show (s.g0Line || s.g1Line || s.shiftOut) = false from by simpa using hc])

theorem smap_id_heldEraseAnsi (row : Row) (y : Nat) : SMap id (heldEraseAnsi row y) :=
  SMap.streamPred.heldEraseAnsi smap_id_cup (smap_id_ech 2) row y

/-- **A cursor slot moves no sticky field but the character sets**, which its save leaves ASCII
with G0 shifted in when it designated the slot's (`stAscii`). -/
theorem smap_slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) {save : Bytes}
    {f : Sticky → Sticky} (h : SMap f save)
    (hf :
      ∀ (t : Sticky) (a b c : Bool),
        f
            { t with
              g0 := a, g1 := b, so := c } =
          { f t with
            g0 := a, g1 := b, so := c }) :
    SMap (fun t => stAscii (s.g0Line || s.g1Line || s.shiftOut) (f t))
      (slotAnsi cols grid s save) := by
  unfold slotAnsi
  dsimp only
  split
  · exact
      (((((((smap_id_heldEraseAnsi _ _).comp (smap_id_parkAnsi _ _ _)).comp
                        (smap_charsetsAround s h hf)).comp
                    (smap_id_originOffAnsi _)).comp
                (smap_id_cup _ _)).comp
            (smap_id_heldAnsi _ _))).congr
        (fun _ => rfl)
  · exact
      (((smap_id_parkAnsi _ _ _).comp (smap_charsetsAround s h hf)).comp
            (smap_id_originOffAnsi _)).congr
        (fun _ => rfl)

/-- **The DECSC slot moves no sticky field but the character sets**, which its save leaves
ASCII with G0 shifted in when it designated the saved cursor's (`stAscii`). -/
theorem smap_savedAnsi (v : Vt) :
    SMap (stAscii (v.saved.g0Line || v.saved.g1Line || v.saved.shiftOut)) (savedAnsi v) := by
  unfold savedAnsi
  exact
    (smap_slotAnsi _ _ v.saved (smap_id_escSeq 0x37 (by decide)) (fun _ _ _ _ => rfl)).congr
      (fun _ => rfl)

/-- Feeding `ESC` in ground is the same as discarding a half-decoded character first: `step`
aborts before it dispatches, and a second abort at `0x1B` is the identity. -/
theorem step_esc_of_abort (u : Vt) (hg : u.pstate = .ground) :
    u.step 0x1B = (u.abortUtf8 0x1B).step 0x1B := step_esc_eq hg

/-- …so a stream that opens with `ESC` may as well be fed to the aborted state. -/
theorem feed_esc_of_abort (u : Vt) (rest : Bytes) (hg : u.pstate = .ground) :
    u.feed (0x1B :: rest) = (u.abortUtf8 0x1B).feed (0x1B :: rest) := by
  simp only [feed_cons]
  rw [step_esc_of_abort u hg]

/-- DECSCUSR sets the cursor's shape and no sticky field, whatever the decoder holds: its leading
`ESC` aborts a partial character first. -/
theorem smap_id_shapeAnsi (k : Fin 7) : SMap id (shapeAnsi k.val) := by
  intro v hg
  have hs : shapeAnsi k.val = 0x1B :: (shapeAnsi k.val).tail := by simp [shapeAnsi, csiB]
  rw [hs, feed_esc_of_abort _ _ hg, ← hs,
    shape_feed_eq k ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc v)]
  exact ⟨(ps_abortUtf8 _ _).trans hg, stick_abortUtf8 v 0x1B⟩

/-- …the hand-back's `CSI 0 SP q` among them. -/
theorem smap_id_shapeAnsi_zero : SMap id (shapeAnsi 0) := smap_id_shapeAnsi 0

/-- Every mode `modesAnsi` replays is one `setMode` cannot turn into a screen
switch — including the mouse field, whose *guard* is what rules 47/1047/1049 out
(the same allowlist that `restore_modes_any` needs) — and the cursor's shape is none. -/
theorem smap_id_modesAnsi (v : Vt) : SMap id (modesAnsi v) :=
  SMap.streamPred.modesAnsi v
    (fun n on h =>
      smap_id_modeSet_safe n on (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun h => by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact
        smap_id_modeSet_safe _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (smap_id_modeSet_safe 6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (smap_id_escSeq 0x3D (by decide)) (smap_id_escSeq 0x3E (by decide)) smap_id_irm
    (smap_id_shapeAnsi _)

/-- **`charsetAnsi` sets both designations absolutely and the shift state
set-only.** The `so` component of the transform reads `s.so`, and that is not an
artefact of the proof: the emitter sends `SO` when the session has G1 shifted in
and *nothing* when it does not, so the claim rests on the prologue's `SI` having
already cleared it — a long-range dependency the theorem now makes visible
instead of leaving to inspection. -/
theorem smap_charsetAnsi (v : Vt) :
    SMap
      (fun s =>
        { s with
          g0 := v.g0Line, g1 := v.g1Line, so := if v.shiftOut then true else s.so })
      (charsetAnsi v) := by
  have h0 :
    SMap (fun s => { s with g0 := v.g0Line })
      (if v.g0Line then escCharset 0x28 0x30 else escCharset 0x28 0x42) := by
    by_cases hc : v.g0Line = true
    · rw [ite_eq_left hc]
      exact
        (smap_charset 0x28 0x30 (Or.inl rfl) (by decide) (by decide)).congr
          (fun s => by simp [stCharset, hc])
    · rw [ite_eq_right hc]
      exact
        (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide)).congr
          (fun s => by simp [stCharset, show v.g0Line = false from by simpa using hc])
  have h1 :
    SMap (fun s => { s with g1 := v.g1Line })
      (if v.g1Line then escCharset 0x29 0x30 else escCharset 0x29 0x42) := by
    by_cases hc : v.g1Line = true
    · rw [ite_eq_left hc]
      exact
        (smap_charset 0x29 0x30 (Or.inr rfl) (by decide) (by decide)).congr
          (fun s => by simp [stCharset, hc])
    · rw [ite_eq_right hc]
      exact
        (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide)).congr
          (fun s => by simp [stCharset, show v.g1Line = false from by simpa using hc])
  have h2 :
    SMap (fun s => { s with so := if v.shiftOut then true else s.so })
      (if v.shiftOut then [0x0E] else []) := by
    by_cases hc : v.shiftOut = true
    · rw [ite_eq_left hc]
      exact smap_so.congr (fun s => by simp [hc])
    · rw [ite_eq_right hc]
      exact SMap.nil.congr (fun s => by simp [show v.shiftOut = false from by simpa using hc])
  unfold charsetAnsi
  exact ((h0.comp h1).comp h2).congr (fun s => rfl)

/-- CUU moves no sticky field. -/
theorem smap_id_cuu (n : Nat) : SMap id (csiNum n 0x41) :=
  smap_id_csi_seq _ 0x41 (paramBytes_digits n) (by decide) (by decide) fun w t => by
    rw [frame_csiDispatch_cuu]; rfl

/-- CUD moves no sticky field. -/
theorem smap_id_cud (n : Nat) : SMap id (csiNum n 0x42) :=
  smap_id_csi_seq _ 0x42 (paramBytes_digits n) (by decide) (by decide) fun w t => by
    rw [frame_csiDispatch_cud]; rfl

/-- CUU or CUD to a row moves no sticky field. -/
theorem smap_id_rowMoveAnsi (a b : Nat) : SMap id (rowMoveAnsi a b) :=
  SMap.streamPred.rowMoveAnsi smap_id_cuu smap_id_cud a b

/-- The re-arm of a pending wrap at the margin, by column, moves no sticky field. -/
theorem smap_id_pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) :
    SMap id (pendingColAnsi cols grid cur pen) :=
  SMap.streamPred.pendingColAnsi smap_id_cha smap_id_penSgr smap_cellText
    (fun on =>
      smap_id_modeSet_safe 7 on (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))
    cols grid cur pen

/-- The move after the DECRC of the anchoring slot leaves the session's character sets and shift
state, whatever the slot held: both of its branches shift in before `charsetAnsi`. -/
theorem smap_outsideMove (v : Vt) :
    SMap
      (fun s =>
        { s with
          g0 := v.g0Line, g1 := v.g1Line, so := v.shiftOut })
      (outsideMove v) := by
  unfold outsideMove outsideFinish
  have hrest :=
    (smap_id_rowMoveAnsi (anchorSlot v).cur.y v.cursor.y).append (smap_id_cha (v.cursor.x + 1))
  have hwrap (on : Bool) :=
    smap_id_modeSet_safe 7 on (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  split
  · have hpend :=
      ((((((((hwrap true).append smap_id_irm_reset).comp
                            (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
                        (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
                    smap_si).comp
                (smap_id_pendingColAnsi v.cols v.grid v.cursor v.pen)).comp
            (hwrap v.modes.wrap)).comp
        (smap_id_irm v.modes.insert))
    exact
      ((hrest.comp hpend).comp (smap_charsetAnsi v)).congr fun s => by
        cases v.shiftOut <;> simp [stCharset]
  · exact
      ((hrest.comp smap_si).comp (smap_charsetAnsi v)).congr fun s => by cases v.shiftOut <;> simp

/-- What the DECRC of the anchoring slot leaves of the sticky fields: the slot's character sets and
shift state. -/
theorem stick_anchored (v w : Vt) :
    stick (anchored v w) =
      { stick w with
        g0 := (anchorFrom v w).g0Line, g1 := (anchorFrom v w).g1Line,
        so := (anchorFrom v w).shiftOut } := rfl

theorem stick_cursorPendingAnsi (v w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0)
    (hs : stick w = stick v) : stick (w.feed (cursorPendingAnsi v)) = stick v := by
  unfold cursorPendingAnsi
  split
  · have hwrap (on : Bool) :=
      smap_id_modeSet_safe 7 on (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    have hstart :=
      ((((hwrap true).append smap_id_irm_reset).comp
                (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide))).comp
            (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide))).comp
        smap_si
    have hpaint :=
      hstart.comp
        (smap_id_pendingAnsi v.cols v.grid v.cursor
          (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen)
    have htail :=
      (((hpaint.comp (hwrap v.modes.wrap)).comp (smap_id_irm v.modes.insert)).comp
            (smap_charsetAnsi v)).comp
        (smap_id_penSgr v.pen)
    have h := (htail w hg).2
    dsimp only [stCharset] at h
    rw [h, hs]
    cases hso : v.shiftOut <;> simp [stick, hso]
  · rw [outsideAnsi_eq]
    split
    · rw [feed_append, anchorAnsi_feed_eq v w hg hu (congrArg Sticky.alt hs), feed_append]
      have hm := smap_outsideMove v (anchored v w) hg
      rw [(smap_id_penSgr v.pen _ hm.1).2, hm.2, stick_anchored, hs]
      rfl
    · exact hs

/-- The flush run moves no sticky field: no ESC, no SO, no SI. -/
theorem smap_id_crlfRun (n : Nat) : SMap id ((List.replicate n crlfB).flatten) :=
  SMap.text (crlfRun_no_esc n)

/-- **The push itself is sticky-transparent** — `ED 3` does not move the region, an
`ED` of any mode is `smap_id_ed`, the paint is generic in the array, and the flush
is text. Named separately from the stage because `scrollback_entry` needs the
parser state at exactly this point: it is where the mode tail's `MMap` picks up. -/
theorem smap_id_sbPush (v : Vt) :
    SMap id
      (if (sbRows v).isEmpty then []
      else
        csiNum 3 0x4A ++
          (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {})) ++
          (List.replicate (v.rows - 1) crlfB).flatten) :=
  (SMap.ite (c := (sbRows v).isEmpty = true) (fun _ => SMap.nil)
        (fun _ =>
          ((smap_id_ed 3).append (smap_id_historyPaint (sbLines v))).append
            (smap_id_crlfRun (v.rows - 1)))).congr
    (fun s => by split <;> rfl)

/-- **The history stage is sticky-transparent.** Nothing in it emits `?1049h`,
`DECSTBM` or a charset designation — which is what keeps `paint_entry`'s region,
charset, shift-state and which-screen conjuncts alive across it, and `SMap`
carries no `u8need` side condition, so those six conjuncts cost one line each in
`scrollback_entry`. -/
theorem smap_id_scrollbackAnsi (v : Vt) : SMap id (scrollbackAnsi v) := by
  unfold scrollbackAnsi
  exact
    SMap.append
      (SMap.append (SMap.append (smap_id_sbPush v) smap_id_irm_reset)
        (smap_id_modeSet_safe 6 false (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)))
      (smap_id_modeSet_safe 7 true (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide))

/-- **The kept alternate screen moves the screen there and back**, and no other sticky field but
the character sets, which the kept slot's save leaves ASCII with G0 shifted in when it designated
the slot's (`stAscii`). -/
theorem smap_keptAnsi (v : Vt) :
    SMap
      (fun s =>
        stAlt false
          (stAscii (v.altSaved.g0Line || v.altSaved.g1Line || v.altSaved.shiftOut) (stAlt true s)))
      (keptAnsi v) := by
  have h47 (on : Bool) : SMap (stAlt on) (modeSet 47 on) :=
    (smap_modeSet 47 on (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)).congr
      (fun s => stSetMode_of_screen on s)
  have hon := h47 true
  rw [show modeSet 47 true = csiPriv 47 0x68 from rfl] at hon
  unfold keptAnsi
  exact
    (((((hon.comp (smap_id_sgrNum 0)).comp smap_id_cleanAnsi).comp (smap_id_gridAnsi _)).comp
              (smap_slotAnsi _ _ v.altSaved (smap_id_escSeq 0x37 (by decide))
                (fun _ _ _ _ => rfl))).comp
          (h47 false)).congr
      (fun _ => rfl)

/-- The sticky transform of `screensAnsi`: on the main screen the kept alternate screen's round
trip, and on the alternate screen the switch, whose save leaves the character sets ASCII when it
designated the stash's. -/
def stScreens : Option (Array Row × Saved) → Saved → Sticky → Sticky
  | none, k => fun s => stAlt false (stAscii (k.g0Line || k.g1Line || k.shiftOut) (stAlt true s))
  | some (_, ms), _ => fun s => stAscii (ms.g0Line || ms.g1Line || ms.shiftOut) (stAlt true s)

/-- The screens, in the middle of the repaint: `screensAnsi` sends `?1049h` only when the
session *is* on the alt screen, and the prologue's `?1049l` is what makes that switch land
(`enterAlt` is a no-op when already there); on the main screen it shows the alternate screen with
`?47h` for its paint and leaves it with `?47l` (`smap_keptAnsi`). The history stage sits ahead of
both branches and is transparent, and so is the pop of the keyboard flags after the switch
(`smap_id_marked`). -/
theorem smap_screensAnsi (v : Vt) : SMap (stScreens v.altGrid v.altSaved) (screensAnsi v) := by
  have h1049 : SMap (stAlt true) (csiPriv 1049 0x68 ++ Keys.pop.bytes) := by
    have h := smap_modeSet 1049 true (by decide) (by decide)
    rw [show modeSet 1049 true = csiPriv 1049 0x68 from rfl] at h
    exact
      (h.comp
            (smap_id_marked (k := 0x3C) (final := 0x75) (by decide) (by decide) [99] (by decide)
              (by decide))).congr
        (fun s => stSetMode_of_screen true s)
  have hf (t : Sticky) (a b c : Bool) :
    stAlt true
        { t with
          g0 := a, g1 := b, so := c } =
      { stAlt true t with
        g0 := a, g1 := b, so := c } := by
    unfold stAlt
    dsimp only
    split <;> rfl
  unfold screensAnsi
  refine ((smap_id_scrollbackAnsi v).comp ?_).congr (fun s => rfl)
  rcases hv : v.altGrid with - | x
  · exact ((smap_keptAnsi v).comp (smap_id_gridAnsi _)).congr (fun s => rfl)
  · obtain ⟨mg, ms⟩ := x
    exact
      ((((((smap_id_gridAnsi mg).append (smap_id_parkAnsi _ _ _)).comp
                    (smap_charsetsAround ms h1049 hf)).comp
                (smap_id_originOffAnsi ms)).comp
            (smap_id_gridAnsi v.grid)).congr
        (fun s => rfl))

/-- From the prologue's sticky state, `screensAnsi` switches to the alternate screen when the
session is on it, and leaves the region whole and the character sets ASCII. -/
theorem stScreens_canonical (a : Option (Array Row × Saved)) (k : Saved) (r : Nat) :
    stScreens a k ⟨r, 0, r - 1, false, false, false, false⟩ =
      ⟨r, 0, r - 1, false, false, false, a.isSome⟩ := by
  rcases a with - | ⟨mg, ms⟩
  · dsimp only [stScreens, stAscii]
    split <;> rfl
  · dsimp only [stScreens, stAscii]
    split <;> rfl

/-- The scroll region. The `[]` branch is the interesting one: it emits nothing,
so the claim there rests on the prologue's `CSI 1 ; rows r` — the second
long-range dependency this section makes visible. -/
theorem smap_regionAnsi (v : Vt) (h1 : v.top + 1 < 65535) (h2 : v.bot + 1 < 65535) :
    SMap
      (if v.top == 0 && v.bot == v.rows - 1 then id
      else fun s => stStbm v.top (min (v.bot + 1) s.rows - 1) s)
      (regionAnsi v) := by
  unfold regionAnsi
  exact
    SMap.ite (fun _ => SMap.nil)
      (fun _ =>
        (smap_stbm (v.top + 1) (v.bot + 1) (by omega) (by omega) h1 h2).congr (fun s => by simp))

/-! ### The claim -/

/-- One rung of the value chain, for a fixed receiver: `a` has left the sticky
state at `x`, `b` maps it by `f`, so `a ++ b` leaves it at `f x`. Values rather
than composed transforms, because a twenty-deep nest of record updates is exactly
what `mmap_modesAnsi` had to stop `rfl` from evaluating. -/
theorem sput_step {w : Vt} {a b : Bytes} {x : Sticky} {f : Sticky → Sticky}
    (ha : (w.feed a).pstate = .ground ∧ stick (w.feed a) = x) (hb : SMap f b) :
    (w.feed (a ++ b)).pstate = .ground ∧ stick (w.feed (a ++ b)) = f x := by
  rw [feed_append]
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb _ h1
  exact ⟨h3, by rw [h4, h2]⟩

/-- …and the normalization that keeps the chain's values small: without it the
twenty applications nest, and every record update duplicates its argument once per
field. -/
theorem sput_congr {w : Vt} {a : Bytes} {x y : Sticky}
    (h : (w.feed a).pstate = .ground ∧ stick (w.feed a) = x) (hxy : x = y) :
    (w.feed a).pstate = .ground ∧ stick (w.feed a) = y := ⟨h.1, h.2.trans hxy⟩

/-- …and the one step whose result is no function of the sticky fields before it: `?1049 l`
restores the stash's character sets (`smap_leave1049`). -/
theorem sput_leave1049 {w : Vt} {a : Bytes} {x : Sticky}
    (ha : (w.feed a).pstate = .ground ∧ stick (w.feed a) = x) :
    ∃ g0 g1 so : Bool,
      (w.feed (a ++ modeSet 1049 false)).pstate = .ground ∧
        stick (w.feed (a ++ modeSet 1049 false)) =
          { stAlt false x with
            g0, g1, so } := by
  obtain ⟨g0, g1, so, hp, hs⟩ := smap_leave1049 ha.1
  rw [feed_append]
  exact ⟨g0, g1, so, hp, by rw [hs, ha.2]⟩

/-- The lead-in cannot change the receiver's **height**, which is all the
prologue's `DECSTBM` needs of it. It *can* change a charset designation — a
receiver caught mid-`ESC (` reads our `ESC` as the designator byte — which is
harmless, since the prologue re-designates both charsets absolutely, and is why
the chain below starts from an unknown sticky value rather than from `stick w`. -/
theorem rows_st_lead (w : Vt) : (w.feed (escSeq 0x5C)).rows = w.rows :=
  congrArg (·.2) (dims_feed_ne_ris (escSeq 0x5C) (by decide))

/-- The end of a hyperlink writes no sticky field: from ground its `ESC` abandons a partial
character, and the rest forgets only REP's character. -/
theorem smap_id_unlink : SMap id Write.unlink.bytes := by
  intro v hg
  rw [show Write.unlink.bytes = (0x1B : UInt8) :: [0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C] from rfl,
    feed_esc_of_abort v _ hg, ←
    show Write.unlink.bytes = (0x1B : UInt8) :: [0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C] from rfl,
    unlink_feed_eq ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc v)]
  exact ⟨(ps_abortUtf8 _ _).trans hg, stick_abortUtf8 v 0x1B⟩

/-- A stream that opens with `ESC` and keeps the sticky fields from a quiet ground parser keeps
them from any ground parser: its `ESC` abandons a partial character first, which writes none. -/
theorem smap_id_of_fixes {bs rest : Bytes} (hbs : bs = 0x1B :: rest) (h : Fixes stick bs) :
    SMap id bs := by
  intro v hg
  obtain ⟨h1, -, h3⟩ := h _ ((ps_abortUtf8 v 0x1B).trans hg) (un_abortUtf8_esc v)
  rw [hbs] at h1 h3 ⊢
  rw [feed_esc_of_abort v rest hg]
  exact ⟨h1, h3.trans (stick_abortUtf8 v 0x1B)⟩

/-- DECST8C writes no sticky field. -/
theorem smap_id_decst8c : SMap id (csiPriv 5 0x57) :=
  smap_id_of_fixes (rest := (csiPriv 5 0x57).tail) (by simp [csiPriv, csiB])
    (fixes_decst8c psBlind_stick)

/-- The reset of a colour writes no sticky field. -/
theorem smap_id_colourReset {c : Nat} (hc : c = 104 ∨ c = 110 ∨ c = 111 ∨ c = 112) :
    SMap id (Write.colourReset c).bytes :=
  smap_id_of_fixes (rest := 0x5D :: (Vt.Ref.dec c ++ [0x1B, 0x5C])) rfl
    (fixes_colourReset psBlind_stick hc)

/-- `CSI 7 SP q` writes no sticky field. -/
theorem smap_id_shape7 : SMap id (shapeAnsi 7) :=
  smap_id_of_fixes (rest := (shapeAnsi 7).tail) (by simp [shapeAnsi, csiB])
    (fixes_shape7 fun _ _ _ => rfl)

/-- The tab stops write no sticky field, whatever the width. -/
theorem smap_id_tabStops (width : Nat) : SMap id ((tabStops width).flatMap Write.bytes) := by
  rw [tabStops_bytes]
  exact
    SMap.append
      (SMap.streamPred.ite (fun _ => SMap.nil) fun _ =>
        SMap.append (smap_id_tbc 3)
          (SMap.streamPred.flatMap fun i =>
            SMap.append (smap_id_cha (i + 1)) (smap_id_escSeq 0x48 (by decide))))
      smap_id_decst8c

/-- **The sticky fields, restored.** For any receiver of the session's height,
`restore` installs the session's scroll region, both charset designations, the
shift state and which screen is current — the last group of restored fields, and
the only one whose proof cannot step over the repaint (the region is set before
the title, and the screen switch in the middle of the paint).

Two hypotheses, on the session's region:

* `hlt : v.top < v.bot` together with `hbot : v.bot < v.rows` is the region
  `DECSTBM` will **accept**. The excluded case is a one-row region: `CSI t ; t r` is
  refused here and on every real terminal, so there is nothing to install and
  nothing to claim.
* `hfits : v.rows < 65535` keeps `DECSTBM`'s parameters off the parser's clamp.

`Good v` gives `hbot` and `hfits` (`botLt`, `rowsLe`), and `hlt` for a session two rows
or more tall (`region`), but they are taken directly: `Good` also asserts things about
the cursor, the saved slot, the scrollback and the CSI accumulator that this proof never
reads, and a hypothesis a proof does not use makes the theorem weaker than it is. -/
theorem restore_sticky_placed (v w : Vt) (hrows : w.rows = v.rows) (hlt : v.top < v.bot)
    (hbot : v.bot < v.rows) (hfits : v.rows < 65535) :
    stick (w.feed (restoreBody v ++ cursorAnsi v)) = stick v := by
  have hpos : 1 ≤ v.rows := by omega
  rw [show
      restoreBody v ++ cursorAnsi v =
        escSeq 0x5C ++ modeSet 69 false ++ modeSet 1049 false ++ Write.unlink.bytes ++
          Keys.reset.bytes ++
          Keys.pop.bytes ++
          csiNum 4 0x6C ++
          modeSet 6 false ++
          modeSet 7 true ++
          csiNum2 1 v.rows 0x72 ++
          escCharset 0x28 0x42 ++
          escCharset 0x29 0x42 ++
          [0x0F] ++
          csiNum 0 0x6D ++
          cleanAnsi ++
          screensAnsi v ++
          savedAnsi v ++
          regionAnsi v ++
          tabsAnsi v ++
          titleAnsi v ++
          modesAnsi v ++
          charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v
      from by simp only [restoreBody, prologueAnsi, lead_eq]]
  -- the lead-in leaves an unknown sticky state, and `?1049l` the stash's character sets; only
  -- the height is known, and the prologue overwrites every other field absolutely
  have h00 :
    (w.feed (escSeq 0x5C)).pstate = .ground ∧
      stick (w.feed (escSeq 0x5C)) = stick (w.feed (escSeq 0x5C)) :=
    ⟨(st_grounds w).1, rfl⟩
  have h0 :=
    sput_congr (sput_step h00 (smap_modeSet 69 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  -- the prologue: `?1049l`, the end of a hyperlink, keyboard quiet, IRM, DECOM, DECAWM, DECSTBM,
  -- both charsets, SI
  obtain ⟨c0, c1, cso, h1''⟩ := sput_leave1049 h0
  obtain ⟨A, hA⟩ :
    ∃ y : Sticky,
      { stAlt false (stick (w.feed (escSeq 0x5C))) with
          g0 := c0, g1 := c1, so := cso } =
        y :=
    ⟨_, rfl⟩
  have hArows : A.rows = v.rows := by
    rw [← hA]
    exact (stAlt_rows false _).trans ((rows_st_lead w).trans hrows)
  have hAalt : A.alt = false := by
    rw [← hA]; exact stAlt_alt false _
  obtain ⟨Ar, At, Ab, Ag0, Ag1, Aso, Aal⟩ := A
  simp only at hArows hAalt
  subst hArows hAalt
  have h1' := sput_congr h1'' hA
  have h1 := sput_congr (sput_step h1' smap_id_unlink) (id_eq _)
  have hq1 := sput_congr (sput_step h1 smap_id_reset) (id_eq _)
  have hq2 := sput_congr (sput_step hq1 smap_id_pop) (id_eq _)
  have h2 := sput_congr (sput_step hq2 smap_id_irm_reset) (id_eq _)
  have h3 :=
    sput_congr (sput_step h2 (smap_modeSet 6 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have h4 :=
    sput_congr (sput_step h3 (smap_modeSet 7 true (by decide) (by decide)))
      (stSetMode_of_not_screen true _)
  have h5 :=
    sput_congr (sput_step h4 (smap_stbm 1 v.rows (by decide) (by omega) (by decide) (by omega)))
      (show
        stStbm (1 - 1) (min v.rows v.rows - 1) (⟨v.rows, At, Ab, Ag0, Ag1, Aso, false⟩ : Sticky) =
          ⟨v.rows, 0, v.rows - 1, Ag0, Ag1, Aso, false⟩
        from by
        rw [Nat.min_self,
          stStbm_of (by omega)
            (show v.rows - 1 < (⟨v.rows, At, Ab, Ag0, Ag1, Aso, false⟩ : Sticky).rows from by
              simp only; omega)])
  have h6 :=
    sput_congr (sput_step h5 (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide)))
      (show
        stCharset 0x28 0x42 (⟨v.rows, 0, v.rows - 1, Ag0, Ag1, Aso, false⟩ : Sticky) =
          ⟨v.rows, 0, v.rows - 1, false, Ag1, Aso, false⟩
        from by
        unfold stCharset; rw [ite_eq_left (by decide)]; rfl)
  have h7 :=
    sput_congr (sput_step h6 (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide)))
      (show
        stCharset 0x29 0x42 (⟨v.rows, 0, v.rows - 1, false, Ag1, Aso, false⟩ : Sticky) =
          ⟨v.rows, 0, v.rows - 1, false, false, Aso, false⟩
        from by
        unfold stCharset; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl)
  have h8 :=
    sput_congr (sput_step h7 smap_si)
      (show
        ({ (⟨v.rows, 0, v.rows - 1, false, false, Aso, false⟩ : Sticky) with so := false }) =
          ⟨v.rows, 0, v.rows - 1, false, false, false, false⟩
        from rfl)
  -- the repaint and the alt switch
  have h9 := sput_congr (sput_step h8 (smap_id_sgrNum 0)) (id_eq _)
  have h10 := sput_congr (sput_step h9 smap_id_cleanAnsi) (id_eq _)
  have h11 :=
    sput_congr (sput_step h10 (smap_screensAnsi v))
      (stScreens_canonical v.altGrid v.altSaved v.rows)
  -- the DECSC slot, then the scroll region
  have h11s := sput_congr (sput_step h11 (smap_savedAnsi v)) (stAscii_of rfl rfl rfl)
  have h12 :=
    sput_congr (sput_step h11s (smap_regionAnsi v (by omega) (by omega)))
      (show
        (if v.top == 0 && v.bot == v.rows - 1 then id
            else fun s => stStbm v.top (min (v.bot + 1) s.rows - 1) s)
            (⟨v.rows, 0, v.rows - 1, false, false, false, v.altGrid.isSome⟩ : Sticky) =
          ⟨v.rows, v.top, v.bot, false, false, false, v.altGrid.isSome⟩
        from by
        by_cases hd : (v.top == 0 && v.bot == v.rows - 1) = true
        · rw [ite_eq_left hd]
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          rw [hd.1, hd.2]
          rfl
        · rw [ite_eq_right hd]
          show
            stStbm v.top (min (v.bot + 1) v.rows - 1)
                (⟨v.rows, 0, v.rows - 1, false, false, false, v.altGrid.isSome⟩ : Sticky) =
              _
          rw [show min (v.bot + 1) v.rows - 1 = v.bot from by omega,
            stStbm_of hlt
              (show
                v.bot <
                  (⟨v.rows, 0, v.rows - 1, false, false, false, v.altGrid.isSome⟩ : Sticky).rows
                from by
                simp only; omega)])
  have h13 := sput_congr (sput_step h12 (smap_id_tabsAnsi v)) (id_eq _)
  have h15 := sput_congr (sput_step h13 (smap_id_titleAnsi v)) (id_eq _)
  have h16 := sput_congr (sput_step h15 (smap_id_modesAnsi v)) (id_eq _)
  -- the charsets and the shift state
  have h17 :=
    sput_congr (sput_step h16 (smap_charsetAnsi v))
      (show
        ({ (⟨v.rows, v.top, v.bot, false, false, false, v.altGrid.isSome⟩ : Sticky) with
            g0 := v.g0Line, g1 := v.g1Line,
            so :=
              if v.shiftOut then true
              else (⟨v.rows, v.top, v.bot, false, false, false, v.altGrid.isSome⟩ : Sticky).so }) =
          ⟨v.rows, v.top, v.bot, v.g0Line, v.g1Line, v.shiftOut, v.altGrid.isSome⟩
        from by cases v.shiftOut <;> rfl)
  have h18 := sput_congr (sput_step h17 (smap_id_penSgr v.pen)) (id_eq _)
  have h19 := sput_congr (sput_step h18 (smap_id_cursorAnsi v)) (id_eq _)
  refine h19.2.trans ?_
  show (⟨v.rows, v.top, v.bot, v.g0Line, v.g1Line, v.shiftOut, v.altGrid.isSome⟩ : Sticky) = stick v
  rfl

theorem restore_sticky_any (v w : Vt) (hrows : w.rows = v.rows) (hlt : v.top < v.bot)
    (hbot : v.bot < v.rows) (hfits : v.rows < 65535) : stick (w.feed (restore v)) = stick v := by
  unfold restore
  rw [feed_append]
  exact
    stick_cursorPendingAnsi v _ (restore_placed_grounds v w)
      (by
        rw [feed_append]; exact u8_zero_after_cursorAnsi v _)
      (restore_sticky_placed v w hrows hlt hbot hfits)

/-! ### The decoder, `u8need`, for any receiver

`restore_grounds` gave the parser state for any receiver; this gives the decoder.
It needs no ladder at all, and the reason is worth stating: `restore` **ends** with
`cursorAnsi`, which is one `CSI … H`, and `u8_zero_after_csi` zeroes `u8need`
whatever the incoming state was — a CSI's final byte cannot leave a character
half-decoded. So the whole stream in front of it is irrelevant to this half. -/

theorem restore_u8_zero (v w : Vt) : (w.feed (restore v)).u8need = 0 := by
  unfold restore
  rw [feed_append]
  apply u8_zero_after_cursorPendingAnsi
  rw [feed_append]; exact u8_zero_after_cursorAnsi v _

/-- **The restore stream's parser half, receiver-quantified.** Any receiver in any
parser state, mid-escape or mid-OSC or holding a half-decoded character, is left
`ground` with nothing pending. -/
theorem restore_quiesced_any (v w : Vt) :
    (w.feed (restore v)).pstate = .ground ∧ (w.feed (restore v)).u8need = 0 :=
  ⟨restore_grounds v w, restore_u8_zero v w⟩

/-- **`restore_grid_of_paint`'s parser hypothesis, for any receiver.** The
clear-and-paint prefix leaves the parser in `ground`: the prologue grounds `w`
whatever state it was in (`prologue_grounds`) and the three constructs after it are
each `Ends`.

Its `u8need` hypothesis is *not* free the same way, and the asymmetry is worth naming: the
whole stream ends in a `CSI … H`, whose final byte cannot leave a character
half-decoded (`restore_u8_zero`), but this **prefix** ends in glyph bytes. So that
hypothesis belongs with the cell induction, where the UTF-8 completeness of what
`rowAnsi` emits is in scope anyway. -/
theorem paint_grounds (v w : Vt) :
    (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).pstate = .ground := by
  rw [show
      prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v =
        prologueAnsi v ++ (csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
      from by simp only [List.append_assoc],
    feed_append]
  exact
    (((ends_csiNum 0 0x6D (by decide) (by decide)).append ends_cleanAnsi).append
        (ends_screensAnsi v))
      _ (prologue_grounds v w)

/-! ### The hand-back, the same fields — `leave_canonical`'s other half

The hand-back also resets the scroll region, both charsets, the shift state, the
alt-screen flag and the pen, not just the modes. With `SMap` in hand they cost one
more chain. -/

/-- `CSI r` — `DECSTBM` with **no** parameters, which is how the hand-back names
"the whole screen" without knowing the receiver's height: both arguments fall
back to their defaults, `1` and the receiver's own `rows`. Not an instance of
`smap_csi_one_arg` (there is no parameter to walk) and not of `csi_tail_proj` (the
dispatch is the point), so the walk is short and direct. -/
theorem smap_stbm_plain : SMap (fun s => stStbm 0 (s.rows - 1) s) (csiPlain 0x72) := by
  intro v hg
  rw [show csiPlain 0x72 = [0x1B, 0x5B] ++ [(0x72 : UInt8)] from by simp [csiPlain, csiB]]
  rw [feed_append]
  obtain ⟨hc, hcu, hcs⟩ := stick_csi_open hg
  rw [show ∀ (u : Vt), u.feed [(0x72 : UInt8)] = u.step 0x72 from fun _ => rfl]
  rw [csi_final_step_eq 0x72 hc hcu rfl (by decide) (by decide)]
  unfold Vt.csiFinish
  rw [ite_eq_right (by decide)]
  refine ⟨rfl, ?_⟩
  show
    stick ((v.feed [(0x1B : UInt8), 0x5B]).csiDispatch ({} : CsiState) 0x72) =
      stStbm 0 ((stick v).rows - 1) (stick v)
  rw [stick_csiDispatch_stbm _ _ rfl rfl, show (({} : CsiState)).arg 0 1 = 1 from rfl,
    show
      (({} : CsiState)).arg 1 (v.feed [(0x1B : UInt8), 0x5B]).rows =
        (v.feed [(0x1B : UInt8), 0x5B]).rows
      from rfl,
    show (v.feed [(0x1B : UInt8), 0x5B]).rows = (stick (v.feed [0x1B, 0x5B])).rows from rfl, hcs,
    Nat.min_self]

theorem smap_id_defaultTitleAnsi : SMap id defaultTitleAnsi := by
  intro v hg
  rw [defaultTitleAnsi_feed hg]
  refine ⟨rfl, ?_⟩
  change stick (v.abortUtf8 0x1B) = stick v
  exact stick_abortUtf8 v 0x1B

/-- From ground, `penSgr p` installs `p` whatever the decoder holds: its leading `ESC`
aborts a partial UTF-8 sequence first. -/
theorem pen_penSgr_of_ground {v : Vt} (p : Pen) (hg : v.pstate = .ground) :
    (v.feed (penSgr p)).pen = p := by
  rw [show v.feed (penSgr p) = (v.abortUtf8 0x1B).feed (penSgr p) from
      feed_esc_of_abort v (penSgr p).tail hg,
    penSgr_feed p ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc v)]

/-- **The hand-back, in full.** For any receiver at least two rows tall, the
hand-back leaves the parser `ground`, the modes at the default record, the scroll
region whole, both charsets ASCII with G0 shifted in, the main screen current, and
the pen reset and window title empty. Two rows is the one exclusion, and it is
the same one the restore makes (`restore_sticky_any`): `DECSTBM` refuses a one-row
region here and on every real terminal, so there is nothing to establish. The title and
parser-boundary claims also hold without that height premise (`leave_boundary_title`). Every
width alike: the tab stops write no sticky field (`smap_id_tabStops`). -/
theorem leave_canonical_all (w : Vt) (h2 : 2 ≤ w.rows) (width : Nat) :
    (w.feed (leaveAnsi width)).pstate = .ground ∧
      (w.feed (leaveAnsi width)).modes = ({} : Modes) ∧
      stick (w.feed (leaveAnsi width)) = ⟨w.rows, 0, w.rows - 1, false, false, false, false⟩ ∧
      (w.feed (leaveAnsi width)).pen = ({} : Pen) ∧ (w.feed (leaveAnsi width)).title = "" := by
  have hg := leave_grounds w width
  have hm := leave_modes w width
  have ht := (leave_boundary_title w width).2.2
  have l0' :
    (w.feed (escSeq 0x5C)).pstate = .ground ∧
      stick (w.feed (escSeq 0x5C)) = stick (w.feed (escSeq 0x5C)) :=
    ⟨(st_grounds w).1, rfl⟩
  -- the margins off, then the visit to the alternate screen: `?1049h`, DECST8C and `?1049l`
  have la :=
    sput_congr (sput_step l0' (smap_modeSet 69 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have lb :=
    sput_congr (sput_step la (smap_modeSet 1049 true (by decide) (by decide)))
      (stSetMode_of_screen true _)
  have l0 := sput_congr (sput_step lb smap_id_decst8c) (id_eq _)
  -- kitty's keyboard flags popped on the alternate screen, which writes no sticky field
  have lp := sput_congr (sput_step l0 smap_id_pop) (id_eq _)
  obtain ⟨c0, c1, cso, l1'⟩ := sput_leave1049 lp
  obtain ⟨B, hB⟩ :
    ∃ y : Sticky,
      { stAlt false (stAlt true (stick (w.feed (escSeq 0x5C)))) with
          g0 := c0, g1 := c1, so := cso } =
        y :=
    ⟨_, rfl⟩
  have hBrows : B.rows = w.rows := by
    rw [← hB]; exact (stAlt_rows false _).trans ((stAlt_rows true _).trans (rows_st_lead w))
  have hBalt : B.alt = false := by
    rw [← hB]; exact stAlt_alt false _
  obtain ⟨Br, Bt, Bb, Bg0, Bg1, Bso, Bal⟩ := B
  simp only at hBrows hBalt
  subst hBrows hBalt
  have l1 := sput_congr l1' hB
  -- the end of a hyperlink, the four colours and the tab stops
  have lu := sput_congr (sput_step l1 smap_id_unlink) (id_eq _)
  have lc1 := sput_congr (sput_step lu (smap_id_colourReset (c := 104) (by decide))) (id_eq _)
  have lc2 := sput_congr (sput_step lc1 (smap_id_colourReset (c := 110) (by decide))) (id_eq _)
  have lc3 := sput_congr (sput_step lc2 (smap_id_colourReset (c := 111) (by decide))) (id_eq _)
  have lc4 := sput_congr (sput_step lc3 (smap_id_colourReset (c := 112) (by decide))) (id_eq _)
  have lt := sput_congr (sput_step lc4 (smap_id_tabStops width)) (id_eq _)
  have l2 := sput_congr (sput_step lt smap_id_irm_reset) (id_eq _)
  have l3 :=
    sput_congr (sput_step l2 (smap_modeSet 12 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l4 := sput_congr (sput_step l3 smap_id_shapeAnsi_zero) (id_eq _)
  have l4' := sput_congr (sput_step l4 smap_id_shape7) (id_eq _)
  have l5 :=
    sput_congr (sput_step l4' (smap_modeSet 25 true (by decide) (by decide)))
      (stSetMode_of_not_screen true _)
  have l6 :=
    sput_congr (sput_step l5 (smap_modeSet 2004 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l7 :=
    sput_congr (sput_step l6 (smap_modeSet 9 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l8 :=
    sput_congr (sput_step l7 (smap_modeSet 1000 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l9 :=
    sput_congr (sput_step l8 (smap_modeSet 1001 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l10 :=
    sput_congr (sput_step l9 (smap_modeSet 1002 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l11 :=
    sput_congr (sput_step l10 (smap_modeSet 1003 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l12 :=
    sput_congr (sput_step l11 (smap_modeSet 1005 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l13 :=
    sput_congr (sput_step l12 (smap_modeSet 1006 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l14 :=
    sput_congr (sput_step l13 (smap_modeSet 1015 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l15 :=
    sput_congr (sput_step l14 (smap_modeSet 1016 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l16 :=
    sput_congr (sput_step l15 (smap_modeSet 1004 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l18 :=
    sput_congr (sput_step l16 (smap_modeSet 1 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l19 := sput_congr (sput_step l18 (smap_id_escSeq 0x3E (by decide))) (id_eq _)
  -- keyboard quiet on the main screen, which writes no sticky field
  have lq1 := sput_congr (sput_step l19 smap_id_reset) (id_eq _)
  have lq2 := sput_congr (sput_step lq1 smap_id_pop) (id_eq _)
  have l20 :=
    sput_congr (sput_step lq2 (smap_modeSet 5 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l21 :=
    sput_congr (sput_step l20 (smap_modeSet 6 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l22 :=
    sput_congr (sput_step l21 (smap_modeSet 7 true (by decide) (by decide)))
      (stSetMode_of_not_screen true _)
  have l23 :=
    sput_congr (sput_step l22 (smap_modeSet 2026 false (by decide) (by decide)))
      (stSetMode_of_not_screen false _)
  have l24 :=
    sput_congr (sput_step l23 smap_stbm_plain)
      (show
        stStbm 0 ((⟨w.rows, Bt, Bb, Bg0, Bg1, Bso, false⟩ : Sticky).rows - 1)
            (⟨w.rows, Bt, Bb, Bg0, Bg1, Bso, false⟩ : Sticky) =
          ⟨w.rows, 0, w.rows - 1, Bg0, Bg1, Bso, false⟩
        from by
        rw [stStbm_of
            (show 0 < (⟨w.rows, Bt, Bb, Bg0, Bg1, Bso, false⟩ : Sticky).rows - 1 from by
              simp only; omega)
            (by
              simp only; omega)])
  have l25 :=
    sput_congr (sput_step l24 (smap_charset 0x28 0x42 (Or.inl rfl) (by decide) (by decide)))
      (show
        stCharset 0x28 0x42 (⟨w.rows, 0, w.rows - 1, Bg0, Bg1, Bso, false⟩ : Sticky) =
          ⟨w.rows, 0, w.rows - 1, false, Bg1, Bso, false⟩
        from by
        unfold stCharset; rw [ite_eq_left (by decide)]; rfl)
  have l26 :=
    sput_congr (sput_step l25 (smap_charset 0x29 0x42 (Or.inr rfl) (by decide) (by decide)))
      (show
        stCharset 0x29 0x42 (⟨w.rows, 0, w.rows - 1, false, Bg1, Bso, false⟩ : Sticky) =
          ⟨w.rows, 0, w.rows - 1, false, false, Bso, false⟩
        from by
        unfold stCharset; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl)
  have l27 :=
    sput_congr (sput_step l26 smap_si)
      (show
        ({ (⟨w.rows, 0, w.rows - 1, false, false, Bso, false⟩ : Sticky) with so := false }) =
          ⟨w.rows, 0, w.rows - 1, false, false, false, false⟩
        from rfl)
  have l28 := sput_congr (sput_step l27 (smap_id_cup 999 1)) (id_eq _)
  have l29 := sput_congr (sput_step l28 (smap_id_sgrNum 0)) (id_eq _)
  have l30 := sput_congr (sput_step l29 smap_id_defaultTitleAnsi) (id_eq _)
  -- the pen reset is `penSgr {}`; the final title leaves that pen untouched
  have hps : penSgr ({} : Pen) = csiNum 0 0x6D := by
    show csiNum 0 0x6D ++ [] ++ [] = csiNum 0 0x6D
    simp
  refine ⟨hg, hm, ?_, ?_, ht⟩
  · rw [leave_chunks]
    simp only [← List.append_assoc]
    exact l30.2
  · rw [leave_chunks]
    simp only [← List.append_assoc]
    rw [feed_append, defaultTitleAnsi_pen l29.1, feed_append, ← hps]
    exact pen_penSgr_of_ground _ l28.1

/-! ## The two byte→cursor bridges the paint needs

`cup_feed_eq` says a two-argument `CUP` is `moveTo`. The repaint uses two *other*
addressing forms, and its proofs need a bridge for each to say where the cursor goes:

* `gridAnsi` homes with a bare `CSI H` — both arguments defaulted — which is what
  establishes column 0, row 0 for the first cell (`home_feed_eq`, in `Grid.lean`);
* `tabsAnsi` moves to each tab stop with `CHA` (`CSI n G`) before it sets one there.

Both are the same walk as `cup_feed_eq`, one parameter shorter. -/

/-- CUP as a complete state equation, including its clearing of deferred wrap.
The receiver's origin mode and region are retained in `moveTo`. -/
theorem cup_feed_eq (row col : Nat) (hr : 0 < row) (hc : 0 < col) (hrcap : row ≤ 65535)
    (hccap : col ≤ 65535) {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (csiNum2 row col 0x48) = { v.moveTo (col - 1) (row - 1) with last := none } := by
  rw [show csiNum2 row col 0x48 = [0x1B, 0x5B] ++ (joinSemi [row, col] ++ [0x48]) from by
      simp [csiNum2, csiB, joinSemi, List.append_assoc],
    feed_append, keeps_csi_open hg hu, feed_append]
  obtain ⟨s, hf⟩ :=
    csi_param_run_frame (joinSemi [row, col]) (v := { v with pstate := .csi {} }) rfl hu
      (paramBytes_joinSemi _)
  obtain ⟨t, ht, hh, hs, hp, hi, hn, hz, hv⟩ :=
    csi_joinSemi_feed [row, col] (v := { v with pstate := .csi {} }) rfl rfl rfl rfl (by simp)
      (by simp)
  have he : s = t := by
    rw [hf] at ht
    exact PState.csi.inj ht
  subst s
  rw [hf, show ∀ w : Vt, w.feed [0x48] = w.step 0x48 from fun _ => rfl]
  change (Vt.step { v with pstate := .csi t }) 0x48 = _
  rw [csi_final_step_eq 0x48 (v := { v with pstate := .csi t }) (s := t) rfl hu hi (by decide)
      (by decide)]
  unfold Vt.csiFinish
  dsimp only
  rw [ite_eq_left hh, ite_eq_right (by omega)]
  have hparams : t.params.push (min t.cur 65535, t.curSub) = #[(row, false), (col, false)] := by
    apply Array.toList_inj.mp
    simpa [Nat.min_eq_left hrcap, Nat.min_eq_left hccap] using hv
  unfold Vt.csiDispatch
  dsimp only
  rw [ite_eq_right (by simp [hn, CsiState.takes, hp]), hparams]
  obtain ⟨ha, hb⟩ := arg_of_two_of (t := { t with params := #[(row, false), (col, false)] }) 1 rfl
  rw [ite_eq_right (by omega : row ≠ 0)] at ha
  rw [ite_eq_right (by omega : col ≠ 0)] at hb
  simp only [ha, hb]
  unfold Vt.moveTo
  rw [← hg]

/-- **`CHA` as a state equation**: feeding it *is* `setCol (n-1)`. `csiFinish` returns to
ground and `setCol` keeps the ground `pstate` the receiver already has, so every
non-cursor field frames through `setCol` at once, rather than one preservation lemma per
field. -/
theorem cha_feed_eq {v : Vt} (n : Nat) (hg : v.pstate = .ground) (hu : v.u8need = 0) (hn : 0 < n)
    (hlt : n < 65535) : v.feed (csiNum n 0x47) = { v.setCol (n - 1) with last := none } := by
  rw [show csiNum n 0x47 = [0x1B, 0x5B] ++ (digits n ++ [(0x47 : UInt8)]) from by
      simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq n 0x47 (by decide) (by decide) (v := { v with pstate := .csi {} }) rfl hu rfl
      rfl (by decide),
    show min n 65535 = n from by omega]
  change
    {
        (Vt.setCol { v with pstate := .csi { cur := n, haveCur := true } })
          (({ params := #[(n, false)] } : CsiState).arg 0 1 - 1) with
        pstate := .ground, last := none } =
      _
  rw [arg_of_one_of 1 rfl, ite_eq_right (by omega)]
  unfold Vt.setCol
  rw [hg]

/-! ## The cursor, for any receiver

The claim is about the stream's **final** `CUP`, which addresses absolutely, so it needs
facts about the state `restoreBody` leaves rather than a fresh receiver: the parser is
ground (the prologue's lead-in) with nothing half-decoded (the body ends in an SGR),
DECOM is off (`modesAnsi` sets it to the session's value, which the hypothesis says is
off), and the dimensions are unchanged.

`Good w` on the receiver is doing one job: `dims_feed` needs it, because `RIS`
(`ESC c`) rebuilds the state through `Vt.init`, which re-clamps. No linger stream
emits `RIS` — but the painted text certainly contains the byte `0x63`, so
`dims_feed_ne_ris` is too crude here and the invariant is the honest route. Every
client's emulator satisfies it (`good_of_liveReachable`). -/

/-- `restoreBody` ends in an SGR, so no receiver is left mid-character. -/
theorem restoreBody_u8need (v w : Vt) : (w.feed (restoreBody v)).u8need = 0 := by
  unfold restoreBody
  rw [feed_append]
  exact u8_zero_after_penSgr _ _

/-- **DECOM is off when the final `CUP` is read**, for any receiver: the lead-in grounds
it, `4l ?6l` after `?1049l` clears DECOM whatever the receiver held, and every later chunk keeps
it off (`Quiet`) once the session's own DECOM is off. The replayed mouse mode needs no
premise: `modesAnsi`'s guard already keeps it away from mode 6. -/
theorem restoreBody_origin (v w : Vt) (ho : v.modes.origin = false) :
    (w.feed (restoreBody v)).modes.origin = false := by
  have hq :
    Quiet
      (modeSet 7 true ++ csiNum2 1 v.rows 0x72 ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++
        [0x0F] ++
        csiNum 0 0x6D ++
        cleanAnsi ++
        screensAnsi v ++
        savedAnsi v ++
        regionAnsi v ++
        tabsAnsi v ++
        titleAnsi v ++
        modesAnsi v ++
        charsetAnsi v ++
        penSgr v.pen) := by
    refine Quiet.append ?_ (quiet_penSgr v.pen)
    refine Quiet.append ?_ (quiet_charsetAnsi v)
    refine Quiet.append ?_ (quiet_modesAnsi v ho)
    refine Quiet.append ?_ (quiet_titleAnsi v)
    refine Quiet.append ?_ (quiet_tabsAnsi v)
    refine Quiet.append ?_ (quiet_regionAnsi v)
    refine Quiet.append ?_ (quiet_savedAnsi v)
    refine Quiet.append ?_ (quiet_screensAnsi v)
    refine Quiet.append ?_ quiet_cleanAnsi
    refine Quiet.append ?_ (quiet_csiNum 0 0x6D (by decide) (by decide) (by decide) (by decide))
    refine Quiet.append ?_ (Quiet.text (bs := [0x0F]) (by decide))
    refine Quiet.append ?_ (quiet_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
    refine Quiet.append ?_ (quiet_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
    exact
      (quiet_modeSet 7 true (by decide) (by decide)).append
        (quiet_csiNum2 1 v.rows 0x72 (by decide) (by decide) (by decide) (by decide))
  -- `?1049l` restores whatever origin mode the receiver's stash held; `4l ?6l` then turn
  -- insert mode and DECOM off, whatever they were
  have hm : MMap _ (csiNum 4 0x6C ++ modeSet 6 false) := (mmap_irm false).comp (mmap_origin false)
  obtain ⟨g1, u1⟩ := st_grounds w
  obtain ⟨g1', u1', -⟩ := mmap_modeSet 69 false (by decide) (by decide) (by decide) _ g1 u1
  obtain ⟨g2, u2, -⟩ := leave1049_modes g1' u1'
  obtain ⟨g2', u2'⟩ :=
    unlink_grounds ((((w.feed (escSeq 0x5C)).feed (modeSet 69 false))).feed (modeSet 1049 false))
  -- keyboard quiet after it keeps the receiver grounded
  obtain ⟨g2q, u2q⟩ := quiet_grounds g2' u2'
  obtain ⟨g3, -, m3⟩ := hm _ g2q u2q
  rw [show
      restoreBody v =
        escSeq 0x5C ++
          (modeSet 69 false ++
            (modeSet 1049 false ++
              (Write.unlink.bytes ++
                (Keys.reset.bytes ++
                  (Keys.pop.bytes ++
                    ((csiNum 4 0x6C ++ modeSet 6 false) ++
                      (modeSet 7 true ++ csiNum2 1 v.rows 0x72 ++ escCharset 0x28 0x42 ++
                        escCharset 0x29 0x42 ++
                        [0x0F] ++
                        csiNum 0 0x6D ++
                        cleanAnsi ++
                        screensAnsi v ++
                        savedAnsi v ++
                        regionAnsi v ++
                        tabsAnsi v ++
                        titleAnsi v ++
                        modesAnsi v ++
                        charsetAnsi v ++
                        penSgr v.pen)))))))
      from by simp only [restoreBody, prologueAnsi, lead_eq, List.append_assoc],
    feed_append w (escSeq 0x5C), feed_append (w.feed (escSeq 0x5C)) (modeSet 69 false),
    feed_append _ (modeSet 1049 false), feed_append _ Write.unlink.bytes,
    feed_append _ Keys.reset.bytes, feed_append _ Keys.pop.bytes,
    feed_append _ (csiNum 4 0x6C ++ modeSet 6 false)]
  exact (hq _ g3 (by rw [m3])).2

/-- **The cursor, receiver-quantified.** The final `CUP` lands where the session
had it in *any* client's emulator of the session's size, not only a fresh one. -/
theorem restore_cursor_placed_any (v w : Vt) (hgood : Good v) (hgw : Good w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (ho : v.modes.origin = false) :
    ((w.feed (restoreBody v ++ cursorAnsi v)).cursor.x = v.cursor.x) ∧
      ((w.feed (restoreBody v ++ cursorAnsi v)).cursor.y = v.cursor.y) := by
  rw [feed_append]
  rw [show cursorAnsi v = csiNum2 (v.cursor.y + 1) (v.cursor.x + 1) 0x48 from by
      simp only [cursorAnsi, ho]; rfl]
  have hpg : (w.feed (restoreBody v)).pstate = .ground := restoreBody_grounds v w
  have hpo : (w.feed (restoreBody v)).modes.origin = false := restoreBody_origin v w ho
  have hu : (w.feed (restoreBody v)).u8need = 0 := restoreBody_u8need v w
  have hd := dims_feed (restoreBody v) hgw
  have hdc : (w.feed (restoreBody v)).cols = v.cols := by
    rw [← dims_fst (w.feed (restoreBody v)), hd, dims_fst]; exact hcols
  have hdr : (w.feed (restoreBody v)).rows = v.rows := by
    rw [← dims_snd (w.feed (restoreBody v)), hd, dims_snd]; exact hrows
  have := hgood.curX; have := hgood.curY; have := hgood.colsLe; have := hgood.rowsLe
  rw [cup_feed_eq _ _ (by omega) (by omega) (by omega) (by omega) hpg hu]
  simp only [Vt.moveTo, hpo, Bool.false_eq_true, ↓reduceIte, hdc, hdr, Nat.add_sub_cancel,
    Nat.zero_add]
  omega

end Terminal.Render
