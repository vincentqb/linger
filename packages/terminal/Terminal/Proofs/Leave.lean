module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Unfinished
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Sent

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The handback changes the title with its last byte

`leaveFrom` hands a terminal of any width back from wherever a client's output left it, and no
strict prefix of what it writes changes the title (`leave_titles_last_holds`, behind
`leave_titles_last` in `packages/terminal/Challenge.lean`). From between sequences and characters,
every write of the handback but its title is a whole token that keeps the title (`keepsTitle`,
through `Mediation.token_vt`, the tab stops' writes among them, `tabStops_keepers`), every
nonempty strict prefix of a write acts on nothing yet (`Vt.Unfinished`, through
`feed_unfinished`), and only the title's BEL, the handback's last byte, ends an OSC. From anywhere
else CAN comes first, and it returns the terminal to ground with nothing half-decoded and the
title it had (`can_grounds`). -/

namespace Terminal.Render

open Terminal.Vt

/-! ## CAN grounds any terminal -/

/-- Before a byte below `0x80`, the decoder holds no character: one it held ends there. -/
theorem un_abortUtf8_low (w : Vt) {b : UInt8} (hb : b < 0x80) : (w.abortUtf8 b).u8need = 0 := by
  unfold Vt.abortUtf8
  split
  · exact (un_print _ _).trans rfl
  · rename_i h
    simp only [fits_of_lt w hb, Bool.not_false, Bool.and_true, decide_eq_true_eq] at h
    omega

/-- CAN cancels a sequence or a string into ground, as nothing else. -/
theorem cancel_can (v : Vt) (hu : v.u8need = 0) :
    (v.cancel 0x18).pstate = .ground ∧
      (v.cancel 0x18).u8need = 0 ∧ (v.cancel 0x18).title = v.title := by
  unfold Vt.cancel
  exact ⟨ps_ctl _ _, (un_ctl _ _).trans hu, title_ctl _ _⟩

/-- **CAN returns any terminal to ground, with nothing half-decoded and the title it had**: it
cancels the sequence or string the terminal is inside, one a held C1 byte is in among them, ends a
character the decoder holds, and between sequences does nothing. -/
theorem can_grounds (w : Vt) :
    (w.step 0x18).pstate = .ground ∧ (w.step 0x18).u8need = 0 ∧ (w.step 0x18).title = w.title := by
  have hun := un_abortUtf8_low (w.resume 0x18) (show (0x18 : UInt8) < 0x80 by decide)
  have hc1 : ∀ p, ((w.resume 0x18).abortUtf8 0x18).pstate ≠ .c1 p := by
    intro p hp
    rw [ps_abortUtf8] at hp
    unfold Vt.resume at hp
    split at hp
    · exact PState.noConfusion hp
    · rename_i hne
      exact hne p hp
  have ht : ((w.resume 0x18).abortUtf8 0x18).title = w.title := by
    rw [title_abortUtf8]
    unfold Vt.resume
    split <;> rfl
  have hf : fold 0x18 = 0x18 := fold_of_lt (by decide)
  unfold Vt.step
  dsimp only
  generalize (w.resume 0x18).abortUtf8 0x18 = v at hun hc1 ht ⊢
  obtain ⟨c1, c2, c3⟩ := cancel_can v hun
  match h : v.pstate with
  |
  .ground =>
    show
      (v.stepGround 0x18).pstate = _ ∧
        (v.stepGround 0x18).u8need = 0 ∧ (v.stepGround 0x18).title = _
    have e : v.stepGround 0x18 = v.ctl 0x18 := by
      unfold Vt.stepGround
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rw [e]
    exact ⟨(ps_ctl _ _).trans h, (un_ctl _ _).trans hun, (title_ctl _ _).trans ht⟩
  |
  .esc =>
    show (v.stepEsc 0x18).pstate = _ ∧ (v.stepEsc 0x18).u8need = 0 ∧ (v.stepEsc 0x18).title = _
    have e : v.stepEsc 0x18 = v.cancel 0x18 := by
      unfold Vt.stepEsc
      dsimp only
      rw [hf, ite_eq_left (by decide)]
    rw [e]
    exact ⟨c1, c2, c3.trans ht⟩
  |
  .escInter
      i =>
    show
      (v.stepEscInter i 0x18).pstate = _ ∧
        (v.stepEscInter i 0x18).u8need = 0 ∧ (v.stepEscInter i 0x18).title = _
    have e : v.stepEscInter i 0x18 = v.cancel 0x18 := by
      unfold Vt.stepEscInter
      dsimp only
      rw [hf, ite_eq_left (by decide)]
    rw [e]
    exact ⟨c1, c2, c3.trans ht⟩
  |
  .csi
      s =>
    show
      (v.stepCsi s 0x18).pstate = _ ∧ (v.stepCsi s 0x18).u8need = 0 ∧ (v.stepCsi s 0x18).title = _
    have e : v.stepCsi s 0x18 = v.cancel 0x18 := by
      unfold Vt.stepCsi
      dsimp only
      rw [hf, ite_eq_left (by decide)]
    rw [e]
    exact ⟨c1, c2, c3.trans ht⟩
  |
  .osc acc
      es =>
    show
      (v.stepOsc acc es 0x18).pstate = _ ∧
        (v.stepOsc acc es 0x18).u8need = 0 ∧ (v.stepOsc acc es 0x18).title = _
    have e : v.stepOsc acc es 0x18 = v.cancel 0x18 := by
      unfold Vt.stepOsc
      rw [ite_eq_left (by decide)]
    rw [e]
    exact ⟨c1, c2, c3.trans ht⟩
  |
  .str sos
      es =>
    show
      (v.stepStr sos es 0x18).pstate = _ ∧
        (v.stepStr sos es 0x18).u8need = 0 ∧ (v.stepStr sos es 0x18).title = _
    have e : v.stepStr sos es 0x18 = v.cancel 0x18 := by
      unfold Vt.stepStr
      rw [ite_eq_left (by decide)]
    rw [e]
    exact ⟨c1, c2, c3.trans ht⟩
  | .c1 p => exact absurd h (hc1 p)

/-! ## Output that acts on nothing yet keeps the title -/

/-- Output that acts on nothing yet (`Vt.Unfinished`), fed between sequences and characters, keeps
the title. -/
theorem unfinished_title {v : Vt} (hb : v.atBoundary = true) {pre : List UInt8}
    (h : Unfinished pre) : (v.feed pre).title = v.title := by
  obtain ⟨p, k, a, he⟩ := feed_unfinished hb h
  rw [he]

/-- A token keeps the title through each strict prefix of its bytes, fed between sequences and
characters. -/
def PrefixesKeep (t : Stream.Token) : Prop :=
  ∀ v : Vt, v.atBoundary = true → ∀ k < t.bytes.length, (v.feed (t.bytes.take k)).title = v.title

/-- A token whose every nonempty strict prefix acts on nothing yet keeps the title through each
strict prefix of its bytes. -/
theorem keeps_of_unfinished {t : Stream.Token}
    (h : ∀ j, j + 1 < t.bytes.length → Unfinished (t.bytes.take (j + 1))) : PrefixesKeep t := by
  intro v hb k hk
  cases k with
  | zero => rfl
  | succ j => exact unfinished_title hb (h j hk)

theorem esc_unfinished (f : UInt8) :
    ∀ j,
      j + 1 < (Stream.Token.esc f).bytes.length →
        Unfinished ((Stream.Token.esc f).bytes.take (j + 1)) := by
  intro j hj
  cases j with
  | zero => exact Or.inl ⟨[], rfl, by simp⟩
  | succ i =>
    have e : (Stream.Token.esc f).bytes.length = 2 := rfl
    omega

theorem escSeq_unfinished (is : List UInt8) (f : UInt8) (hi : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) :
    ∀ j,
      j + 1 < (Stream.Token.escSeq is f).bytes.length →
        Unfinished ((Stream.Token.escSeq is f).bytes.take (j + 1)) := by
  intro j hj
  have e : (Stream.Token.escSeq is f).bytes = 0x1B :: (is ++ [f]) := rfl
  rw [e] at hj ⊢
  have hle : j ≤ is.length := by
    simp only [List.length_cons, List.length_append, List.length_nil] at hj
    omega
  rw [List.take_succ_cons, List.take_append_of_le_length hle]
  exact Or.inl ⟨is.take j, rfl, fun b h => hi b (List.mem_of_mem_take h)⟩

theorem seq_unfinished (ps is : List UInt8) (f : UInt8) (hb : ∀ b ∈ ps ++ is, 0x20 ≤ b ∧ b ≤ 0x3F) :
    ∀ j,
      j + 1 < (Stream.Token.seq ps is f).bytes.length →
        Unfinished ((Stream.Token.seq ps is f).bytes.take (j + 1)) := by
  intro j hj
  have e : (Stream.Token.seq ps is f).bytes = 0x1B :: 0x5B :: ((ps ++ is) ++ [f]) := rfl
  rw [e] at hj ⊢
  cases j with
  | zero => exact Or.inl ⟨[], rfl, by simp⟩
  | succ
    i =>
    have hle : i ≤ (ps ++ is).length := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hj ⊢
      omega
    rw [List.take_succ_cons, List.take_succ_cons, List.take_append_of_le_length hle]
    exact Or.inr (Or.inl ⟨(ps ++ is).take i, rfl, fun b h => hb b (List.mem_of_mem_take h)⟩)

theorem osc_unfinished (p : List UInt8) (st : Bool)
    (hp : ∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    ∀ j,
      j + 1 < (Stream.Token.osc p st).bytes.length →
        Unfinished ((Stream.Token.osc p st).bytes.take (j + 1)) := by
  intro j hj
  have e :
    (Stream.Token.osc p st).bytes = 0x1B :: 0x5D :: (p ++ (if st then [0x1B, 0x5C] else [0x07])) :=
    rfl
  rw [e] at hj ⊢
  cases j with
  | zero => exact Or.inl ⟨[], rfl, by simp⟩
  | succ i =>
    rw [List.take_succ_cons, List.take_succ_cons]
    by_cases hi : i ≤ p.length
    · rw [List.take_append_of_le_length hi]
      exact
        Or.inr
          (Or.inr
            (Or.inl
              ⟨p.take i, [], by rw [List.append_nil], fun b h => hp b (List.mem_of_mem_take h),
                Or.inl rfl⟩))
    · cases st with
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.length_cons, List.length_append,
          List.length_nil] at hj
        omega
      | true =>
        change i + 1 + 1 < (0x1B :: 0x5D :: (p ++ [0x1B, 0x5C])).length at hj
        simp only [List.length_cons, List.length_append, List.length_nil] at hj
        obtain rfl : i = p.length + 1 := by omega
        refine Or.inr (Or.inr (Or.inl ⟨p, [0x1B], ?_, hp, Or.inr rfl⟩))
        show 0x1B :: 0x5D :: (p ++ [0x1B, 0x5C]).take (p.length + 1) = _
        rw [List.take_length_add_append]
        rfl

/-! ## Tokens that keep the title -/

/-- Whether a token keeps the title, fed between sequences and characters, through each prefix of
its bytes and whole: a C0 control but ESC, an escape sequence, with intermediate bytes or none, a
control sequence as its bytes write it, or an OSC but OSC 0 and OSC 2, each as a program writes it
(`Stream.Token.Ok`). -/
def keepsTitle : Stream.Token → Bool
  | .control b => b < 0x20 && b != 0x1B
  | .esc f =>
    0x30 ≤ f && f ≤ 0x7E && f != 0x50 && f != 0x58 && f != 0x5B && f != 0x5D && f != 0x5E &&
      f != 0x5F
  | .seq ps is f =>
    ps.all (fun b => 0x30 ≤ b && b ≤ 0x3F) && (is.take 1).all (fun b => 0x20 ≤ b && b ≤ 0x2F) &&
      is.all (fun b => 0x20 ≤ b && b ≤ 0x3F) &&
      0x40 ≤ f &&
      f ≤ 0x7E
  | .escSeq is f => is != [] && is.all (fun b => 0x20 ≤ b && b ≤ 0x2F) && 0x30 ≤ f && f ≤ 0x7E
  | .osc p _ =>
    p.all (fun b => b != 0x07 && b != 0x1B && b != 0x18 && b != 0x1A) &&
      decide (p.length + 3 ≤ Mediation.oscCap) &&
      p.head? != some 0x30 &&
      p.head? != some 0x32
  | _ => false

/-- An OSC but OSC 0 and OSC 2 keeps the title. -/
theorem retitle_osc {p : List UInt8} (st : Bool) (h0 : p.head? ≠ some 0x30)
    (h2 : p.head? ≠ some 0x32) (title : String) :
    Stream.Token.retitle title (.osc p st) = title := by
  unfold Stream.Token.retitle
  split <;> simp_all

/-- What `keepsTitle` checks: the token is as a program writes it, sets no title, and keeps the
title through each strict prefix of its bytes. -/
theorem keepsTitle_sound (t : Stream.Token) (h : keepsTitle t = true) :
    t.Ok ∧ (∀ x, t.retitle x = x) ∧ PrefixesKeep t := by
  cases t with
  | control b =>
    simp only [keepsTitle, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    refine ⟨Or.inl h, fun _ => rfl, keeps_of_unfinished fun j hj => ?_⟩
    simp [Stream.Token.bytes] at hj
  | esc
    f =>
    simp only [keepsTitle, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc] at h
    exact ⟨h, fun _ => rfl, keeps_of_unfinished (esc_unfinished f)⟩
  | seq ps is
    f =>
    simp only [keepsTitle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hps, his1, his, hf1, hf2⟩ := h
    refine
      ⟨⟨hps, his1, his, hf1, hf2⟩, fun _ => rfl, keeps_of_unfinished (seq_unfinished ps is f ?_)⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨UInt8.le_trans (by decide) (hps b hb).1, (hps b hb).2⟩
    · exact his b hb
  | escSeq is
    f =>
    simp only [keepsTitle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
      and_assoc] at h
    exact ⟨h, fun _ => rfl, keeps_of_unfinished (escSeq_unfinished is f h.2.1)⟩
  | osc p
    st =>
    simp only [keepsTitle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
      and_assoc] at h
    exact
      ⟨⟨h.1, h.2.1⟩, retitle_osc st h.2.2.1 h.2.2.2, keeps_of_unfinished (osc_unfinished p st h.1)⟩
  | text _ => simp [keepsTitle] at h
  | csi _ _ _ => simp [keepsTitle] at h
  | str _ _ => simp [keepsTitle] at h
  | raised _ _ => simp [keepsTitle] at h
  | char _ => simp [keepsTitle] at h
  | stray _ => simp [keepsTitle] at h

/-- Tokens that keep the title, fed between sequences and characters, leave the terminal between
sequences and characters with the title it had. -/
theorem keepers_vt :
    ∀ (ts : List Stream.Token) {v : Vt},
      v.atBoundary = true →
        (∀ t ∈ ts, keepsTitle t = true) →
        (v.feed (ts.flatMap Stream.Token.bytes)).atBoundary = true ∧
          (v.feed (ts.flatMap Stream.Token.bytes)).title = v.title
  | [], _, hb, _ => ⟨hb, rfl⟩
  | t :: ts, v, hb, h => by
    obtain ⟨hok, hre, -⟩ := keepsTitle_sound t (h t List.mem_cons_self)
    obtain ⟨h1, h2, -⟩ := Mediation.token_vt hb t hok
    obtain ⟨h3, h4⟩ := keepers_vt ts h2 fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons, feed_append]
    exact ⟨h3, h4.trans (h1.trans (hre _))⟩

/-- …and keep it through each prefix of their bytes. -/
theorem keepers_prefix :
    ∀ (ts : List Stream.Token) {v : Vt},
      v.atBoundary = true →
        (∀ t ∈ ts, keepsTitle t = true) →
        ∀ k, (v.feed ((ts.flatMap Stream.Token.bytes).take k)).title = v.title
  | [], v, _, _, k => by rw [List.flatMap_nil, List.take_nil, feed_nil]
  | t :: ts, v, hb, h, k => by
    obtain ⟨hok, hre, hpk⟩ := keepsTitle_sound t (h t List.mem_cons_self)
    rw [List.flatMap_cons]
    by_cases hk : k < t.bytes.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
      exact hpk v hb k hk
    · have e : t.bytes.take k = t.bytes := List.take_of_length_le (by omega)
      rw [List.take_append, e, feed_append]
      obtain ⟨h1, h2, -⟩ := Mediation.token_vt hb t hok
      rw [keepers_prefix ts h2 (fun u hu => h u (List.mem_cons_of_mem _ hu)), h1, hre]

/-- Tokens that keep the title, then one that keeps it through each strict prefix of its bytes,
keep it through each strict prefix of all their bytes. -/
theorem keepers_then {ts : List Stream.Token} {t : Stream.Token}
    (hts : ∀ u ∈ ts, keepsTitle u = true) (ht : PrefixesKeep t) {v : Vt} (hb : v.atBoundary = true)
    {k : Nat} (hk : k < (ts.flatMap Stream.Token.bytes ++ t.bytes).length) :
    (v.feed ((ts.flatMap Stream.Token.bytes ++ t.bytes).take k)).title = v.title := by
  by_cases hk' : k ≤ (ts.flatMap Stream.Token.bytes).length
  · rw [List.take_append_of_le_length hk']
    exact keepers_prefix ts hb hts k
  · have e : (ts.flatMap Stream.Token.bytes).take k = ts.flatMap Stream.Token.bytes :=
      List.take_of_length_le (by omega)
    rw [List.take_append, e, feed_append]
    obtain ⟨h1, h2⟩ := keepers_vt ts hb hts
    rw [List.length_append] at hk
    exact (ht _ h1 _ (by omega)).trans h2

/-! ## The handback -/

/-- The token a write is, as its bytes write it: a title OSC 2 ended by BEL, a control sequence by
its bytes, a marked one among them, an escape sequence with intermediate bytes or none, a control,
the end of a hyperlink OSC 8 ended by ST, and a reset of colours, an OSC of its code ended by ST. -/
def Write.token : Write → Stream.Token
  | .title text => .osc ([0x32, 0x3B] ++ text.flatMap String.utf8EncodeChar) false
  | .csi priv params inter final =>
    .seq ((if priv then [0x3F] else []) ++ Vt.Ref.params params) inter final
  | .marked marker params final => .seq (marker :: Vt.Ref.params params) [] final
  | .esc [] final => .esc final
  | .esc (i :: is) final => .escSeq (i :: is) final
  | .control byte => .control byte
  | .unlink => .osc [0x38, 0x3B, 0x3B] true
  | .colourReset code => .osc (Vt.Ref.dec code) true

/-- A write's token has the write's bytes. -/
theorem Write.token_bytes : ∀ (w : Write), w.token.bytes = w.bytes
  | .title _ => rfl
  | .csi _ _ _ _ => rfl
  | .marked _ _ _ => by simp [Write.token, Write.bytes, Stream.Token.bytes]
  | .esc [] _ => rfl
  | .esc (_ :: _) _ => rfl
  | .control _ => rfl
  | .unlink => rfl
  | .colourReset _ => rfl

/-- Writes, as the tokens they are, have the writes' bytes. -/
theorem tokens_bytes :
    ∀ (ws : List Write), (ws.map Write.token).flatMap Stream.Token.bytes = ws.flatMap Write.bytes
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, Write.token_bytes, tokens_bytes ws]

/-- The handback ends with its title, empty, for every width. -/
theorem handback_split (width : Nat) :
    handback width = (handback width).dropLast ++ [.title []] := by
  rw [handback, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp only [List.append_assoc]
  rfl

/-- The handback, as the tokens its writes are, its title apart. -/
theorem leave_split (width : Nat) :
    leaveAnsi width =
      ((handback width).dropLast.map Write.token).flatMap Stream.Token.bytes ++
        (Stream.Token.osc [0x32, 0x3B] false).bytes := by
  rw [tokens_bytes, leaveAnsi]
  conv =>
    lhs
    rw [handback_split width, List.flatMap_append]
  rfl

/-- Each write of a terminal's tab stops keeps the title: TBC, each CHA, whose column is decimal
digits, each HTS and DECST8C. -/
theorem tabStops_keepers (width : Nat) : ∀ w ∈ tabStops width, keepsTitle w.token = true := by
  intro w hw
  rw [tabStops, List.mem_append] at hw
  rcases hw with hw | hw
  · split at hw
    · exact absurd hw List.not_mem_nil
    · rcases List.mem_cons.mp hw with rfl | hw
      · decide +kernel
      · obtain ⟨i, -, hw⟩ := List.mem_flatMap.mp hw
        rcases List.mem_cons.mp hw with rfl | hw
        · have hall : (Vt.Ref.params [i + 1]).all (fun b => 0x30 ≤ b && b ≤ 0x3F) = true :=
            List.all_eq_true.mpr fun b hb => by
              obtain ⟨h1, h2⟩ := Mediation.dec_digit (i + 1) b hb
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨h1, UInt8.le_trans h2 (by decide)⟩
          show keepsTitle (.seq (Vt.Ref.params [i + 1]) [] 0x47) = true
          simp only [keepsTitle, hall, List.take_nil, List.all_nil, Bool.true_and]
          decide
        · rw [List.mem_singleton] at hw
          subst hw
          decide +kernel
  · rw [List.mem_singleton] at hw
    subst hw
    decide +kernel

/-- Every write of the handback but its title keeps the title. -/
theorem leave_keepers (width : Nat) :
    ∀ t ∈ (handback width).dropLast.map Write.token, keepsTitle t = true := by
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  clear ht
  rw [handback, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.mem_append,
    List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · revert w
    decide +kernel
  · exact tabStops_keepers width w hw
  · revert w
    decide +kernel

/-- **The handback keeps the title through each strict prefix of its bytes**, fed between
sequences and characters, for every width: only its last byte, the title's BEL, sets one. -/
theorem leave_prefix_title {v : Vt} (hb : v.atBoundary = true) (width : Nat) {k : Nat}
    (hk : k < (leaveAnsi width).length) : (v.feed ((leaveAnsi width).take k)).title = v.title := by
  rw [leave_split] at hk ⊢
  exact
    keepers_then (leave_keepers width) (keeps_of_unfinished (osc_unfinished _ _ (by decide))) hb hk

/-- What a client writes to hand the terminal back, as the writes `leaveWrites` states. -/
theorem leaveFrom_stated (width : Nat) (b : Bool) :
    leaveFrom b width = (leaveWrites b width).flatMap Write.bytes := by cases b <;> rfl

/-- What a client writes to hand the terminal back is not empty. -/
theorem leaveFrom_pos (b : Bool) (width : Nat) : 0 < (leaveFrom b width).length := by
  have h := congrArg List.length (leave_split width)
  have h5 : (Stream.Token.osc [0x32, 0x3B] false).bytes.length = 5 := rfl
  rw [List.length_append, h5] at h
  have hl : (leaveFrom b width).length = (leaveAnsi width).length + (if b then 0 else 1) := by
    cases b <;> rfl
  omega

/-- **What a client writes to hand the terminal back changes the title with its last byte, from
wherever the client's output left the terminal, for every width**: from between sequences and
characters the handback keeps the title through each strict prefix (`leave_prefix_title`), and
from anywhere else CAN first grounds the terminal with the title it had (`can_grounds`). -/
theorem leave_titles_last_holds (w : Vt) (width k : Nat)
    (h : k < (leaveFrom w.atBoundary width).length) :
    (w.feed ((leaveFrom w.atBoundary width).take k)).windowTitle = w.windowTitle := by
  unfold Vt.windowTitle
  revert h
  cases hb : w.atBoundary with
  | true =>
    intro h
    exact leave_prefix_title hb width h
  | false =>
    intro h
    cases k with
    | zero => rfl
    | succ j =>
      obtain ⟨h1, h2, h3⟩ := can_grounds w
      have hb' : (w.step 0x18).atBoundary = true := (atBoundary_iff _).mpr ⟨h1, h2⟩
      have hl : (leaveFrom false width).length = (leaveAnsi width).length + 1 := rfl
      exact (leave_prefix_title hb' width (by omega)).trans h3

end Terminal.Render
