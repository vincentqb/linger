module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Conform.Parse

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The control sequences the emulator does not implement

Between `ESC [` and its final byte, a sequence's parameter and private-marker bytes, `0` to `?`,
move only the collector, one `bodyStep` each (`feed_body`), and the final byte dispatches the
collector with the parameter being read closed (`closed`, `feed_csi_body`). The collector keeps
its private marker through the parameters, so a marked sequence the gate does not take does what
DEL does, ending where it began but for REP's character, which it clears (`marked_keeps`), as a
marked write of linger's does (`feed_marked`, `feed_pop`), so that it fixes whatever does not read
that character (`fixes_marked`), and, with `?`, ED and EL erase as they do without
it (`selective_feed`); a marker after the first byte sets `ignore`, which no later byte clears
(`late_marked_keeps`); and SD's arm does nothing with XTHIMOUSE's second parameter
(`himouse_keeps`). -/

namespace Terminal.Vt.Marked

open Terminal.Vt Terminal.Render

/-! ## The walk -/

/-- The collector after a parameter or private-marker byte, `0` to `?`, as `stepCsi` makes it: a
digit adds to the parameter being read, `;` and `:` close it, and a marker is `CsiState.mark`'s. -/
def bodyStep (s : CsiState) (b : UInt8) : CsiState :=
  if b ≥ 0x30 && b ≤ 0x39 then
    { s with
      cur := min (s.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true }
  else if b == 0x3B then csiPush s false else if b == 0x3A then csiPush s true else s.mark b

/-- A sequence's body, between `ESC [` and its final byte: parameter and private-marker bytes,
`0` to `?`. -/
def Body (bs : Bytes) : Prop := ∀ b ∈ bs, 0x30 ≤ b ∧ b ≤ 0x3F

theorem bodyStep_inter (s : CsiState) (b : UInt8) : (bodyStep s b).inter = s.inter := by
  unfold bodyStep
  split
  · rfl
  · split
    · exact inter_csiPush s false
    · split
      · exact inter_csiPush s true
      · unfold CsiState.mark
        split <;> rfl

/-- A body byte, before an intermediate byte, moves only the collector, through `bodyStep`. -/
theorem step_body {v : Vt} {s : CsiState} {b : UInt8} (hg : v.pstate = .csi s) (hu : v.u8need = 0)
    (hi : s.inter = 0) (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3F) :
    v.step b = { v with pstate := .csi (bodyStep s b) } := by
  have h : v.stepCsi s b = { v with pstate := .csi (bodyStep s b) } := by
    unfold Vt.stepCsi bodyStep
    rw [fold_of_lt (by grind)]
    dsimp only
    rw [ite_eq_right (by grind), ite_eq_right (by grind)]
    by_cases hd : (b ≥ 0x30 && b ≤ 0x39) = true
    · rw [ite_eq_left hd, ite_eq_left hd, CsiState.late_digit hi]
    · rw [ite_eq_right hd, ite_eq_right hd]
      by_cases hsemi : (b == 0x3B) = true
      · rw [ite_eq_left hsemi, ite_eq_left hsemi, CsiState.late_push hi]
      · rw [ite_eq_right hsemi, ite_eq_right hsemi]
        by_cases hcolon : (b == 0x3A) = true
        · rw [ite_eq_left hcolon, ite_eq_left hcolon, CsiState.late_push hi]
        · rw [ite_eq_right hcolon, ite_eq_right hcolon]
          have hm : (b ≥ 0x3C && b ≤ 0x3F) = true := by grind
          rw [ite_eq_left hm]
  rw [step_of_csi_quiet b hg hu, h, settle_of_ps _ (by simp)]

/-- A run of body bytes, before an intermediate byte, moves only the collector, to the fold of
`bodyStep`. -/
theorem feed_body :
    ∀ (bs : Bytes) {v : Vt} {s : CsiState},
      v.pstate = .csi s →
        v.u8need = 0 →
        s.inter = 0 → Body bs → v.feed bs = { v with pstate := .csi (bs.foldl bodyStep s) }
  | [], v, s, hg, _, _, _ => by rw [feed_nil, List.foldl_nil, ← hg]
  | x :: xs, v, s, hg, hu, hi, hb => by
    have h :=
      feed_body xs (v := { v with pstate := .csi (bodyStep s x) }) (s := bodyStep s x) rfl hu
        ((bodyStep_inter s x).trans hi) (fun b hm => hb b (by simp [hm]))
    rw [feed_cons, step_body hg hu hi (hb x (by simp)).1 (hb x (by simp)).2, h, List.foldl_cons]

/-- A property of collectors that each byte of a run keeps holds after the run. -/
theorem foldl_inv (P : CsiState → Prop) (Q : UInt8 → Prop)
    (hP : ∀ (s : CsiState) (b : UInt8), Q b → P s → P (bodyStep s b)) :
    ∀ (bs : Bytes) (s : CsiState), (∀ b ∈ bs, Q b) → P s → P (bs.foldl bodyStep s)
  | [], _, _, hs => hs
  | b :: bs, s, hq, hs =>
    foldl_inv P Q hP bs (bodyStep s b) (fun x hx => hq x (by simp [hx]))
      (hP s b (hq b (by simp)) hs)

theorem foldl_inter (bs : Bytes) (s : CsiState) : (bs.foldl bodyStep s).inter = s.inter :=
  foldl_inv (fun t => t.inter = s.inter) (fun _ => True)
    (fun t b _ ht => (bodyStep_inter t b).trans ht) bs s (fun _ _ => trivial) rfl

/-- The collector `csiFinish` dispatches: the one it holds, with the parameter being read, or the
one a separator left omitted, closed. -/
def closed (s : CsiState) : CsiState :=
  if s.haveCur then
    if s.params.size ≥ 30 then { s with ignore := true }
    else { s with params := s.params.push (min s.cur 65535, s.curSub) }
  else
    match s.params.toList with
    | [] => s
    | _ :: _ => csiPush s false

theorem csiFinish_closed (v : Vt) (s : CsiState) (final : UInt8) :
    v.csiFinish s final = { v.csiDispatch (closed s) final with pstate := .ground } := rfl

/-- `ESC [`, a body and a final byte, from a quiet ground state: one dispatch of the collector the
body leaves, closed, and back to ground, with REP's character cleared. -/
theorem feed_csi_body {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) {body : Bytes}
    (hb : Body body) {final : UInt8} (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [final]) =
      {
        Vt.csiDispatch { v with pstate := .csi (body.foldl bodyStep {}) }
          (closed (body.foldl bodyStep {})) final with
        pstate := .ground, last := none } := by
  rw [feed_append, feed_append, keeps_csi_open hg hu,
    feed_body body (v := { v with pstate := .csi {} }) (s := {}) rfl hu rfl hb,
    show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl]
  have hi := foldl_inter body {}
  generalize body.foldl bodyStep {} = S at hi ⊢
  rw [csi_final_step_eq (v := { v with pstate := .csi S }) (s := S) final rfl hu hi h1 h2]
  exact congrArg (fun w : Vt => { w with last := none }) (csiFinish_closed _ _ _)

/-- A sequence whose dispatch does nothing does what DEL does: it ends where it began, but for
REP's character, which it clears. -/
theorem ground_back {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (s : CsiState) :
    { ({ v with pstate := .csi s } : Vt) with
        pstate := .ground, last := none } =
      v.feed [0x7F] := by
  rw [Conform.del_feed hg hu, ← hg]

/-- A control sequence's bytes, with its marker and parameters as its body. -/
theorem csi_bytes (m : Option UInt8) (ps : List Nat) (f : UInt8) :
    (Stream.Token.csi m ps f).bytes = [0x1B, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
  simp only [Stream.Token.bytes, List.append_assoc]

/-- An unmarked control sequence's bytes, with its parameters as its body. -/
theorem csi_bytes_none (ps : List Nat) (f : UInt8) :
    (Stream.Token.csi none ps f).bytes = [0x1B, 0x5B] ++ Ref.params ps ++ [f] := rfl

theorem params_bytes (ps : List Nat) : ParamBytes (Ref.params ps) := by
  rw [Conform.params_eq_joinSemi]
  exact paramBytes_joinSemi ps

theorem body_params (ps : List Nat) : Body (Ref.params ps) := paramBytes_le_3F (params_bytes ps)

/-- A private marker and parameters make a body. -/
theorem body_marked {k : UInt8} (h1 : 0x3C ≤ k) (h2 : k ≤ 0x3F) (ps : List Nat) :
    Body ((some k).toList ++ Ref.params ps) := by
  intro b hb
  rw [Option.toList_some, List.singleton_append, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact ⟨by grind, h2⟩
  · exact body_params ps b hb

/-! ## What the collector keeps -/

/-- A parameter byte keeps the private marker. -/
theorem bodyStep_priv {s : CsiState} {b : UInt8} (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3B) :
    (bodyStep s b).priv = s.priv := by
  unfold bodyStep
  split
  · rfl
  · split
    · exact priv_csiPush s false
    · split
      · exact priv_csiPush s true
      · exfalso
        grind

theorem foldl_priv (bs : Bytes) (hb : ParamBytes bs) (s : CsiState) :
    (bs.foldl bodyStep s).priv = s.priv :=
  foldl_inv (fun t => t.priv = s.priv) (fun b => 0x30 ≤ b ∧ b ≤ 0x3B)
    (fun _ _ hq ht => (bodyStep_priv hq.1 hq.2).trans ht) bs s hb rfl

theorem closed_priv (s : CsiState) : (closed s).priv = s.priv := by
  unfold closed
  split
  · split <;> rfl
  · split
    · rfl
    · exact priv_csiPush s false

/-- No byte clears `ignore`. -/
theorem bodyStep_ignore {s : CsiState} (h : s.ignore = true) (b : UInt8) :
    (bodyStep s b).ignore = true := by
  unfold bodyStep
  split
  · exact h
  · split
    · unfold csiPush
      split
      · rfl
      · exact h
    · split
      · unfold csiPush
        split
        · rfl
        · exact h
      · unfold CsiState.mark
        split
        · exact h
        · rfl

theorem foldl_ignore {s : CsiState} (h : s.ignore = true) (bs : Bytes) :
    (bs.foldl bodyStep s).ignore = true :=
  foldl_inv (fun t => t.ignore = true) (fun _ => True) (fun _ b _ ht => bodyStep_ignore ht b) bs s
    (fun _ _ => trivial) h

theorem closed_ignore {s : CsiState} (h : s.ignore = true) : (closed s).ignore = true := by
  unfold closed
  split
  · split
    · rfl
    · exact h
  · split
    · exact h
    · unfold csiPush
      split
      · rfl
      · exact h

/-- A separator leaves a closed parameter, or `ignore` past 30. -/
theorem csiPush_size (s : CsiState) (sub : Bool) : (csiPush s sub).params.size ≠ 0 := by
  unfold csiPush
  split
  · next h =>
      show s.params.size ≠ 0
      omega
  · show (s.params.push _).size ≠ 0
    simp

/-- `;` closes the parameter being read. -/
theorem bodyStep_semi (s : CsiState) : bodyStep s 0x3B = csiPush s false := by
  unfold bodyStep
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

/-- A marker byte is `CsiState.mark`'s. -/
theorem bodyStep_marker (s : CsiState) {k : UInt8} (h1 : 0x3C ≤ k) : bodyStep s k = s.mark k := by
  unfold bodyStep
  rw [ite_eq_right (by grind), ite_eq_right (by grind), ite_eq_right (by grind)]

/-- A byte keeps a closed parameter, or `ignore`. -/
theorem bodyStep_one {s : CsiState} (h : s.ignore = true ∨ 1 ≤ s.params.size) (b : UInt8) :
    (bodyStep s b).ignore = true ∨ 1 ≤ (bodyStep s b).params.size := by
  unfold bodyStep
  split
  · exact h
  · split
    · exact Or.inr (Nat.pos_of_ne_zero (csiPush_size s false))
    · split
      · exact Or.inr (Nat.pos_of_ne_zero (csiPush_size s true))
      · unfold CsiState.mark
        split
        · exact h
        · exact Or.inl rfl

/-- Closing a collector that holds a parameter, or `ignore`, leaves two, or `ignore`. -/
theorem closed_two {s : CsiState} (h : s.ignore = true ∨ 1 ≤ s.params.size) :
    (closed s).ignore = true ∨ 2 ≤ (closed s).params.size := by
  have push (x : Nat × Bool) : s.ignore = true ∨ 2 ≤ (s.params.push x).size := by
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [Array.size_push]
      omega
  generalize hc : closed s = c
  unfold closed at hc
  split at hc
  · split at hc
    · rw [← hc]
      exact Or.inl rfl
    · rw [← hc]
      exact push _
  · split at hc
    · next hnil =>
        rw [← hc]
        rcases h with h | h
        · exact Or.inl h
        · have h0 : s.params.toList.length = 0 := by simp [hnil]
          have h0' : s.params.size = 0 := h0
          omega
    · rw [← hc]
      unfold csiPush
      split
      · exact Or.inl rfl
      · exact push _

/-! ## A marker after the first byte -/

/-- A collector that has read a byte: a private marker, a closed parameter or a digit, after
which a marker voids the sequence. -/
def Spent (s : CsiState) : Prop := s.priv ≠ 0 ∨ s.params.size ≠ 0 ∨ s.haveCur = true

theorem mark_spent {s : CsiState} (h : Spent s) (b : UInt8) :
    s.mark b = { s with ignore := true } := by
  unfold CsiState.mark
  exact ite_eq_right (by rcases h with h | h | h <;> simp [Array.isEmpty, h])

theorem bodyStep_fresh {b : UInt8} (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3F) : Spent (bodyStep {} b) := by
  unfold bodyStep
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inr (Or.inl (csiPush_size _ false))
    · split
      · exact Or.inr (Or.inl (csiPush_size _ true))
      · refine Or.inl ?_
        rw [CsiState.mark_fresh]
        show b ≠ 0
        rintro rfl
        exact absurd h1 (by decide)

theorem bodyStep_spent {s : CsiState} (h : Spent s) (b : UInt8) : Spent (bodyStep s b) := by
  unfold bodyStep
  split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inr (Or.inl (csiPush_size s false))
    · split
      · exact Or.inr (Or.inl (csiPush_size s true))
      · rw [mark_spent h]
        exact h

theorem head_spent : ∀ {head : Bytes}, head ≠ [] → Body head → Spent (head.foldl bodyStep {})
  | [], hne, _ => absurd rfl hne
  | b :: bs, _, hb =>
    foldl_inv Spent (fun _ => True) (fun t c _ ht => bodyStep_spent ht c) bs _ (fun _ _ => trivial)
      (bodyStep_fresh (hb b (by simp)).1 (hb b (by simp)).2)

/-- **A marker after a sequence's first byte voids it.** The sequence does what DEL does, whatever
its final byte. -/
theorem late_marked_keeps {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) {body : Bytes}
    (late : LateMarked body) {final : UInt8} (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [final]) = v.feed [0x7F] := by
  obtain ⟨hall, head, k, tail, rfl, hne, hk1, hk2⟩ := late
  rw [feed_csi_body hg hu hall h1 h2]
  have hi : (closed ((head ++ k :: tail).foldl bodyStep {})).ignore = true := by
    apply closed_ignore
    rw [List.foldl_append, List.foldl_cons]
    apply foldl_ignore
    rw [bodyStep_marker _ hk1,
      mark_spent (head_spent hne fun b hb => hall b (List.mem_append_left _ hb))]
  rw [csiDispatch_ignored _ _ hi]
  exact ground_back hg hu _

/-! ## A marked sequence the gate does not take -/

/-- With a private marker, `<` to `?`, but `?` with `h`, `l`, `J` and `K`, the gate takes no
final byte. -/
theorem takes_unimplemented {t : CsiState} {k final : UInt8} (hp : t.priv = k) (hk : 0x3C ≤ k)
    (hn :
      ¬(k = 0x3F ∧
          (final = 0x68 ∨
            final = 0x6C ∨ final = 0x4A ∨ final = 0x4B ∨ final = 0x72 ∨ final = 0x73))) :
    t.takes final = false := by
  unfold CsiState.takes
  rw [hp]
  have hk0 : (k == 0) = false := by
    rw [beq_eq_false_iff_ne]
    rintro rfl
    exact absurd hk (by decide)
  rw [hk0, Bool.false_or]
  by_cases hq : k = 0x3F
  · have hf :
      ¬(final = 0x68 ∨ final = 0x6C ∨ final = 0x4A ∨ final = 0x4B ∨ final = 0x72 ∨ final = 0x73) :=
      fun h => hn ⟨hq, h⟩
    simp only [not_or] at hf
    simp [hq, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  · simp [hq]

/-- **A marked sequence the gate does not take does what DEL does.** -/
theorem marked_keeps {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) {k : UInt8}
    (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3F) (ps : List Nat) {final : UInt8} (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E)
    (hn :
      ¬(k = 0x3F ∧
          (final = 0x68 ∨
            final = 0x6C ∨ final = 0x4A ∨ final = 0x4B ∨ final = 0x72 ∨ final = 0x73))) :
    v.feed (Stream.Token.csi (some k) ps final).bytes = v.feed [0x7F] := by
  rw [csi_bytes, feed_csi_body hg hu (body_marked hk1 hk2 ps) h1 h2]
  have hp : (closed (((some k).toList ++ Ref.params ps).foldl bodyStep {})).priv = k := by
    rw [closed_priv]
    show ((Ref.params ps).foldl bodyStep (bodyStep {} k)).priv = k
    rw [foldl_priv _ (params_bytes ps), bodyStep_marker _ hk1, CsiState.mark_fresh]
  rw [csiDispatch_untaken _ (takes_unimplemented hp hk1 hn)]
  exact ground_back hg hu _

/-- **A marked write with `<`, `=` or `>` forgets REP's character and nothing else**, from a state
between control sequences and characters: the gate takes none, so it does what DEL does, which
there forgets REP's character alone. The keyboard quiet linger writes, `CSI > 4 m` and
`CSI < 99 u`, is two of them. -/
theorem feed_marked {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) {k : UInt8}
    (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3E) (ps : List Nat) {final : UInt8} (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) :
    v.feed (Terminal.Render.Write.marked k ps final).bytes = { v with last := none } := by
  have hb :
    (Terminal.Render.Write.marked k ps final).bytes =
      (Stream.Token.csi (some k) ps final).bytes := by
    rw [csi_bytes]
    simp [Terminal.Render.Write.bytes]
  have hn :
    ¬(k = 0x3F ∧
        (final = 0x68 ∨
          final = 0x6C ∨ final = 0x4A ∨ final = 0x4B ∨ final = 0x72 ∨ final = 0x73)) := by
    rintro ⟨rfl, -⟩
    exact absurd hk2 (by decide)
  rw [hb, marked_keeps hg hu hk1 (UInt8.le_trans hk2 (by decide)) ps h1 h2 hn,
    Conform.del_feed hg hu]

/-- The pop of kitty's keyboard flags, `CSI < 99 u`, forgets REP's character and nothing else. -/
theorem feed_pop {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed Terminal.Keys.pop.bytes = { v with last := none } :=
  feed_marked (k := 0x3C) (final := 0x75) hg hu (by decide) (by decide) [99] (by decide) (by decide)

/-- The reset of xterm's modifyOtherKeys, `CSI > 4 m`, forgets REP's character and nothing else. -/
theorem feed_reset {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed Terminal.Keys.reset.bytes = { v with last := none } :=
  feed_marked (k := 0x3E) (final := 0x6D) hg hu (by decide) (by decide) [4] (by decide) (by decide)

/-- Keyboard quiet, its reset then its pop, forgets REP's character and nothing else. -/
theorem feed_quiet {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    (v.feed Terminal.Keys.reset.bytes).feed Terminal.Keys.pop.bytes = { v with last := none } := by
  rw [feed_reset hg hu]
  exact feed_pop (v := { v with last := none }) hg hu

/-- A marked write with `<`, `=` or `>` fixes whatever does not read REP's character. -/
theorem fixes_marked {α : Type} (π : Vt → α) (hπ : ∀ v : Vt, π { v with last := none } = π v)
    {k : UInt8} (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3E) (ps : List Nat) {final : UInt8}
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Fixes π (Terminal.Render.Write.marked k ps final).bytes := by
  intro v hg hu
  rw [feed_marked hg hu hk1 hk2 ps h1 h2]
  exact ⟨hg, hu, hπ v⟩

/-! ## XTHIMOUSE -/

/-- SD's arm does nothing with more than one parameter: xterm's XTHIMOUSE. -/
theorem csiDispatch_sd_many (v : Vt) {s : CsiState} (hi : s.ignore = false) (hp : s.priv = 0)
    (h : 2 ≤ s.params.size) : v.csiDispatch s 0x54 = v := by
  unfold Vt.csiDispatch
  refine (ite_eq_right (Bool.ne_true_of_eq_false (CsiState.gate_unmarked hi hp 0x54))).trans ?_
  show (if s.params.size ≤ 1 then _ else v) = v
  exact ite_eq_right (by omega)

/-- **`CSI Ps ; Ps … T` with more than one parameter, xterm's XTHIMOUSE, does what DEL does.** -/
theorem himouse_keeps {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ps : List Nat)
    (hlen : 2 ≤ ps.length) : v.feed (Stream.Token.csi none ps 0x54).bytes = v.feed [0x7F] := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [csi_bytes_none, feed_csi_body hg hu (body_params (a :: b :: rest)) (by decide) (by decide)]
    generalize hS : (Ref.params (a :: b :: rest)).foldl bodyStep {} = S
    have hone : S.ignore = true ∨ 1 ≤ S.params.size := by
      rw [← hS,
        show Ref.params (a :: b :: rest) = Ref.dec a ++ [0x3B] ++ Ref.params (b :: rest) from rfl,
        List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, bodyStep_semi]
      exact
        foldl_inv (fun t => t.ignore = true ∨ 1 ≤ t.params.size) (fun _ => True)
          (fun t c _ ht => bodyStep_one ht c) _ _ (fun _ _ => trivial)
          (Or.inr (Nat.pos_of_ne_zero (csiPush_size _ false)))
    have hp : (closed S).priv = 0 := by
      rw [closed_priv, ← hS]
      exact foldl_priv _ (params_bytes _) _
    cases hi : (closed S).ignore
    · rcases closed_two hone with h | h
      · exact absurd (hi.symm.trans h) Bool.false_ne_true
      · rw [csiDispatch_sd_many _ hi hp h]
        exact ground_back hg hu _
    · rw [csiDispatch_ignored _ _ hi]
      exact ground_back hg hu _

/-! ## DECSED and DECSEL -/

/-- A record update of the parser state passes through a fold of steps that each pass it. -/
theorem foldl_pstate {α : Type} {p : PState} (f : Vt → α → Vt)
    (hf : ∀ (w : Vt) (a : α), f { w with pstate := p } a = { f w a with pstate := p }) :
    ∀ (l : List α) (w : Vt), l.foldl f { w with pstate := p } = { l.foldl f w with pstate := p }
  | [], _ => rfl
  | a :: l, w => by rw [List.foldl_cons, List.foldl_cons, hf, foldl_pstate f hf l]

theorem eraseLine_pstate (v : Vt) (p : PState) (m : Nat) :
    Vt.eraseLine { v with pstate := p } m = { v.eraseLine m with pstate := p } := by
  unfold Vt.eraseLine
  split <;> rfl

theorem eraseScreen_pstate (v : Vt) (p : PState) (m : Nat) :
    Vt.eraseScreen { v with pstate := p } m = { v.eraseScreen m with pstate := p } := by
  have span (g : Nat → Nat) (l : List Nat) (w : Vt) :
    l.foldl (fun (v' : Vt) i => v'.eraseRowSpan (g i) 0 v'.cols) { w with pstate := p } =
      { l.foldl (fun (v' : Vt) i => v'.eraseRowSpan (g i) 0 v'.cols) w with pstate := p } :=
    foldl_pstate _ (fun _ _ => rfl) l w
  unfold Vt.eraseScreen
  split
  · rw [eraseLine_pstate]
    exact span _ _ _
  · rw [eraseLine_pstate]
    exact span _ _ _
  · exact span _ _ _
  · rfl
  · rfl

theorem csiDispatch_ed (v : Vt) {s : CsiState} (h : (s.ignore || !s.takes 0x4A) = false) :
    v.csiDispatch s 0x4A =
      if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
      else v.eraseScreen (s.arg 0 0) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem csiDispatch_el (v : Vt) {s : CsiState} (h : (s.ignore || !s.takes 0x4B) = false) :
    v.csiDispatch s 0x4B =
      if s.arg 0 0 ≤ 2 then (v.eraseLine (s.arg 0 0)).clearPending
      else v.eraseLine (s.arg 0 0) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem csiPush_priv (s : CsiState) (k : UInt8) (sub : Bool) :
    csiPush { s with priv := k } sub = { csiPush s sub with priv := k } := by
  by_cases h : s.params.size ≥ 30 <;> simp [csiPush, h]

/-- A parameter byte reads no private marker. -/
theorem bodyStep_priv_comm {s : CsiState} {k b : UInt8} (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3B) :
    bodyStep { s with priv := k } b = { bodyStep s b with priv := k } := by
  unfold bodyStep
  by_cases hd : (b ≥ 0x30 && b ≤ 0x39) = true
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd]
    by_cases hsemi : (b == 0x3B) = true
    · rw [ite_eq_left hsemi, ite_eq_left hsemi]
      exact csiPush_priv s k false
    · rw [ite_eq_right hsemi, ite_eq_right hsemi]
      by_cases hcolon : (b == 0x3A) = true
      · rw [ite_eq_left hcolon, ite_eq_left hcolon]
        exact csiPush_priv s k true
      · exfalso
        grind

theorem foldl_priv_comm (k : UInt8) :
    ∀ (bs : Bytes) (s : CsiState),
      ParamBytes bs →
        bs.foldl bodyStep { s with priv := k } = { bs.foldl bodyStep s with priv := k }
  | [], _, _ => rfl
  | b :: bs, s, h => by
    have hb := h b (by simp)
    rw [List.foldl_cons, List.foldl_cons, bodyStep_priv_comm hb.1 hb.2,
      foldl_priv_comm k bs _ (fun x hx => h x (by simp [hx]))]

theorem closed_priv_comm (s : CsiState) (k : UInt8) :
    closed { s with priv := k } = { closed s with priv := k } := by
  unfold closed
  by_cases hc : s.haveCur = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hs : s.params.size ≥ 30
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs]
  · rw [ite_eq_right hc, ite_eq_right hc]
    cases hl : s.params.toList with
    | nil => rfl
    | cons x xs => exact csiPush_priv s k false

/-- **`?` with ED and EL, DECSED and DECSEL, erase as ED and EL do**, as xterm's do when nothing
is protected. -/
theorem selective_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ps : List Nat)
    {final : UInt8} (hf : final = 0x4A ∨ final = 0x4B) :
    v.feed (Stream.Token.csi (some 0x3F) ps final).bytes =
      v.feed (Stream.Token.csi none ps final).bytes := by
  have h1 : 0x40 ≤ final := by rcases hf with rfl | rfl <;> decide
  have h2 : final ≤ 0x7E := by rcases hf with rfl | rfl <;> decide
  have hS' :
    ((some (0x3F : UInt8)).toList ++ Ref.params ps).foldl bodyStep {} =
      { (Ref.params ps).foldl bodyStep {} with priv := 0x3F } := by
    show (Ref.params ps).foldl bodyStep (bodyStep {} 0x3F) = _
    rw [bodyStep_marker _ (by decide), CsiState.mark_fresh]
    exact foldl_priv_comm 0x3F (Ref.params ps) {} (params_bytes ps)
  rw [csi_bytes (some 0x3F) ps final, csi_bytes_none ps final,
    feed_csi_body hg hu (body_marked (k := 0x3F) (by decide) (by decide) ps) h1 h2,
    feed_csi_body hg hu (body_params ps) h1 h2, hS',
    closed_priv_comm ((Ref.params ps).foldl bodyStep {}) 0x3F]
  generalize hS : (Ref.params ps).foldl bodyStep {} = S
  have hp : (closed S).priv = 0 := by
    rw [closed_priv, ← hS]
    exact foldl_priv _ (params_bytes _) _
  cases hi : (closed S).ignore
  · have harg : ({ closed S with priv := 0x3F } : CsiState).arg 0 0 = (closed S).arg 0 0 := rfl
    rcases hf with rfl | rfl
    · rw [csiDispatch_ed _ (s := { closed S with priv := 0x3F }) (by simp [CsiState.takes, hi]),
        csiDispatch_ed _ (CsiState.gate_unmarked hi hp 0x4A), harg, eraseScreen_pstate v (.csi S),
        eraseScreen_pstate]
      split <;> rfl
    · rw [csiDispatch_el _ (s := { closed S with priv := 0x3F }) (by simp [CsiState.takes, hi]),
        csiDispatch_el _ (CsiState.gate_unmarked hi hp 0x4B), harg, eraseLine_pstate v (.csi S),
        eraseLine_pstate]
      split <;> rfl
  · rw [csiDispatch_ignored _ _ (s := { closed S with priv := 0x3F }) hi,
      csiDispatch_ignored _ _ hi]

end Terminal.Vt.Marked
