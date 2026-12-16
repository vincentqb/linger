module

public import Terminal.CoreSpec.Classes
import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Reads

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What the terminal does with a token the mediator does not show as written

From a boundary, a token the mediator withholds or owns (`Stream.Token.verdict`) leaves the
terminal as it was, up to the character REP would repeat, which a DEL after it clears
(`ignores_feed`): what reaches the terminal of it, a control, an escape, a string, an OSC or a
control sequence, is one the terminal does nothing with (`hidden_feed`). A token the mediator
rewrites leaves the terminal, up to the same character, as the bytes it is rewritten to do
(`rewrites_feed`): SUB as CAN then `␦`, a stray byte as U+FFFD, a designation of a set the
terminal shows as ASCII as one of ASCII, and a control sequence as one the terminal reads the
same parameters, modes or SGR entries of (`csi_rw`, `long_rw`). -/

namespace Terminal.Vt.Hidden

open Terminal.Render

/-- Closes a goal about bytes by reading them, and the bytes the hypotheses bound, as numbers. -/
local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              decide_eq_false_iff_not, Bool.not_eq_true, not_and, not_or] at *) <;>
        omega))

/-- Splits a hypothesis `h` that equates two verdicts, closing each case in which they differ. -/
local macro "refute " h:ident : tactic =>
  `(tactic|
    repeat'
      (first
        | (cases $h:ident; done)
        | split at $h:ident))

theorem ignores_of {v : Vt} (hb : v.atBoundary = true) {bytes : List UInt8}
    (h : v.feed bytes = { v with last := none }) : (v.feed bytes).feed [0x7F] = v.feed [0x7F] := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  rw [h, Conform.del_feed hg hu, Conform.del_feed (v := { v with last := none }) hg hu]

theorem ctl_idle (v : Vt) {b : UInt8} (h : Stream.controlVerdict b = .withheld) : v.ctl b = v := by
  unfold Vt.ctl
  split
  all_goals
    first
    | rfl
    | (unfold Stream.controlVerdict at h; cases h)

theorem control_idle {v : Vt} (hb : v.atBoundary = true) {b : UInt8}
    (ok : (Stream.Token.control b).Ok) (h : Stream.controlVerdict b = .withheld) :
    v.feed (Stream.Token.control b).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  rcases ok with ⟨h1, h2⟩ | rfl
  · show v.feed [b] = _
    rw [Conform.ctl_feed b h1 h2 hg hu, ctl_idle v h]
  · exact Conform.del_feed hg hu

theorem stepEsc_idle (v : Vt) {f : UInt8} (ok : (Stream.Token.esc f).Ok)
    (h : Stream.escVerdict f = .withheld) : Vt.stepEsc v f = { v with pstate := .ground } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ok
  obtain ⟨hf, hcn, hh⟩ := plain_of_bounds h1 h2
  unfold Vt.stepEsc
  rw [hf]
  dsimp only
  rw [hcn, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  split
  all_goals
    first
    | (exfalso; contradiction)
    | skip
  · have e1 : ¬((decide (f ≥ 32) && decide (f ≤ 47)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le]
      simp
      have := UInt8.le_iff_toNat_le.mp h1
      simp only [UInt8.reduceToNat] at this
      omega
    have e2 : (decide (f ≥ 48) && decide (f ≤ 126)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
      exact ⟨h1, h2⟩
    rw [ite_eq_right e1, ite_eq_left e2]

theorem esc_idle {v : Vt} (hb : v.atBoundary = true) {f : UInt8} (ok : (Stream.Token.esc f).Ok)
    (h : Stream.escVerdict f = .withheld) :
    v.feed (Stream.Token.esc f).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  show v.feed [0x1B, f] = _
  have hs := stepEsc_idle { v with pstate := .esc } ok h
  rw [Conform.esc_feed_ground f hg hu (by rw [hs])
      (by
        rw [hs]; exact hu),
    hs]
  exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)

theorem escInter_step {w : Vt} {x : UInt8} (hw : w.pstate = .escInter x) (hz : w.u8need = 0)
    {j : UInt8} (h1 : 0x20 ≤ j) (h2 : j ≤ 0x2F) : w.step j = { w with pstate := .escInter 0 } := by
  rw [step_of_escInter_quiet j hw hz]
  have hs : w.stepEscInter x j = { w with pstate := .escInter 0 } := by
    unfold Vt.stepEscInter
    have hf : fold j = j := fold_of_lt (by u8)
    have e0 : (j == 0x18 || j == 0x1A) = false := by u8
    have e1 : ¬(0x80 ≤ j) := by u8
    have e2 : (j ≥ 0x30 && j ≤ 0x7E) = false := by u8
    have e3 : (j == 0x1B) = false := by u8
    have e4 : (j ≥ 0x20 && j ≤ 0x2F) = true := by u8
    simp only [hf, e0, e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte]
  rw [hs]
  exact settle_of_ps _ (by simp)

theorem escInter_run :
    ∀ (js : List UInt8) (w : Vt) (x : UInt8),
      w.pstate = .escInter x →
        w.u8need = 0 →
        (∀ b ∈ js, 0x20 ≤ b ∧ b ≤ 0x2F) → js ≠ [] → w.feed js = { w with pstate := .escInter 0 }
  | [], _, _, _, _, _, h => absurd rfl h
  | [j], w, x, hw, hz, hj, _ => by
    obtain ⟨h1, h2⟩ := hj j List.mem_cons_self
    rw [feed1, escInter_step hw hz h1 h2]
  | j :: k :: js, w, x, hw, hz, hj, _ => by
    obtain ⟨h1, h2⟩ := hj j List.mem_cons_self
    rw [feed_cons, escInter_step hw hz h1 h2,
      escInter_run (k :: js) { w with pstate := .escInter 0 } 0 rfl hz
        (fun b hb => hj b (List.mem_cons_of_mem _ hb)) (List.cons_ne_nil _ _)]

theorem escSeq_designates {is : List UInt8} {f : UInt8}
    (h : Stream.escSeqVerdict is f = .withheld) : is ≠ [0x28] ∧ is ≠ [0x29] := by
  constructor <;> rintro rfl <;> unfold Stream.escSeqVerdict at h <;> refute h <;> simp_all

theorem escSeq_idle {v : Vt} (hb : v.atBoundary = true) {is : List UInt8} {f : UInt8}
    (ok : (Stream.Token.escSeq is f).Ok) (h : Stream.escSeqVerdict is f = .withheld) :
    v.feed (Stream.Token.escSeq is f).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  obtain ⟨h28, h29⟩ := escSeq_designates h
  obtain ⟨hne, hi, hf1, hf2⟩ := ok
  obtain ⟨i₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, h2⟩ := hi i₁ List.mem_cons_self
  have hbytes : (Stream.Token.escSeq (i₁ :: rest) f).bytes = [0x1B, i₁] ++ rest ++ [f] := by
    simp [Stream.Token.bytes]
  rw [hbytes, Vt.feed_append, Vt.feed_append, feed2, esc_step_eq hg hu,
    step_esc_intermediate (v := { v with pstate := .esc }) i₁ rfl h1 h2,
    abortUtf8_of_uz (v := { v with pstate := .esc }) i₁ hu, feed1]
  have hy :
    ∃ y,
      ({ { v with pstate := .esc } with pstate := .escInter i₁ } : Vt).feed rest =
          { v with pstate := .escInter y } ∧
        y ≠ 0x28 ∧ y ≠ 0x29 := by
    cases rest with
    | nil => refine ⟨i₁, rfl, fun h' => h28 (by rw [h']), fun h' => h29 (by rw [h'])⟩
    | cons j js =>
      exact
        ⟨0,
          escInter_run (j :: js) _ i₁ rfl hu (fun b hb => hi b (List.mem_cons_of_mem _ hb))
            (List.cons_ne_nil _ _),
          by decide, by decide⟩
  obtain ⟨y, hy, hy28, hy29⟩ := hy
  rw [hy, step_of_escInter_quiet (v := { v with pstate := .escInter y }) f rfl hu,
    stepEscInter_final _ y f hf1 hf2, ite_eq_right (by simpa using hy28),
    ite_eq_right (by simpa using hy29), settle_false (by rfl) (by exact hu)]
  exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)

theorem str_idle {v : Vt} (hb : v.atBoundary = true) {i : UInt8} {d : List UInt8}
    (ok : (Stream.Token.str i d).Ok) :
    v.feed (Stream.Token.str i d).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  obtain ⟨hi, hd⟩ := ok
  have hs : ∃ sos, v.feed [0x1B, i] = { v with pstate := .str sos false } := by
    rw [Conform.esc_feed i hg hu]
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨sos, hs⟩ := hs
  exact Conform.str_feed [0x1B, i] d hg hu hd hs

theorem title_unhidden (both : Bool) {rest : List UInt8} {t : String}
    (hf : String.fromUTF8? ⟨rest.toArray⟩ = some t) :
    Stream.titleVerdict both ((if both then 0x30 else 0x32) :: 0x3B :: rest) =
      .reads [.title both t] := by
  unfold Stream.titleVerdict
  rw [ite_eq_right (by simp)]
  show
    (match String.fromUTF8? ⟨rest.toArray⟩ with
      | some t => Stream.Verdict.reads [.title both t]
      | none => .withheld) =
      _
  rw [hf]

theorem retitle_hidden {p : List UInt8}
    (h : Stream.oscVerdict p = .withheld ∨ (Stream.oscQuery p || Stream.oscAsks p) = true)
    (title : String) (st : Bool) : Stream.Token.retitle title (.osc p st) = title := by
  unfold Stream.Token.retitle
  split
  · rename_i _ _ heq
    injection heq with hp
    subst hp
    rcases h with h | h
    · cases h
    · cases h
  · rename_i _ _ heq
    injection heq with hp
    subst hp
    rcases h with h | h
    · cases h
    · cases h
  · rename_i _ rest _ heq
    injection heq with hp
    subst hp
    cases hf : String.fromUTF8? ⟨rest.toArray⟩ with
    | none => rfl
    | some t =>
      exfalso
      rcases h with h | h
      · have hv :
          Stream.oscVerdict (0x30 :: 0x3B :: rest) =
            Stream.titleVerdict true ((if true then 0x30 else 0x32) :: 0x3B :: rest) :=
          rfl
        rw [hv, title_unhidden true hf] at h
        cases h
      · have hq :
          (Stream.oscQuery (0x30 :: 0x3B :: rest) || Stream.oscAsks (0x30 :: 0x3B :: rest)) =
            false :=
          rfl
        rw [hq] at h
        cases h
  · rename_i _ rest _ heq
    injection heq with hp
    subst hp
    cases hf : String.fromUTF8? ⟨rest.toArray⟩ with
    | none => rfl
    | some t =>
      exfalso
      rcases h with h | h
      · have hv :
          Stream.oscVerdict (0x32 :: 0x3B :: rest) =
            Stream.titleVerdict false ((if false then 0x30 else 0x32) :: 0x3B :: rest) :=
          rfl
        rw [hv, title_unhidden false hf] at h
        cases h
      · have hq :
          (Stream.oscQuery (0x32 :: 0x3B :: rest) || Stream.oscAsks (0x32 :: 0x3B :: rest)) =
            false :=
          rfl
        rw [hq] at h
        cases h
  · rfl

theorem osc_idle {v : Vt} (hb : v.atBoundary = true) {p : List UInt8} {st : Bool}
    (ok : (Stream.Token.osc p st).Ok)
    (h : Stream.oscVerdict p = .withheld ∨ (Stream.oscQuery p || Stream.oscAsks p) = true) :
    v.feed (Stream.Token.osc p st).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  rw [Conform.osc_token_feed hg hu p st ok, frame_oscFinish]
  obtain ⟨e1, e2, -⟩ :=
    Conform.oscFinish_title { v with pstate := .osc (#[] ++ p.toArray) false } (#[] ++ p.toArray) st
  have hacc : ((#[] : Array UInt8) ++ p.toArray).toList = p := by simp
  rw [e1, e2, hacc, retitle_hidden h]
  exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)

theorem with_u8 {v : Vt} (hu : v.u8need = 0) (ha : v.u8acc = 0) :
    ({ v with
          u8need := 0, u8acc := 0, last := none } :
        Vt) =
      { v with last := none } := by
  rcases v with ⟨⟩
  simp_all

theorem char_idle {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) {c : Char}
    (ok : (Stream.Token.char c).Ok) (h : Stream.charVerdict c = .withheld) :
    v.feed (Stream.Token.char c).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have ha : v.u8acc = 0 := u8Ok_of_liveReachable hv hu
  have hc : c.toNat < 0xA0 := by
    unfold Stream.charVerdict at h
    by_cases hc : c.toNat < 0xA0
    · exact hc
    · rw [ite_eq_right hc] at h
      refute h
  rw [show (Stream.Token.char c).bytes = String.utf8EncodeChar c from rfl,
    (Mediation.char_at hg hu c ok).2, ite_eq_left hc]
  exact with_u8 hu ha

/-! ## The terminal's dispatch, idle -/

/-- The final bytes the terminal dispatches a control sequence on. -/
abbrev vtFinals : List UInt8 :=
  [0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x50, 0x53,
    0x54, 0x58, 0x5A, 0x60, 0x61, 0x62, 0x64, 0x65, 0x66, 0x67, 0x68, 0x6C, 0x6D, 0x72, 0x73, 0x75]

theorem d_other (v : Vt) (s : CsiState) {f : UInt8} (hf : f ∉ vtFinals) :
    v.csiDispatch s f = v := by
  unfold Vt.csiDispatch
  split
  · rfl
  · split
    all_goals
      first
      | (exfalso; exact hf (by decide))
      | rfl

theorem d54_idle (v : Vt) {s : CsiState} (h : Reads.Taken s 0x54) (hp : 2 ≤ s.params.size) :
    v.csiDispatch s 0x54 = v := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false h)]
  show (if s.params.size ≤ 1 then _ else v) = v
  rw [ite_eq_right (by omega)]

theorem eraseScreen_idle (v : Vt) {n : Nat} (hn : 4 ≤ n) : v.eraseScreen n = v := by
  unfold Vt.eraseScreen
  split
  all_goals
    first
    | omega
    | rfl

theorem eraseLine_idle (v : Vt) {n : Nat} (hn : 3 ≤ n) : v.eraseLine n = v := by
  unfold Vt.eraseLine
  split
  all_goals
    first
    | omega
    | rfl

theorem setMode_ansi_idle (v : Vt) {n : Nat} (hn : Stream.ansiMode n = none) (on : Bool) :
    v.setMode false n on = v := by
  unfold Vt.setMode
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · cases hn
  · rfl

theorem setMode_dec_idle (v : Vt) {n : Nat} {on : Bool} (hn : Stream.decMode on n = none) :
    v.setMode true n on = v := by
  unfold Vt.setMode
  simp only [↓reduceIte]
  split
  all_goals
    first
    | (exfalso; cases hn)
    | rfl

theorem setModes_idle (priv on : Bool) :
    ∀ (ps : List (Nat × Bool)) (v : Vt),
      (∀ p ∈ ps, ∀ w : Vt, w.setMode priv p.1 on = w) → v.setModes priv ps on = v
  | [], _, _ => rfl
  | p :: ps, v, h => by
    unfold Vt.setModes
    rw [List.foldl_cons, h p List.mem_cons_self v]
    exact setModes_idle priv on ps v fun q hq => h q (List.mem_cons_of_mem p hq)

theorem ansi_withheld {on : Bool} {ns : List Nat} {final : UInt8}
    (h : Stream.modesVerdict false on ns final = .withheld) :
    ∀ n ∈ ns, Stream.ansiMode n = none := by
  unfold Stream.modesVerdict at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hk
    intro n hn
    simpa using List.filter_eq_nil_iff.1 hk n hn
  · split at h
    · split at h <;> cases h
    · cases h

theorem dec_withheld {on : Bool} {ns : List Nat} {final : UInt8}
    (h : Stream.modesVerdict true on ns final = .withheld) :
    ∀ n ∈ ns, Stream.decMode on n = none := by
  unfold Stream.modesVerdict at h
  simp only [↓reduceIte] at h
  split at h
  · rename_i hk
    intro n hn
    simpa using List.filter_eq_nil_iff.1 hk n hn
  · split at h
    · split at h <;> cases h
    · cases h

theorem go_nil (p : Pen) : Vt.applySgr.go p [] = p := by
  conv =>
    lhs; unfold Vt.applySgr.go

theorem go_sub (p : Pen) (a : Nat) (rest : List (Nat × Bool)) :
    Vt.applySgr.go p ((a, true) :: rest) = Vt.applySgr.go p rest := by
  conv =>
    lhs; unfold Vt.applySgr.go

theorem go_code_sub (p : Pen) {n : Nat} (hn : ¬(n = 38 ∨ n = 48 ∨ n = 58)) (k : Nat)
    (tail : List (Nat × Bool)) :
    Vt.applySgr.go p ((n, false) :: (k, true) :: tail) =
      Vt.applySgr.go (Vt.sgrSub p n k) ((k, true) :: tail) := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_right
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]

theorem go_code_attr (p : Pen) {n : Nat} (hn : ¬(n = 38 ∨ n = 48 ∨ n = 58))
    {rest : List (Nat × Bool)}
    (hr : ∀ (k : Nat) (tail : List (Nat × Bool)), rest = (k, true) :: tail → False) :
    Vt.applySgr.go p ((n, false) :: rest) = Vt.applySgr.go (Vt.sgrAttr p n) rest := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_right
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · exact (hr _ _ rfl).elim
  · rfl

theorem go_five (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48 ∨ n = 58) (s t : Bool) (i : Nat)
    (r : List (Nat × Bool)) :
    Vt.applySgr.go p ((n, false) :: (5, s) :: (i, t) :: r) =
      Vt.applySgr.go
        (if n == 38 then { p with fg := color256 i }
        else if n == 48 then { p with bg := color256 i } else p)
        r := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  rfl

theorem go_colon (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48 ∨ n = 58) (s : Bool) (x r1 g1 b1 : Nat)
    (r : List (Nat × Bool)) :
    Vt.applySgr.go p
        ((n, false) :: (2, s) :: (x, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r) =
      Vt.applySgr.go
        (if n == 38 then
          { p with
            fg :=
              .rgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                (UInt8.ofNat (min b1 255)) }
        else
          if n == 48 then
            { p with
              bg :=
                .rgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                  (UInt8.ofNat (min b1 255)) }
          else p)
        r := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  rfl

theorem go_semi (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48 ∨ n = 58) (s : Bool) (r1 : Nat)
    (s1 : Bool) (g1 : Nat) (s2 : Bool) (b1 : Nat) (s3 : Bool) (r : List (Nat × Bool))
    (hc :
      ∀ (b : Nat) (r' : List (Nat × Bool)),
        s1 = true → s2 = true → r = (b, true) :: r' → s3 = true → False) :
    Vt.applySgr.go p ((n, false) :: (2, s) :: (r1, s1) :: (g1, s2) :: (b1, s3) :: r) =
      Vt.applySgr.go
        (if n == 38 then
          { p with
            fg :=
              .rgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                (UInt8.ofNat (min b1 255)) }
        else
          if n == 48 then
            { p with
              bg :=
                .rgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                  (UInt8.ofNat (min b1 255)) }
          else p)
        r := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · rename_i heq
    simp at heq
  · rename_i heq
    simp only [List.cons.injEq, Prod.mk.injEq] at heq
    obtain ⟨⟨-, -⟩, ⟨-, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := heq
    exact (hc _ _ rfl rfl rfl rfl).elim
  · rename_i heq
    simp only [List.cons.injEq, Prod.mk.injEq] at heq
    obtain ⟨⟨-, -⟩, ⟨rfl, -⟩, ⟨rfl, -⟩, ⟨rfl, -⟩, rfl⟩ := heq
    rfl
  · next _ _ _ h3 => exact (h3 s r1 s1 g1 s2 b1 s3 r rfl).elim

theorem go_two (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48) (s : Bool) {r : List (Nat × Bool)}
    (h4 :
      ∀ (fst r1 g1 b1 : Nat) (r' : List (Nat × Bool)),
        r = (fst, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r' → False)
    (h5 :
      ∀ (r1 : Nat) (s1 : Bool) (g1 : Nat) (s2 : Bool) (b1 : Nat) (s3 : Bool)
        (r' : List (Nat × Bool)), r = (r1, s1) :: (g1, s2) :: (b1, s3) :: r' → False) :
    Vt.applySgr.go p ((n, false) :: (2, s) :: r) = Vt.applySgr.go p r := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · rename_i heq
    simp at heq
  · rename_i heq
    simp only [List.cons.injEq, Prod.mk.injEq] at heq
    exact (h4 _ _ _ _ _ heq.2).elim
  · rename_i heq
    simp only [List.cons.injEq, Prod.mk.injEq] at heq
    exact (h5 _ _ _ _ _ _ _ heq.2).elim
  · rw [ite_eq_right
        (by
          simp only [beq_iff_eq]; omega)]
    rfl

theorem go_ext_other (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48) {rest : List (Nat × Bool)}
    (h5 :
      ∀ (s : Bool) (i : Nat) (t : Bool) (r : List (Nat × Bool)),
        rest = (5, s) :: (i, t) :: r → False)
    (h2 : ∀ (s : Bool) (r : List (Nat × Bool)), rest = (2, s) :: r → False) :
    Vt.applySgr.go p ((n, false) :: rest) = p := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · exact (h5 _ _ _ _ rfl).elim
  · exact (h2 _ _ rfl).elim
  · exact (h2 _ _ rfl).elim
  · rw [ite_eq_right
        (by
          simp only [beq_iff_eq]; omega)]
    split
    · exact (h2 _ _ rfl).elim
    · rfl

theorem go_58_rest (p : Pen) {rest : List (Nat × Bool)}
    (h5 :
      ∀ (s : Bool) (i : Nat) (t : Bool) (r : List (Nat × Bool)),
        rest = (5, s) :: (i, t) :: r → False)
    (hc :
      ∀ (s : Bool) (x r1 g1 b1 : Nat) (r : List (Nat × Bool)),
        rest = (2, s) :: (x, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r → False)
    (hs :
      ∀ (s : Bool) (r1 : Nat) (s1 : Bool) (g1 : Nat) (s2 : Bool) (b1 : Nat) (s3 : Bool)
        (r : List (Nat × Bool)), rest = (2, s) :: (r1, s1) :: (g1, s2) :: (b1, s3) :: r → False) :
    Vt.applySgr.go p ((58, false) :: rest) = Vt.applySgr.go p rest := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left (by decide)]
  split
  · exact (h5 _ _ _ _ rfl).elim
  · exact (hc _ _ _ _ _ _ rfl).elim
  · exact (hs _ _ _ _ _ _ _ _ rfl).elim
  · rw [ite_eq_left (by decide)]

theorem go_skip (p : Pen) :
    ∀ (l Y : List (Nat × Bool)),
      (∀ x ∈ l, x.2 = true) → Vt.applySgr.go p (l ++ Y) = Vt.applySgr.go p Y
  | [], _, _ => rfl
  | (a, b) :: l, Y, h => by
    have hb : b = true := h (a, b) List.mem_cons_self
    subst hb
    rw [List.cons_append, go_sub]
    exact go_skip p l Y fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem code_none {n : Nat} (h : Stream.sgrCode n = []) :
    n ≠ 0 ∧
      n ≠ 1 ∧
      n ≠ 2 ∧
      n ≠ 3 ∧
      n ≠ 4 ∧
      n ≠ 5 ∧
      n ≠ 6 ∧
      n ≠ 7 ∧
      n ≠ 8 ∧
      n ≠ 9 ∧
      n ≠ 21 ∧
      n ≠ 22 ∧
      n ≠ 23 ∧
      n ≠ 24 ∧
      n ≠ 25 ∧
      n ≠ 27 ∧
      n ≠ 28 ∧
      n ≠ 29 ∧
      ¬(30 ≤ n ∧ n ≤ 37) ∧
      n ≠ 39 ∧ ¬(40 ≤ n ∧ n ≤ 47) ∧ n ≠ 49 ∧ ¬(90 ≤ n ∧ n ≤ 97) ∧ ¬(100 ≤ n ∧ n ≤ 107) := by
  unfold Stream.sgrCode at h
  split at h
  all_goals
    first
    | (cases h; done)
    | skip
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h0 h1 h2 h3 h4 h7 h8 h21 h24 h28 h39 h49 hf hb hd
  simp only [imp_false, not_or, not_and] at *
  omega

theorem attr_idle (p : Pen) {n : Nat} (h : Stream.sgrCode n = []) : Vt.sgrAttr p n = p := by
  obtain
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h21, h22, h23, h24, h25, h27, h28, h29, h30, h39, h40,
      h49, h90, h100⟩ :=
    code_none h
  unfold Vt.sgrAttr
  repeat
    rw [ite_eq_right
        (by
          simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          omega)]

theorem sub_idle (p : Pen) {n k : Nat} (h : ¬(n = 4 ∧ k ≤ 5)) : Vt.sgrSub p n k = p := by
  unfold Vt.sgrSub
  by_cases hn : n = 4
  · subst hn
    rw [ite_eq_left (by decide),
      ite_eq_right
        (by
          simp only [beq_iff_eq]; omega),
      ite_eq_right
        (by
          simp only [beq_iff_eq]; omega),
      ite_eq_right (by omega)]
  · rw [ite_eq_right (by simpa using hn)]

/-- An entry's parameters begin with one no colon introduces. -/
def Lead (e : Stream.SgrEntry) : Prop := ∃ y ys, e.params = y :: ys ∧ y.2 = false

theorem lead_ref (a : Ref.Sgr) : Lead (.ref a) := by cases a <;> exact ⟨_, _, rfl, rfl⟩

theorem code_lead (n : Nat) : ∀ e ∈ Stream.sgrCode n, Lead e := by
  unfold Stream.sgrCode
  split
  all_goals
    first
    | (intro e he; rw [List.mem_singleton.1 he]; exact lead_ref _)
    | skip
  split
  · intro e he; rw [List.mem_singleton.1 he]; exact lead_ref _
  split
  · intro e he; rw [List.mem_singleton.1 he]; exact lead_ref _
  split
  · intro e he; rw [List.mem_singleton.1 he]; exact ⟨_, _, rfl, rfl⟩
  · intro e he; cases he

theorem entries_lead (ps : List (Nat × Bool)) : ∀ e ∈ Stream.sgrEntries ps, Lead e := by
  fun_induction Stream.sgrEntries ps
  case case1 =>
    intro e he; cases he
  case case2 ih => exact ih
  case case3 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact lead_ref _
    · exact ih e he
  case case4 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact lead_ref _
    · exact ih e he
  case case5 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact lead_ref _
    · exact ih e he
  case case6 ih => exact ih
  case case7 =>
    intro e he; cases he
  case case8 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, _, rfl, rfl⟩
    · exact ih e he
  case case9 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, _, rfl, rfl⟩
    · exact ih e he
  case case10 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, _, rfl, rfl⟩
    · exact ih e he
  case case11 ih => exact ih
  case case12 n rest _ _ ih =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · split at he
      · split at he
        · rw [List.mem_singleton.1 he]; exact ⟨_, _, rfl, rfl⟩
        · cases he
      · exact code_lead n e he
    · exact ih e he

theorem flat_head (ps : List (Nat × Bool)) (b : Nat) (r : List (Nat × Bool))
    (h : (Stream.sgrEntries ps).flatMap Stream.SgrEntry.params = (b, true) :: r) : False := by
  have hl := entries_lead ps
  cases he : Stream.sgrEntries ps with
  | nil =>
    rw [he] at h; cases h
  | cons e
    es =>
    obtain ⟨y, ys, hy, hf⟩ :=
      hl e
        (by
          rw [he]; exact List.mem_cons_self)
    rw [he, List.flatMap_cons, hy, List.cons_append] at h
    injection h with h1
    rw [h1] at hf
    cases hf

theorem code_flat {n : Nat} (h : Stream.sgrCode n ≠ []) :
    (Stream.sgrCode n).flatMap Stream.SgrEntry.params = [(n, false)] := by
  revert h
  unfold Stream.sgrCode
  split
  all_goals
    first
    | (intro; rfl)
    | skip
  split
  · intro; simp [Stream.SgrEntry.params, Ref.Sgr.params]; omega
  split
  · intro; simp [Stream.SgrEntry.params, Ref.Sgr.params]; omega
  split
  · intro; rfl
  · intro h; exact absurd rfl h

theorem u8_min' (i : UInt8) : UInt8.ofNat (min i.toNat 255) = i := by
  have h := i.toNat_lt
  rw [Nat.min_eq_left (by omega), UInt8.ofNat_toNat]

theorem color_toNat (i : Nat) : color256 (UInt8.ofNat (min i 255)).toNat = color256 i := by
  unfold color256
  rw [u8_min']

theorem ofNat_min (x : Nat) : (UInt8.ofNat (min x 255)).toNat = min x 255 := by
  simp [UInt8.toNat_ofNat']
  omega

theorem min_toNat (x : Nat) : min (UInt8.ofNat (min x 255)).toNat 255 = min x 255 := by
  rw [ofNat_min]
  omega

theorem go_entries (ps : List (Nat × Bool)) :
    ∀ p : Pen,
      Vt.applySgr.go p ps =
        Vt.applySgr.go p ((Stream.sgrEntries ps).flatMap Stream.SgrEntry.params) := by
  fun_induction Stream.sgrEntries ps
  case case1 =>
    intro p; rfl
  case case2 fst rest ih =>
    intro p; rw [go_sub]; exact ih p
  case case3 n hn s i t r ih =>
    intro p
    rw [go_five p (by omega) s t i r, ih, List.flatMap_cons]
    rcases hn with rfl | rfl
    · show
        _ =
          Vt.applySgr.go p
            ((38, false) :: (5, false) :: ((UInt8.ofNat (min i 255)).toNat, false) :: _)
      rw [go_five p (by omega), color_toNat]
      rfl
    · show
        _ =
          Vt.applySgr.go p
            ((48, false) :: (5, false) :: ((UInt8.ofNat (min i 255)).toNat, false) :: _)
      rw [go_five p (by omega), color_toNat]
      rfl
  case case4 n hn s x r1 g1 b1 r ih =>
    intro p
    rw [go_colon p (by omega) s x r1 g1 b1 r, ih, List.flatMap_cons]
    rcases hn with rfl | rfl
    · show
        _ =
          Vt.applySgr.go p
            ((38, false) ::
              (2, false) ::
              ((UInt8.ofNat (min r1 255)).toNat, false) ::
              ((UInt8.ofNat (min g1 255)).toNat, false) ::
              ((UInt8.ofNat (min b1 255)).toNat, false) :: _)
      rw [go_semi p (by omega) false _ false _ false _ false _ (by simp), min_toNat, min_toNat,
        min_toNat]
      rfl
    · show
        _ =
          Vt.applySgr.go p
            ((48, false) ::
              (2, false) ::
              ((UInt8.ofNat (min r1 255)).toNat, false) ::
              ((UInt8.ofNat (min g1 255)).toNat, false) ::
              ((UInt8.ofNat (min b1 255)).toNat, false) :: _)
      rw [go_semi p (by omega) false _ false _ false _ false _ (by simp), min_toNat, min_toNat,
        min_toNat]
      rfl
  case case5 n hn s r1 s1 g1 s2 b1 s3 r hc ih =>
    intro p
    rw [go_semi p (by omega) s r1 s1 g1 s2 b1 s3 r hc, ih, List.flatMap_cons]
    rcases hn with rfl | rfl
    · show
        _ =
          Vt.applySgr.go p
            ((38, false) ::
              (2, false) ::
              ((UInt8.ofNat (min r1 255)).toNat, false) ::
              ((UInt8.ofNat (min g1 255)).toNat, false) ::
              ((UInt8.ofNat (min b1 255)).toNat, false) :: _)
      rw [go_semi p (by omega) false _ false _ false _ false _ (by simp), min_toNat, min_toNat,
        min_toNat]
      rfl
    · show
        _ =
          Vt.applySgr.go p
            ((48, false) ::
              (2, false) ::
              ((UInt8.ofNat (min r1 255)).toNat, false) ::
              ((UInt8.ofNat (min g1 255)).toNat, false) ::
              ((UInt8.ofNat (min b1 255)).toNat, false) :: _)
      rw [go_semi p (by omega) false _ false _ false _ false _ (by simp), min_toNat, min_toNat,
        min_toNat]
      rfl
  case case6 n hn s r h4 h5 ih =>
    intro p
    rw [go_two p hn s h4 h5]
    exact ih p
  case case7 n rest hn h5 hc hs h2 =>
    intro p
    rw [go_ext_other p hn (fun s i t r h => h5 s i t r h) (fun s r h => h2 s r h)]
    rfl
  case case8 s5 i si r _ ih =>
    intro p
    rw [go_five p (by omega) s5 si i r, ih, List.flatMap_cons]
    show _ = Vt.applySgr.go p ((58, false) :: (5, s5) :: (i, si) :: _)
    rw [go_five p (by omega)]
    rfl
  case case9 s2 cs r1 g1 b1 r _ ih =>
    intro p
    rw [go_colon p (by omega) s2 cs r1 g1 b1 r, ih, List.flatMap_cons]
    show
      _ =
        Vt.applySgr.go p
          ((58, false) :: (2, s2) :: (cs, true) :: (r1, true) :: (g1, true) :: (b1, true) :: _)
    rw [go_colon p (by omega)]
    rfl
  case case10 s2 r1 sr g1 sg b1 sb r hc _ ih =>
    intro p
    rw [go_semi p (by omega) s2 r1 sr g1 sg b1 sb r hc, ih, List.flatMap_cons]
    show
      _ =
        Vt.applySgr.go p
          ((58, false) ::
            (2, s2) ::
            (r1, sr) ::
            (g1, sg) :: (b1, sb) :: List.flatMap Stream.SgrEntry.params (Stream.sgrEntries r))
    rw [go_semi (n := 58) p (by decide) s2 r1 sr g1 sg b1 sb _
        (fun b r' _ _ h _ => flat_head r b r' h)]
  case case11 r h5 hc hs _ ih =>
    intro p
    rw [go_58_rest p h5 hc hs]
    exact ih p
  case case12 n rest h1 h2 ih =>
    intro p
    have hn : ¬(n = 38 ∨ n = 48 ∨ n = 58) := by omega
    rw [List.flatMap_append]
    rcases rest with _ | ⟨⟨k, _ | _⟩, tail⟩
    · rw [go_code_attr p hn (fun _ _ h => by cases h), go_nil]
      show _ = Vt.applySgr.go p ((Stream.sgrCode n).flatMap Stream.SgrEntry.params ++ [])
      by_cases hc : Stream.sgrCode n = []
      · rw [hc, attr_idle p hc]
        rfl
      · rw [code_flat hc, List.singleton_append, go_code_attr p hn (fun _ _ h => by cases h),
          go_nil]
    · rw [go_code_attr p hn (fun _ _ h => by cases h), ih]
      show
        _ =
          Vt.applySgr.go p
            ((Stream.sgrCode n).flatMap Stream.SgrEntry.params ++
              (Stream.sgrEntries ((k, false) :: tail)).flatMap Stream.SgrEntry.params)
      by_cases hc : Stream.sgrCode n = []
      · rw [hc, attr_idle p hc]
        rfl
      · rw [code_flat hc, List.singleton_append,
          go_code_attr p hn (fun b r h => flat_head ((k, false) :: tail) b r h)]
    · rw [go_code_sub p hn k tail, ih]
      show
        _ =
          Vt.applySgr.go p
            ((if n = 4 ∧ k ≤ 5 then
                    [Stream.SgrEntry.departs
                        ((4, false) :: ((k, true) :: tail).takeWhile fun p => p.2)]
                  else []).flatMap
                Stream.SgrEntry.params ++
              (Stream.sgrEntries ((k, true) :: tail)).flatMap Stream.SgrEntry.params)
      by_cases h4 : n = 4 ∧ k ≤ 5
      · obtain ⟨rfl, hk⟩ := h4
        rw [ite_eq_left ⟨rfl, hk⟩, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.takeWhile_cons_of_pos (by rfl)]
        show
          _ =
            Vt.applySgr.go p
              ((4, false) ::
                (k, true) ::
                ((List.takeWhile (fun p => p.2) tail) ++
                  (Stream.sgrEntries ((k, true) :: tail)).flatMap Stream.SgrEntry.params))
        rw [go_code_sub p (by omega) k, go_sub,
          go_skip _ _ _ (fun x hx => List.all_eq_true.1 List.all_takeWhile x hx)]
      · rw [ite_eq_right h4, sub_idle p h4]
        rfl

theorem applySgr_idle (v : Vt) {ps : List (Nat × Bool)} (hne : ps ≠ [])
    (hes : Stream.sgrEntries ps = []) : v.applySgr ps = v := by
  unfold Vt.applySgr
  have he : ps.isEmpty = false := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  rw [go_entries, hes, List.flatMap_nil, go_nil]

/-! ## Withheld sequences with no intermediate byte -/

theorem arg00 {s : CsiState} {qs : List (Nat × Bool)}
    (hq : s.params.toList.map (·.1) = qs.map (·.1)) : s.arg 0 0 = (qs.map (·.1)).getD 0 0 := by
  rw [Reads.arg_of rfl, hq]
  unfold Reads.dflt
  split <;> omega

theorem plain_idle (v : Vt) {s : CsiState} (hp : s.priv = 0) (hi : s.ignore = false)
    {body : List UInt8} {qs : List (Nat × Bool)} (hq : s.params.toList.map (·.1) = qs.map (·.1))
    {f : UInt8} (hf : f ≠ 0x6D) (h : Stream.plainVerdict body qs f = .withheld) :
    v.csiDispatch s f = v := by
  have ht := Reads.taken_plain hp hi
  have ha := arg00 hq
  have hsz : s.params.size = qs.length := by
    have := congrArg List.length hq
    simpa using this
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals
    first
    | cases h; done
    | exact d_other v s (by decide)
    | exact absurd rfl hf
    | rw [Reads.d4A v (ht _), ha]
      split at h
      · cases h
      · split at h
        · split at h <;> cases h
        · exact eraseScreen_idle v (by omega)
    | rw [Reads.d4B v (ht _), ha]
      split at h
      · cases h
      · exact eraseLine_idle v (by omega)
    | rw [Reads.d68 v (ht _), hp]
      exact
        setModes_idle false true _ v
          (fun p hp' w =>
            setMode_ansi_idle w
              (ansi_withheld h p.1
                (by
                  rw [← hq]; exact List.mem_map_of_mem hp'))
              true)
    | rw [Reads.d6C v (ht _), hp]
      exact
        setModes_idle false false _ v
          (fun p hp' w =>
            setMode_ansi_idle w
              (ansi_withheld h p.1
                (by
                  rw [← hq]; exact List.mem_map_of_mem hp'))
              false)
    | split at h
      · cases h
      · exact
          d54_idle v (ht _)
            (by
              simp only [List.length_map] at *; omega)
    | split at h <;> cases h; done
    | refine d_other v s ?_
      simp only [vtFinals, List.mem_cons, List.not_mem_nil, or_false, not_or]
      repeat' constructor
      all_goals assumption

theorem dec_idle (v : Vt) {s : CsiState} (hp : s.priv = 0x3F) (hi : s.ignore = false) {f : UInt8}
    (h : Stream.decVerdict (s.params.toList.map (·.1)) f = .withheld) : v.csiDispatch s f = v := by
  have ha := arg00 (s := s) (qs := s.params.toList) rfl
  unfold Stream.decVerdict at h
  dsimp only at h
  split at h
  all_goals
    first
    | cases h; done
    | rw [Reads.d68 v (Reads.taken_dec hp hi (by decide)), hp]
      exact
        setModes_idle true true _ v
          (fun p hp' w => setMode_dec_idle w (dec_withheld h p.1 (List.mem_map_of_mem hp')))
    | rw [Reads.d6C v (Reads.taken_dec hp hi (by decide)), hp]
      exact
        setModes_idle true false _ v
          (fun p hp' w => setMode_dec_idle w (dec_withheld h p.1 (List.mem_map_of_mem hp')))
    | rw [Reads.d4A v (Reads.taken_dec hp hi (by decide)), ha]
      split at h
      · cases h
      · split at h
        · cases h
        · exact eraseScreen_idle v (by omega)
    | rw [Reads.d4B v (Reads.taken_dec hp hi (by decide)), ha]
      split at h
      · cases h
      · exact eraseLine_idle v (by omega)
    | refine csiDispatch_untaken v ?_
      unfold CsiState.takes
      rw [hp]
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨by decide, Or.inr ?_⟩
      repeat' constructor
      all_goals assumption

theorem withheld_dispatch (v : Vt) {body : List UInt8} {f : UInt8}
    (hin : (Stream.Csi.read body).inters = []) (h : Stream.csiVerdict body f = .withheld) :
    v.csiDispatch (Reads.col body) f = v := by
  have hk := (Mediation.kept_read body).1
  unfold Stream.csiVerdict at h
  dsimp only at h
  split at h
  · rename_i hig
    exact
      csiDispatch_ignored v f
        (by
          rw [Reads.col_ignore]; exact hig)
  · rename_i hig
    have hi : (Reads.col body).ignore = false := by
      rw [Reads.col_ignore]
      simpa using hig
    split at h
    · rename_i hs
      obtain ⟨hm, -, rfl⟩ := hs
      have hp : (Reads.col body).priv = 0 := by
        rw [Reads.col_priv, hm]; rfl
      rw [Reads.d6D v (Reads.taken_plain hp hi _), Reads.col_params]
      unfold Stream.sgrVerdict at h
      split at h
      · cases h
      · rename_i hne
        dsimp only at h
        split at h
        · split at h <;> cases h
        · split at h
          · rename_i hes
            exact applySgr_idle v hne hes
          · cases h
    · rename_i hs
      split at h
      · rename_i hm _
        split at h
        · cases h
        · have hp : (Reads.col body).priv = 0 := by
            rw [Reads.col_priv, hm]; rfl
          exact
            plain_idle v hp hi
              (by
                rw [Reads.col_params]; simp)
              (fun hf => hs ⟨hm, hin, hf⟩) h
      · rename_i hm _
        split at h
        · cases h
        · have hp : (Reads.col body).priv = 0x3F := by
            rw [Reads.col_priv, hm]; rfl
          refine dec_idle v hp hi ?_
          rw [Reads.col_params]
          exact h
      · rename_i heq
        rw [hin] at heq
        cases heq
      · rename_i _ hn h3
        cases hmk : (Stream.Csi.read body).marker with
        | none => exact absurd hin (hn hmk)
        | some m =>
          have hm : m ≠ 0x3F := fun e => h3 (by rw [hmk, e]) hin
          have hk' :=
            hk m
              (by
                show m ∈ (Stream.Csi.read body).marker; simp [hmk])
          have e0 : (m == 0) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            rintro rfl
            exact absurd hk'.1 (by decide)
          have e3 : (m == 0x3F) = false := by simpa using hm
          refine csiDispatch_untaken v ?_
          unfold CsiState.takes
          rw [Reads.col_priv, hmk, Option.getD_some, e0, e3]
          rfl

/-! ## Owned sequences with no intermediate byte -/

theorem requests_final {body : List UInt8} {f : UInt8}
    (h : Stream.csiRequests.contains ([0x1B, 0x5B] ++ body ++ [f]) = true) :
    f ∉ vtFinals ∨ (body = [0x3F] ∧ f = 0x75) := by
  have hm : [0x1B, 0x5B] ++ body ++ [f] ∈ Stream.csiRequests := by simpa using h
  have key :
    ∀ r ∈ Stream.csiRequests, r.getLast? ∉ vtFinals.map some ∨ r = [0x1B, 0x5B, 0x3F, 0x75] := by
    decide
  rcases key _ hm with h1 | h1
  · left
    intro hf
    apply h1
    rw [List.getLast?_append, List.getLast?_singleton]
    exact List.mem_map_of_mem hf
  · right
    have h2 : body ++ [f] = [0x3F] ++ [0x75] := by
      have := congrArg (List.drop 2) h1
      simpa using this
    obtain ⟨hb, hf⟩ := List.append_inj' h2 rfl
    exact ⟨hb, by simpa using hf⟩

theorem asks_dispatch (v : Vt) {body : List UInt8} {f : UInt8}
    (hin : (Stream.Csi.read body).inters = []) (h : (Stream.Csi.read body).asks f = true) :
    v.csiDispatch (Reads.col body) f = v := by
  unfold Stream.Csi.asks at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  all_goals
    first
    | cases h; done
    | exact d_other v _ (by decide)
    | refine csiDispatch_untaken v ?_
      unfold CsiState.takes
      rw [Reads.col_priv, ‹(Stream.Csi.read body).marker = _›]
      decide
    | exfalso
      simp_all

theorem owned_dispatch (v : Vt) {body : List UInt8} {f : UInt8}
    (hin : (Stream.Csi.read body).inters = []) (h : Stream.csiOwned body f = true) :
    v.csiDispatch (Reads.col body) f = v := by
  unfold Stream.csiOwned at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rcases requests_final h with hf | ⟨rfl, rfl⟩
    · exact d_other v _ hf
    · exact csiDispatch_untaken v (by decide)
  · exact asks_dispatch v hin h

theorem csi_hidden {v : Vt} (hb : v.atBoundary = true) {body : List UInt8} {f : UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (h : Stream.csiOwned body f = true ∨ Stream.csiVerdict body f = .withheld) :
    v.feed ([0x1B, 0x5B] ++ body ++ [f]) = { v with last := none } := by
  obtain ⟨hg, -⟩ := (atBoundary_iff v).1 hb
  have hin := Reads.read_inters_body hbody
  have hd : v.csiDispatch (Reads.col body) f = v := by
    rcases h with h | h
    · exact owned_dispatch v hin h
    · exact withheld_dispatch v hin h
  rw [Reads.feed_csi hb hbody h1 h2]
  rw [show Mediation.toVt (body.foldl Stream.Csi.Collect.step {}).close = Reads.col body from rfl,
    hd]
  exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)

/-! ## No verdict but a token's owner's is `owned` -/

theorem modes_ne_owned (priv on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.modesVerdict priv on ns final ≠ .owned := by
  intro h
  unfold Stream.modesVerdict at h
  dsimp only at h
  refute h

theorem sgr_ne_owned (body : List UInt8) (ps : List (Nat × Bool)) :
    Stream.sgrVerdict body ps ≠ .owned := by
  intro h
  unfold Stream.sgrVerdict at h
  dsimp only at h
  refute h

theorem plain_ne_owned (body : List UInt8) (ps : List (Nat × Bool)) (f : UInt8) :
    Stream.plainVerdict body ps f ≠ .owned := by
  intro h
  unfold Stream.plainVerdict at h
  dsimp only at h
  refute h
  all_goals
    first
    | exact modes_ne_owned _ _ _ _ h
    | exact sgr_ne_owned _ _ h

theorem dec_ne_owned (vs : List Nat) (f : UInt8) : Stream.decVerdict vs f ≠ .owned := by
  intro h
  unfold Stream.decVerdict at h
  dsimp only at h
  refute h
  all_goals exact modes_ne_owned _ _ _ _ h

theorem inter_ne_owned (m : Option UInt8) (i f : UInt8) : Stream.interVerdict m i f ≠ .owned := by
  intro h
  unfold Stream.interVerdict at h
  refute h

theorem csiVerdict_ne_owned (body : List UInt8) (f : UInt8) :
    Stream.csiVerdict body f ≠ .owned := by
  intro h
  unfold Stream.csiVerdict at h
  dsimp only at h
  refute h
  all_goals
    first
    | exact sgr_ne_owned _ _ h
    | exact plain_ne_owned _ _ _ h
    | exact dec_ne_owned _ _ h
    | exact inter_ne_owned _ _ _ h

theorem long_ne_owned (c : Stream.Csi) (f : UInt8) : Stream.longVerdict c f ≠ .owned := by
  intro h
  unfold Stream.longVerdict at h
  refute h
  exact csiVerdict_ne_owned _ _ h

theorem unowned_ne_owned : ∀ t : Stream.Token, t.unowned ≠ .owned
  | .text _ => fun h => by cases h
  | .control b => fun h => by
    change Stream.controlVerdict b = _ at h
    unfold Stream.controlVerdict at h
    refute h
  | .csi m ps f => csiVerdict_ne_owned _ _
  | .osc p _ => fun h => by
    change Stream.oscVerdict p = _ at h
    unfold Stream.oscVerdict Stream.titleVerdict Stream.itermVerdict at h
    refute h
  | .str i d => fun h => by
    change Stream.strVerdict i d = _ at h
    unfold Stream.strVerdict at h
    refute h
  | .esc f => fun h => by
    change Stream.escVerdict f = _ at h
    unfold Stream.escVerdict at h
    refute h
  | .raised t _ => fun h => by
    change t.unowned.lowered t.bytes = _ at h
    unfold Stream.Verdict.lowered at h
    split at h
    · cases h
    · exact unowned_ne_owned t h
  | .seq ps is f => fun h => by
    change
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        _ at h
    split at h
    · exact csiVerdict_ne_owned _ _ h
    · exact long_ne_owned _ _ h
  | .escSeq is f => fun h => by
    change Stream.escSeqVerdict is f = _ at h
    unfold Stream.escSeqVerdict at h
    refute h
  | .char c => fun h => by
    change Stream.charVerdict c = _ at h
    unfold Stream.charVerdict at h
    refute h
  | .stray _ => fun h => by cases h

theorem hidden_cases {t : Stream.Token} (h : t.verdict = .withheld ∨ t.verdict = .owned) :
    t.owned = true ∨ t.unowned = .withheld := by
  unfold Stream.Token.verdict at h
  by_cases ho : t.owned = true
  · exact .inl ho
  · rw [ite_eq_right ho] at h
    rcases h with h | h
    · exact .inr h
    · exact absurd h (unowned_ne_owned t)

/-! ## What the terminal reads in parameters as linger writes them -/

theorem step_digit {c : Stream.Csi.Collect} {b : UInt8} (h1 : 0x30 ≤ b) (h2 : b ≤ 0x39)
    (hig : c.ignored = false) (hin : c.inters = []) :
    c.step b =
      { c with
        cur := min (c.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true } := by
  unfold Stream.Csi.Collect.step
  dsimp only
  rw [ite_eq_left ⟨h1, h2⟩, hig, hin]
  rfl

theorem fold_dec (n : Nat) (hn : n ≤ 65535) :
    ∀ c : Stream.Csi.Collect,
      c.ignored = false →
        c.inters = [] →
        c.cur = 0 →
        (Ref.dec n).foldl Stream.Csi.Collect.step c =
          { c with
            cur := n, haveCur := true } := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hig hin hc
    have hd := Mediation.dec_digit n
    rw [Conform.dec_unfold] at hd ⊢
    split
    · rename_i h10
      rw [ite_eq_left h10] at hd
      obtain ⟨d1, d2⟩ := hd _ List.mem_cons_self
      rw [List.foldl_cons, List.foldl_nil, step_digit d1 d2 hig hin, hc]
      have e : (UInt8.ofNat (0x30 + n)).toNat = 0x30 + n := by
        simp [UInt8.toNat_ofNat']
        omega
      rw [e]
      congr 1
      omega
    · rename_i h10
      rw [ite_eq_right h10] at hd
      obtain ⟨d1, d2⟩ := hd _ (List.mem_append_right _ List.mem_cons_self)
      rw [List.foldl_append, ih (n / 10) (by omega) (by omega) c hig hin hc, List.foldl_cons,
        List.foldl_nil,
        step_digit (c :=
          { c with
            cur := n / 10, haveCur := true })
          d1 d2 hig hin]
      have e : (UInt8.ofNat (0x30 + n % 10)).toNat = 0x30 + n % 10 := by
        simp [UInt8.toNat_ofNat']
        omega
      rw [e]
      show
        ({ c with
              cur := min (n / 10 * 10 + (0x30 + n % 10 - 0x30)) 65535, haveCur := true } :
            Stream.Csi.Collect) =
          _
      congr 1
      omega

theorem close_params (c : Stream.Csi.Collect) (is : List UInt8) :
    ({ c with inters := is } : Stream.Csi.Collect).close.params = c.close.params := by
  unfold Stream.Csi.Collect.close Stream.Csi.Collect.push
  by_cases h1 : c.haveCur = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 16 ≤ c.params.length
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c.params = []
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 16 ≤ c.params.length
      · simp only [h3, ↓reduceIte]
      · simp only [h3, ↓reduceIte]

/-- The terminal's collector before its first parameter closes: no sub-parameter pending, and
none first. -/
def HeadOk (c : Stream.Csi.Collect) : Prop :=
  (c.params = [] → c.curSub = false) ∧ ∀ p ∈ c.params.head?, p.2 = false

theorem headOk_push {c : Stream.Csi.Collect} (h : HeadOk c) (sub : Bool) : HeadOk (c.push sub) := by
  unfold Stream.Csi.Collect.push
  split
  · exact h
  · refine ⟨fun hn => absurd hn (by simp), fun p hp => ?_⟩
    have hp' : p ∈ (c.params ++ [(min c.cur 65535, c.curSub)]).head? := hp
    cases hc : c.params with
    | nil =>
      rw [hc] at hp'
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
      rw [← hp']
      exact h.1 hc
    | cons q qs =>
      rw [hc] at hp'
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
      rw [← hp']
      exact
        h.2 q
          (by
            rw [hc]; simp)

theorem headOk_step {c : Stream.Csi.Collect} (h : HeadOk c) (b : UInt8) : HeadOk (c.step b) := by
  unfold Stream.Csi.Collect.step
  dsimp only
  split
  · exact h
  · split
    · exact headOk_push h false
    · split
      · exact headOk_push h true
      · split
        · split
          · exact h
          · exact h
        · split
          · exact h
          · exact h

theorem headOk_close {c : Stream.Csi.Collect} (h : HeadOk c) : HeadOk c.close := by
  unfold Stream.Csi.Collect.close
  split
  · split
    · exact h
    · have hp := headOk_push h false
      unfold Stream.Csi.Collect.push at hp
      rw [ite_eq_right (by omega)] at hp
      exact ⟨fun hn => absurd hn (by simp), hp.2⟩
  · split
    · exact h
    · exact headOk_push h false

theorem headOk_fold :
    ∀ (bs : List UInt8) {c : Stream.Csi.Collect},
      HeadOk c → HeadOk (bs.foldl Stream.Csi.Collect.step c)
  | [], _, h => h
  | b :: bs, _, h => headOk_fold bs (headOk_step h b)

theorem read_head (body : List UInt8) : ∀ p ∈ (Stream.Csi.read body).params.head?, p.2 = false :=
  (headOk_close (headOk_fold body (c := {}) ⟨fun _ => rfl, fun _ h => by simp at h⟩)).2

theorem fold_tail :
    ∀ (rest : List (Nat × Bool)) (c : Stream.Csi.Collect),
      c.ignored = false →
        c.inters = [] →
        c.haveCur = true →
        c.cur ≤ 65535 →
        c.params.length + rest.length ≤ 15 →
        (∀ p ∈ rest, p.1 ≤ 65535) →
        ((rest.flatMap fun p => [if p.2 then (0x3A : UInt8) else 0x3B] ++ Ref.dec p.1).foldl
              Stream.Csi.Collect.step c).close.params =
          c.params ++ (c.cur, c.curSub) :: rest
  | [], c, _, _, hh, hc, hl, _ => by
    have h16 : ¬16 ≤ c.params.length := by
      simp at hl; omega
    simp only [List.flatMap_nil, List.foldl_nil]
    unfold Stream.Csi.Collect.close
    rw [ite_eq_left hh, ite_eq_right h16, Nat.min_eq_left hc]
  | p :: rest, c, hig, hin, hh, hc, hl, hv => by
    have h16 : ¬16 ≤ c.params.length := by
      simp at hl; omega
    have hs :
      c.step (if p.2 then 0x3A else 0x3B) =
        { c with
          params := c.params ++ [(c.cur, c.curSub)], cur := 0, curSub := p.2,
          haveCur := false } := by
      cases hb : p.2
      · show c.step 0x3B = _
        unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
        dsimp only
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h16, hig, hin,
          Nat.min_eq_left hc]
        rfl
      · show c.step 0x3A = _
        unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
        dsimp only
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h16,
          hig, hin, Nat.min_eq_left hc]
        rfl
    have hp1 := hv p List.mem_cons_self
    rw [List.flatMap_cons, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hs,
      fold_dec p.1 hp1
        { c with
          params := c.params ++ [(c.cur, c.curSub)], cur := 0, curSub := p.2, haveCur := false }
        hig hin rfl,
      fold_tail rest
        { c with
          params := c.params ++ [(c.cur, c.curSub)], cur := p.1, curSub := p.2, haveCur := true }
        hig hin rfl hp1
        (by
          simp at hl ⊢; omega)
        (fun q hq => hv q (List.mem_cons_of_mem _ hq))]
    simp

theorem read_subParams {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F)
    {qs : List (Nat × Bool)} (hq : qs.length ≤ 16) (hv : ∀ p ∈ qs, p.1 ≤ 65535)
    (hh : ∀ p ∈ qs.head?, p.2 = false) {is : List UInt8} (hi : ∀ x ∈ is, 0x20 ≤ x ∧ x ≤ 0x2F) :
    (Stream.Csi.read (m.toList ++ Stream.subParams qs ++ is)).params = qs := by
  show ((m.toList ++ Stream.subParams qs ++ is).foldl Stream.Csi.Collect.step {}).close.params = qs
  rw [List.foldl_append, List.foldl_append, Mediation.fold_marker hm, Mediation.fold_inters is _ hi,
    close_params]
  cases qs with
  | nil => rfl
  | cons q rest =>
    obtain ⟨n, b⟩ := q
    have hb : b = false := hh (n, b) (by simp)
    subst hb
    simp only [Stream.subParams]
    have hn := hv _ List.mem_cons_self
    rw [List.foldl_append, fold_dec n hn { marker := m } rfl rfl rfl,
      fold_tail rest { marker := m, cur := n, haveCur := true } rfl rfl rfl hn
        (by
          simp at hq ⊢; omega)
        (fun p hp => hv p (List.mem_cons_of_mem _ hp))]
    rfl

theorem read_spell_params (body : List UInt8) :
    (Stream.Csi.read (Stream.Csi.read body).spelling).params = (Stream.Csi.read body).params :=
  read_subParams (Mediation.kept_read body).1 (Mediation.read_capped body).1
    (Mediation.read_capped body).2 (read_head body) (Mediation.kept_read body).2

theorem col_congr {a b : List UInt8}
    (hi : (Stream.Csi.read a).ignored = (Stream.Csi.read b).ignored)
    (hm : (Stream.Csi.read a).marker = (Stream.Csi.read b).marker)
    (hp : (Stream.Csi.read a).params = (Stream.Csi.read b).params) (v : Vt) (f : UInt8) :
    v.csiDispatch (Reads.col a) f = v.csiDispatch (Reads.col b) f :=
  Reads.dispatch_congr v (by rw [Reads.col_ignore, Reads.col_ignore, hi])
    (by rw [Reads.col_priv, Reads.col_priv, hm])
    (Array.toList_inj.mp (by rw [Reads.col_params, Reads.col_params, hp])) f

theorem long_dispatch (v : Vt) {body : List UInt8} {f : UInt8}
    (hin : (Stream.Csi.read body).inters = [])
    (h : Stream.longVerdict (Stream.Csi.read body) f = .withheld) :
    v.csiDispatch (Reads.col body) f = v := by
  unfold Stream.longVerdict at h
  split at h
  · rename_i hig
    exact
      csiDispatch_ignored v f
        (by
          rw [Reads.col_ignore]; exact hig)
  · rename_i hig
    split at h
    · cases h
    · obtain ⟨hm, hi, hg⟩ := Mediation.read_spelling body
      rw [col_congr
          (by
            rw [hg]; simpa using hig)
          hm.symm (read_spell_params body).symm v f]
      exact withheld_dispatch v (by rw [hi, hin]) h

/-! ## Sequences with an intermediate byte -/

theorem interOf_single {is : List UInt8} {i : UInt8} (h : Mediation.interOf is = i) (h0 : i ≠ 0)
    (hf : i ≠ 0xFF) : is = [i] := by
  match is, h with
  | [], h => exact absurd h.symm h0
  | [j], h =>
    rw [← h]; rfl
  | _ :: _ :: _, h => exact absurd h.symm hf

theorem getD_none {m : Option UInt8} (hk : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) (h : m.getD 0 = 0) :
    m = none := by
  cases m with
  | none => rfl
  | some x =>
    simp only [Option.getD_some] at h
    subst h
    exact absurd (hk 0 rfl).1 (by decide)

theorem interOf_ne {is : List UInt8} (hk : ∀ i ∈ is, 0x20 ≤ i ∧ i ≤ 0x2F) (h : is ≠ []) :
    Mediation.interOf is ≠ 0 := by
  intro h0
  have he : is.isEmpty = true := by
    rw [← Mediation.interOf_zero hk, h0]; rfl
  exact h (List.isEmpty_iff.mp he)

theorem interEnd_idle (v : Vt) {c : Stream.Csi.Collect} (hk : Mediation.Kept c.close) {f : UInt8}
    (hq : ¬(f = 0x71 ∧ c.close.inters = [0x20] ∧ c.close.marker = none ∧ c.close.ignored = false))
    (hr : ¬(f = 0x70 ∧ c.close.inters = [0x21] ∧ c.close.marker = none ∧ c.close.ignored = false)) :
    v.csiInterEnd (Mediation.toVt c) f = { v with pstate := .ground } := by
  unfold Vt.csiInterEnd
  dsimp only
  rw [Mediation.collect_close]
  have hs : (Mediation.toVt c.close).softResets f = false := by
    unfold CsiState.softResets
    cases h :
      (f == 0x70 && (Mediation.toVt c.close).inter == 0x21 && (Mediation.toVt c.close).priv == 0 &&
        !(Mediation.toVt c.close).ignore)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hf, hi⟩, hp⟩, hg⟩ := h
      exact hr ⟨hf, interOf_single hi (by decide) (by decide), getD_none hk.1 hp, hg⟩
  have hsh : (Mediation.toVt c.close).shape f v.modes.cursorShape = v.modes.cursorShape := by
    unfold CsiState.shape
    split
    · rename_i h
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hf, hi⟩, hp⟩, hg⟩ := h
      exact hq ⟨hf, interOf_single hi (by decide) (by decide), getD_none hk.1 hp, hg⟩
    · rfl
  rw [hs, hsh]
  rfl

theorem inter_feed {v : Vt} (hb : v.atBoundary = true) {body : List UInt8} {f : UInt8}
    (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) (hin : (Stream.Csi.read body).inters ≠ [])
    (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [f]) =
      {
        Vt.csiInterEnd
          { v with pstate := .csi (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) }
          (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) f with
        last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have ho : (v.step 0x1B).step 0x5B = { v with pstate := .csi {} } := by
    rw [← feed2]
    exact keeps_csi_open hg hu
  have hk := Mediation.kept_fold body Mediation.kept_init
  have hi : (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})).inter ≠ 0 := by
    refine interOf_ne hk.2 ?_
    rw [← Mediation.close_inters]
    exact hin
  rw [Vt.feed_append, Mediation.feed_body_toVt v body hbody, ho, feed1]
  exact Mediation.csi_inter_step_eq f rfl hu hi h1 h2

theorem verdict_inter {body : List UInt8} {f : UInt8} (h : Stream.csiVerdict body f = .withheld) :
    ¬(f = 0x71 ∧
          (Stream.Csi.read body).inters = [0x20] ∧
          (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).ignored = false) ∧
      ¬(f = 0x70 ∧
          (Stream.Csi.read body).inters = [0x21] ∧
          (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).ignored = false) := by
  constructor
  · rintro ⟨rfl, hi, hm, hg⟩
    unfold Stream.csiVerdict at h
    simp only [hi, hm, hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false] at h
    refute h
  · rintro ⟨rfl, hi, hm, hg⟩
    unfold Stream.csiVerdict at h
    simp only [hi, hm, hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false] at h
    refute h

theorem owned_inter {body : List UInt8} {f x : UInt8} (hx : x ∈ body) (hx1 : 0x20 ≤ x)
    (hx2 : x ≤ 0x2F) (h : Stream.csiOwned body f = true) :
    (Stream.Csi.read body).inters ≠ [0x20] ∧ (Stream.Csi.read body).inters ≠ [0x21] := by
  unfold Stream.csiOwned at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exfalso
    have hm : [0x1B, 0x5B] ++ body ++ [f] ∈ Stream.csiRequests := by simpa using h
    have key : ∀ r ∈ Stream.csiRequests, ∀ y ∈ r, ¬(0x20 ≤ y ∧ y ≤ 0x2F) := by decide
    exact key _ hm x (by simp [hx]) ⟨hx1, hx2⟩
  · unfold Stream.Csi.asks at h
    rw [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    all_goals
      first
      | cases h; done
      | constructor <;> (intro e; simp_all)

theorem long_inter {body : List UInt8} {f : UInt8}
    (h : Stream.longVerdict (Stream.Csi.read body) f = .withheld) :
    ¬(f = 0x71 ∧
          (Stream.Csi.read body).inters = [0x20] ∧
          (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).ignored = false) ∧
      ¬(f = 0x70 ∧
          (Stream.Csi.read body).inters = [0x21] ∧
          (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).ignored = false) := by
  unfold Stream.longVerdict at h
  split at h
  · rename_i hig
    exact
      ⟨fun ⟨_, _, _, hg⟩ =>
        absurd hig
          (by
            rw [hg]; decide),
        fun ⟨_, _, _, hg⟩ =>
        absurd hig
          (by
            rw [hg]; decide)⟩
  · split at h
    · cases h
    · obtain ⟨hm, hi, hg⟩ := Mediation.read_spelling body
      obtain ⟨h1, h2⟩ := verdict_inter h
      rw [hm, hi, hg] at h1 h2
      exact ⟨fun ⟨a, b, c, _⟩ => h1 ⟨a, b, c, rfl⟩, fun ⟨a, b, c, _⟩ => h2 ⟨a, b, c, rfl⟩⟩

/-! ## Each token the terminal keeps from its clients -/

theorem csi_tok_hidden {v : Vt} (hb : v.atBoundary = true) {m : Option UInt8} {ps : List Nat}
    {f : UInt8} (ok : (Stream.Token.csi m ps f).Ok)
    (h : (Stream.Token.csi m ps f).owned = true ∨ (Stream.Token.csi m ps f).unowned = .withheld) :
    v.feed (Stream.Token.csi m ps f).bytes = { v with last := none } := by
  obtain ⟨hm, -, -, h1, h2⟩ := ok
  have hbody : ∀ b ∈ m.toList ++ Ref.params ps, 0x30 ≤ b ∧ b ≤ 0x3F := by
    intro b hb'
    rcases List.mem_append.1 hb' with h | h
    · have := hm b (by simpa using h)
      exact
        ⟨by
          have := this.1; u8, this.2⟩
    · rcases Mediation.params_mem ps b h with ⟨h3, h4⟩ | h3
      · exact ⟨h3, by u8⟩
      · subst h3
        decide
  show v.feed ([0x1B, 0x5B] ++ m.toList ++ Ref.params ps ++ [f]) = _
  rw [List.append_assoc [0x1B, 0x5B] m.toList (Ref.params ps)]
  exact csi_hidden hb hbody h1 h2 h

theorem seq_hidden {v : Vt} (hb : v.atBoundary = true) {ps is : List UInt8} {f : UInt8}
    (ok : (Stream.Token.seq ps is f).Ok)
    (h : (Stream.Token.seq ps is f).owned = true ∨ (Stream.Token.seq ps is f).unowned = .withheld) :
    v.feed (Stream.Token.seq ps is f).bytes = { v with last := none } := by
  obtain ⟨hg, -⟩ := (atBoundary_iff v).1 hb
  obtain ⟨hps, hi1, his, h1, h2⟩ := ok
  have hbytes : (Stream.Token.seq ps is f).bytes = [0x1B, 0x5B] ++ (ps ++ is) ++ [f] := by
    simp [Stream.Token.bytes]
  rw [hbytes]
  have h' :
    Stream.csiOwned (ps ++ is) f = true ∨
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        .withheld :=
    h
  cases is with
  | nil =>
    simp only [List.append_nil] at h' ⊢
    have hin := Reads.read_inters_body hps
    split at h'
    · exact csi_hidden hb hps h1 h2 h'
    · rcases h' with h' | h'
      · exact csi_hidden hb hps h1 h2 (.inl h')
      · rw [Reads.feed_csi hb hps h1 h2,
          show Mediation.toVt (ps.foldl Stream.Csi.Collect.step {}).close = Reads.col ps from rfl,
          long_dispatch v hin h']
        exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)
  | cons x is' =>
    have hin := Reads.read_inters_ne (ps := ps) (List.cons_ne_nil x is') hi1
    have hbody : ∀ b ∈ ps ++ x :: is', 0x20 ≤ b ∧ b ≤ 0x3F := by
      intro b hb'
      rcases List.mem_append.mp hb' with h | h
      · exact ⟨UInt8.le_trans (by decide) (hps b h).1, (hps b h).2⟩
      · exact his b h
    obtain ⟨hx1, hx2⟩ := hi1 x (by simp)
    have hconds :
      ¬(f = 0x71 ∧
            (Stream.Csi.read (ps ++ x :: is')).inters = [0x20] ∧
            (Stream.Csi.read (ps ++ x :: is')).marker = none ∧
            (Stream.Csi.read (ps ++ x :: is')).ignored = false) ∧
        ¬(f = 0x70 ∧
            (Stream.Csi.read (ps ++ x :: is')).inters = [0x21] ∧
            (Stream.Csi.read (ps ++ x :: is')).marker = none ∧
            (Stream.Csi.read (ps ++ x :: is')).ignored = false) := by
      rcases h' with h' | h'
      · obtain ⟨a, b⟩ := owned_inter (x := x) (by simp) hx1 hx2 h'
        exact ⟨fun ⟨_, e, _, _⟩ => a e, fun ⟨_, e, _, _⟩ => b e⟩
      · split at h'
        · exact verdict_inter h'
        · exact long_inter h'
    rw [inter_feed hb hbody hin h1 h2,
      interEnd_idle _ (Mediation.kept_read (ps ++ x :: is')) hconds.1 hconds.2]
    exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)

theorem esc_hidden {v : Vt} (hb : v.atBoundary = true) {f : UInt8} (ok : (Stream.Token.esc f).Ok)
    (h : (Stream.Token.esc f).owned = true ∨ (Stream.Token.esc f).unowned = .withheld) :
    v.feed (Stream.Token.esc f).bytes = { v with last := none } := by
  refine esc_idle hb ok ?_
  rcases h with h | h
  · by_cases hf : f = 0x5A
    · subst hf
      rfl
    · exfalso
      revert h
      unfold Stream.Token.owned
      split <;> simp_all
  · exact h

theorem hidden_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) :
    ∀ (t : Stream.Token),
      t.Ok → (t.owned = true ∨ t.unowned = .withheld) → v.feed t.bytes = { v with last := none }
  | .text _, _, h => by rcases h with h | h <;> cases h
  | .control _, ok, h => by
    rcases h with h | h
    · cases h
    · exact control_idle hb ok h
  | .csi _ _ _, ok, h => csi_tok_hidden hb ok h
  | .osc _ _, ok, h => osc_idle hb ok h.symm
  | .str _ _, ok, _ => str_idle hb ok
  | .esc _, ok, h => esc_hidden hb ok h
  | .raised t i, ok, h => by
    rw [Mediation.raised_feed v t i ok]
    refine hidden_feed hv hb t ok.1 ?_
    rcases h with h | h
    · exact .inl h
    · right
      change t.unowned.lowered t.bytes = _ at h
      unfold Stream.Verdict.lowered at h
      split at h
      · cases h
      · exact h
  | .seq _ _ _, ok, h => seq_hidden hb ok h
  | .escSeq _ _, ok, h => by
    rcases h with h | h
    · cases h
    · exact escSeq_idle hb ok h
  | .char _, ok, h => by
    rcases h with h | h
    · cases h
    · exact char_idle hv hb ok h
  | .stray _, _, h => by rcases h with h | h <;> cases h

theorem ignores_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) (t : Stream.Token)
    (ok : t.Ok) (hidden : t.verdict = .withheld ∨ t.verdict = .owned) :
    (v.feed t.bytes).feed [0x7F] = v.feed [0x7F] :=
  ignores_of hb (hidden_feed hv hb t ok (hidden_cases hidden))

/-! ## Rewritten tokens -/

theorem setModes_map (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    v.setModes priv ps on = (ps.map (·.1)).foldl (fun w n => w.setMode priv n on) v := by
  unfold Vt.setModes
  rw [List.foldl_map]

theorem foldl_filter_idle {α β : Type} (g : β → α → β) (P : α → Bool)
    (hg : ∀ a b, P a = false → g b a = b) :
    ∀ (l : List α) (b : β), l.foldl g b = (l.filter P).foldl g b
  | [], _ => rfl
  | a :: l, b => by
    cases ha : P a with
    | true =>
      rw [List.filter_cons_of_pos ha, List.foldl_cons, List.foldl_cons]
      exact foldl_filter_idle g P hg l _
    | false =>
      rw [List.filter_cons_of_neg (by simp [ha]), List.foldl_cons, hg a b ha]
      exact foldl_filter_idle g P hg l b

theorem setModes_filter (v : Vt) (priv on : Bool) (P : Nat → Bool)
    (hidle : ∀ n (w : Vt), P n = false → w.setMode priv n on = w) {ps qs : List (Nat × Bool)}
    (hq : qs.map (·.1) = (ps.map (·.1)).filter P) :
    v.setModes priv ps on = v.setModes priv qs on := by
  rw [setModes_map, setModes_map, hq]
  exact foldl_filter_idle (fun w n => w.setMode priv n on) P (fun a b ha => hidle a b ha) _ v

theorem dispatch_values (v : Vt) {s t : CsiState} (hi : s.ignore = t.ignore) (hp : s.priv = t.priv)
    (hv : s.params.toList.map (·.1) = t.params.toList.map (·.1)) {f : UInt8}
    (hf : f = 0x6D → s.priv ≠ 0) : v.csiDispatch s f = v.csiDispatch t f := by
  have harg : ∀ i d, s.arg i d = t.arg i d := fun i d => by
    rw [Reads.arg_of rfl, Reads.arg_of rfl, hv]
  have hsize : s.params.size = t.params.size := by
    have := congrArg List.length hv
    simpa using this
  have hempty : s.params.isEmpty = t.params.isEmpty := by simp only [Array.isEmpty, hsize]
  have hmodes :
    ∀ on,
      v.setModes (s.priv == 0x3F) s.params.toList on =
        v.setModes (t.priv == 0x3F) t.params.toList on :=
    fun on => by rw [setModes_map, setModes_map, hv, hp]
  have htk : s.takes f = t.takes f := by
    unfold CsiState.takes
    rw [hp]
  by_cases h6 : f = 0x6D
  · subst h6
    have hp0 := hf rfl
    have hu : s.takes 0x6D = false := by
      unfold CsiState.takes
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨hp0, Or.inr (by decide)⟩
    rw [csiDispatch_untaken v hu, csiDispatch_untaken v (htk.symm.trans hu)]
  · unfold Vt.csiDispatch
    rw [hi, htk]
    split
    · rfl
    · simp only [harg, hsize, hempty, hmodes]
      split
      all_goals
        first
        | rfl
        | exact absurd rfl h6

theorem close_haveCur (c : Stream.Csi.Collect) (h : c.close.params = []) :
    c.close.haveCur = false := by
  unfold Stream.Csi.Collect.close at h ⊢
  by_cases hh : c.haveCur = true
  · exfalso
    rw [ite_eq_left hh] at h
    by_cases hl : 16 ≤ c.params.length
    · rw [ite_eq_left hl] at h
      have h' : c.params = [] := h
      rw [h'] at hl
      simp at hl
    · rw [ite_eq_right hl] at h
      simp at h
  · rw [ite_eq_right hh] at h ⊢
    by_cases hz : c.params = []
    · rw [ite_eq_left hz]
      simpa using hh
    · rw [ite_eq_right hz] at h ⊢
      unfold Stream.Csi.Collect.push at h ⊢
      by_cases hl : 16 ≤ c.params.length
      · rw [ite_eq_left hl] at h
        exact absurd h hz
      · rw [ite_eq_right hl] at h
        simp at h

theorem first_close (c : Stream.Csi.Collect) :
    (Mediation.toVt c.close).first = (c.close.params.map (·.1)).getD 0 0 := by
  unfold CsiState.first
  have hp : (Mediation.toVt c.close).params.toList = c.close.params := by simp [Mediation.toVt]
  rw [hp]
  cases h : c.close.params with
  | cons p ps => rfl
  | nil =>
    have hc := close_haveCur c h
    show (if c.close.haveCur = true then min c.close.cur 65535 else 0) = 0
    rw [hc]
    rfl

theorem shape_congr {s t : CsiState} (h1 : s.inter = t.inter) (h2 : s.priv = t.priv)
    (h3 : s.ignore = t.ignore) (h4 : s.first = t.first) (f : UInt8) (o : Fin 7) :
    s.shape f o = t.shape f o := by
  unfold CsiState.shape
  simp only [h1, h2, h3, h4]

theorem softResets_congr {s t : CsiState} (h1 : s.inter = t.inter) (h2 : s.priv = t.priv)
    (h3 : s.ignore = t.ignore) (f : UInt8) : s.softResets f = t.softResets f := by
  unfold CsiState.softResets
  rw [h1, h2, h3]

theorem interEnd_congr (v : Vt) {c d : Stream.Csi.Collect} (f : UInt8)
    (hi : c.close.inters = d.close.inters) (hm : c.close.marker = d.close.marker)
    (hg : c.close.ignored = d.close.ignored)
    (hv : (c.close.params.map (·.1)).getD 0 0 = (d.close.params.map (·.1)).getD 0 0) :
    Vt.csiInterEnd { v with pstate := .csi (Mediation.toVt c) } (Mediation.toVt c) f =
      Vt.csiInterEnd { v with pstate := .csi (Mediation.toVt d) } (Mediation.toVt d) f := by
  have e1 : (Mediation.toVt c.close).inter = (Mediation.toVt d.close).inter :=
    congrArg Mediation.interOf hi
  have e2 : (Mediation.toVt c.close).priv = (Mediation.toVt d.close).priv := congrArg (·.getD 0) hm
  have e3 : (Mediation.toVt c.close).ignore = (Mediation.toVt d.close).ignore := hg
  have e4 : (Mediation.toVt c.close).first = (Mediation.toVt d.close).first := by
    rw [first_close, first_close, hv]
  unfold Vt.csiInterEnd
  dsimp only
  rw [Mediation.collect_close, Mediation.collect_close, softResets_congr e1 e2 e3,
    shape_congr e1 e2 e3 e4]

theorem plain_feed_congr {v : Vt} (hb : v.atBoundary = true) {a b : List UInt8} {f : UInt8}
    (ha : ∀ x ∈ a, 0x30 ≤ x ∧ x ≤ 0x3F) (hb' : ∀ x ∈ b, 0x30 ≤ x ∧ x ≤ 0x3F) (h1 : 0x40 ≤ f)
    (h2 : f ≤ 0x7E) (hd : v.csiDispatch (Reads.col a) f = v.csiDispatch (Reads.col b) f) :
    v.feed ([0x1B, 0x5B] ++ a ++ [f]) = v.feed ([0x1B, 0x5B] ++ b ++ [f]) := by
  rw [Reads.feed_csi hb ha h1 h2, Reads.feed_csi hb hb' h1 h2]
  exact
    congrArg
      (fun w : Vt =>
        { w with
          pstate := .ground, last := none })
      hd

theorem inter_feed_congr {v : Vt} (hb : v.atBoundary = true) {a b : List UInt8} {f : UInt8}
    (ha : ∀ x ∈ a, 0x20 ≤ x ∧ x ≤ 0x3F) (hb' : ∀ x ∈ b, 0x20 ≤ x ∧ x ≤ 0x3F)
    (hin : (Stream.Csi.read a).inters ≠ [])
    (hi : (Stream.Csi.read a).inters = (Stream.Csi.read b).inters)
    (hm : (Stream.Csi.read a).marker = (Stream.Csi.read b).marker)
    (hg : (Stream.Csi.read a).ignored = (Stream.Csi.read b).ignored)
    (hv : (Stream.Csi.read a).values.getD 0 0 = (Stream.Csi.read b).values.getD 0 0) (h1 : 0x40 ≤ f)
    (h2 : f ≤ 0x7E) : v.feed ([0x1B, 0x5B] ++ a ++ [f]) = v.feed ([0x1B, 0x5B] ++ b ++ [f]) := by
  rw [inter_feed hb ha hin h1 h2, inter_feed hb hb' (hi ▸ hin) h1 h2,
    interEnd_congr v f hi hm hg hv]

theorem read_refParams {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) {ns : List Nat}
    (hl : ns.length ≤ 16) (hv : ∀ n ∈ ns, n ≤ 65535) {is : List UInt8}
    (hi : ∀ x ∈ is, 0x20 ≤ x ∧ x ≤ 0x2F) :
    (Stream.Csi.read (m.toList ++ Ref.params ns ++ is)).params = ns.map (·, false) := by
  rw [Mediation.params_subParams]
  refine read_subParams hm (by simpa using hl) (by simpa using hv) ?_ hi
  cases ns <;> simp

theorem refParams_bytes {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) (ns : List Nat) :
    ∀ b ∈ m.toList ++ Ref.params ns, 0x30 ≤ b ∧ b ≤ 0x3F := by
  intro b hb'
  rcases List.mem_append.1 hb' with h | h
  · have := hm b (by simpa using h)
    exact
      ⟨by
        have := this.1; u8, this.2⟩
  · rcases Mediation.params_mem ns b h with ⟨h3, h4⟩ | h3
    · exact ⟨h3, by u8⟩
    · subst h3
      decide

theorem subParams_range (qs : List (Nat × Bool)) :
    ∀ b ∈ Stream.subParams qs, 0x30 ≤ b ∧ b ≤ 0x3F := by
  intro b hb
  rcases Mediation.subParams_bytes qs b hb with ⟨h1, h2⟩ | rfl | rfl
  · exact ⟨h1, by u8⟩
  · decide
  · decide

theorem spelling_range {c : Stream.Csi} (hm : ∀ x ∈ c.marker, 0x3C ≤ x ∧ x ≤ 0x3F)
    (hi : ∀ x ∈ c.inters, 0x20 ≤ x ∧ x ≤ 0x2F) : ∀ b ∈ c.spelling, 0x20 ≤ b ∧ b ≤ 0x3F := by
  intro b hb
  unfold Stream.Csi.spelling at hb
  rcases List.mem_append.1 hb with h | h
  · rcases List.mem_append.1 h with h | h
    · have := hm b (by simpa using h)
      exact
        ⟨by
          have := this.1; u8, this.2⟩
    · have := subParams_range _ b h
      exact
        ⟨by
          have := this.1; u8, this.2⟩
  · have := hi b h
    exact
      ⟨this.1, by
        have := this.2; u8⟩

theorem ansi_rewrites {on : Bool} {ns : List Nat} {final : UInt8} {b : List UInt8}
    (h : Stream.modesVerdict false on ns final = .rewrites b) :
    b = [0x1B, 0x5B] ++ Ref.params (ns.filter fun n => (Stream.ansiMode n).isSome) ++ [final] := by
  unfold Stream.modesVerdict at h
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · injection h with h
      exact h.symm

theorem decm_rewrites {on : Bool} {ns : List Nat} {final : UInt8} {b : List UInt8}
    (h : Stream.modesVerdict true on ns final = .rewrites b) :
    b =
      [0x1B, 0x5B] ++ [0x3F] ++ Ref.params (ns.filter fun n => (Stream.decMode on n).isSome) ++
        [final] := by
  unfold Stream.modesVerdict at h
  simp only [↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · injection h with h
      exact h.symm

theorem modes_feed {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) {on : Bool}
    (hd :
      ∀ s : CsiState,
        Reads.Taken s f → v.csiDispatch s f = v.setModes (s.priv == 0x3F) s.params.toList on)
    {m : Option UInt8} (hmk : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) (hm : (Stream.Csi.read ps).marker = m)
    (hig : (Stream.Csi.read ps).ignored = false)
    (htk : ∀ s : CsiState, s.priv = m.getD 0 → s.ignore = false → Reads.Taken s f) (P : Nat → Bool)
    (hidle : ∀ n (w : Vt), P n = false → w.setMode (m.getD 0 == 0x3F) n on = w) :
    v.feed ([0x1B, 0x5B] ++ m.toList ++ Ref.params ((Stream.Csi.read ps).values.filter P) ++ [f]) =
      v.feed ([0x1B, 0x5B] ++ ps ++ [f]) := by
  have hcap := Mediation.read_capped ps
  have hkl : ((Stream.Csi.read ps).values.filter P).length ≤ 16 :=
    Nat.le_trans (List.length_filter_le _ _) (by simpa [Stream.Csi.values] using hcap.1)
  have hkv : ∀ n ∈ (Stream.Csi.read ps).values.filter P, n ≤ 65535 := fun n hn => by
    obtain ⟨hn, -⟩ := List.mem_filter.1 hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    exact hcap.2 p hp
  have hrd := read_refParams hmk hkl hkv (is := []) (by simp)
  have hsp := Mediation.read_csi hmk hkl
  simp only [List.append_nil] at hrd
  rw [List.append_assoc [0x1B, 0x5B] m.toList]
  refine plain_feed_congr hb (refParams_bytes hmk _) hps h1 h2 ?_
  have hpa :
    (Reads.col (m.toList ++ Ref.params ((Stream.Csi.read ps).values.filter P))).priv =
      m.getD 0 := by
    rw [Reads.col_priv, hsp.1]
  have hpb : (Reads.col ps).priv = m.getD 0 := by rw [Reads.col_priv, hm]
  rw [hd _ (htk _ hpa (by rw [Reads.col_ignore, hsp.2.2])),
    hd _ (htk _ hpb (by rw [Reads.col_ignore, hig])), hpa, hpb, Reads.col_params, Reads.col_params,
    hrd]
  symm
  refine setModes_filter v _ on P hidle ?_
  simp [Stream.Csi.values, Function.comp_def]

theorem erase_eq (v : Vt) {s : CsiState} (hs : Reads.Taken s 0x4A) (h3 : s.arg 0 0 = 3) :
    v.csiDispatch s 0x4A = v.csiDispatch (Reads.col [0x33]) 0x4A := by
  have e : (Reads.col [0x33]).arg 0 0 = 3 := rfl
  rw [Reads.d4A v hs, Reads.d4A v (Reads.taken_plain rfl rfl _), h3, e]

theorem arg_three {ps : List UInt8} (h : ((Stream.Csi.read ps).params.map (·.1)).getD 0 0 = 3) :
    (Reads.col ps).arg 0 0 = 3 := by
  rw [Reads.col_arg]
  show Reads.dflt 0 (((Stream.Csi.read ps).params.map (·.1)).getD 0 0) = 3
  rw [h]
  rfl

theorem plain_rw {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hm : (Stream.Csi.read ps).marker = none) (hig : (Stream.Csi.read ps).ignored = false)
    (h6 : f ≠ 0x6D) {bytes : List UInt8}
    (h :
      Stream.plainVerdict ps ((Stream.Csi.read ps).params.map fun p => (p.1, false)) f =
        .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ ps ++ [f]) := by
  have ht : ∀ g, Reads.Taken (Reads.col ps) g := fun g =>
    Reads.taken_plain
      (by
        rw [Reads.col_priv, hm]; rfl)
      (by rw [Reads.col_ignore, hig]) g
  have hvs :
    ((Stream.Csi.read ps).params.map fun p => (p.1, false)).map (·.1) =
      (Stream.Csi.read ps).params.map (·.1) := by
    simp
  unfold Stream.plainVerdict at h
  dsimp only at h
  rw [hvs] at h
  split at h
  all_goals try (cases h; done)
  all_goals try (split at h <;> cases h; done)
  · have key : bytes = Ref.eraseSaved ∧ ((Stream.Csi.read ps).params.map (·.1)).getD 0 0 = 3 := by
      revert h
      split
      · intro h
        cases h
      · split
        · rename_i hv3
          split
          · intro h
            cases h
          · intro h
            injection h with h
            exact ⟨h.symm, hv3⟩
        · intro h
          cases h
    obtain ⟨rfl, h3⟩ := key
    rw [Mediation.eraseSaved_eq]
    exact
      plain_feed_congr (a := [0x33]) hb (by decide) hps (by decide) (by decide)
        (erase_eq v (ht _) (arg_three h3)).symm
  · rw [ansi_rewrites h]
    exact
      modes_feed hb hps h1 h2 (fun s hs => Reads.d68 v hs) (m := none) (by simp) hm hig
        (fun s hs hi => Reads.taken_plain hs hi _) (fun n => (Stream.ansiMode n).isSome)
        (fun n w hn => setMode_ansi_idle w (by simpa using hn) true)
  · rw [ansi_rewrites h]
    exact
      modes_feed hb hps h1 h2 (fun s hs => Reads.d6C v hs) (m := none) (by simp) hm hig
        (fun s hs hi => Reads.taken_plain hs hi _) (fun n => (Stream.ansiMode n).isSome)
        (fun n w hn => setMode_ansi_idle w (by simpa using hn) false)
  · exact absurd rfl h6

theorem dec_rw {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hm : (Stream.Csi.read ps).marker = some 0x3F) (hig : (Stream.Csi.read ps).ignored = false)
    {bytes : List UInt8} (h : Stream.decVerdict (Stream.Csi.read ps).values f = .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ ps ++ [f]) := by
  have hp : (Reads.col ps).priv = 0x3F := by
    rw [Reads.col_priv, hm]; rfl
  have hi : (Reads.col ps).ignore = false := by rw [Reads.col_ignore, hig]
  unfold Stream.decVerdict at h
  dsimp only at h
  split at h
  all_goals try (cases h; done)
  all_goals try (split at h <;> cases h; done)
  · rw [decm_rewrites h]
    exact
      modes_feed hb hps h1 h2 (fun s hs => Reads.d68 v hs) (m := some 0x3F) (by simp) hm hig
        (fun s hs hi => Reads.taken_dec hs hi (by decide)) (fun n => (Stream.decMode true n).isSome)
        (fun n w hn => setMode_dec_idle w (by simpa using hn))
  · rw [decm_rewrites h]
    exact
      modes_feed hb hps h1 h2 (fun s hs => Reads.d6C v hs) (m := some 0x3F) (by simp) hm hig
        (fun s hs hi => Reads.taken_dec hs hi (by decide))
        (fun n => (Stream.decMode false n).isSome)
        (fun n w hn => setMode_dec_idle w (by simpa using hn))
  · have key : bytes = Ref.eraseSaved ∧ ((Stream.Csi.read ps).values).getD 0 0 = 3 := by
      revert h
      split
      · intro h
        cases h
      · split
        · rename_i hv3
          intro h
          injection h with h
          exact ⟨h.symm, hv3⟩
        · intro h
          cases h
    obtain ⟨rfl, h3⟩ := key
    rw [Mediation.eraseSaved_eq]
    exact
      plain_feed_congr (a := [0x33]) hb (by decide) hps (by decide) (by decide)
        (erase_eq v (Reads.taken_dec hp hi (by decide)) (arg_three h3)).symm

theorem sgr_rw {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read ps).marker = none)
    (hig : (Stream.Csi.read ps).ignored = false) {bytes : List UInt8}
    (h : Stream.sgrVerdict ps (Stream.Csi.read ps).params = .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ ps ++ [0x6D]) := by
  have hcap := Mediation.read_capped ps
  unfold Stream.sgrVerdict at h
  dsimp only at h
  split at h
  · cases h
  rename_i hne
  split at h
  · split at h <;> cases h
  split at h
  · cases h
  rename_i hes
  injection h with h
  subst h
  have hfits := Mediation.sgr_len hcap.2
  generalize hfl : (Stream.sgrEntries (Stream.Csi.read ps).params).flatMap Stream.SgrEntry.params =
    flat at hfits ⊢
  have hhead : ∀ p ∈ flat.head?, p.2 = false := by
    intro p hp
    cases flat with
    | nil => cases hp
    | cons q r =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp
      cases hq : q.2 with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨n, b⟩ := q
        simp only at hq
        subst hq
        exact flat_head _ n r hfl
  have hflne : flat ≠ [] := by
    intro he
    rw [he] at hfl
    obtain ⟨e, es', hee⟩ := List.exists_cons_of_ne_nil hes
    obtain ⟨y, ys, hy, -⟩ :=
      entries_lead _ e
        (by
          rw [hee]; exact List.mem_cons_self)
    rw [hee, List.flatMap_cons, hy] at hfl
    cases hfl
  have hl16 : flat.length ≤ 16 := Nat.le_trans hfits.1 hcap.1
  have hrd : (Stream.Csi.read (Stream.subParams flat)).params = flat := by
    have := read_subParams (m := none) (by simp) hl16 hfits.2 hhead (is := []) (by simp)
    simpa using this
  have hsp := Mediation.read_spelled (m := none) (by simp) (qs := flat) hl16 (is := []) (by simp)
  simp only [Option.toList_none, List.nil_append, List.append_nil] at hsp
  refine plain_feed_congr hb (subParams_range flat) hps (by decide) (by decide) ?_
  rw [Reads.d6D v
      (Reads.taken_plain
        (by
          rw [Reads.col_priv, hsp.1]; rfl)
        (by rw [Reads.col_ignore, hsp.2.2]) _),
    Reads.d6D v
      (Reads.taken_plain
        (by
          rw [Reads.col_priv, hm]; rfl)
        (by rw [Reads.col_ignore, hig]) _),
    Reads.col_params, Reads.col_params, hrd]
  unfold Vt.applySgr
  have he1 : flat.isEmpty = false := by
    cases flat with
    | nil => exact absurd rfl hflne
    | cons _ _ => rfl
  have he2 : (Stream.Csi.read ps).params.isEmpty = false := by
    cases hq : (Stream.Csi.read ps).params with
    | nil => exact absurd hq hne
    | cons _ _ => rfl
  simp only [he1, he2, Bool.false_eq_true, ↓reduceIte]
  rw [go_entries (Stream.Csi.read ps).params, hfl]

theorem values_eq (c : Stream.Csi) : c.values = c.params.map (·.1) := rfl

theorem colon_rw {v : Vt} (hb : v.atBoundary = true) {a : List UInt8} {f : UInt8}
    (ha : ∀ b ∈ a, 0x20 ≤ b ∧ b ≤ 0x3F)
    (hplain : (Stream.Csi.read a).inters = [] → ∀ b ∈ a, 0x30 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f)
    (h2 : f ≤ 0x7E) (hig : (Stream.Csi.read a).ignored = false)
    (hs : ¬((Stream.Csi.read a).marker = none ∧ (Stream.Csi.read a).inters = [] ∧ f = 0x6D)) :
    v.feed
        ([0x1B, 0x5B] ++ (Stream.Csi.read a).marker.toList ++
          Ref.params (Stream.Csi.read a).values ++
          (Stream.Csi.read a).inters ++
          [f]) =
      v.feed ([0x1B, 0x5B] ++ a ++ [f]) := by
  have hk := Mediation.kept_read a
  have hcap := Mediation.read_capped a
  have hkm : ∀ x ∈ (Stream.Csi.read a).marker, 0x3C ≤ x ∧ x ≤ 0x3F := hk.1
  have hki : ∀ x ∈ (Stream.Csi.read a).inters, 0x20 ≤ x ∧ x ≤ 0x2F := hk.2
  have hvl : (Stream.Csi.read a).values.length ≤ 16 := by simpa [Stream.Csi.values] using hcap.1
  have hvv : ∀ n ∈ (Stream.Csi.read a).values, n ≤ 65535 := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    exact hcap.2 p hp
  have hmap :
    ((Stream.Csi.read a).values.map (·, false)).map (·.1) = (Stream.Csi.read a).values := by
    simp [Function.comp_def]
  by_cases hin : (Stream.Csi.read a).inters = []
  · have hpa := hplain hin
    have hcsi := Mediation.read_csi hkm hvl
    have hpar := read_refParams hkm hvl hvv (is := []) (by simp)
    rw [List.append_nil] at hpar
    rw [hin, List.append_nil, List.append_assoc [0x1B, 0x5B] (Stream.Csi.read a).marker.toList]
    refine plain_feed_congr hb (refParams_bytes hkm _) hpa h1 h2 ?_
    refine dispatch_values v ?_ ?_ ?_ ?_
    · rw [Reads.col_ignore, Reads.col_ignore, hcsi.2.2, hig]
    · rw [Reads.col_priv, Reads.col_priv, hcsi.1]
    · rw [Reads.col_params, Reads.col_params, hpar, hmap, values_eq]
    · intro h6 hp0
      rw [Reads.col_priv, hcsi.1] at hp0
      exact hs ⟨getD_none hkm hp0, hin, h6⟩
  · have hsp :=
      Mediation.read_spelled hkm (qs := (Stream.Csi.read a).values.map (·, false))
        (by simpa using hvl) hki
    rw [← Mediation.params_subParams] at hsp
    have hpar := read_refParams hkm hvl hvv hki
    have hvals :
      (Stream.Csi.read
            ((Stream.Csi.read a).marker.toList ++ Ref.params (Stream.Csi.read a).values ++
              (Stream.Csi.read a).inters)).values =
        (Stream.Csi.read a).values := by
      rw [values_eq
          (Stream.Csi.read
            ((Stream.Csi.read a).marker.toList ++ Ref.params (Stream.Csi.read a).values ++
              (Stream.Csi.read a).inters)),
        hpar, hmap]
    have hbody :
      ∀
        x ∈
          (Stream.Csi.read a).marker.toList ++ Ref.params (Stream.Csi.read a).values ++
            (Stream.Csi.read a).inters,
        0x20 ≤ x ∧ x ≤ 0x3F := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have := refParams_bytes hkm _ x hx
        exact
          ⟨by
            have := this.1; u8, this.2⟩
      · have := hki x hx
        exact
          ⟨this.1, by
            have := this.2; u8⟩
    have key :=
      inter_feed_congr (f := f) hb hbody ha
        (by
          rw [hsp.2.1]; exact hin)
        hsp.2.1 hsp.1 (by rw [hsp.2.2, hig]) (by rw [hvals]) h1 h2
    simpa only [List.append_assoc] using key

theorem csi_rw {v : Vt} (hb : v.atBoundary = true) {ps is : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hi1 : ∀ b ∈ is.take 1, 0x20 ≤ b ∧ b ≤ 0x2F)
    (his : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) {bytes : List UInt8}
    (h : Stream.csiVerdict (ps ++ is) f = .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ (ps ++ is) ++ [f]) := by
  have hnil : (Stream.Csi.read (ps ++ is)).inters = [] → is = [] := by
    intro hin
    cases is with
    | nil => rfl
    | cons x is' => exact absurd hin (Reads.read_inters_ne (List.cons_ne_nil x is') hi1)
  unfold Stream.csiVerdict at h
  dsimp only at h
  split at h
  · cases h
  rename_i hig
  replace hig : (Stream.Csi.read (ps ++ is)).ignored = false := by simpa using hig
  split at h
  · rename_i hs
    obtain ⟨hm, hin, rfl⟩ := hs
    obtain rfl := hnil hin
    simp only [List.append_nil] at h hm hig ⊢
    exact sgr_rw hb hps hm hig h
  rename_i hs
  rcases Mediation.ite_rewrites h with ⟨-, rfl⟩ | h
  · refine colon_rw hb ?_ ?_ h1 h2 hig hs
    · intro b hb'
      rcases List.mem_append.mp hb' with h | h
      · exact ⟨UInt8.le_trans (by decide) (hps b h).1, (hps b h).2⟩
      · exact his b h
    · intro hin
      obtain rfl := hnil hin
      rw [List.append_nil]
      exact hps
  split at h
  · rename_i hm hin
    obtain rfl := hnil hin
    simp only [List.append_nil] at h hm hig hin hs ⊢
    exact plain_rw hb hps h1 h2 hm hig (fun h6 => hs ⟨hm, hin, h6⟩) h
  · rename_i hm hin
    obtain rfl := hnil hin
    simp only [List.append_nil] at h hm hig ⊢
    exact dec_rw hb hps h1 h2 hm hig h
  · exact (Mediation.inter_rewrites h).elim
  · cases h

theorem spell_feed {v : Vt} (hb : v.atBoundary = true) {ps is : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hi1 : ∀ b ∈ is.take 1, 0x20 ≤ b ∧ b ≤ 0x2F)
    (his : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hig : (Stream.Csi.read (ps ++ is)).ignored = false) :
    v.feed ([0x1B, 0x5B] ++ (Stream.Csi.read (ps ++ is)).spelling ++ [f]) =
      v.feed ([0x1B, 0x5B] ++ (ps ++ is) ++ [f]) := by
  have hk := Mediation.kept_read (ps ++ is)
  obtain ⟨hm, hi, hg⟩ := Mediation.read_spelling (ps ++ is)
  have hp := read_spell_params (ps ++ is)
  have hkm : ∀ x ∈ (Stream.Csi.read (ps ++ is)).marker, 0x3C ≤ x ∧ x ≤ 0x3F := hk.1
  have hki : ∀ x ∈ (Stream.Csi.read (ps ++ is)).inters, 0x20 ≤ x ∧ x ≤ 0x2F := hk.2
  cases is with
  | nil =>
    have hin : (Stream.Csi.read (ps ++ [])).inters = [] := by
      rw [List.append_nil]
      exact Reads.read_inters_body hps
    have hsr : ∀ b ∈ (Stream.Csi.read (ps ++ [])).spelling, 0x30 ≤ b ∧ b ≤ 0x3F := by
      intro b hb'
      unfold Stream.Csi.spelling at hb'
      rw [hin, List.append_nil] at hb'
      rcases List.mem_append.1 hb' with h | h
      · have := hkm b (by simpa using h)
        exact
          ⟨by
            have := this.1; u8, this.2⟩
      · exact subParams_range _ b h
    refine plain_feed_congr hb hsr (by simpa using hps) h1 h2 ?_
    exact col_congr (by rw [hg, hig]) hm hp v f
  | cons x is' =>
    have hin := Reads.read_inters_ne (ps := ps) (List.cons_ne_nil x is') hi1
    have hbody : ∀ b ∈ ps ++ x :: is', 0x20 ≤ b ∧ b ≤ 0x3F := by
      intro b hb'
      rcases List.mem_append.mp hb' with h | h
      · exact ⟨UInt8.le_trans (by decide) (hps b h).1, (hps b h).2⟩
      · exact his b h
    refine
      inter_feed_congr hb (spelling_range hkm hki) hbody
        (by
          rw [hi]; exact hin)
        hi hm (by rw [hg, hig]) ?_ h1 h2
    unfold Stream.Csi.values
    rw [hp]

theorem long_rw {v : Vt} (hb : v.atBoundary = true) {ps is : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hi1 : ∀ b ∈ is.take 1, 0x20 ≤ b ∧ b ≤ 0x2F)
    (his : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x3F) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) {bytes : List UInt8}
    (h : Stream.longVerdict (Stream.Csi.read (ps ++ is)) f = .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ (ps ++ is) ++ [f]) := by
  unfold Stream.longVerdict at h
  split at h
  · cases h
  rename_i hig
  replace hig : (Stream.Csi.read (ps ++ is)).ignored = false := by simpa using hig
  rw [← spell_feed hb hps hi1 his h1 h2 hig]
  split at h
  · injection h with h
    rw [h]
  · have hk := Mediation.kept_read (ps ++ is)
    have hkm : ∀ x ∈ (Stream.Csi.read (ps ++ is)).marker, 0x3C ≤ x ∧ x ≤ 0x3F := hk.1
    have hki : ∀ x ∈ (Stream.Csi.read (ps ++ is)).inters, 0x20 ≤ x ∧ x ≤ 0x2F := hk.2
    have hsr :
      ∀
        b ∈
          (Stream.Csi.read (ps ++ is)).marker.toList ++
            Stream.subParams (Stream.Csi.read (ps ++ is)).params,
        0x30 ≤ b ∧ b ≤ 0x3F := by
      intro b hb'
      rcases List.mem_append.1 hb' with h | h
      · have := hkm b (by simpa using h)
        exact
          ⟨by
            have := this.1; u8, this.2⟩
      · exact subParams_range _ b h
    exact
      csi_rw (is := (Stream.Csi.read (ps ++ is)).inters) hb hsr
        (fun b hb' => hki b (List.mem_of_mem_take hb'))
        (fun b hb' =>
          ⟨(hki b hb').1, by
            have := (hki b hb').2; u8⟩)
        h1 h2 h

theorem g0_feed {v : Vt} (hb : v.atBoundary = true) {f : UInt8} (hf1 : 0x30 ≤ f) (hf2 : f ≤ 0x7E) :
    v.feed [0x1B, 0x28, f] =
      { v with
        g0Line := f == 0x30, last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  rw [show ([0x1B, 0x28, f] : List UInt8) = [0x1B, 0x28] ++ [f] from rfl, Vt.feed_append, feed2,
    esc_step_eq hg hu,
    step_esc_intermediate (v := { v with pstate := .esc }) 0x28 rfl (by decide) (by decide),
    abortUtf8_of_uz (v := { v with pstate := .esc }) 0x28 hu, feed1]
  show Vt.step ({ v with pstate := .escInter 0x28 } : Vt) f = _
  rw [step_of_escInter_quiet (v := { v with pstate := .escInter 0x28 }) f rfl hu,
    stepEscInter_final _ 0x28 f hf1 hf2, ite_eq_left (by decide),
    settle_false (by rfl) (by exact hu)]
  exact
    congrArg
      (fun w : Vt =>
        { w with
          g0Line := f == 0x30, last := none })
      (with_ps hg)

theorem g1_feed {v : Vt} (hb : v.atBoundary = true) {f : UInt8} (hf1 : 0x30 ≤ f) (hf2 : f ≤ 0x7E) :
    v.feed [0x1B, 0x29, f] =
      { v with
        g1Line := f == 0x30, last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  rw [show ([0x1B, 0x29, f] : List UInt8) = [0x1B, 0x29] ++ [f] from rfl, Vt.feed_append, feed2,
    esc_step_eq hg hu,
    step_esc_intermediate (v := { v with pstate := .esc }) 0x29 rfl (by decide) (by decide),
    abortUtf8_of_uz (v := { v with pstate := .esc }) 0x29 hu, feed1]
  show Vt.step ({ v with pstate := .escInter 0x29 } : Vt) f = _
  rw [step_of_escInter_quiet (v := { v with pstate := .escInter 0x29 }) f rfl hu,
    stepEscInter_final _ 0x29 f hf1 hf2, ite_eq_right (by decide), ite_eq_left (by decide),
    settle_false (by rfl) (by exact hu)]
  exact
    congrArg
      (fun w : Vt =>
        { w with
          g1Line := f == 0x30, last := none })
      (with_ps hg)

theorem sub_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) :
    (v.feed ([0x18] ++ String.utf8EncodeChar '␦')).feed [0x7F] = (v.feed [0x1A]).feed [0x7F] := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have ha : v.u8acc = 0 := u8Ok_of_liveReachable hv hu
  rw [Vt.feed_append, Conform.ctl_feed 0x18 (by decide) (by decide) hg hu,
    Conform.ctl_feed 0x1A (by decide) (by decide) hg hu]
  have h18 : v.ctl 0x18 = v := rfl
  have h1A : v.ctl 0x1A = v.print '␦' := rfl
  rw [h18, h1A, ← utf8_eq_utf8EncodeChar,
    utf8_feed (v := { v with last := none }) '␦' (by decide) hg hu ha]
  obtain ⟨p1, p2, -⟩ := print_quiet (v := { v with last := none }) '␦' hg hu ha
  obtain ⟨q1, q2, -⟩ := print_quiet (v := v) '␦' hg hu ha
  rw [Conform.del_feed p1 p2, Conform.del_feed (v := { v.print '␦' with last := none }) q1 q2]
  exact (blind_print '␦' v).symm

theorem unowned_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) :
    ∀ (t : Stream.Token),
      t.Ok →
        ∀ bytes,
          t.unowned = .rewrites bytes → (v.feed bytes).feed [0x7F] = (v.feed t.bytes).feed [0x7F]
  | .text _, _, _, h => by cases h
  | .control x, _, bytes, h => by
    change Stream.controlVerdict x = _ at h
    unfold Stream.controlVerdict at h
    split at h
    all_goals try (cases h; done)
    injection h with h
    subst h
    exact sub_feed hv hb
  | .csi m ps f, ok, bytes, h => by
    obtain ⟨hm, -, -, h1, h2⟩ := ok
    have e :=
      csi_rw hb (is := []) (refParams_bytes hm ps) (by simp) (by simp) h1 h2
        (by
          rw [List.append_nil]; exact h)
    show
      (v.feed bytes).feed [0x7F] =
        (v.feed ([0x1B, 0x5B] ++ m.toList ++ Ref.params ps ++ [f])).feed [0x7F]
    rw [e]
    simp only [List.append_nil, List.append_assoc]
  | .osc .., _, _, h => (Mediation.osc_rewrites h).elim
  | .str .., _, _, h => (Mediation.str_rewrites h).elim
  | .esc f, _, _, h => by
    change Stream.escVerdict f = _ at h
    unfold Stream.escVerdict at h
    split at h <;> cases h
  | .raised t i, ok, bytes, h => by
    change t.unowned.lowered t.bytes = _ at h
    rw [Mediation.raised_feed v t i ok]
    unfold Stream.Verdict.lowered at h
    split at h
    · injection h with h
      subst h
      rfl
    · exact unowned_feed hv hb t ok.1 bytes h
  | .seq ps is f, ok, bytes, h => by
    obtain ⟨hps, hi1, his, h1, h2⟩ := ok
    change
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        _ at h
    show (v.feed bytes).feed [0x7F] = (v.feed ([0x1B, 0x5B] ++ ps ++ is ++ [f])).feed [0x7F]
    rw [show [0x1B, 0x5B] ++ ps ++ is ++ [f] = [0x1B, 0x5B] ++ (ps ++ is) ++ [f] by
        simp only [List.append_assoc]]
    split at h
    · rw [csi_rw hb hps hi1 his h1 h2 h]
    · rw [long_rw hb hps hi1 his h1 h2 h]
  | .escSeq is f, ok, bytes, h => by
    obtain ⟨-, -, hf1, hf2⟩ := ok
    change Stream.escSeqVerdict is f = _ at h
    unfold Stream.escSeqVerdict at h
    split at h
    all_goals try (cases h; done)
    · rename_i h30 h42
      injection h with h
      subst h
      show (v.feed [0x1B, 0x28, 0x42]).feed [0x7F] = (v.feed [0x1B, 0x28, f]).feed [0x7F]
      rw [g0_feed hb (by decide) (by decide), g0_feed hb hf1 hf2,
        show (f == 0x30) = false from beq_eq_false_iff_ne.2 (fun e => h30 e)]
      rfl
    · rename_i h30 h42
      injection h with h
      subst h
      show (v.feed [0x1B, 0x29, 0x42]).feed [0x7F] = (v.feed [0x1B, 0x29, f]).feed [0x7F]
      rw [g1_feed hb (by decide) (by decide), g1_feed hb hf1 hf2,
        show (f == 0x30) = false from beq_eq_false_iff_ne.2 (fun e => h30 e)]
      rfl
  | .char c, _, _, h => by
    change Stream.charVerdict c = _ at h
    unfold Stream.charVerdict at h
    repeat' split at h
    all_goals cases h
  | .stray b, ok, bytes, h => by
    injection h with h
    subst h
    obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
    have ha : v.u8acc = 0 := u8Ok_of_liveReachable hv hu
    rw [show ([0xEF, 0xBF, 0xBD] : List UInt8) = String.utf8EncodeChar '�' by decide, ←
      utf8_eq_utf8EncodeChar, utf8_feed '�' (by decide) hg hu ha,
      show (Stream.Token.stray b).bytes = [b] from rfl, Mediation.stray_feed hg hu b ok]

theorem rewrites_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    (t : Stream.Token) (bytes : List UInt8) (ok : t.Ok) (h : t.verdict = .rewrites bytes) :
    (v.feed bytes).feed [0x7F] = (v.feed t.bytes).feed [0x7F] := by
  unfold Stream.Token.verdict at h
  split at h
  · cases h
  · exact unowned_feed hv hb t ok bytes h

end Terminal.Vt.Hidden
