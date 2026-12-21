module

public import Terminal.CoreSpec.Classes
import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Conform.Screen
import all Terminal.Proofs.Reads

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What the terminal does with a token the mediator does not show as written

From a boundary, a token the mediator withholds or owns (`Stream.Token.verdict`), or VS16 the
terminal drops (`Stream.dropsVs16`), leaves the terminal as it was, up to the character REP would
repeat, which a DEL after it clears (`ignores_feed`): what reaches the terminal of it, a control,
an escape, a string, an OSC or a control sequence, is one the terminal does nothing with
(`hidden_feed`), and VS16 one the glyph it would join holds eight marks of or cannot grow to two
columns (`dropped_feed`). A token the mediator rewrites leaves the terminal, up to the same
character, as the bytes it is rewritten to do (`rewrites_feed`): SUB as CAN then `␦`, a stray
byte as U+FFFD, a designation of a set the terminal shows as ASCII as one of ASCII, and a control
sequence as one the terminal reads the same parameters, modes or SGR entries of (`csi_rw`,
`long_rw`). It closes `Reads` too: a token the model reads, DECSCUSR among them, whose control
sequence with an intermediate byte the terminal reads as `inter_feed_congr` says, and XTSAVE,
which it reads as the model's save (`save_feed`), leaves the terminal as the sequences it reads
as do (`reads_feed`). -/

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

theorem values_eq (c : Stream.Csi) : c.values = c.params.map (·.1) := rfl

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

theorem retitle_hidden {p : List UInt8} (hl : p.length < Ref.titleCap + 6)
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
    cases hf : Ref.titleText rest with
    | none => rfl
    | some cs =>
      exfalso
      have hf' : String.fromUTF8? ⟨rest.toArray⟩ = some (String.ofList cs) := by
        rw [←
          Cut.titleText_short
            (by
              simp only [List.length_cons] at hl; omega)
            hf]
        exact Cut.fromUTF8?_enc cs
      rcases h with h | h
      · have hv :
          Stream.oscVerdict (0x30 :: 0x3B :: rest) =
            Stream.titleVerdict true ((if true then 0x30 else 0x32) :: 0x3B :: rest) :=
          rfl
        rw [hv, title_unhidden true hf'] at h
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
    cases hf : Ref.titleText rest with
    | none => rfl
    | some cs =>
      exfalso
      have hf' : String.fromUTF8? ⟨rest.toArray⟩ = some (String.ofList cs) := by
        rw [←
          Cut.titleText_short
            (by
              simp only [List.length_cons] at hl; omega)
            hf]
        exact Cut.fromUTF8?_enc cs
      rcases h with h | h
      · have hv :
          Stream.oscVerdict (0x32 :: 0x3B :: rest) =
            Stream.titleVerdict false ((if false then 0x30 else 0x32) :: 0x3B :: rest) :=
          rfl
        rw [hv, title_unhidden false hf'] at h
        cases h
      · have hq :
          (Stream.oscQuery (0x32 :: 0x3B :: rest) || Stream.oscAsks (0x32 :: 0x3B :: rest)) =
            false :=
          rfl
        rw [hq] at h
        cases h
  · rfl

/-- An OSC that leaves every title as it is, fed at a boundary, forgets REP's character and changes
nothing else. -/
theorem osc_kept {v : Vt} (hb : v.atBoundary = true) {p : List UInt8} {st : Bool}
    (ok : (Stream.Token.osc p st).Ok)
    (h : ∀ title, Stream.Token.retitle title (.osc p st) = title) :
    v.feed (Stream.Token.osc p st).bytes = { v with last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  rw [Conform.osc_token_feed hg hu p st ok, frame_oscFinish]
  obtain ⟨e1, e2, -⟩ :=
    Conform.oscFinish_title { v with pstate := .osc (#[] ++ p.toArray) false } (#[] ++ p.toArray) st
  have hacc : ((#[] : Array UInt8) ++ p.toArray).toList = p := by simp
  rw [e1, e2, hacc, h]
  exact congrArg (fun w : Vt => { w with last := none }) (with_ps hg)

/-- An OSC 52 that sets a clipboard, fed at a boundary, forgets REP's character and changes nothing
else, and so does the OSC clients are shown of it. -/
theorem clip_kept {v : Vt} (hb : v.atBoundary = true) {p : List UInt8} {st : Bool}
    (ok : (Stream.Token.osc p st).Ok) (hc : Mediation.clipSets p = true) :
    v.feed (Stream.Token.osc p st).bytes = { v with last := none } ∧
      v.feed (Stream.Token.osc (Mediation.shownPayload p) st).bytes = { v with last := none } := by
  obtain ⟨r1, e1⟩ := Mediation.clipSets_head hc
  obtain ⟨r2, e2⟩ := Mediation.shown_head hc
  refine ⟨osc_kept hb ok fun title => ?_, osc_kept hb (Mediation.shown_ok ok) fun title => ?_⟩
  · rw [e1]
    exact Mediation.retitle_clip r1 title st
  · rw [e2]
    exact Mediation.retitle_clip r2 title st

theorem osc_idle {v : Vt} (hb : v.atBoundary = true) {p : List UInt8} {st : Bool}
    (ok : (Stream.Token.osc p st).Ok)
    (h : Stream.oscVerdict p = .withheld ∨ (Stream.oscQuery p || Stream.oscAsks p) = true) :
    v.feed (Stream.Token.osc p st).bytes = { v with last := none } := by
  have hl : p.length < Ref.titleCap + 6 := by
    have hcap : p.length + 3 ≤ Mediation.oscCap := ok.2
    have ho : Mediation.oscCap = 256 := rfl
    have hc : Ref.titleCap = 2042 := rfl
    omega
  exact osc_kept hb ok fun title => retitle_hidden hl h title st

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

/-! ## DECSET and DECRST of the mouse, the keypad and the encodings -/

/-- The DEC private modes of the mouse's protocols, the keypad and the encodings, which
`Stream.decModes` rewrites apart from those `Stream.decMode` keeps. -/
def Mke (n : Nat) : Bool :=
  n == 9 || n == 66 || n == 1000 || n == 1001 || n == 1002 || n == 1003 || n == 1005 || n == 1006 ||
    n == 1015 ||
    n == 1016

/-- A mouse protocol's mode a program sets. -/
def isM (n : Nat) : Bool := n == 9 || n == 1000 || n == 1002 || n == 1003

/-- The mouse's sequences `Stream.decModes` writes for the modes `ns`, set when `on`. -/
def mouseOf (on : Bool) (ns : List Nat) : List Ref.Seq :=
  if on then
    match (ns.filter isM).getLast? with
    | some p => Ref.mouseTo p
    | none => []
  else if ns.any fun n => n == 9 || (1000 ≤ n && n ≤ 1003) then Ref.mouseOff else []

/-- The keypad's sequences. -/
def keypadOf (on : Bool) (ns : List Nat) : List Ref.Seq :=
  if ns.contains 66 then [.keypad on] else []

/-- The encodings the modes `ns` select. -/
def encsOf (ns : List Nat) : List Encoding := ns.filterMap Encoding.ofMode

/-- The encoding's sequences. -/
def encOf (on : Bool) (ns : List Nat) : List Ref.Seq :=
  match (encsOf ns).getLast? with
  | some e => if on then Ref.encodingTo e else []
  | none => []

/-- The modes `Stream.decMode` keeps. -/
def plainOf (on : Bool) (ns : List Nat) : List Nat :=
  ns.filter fun n => (Stream.decMode on n).isSome

/-- The sequence that sets or resets them, if any. -/
def headOf (on : Bool) (ns : List Nat) (final : UInt8) : List UInt8 :=
  if plainOf on ns = [] then [] else [0x1B, 0x5B, 0x3F] ++ Ref.params (plainOf on ns) ++ [final]

theorem decModes_split (on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.decModes on ns final =
      if on = false ∧ encsOf ns ≠ [] then
        .restates
          (.resets (headOf on ns final ++ (mouseOf on ns ++ keypadOf on ns).flatMap Ref.Seq.bytes)
            (encsOf ns))
      else
        if mouseOf on ns ++ keypadOf on ns ++ encOf on ns = [] then
          Stream.modesVerdict true on ns final
        else
          .rewrites
            (headOf on ns final ++
              (mouseOf on ns ++ keypadOf on ns ++ encOf on ns).flatMap Ref.Seq.bytes) := rfl

theorem ite3_eq {c1 c2 : Prop} [Decidable c1] [Decidable c2] {R : Stream.Restate}
    {B V : Stream.Verdict} {X : List UInt8}
    (h : (if c1 then Stream.Verdict.restates R else if c2 then B else .rewrites X) = V)
    (h1 : ∀ R, V ≠ .restates R) (h2 : ∀ X, V ≠ .rewrites X) : ¬c1 ∧ c2 ∧ B = V := by
  by_cases e1 : c1
  · rw [ite_eq_left e1] at h
    exact absurd h.symm (h1 R)
  · rw [ite_eq_right e1] at h
    by_cases e2 : c2
    · rw [ite_eq_left e2] at h
      exact ⟨e1, e2, h⟩
    · rw [ite_eq_right e2] at h
      exact absurd h.symm (h2 X)

theorem ite3_rw {c1 c2 : Prop} [Decidable c1] [Decidable c2] {R : Stream.Restate}
    {B : Stream.Verdict} {X b : List UInt8}
    (h : (if c1 then Stream.Verdict.restates R else if c2 then B else .rewrites X) = .rewrites b) :
    ¬c1 ∧ (c2 ∧ B = .rewrites b ∨ ¬c2 ∧ X = b) := by
  by_cases e1 : c1
  · rw [ite_eq_left e1] at h
    cases h
  · rw [ite_eq_right e1] at h
    by_cases e2 : c2
    · rw [ite_eq_left e2] at h
      exact ⟨e1, Or.inl ⟨e2, h⟩⟩
    · rw [ite_eq_right e2] at h
      injection h with h
      exact ⟨e1, Or.inr ⟨e2, h⟩⟩

theorem setMode_quiet (w : Vt) {n : Nat} {on : Bool} (hd : Stream.decMode on n = none)
    (hq : Mke n = false ∨ (n = 1001 ∧ on = true)) : w.setMode true n on = w := by
  rcases hq with hk | ⟨rfl, rfl⟩
  · unfold Vt.setMode
    simp only [↓reduceIte]
    split
    all_goals
      first
      | (cases hd; done)
      | (cases hk; done)
      | rfl
  · rfl

theorem mouse_nil {on : Bool} {ns : List Nat} (h : mouseOf on ns = []) {n : Nat} (hn : n ∈ ns) :
    isM n = false ∧ (on = false → n ≠ 1001) := by
  unfold mouseOf at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases ha : (ns.any fun n => n == 9 || (1000 ≤ n && n ≤ 1003)) = true
    · rw [ite_eq_left ha] at h
      cases h
    · rw [ite_eq_right ha] at h
      have hx := List.any_eq_false.1 (Bool.eq_false_iff.2 ha) n hn
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and,
        Nat.not_le] at hx
      refine ⟨?_, fun _ => by omega⟩
      simp only [isM, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      omega
  · simp only [↓reduceIte] at h
    cases hl : (ns.filter isM).getLast? with
    | none =>
      have he := List.getLast?_eq_none_iff.1 hl
      refine ⟨?_, fun e => absurd e (by decide)⟩
      simpa using List.filter_eq_nil_iff.1 he n hn
    | some _ =>
      rw [hl] at h
      cases h

theorem keypad_nil {on : Bool} {ns : List Nat} (h : keypadOf on ns = []) : 66 ∉ ns := by
  unfold keypadOf at h
  intro hn
  rw [ite_eq_left (List.contains_iff_mem.2 hn)] at h
  cases h

theorem enc_nil {on : Bool} {ns : List Nat} (h1 : ¬(on = false ∧ encsOf ns ≠ []))
    (h : encOf on ns = []) : encsOf ns = [] := by
  cases on
  · exact Decidable.byContradiction fun hne => h1 ⟨rfl, hne⟩
  · unfold encOf at h
    cases hl : (encsOf ns).getLast? with
    | none => exact List.getLast?_eq_none_iff.1 hl
    | some _ =>
      rw [hl] at h
      cases h

theorem quiet_of {on : Bool} {ns : List Nat} (h1 : ¬(on = false ∧ encsOf ns ≠ []))
    (h2 : mouseOf on ns ++ keypadOf on ns ++ encOf on ns = []) {n : Nat} (hn : n ∈ ns) :
    Mke n = false ∨ (n = 1001 ∧ on = true) := by
  rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h2
  obtain ⟨⟨hm, hk⟩, he⟩ := h2
  cases hM : Mke n with
  | false => exact Or.inl rfl
  | true =>
    obtain ⟨hi, h1001⟩ := mouse_nil hm hn
    have h66 : n ≠ 66 := fun e => keypad_nil hk (e ▸ hn)
    have hof : Encoding.ofMode n = none := List.filterMap_eq_nil_iff.1 (enc_nil h1 he) n hn
    simp only [Mke, Bool.or_eq_true, beq_iff_eq, or_assoc] at hM
    simp only [isM, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hi
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (exfalso; omega)
      | (cases hof; done)
      | ( cases on
          · exact absurd rfl (h1001 rfl)
          · exact Or.inr ⟨rfl, rfl⟩)

theorem decModes_idle {on : Bool} {ns : List Nat} {final : UInt8}
    (h : Stream.decModes on ns final = .withheld) (w : Vt) {n : Nat} (hn : n ∈ ns) :
    w.setMode true n on = w := by
  rw [decModes_split] at h
  obtain ⟨h1, h2, h3⟩ := ite3_eq h (fun _ e => nomatch e) (fun _ e => nomatch e)
  exact setMode_quiet w (dec_withheld h3 n hn) (quiet_of h1 h2 hn)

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
    (r : List (Nat × Bool)) (hst : s = true → t = true) :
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
  cases s
  · rfl
  · obtain rfl := hst rfl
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

theorem go_four (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48 ∨ n = 58) (r1 g1 b1 : Nat)
    (r : List (Nat × Bool))
    (hr : ∀ (b : Nat) (r' : List (Nat × Bool)), r = (b, true) :: r' → False) :
    Vt.applySgr.go p ((n, false) :: (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r) =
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
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; cases heq; exact (hr _ _ rfl).elim
  · rename_i heq; cases heq; rfl
  · rename_i heq; simp at heq
  · rename_i _ _ _ h4 _; exact (h4 _ _ _ _ rfl).elim

theorem go_semi (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48 ∨ n = 58) (r1 : Nat) (s1 : Bool)
    (g1 : Nat) (s2 : Bool) (b1 : Nat) (s3 : Bool) (r : List (Nat × Bool))
    (hc :
      ∀ (b : Nat) (r' : List (Nat × Bool)),
        s1 = true → s2 = true → r = (b, true) :: r' → s3 = true → False) :
    Vt.applySgr.go p ((n, false) :: (2, false) :: (r1, s1) :: (g1, s2) :: (b1, s3) :: r) =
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
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; cases heq; exact (hc _ _ rfl rfl rfl rfl).elim
  · rename_i heq; simp at heq
  · rename_i heq; cases heq; rfl
  · rename_i _ _ _ _ h5; exact (h5 _ _ _ _ _ _ _ rfl).elim

theorem go_two (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48) (s : Bool) {r : List (Nat × Bool)}
    (h3 :
      ∀ (fst r1 g1 b1 : Nat) (r' : List (Nat × Bool)),
        r = (fst, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r' → False)
    (h4 :
      ∀ (r1 g1 b1 : Nat) (r' : List (Nat × Bool)),
        r = (r1, true) :: (g1, true) :: (b1, true) :: r' → s = true → False)
    (h5 :
      ∀ (r1 : Nat) (s1 : Bool) (g1 : Nat) (s2 : Bool) (b1 : Nat) (s3 : Bool)
        (r' : List (Nat × Bool)), r = (r1, s1) :: (g1, s2) :: (b1, s3) :: r' → s = false → False) :
    Vt.applySgr.go p ((n, false) :: (2, s) :: r) = Vt.applySgr.go p r := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; cases heq; exact (h3 _ _ _ _ _ rfl).elim
  · rename_i heq; cases heq; exact (h4 _ _ _ _ rfl rfl).elim
  · rename_i heq; cases heq; exact (h5 _ _ _ _ _ _ _ rfl rfl).elim
  · rw [ite_eq_right
        (by
          simp only [beq_iff_eq]; omega)]
    rfl

theorem go_five_skip (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48) {r : List (Nat × Bool)}
    (hr : ∀ (i : Nat) (r' : List (Nat × Bool)), r = (i, true) :: r' → False) :
    Vt.applySgr.go p ((n, false) :: (5, true) :: r) = Vt.applySgr.go p r := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · rename_i heq; cases heq; exact (hr _ _ rfl).elim
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rw [ite_eq_right
        (by
          simp only [beq_iff_eq]; omega)]
    rfl

theorem go_ext_other (p : Pen) {n : Nat} (hn : n = 38 ∨ n = 48) {rest : List (Nat × Bool)}
    (h5 : ∀ (i : Nat) (s : Bool) (r : List (Nat × Bool)), rest = (5, false) :: (i, s) :: r → False)
    (h2 : ∀ (s : Bool) (r : List (Nat × Bool)), rest = (2, s) :: r → False)
    (h5' : ∀ r : List (Nat × Bool), rest = (5, true) :: r → False) :
    Vt.applySgr.go p ((n, false) :: rest) = p := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left
      (by
        simp only [Bool.or_eq_true, beq_iff_eq]; omega)]
  split
  · exact (h5' _ rfl).elim
  · exact (h5 _ _ _ rfl).elim
  · exact (h2 _ _ rfl).elim
  · exact (h2 _ _ rfl).elim
  · exact (h2 _ _ rfl).elim
  · rw [ite_eq_right
        (by
          simp only [beq_iff_eq]; omega)]
    split
    · exact (h2 _ _ rfl).elim
    · exact (h5' _ rfl).elim
    · rfl

theorem go_58_rest (p : Pen) {rest : List (Nat × Bool)}
    (h1 : ∀ (i : Nat) (r : List (Nat × Bool)), rest = (5, true) :: (i, true) :: r → False)
    (h2 : ∀ (i : Nat) (s : Bool) (r : List (Nat × Bool)), rest = (5, false) :: (i, s) :: r → False)
    (h3 :
      ∀ (s : Bool) (x r1 g1 b1 : Nat) (r : List (Nat × Bool)),
        rest = (2, s) :: (x, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r → False)
    (h4 :
      ∀ (r1 g1 b1 : Nat) (r : List (Nat × Bool)),
        rest = (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r → False)
    (h5 :
      ∀ (r1 : Nat) (s1 : Bool) (g1 : Nat) (s2 : Bool) (b1 : Nat) (s3 : Bool)
        (r : List (Nat × Bool)),
        rest = (2, false) :: (r1, s1) :: (g1, s2) :: (b1, s3) :: r → False) :
    Vt.applySgr.go p ((58, false) :: rest) = Vt.applySgr.go p rest := by
  conv =>
    lhs; unfold Vt.applySgr.go
  dsimp only
  rw [ite_eq_left (by decide)]
  split
  · exact (h1 _ _ rfl).elim
  · exact (h2 _ _ _ rfl).elim
  · exact (h3 _ _ _ _ _ _ rfl).elim
  · exact (h4 _ _ _ _ rfl).elim
  · exact (h5 _ _ _ _ _ _ _ rfl).elim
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
  case case1 | case10 =>
    intro e he; cases he
  case case2 ih | case8 ih | case9 ih | case16 ih => exact ih
  case case3 ih | case4 ih | case5 ih | case6 ih | case7 ih | case11 ih | case12 ih | case13 ih |
    case14 ih | case15 ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · first
      | exact lead_ref _
      | exact ⟨_, _, rfl, rfl⟩
    · exact ih e he
  case case17 n rest _ _ ih =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · split at he
      · split at he
        · rw [List.mem_singleton.1 he]; exact ⟨_, _, rfl, rfl⟩
        · cases he
      · exact code_lead n e he
    · exact ih e he

theorem fields_head {e : Stream.SgrEntry} {y : Nat × Bool} {ys : List (Nat × Bool)}
    (h : e.params = y :: ys) (space : Bool) : ∃ zs, e.fields space = (some y.1, y.2) :: zs := by
  cases e with
  | ref a =>
    show ∃ zs, (Stream.SgrEntry.ref a).fields false = _
    rw [Mediation.fields_false, h]
    exact ⟨_, rfl⟩
  | departs l =>
    show ∃ zs, (Stream.SgrEntry.departs l).fields false = _
    rw [Mediation.fields_false, h]
    exact ⟨_, rfl⟩
  | underlineRgb r g b =>
    simp only [Stream.SgrEntry.params, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, rfl⟩

/-- What linger writes for an SGR sequence's entries begins with a value no colon introduces. -/
theorem fields_lead (ps : List (Nat × Bool)) (space : Bool) :
    ∀ p ∈ ((Stream.sgrEntries ps).flatMap (Stream.SgrEntry.fields space)).head?,
      p.1.isSome ∧ p.2 = false := by
  intro p hp
  cases he : Stream.sgrEntries ps with
  | nil =>
    rw [he] at hp; cases hp
  | cons e
    es =>
    obtain ⟨y, ys, hy, hf⟩ :=
      entries_lead ps e
        (by
          rw [he]; exact List.mem_cons_self)
    obtain ⟨zs, hz⟩ := fields_head hy space
    rw [he, List.flatMap_cons, hz, List.cons_append, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hp
    subst hp
    exact ⟨rfl, hf⟩

theorem flat_head (ps : List (Nat × Bool)) (space : Bool) (b : Nat) (r : List (Nat × Bool))
    (h :
      ((Stream.sgrEntries ps).flatMap (Stream.SgrEntry.fields space)).map
          (fun q => (q.1.getD 0, q.2)) =
        (b, true) :: r) :
    False := by
  cases hf : (Stream.sgrEntries ps).flatMap (Stream.SgrEntry.fields space) with
  | nil =>
    rw [hf] at h; cases h
  | cons q qs =>
    have hq := (fields_lead ps space q (by simp [hf])).2
    rw [hf, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rw [h.1.2] at hq
    cases hq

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

theorem code_plain (n : Nat) : ∀ e ∈ Stream.sgrCode n, ∀ r g b, e ≠ .underlineRgb r g b := by
  intro e he r g b hrgb
  subst hrgb
  unfold Stream.sgrCode at he
  repeat' split at he
  all_goals simp at he

/-- The fields linger writes for entries other than the underline's direct colour, as the
terminal reads them: the entries' parameters. -/
theorem map_fields (space : Bool) {es : List Stream.SgrEntry}
    (h : ∀ e ∈ es, ∀ r g b, e ≠ .underlineRgb r g b) :
    (es.flatMap (Stream.SgrEntry.fields space)).map (fun q => (q.1.getD 0, q.2)) =
      es.flatMap Stream.SgrEntry.params := by
  induction es with
  | nil => rfl
  | cons e es
    ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append,
      ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    congr 1
    cases e with
    | ref a => simp [Stream.SgrEntry.fields, Stream.SgrEntry.params]
    | departs l => simp [Stream.SgrEntry.fields, Stream.SgrEntry.params, Function.comp_def]
    | underlineRgb r g b => exact absurd rfl (h _ List.mem_cons_self r g b)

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

/-- The underline's direct colour, as the terminal reads the fields linger writes for it, with or
without its empty colour space: it changes nothing, and what follows is read as it was. -/
theorem go_underline (p : Pen) (space : Bool) (r1 g1 b1 : Nat) (r : List (Nat × Bool)) :
    Vt.applySgr.go p
        (((Stream.sgrEntries r).flatMap (Stream.SgrEntry.fields space)).map fun q =>
          (q.1.getD 0, q.2)) =
      Vt.applySgr.go p
        (((Stream.SgrEntry.underlineRgb r1 g1 b1).fields space).map (fun q => (q.1.getD 0, q.2)) ++
          ((Stream.sgrEntries r).flatMap (Stream.SgrEntry.fields space)).map fun q =>
            (q.1.getD 0, q.2)) := by
  cases space
  · show
      _ =
        Vt.applySgr.go p
          ((58, false) ::
            (2, true) ::
            (r1, true) ::
            (g1, true) ::
            (b1, true) ::
            ((Stream.sgrEntries r).flatMap (Stream.SgrEntry.fields false)).map fun q =>
              (q.1.getD 0, q.2))
    rw [go_four p (by omega) r1 g1 b1 _ (flat_head r false)]
    rfl
  · show
      _ =
        Vt.applySgr.go p
          ((58, false) ::
            (2, true) ::
            (0, true) ::
            (r1, true) ::
            (g1, true) ::
            (b1, true) ::
            ((Stream.sgrEntries r).flatMap (Stream.SgrEntry.fields true)).map fun q =>
              (q.1.getD 0, q.2))
    rw [go_colon p (by omega) true 0 r1 g1 b1 _]
    rfl

/-- An SGR sequence's parameters, as the terminal reads them, and the fields linger writes for
their entries, with or without the underline's direct colours' empty colour spaces, as it reads
them, set the same pen. -/
theorem go_entries (ps : List (Nat × Bool)) (space : Bool) :
    ∀ p : Pen,
      Vt.applySgr.go p ps =
        Vt.applySgr.go p
          (((Stream.sgrEntries ps).flatMap (Stream.SgrEntry.fields space)).map fun q =>
            (q.1.getD 0, q.2)) := by
  fun_induction Stream.sgrEntries ps
  case case1 =>
    intro p; rfl
  case case2 fst rest ih =>
    intro p; rw [go_sub]; exact ih p
  case case3 n hn i r ih | case4 n hn i _ r ih =>
    intro p
    first
    | rw [go_five p (by omega) true true i r fun _ => rfl]
    | rw [go_five p (by omega) false _ i r fun h => nomatch h]
    rw [ih, List.flatMap_cons, List.map_append]
    rcases hn with rfl | rfl
    · show
        _ =
          Vt.applySgr.go p
            ((38, false) :: (5, false) :: ((UInt8.ofNat (min i 255)).toNat, false) :: _)
      rw [go_five p (by omega) false false _ _ id, color_toNat]
      rfl
    · show
        _ =
          Vt.applySgr.go p
            ((48, false) :: (5, false) :: ((UInt8.ofNat (min i 255)).toNat, false) :: _)
      rw [go_five p (by omega) false false _ _ id, color_toNat]
      rfl
  case case5 n hn _ _ r1 g1 b1 r ih | case6 n hn r1 g1 b1 r _ ih | case7 n hn r1 _ g1 _ b1 _ r _
    ih =>
    intro p
    first
    | rw [go_colon p (by omega) _ _ r1 g1 b1 r]
    | rw [go_four p (by omega) r1 g1 b1 r ‹_›]
    | rw [go_semi p (by omega) r1 _ g1 _ b1 _ r ‹_›]
    rw [ih, List.flatMap_cons, List.map_append]
    rcases hn with rfl | rfl
    · show
        _ =
          Vt.applySgr.go p
            ((38, false) ::
              (2, false) ::
              ((UInt8.ofNat (min r1 255)).toNat, false) ::
              ((UInt8.ofNat (min g1 255)).toNat, false) ::
              ((UInt8.ofNat (min b1 255)).toNat, false) :: _)
      rw [go_semi p (by omega) _ false _ false _ false _ (fun _ _ h => nomatch h), min_toNat,
        min_toNat, min_toNat]
      rfl
    · show
        _ =
          Vt.applySgr.go p
            ((48, false) ::
              (2, false) ::
              ((UInt8.ofNat (min r1 255)).toNat, false) ::
              ((UInt8.ofNat (min g1 255)).toNat, false) ::
              ((UInt8.ofNat (min b1 255)).toNat, false) :: _)
      rw [go_semi p (by omega) _ false _ false _ false _ (fun _ _ h => nomatch h), min_toNat,
        min_toNat, min_toNat]
      rfl
  case case8 n hn s r h3 h4 h5 ih =>
    intro p
    rw [go_two p hn s h3 h4 h5]
    exact ih p
  case case9 n hn r hr ih =>
    intro p
    rw [go_five_skip p hn hr]
    exact ih p
  case case10 n rest hn _ h2 _ _ _ h6 h7 =>
    intro p
    rw [go_ext_other p hn h2 h6 h7]
    rfl
  case case11 i r _ ih | case12 i _ r _ ih =>
    intro p
    first
    | rw [go_five p (by omega) true true i r fun _ => rfl]
    | rw [go_five p (by omega) false _ i r fun h => nomatch h]
    rw [ih, List.flatMap_cons, List.map_append]
    show _ = Vt.applySgr.go p ((58, false) :: (5, true) :: (i, true) :: _)
    rw [go_five p (by omega) true true _ _ (fun _ => rfl)]
    rfl
  case case13 r1 g1 b1 r _ ih | case14 r1 g1 b1 r _ _ ih | case15 r1 _ g1 _ b1 _ r _ _
    ih =>
    intro p
    first
    | rw [go_colon p (by omega) _ _ r1 g1 b1 r]
    | rw [go_four p (by omega) r1 g1 b1 r ‹_›]
    | rw [go_semi p (by omega) r1 _ g1 _ b1 _ r ‹_›]
    rw [ih, List.flatMap_cons, List.map_append]
    exact go_underline p space r1 g1 b1 r
  case case16 r h1 h2 h3 h4 h5 _ ih =>
    intro p
    rw [go_58_rest p h1 h2 h3 h4 h5]
    exact ih p
  case case17 n rest h1 h2 ih =>
    intro p
    have hn : ¬(n = 38 ∨ n = 48 ∨ n = 58) := by omega
    rw [List.flatMap_append, List.map_append, map_fields space]
    · rcases rest with _ | ⟨⟨k, _ | _⟩, tail⟩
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
                ((Stream.sgrEntries ((k, false) :: tail)).flatMap
                      (Stream.SgrEntry.fields space)).map
                  fun q => (q.1.getD 0, q.2))
        by_cases hc : Stream.sgrCode n = []
        · rw [hc, attr_idle p hc]
          rfl
        · rw [code_flat hc, List.singleton_append,
            go_code_attr p hn (fun b r h => flat_head ((k, false) :: tail) space b r h)]
      · rw [go_code_sub p hn k tail, ih]
        show
          _ =
            Vt.applySgr.go p
              ((if n = 4 ∧ k ≤ 5 then
                      [Stream.SgrEntry.departs
                          ((4, false) :: ((k, true) :: tail).takeWhile fun p => p.2)]
                    else []).flatMap
                  Stream.SgrEntry.params ++
                ((Stream.sgrEntries ((k, true) :: tail)).flatMap (Stream.SgrEntry.fields space)).map
                  fun q => (q.1.getD 0, q.2))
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
                    ((Stream.sgrEntries ((k, true) :: tail)).flatMap
                          (Stream.SgrEntry.fields space)).map
                      fun q => (q.1.getD 0, q.2)))
          rw [go_code_sub p (by omega) k, go_sub,
            go_skip _ _ _ (fun x hx => List.all_eq_true.1 List.all_takeWhile x hx)]
        · rw [ite_eq_right h4, sub_idle p h4]
          rfl
    · intro e he
      split at he
      · split at he
        · rw [List.mem_singleton.1 he]
          intro _ _ _ h
          cases h
        · cases he
      · exact code_plain n e he

theorem applySgr_idle (v : Vt) {ps : List (Nat × Bool)} (hne : ps ≠ [])
    (hes : Stream.sgrEntries ps = []) : v.applySgr ps = v := by
  unfold Vt.applySgr
  have he : ps.isEmpty = false := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  rw [go_entries _ false, hes, List.flatMap_nil, List.map_nil, go_nil]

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
        · rw [ite_eq_right (by omega)]
          exact eraseScreen_idle v (by omega)
    | rw [Reads.d4B v (ht _), ha]
      split at h
      · cases h
      · rw [ite_eq_right (by omega)]
        exact eraseLine_idle v (by omega)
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
      exact setModes_idle true true _ v (fun p hp' w => decModes_idle h w (List.mem_map_of_mem hp'))
    | rw [Reads.d6C v (Reads.taken_dec hp hi (by decide)), hp]
      exact
        setModes_idle true false _ v (fun p hp' w => decModes_idle h w (List.mem_map_of_mem hp'))
    | rw [Reads.d4A v (Reads.taken_dec hp hi (by decide)), ha]
      split at h
      · cases h
      · split at h
        · cases h
        · rw [ite_eq_right (by omega)]
          exact eraseScreen_idle v (by omega)
    | rw [Reads.d4B v (Reads.taken_dec hp hi (by decide)), ha]
      split at h
      · cases h
      · rw [ite_eq_right (by omega)]
        exact eraseLine_idle v (by omega)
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
  rcases h with (h | h) | h
  · rcases requests_final h with hf | ⟨rfl, rfl⟩
    · exact d_other v _ hf
    · exact csiDispatch_untaken v (by decide)
  · exact asks_dispatch v hin h
  · simp only [Stream.Csi.modeAsked, Bool.and_eq_true, beq_iff_eq] at h
    exact absurd (h.1.2.symm.trans hin) (List.cons_ne_nil _ _)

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

theorem decModes_ne_owned (on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.decModes on ns final ≠ .owned := by
  intro h
  rw [decModes_split] at h
  exact modes_ne_owned _ _ _ _ (ite3_eq h (fun _ e => nomatch e) (fun _ e => nomatch e)).2.2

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
  all_goals exact decModes_ne_owned _ _ _ h

theorem inter_ne_owned (vs : List Nat) (m : Option UInt8) (i f : UInt8) :
    Stream.interVerdict vs m i f ≠ .owned := by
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
    | exact inter_ne_owned _ _ _ _ h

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
    have h := Mediation.osc_unowned_of h fun _ h' => by cases h'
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
    by_cases h2 : 30 ≤ c.params.length
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c.params = []
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 30 ≤ c.params.length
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

theorem fold_fields :
    ∀ (rest : List (Option Nat × Bool)) (c : Stream.Csi.Collect),
      c.ignored = false →
        c.inters = [] →
        (c.haveCur = true ∨ c.cur = 0 ∧ c.params ≠ []) →
        c.cur ≤ 65535 →
        c.params.length + rest.length ≤ 29 →
        (∀ p ∈ rest, ∀ n ∈ p.1, n ≤ 65535) →
        ((rest.flatMap fun p => [if p.2 then (0x3A : UInt8) else 0x3B] ++ p.1.elim [] Ref.dec).foldl
              Stream.Csi.Collect.step c).close.params =
          c.params ++ (c.cur, c.curSub) :: rest.map fun p => (p.1.getD 0, p.2)
  | [], c, _, _, hh, hc, hl, _ => by
    have h30 : ¬30 ≤ c.params.length := by
      simp at hl; omega
    simp only [List.flatMap_nil, List.foldl_nil, List.map_nil]
    unfold Stream.Csi.Collect.close
    rcases hh with hh | ⟨-, hp⟩
    · rw [ite_eq_left hh, ite_eq_right h30, Nat.min_eq_left hc]
    · cases hcur : c.haveCur
      · rw [ite_eq_right (by simp), ite_eq_right hp]
        unfold Stream.Csi.Collect.push
        rw [ite_eq_right h30, Nat.min_eq_left hc]
      · rw [ite_eq_left rfl, ite_eq_right h30, Nat.min_eq_left hc]
  | (o, s) :: rest, c, hig, hin, hh, hc, hl, hv => by
    have h30 : ¬30 ≤ c.params.length := by
      simp at hl; omega
    have hs :
      c.step (if s then 0x3A else 0x3B) =
        { c with
          params := c.params ++ [(c.cur, c.curSub)], cur := 0, curSub := s, haveCur := false } := by
      cases s
      · show c.step 0x3B = _
        unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
        dsimp only
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h30, hig, hin,
          Nat.min_eq_left hc]
        rfl
      · show c.step 0x3A = _
        unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
        dsimp only
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h30,
          hig, hin, Nat.min_eq_left hc]
        rfl
    have hl' : c.params.length + 1 + rest.length ≤ 29 := by
      simp at hl; omega
    have hv' : ∀ q ∈ rest, ∀ n ∈ q.1, n ≤ 65535 := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    rw [List.flatMap_cons, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hs]
    cases o with
    | none =>
      rw [Option.elim_none, List.foldl_nil,
        fold_fields rest
          { c with
            params := c.params ++ [(c.cur, c.curSub)], cur := 0, curSub := s, haveCur := false }
          hig hin (.inr ⟨rfl, by simp⟩) (Nat.zero_le _)
          (by
            simp only [List.length_append, List.length_singleton]; omega)
          hv']
      simp
    | some n =>
      have hn : n ≤ 65535 := hv (some n, s) List.mem_cons_self n rfl
      rw [Option.elim_some,
        fold_dec n hn
          { c with
            params := c.params ++ [(c.cur, c.curSub)], cur := 0, curSub := s, haveCur := false }
          hig hin rfl,
        fold_fields rest
          { c with
            params := c.params ++ [(c.cur, c.curSub)], cur := n, curSub := s, haveCur := true }
          hig hin (.inl rfl) hn
          (by
            simp only [List.length_append, List.length_singleton]; omega)
          hv']
      simp

/-- What the terminal reads in a private marker, fields as linger writes them, the first with a
value and no colon, and intermediate bytes, at most 30 fields, each value at most 65535: those
fields, an empty one as 0. -/
theorem read_subFields {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F)
    {fs : List (Option Nat × Bool)} (hq : fs.length ≤ 30) (hv : ∀ p ∈ fs, ∀ n ∈ p.1, n ≤ 65535)
    (hh : ∀ p ∈ fs.head?, p.1.isSome ∧ p.2 = false) {is : List UInt8}
    (hi : ∀ x ∈ is, 0x20 ≤ x ∧ x ≤ 0x2F) :
    (Stream.Csi.read (m.toList ++ Stream.subFields fs ++ is)).params =
      fs.map fun p => (p.1.getD 0, p.2) := by
  show ((m.toList ++ Stream.subFields fs ++ is).foldl Stream.Csi.Collect.step {}).close.params = _
  rw [List.foldl_append, List.foldl_append, Mediation.fold_marker hm, Mediation.fold_inters is _ hi,
    close_params]
  cases fs with
  | nil => rfl
  | cons q rest =>
    obtain ⟨o, b⟩ := q
    obtain ⟨ho, hb⟩ := hh (o, b) (by simp)
    subst hb
    obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.mp ho
    simp only [Stream.subFields, Option.elim_some]
    have hn := hv _ List.mem_cons_self n rfl
    rw [List.foldl_append, fold_dec n hn { marker := m } rfl rfl rfl,
      fold_fields rest { marker := m, cur := n, haveCur := true } rfl rfl (.inl rfl) hn
        (by
          simp at hq ⊢; omega)
        (fun p hp => hv p (List.mem_cons_of_mem _ hp))]
    rfl

theorem read_subParams {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F)
    {qs : List (Nat × Bool)} (hq : qs.length ≤ 30) (hv : ∀ p ∈ qs, p.1 ≤ 65535)
    (hh : ∀ p ∈ qs.head?, p.2 = false) {is : List UInt8} (hi : ∀ x ∈ is, 0x20 ≤ x ∧ x ≤ 0x2F) :
    (Stream.Csi.read (m.toList ++ Stream.subParams qs ++ is)).params = qs := by
  rw [← Mediation.subFields_some,
    read_subFields hm (fs := qs.map fun p => (some p.1, p.2)) (by simpa using hq)
      (fun p hp n hn => by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
        simp only [Option.mem_def, Option.some.injEq] at hn
        subst hn
        exact hv q hq')
      (fun p hp => by
        cases qs with
        | nil => cases hp
        | cons q
          rest =>
          simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          exact ⟨rfl, hh q (by simp)⟩)
      hi,
    List.map_map]
  simp [Function.comp_def]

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

theorem close_haveCur (c : Stream.Csi.Collect) (h : c.close.params = []) :
    c.close.haveCur = false := by
  unfold Stream.Csi.Collect.close at h ⊢
  by_cases hh : c.haveCur = true
  · exfalso
    rw [ite_eq_left hh] at h
    by_cases hl : 30 ≤ c.params.length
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
      by_cases hl : 30 ≤ c.params.length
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

theorem interEnd_idle (v : Vt) {c : Stream.Csi.Collect} (hk : Mediation.Kept c.close) {f : UInt8}
    (hq :
      ¬(f = 0x71 ∧
          c.close.inters = [0x20] ∧
          c.close.marker = none ∧
          c.close.ignored = false ∧ (c.close.params.map (·.1)).getD 0 0 < 8))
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
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hf, hi⟩, hp⟩, hg⟩ := h
      have hi' : c.close.inters = [0x20] := interOf_single hi (by decide) (by decide)
      split
      · rename_i h7
        refine (hq ⟨hf, hi', getD_none hk.1 hp, hg, ?_⟩).elim
        rw [← first_close c]
        omega
      · split
        · rename_i h7
          refine (hq ⟨hf, hi', getD_none hk.1 hp, hg, ?_⟩).elim
          rw [← first_close c]
          rw [beq_iff_eq] at h7
          omega
        · rfl
    · rfl
  have hbl : (Mediation.toVt c.close).blink f v.modes.cursorBlink = v.modes.cursorBlink := by
    unfold CsiState.blink
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hf, hi⟩, hp⟩, hg⟩, h7⟩ := h
      have hi' : c.close.inters = [0x20] := interOf_single hi (by decide) (by decide)
      refine (hq ⟨hf, hi', getD_none hk.1 hp, hg, ?_⟩).elim
      rw [← first_close c]
      exact h7
    · rfl
  rw [hs, hsh, hbl]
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
          (Stream.Csi.read body).marker = none ∧
          (Stream.Csi.read body).ignored = false ∧ (Stream.Csi.read body).values.getD 0 0 < 8) ∧
      ¬(f = 0x70 ∧
          (Stream.Csi.read body).inters = [0x21] ∧
          (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).ignored = false) := by
  constructor
  · rintro ⟨rfl, hi, hm, hg, h7⟩
    unfold Stream.csiVerdict at h
    simp only [hi, hm, hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false] at h
    refute h
    simp only [Stream.interVerdict] at h
    split at h
    · split at h <;> cases h
    · split at h
      · cases h
      · omega
  · rintro ⟨rfl, hi, hm, hg⟩
    unfold Stream.csiVerdict at h
    simp only [hi, hm, hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false] at h
    refute h

theorem owned_inter {body : List UInt8} {f x : UInt8} (hx : x ∈ body) (hx1 : 0x20 ≤ x)
    (hx2 : x ≤ 0x2F) (h : Stream.csiOwned body f = true) :
    (Stream.Csi.read body).inters ≠ [0x20] ∧ (Stream.Csi.read body).inters ≠ [0x21] := by
  unfold Stream.csiOwned at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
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
  · simp only [Stream.Csi.modeAsked, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.2]
    exact ⟨by decide, by decide⟩

theorem long_inter {body : List UInt8} {f : UInt8}
    (h : Stream.longVerdict (Stream.Csi.read body) f = .withheld) :
    ¬(f = 0x71 ∧
          (Stream.Csi.read body).inters = [0x20] ∧
          (Stream.Csi.read body).marker = none ∧
          (Stream.Csi.read body).ignored = false ∧ (Stream.Csi.read body).values.getD 0 0 < 8) ∧
      ¬(f = 0x70 ∧
          (Stream.Csi.read body).inters = [0x21] ∧
          (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).ignored = false) := by
  unfold Stream.longVerdict at h
  split at h
  · rename_i hig
    exact
      ⟨fun ⟨_, _, _, hg, _⟩ =>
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
      rw [hm, hi, hg] at h2
      rw [hm, hi, hg, values_eq, read_spell_params, ← values_eq] at h1
      exact ⟨fun ⟨a, b, c, _, e⟩ => h1 ⟨a, b, c, rfl, e⟩, fun ⟨a, b, c, _⟩ => h2 ⟨a, b, c, rfl⟩⟩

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
            (Stream.Csi.read (ps ++ x :: is')).ignored = false ∧
            (Stream.Csi.read (ps ++ x :: is')).values.getD 0 0 < 8) ∧
        ¬(f = 0x70 ∧
            (Stream.Csi.read (ps ++ x :: is')).inters = [0x21] ∧
            (Stream.Csi.read (ps ++ x :: is')).marker = none ∧
            (Stream.Csi.read (ps ++ x :: is')).ignored = false) := by
      rcases h' with h' | h'
      · obtain ⟨a, b⟩ := owned_inter (x := x) (by simp) hx1 hx2 h'
        exact ⟨fun ⟨_, e, _, _, _⟩ => a e, fun ⟨_, e, _, _⟩ => b e⟩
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
  | .osc _ _, ok, h =>
    osc_idle hb ok (h.symm.imp_left fun h => Mediation.osc_unowned_of h fun _ h' => by cases h')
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

/-! ## VS16 the terminal drops -/

/-- A printable character of no width above ASCII, but a format character, widens the glyph it
joins (`Vt.widens`) or else joins it. -/
theorem print_zero_width {u : Vt} {c : Char} (hp : Printable c) (hh : 0x7F ≤ c.toNat)
    (hw : charWidth c = 0) (hf : isFormatter c.toNat = false) :
    u.print c = if u.widens c then u.printWiden c else u.printMark c := by
  unfold Vt.print
  dsimp only
  rw [Conform.printChar_high u c hp hh, hw, ite_eq_left (by rfl),
    ite_eq_right
      (by
        rw [hf]; exact Bool.false_ne_true)]

/-- The glyph a mark joins (`Vt.markCol`) on a terminal a repaint reproduces is no shadow. -/
theorem markCol_unshadowed {v : Vt} (hr : Renderable v) :
    (v.getCell v.markCol v.cursor.y).width ≠ 0 := by
  have hp := (rowOk_getRow hr v.cursor.y).pairs
  unfold Vt.markCol
  dsimp only
  generalize (if v.cursor.pending then v.cursor.x else v.cursor.x - 1) = c0
  by_cases h : (v.getCell c0 v.cursor.y).width = 0 ∧ c0 ≠ 0
  · rw [ite_eq_left (by simp [h.1, h.2])]
    have := ((hp c0).2 h.1).2
    change (Row.at (v.getRow v.cursor.y) (c0 - 1)).width ≠ 0
    omega
  · rw [ite_eq_right (by simpa using h)]
    intro h0
    exact h ⟨h0, ((hp c0).2 h0).1⟩

/-- A cell of the width and pen of the cell it is written over, which is no shadow, keeps every
pair of its row. -/
theorem pairOk_setCell {row : Row} {x : Nat} {c : Cell} (hp : ∀ j, PairOk row j)
    (hn : (row.at x).width ≠ 0) (hw : c.width = (row.at x).width) (hpen : c.pen = (row.at x).pen) :
    ∀ j, PairOk (row.setIfInBounds x c) j := by
  have hat :
    ∀ k, Row.at (row.setIfInBounds x c) k = if k = x ∧ x < row.size then c else row.at k := by
    intro k
    unfold Row.at
    by_cases hk : k = x
    · subst hk
      by_cases hs : k < row.size
      · rw [getD_set_self _ _ _ _ hs, ite_eq_left ⟨rfl, hs⟩]
      · rw [ite_eq_right (fun h => hs h.2)]
        simp [hs]
    · rw [getD_set_ne _ _ _ _ _ hk, ite_eq_right (fun h => hk h.1)]
  have hwk : ∀ k, (Row.at (row.setIfInBounds x c) k).width = (row.at k).width := by
    intro k
    rw [hat k]
    split
    · rename_i h
      rw [h.1, hw]
    · rfl
  have hsk : ∀ k, Cell.shadow (Row.at (row.setIfInBounds x c) k) = Cell.shadow (row.at k) := by
    intro k
    rw [hat k]
    split
    · rename_i h
      rw [h.1]
      unfold Cell.shadow
      rw [hpen]
    · rfl
  intro j
  refine ⟨fun h2 => ?_, fun h0 => ?_⟩
  · rw [hwk] at h2
    rw [hsk, ← (hp j).1 h2, hat, ite_eq_right]
    rintro ⟨hj, -⟩
    subst hj
    exact
      hn
        (by
          rw [(hp j).1 h2]; rfl)
  · rw [hwk] at h0
    rw [hwk]
    exact (hp j).2 h0

/-- A row whose pairs are whole is its own repair around any column. -/
theorem mendNear_of_pairOk {row : Row} (h : ∀ j, PairOk row j) (x : Nat) :
    row.mendNear x = row := by
  rw [Row.mendNear, mendAt_of_pairOk h, mendAt_of_pairOk h, mendAt_of_pairOk h, mendAt_of_pairOk h]

/-- The row a cell written and repaired at its column leaves. -/
theorem row_mend_put (v : Vt) (x y : Nat) (c : Cell) (hy : y < v.grid.size) :
    ((v.putCell x y c).mendRow x y).getRow y = Row.mendNear ((v.getRow y).setIfInBounds x c) x := by
  rw [mendRow_eq, ← getRow_putCell_same _ _ _ _ hy]
  unfold Vt.getRow
  apply getD_set_self
  rw [putCell_eq]
  simpa using hy

/-- A mark the glyph it joins (`Vt.markCol`) has room for, on a terminal a repaint reproduces,
joins that glyph and changes nothing else of the cursor's row. -/
theorem row_printMark {v : Vt} (hr : Renderable v) (hy : v.cursor.y < v.grid.size) (m : Char)
    (hcap : (v.getCell v.markCol v.cursor.y).marks.length < 8) :
    (v.printMark m).getRow v.cursor.y =
      (v.getRow v.cursor.y).setIfInBounds v.markCol
        { v.getCell v.markCol v.cursor.y with
          marks := (v.getCell v.markCol v.cursor.y).marks ++ [m] } := by
  have hp := (rowOk_getRow hr v.cursor.y).pairs
  unfold Vt.printMark
  dsimp only
  rw [ite_eq_right (by omega)]
  show ((v.putCell _ _ _).mendRow _ _).getRow _ = _
  rw [row_mend_put _ _ _ _ hy]
  apply mendNear_of_pairOk
  exact pairOk_setCell hp (markCol_unshadowed hr) rfl rfl

/-- **VS16 a terminal drops, as `Stream.dropsVs16` judges it, leaves the terminal as it is**, from
between sequences and characters on a terminal a repaint reproduces: the glyph it would join holds
eight marks, which a mark the probe adds leaves unchanged, or it is one column wide in the last
column, VS16 would make it two, and autowrap is off or the screen one column wide. -/
theorem print_dropped {v : Vt} (hr : Renderable v) (hgd : Good v) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) (ha : v.u8acc = 0)
    (hd : Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v = true) :
    v.print '\uFE0F' = v := by
  have hy : v.cursor.y < v.grid.size := by
    rw [hr.main.1]
    exact hgd.curY
  have hcx := Good.markCol_lt hgd
  have hsize := (rowOk_getRow hr v.cursor.y).size
  have probe : v.feed (Vt.Ref.utf8 [0x300]) = v.printMark '\u0300' := by
    rw [show Vt.Ref.utf8 [0x300] = utf8 '\u0300' by decide,
      utf8_feed _
        (by
          unfold Printable; decide)
        hg hu ha,
      print_zero_width
        (by
          unfold Printable; decide)
        (by decide) (by decide +kernel) (by decide +kernel),
      widens_of_ne hr (by decide), ite_eq_right Bool.false_ne_true]
  rw [print_zero_width
      (by
        unfold Printable; decide)
      (by decide) (by decide +kernel) (by decide +kernel)]
  unfold Stream.dropsVs16 at hd
  rw [probe] at hd
  change
    (decide ((v.printMark '\u0300').getRow v.cursor.y = v.getRow v.cursor.y) ||
        decide
            (((v.printMark '\u0300').getRow v.cursor.y).getD (v.cols - 1) default ≠
              (v.getRow v.cursor.y).getD (v.cols - 1) default) &&
          ((v.getRow v.cursor.y).getD (v.cols - 1) default).width == 1 &&
          Vt.Ref.glyphWidth ((v.getRow v.cursor.y).getD (v.cols - 1) default).base
              (((v.getRow v.cursor.y).getD (v.cols - 1) default).marks ++ ['\uFE0F']) ==
            2 &&
          (!v.modes.wrap || v.cols == 1)) =
      true at hd
  by_cases hcap : (v.getCell v.markCol v.cursor.y).marks.length < 8
  · rw [row_printMark hr hy _ hcap] at hd
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    rcases hd with hd | ⟨⟨⟨hd, h1⟩, h2⟩, h3⟩
    · have hcx' : v.markCol < (v.getRow v.cursor.y).size := by
        rw [hsize]; exact hcx
      have e := congrArg (fun r : Row => (r.getD v.markCol default).marks.length) hd
      simp only [getD_set_self _ _ _ _ hcx', List.length_append, List.length_singleton] at e
      change
        (v.getCell v.markCol v.cursor.y).marks.length + 1 =
          (v.getCell v.markCol v.cursor.y).marks.length at e
      omega
    · have hlast : v.markCol = v.cols - 1 := by
        by_cases hne : v.markCol = v.cols - 1
        · exact hne
        · exact absurd (getD_set_ne _ _ _ _ _ (Ne.symm hne)) hd
      have hg1 : (v.getCell v.markCol v.cursor.y).width = 1 := by
        rw [hlast]; exact h1
      have hg2 :
        Vt.Ref.glyphWidth (v.getCell v.markCol v.cursor.y).base
            ((v.getCell v.markCol v.cursor.y).marks ++ ['\uFE0F']) =
          2 := by
        rw [hlast]; exact h2
      have hwd : v.widens '\uFE0F' = true := by
        unfold Vt.widens
        simp only [hcap, hg1, hg2, decide_true, beq_self_eq_true, Bool.and_self]
      rw [ite_eq_left hwd]
      unfold Vt.printWiden
      dsimp only
      rw [ite_eq_right (by omega)]
      rw [ite_eq_right]
      simp only [Bool.not_eq_true'] at h3
      rcases h3 with h3 | h3 <;> simp [h3]
  · have hwd : v.widens '\uFE0F' = false := by
      unfold Vt.widens
      simp only [hcap, decide_false, Bool.false_and]
    rw [ite_eq_right
        (by
          rw [hwd]; exact Bool.false_ne_true)]
    unfold Vt.printMark
    dsimp only
    rw [ite_eq_left (by omega)]

/-- VS16 a terminal drops (`Stream.dropsVs16`), fed between sequences and characters to a live
terminal, leaves it as it is. -/
theorem dropped_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    (hd : Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v = true) :
    v.feed (Stream.Token.char '\uFE0F').bytes = v := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have ha := u8Ok_of_liveReachable hv hu
  show v.feed (String.utf8EncodeChar '\uFE0F') = v
  rw [← utf8_eq_utf8EncodeChar,
    utf8_feed _
      (by
        unfold Printable; decide)
      hg hu ha]
  exact print_dropped (renderable_of_liveReachable hv) (good_of_liveReachable hv) hg hu ha hd

theorem ignores_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) (t : Stream.Token)
    (ok : t.Ok)
    (hidden :
      t.verdict = .withheld ∨
        t.verdict = .owned ∨
        t.verdict = .widens ∧
          Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v = true) :
    (v.feed t.bytes).feed [0x7F] = v.feed [0x7F] := by
  rcases hidden with h | h | ⟨hw, hd⟩
  · exact ignores_of hb (hidden_feed hv hb t ok (hidden_cases (.inl h)))
  · exact ignores_of hb (hidden_feed hv hb t ok (hidden_cases (.inr h)))
  · obtain rfl := Mediation.widens_char ok hw
    rw [dropped_feed hv hb hd]

/-! ## Rewritten tokens -/

theorem setModes_map (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    v.setModes priv ps on = (ps.map (·.1)).foldl (fun w n => w.setMode priv n on) v := by
  unfold Vt.setModes
  rw [List.foldl_map]

theorem foldl_filter_mem {α β : Type} (g : β → α → β) (P : α → Bool) :
    ∀ (l : List α),
      (∀ a ∈ l, ∀ b, P a = false → g b a = b) → ∀ b : β, l.foldl g b = (l.filter P).foldl g b
  | [], _, _ => rfl
  | a :: l, hg, b => by
    have hl : ∀ x ∈ l, ∀ b, P x = false → g b x = b := fun x hx => hg x (List.mem_cons_of_mem a hx)
    cases ha : P a with
    | true =>
      rw [List.filter_cons_of_pos ha, List.foldl_cons, List.foldl_cons]
      exact foldl_filter_mem g P l hl _
    | false =>
      rw [List.filter_cons_of_neg (by simp [ha]), List.foldl_cons, hg a List.mem_cons_self b ha]
      exact foldl_filter_mem g P l hl b

theorem setModes_filter (v : Vt) (priv on : Bool) (P : Nat → Bool) {ps qs : List (Nat × Bool)}
    (hidle : ∀ n ∈ ps.map (·.1), ∀ w : Vt, P n = false → w.setMode priv n on = w)
    (hq : qs.map (·.1) = (ps.map (·.1)).filter P) :
    v.setModes priv ps on = v.setModes priv qs on := by
  rw [setModes_map, setModes_map, hq]
  exact foldl_filter_mem (fun w n => w.setMode priv n on) P _ (fun a ha b hb => hidle a ha b hb) v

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
  have hrest :
    s.params.toList.foldl (fun w p => w.restoreMode p.1) v =
      t.params.toList.foldl (fun w p => w.restoreMode p.1) v := by
    have e := congrArg (fun l : List Nat => l.foldl (fun w n => w.restoreMode n) v) hv
    simpa only [List.foldl_map] using e
  have hsave :
    s.params.toList.foldl (fun w p => w.saveMode p.1) v =
      t.params.toList.foldl (fun w p => w.saveMode p.1) v := by
    have e := congrArg (fun l : List Nat => l.foldl (fun w n => w.saveMode n) v) hv
    simpa only [List.foldl_map] using e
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
    · simp only [harg, hsize, hempty, hmodes, hrest, hsave]
      simp only [hp]
      split
      all_goals
        first
        | rfl
        | exact absurd rfl h6

theorem shape_congr {s t : CsiState} (h1 : s.inter = t.inter) (h2 : s.priv = t.priv)
    (h3 : s.ignore = t.ignore) (h4 : s.first = t.first) (f : UInt8) (o : Fin 7) :
    s.shape f o = t.shape f o := by
  unfold CsiState.shape
  simp only [h1, h2, h3, h4]

theorem blink_congr {s t : CsiState} (h1 : s.inter = t.inter) (h2 : s.priv = t.priv)
    (h3 : s.ignore = t.ignore) (h4 : s.first = t.first) (f : UInt8) (o : Bool) :
    s.blink f o = t.blink f o := by
  unfold CsiState.blink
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
    shape_congr e1 e2 e3 e4, blink_congr e1 e2 e3 e4]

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
    (hl : ns.length ≤ 30) (hv : ∀ n ∈ ns, n ≤ 65535) {is : List UInt8}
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

theorem subFields_range (fs : List (Option Nat × Bool)) :
    ∀ b ∈ Stream.subFields fs, 0x30 ≤ b ∧ b ≤ 0x3F := by
  intro b hb
  rcases Mediation.subFields_bytes fs b hb with ⟨h1, h2⟩ | rfl | rfl
  · exact ⟨h1, by u8⟩
  · decide
  · decide

theorem subParams_range (qs : List (Nat × Bool)) :
    ∀ b ∈ Stream.subParams qs, 0x30 ≤ b ∧ b ≤ 0x3F := by
  rw [← Mediation.subFields_some]
  exact subFields_range _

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
    (hidle :
      ∀ n ∈ (Stream.Csi.read ps).values,
        ∀ w : Vt, P n = false → w.setMode (m.getD 0 == 0x3F) n on = w) :
    v.feed ([0x1B, 0x5B] ++ m.toList ++ Ref.params ((Stream.Csi.read ps).values.filter P) ++ [f]) =
      v.feed ([0x1B, 0x5B] ++ ps ++ [f]) := by
  have hcap := Mediation.read_capped ps
  have hkl : ((Stream.Csi.read ps).values.filter P).length ≤ 30 :=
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

/-- DECSTBM with a bottom of 0 written, from a boundary, leaves the terminal as its top alone, the
bottom omitted, does. -/
theorem stbm_rw {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read ps).marker = none)
    (hig : (Stream.Csi.read ps).ignored = false)
    (h0 : ((Stream.Csi.read ps).params.map (·.1)).getD 1 0 = 0) :
    v.feed
        (Ref.csi
          (if ((Stream.Csi.read ps).params.map (·.1)).getD 0 0 = 0 then []
          else [((Stream.Csi.read ps).params.map (·.1)).getD 0 0])
          0x72) =
      v.feed ([0x1B, 0x5B] ++ ps ++ [0x72]) := by
  have hn' : ((Stream.Csi.read ps).params.map (·.1)).getD 0 0 ≤ 65535 := Reads.value_le ps 0
  have harg :
    ∀ i d,
      (Reads.col ps).arg i d = Reads.dflt d (((Stream.Csi.read ps).params.map (·.1)).getD i 0) :=
    fun i d => Reads.col_arg ps i d
  generalize hn : ((Stream.Csi.read ps).params.map (·.1)).getD 0 0 = n at hn' ⊢
  have hl : (if n = 0 then [] else [n] : List Nat).length ≤ 30 := by split <;> simp
  have hv : ∀ k ∈ (if n = 0 then [] else [n] : List Nat), k ≤ 65535 := by
    split
    · intro k hk
      cases hk
    · intro k hk
      rw [List.mem_singleton] at hk
      exact hk ▸ hn'
  have hcsi := Mediation.read_csi (m := none) (by simp) hl
  have hpar := read_refParams (m := none) (by simp) hl hv (is := []) (by simp)
  simp only [Option.toList_none, List.nil_append, List.append_nil] at hcsi hpar
  have hval :
    ∀ i d,
      (Reads.col (Ref.params (if n = 0 then [] else [n]))).arg i d =
        Reads.dflt d ((if n = 0 then [] else [n] : List Nat).getD i 0) := by
    intro i d
    rw [Reads.col_arg]
    show
      Reads.dflt d
          (((Stream.Csi.read (Ref.params (if n = 0 then [] else [n]))).params.map (·.1)).getD i 0) =
        _
    rw [hpar, List.map_map]
    simp [Function.comp_def]
  have hp1 : (Reads.col (Ref.params (if n = 0 then [] else [n]))).priv = 0 := by
    rw [Reads.col_priv, hcsi.1]
    rfl
  have hi1 : (Reads.col (Ref.params (if n = 0 then [] else [n]))).ignore = false := by
    rw [Reads.col_ignore, hcsi.2.2]
  have hp2 : (Reads.col ps).priv = 0 := by
    rw [Reads.col_priv, hm]
    rfl
  have hi2 : (Reads.col ps).ignore = false := by rw [Reads.col_ignore, hig]
  have ha0 :
    (Reads.col (Ref.params (if n = 0 then [] else [n]))).arg 0 1 = (Reads.col ps).arg 0 1 := by
    rw [hval, harg, hn]
    split <;> simp_all
  have ha1 :
    (Reads.col (Ref.params (if n = 0 then [] else [n]))).arg 1 v.rows =
      (Reads.col ps).arg 1 v.rows := by
    rw [hval, harg, h0]
    split <;> rfl
  unfold Ref.csi
  refine
    plain_feed_congr hb (refParams_bytes (m := none) (by simp) _) hps (by decide) (by decide) ?_
  rw [Reads.d72 v (Reads.taken_plain hp1 hi1 _) hp1, Reads.d72 v (Reads.taken_plain hp2 hi2 _) hp2,
    ha0, ha1]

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
        (fun n _ w hn => setMode_ansi_idle w (by simpa using hn) true)
  · rw [ansi_rewrites h]
    exact
      modes_feed hb hps h1 h2 (fun s hs => Reads.d6C v hs) (m := none) (by simp) hm hig
        (fun s hs hi => Reads.taken_plain hs hi _) (fun n => (Stream.ansiMode n).isSome)
        (fun n _ w hn => setMode_ansi_idle w (by simpa using hn) false)
  · exact absurd rfl h6
  · split at h
    · rename_i hc
      injection h with h
      subst h
      exact stbm_rw hb hps hm hig hc.2
    · cases h
  · split at h
    · cases h
    · injection h with h
      subst h
      exact
        plain_feed_congr (a := []) hb (by decide) hps (by decide) (by decide)
          ((Reads.d75 v (Reads.taken_plain rfl rfl _)).trans (Reads.d75 v (ht _)).symm)

/-! ## A DECSET or DECRST the mediator rewrites -/

/-- A screen with the mouse's protocol `m`, the keypad `k` and the mouse's encoding `e`. -/
def withMke (w : Vt) (m : Nat) (k : Bool) (e : Encoding) : Vt :=
  { w with
    modes :=
      { w.modes with
        mouse := m, appKeypad := k, mouseEncoding := e } }

/-- The mouse's protocol after DECSET (`on`) or DECRST of the mode `n`, from `m`. -/
def mouseStep (on : Bool) (m n : Nat) : Nat :=
  if isM n then (if on then n else 0) else if n == 1001 then (if on then m else 0) else m

/-- The keypad after DECSET (`on`) or DECRST of the mode `n`, from `k`. -/
def keypadStep (on k : Bool) (n : Nat) : Bool := if n = 66 then on else k

/-- The mouse's encoding after DECSET (`on`) or DECRST of the mode `n`, from `e`. -/
def encStep (on : Bool) (e : Encoding) (n : Nat) : Encoding :=
  match Encoding.ofMode n with
  | some x => if on then x else if e = x then .none else e
  | none => e

/-- The mode and the setting of a sequence of the mouse, the keypad or an encoding. -/
def pairOf : Ref.Seq → Nat × Bool
  | .set m b => (m.number, b)
  | .keypad b => (66, b)
  | _ => (0, false)

/-- The DEC private modes `Vt.setMode` acts on apart from the mouse, the keypad and the
encodings. -/
def Acts (n : Nat) : Bool :=
  n == 1 || n == 5 || n == 6 || n == 7 || n == 12 || n == 25 || n == 47 || n == 1004 || n == 1047 ||
    n == 1048 ||
    n == 1049 ||
    n == 2004 ||
    n == 2026

theorem setMode_idle (w : Vt) {n : Nat} (ha : Acts n = false) (hk : Mke n = false) (on : Bool) :
    w.setMode true n on = w := by
  unfold Vt.setMode
  simp only [↓reduceIte]
  split
  all_goals
    first
    | (cases ha; done)
    | (cases hk; done)
    | rfl

theorem withMke_toAlt (w : Vt) (m : Nat) (k : Bool) (e : Encoding) :
    (withMke w m k e).toAlt = withMke w.toAlt m k e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ag, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := w
  rcases ag with _ | ⟨_, _⟩ <;> rfl

theorem withMke_toMain (w : Vt) (m : Nat) (k : Bool) (e : Encoding) :
    (withMke w m k e).toMain = withMke w.toMain m k e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ag, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := w
  rcases ag with _ | ⟨_, _⟩ <;> rfl

theorem withMke_enterAlt (w : Vt) (m : Nat) (k : Bool) (e : Encoding) :
    (withMke w m k e).enterAlt = withMke w.enterAlt m k e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ag, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := w
  rcases ag with _ | ⟨_, _⟩ <;> rfl

theorem withMke_leaveAltClear (w : Vt) (m : Nat) (k : Bool) (e : Encoding) :
    (withMke w m k e).leaveAltClear = withMke w.leaveAltClear m k e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ag, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := w
  rcases ag with _ | ⟨_, _⟩ <;> rfl

theorem withMke_leaveAlt (w : Vt) (m : Nat) (k : Bool) (e : Encoding) :
    (withMke w m k e).leaveAlt = withMke w.leaveAlt m k e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ag, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := w
  rcases ag with _ | ⟨_, _⟩ <;> rfl

theorem withMke_setMode (w : Vt) {n : Nat} (hn : Mke n = false) (on : Bool) (m : Nat) (k : Bool)
    (e : Encoding) : (withMke w m k e).setMode true n on = withMke (w.setMode true n on) m k e := by
  cases ha : Acts n with
  | false => rw [setMode_idle (withMke w m k e) ha hn, setMode_idle w ha hn]
  | true =>
    simp only [Acts, Bool.or_eq_true, beq_iff_eq, or_assoc] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases on
      · exact withMke_toMain w m k e
      · exact withMke_toAlt w m k e
    · rfl
    · cases on
      · exact withMke_leaveAltClear w m k e
      · exact withMke_toAlt w m k e
    · cases on <;> rfl
    · cases on
      · exact withMke_leaveAlt w m k e
      · exact withMke_enterAlt w m k e
    · rfl
    · rfl

theorem setMode_mke (w : Vt) (m : Nat) (k : Bool) (e : Encoding) {n : Nat} (hn : Mke n = true)
    (on : Bool) :
    (withMke w m k e).setMode true n on =
      withMke w (mouseStep on m n) (keypadStep on k n) (encStep on e n) := by
  simp only [Mke, Bool.or_eq_true, beq_iff_eq, or_assoc] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases on <;> rfl

theorem ofMode_none {n : Nat} (h1 : n ≠ 1005) (h2 : n ≠ 1006) (h3 : n ≠ 1015) (h4 : n ≠ 1016) :
    Encoding.ofMode n = none := by
  unfold Encoding.ofMode
  split
  all_goals
    first
    | (exfalso; omega)
    | rfl

theorem ofMode_ne {n : Nat} {x : Encoding} (h : Encoding.ofMode n = some x) : x ≠ .none := by
  unfold Encoding.ofMode at h
  split at h
  all_goals
    first
    | (cases h; done)
    | (cases h; decide)

theorem enc_ne {vs : List Nat} {x : Encoding} (h : (encsOf vs).getLast? = some x) : x ≠ .none := by
  obtain ⟨_, -, hn⟩ := List.mem_filterMap.1 (List.mem_of_getLast? h)
  exact ofMode_ne hn

theorem steps_idle (on : Bool) {n : Nat} (hn : Mke n = false) (m : Nat) (k : Bool) (e : Encoding) :
    mouseStep on m n = m ∧ keypadStep on k n = k ∧ encStep on e n = e := by
  simp only [Mke, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hn
  have h1 : ¬isM n = true := by
    rw [Bool.not_eq_true]
    simp only [isM, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  have h2 : ¬(n == 1001) = true := by
    simp only [beq_iff_eq]
    omega
  refine ⟨?_, ite_eq_right (by omega), ?_⟩
  · unfold mouseStep
    rw [ite_eq_right h1, ite_eq_right h2]
  · simp only [encStep, ofMode_none (n := n) (by omega) (by omega) (by omega) (by omega)]

theorem setMode_keeps (w : Vt) {n : Nat} (hn : Mke n = false) (on : Bool) :
    (w.setMode true n on).modes.mouse = w.modes.mouse ∧
      (w.setMode true n on).modes.appKeypad = w.modes.appKeypad ∧
      (w.setMode true n on).modes.mouseEncoding = w.modes.mouseEncoding := by
  have e := withMke_setMode w hn on w.modes.mouse w.modes.appKeypad w.modes.mouseEncoding
  have e1 := congrArg (fun x : Vt => x.modes.mouse) e
  have e2 := congrArg (fun x : Vt => x.modes.appKeypad) e
  have e3 := congrArg (fun x : Vt => x.modes.mouseEncoding) e
  exact ⟨e1, e2, e3⟩

theorem foldl_withMke (on : Bool) (m : Nat) (k : Bool) (e : Encoding) :
    ∀ l : List Nat,
      (∀ n ∈ l, Mke n = false) →
        ∀ x : Vt,
          l.foldl (fun w n => w.setMode true n on) (withMke x m k e) =
            withMke (l.foldl (fun w n => w.setMode true n on) x) m k e
  | [], _, _ => rfl
  | n :: l, h, x => by
    simp only [List.foldl_cons]
    rw [withMke_setMode x (h n List.mem_cons_self) on m k e]
    exact foldl_withMke on m k e l (fun a ha => h a (List.mem_cons_of_mem n ha)) _

theorem keeps_fold (on : Bool) {l : List Nat} (hl : ∀ n ∈ l, Mke n = false) (v : Vt) :
    (l.foldl (fun w n => w.setMode true n on) v).modes.mouse = v.modes.mouse ∧
      (l.foldl (fun w n => w.setMode true n on) v).modes.appKeypad = v.modes.appKeypad ∧
      (l.foldl (fun w n => w.setMode true n on) v).modes.mouseEncoding = v.modes.mouseEncoding := by
  have e := foldl_withMke on v.modes.mouse v.modes.appKeypad v.modes.mouseEncoding l hl v
  have e1 := congrArg (fun x : Vt => x.modes.mouse) e
  have e2 := congrArg (fun x : Vt => x.modes.appKeypad) e
  have e3 := congrArg (fun x : Vt => x.modes.mouseEncoding) e
  exact ⟨e1, e2, e3⟩

theorem filter_nMke (vs : List Nat) : ∀ n ∈ vs.filter (fun n => !Mke n), Mke n = false := by
  intro n hn
  simpa using (List.mem_filter.1 hn).2

theorem plain_mke {on : Bool} {n : Nat} (h : (Stream.decMode on n).isSome = true) :
    Mke n = false := by
  cases hM : Mke n with
  | false => rfl
  | true =>
    simp only [Mke, Bool.or_eq_true, beq_iff_eq, or_assoc] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases h

theorem plain_fold (on : Bool) (vs : List Nat) (v : Vt) :
    (vs.filter fun n => !Mke n).foldl (fun w n => w.setMode true n on) v =
      (plainOf on vs).foldl (fun w n => w.setMode true n on) v := by
  have hidle :
    ∀ a ∈ vs.filter (fun n => !Mke n),
      ∀ b : Vt, (Stream.decMode on a).isSome = false → b.setMode true a on = b :=
    fun a ha b hd => setMode_quiet b (by simpa using hd) (Or.inl (filter_nMke vs a ha))
  rw [foldl_filter_mem (fun w n => w.setMode true n on) (fun n => (Stream.decMode on n).isSome) _
      hidle v,
    List.filter_filter]
  unfold plainOf
  congr 1
  apply List.filter_congr
  intro n _
  cases hd : (Stream.decMode on n).isSome with
  | false => simp
  | true => simp [plain_mke hd]

theorem setModes_split (on : Bool) :
    ∀ (vs : List Nat) (v : Vt),
      vs.foldl (fun w n => w.setMode true n on) v =
        withMke ((vs.filter fun n => !Mke n).foldl (fun w n => w.setMode true n on) v)
          (vs.foldl (mouseStep on) v.modes.mouse) (vs.foldl (keypadStep on) v.modes.appKeypad)
          (vs.foldl (encStep on) v.modes.mouseEncoding)
  | [], _ => rfl
  | n :: vs, v => by
    cases hk : Mke n with
    | true =>
      rw [List.filter_cons_of_neg (by simp [hk])]
      simp only [List.foldl_cons]
      rw [show
          v.setMode true n on =
            withMke v (mouseStep on v.modes.mouse n) (keypadStep on v.modes.appKeypad n)
              (encStep on v.modes.mouseEncoding n)
          from setMode_mke v v.modes.mouse v.modes.appKeypad v.modes.mouseEncoding hk on,
        setModes_split on vs, foldl_withMke on _ _ _ _ (filter_nMke vs)]
      rfl
    | false =>
      obtain ⟨k1, k2, k3⟩ := setMode_keeps v hk on
      obtain ⟨s1, s2, s3⟩ := steps_idle on hk v.modes.mouse v.modes.appKeypad v.modes.mouseEncoding
      rw [List.filter_cons_of_pos (by simp [hk])]
      simp only [List.foldl_cons]
      rw [s1, s2, s3, setModes_split on vs (v.setMode true n on), k1, k2, k3]

theorem pairs_mke (w : Vt) :
    ∀ (m : Nat) (k : Bool) (e : Encoding) (ps : List (Nat × Bool)),
      (∀ p ∈ ps, Mke p.1 = true) →
        ps.foldl (fun x p => x.setMode true p.1 p.2) (withMke w m k e) =
          withMke w (ps.foldl (fun m p => mouseStep p.2 m p.1) m)
            (ps.foldl (fun k p => keypadStep p.2 k p.1) k)
            (ps.foldl (fun e p => encStep p.2 e p.1) e)
  | _, _, _, [], _ => rfl
  | m, k, e, p :: ps, hP => by
    simp only [List.foldl_cons]
    rw [setMode_mke w m k e (hP p List.mem_cons_self) p.2]
    exact pairs_mke w _ _ _ ps fun q hq => hP q (List.mem_cons_of_mem p hq)

theorem foldl_fix {α β : Type} (f : β → α → β) :
    ∀ l : List α, (∀ a ∈ l, ∀ b, f b a = b) → ∀ b, l.foldl f b = b
  | [], _, _ => rfl
  | a :: l, h, b => by
    rw [List.foldl_cons, h a List.mem_cons_self]
    exact foldl_fix f l (fun x hx => h x (List.mem_cons_of_mem a hx)) b

theorem mfold_on :
    ∀ (vs : List Nat) (m : Nat), vs.foldl (mouseStep true) m = ((vs.filter isM).getLast?).getD m
  | [], _ => rfl
  | n :: vs, m => by
    rw [List.foldl_cons, mfold_on vs]
    cases hn : isM n with
    | true =>
      rw [List.filter_cons_of_pos hn, List.getLast?_cons, Option.getD_some]
      simp only [mouseStep, hn, ↓reduceIte]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hn])]
      simp only [mouseStep, hn, Bool.false_eq_true, ↓reduceIte, ite_self]

theorem ms_off (m n : Nat) :
    mouseStep false m n = if (n == 9 || (1000 ≤ n && n ≤ 1003)) = true then 0 else m := by
  by_cases h : n = 9 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have h1 : ¬isM n = true := by
      rw [Bool.not_eq_true]
      simp only [isM, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      omega
    have h2 : ¬(n == 1001) = true := by
      simp only [beq_iff_eq]
      omega
    have h3 : ¬(n == 9 || (1000 ≤ n && n ≤ 1003)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      omega
    unfold mouseStep
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem mfold_off :
    ∀ (vs : List Nat) (m : Nat),
      vs.foldl (mouseStep false) m =
        if (vs.any fun n => n == 9 || (1000 ≤ n && n ≤ 1003)) = true then 0 else m
  | [], _ => rfl
  | n :: vs, m => by
    rw [List.foldl_cons, mfold_off vs, ms_off, List.any_cons]
    by_cases hn : (n == 9 || (1000 ≤ n && n ≤ 1003)) = true
    · rw [ite_eq_left hn, ite_self, hn, Bool.true_or, ite_eq_left (rfl : true = true)]
    · rw [ite_eq_right hn, Bool.eq_false_iff.2 hn, Bool.false_or]

theorem kfold (on : Bool) :
    ∀ (vs : List Nat) (k : Bool),
      vs.foldl (keypadStep on) k = if vs.contains 66 = true then on else k
  | [], _ => rfl
  | n :: vs, k => by
    rw [List.foldl_cons, kfold on vs, List.contains_cons]
    by_cases h : n = 66
    · subst h
      rw [show keypadStep on k 66 = on from rfl, ite_self, beq_self_eq_true, Bool.true_or,
        ite_eq_left (rfl : true = true)]
    · rw [show keypadStep on k n = k from ite_eq_right h, beq_eq_false_iff_ne.2 (Ne.symm h),
        Bool.false_or]

theorem efold_on :
    ∀ (vs : List Nat) (e : Encoding), vs.foldl (encStep true) e = ((encsOf vs).getLast?).getD e
  | [], _ => rfl
  | n :: vs, e => by
    rw [List.foldl_cons, efold_on vs]
    unfold encsOf
    cases ho : Encoding.ofMode n with
    | none =>
      rw [List.filterMap_cons_none ho]
      simp only [encStep, ho]
    | some x =>
      rw [List.filterMap_cons_some ho, List.getLast?_cons, Option.getD_some]
      simp only [encStep, ho, ↓reduceIte]

theorem mouseTo_fold {p : Nat} (hp : isM p = true) (m : Nat) :
    ((Ref.mouseTo p).map pairOf).foldl (fun m q => mouseStep q.2 m q.1) m = p := by
  simp only [isM, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem encTo_fold {e : Encoding} (he : e ≠ .none) (x : Encoding) :
    ((Ref.encodingTo e).map pairOf).foldl (fun x q => encStep q.2 x q.1) x = e := by
  cases e
  · exact absurd rfl he
  all_goals rfl

theorem mouse_value (on : Bool) (vs : List Nat) (m : Nat) :
    ((mouseOf on vs).map pairOf).foldl (fun m q => mouseStep q.2 m q.1) m =
      vs.foldl (mouseStep on) m := by
  cases on
  · rw [mfold_off]
    unfold mouseOf
    rw [ite_eq_right Bool.false_ne_true]
    by_cases hc : (vs.any fun n => n == 9 || (1000 ≤ n && n ≤ 1003)) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc, List.map_nil, List.foldl_nil]
  · rw [mfold_on]
    unfold mouseOf
    rw [ite_eq_left (rfl : true = true)]
    cases hl : (vs.filter isM).getLast? with
    | none => rfl
    | some _ => exact mouseTo_fold (List.mem_filter.1 (List.mem_of_getLast? hl)).2 m

theorem kp_value (on : Bool) (vs : List Nat) (k : Bool) :
    ((keypadOf on vs).map pairOf).foldl (fun k q => keypadStep q.2 k q.1) k =
      vs.foldl (keypadStep on) k := by
  rw [kfold]
  unfold keypadOf
  by_cases hc : vs.contains 66 = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    rfl
  · rw [ite_eq_right hc, ite_eq_right hc, List.map_nil, List.foldl_nil]

theorem enc_value {on : Bool} {vs : List Nat} (h1 : ¬(on = false ∧ encsOf vs ≠ [])) (e : Encoding) :
    ((encOf on vs).map pairOf).foldl (fun x q => encStep q.2 x q.1) e =
      vs.foldl (encStep on) e := by
  cases on
  · have he : encsOf vs = [] := Decidable.byContradiction fun hne => h1 ⟨rfl, hne⟩
    have hn : ∀ n ∈ vs, Encoding.ofMode n = none := List.filterMap_eq_nil_iff.1 he
    rw [foldl_fix (encStep false) vs (fun n hn' y => by simp only [encStep, hn n hn'])]
    unfold encOf
    rw [he]
    rfl
  · rw [efold_on]
    unfold encOf
    cases hl : (encsOf vs).getLast? with
    | none => rfl
    | some _ => exact encTo_fold (enc_ne hl) e

theorem mem_off {s : Ref.Seq} (hs : s ∈ Ref.mouseOff) :
    ∃ n b, s = .set (.mouse n) b ∧ (n = 9 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003) := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hs
  exact ⟨n, false, rfl, by simpa using hn⟩

theorem mem_mouse {on : Bool} {vs : List Nat} {s : Ref.Seq} (hs : s ∈ mouseOf on vs) :
    ∃ n b, s = .set (.mouse n) b ∧ (n = 9 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003) := by
  unfold mouseOf at hs
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    split at hs
    · exact mem_off hs
    · simp at hs
  · simp only [↓reduceIte] at hs
    cases hl : (vs.filter isM).getLast? with
    | none => simp [hl] at hs
    | some p =>
      simp only [hl] at hs
      unfold Ref.mouseTo at hs
      rcases List.mem_append.1 hs with hs | hs
      · exact mem_off hs
      · have hp := (List.mem_filter.1 (List.mem_of_getLast? hl)).2
        simp only [isM, Bool.or_eq_true, beq_iff_eq] at hp
        split at hs
        · exact ⟨p, true, List.mem_singleton.1 hs, by omega⟩
        · simp at hs

theorem mem_kp {on : Bool} {vs : List Nat} {s : Ref.Seq} (hs : s ∈ keypadOf on vs) :
    s = .keypad on := by
  unfold keypadOf at hs
  split at hs
  · exact List.mem_singleton.1 hs
  · simp at hs

theorem mem_enc {on : Bool} {vs : List Nat} {s : Ref.Seq} (hs : s ∈ encOf on vs) :
    ∃ e b, s = .set (.encoding e) b ∧ e ≠ .none := by
  unfold encOf at hs
  cases hl : (encsOf vs).getLast? with
  | none => simp [hl] at hs
  | some x =>
    simp only [hl] at hs
    split at hs
    · unfold Ref.encodingTo at hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
        exact
          ⟨a, false, rfl, fun he => by
            subst he; simp at ha⟩
      · split at hs
        · simp at hs
        · rename_i hne
          exact ⟨x, true, List.mem_singleton.1 hs, hne⟩
    · simp at hs

theorem keypad_feed {w : Vt} (hb : w.atBoundary = true) (b : Bool) :
    w.feed (Ref.Seq.keypad b).bytes = Reads.calm (w.setMode true 66 b) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff w).1 hb
  cases b
  · rw [show (Ref.Seq.keypad false).bytes = [0x1B, 0x3E] from rfl,
      Conform.esc_feed_ground 0x3E hg hu rfl hu]
    rfl
  · rw [show (Ref.Seq.keypad true).bytes = [0x1B, 0x3D] from rfl,
      Conform.esc_feed_ground 0x3D hg hu rfl hu]
    rfl

theorem small_of {on : Bool} {vs : List Nat} {s : Ref.Seq}
    (hs : s ∈ mouseOf on vs ++ keypadOf on vs ++ encOf on vs) :
    Mke (pairOf s).1 = true ∧
      ∀ x : Vt,
        x.atBoundary = true →
          x.feed s.bytes = Reads.calm (x.setMode true (pairOf s).1 (pairOf s).2) := by
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨n, b, rfl, hn⟩ := mem_mouse hs
      refine ⟨?_, fun x hx => Reads.set_feed hx (n := n) (by omega) b⟩
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain rfl := mem_kp hs
      exact ⟨rfl, fun x hx => keypad_feed hx on⟩
  · obtain ⟨e, b, rfl, he⟩ := mem_enc hs
    refine ⟨?_, fun x hx => Reads.set_feed hx (n := e.mode) ?_ b⟩
    · cases e
      · exact absurd rfl he
      all_goals rfl
    · cases e <;> decide

theorem seqs_feed :
    ∀ (ss : List Ref.Seq) (w : Vt),
      w.atBoundary = true →
        ss ≠ [] →
        (∀ s ∈ ss,
          ∀ x : Vt,
            x.atBoundary = true →
              x.feed s.bytes = Reads.calm (x.setMode true (pairOf s).1 (pairOf s).2)) →
        w.feed (ss.flatMap Ref.Seq.bytes) =
          Reads.calm ((ss.map pairOf).foldl (fun x p => x.setMode true p.1 p.2) w)
  | [], _, _, h, _ => absurd rfl h
  | [s], w, hb, _, hall => by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hall s List.mem_cons_self w hb
  | s :: t :: rest, w, hb, _, hall => by
    have hb' : (Reads.calm (w.setMode true (pairOf s).1 (pairOf s).2)).atBoundary = true :=
      (atBoundary_iff _).2
        ⟨rfl, (un_setMode w true (pairOf s).1 (pairOf s).2).trans ((atBoundary_iff w).1 hb).2⟩
    rw [List.flatMap_cons, Vt.feed_append, hall s List.mem_cons_self w hb, List.map_cons,
      List.foldl_cons,
      seqs_feed (t :: rest) _ hb' (List.cons_ne_nil _ _) fun x hx =>
        hall x (List.mem_cons_of_mem s hx)]
    exact
      Reads.calm_of (f := fun v =>
        ((t :: rest).map pairOf).foldl (fun x p => x.setMode true p.1 p.2) v)
        (Reads.Parsed.foldl (fun (p : Nat × Bool) => Reads.parsed_setMode true p.1 p.2) _)
        (Blind.foldl (fun (p : Nat × Bool) => blind_setMode true p.1 p.2) _) _

theorem mouse_fold (on : Bool) (vs : List Nat) (m : Nat) :
    ((mouseOf on vs ++ keypadOf on vs ++ encOf on vs).map pairOf).foldl
        (fun m p => mouseStep p.2 m p.1) m =
      vs.foldl (mouseStep on) m := by
  have hK : ∀ p ∈ (keypadOf on vs).map pairOf, ∀ y, mouseStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain rfl := mem_kp hs
    rfl
  have hE : ∀ p ∈ (encOf on vs).map pairOf, ∀ y, mouseStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, b, rfl, -⟩ := mem_enc hs
    cases e <;> rfl
  rw [List.map_append, List.map_append, List.foldl_append, List.foldl_append, foldl_fix _ _ hE,
    foldl_fix _ _ hK, mouse_value]

theorem kp_fold (on : Bool) (vs : List Nat) (k : Bool) :
    ((mouseOf on vs ++ keypadOf on vs ++ encOf on vs).map pairOf).foldl
        (fun k p => keypadStep p.2 k p.1) k =
      vs.foldl (keypadStep on) k := by
  have hM : ∀ p ∈ (mouseOf on vs).map pairOf, ∀ y, keypadStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨n, b, rfl, hn⟩ := mem_mouse hs
    exact ite_eq_right (show n ≠ 66 by omega)
  have hE : ∀ p ∈ (encOf on vs).map pairOf, ∀ y, keypadStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, b, rfl, -⟩ := mem_enc hs
    cases e <;> rfl
  rw [List.map_append, List.map_append, List.foldl_append, List.foldl_append, foldl_fix _ _ hE,
    foldl_fix _ _ hM, kp_value]

theorem enc_fold {on : Bool} {vs : List Nat} (h1 : ¬(on = false ∧ encsOf vs ≠ [])) (e : Encoding) :
    ((mouseOf on vs ++ keypadOf on vs ++ encOf on vs).map pairOf).foldl
        (fun x p => encStep p.2 x p.1) e =
      vs.foldl (encStep on) e := by
  have hM : ∀ p ∈ (mouseOf on vs).map pairOf, ∀ y, encStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨n, b, rfl, hn⟩ := mem_mouse hs
    show encStep b y n = y
    simp only [encStep, ofMode_none (n := n) (by omega) (by omega) (by omega) (by omega)]
  have hK : ∀ p ∈ (keypadOf on vs).map pairOf, ∀ y, encStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain rfl := mem_kp hs
    rfl
  rw [List.map_append, List.map_append, List.foldl_append, List.foldl_append, foldl_fix _ _ hK,
    foldl_fix _ _ hM, enc_value h1]

theorem tail_feed {on : Bool} {vs : List Nat} (h1 : ¬(on = false ∧ encsOf vs ≠ []))
    (h2 : mouseOf on vs ++ keypadOf on vs ++ encOf on vs ≠ []) {H : Vt} (hH : H.atBoundary = true)
    {m : Nat} {k : Bool} {e : Encoding} (hm : H.modes.mouse = m) (hk : H.modes.appKeypad = k)
    (he : H.modes.mouseEncoding = e) :
    H.feed ((mouseOf on vs ++ keypadOf on vs ++ encOf on vs).flatMap Ref.Seq.bytes) =
      Reads.calm
        (withMke H (vs.foldl (mouseStep on) m) (vs.foldl (keypadStep on) k)
          (vs.foldl (encStep on) e)) := by
  have hP : ∀ p ∈ (mouseOf on vs ++ keypadOf on vs ++ encOf on vs).map pairOf, Mke p.1 = true := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    exact (small_of hs).1
  subst hm hk he
  rw [seqs_feed _ H hH h2 (fun s hs => (small_of hs).2), ← mouse_fold on vs, ← kp_fold on vs, ←
    enc_fold h1]
  exact congrArg Reads.calm (pairs_mke H H.modes.mouse H.modes.appKeypad H.modes.mouseEncoding _ hP)

theorem head_feed {w : Vt} (hb : w.atBoundary = true) (on : Bool) {L : List Nat}
    (hl : L.length ≤ 30) (hv : ∀ n ∈ L, n ≤ 65535) :
    w.feed ([0x1B, 0x5B, 0x3F] ++ Ref.params L ++ [if on then 0x68 else 0x6C]) =
      Reads.calm (L.foldl (fun x n => x.setMode true n on) w) := by
  have hmk : ∀ x ∈ (some (0x3F : UInt8)), 0x3C ≤ x ∧ x ≤ 0x3F := by simp
  have hrd := read_refParams hmk hl hv (is := []) (by simp)
  simp only [List.append_nil] at hrd
  have hsp := Mediation.read_csi hmk hl
  have hp : (Reads.col ((some (0x3F : UInt8)).toList ++ Ref.params L)).priv = 0x3F := by
    rw [Reads.col_priv, hsp.1]
    rfl
  have hi : (Reads.col ((some (0x3F : UInt8)).toList ++ Ref.params L)).ignore = false := by
    rw [Reads.col_ignore, hsp.2.2]
  have e :=
    Reads.feed_csi hb (refParams_bytes hmk L) (f := if on then 0x68 else 0x6C)
      (by cases on <;> decide) (by cases on <;> decide)
  refine e.trans ?_
  show Reads.calm (w.csiDispatch (Reads.col ((some (0x3F : UInt8)).toList ++ Ref.params L)) _) = _
  have hL : (L.map (·, false)).map (·.1) = L := by
    rw [List.map_map]
    exact List.map_id' L
  rw [Reads.d_modes w hp hi on, setModes_map, Reads.col_params, hrd, hL]

theorem orig_feed {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read ps).marker = some 0x3F)
    (hig : (Stream.Csi.read ps).ignored = false) (on : Bool) :
    v.feed ([0x1B, 0x5B] ++ ps ++ [if on then 0x68 else 0x6C]) =
      Reads.calm ((Stream.Csi.read ps).values.foldl (fun w n => w.setMode true n on) v) := by
  have hp : (Reads.col ps).priv = 0x3F := by
    rw [Reads.col_priv, hm]
    rfl
  have hi : (Reads.col ps).ignore = false := by rw [Reads.col_ignore, hig]
  rw [Reads.feed_csi hb hps (by cases on <;> decide) (by cases on <;> decide)]
  show Reads.calm (v.csiDispatch (Reads.col ps) _) = _
  rw [Reads.d_modes v hp hi on, setModes_map, Reads.col_params, ← values_eq]

theorem rw_feed {v : Vt} (hb : v.atBoundary = true) (on : Bool) {vs : List Nat}
    (hlen : vs.length ≤ 30) (hle : ∀ n ∈ vs, n ≤ 65535) (h1 : ¬(on = false ∧ encsOf vs ≠ []))
    (h2 : mouseOf on vs ++ keypadOf on vs ++ encOf on vs ≠ []) :
    v.feed
        (headOf on vs (if on then 0x68 else 0x6C) ++
          (mouseOf on vs ++ keypadOf on vs ++ encOf on vs).flatMap Ref.Seq.bytes) =
      Reads.calm (vs.foldl (fun w n => w.setMode true n on) v) := by
  have hk : ∀ n ∈ plainOf on vs, Mke n = false := fun n hn => plain_mke (List.mem_filter.1 hn).2
  obtain ⟨k1, k2, k3⟩ := keeps_fold on hk v
  rw [setModes_split on vs v, plain_fold on vs v, Vt.feed_append]
  unfold headOf
  by_cases hP : plainOf on vs = []
  · rw [ite_eq_left hP, feed_nil, hP]
    exact tail_feed h1 h2 hb rfl rfl rfl
  · have hL : (plainOf on vs).length ≤ 30 := Nat.le_trans (List.length_filter_le _ _) hlen
    have hV : ∀ n ∈ plainOf on vs, n ≤ 65535 := fun n hn => hle n (List.mem_filter.1 hn).1
    have hX :
      (Reads.calm ((plainOf on vs).foldl (fun w n => w.setMode true n on) v)).atBoundary = true :=
      (atBoundary_iff _).2
        ⟨rfl,
          (un_foldl (fun w n => w.setMode true n on) (fun w n => un_setMode w true n on)
                (plainOf on vs) v).trans
            ((atBoundary_iff v).1 hb).2⟩
    rw [ite_eq_right hP, head_feed hb on hL hV]
    exact tail_feed h1 h2 hX k1 k2 k3

theorem decModes_rw {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read ps).marker = some 0x3F)
    (hig : (Stream.Csi.read ps).ignored = false) {on : Bool} {bytes : List UInt8}
    (h :
      Stream.decModes on (Stream.Csi.read ps).values (if on then 0x68 else 0x6C) =
        .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ ps ++ [if on then 0x68 else 0x6C]) := by
  rw [decModes_split] at h
  rcases ite3_rw h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · rw [decm_rewrites h3]
    exact
      modes_feed (on := on) hb hps (by cases on <;> decide) (by cases on <;> decide)
        (fun s hs => by
          cases on with
          | false => exact Reads.d6C v hs
          | true => exact Reads.d68 v hs)
        (m := some 0x3F) (by simp) hm hig
        (fun s hs hi => Reads.taken_dec hs hi (by cases on <;> decide))
        (fun n => (Stream.decMode on n).isSome)
        (fun n hn w hd => setMode_quiet w (by simpa using hd) (quiet_of h1 h2 hn))
  · subst h3
    have hcap := Mediation.read_capped ps
    have hlen : (Stream.Csi.read ps).values.length ≤ 30 := by
      rw [values_eq, List.length_map]
      exact hcap.1
    have hle : ∀ n ∈ (Stream.Csi.read ps).values, n ≤ 65535 := by
      intro n hn
      rw [values_eq] at hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
      exact hcap.2 p hp
    rw [orig_feed hb hps hm hig on]
    exact rw_feed hb on hlen hle h1 h2

theorem dec_rw {v : Vt} (hb : v.atBoundary = true) {ps : List UInt8} {f : UInt8}
    (hps : ∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read ps).marker = some 0x3F)
    (hig : (Stream.Csi.read ps).ignored = false) {bytes : List UInt8}
    (h : Stream.decVerdict (Stream.Csi.read ps).values f = .rewrites bytes) :
    v.feed bytes = v.feed ([0x1B, 0x5B] ++ ps ++ [f]) := by
  have hp : (Reads.col ps).priv = 0x3F := by
    rw [Reads.col_priv, hm]; rfl
  have hi : (Reads.col ps).ignore = false := by rw [Reads.col_ignore, hig]
  unfold Stream.decVerdict at h
  dsimp only at h
  split at h
  all_goals try (cases h; done)
  all_goals try (split at h <;> cases h; done)
  · exact decModes_rw hb hps hm hig (on := true) h
  · exact decModes_rw hb hps hm hig (on := false) h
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
  have hfits := Mediation.written_len (Mediation.fits_mono (Mediation.sgr_len hcap.2) hcap.1)
  generalize
    decide
      (((Stream.sgrEntries (Stream.Csi.read ps).params).flatMap
            (Stream.SgrEntry.fields true)).length ≤
        30) =
    space at hfits ⊢
  have hvals := Mediation.fields_vals (Mediation.sgr_len hcap.2).2 space
  have hhead := fields_lead (Stream.Csi.read ps).params space
  have hflne :
    (Stream.sgrEntries (Stream.Csi.read ps).params).flatMap (Stream.SgrEntry.fields space) ≠
      [] := by
    intro he
    obtain ⟨e, es', hee⟩ := List.exists_cons_of_ne_nil hes
    obtain ⟨y, ys, hy, -⟩ :=
      entries_lead _ e
        (by
          rw [hee]; exact List.mem_cons_self)
    obtain ⟨zs, hz⟩ := fields_head hy space
    rw [hee, List.flatMap_cons, hz] at he
    cases he
  generalize hfl :
    (Stream.sgrEntries (Stream.Csi.read ps).params).flatMap (Stream.SgrEntry.fields space) =
    flat at hfits hvals hhead hflne ⊢
  have hrd :
    (Stream.Csi.read (Stream.subFields flat)).params = flat.map fun q => (q.1.getD 0, q.2) := by
    have := read_subFields (m := none) (by simp) hfits.1 hvals hhead (is := []) (by simp)
    simpa using this
  have hsp := Mediation.read_fields (m := none) (by simp) (fs := flat) hfits.1 (is := []) (by simp)
  simp only [Option.toList_none, List.nil_append, List.append_nil] at hsp
  refine plain_feed_congr hb (subFields_range flat) hps (by decide) (by decide) ?_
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
  have he1 : (flat.map fun q => (q.1.getD 0, q.2)).isEmpty = false := by
    cases flat with
    | nil => exact absurd rfl hflne
    | cons _ _ => rfl
  have he2 : (Stream.Csi.read ps).params.isEmpty = false := by
    cases hq : (Stream.Csi.read ps).params with
    | nil => exact absurd hq hne
    | cons _ _ => rfl
  simp only [he1, he2, Bool.false_eq_true, ↓reduceIte]
  rw [go_entries (Stream.Csi.read ps).params space, hfl]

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
  have hvl : (Stream.Csi.read a).values.length ≤ 30 := by simpa [Stream.Csi.values] using hcap.1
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

/-- DECSCUSR (`CSI Ps SP q`), from a boundary, leaves the terminal as the sequence of its first
parameter `n`, as a program writes it, `CSI n SP q`, does. -/
theorem decscusr_feed {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ x ∈ body, 0x20 ≤ x ∧ x ≤ 0x3F) (hm : (Stream.Csi.read body).marker = none)
    (hin : (Stream.Csi.read body).inters = [0x20]) (hig : (Stream.Csi.read body).ignored = false)
    (n : Nat) (hk : (Stream.Csi.read body).values.getD 0 0 = n) (hn : n ≤ 65535) :
    v.feed ([0x1B, 0x5B] ++ body ++ [0x71]) =
      v.feed ([0x1B, 0x5B] ++ Ref.dec n ++ [0x20, 0x71]) := by
  have hsp :=
    Mediation.read_spelled (m := none) (qs := [n].map (·, false)) (by simp) (by simp) (is := [0x20])
      (by decide)
  rw [← Mediation.params_subParams] at hsp
  have hpar :=
    read_refParams (m := none) (by simp) (ns := [n]) (by simp) (by simpa using hn) (is := [0x20])
      (by decide)
  have hb' :
    ∀ x ∈ (none : Option UInt8).toList ++ Ref.params [n] ++ [0x20], 0x20 ≤ x ∧ x ≤ 0x3F := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := refParams_bytes (m := none) (by simp) [n] x hx
      exact ⟨UInt8.le_trans (by decide) this.1, this.2⟩
    · rw [List.mem_singleton] at hx
      subst hx
      decide
  refine
    (inter_feed_congr hb hbody hb'
          (by
            rw [hin]; decide)
          (hin.trans hsp.2.1.symm) (hm.trans hsp.1.symm) (hig.trans hsp.2.2.symm) ?_ (by decide)
          (by decide)).trans
      (congrArg v.feed ?_)
  · rw [hk]
    exact (congrArg (fun l : List (Nat × Bool) => (l.map (·.1)).getD 0 0) hpar).symm
  · show
      [0x1B, 0x5B] ++ ([] ++ Ref.dec n ++ [0x20]) ++ [0x71] =
        [0x1B, 0x5B] ++ Ref.dec n ++ [0x20, 0x71]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- DECSCUSR 7, which the terminal reads as its own shape, steady, from a boundary, leaves the
terminal as the shape 0 and then the cursor steady (`?12l`), what the mediator rewrites it to,
do. -/
theorem shape7_feed {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ x ∈ body, 0x20 ≤ x ∧ x ≤ 0x3F) (hm : (Stream.Csi.read body).marker = none)
    (hin : (Stream.Csi.read body).inters = [0x20]) (hig : (Stream.Csi.read body).ignored = false)
    (hk : (Stream.Csi.read body).values.getD 0 0 = 7) :
    v.feed ([0x1B, 0x5B] ++ body ++ [0x71]) =
      v.feed ((Ref.Seq.shape 0).bytes ++ (Ref.Seq.set .blink false).bytes) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have h7 : [0x1B, 0x5B] ++ Ref.dec 7 ++ [0x20, 0x71] = Render.shapeAnsi 7 := by
    simp only [Conform.dec_eq_digits, Render.shapeAnsi, Render.csiB]
  have h0 : (Ref.Seq.shape 0).bytes = Render.shapeAnsi (0 : Fin 7).val := by
    simp only [Ref.Seq.bytes, Conform.dec_eq_digits, Render.shapeAnsi, Render.csiB]
  have hb0 : (v.feed (Render.shapeAnsi (0 : Fin 7).val)).atBoundary = true := by
    rw [Render.shape_feed_eq 0 hg hu]
    exact (atBoundary_iff _).2 ⟨hg, hu⟩
  rw [decscusr_feed hb hbody hm hin hig 7 hk (by decide), h7, Render.shape7_feed_eq hg hu,
    Vt.feed_append, h0,
    show
      (Ref.Seq.set .blink false).bytes =
        [0x1B, 0x5B, 0x3F] ++ Ref.dec 12 ++ [if false then 0x68 else 0x6C]
      from rfl,
    Reads.set_feed hb0 (by decide) false, Render.shape_feed_eq 0 hg hu,
    Reads.calm_ground (by exact hg)]
  rfl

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
    exact dec_rw hb hps hm hig h
  · have hbody : ∀ b ∈ ps ++ is, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb' => by
      rcases List.mem_append.mp hb' with h | h
      · exact ⟨UInt8.le_trans (by decide) (hps b h).1, (hps b h).2⟩
      · exact his b h
    obtain ⟨hm, hi, rfl, ⟨k, hk, -, rfl⟩ | ⟨h7, rfl⟩⟩ := Mediation.interVerdict_rewrites h
    · subst hi
      exact (decscusr_feed (body := ps ++ is) hb hbody hm ‹_› hig k.val hk (by omega)).symm
    · subst hi
      exact (shape7_feed (body := ps ++ is) hb hbody hm ‹_› hig h7).symm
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
  | .osc p st, ok, bytes, h => by
    simp only [Stream.Token.unowned] at h
    split at h
    · exact (Mediation.osc_rewrites h).elim
    · next hs =>
        injection h with h
        subst h
        obtain ⟨k1, k2⟩ := clip_kept hb ok (Mediation.shown_ne hs)
        rw [k2, k1]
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

/-! ## Tokens the model reads, DECSCUSR among them -/

namespace Terminal.Vt.Reads

/-- DECSCUSR (`CSI Ps SP q`) of a shape the model reads, from a boundary, leaves the terminal as
the shape's sequence, as a program writes it, does. -/
theorem shape_feed {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ x ∈ body, 0x20 ≤ x ∧ x ≤ 0x3F) (hm : (Stream.Csi.read body).marker = none)
    (hin : (Stream.Csi.read body).inters = [0x20]) (hig : (Stream.Csi.read body).ignored = false)
    (n : Nat) (hk : (Stream.Csi.read body).values.getD 0 0 = n) (h : n < 7) :
    v.feed ([0x1B, 0x5B] ++ body ++ [0x71]) = v.feed (Ref.Seq.shape ⟨n, h⟩).bytes :=
  Hidden.decscusr_feed hb hbody hm hin hig n hk (by omega)

/-- From ground, calming the terminal changes only the character REP repeats. -/
theorem calm_ground {w : Vt} (hg : w.pstate = .ground) : calm w = { w with last := none } := by
  cases w
  cases hg
  rfl

theorem seq_reads {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) {ps is : List UInt8}
    {f : UInt8} (ok : (Stream.Token.seq ps is f).Ok) {ss : List Ref.Seq}
    (hr : (Stream.Token.seq ps is f).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧
      v.feed (Stream.Token.seq ps is f).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hbody := Mediation.seq_body ok
  obtain ⟨hps, hi1, -, h1, h2⟩ := ok
  have hr' :
    (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
      else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
      .reads ss :=
    hr
  split at hr'
  · cases is with
    | nil =>
      rw [List.append_nil] at hr'
      show (∀ s ∈ ss, s.Ok) ∧ v.feed ([0x1B, 0x5B] ++ ps ++ [] ++ [f]) = _
      rw [List.append_nil]
      exact csi_reads hv hb hps h1 h2 hr'
    | cons b is' =>
      rcases reads_inters hr' with hin | ⟨hm, hin, rfl, hig, hlt, rfl⟩
      · exact absurd hin (read_inters_ne (List.cons_ne_nil b is') hi1)
      · refine ⟨fun s hs => ?_, ?_⟩
        · rw [List.mem_singleton] at hs
          subst hs
          exact True.intro
        · rw [Mediation.seq_bytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact shape_feed hb hbody hm hin hig _ rfl hlt
  · have := Mediation.longVerdict_unwritten (Stream.Csi.read (ps ++ is)) f
    rw [hr'] at this
    cases this

/-- A token the model reads, but whether the terminal owns it, read as it reads it. -/
theorem reads_flat {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) (t : Stream.Token)
    (ok : t.Ok) {ss : List Ref.Seq} (hr : t.unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed t.bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  cases t with
  | text c => exact text_reads v ok hr
  | control b => exact control_reads hb hr
  | csi m ps f => exact csi_tok_reads hv hb ok hr
  | osc p st => exact osc_reads hb ok hr
  | str i d => exact absurd hr (str_never i d)
  | esc f => exact esc_reads hb hr
  | raised t' i => exact absurd hr lowered_ne
  | seq ps is f => exact seq_reads hv hb ok hr
  | escSeq is f => exact escSeq_reads v hr
  | char c => exact char_reads v hr
  | stray b => cases hr

/-! ### XTSAVE, which the terminal reads as the model's save -/

theorem control_ne_saves (b : UInt8) (ss : List Ref.Seq) : Stream.controlVerdict b ≠ .saves ss := by
  intro h
  unfold Stream.controlVerdict at h
  split at h <;> cases h

theorem esc_ne_saves (f : UInt8) (ss : List Ref.Seq) : Stream.escVerdict f ≠ .saves ss := by
  intro h
  unfold Stream.escVerdict at h
  split at h <;> cases h

theorem escSeq_ne_saves (is : List UInt8) (f : UInt8) (ss : List Ref.Seq) :
    Stream.escSeqVerdict is f ≠ .saves ss := by
  intro h
  unfold Stream.escSeqVerdict at h
  split at h <;> cases h

theorem char_ne_saves (c : Char) (ss : List Ref.Seq) : Stream.charVerdict c ≠ .saves ss := by
  intro h
  unfold Stream.charVerdict at h
  repeat' split at h
  all_goals cases h

theorem osc_ne_saves (p : List UInt8) (ss : List Ref.Seq) : Stream.oscVerdict p ≠ .saves ss := by
  intro h
  unfold Stream.oscVerdict Stream.titleVerdict Stream.itermVerdict at h
  repeat' split at h
  all_goals cases h

theorem str_ne_saves (i : UInt8) (d : List UInt8) (ss : List Ref.Seq) :
    Stream.strVerdict i d ≠ .saves ss := by
  intro h
  unfold Stream.strVerdict at h
  repeat' split at h
  all_goals cases h

theorem modes_ne_saves (priv on : Bool) (ns : List Nat) (final : UInt8) (ss : List Ref.Seq) :
    Stream.modesVerdict priv on ns final ≠ .saves ss := by
  unfold Stream.modesVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem sgr_ne_saves (body : List UInt8) (ps : List (Nat × Bool)) (ss : List Ref.Seq) :
    Stream.sgrVerdict body ps ≠ .saves ss := by
  unfold Stream.sgrVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem plain_ne_saves (body : List UInt8) (ps : List (Nat × Bool)) (f : UInt8)
    (ss : List Ref.Seq) : Stream.plainVerdict body ps f ≠ .saves ss := by
  intro h
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals
    first
    | exact absurd h (modes_ne_saves _ _ _ _ _)
    | exact absurd h (sgr_ne_saves _ _ _)
    | ((repeat' split at h) <;> cases h)

theorem inter_ne_saves (vs : List Nat) (m : Option UInt8) (i f : UInt8) (ss : List Ref.Seq) :
    Stream.interVerdict vs m i f ≠ .saves ss := by
  unfold Stream.interVerdict
  (repeat' split) <;> intro h <;> cases h

theorem decModes_ne_saves (on : Bool) (ns : List Nat) (final : UInt8) (ss : List Ref.Seq) :
    Stream.decModes on ns final ≠ .saves ss := by
  intro h
  rw [Hidden.decModes_split] at h
  exact
    modes_ne_saves _ _ _ _ _ (Hidden.ite3_eq h (fun _ e => nomatch e) (fun _ e => nomatch e)).2.2

/-- A control sequence saved is XTSAVE, with the marker `?` and no intermediate byte, which saves
the modes the terminal reads in it. -/
theorem csiVerdict_saves {body : List UInt8} {f : UInt8} {ss : List Ref.Seq}
    (h : Stream.csiVerdict body f = .saves ss) :
    f = 0x73 ∧
      (Stream.Csi.read body).marker = some 0x3F ∧
      (Stream.Csi.read body).inters = [] ∧
      (Stream.Csi.read body).ignored = false ∧ ss = [.save (Stream.Csi.read body).values] := by
  unfold Stream.csiVerdict at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hig'
    split at h
    · exact absurd h (sgr_ne_saves _ _ _)
    · split at h
      · split at h
        · cases h
        · exact absurd h (plain_ne_saves _ _ _ _)
      · split at h
        · cases h
        · unfold Stream.decVerdict at h
          dsimp only at h
          split at h
          all_goals
            first
            | (cases h; done)
            | exact absurd h (decModes_ne_saves _ _ _ _)
            | ( injection h with h
                exact ⟨rfl, ‹_›, ‹_›, by simpa using hig', h.symm⟩)
            | ( repeat' split at h
                all_goals cases h)
      · split at h
        · cases h
        · exact absurd h (inter_ne_saves _ _ _ _ _)
      · split at h <;> cases h

/-- A token XTSAVE is one save. -/
theorem saves_one :
    ∀ (t : Stream.Token) {ss : List Ref.Seq}, t.unowned = .saves ss → ∃ vs, ss = [.save vs]
  | .text _, _, h => by cases h
  | .control b, ss, h => absurd h (control_ne_saves b ss)
  | .csi _ _ _, _, h => ⟨_, (csiVerdict_saves h).2.2.2.2⟩
  | .osc p _, ss, h =>
    absurd (Mediation.osc_unowned_of h fun _ h' => by cases h') (osc_ne_saves p ss)
  | .str i d, ss, h => absurd h (str_ne_saves i d ss)
  | .esc f, ss, h => absurd h (esc_ne_saves f ss)
  | .raised t _, _, h => by
    have h' : t.unowned.lowered t.bytes = _ := h
    unfold Stream.Verdict.lowered at h'
    split at h'
    · cases h'
    · exact saves_one t h'
  | .seq ps is f, ss, h => by
    have h' :
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        .saves ss :=
      h
    split at h'
    · exact ⟨_, (csiVerdict_saves h').2.2.2.2⟩
    · unfold Stream.longVerdict at h'
      split at h'
      · cases h'
      split at h'
      · cases h'
      · exact ⟨_, (csiVerdict_saves h').2.2.2.2⟩
  | .escSeq is f, ss, h => absurd h (escSeq_ne_saves is f ss)
  | .char c, ss, h => absurd h (char_ne_saves c ss)
  | .stray _, _, h => by cases h

theorem saves_fold (v : Vt) (l : List (Nat × Bool)) :
    l.foldl (fun w p => w.saveMode p.1) v =
      ((l.map (·.1)).map (·, false)).foldl (fun w p => w.saveMode p.1) v := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih => exact ih (v.saveMode p.1)

theorem save_ok (body : List UInt8) : ∀ s ∈ [Ref.Seq.save (Stream.Csi.read body).values], s.Ok := by
  intro s hs
  rw [List.mem_singleton] at hs
  subst hs
  obtain ⟨hl, hc⟩ := Mediation.read_capped body
  refine
    ⟨by
      rw [Stream.Csi.values, List.length_map]; exact hl, fun n hn => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  exact hc p hp

/-- XTSAVE, from a boundary, leaves the terminal as the model's save of the modes it reads in it,
as a program writes it, does. -/
theorem save_feed {v : Vt} (hb : v.atBoundary = true) {a : List UInt8}
    (ha : ∀ x ∈ a, 0x30 ≤ x ∧ x ≤ 0x3F) (hm : (Stream.Csi.read a).marker = some 0x3F)
    (hig : (Stream.Csi.read a).ignored = false) :
    v.feed ([0x1B, 0x5B] ++ a ++ [0x73]) =
      v.feed (Ref.Seq.save (Stream.Csi.read a).values).bytes := by
  obtain ⟨hl, hc⟩ := Mediation.read_capped a
  have hl' : (Stream.Csi.read a).values.length ≤ 30 := by
    rw [Stream.Csi.values, List.length_map]
    exact hl
  have hv : ∀ n ∈ (Stream.Csi.read a).values, n ≤ 65535 := fun n hn => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact hc p hp
  have hsp :=
    Mediation.read_spelled (m := some 0x3F) (qs := (Stream.Csi.read a).values.map (·, false))
      (by simp) (by simpa using hl') (is := []) (by simp)
  rw [← Mediation.params_subParams, List.append_nil] at hsp
  have hpar := Hidden.read_refParams (m := some 0x3F) (by simp) hl' hv (is := []) (by simp)
  rw [List.append_nil] at hpar
  have hpa : (col a).priv = 0x3F := by
    rw [col_priv, hm]
    rfl
  have hpb : (col ((some 0x3F).toList ++ Ref.params (Stream.Csi.read a).values)).priv = 0x3F := by
    rw [col_priv, hsp.1]
    rfl
  have hib : (col ((some 0x3F).toList ++ Ref.params (Stream.Csi.read a).values)).ignore = false :=
    hsp.2.2
  show
    v.feed ([0x1B, 0x5B] ++ a ++ [0x73]) =
      v.feed
        ([0x1B, 0x5B] ++ ((some 0x3F).toList ++ Ref.params (Stream.Csi.read a).values) ++ [0x73])
  refine
    Hidden.plain_feed_congr hb ha (Hidden.refParams_bytes (m := some 0x3F) (by simp) _) (by decide)
      (by decide) ?_
  rw [d73q v (taken_dec hpa hig (by decide)) hpa, d73q v (taken_dec hpb hib (by decide)) hpb,
    col_params, col_params, hpar]
  exact saves_fold v _

/-- A token saved, from a boundary: the model's save, as a program writes it, which the terminal
reads the same. -/
theorem saves_flat {v : Vt} (hb : v.atBoundary = true) :
    ∀ (t : Stream.Token),
      t.Ok →
        ∀ {ss : List Ref.Seq},
          t.unowned = .saves ss →
            (∀ s ∈ ss, s.Ok) ∧ v.feed t.bytes = v.feed (ss.flatMap Ref.Seq.bytes)
  | .text _, _, _, h => by cases h
  | .control b, _, ss, h => absurd h (control_ne_saves b ss)
  | .csi m ps f, ok, _, h => by
    obtain ⟨hm, -, -, -, -⟩ := ok
    have hbody := Hidden.refParams_bytes hm ps
    obtain ⟨rfl, hmk, -, hig, rfl⟩ := csiVerdict_saves h
    refine ⟨save_ok _, ?_⟩
    show v.feed ([0x1B, 0x5B] ++ m.toList ++ Ref.params ps ++ [0x73]) = _
    rw [List.append_assoc [0x1B, 0x5B] m.toList (Ref.params ps), List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact save_feed hb hbody hmk hig
  | .osc p _, _, ss, h =>
    absurd (Mediation.osc_unowned_of h fun _ h' => by cases h') (osc_ne_saves p ss)
  | .str i d, _, ss, h => absurd h (str_ne_saves i d ss)
  | .esc f, _, ss, h => absurd h (esc_ne_saves f ss)
  | .raised t i, ok, _, h => by
    change t.unowned.lowered t.bytes = _ at h
    unfold Stream.Verdict.lowered at h
    split at h
    · cases h
    · rw [Mediation.raised_feed v t i ok]
      exact saves_flat hb t ok.1 h
  | .seq ps is f, ok, ss, h => by
    obtain ⟨hps, hi1, his, h1, h2⟩ := ok
    have h' :
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        .saves ss :=
      h
    rw [Mediation.seq_bytes]
    split at h'
    · obtain ⟨rfl, hmk, hin, hig, rfl⟩ := csiVerdict_saves h'
      cases is with
      | nil =>
        rw [List.append_nil] at hmk hig ⊢
        refine ⟨save_ok _, ?_⟩
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact save_feed hb hps hmk hig
      | cons b is' => exact absurd hin (read_inters_ne (List.cons_ne_nil b is') hi1)
    · unfold Stream.longVerdict at h'
      split at h'
      · cases h'
      rename_i hig
      replace hig : (Stream.Csi.read (ps ++ is)).ignored = false := by simpa using hig
      split at h'
      · cases h'
      obtain ⟨rfl, hmk, hin, hig', rfl⟩ := csiVerdict_saves h'
      refine ⟨save_ok _, ?_⟩
      rw [← Hidden.spell_feed hb hps hi1 his h1 h2 hig, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine save_feed hb ?_ hmk hig'
      obtain ⟨-, hi, -⟩ := Mediation.read_spelling (ps ++ is)
      have hk := Mediation.kept_read (ps ++ is)
      have hkm : ∀ x ∈ (Stream.Csi.read (ps ++ is)).marker, 0x3C ≤ x ∧ x ≤ 0x3F := hk.1
      have hin' : (Stream.Csi.read (ps ++ is)).inters = [] := hi.symm.trans hin
      intro x hx
      unfold Stream.Csi.spelling at hx
      rw [hin', List.append_nil] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have := hkm x (by simpa using hx)
        exact ⟨UInt8.le_trans (by decide) this.1, this.2⟩
      · exact Hidden.subParams_range _ x hx
  | .escSeq is f, _, ss, h => absurd h (escSeq_ne_saves is f ss)
  | .char c, _, ss, h => absurd h (char_ne_saves c ss)
  | .stray _, _, _, h => by cases h

/-- A token the model reads, from a boundary: the sequences it reads as, each as a program writes
it, which the terminal reads the same, XTSAVE's as the model's save. -/
theorem reads_feed {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true) (t : Stream.Token)
    (ss : List Ref.Seq) (ok : t.Ok) (hr : t.reads = some ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed t.bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  rcases verdict_of_reads hr with h | h
  · exact reads_flat hv hb t ok (unowned_of h (fun h => nomatch h))
  · exact saves_flat hb t ok (unowned_of h (fun h => nomatch h))

end Terminal.Vt.Reads
