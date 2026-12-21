module

public import Terminal.CoreSpec.Controls
import all Terminal.CoreSpec
import all Terminal.CoreSpec.Controls
import all Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Unfinished
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Controls
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Decode

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What a terminal holds of unfinished output

Output that leaves a sequence or a character unfinished moves the terminal only as what it holds
of it does (`vt_holds`, `Vt.Ref.held`): an escape sequence's ESC and at most two intermediate
bytes, a control sequence's collector, spelled back (`Stream.Csi.Collect.spelling`), an OSC's first
`oscKept` payload bytes, a string's introducer and the ESC that may begin its ST, and a character's
first bytes. Within an escape or control sequence an ESC begins a new one, and after a string's ESC
another leaves it pending (`escape_inside`); DEL changes nothing (`del_inside`); a control but ESC,
CAN and SUB executes as one before the sequence would, and keeps the character REP repeats
(`controls_inside`), so that the terminal, quiesced, is the one the control leaves between
sequences, with REP's character (`controls_between`), and a control sequence that a final byte but
REP's ends leaves the terminal it leaves after the control (`controls_kept`); and a byte that cuts
a character short is read after the U+FFFD the terminal draws for it (`char_cut`). -/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-! ## A collector spelled back -/

/-- What the collector holds that its spelling writes back. -/
def Spelled (c : Stream.Csi.Collect) : Prop :=
  c.cur ≤ 65535 ∧
    (∀ p ∈ c.params.head?, p.2 = false) ∧
    (c.curSub = true → c.params ≠ []) ∧
    (c.haveCur = false → c.cur = 0) ∧
    (c.ignored = true → c.marker ≠ none ∨ c.params ≠ [] ∨ c.haveCur = true ∨ c.inters ≠ [])

/-- The empty collector is spelled back. -/
theorem spelled_init : Spelled {} := by refine ⟨by decide, by simp, by simp, by simp, by simp⟩

/-- A separator leaves the collector with a closed parameter. -/
theorem push_ne (c : Stream.Csi.Collect) (sub : Bool) : (c.push sub).params ≠ [] := by
  unfold Stream.Csi.Collect.push
  split
  · next h =>
      intro e
      have : c.params.length = 0 := by
        show (c.params).length = 0
        have := congrArg List.length e
        simpa using this
      omega
  · simp

/-- A separator keeps what the collector holds spelled back, -/
theorem spelled_push {c : Stream.Csi.Collect} (h : Spelled c) (sub : Bool) :
    Spelled (c.push sub) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hne := push_ne c sub
  unfold Stream.Csi.Collect.push at hne ⊢
  split
  · next hl =>
      rw [ite_eq_left hl] at hne
      refine ⟨Nat.zero_le _, h2, fun _ => hne, fun _ => rfl, fun _ => .inr (.inl hne)⟩
  · next hl =>
      rw [ite_eq_right hl] at hne
      refine ⟨Nat.zero_le _, ?_, fun _ => hne, fun _ => rfl, fun _ => .inr (.inl hne)⟩
      cases hp : c.params with
      | nil =>
        have hs : c.curSub = false := by
          cases hc : c.curSub
          · rfl
          · exact absurd hp (h3 hc)
        intro p hp'
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
        rw [← hp']
        exact hs
      | cons q qs =>
        intro p hp'
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
        exact
          h2 p
            (by
              rw [hp, ← hp']; rfl)

/-- …and so does any byte, -/
theorem spelled_step {c : Stream.Csi.Collect} (h : Spelled c) (b : UInt8) : Spelled (c.step b) := by
  unfold Stream.Csi.Collect.step
  dsimp only
  split
  · obtain ⟨_, h2, h3, _, _⟩ := h
    exact ⟨Nat.min_le_right _ _, h2, h3, (fun e => nomatch e), fun _ => .inr (.inr (.inl rfl))⟩
  split
  · obtain ⟨p1, p2, p3, p4, _⟩ := spelled_push h false
    exact ⟨p1, p2, p3, p4, fun _ => .inr (.inl (push_ne c false))⟩
  split
  · obtain ⟨p1, p2, p3, p4, _⟩ := spelled_push h true
    exact ⟨p1, p2, p3, p4, fun _ => .inr (.inl (push_ne c true))⟩
  split
  · split
    · obtain ⟨h1, h2, h3, h4, _⟩ := h
      exact ⟨h1, h2, h3, h4, fun _ => .inl (by simp)⟩
    · next hf =>
        obtain ⟨h1, h2, h3, h4, _⟩ := h
        refine ⟨h1, h2, h3, h4, fun _ => ?_⟩
        by_cases hm : c.marker = none
        · by_cases hp : c.params = []
          · by_cases hh : c.haveCur = false
            · have hi : c.inters ≠ [] := fun hi => hf ⟨hm, hp, hh, hi⟩
              exact .inr (.inr (.inr hi))
            · exact .inr (.inr (.inl (by simpa using hh)))
          · exact .inr (.inl hp)
        · exact .inl hm
  split
  · obtain ⟨h1, h2, h3, h4, _⟩ := h
    exact ⟨h1, h2, h3, h4, fun _ => .inr (.inr (.inr (by simp)))⟩
  · exact h

/-- …and any run of them. -/
theorem spelled_fold :
    ∀ (bs : Bytes) {c : Stream.Csi.Collect},
      Spelled c → Spelled (bs.foldl Stream.Csi.Collect.step c)
  | [], _, h => h
  | b :: bs, _, h => spelled_fold bs (spelled_step h b)

/-- A separator after the digits of a parameter, from a collector reading none, in a sequence it
acts on, closes it. -/
theorem fold_sep (marker : Option UInt8) (params : List (Nat × Bool)) (n : Nat) (s0 s : Bool)
    (hl : params.length < 30) (hn : n ≤ 65535) :
    (Ref.dec n ++ [if s then (0x3A : UInt8) else 0x3B]).foldl Stream.Csi.Collect.step
        { marker := marker, params := params, curSub := s0 } =
      { marker := marker, params := params ++ [(n, s0)], curSub := s } := by
  rw [List.foldl_append, fold_dec marker params s0 false n, List.foldl_cons, List.foldl_nil]
  have hl' : ¬30 ≤ params.length := by omega
  unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
  dsimp only
  cases s
  · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right hl']
    simp only [Bool.false_or, List.isEmpty_nil, Bool.not_true, Nat.min_eq_left hn]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
      ite_eq_right hl']
    simp only [Bool.false_or, List.isEmpty_nil, Bool.not_true, Nat.min_eq_left hn]

/-- Parameters as linger writes them, and the separator after the last, from a collector that
reads none, in a sequence it acts on, close each, the first as its separator found it. -/
theorem fold_subParams (marker : Option UInt8) (s : Bool) :
    ∀ (rest : List (Nat × Bool)) (acc : List (Nat × Bool)) (n : Nat) (s0 : Bool),
      acc.length + rest.length < 30 →
        n ≤ 65535 →
        (∀ p ∈ rest, p.1 ≤ 65535) →
        (Ref.dec n ++
                (rest.flatMap fun p => [if p.2 then (0x3A : UInt8) else 0x3B] ++ Ref.dec p.1) ++
                [if s then (0x3A : UInt8) else 0x3B]).foldl
            Stream.Csi.Collect.step { marker := marker, params := acc, curSub := s0 } =
          { marker := marker, params := acc ++ (n, s0) :: rest, curSub := s }
  | [], acc, n, s0, hl, hn, _ => by
    rw [List.flatMap_nil, List.append_nil]
    exact fold_sep marker acc n s0 s (by simpa using hl) hn
  | (k, f) :: rest, acc, n, s0, hl, hn, hr => by
    rw [List.flatMap_cons,
      show
        Ref.dec n ++
            ([if (k, f).2 then (0x3A : UInt8) else 0x3B] ++ Ref.dec (k, f).1 ++
              rest.flatMap fun p => [if p.2 then (0x3A : UInt8) else 0x3B] ++ Ref.dec p.1) ++
            [if s then (0x3A : UInt8) else 0x3B] =
          (Ref.dec n ++ [if f then (0x3A : UInt8) else 0x3B]) ++
            (Ref.dec k ++
              (rest.flatMap fun p => [if p.2 then (0x3A : UInt8) else 0x3B] ++ Ref.dec p.1) ++
              [if s then (0x3A : UInt8) else 0x3B])
        by simp,
      List.foldl_append,
      fold_sep marker acc n s0 f
        (by
          simp at hl; omega)
        hn,
      fold_subParams marker s rest (acc ++ [(n, s0)]) k f
        (by
          simp at hl ⊢; omega)
        (hr (k, f) List.mem_cons_self) fun p hp => hr p (List.mem_cons_of_mem _ hp)]
    simp

/-- The collector's spelling, read afresh, holds what the collector holds, but at most two
intermediate bytes. -/
theorem fold_spelling {c : Stream.Csi.Collect} (hk : Kept c) (hc : Capped c) (hs : Spelled c) :
    c.spelling.foldl Stream.Csi.Collect.step {} = { c with inters := c.inters.take 2 } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have hpre :
    (c.marker.toList ++ Stream.subParams c.params ++
            (if c.params = [] then [] else [if c.curSub then (0x3A : UInt8) else 0x3B])).foldl
        Stream.Csi.Collect.step {} =
      { marker := c.marker, params := c.params, curSub := c.curSub } := by
    rw [List.foldl_append, List.foldl_append, fold_marker hk.1]
    cases hp : c.params with
    | nil =>
      have hsub : c.curSub = false := by
        cases e : c.curSub
        · rfl
        · exact absurd hp (h3 e)
      rw [hsub]
      rfl
    | cons p ps =>
      obtain ⟨n, f⟩ := p
      have hf : f = false :=
        h2 (n, f)
          (by
            rw [hp]; rfl)
      have hlen := hc.1
      rw [hp] at hlen
      have hv := hc.2
      rw [hp] at hv
      rw [ite_eq_right (by simp), ← List.foldl_append]
      simp only [Stream.subParams]
      have :=
        fold_subParams c.marker c.curSub ps [] n false
          (by
            simp at hlen ⊢; omega)
          (hv (n, f) List.mem_cons_self) fun q hq => hv q (List.mem_cons_of_mem _ hq)
      rw [show
          ({ marker := c.marker } : Stream.Csi.Collect) =
            { marker := c.marker, params := [], curSub := false }
          from rfl,
        this, hf]
      rfl
  have hcur :
    (if c.haveCur then Ref.dec c.cur else []).foldl Stream.Csi.Collect.step
        { marker := c.marker, params := c.params, curSub := c.curSub } =
      { marker := c.marker, params := c.params, cur := c.cur, curSub := c.curSub,
        haveCur := c.haveCur } := by
    cases e : c.haveCur
    · rw [ite_eq_right (by simp), h4 e]
      rfl
    · rw [ite_eq_left rfl]
      have := fold_dec c.marker c.params c.curSub false c.cur
      rw [Nat.min_eq_left h1] at this
      exact this
  unfold Stream.Csi.Collect.spelling
  rw [List.foldl_append, List.foldl_append, List.foldl_append, hpre, hcur,
    fold_inters (c.inters.take 2) _ (fun x hx => hk.2 x (List.mem_of_mem_take hx))]
  cases hig : c.ignored
  · rw [ite_eq_right (by simp), List.foldl_nil]
    cases c
    simp_all
  · rw [ite_eq_left rfl, List.foldl_cons, List.foldl_nil]
    have hnf :
      ¬(c.marker = none ∧ c.params = [] ∧ c.haveCur = false ∧ [] ++ c.inters.take 2 = []) := by
      rintro ⟨a, b, d, e⟩
      rcases h5 hig with x | x | x | x
      · exact x a
      · exact x b
      · rw [d] at x
        exact absurd x (by decide)
      · simp at e
        exact x e
    unfold Stream.Csi.Collect.step
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide), ite_eq_right hnf]
    cases c
    simp_all

/-- The terminal tells apart no intermediate bytes past the first two. -/
theorem interOf_take (is : List UInt8) : interOf (is.take 2) = interOf is := by
  match is with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- The collector's spelling, read afresh, leaves the terminal holding what the collector does. -/
theorem toVt_spelling {c : Stream.Csi.Collect} (hk : Kept c) (hc : Capped c) (hs : Spelled c) :
    toVt (c.spelling.foldl Stream.Csi.Collect.step {}) = toVt c := by
  rw [fold_spelling hk hc hs]
  unfold toVt
  dsimp only
  rw [interOf_take]

/-- A collector's spelling holds only parameter, private-marker and intermediate bytes. -/
theorem spelling_bytes {c : Stream.Csi.Collect} (hk : Kept c) :
    ∀ b ∈ c.spelling, 0x20 ≤ b ∧ b ≤ 0x3F := by
  intro b hb
  unfold Stream.Csi.Collect.spelling at hb
  simp only [List.mem_append] at hb
  rcases hb with ((((hm | hp) | hs) | hd) | hi) | hq
  · obtain ⟨m1, m2⟩ := hk.1 b (by simpa using hm)
    exact ⟨UInt8.le_trans (by decide) m1, m2⟩
  · rcases subParams_bytes _ b hp with ⟨d1, d2⟩ | rfl | rfl
    · exact ⟨UInt8.le_trans (by decide) d1, UInt8.le_trans d2 (by decide)⟩
    · decide
    · decide
  · split at hs
    · simp at hs
    · simp only [List.mem_singleton] at hs
      subst hs
      split <;> decide
  · split at hd
    · obtain ⟨d1, d2⟩ := dec_digit _ b hd
      exact ⟨UInt8.le_trans (by decide) d1, UInt8.le_trans d2 (by decide)⟩
    · simp at hd
  · obtain ⟨i1, i2⟩ := hk.2 b (List.mem_of_mem_take hi)
    exact ⟨i1, UInt8.le_trans i2 (by decide)⟩
  · split at hq
    · simp only [List.mem_singleton] at hq
      subst hq
      decide
    · simp at hq

end Terminal.Mediation

namespace Terminal.Vt.Held

section Sequences

open Terminal.Render Terminal.Vt.Controls

/-! ## Sequences -/

/-- A control but SUB leaves REP's character as it is. -/
theorem ctl_last (w : Vt) {c : UInt8} (hc : c ≠ 0x1A) : (w.ctl c).last = w.last := by
  unfold Vt.ctl
  split
  · rfl
  · rfl
  · rfl
  all_goals
    first
    | rfl
    | (exfalso; contradiction)
    | ( unfold Vt.lineFeed Vt.scrollUp Vt.scrollUpIn Vt.clearPending
        dsimp only
        split <;> (try split) <;> (try split) <;> rfl)

/-- Within a control sequence, a control but ESC, CAN and SUB executes, and the sequence stays
open. -/
theorem csi_ctl_step (w : Vt) (hu : w.u8need = 0) (s : CsiState) {c : UInt8}
    (hc : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) :
    Vt.step { w with pstate := .csi s } c = { w.ctl c with pstate := .csi s } := by
  have hn : c.toNat < 0x20 ∧ c.toNat ≠ 0x1B ∧ c.toNat ≠ 0x18 ∧ c.toNat ≠ 0x1A :=
    ⟨UInt8.lt_iff_toNat_lt.mp hc.1, fun e => hc.2.1 (eq_of_toNat _ e), fun e =>
      hc.2.2.1 (eq_of_toNat _ e), fun e => hc.2.2.2 (eq_of_toNat _ e)⟩
  have hf : fold c = c := fold_low (by omega)
  rw [step_of_csi_quiet (v := { w with pstate := .csi s }) c rfl hu]
  unfold Vt.stepCsi
  dsimp only
  rw [hf]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le, Bool.or_eq_true,
    UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ctl_ps w _ hc.2.2.2]
  exact settle_of_ps _ (by simp)

/-- An unfinished escape or control sequence moves only the parser, the same way from any
terminal between sequences. -/
theorem open_sequence_uniform {pre : List UInt8} (h : OpenSequence pre) :
    ∃ P,
      (P = .esc ∨ (∃ i, P = .escInter i) ∨ ∃ s, P = .csi s) ∧
        ∀ w : Vt, w.pstate = .ground → w.u8need = 0 → w.feed pre = { w with pstate := P } := by
  rcases h with ⟨inter, rfl, hi⟩ | ⟨body, rfl, hbody⟩
  · obtain ⟨P, hP, hrun⟩ := esc_inters_uniform inter hi
    refine ⟨P, ?_, fun w hw hu => by rw [feed_cons, esc_step_eq hw hu, hrun w hu]⟩
    rcases hP with ⟨-, rfl⟩ | ⟨-, i, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨i, rfl⟩)
  · refine ⟨.csi (body.foldl Mediation.vtCollect {}), .inr (.inr ⟨_, rfl⟩), fun w hw hu => ?_⟩
    rw [feed_cons, feed_cons, csi_open_feed hw hu,
      Mediation.feed_collect body { w with pstate := .csi {} } {} rfl hu hbody]

/-- ESC within a sequence: it begins a new one. -/
theorem esc_after (w : Vt) (hu : w.u8need = 0) {P : PState}
    (hP : P = .esc ∨ (∃ i, P = .escInter i) ∨ ∃ s, P = .csi s) :
    Vt.step { w with pstate := P } 0x1B = { w with pstate := .esc } := by
  rcases hP with rfl | ⟨i, rfl⟩ | ⟨s, rfl⟩
  · exact esc_esc_step w hu
  · rw [step_of_escInter_quiet (v := { w with pstate := .escInter i }) 0x1B rfl hu]
    have h : Vt.stepEscInter { w with pstate := .escInter i } i 0x1B = { w with pstate := .esc } :=
      rfl
    rw [h]
    exact settle_of_ps _ (by simp)
  · rw [step_of_csi_quiet (v := { w with pstate := .csi s }) 0x1B rfl hu]
    have h : Vt.stepCsi { w with pstate := .csi s } s 0x1B = { w with pstate := .esc } := rfl
    rw [h]
    exact settle_of_ps _ (by simp)

/-- ESC after a string's ESC leaves it pending. -/
theorem esc_esc_string (w : Vt) (hu : w.u8need = 0) {q : PState}
    (hq : (∃ acc, q = .osc acc true) ∨ ∃ sos, q = .str sos true) :
    Vt.step { w with pstate := q } 0x1B = { w with pstate := q } := by
  rcases hq with ⟨acc, rfl⟩ | ⟨sos, rfl⟩
  · rw [step_of_osc_quiet (v := { w with pstate := .osc acc true }) 0x1B rfl hu]
    have h :
      Vt.stepOsc { w with pstate := .osc acc true } acc true 0x1B =
        { w with pstate := .osc acc true } :=
      rfl
    rw [h]
    exact settle_of_ps _ (by simp)
  · rw [step_of_str (v := { w with pstate := .str sos true }) 0x1B rfl,
      abortUtf8_of_uz (v := { w with pstate := .str sos true }) _ hu]
    have h :
      Vt.stepStr { w with pstate := .str sos true } sos true 0x1B =
        { w with pstate := .str sos true } :=
      rfl
    rw [h, prints_of_ps _ (by simp)]
    exact settle_of_ps _ (by simp)

/-- DEL within a sequence the terminal folds in, or after a string's ESC, changes nothing. -/
theorem del_after (w : Vt) (hu : w.u8need = 0) {P : PState}
    (hP :
      P = .esc ∨
        (∃ i, P = .escInter i) ∨
        (∃ s, P = .csi s) ∨ (∃ acc, P = .osc acc true) ∨ ∃ sos, P = .str sos true) :
    Vt.step { w with pstate := P } 0x7F = { w with pstate := P } := by
  rcases hP with rfl | ⟨i, rfl⟩ | ⟨s, rfl⟩ | ⟨acc, rfl⟩ | ⟨sos, rfl⟩
  · rw [step_of_esc_quiet (v := { w with pstate := .esc }) 0x7F rfl hu]
    have h : Vt.stepEsc { w with pstate := .esc } 0x7F = { w with pstate := .esc } := rfl
    rw [h]
    exact settle_of_ps _ (by simp)
  · rw [step_of_escInter_quiet (v := { w with pstate := .escInter i }) 0x7F rfl hu]
    have h :
      Vt.stepEscInter { w with pstate := .escInter i } i 0x7F = { w with pstate := .escInter i } :=
      rfl
    rw [h]
    exact settle_of_ps _ (by simp)
  · rw [step_of_csi_quiet (v := { w with pstate := .csi s }) 0x7F rfl hu]
    have h : Vt.stepCsi { w with pstate := .csi s } s 0x7F = { w with pstate := .csi s } := rfl
    rw [h]
    exact settle_of_ps _ (by simp)
  · rw [step_of_osc_quiet (v := { w with pstate := .osc acc true }) 0x7F rfl hu]
    have h :
      Vt.stepOsc { w with pstate := .osc acc true } acc true 0x7F =
        { w with pstate := .osc acc true } :=
      rfl
    rw [h]
    exact settle_of_ps _ (by simp)
  · rw [step_of_str (v := { w with pstate := .str sos true }) 0x7F rfl,
      abortUtf8_of_uz (v := { w with pstate := .str sos true }) _ hu]
    have h :
      Vt.stepStr { w with pstate := .str sos true } sos true 0x7F =
        { w with pstate := .str sos true } :=
      rfl
    rw [h, prints_of_ps _ (by simp)]
    exact settle_of_ps _ (by simp)

/-- **Within an escape or control sequence an ESC begins a new one, and after an OSC's or a
string's ESC another ESC leaves it pending.** -/
theorem escape_inside (v : Vt) (pre : List UInt8) (between : v.atBoundary = true) :
    (OpenSequence pre → v.feed (pre ++ [0x1B]) = v.feed [0x1B]) ∧
      (OpenString pre → v.feed (pre ++ [0x1B, 0x1B]) = v.feed (pre ++ [0x1B])) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨P, hP, he⟩ := open_sequence_uniform hs
    rw [Vt.feed_append, he v hg hu, feed1, esc_after v hu hP, feed1, esc_step_eq hg hu]
  · obtain ⟨q, hq, he⟩ := open_string_esc hs
    have hq' : (∃ acc, q = .osc acc true) ∨ ∃ sos, q = .str sos true := by
      rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩
      · exact .inl ⟨acc, rfl⟩
      · exact .inr ⟨sos, rfl⟩
    rw [show pre ++ [0x1B, 0x1B] = (pre ++ [0x1B]) ++ [0x1B] by simp, Vt.feed_append, he v hg hu,
      feed1, esc_esc_string v hu hq']

/-- **Within an escape or control sequence, and after an OSC's or a string's ESC, DEL changes
nothing.** -/
theorem del_inside (v : Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (opening : Ref.Opening pre) : v.feed (pre ++ [0x7F]) = v.feed pre := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have hP :
    ∃ P,
      (P = .esc ∨
          (∃ i, P = .escInter i) ∨
          (∃ s, P = .csi s) ∨ (∃ acc, P = .osc acc true) ∨ ∃ sos, P = .str sos true) ∧
        v.feed pre = { v with pstate := P } := by
    rcases opening with ⟨inter, rfl, hi⟩ | ⟨body, rfl, hbody⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨P, hP, he⟩ := open_sequence_uniform (.inl ⟨inter, rfl, hi⟩)
      refine ⟨P, ?_, he v hg hu⟩
      rcases hP with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · obtain ⟨P, hP, he⟩ := open_sequence_uniform (.inr ⟨body, rfl, hbody⟩)
      refine ⟨P, ?_, he v hg hu⟩
      rcases hP with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · obtain ⟨q, hq, he⟩ := open_string_esc hs
      refine ⟨q, ?_, he v hg hu⟩
      rcases hq with ⟨acc, rfl, -⟩ | ⟨sos, rfl⟩
      · exact .inr (.inr (.inr (.inl ⟨acc, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨sos, rfl⟩)))
  obtain ⟨P, hP, he⟩ := hP
  rw [Vt.feed_append, he, feed1, del_after v hu hP]

/-- **Within an escape or control sequence, and after an OSC's or a string's ESC, a control but
ESC, CAN and SUB executes as it would before the sequence, which stays open, and so does BEL within
a DCS, PM or APC string; each keeps the character REP repeats.** -/
theorem controls_inside (v : Vt) (pre : List UInt8) (c : UInt8) (between : v.atBoundary = true) :
    (OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (v.feed (pre ++ [c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [c]) = v.feed (c :: pre))) ∧
      (OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (OpenOsc pre → c ≠ 0x07) →
        (v.feed (pre ++ [0x1B, c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x1B, c]) = v.feed (c :: pre ++ [0x1B]))) ∧
      (OpenCommand pre →
        (v.feed (pre ++ [0x07])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x07]) = v.feed (0x07 :: pre))) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  refine ⟨fun hs hc h18 h1a h1b => ?_, fun hs hc h18 h1a h1b h7 => ?_, fun hs => ?_⟩
  · obtain ⟨P, hP, he⟩ := open_sequence_uniform hs
    have hX : Vt.step { v with pstate := P } c = { v.ctl c with pstate := P } := by
      rcases hP with rfl | ⟨i, rfl⟩ | ⟨s, rfl⟩
      · exact seq_ctl_step v hu (.inl rfl) ⟨hc, h1b, h18, h1a⟩
      · exact seq_ctl_step v hu (.inr ⟨i, rfl⟩) ⟨hc, h1b, h18, h1a⟩
      · exact csi_ctl_step v hu s ⟨hc, h1b, h18, h1a⟩
    have hl : v.feed (pre ++ [c]) = { v.ctl c with pstate := P } := by
      rw [Vt.feed_append, he v hg hu, feed1, hX]
    refine
      ⟨by
        rw [hl]; exact ctl_last v h1a, fun hn => ?_⟩
    have hV1 : v.step c = { v.ctl c with last := none } := ground_ctl_step hg hu (.inl ⟨hc, h1b⟩)
    have hu1 : (v.ctl c).u8need = 0 := by
      rw [un_ctl]; exact hu
    have hg1 : (v.ctl c).pstate = .ground := by
      rw [ps_ctl]; exact hg
    have hkeep : ({ v.ctl c with last := none } : Vt) = v.ctl c := by
      have h := ctl_last v h1a
      rw [show v.last = none from hn] at h
      rw [← h]
    rw [hl, feed_cons, hV1, hkeep, he (v.ctl c) hg1 hu1]
  · obtain ⟨q, hq, he⟩ := open_string_esc hs
    have hq' : (∃ acc, q = .osc acc true ∧ c ≠ 0x07) ∨ ∃ sos, q = .str sos true := by
      rcases hq with ⟨acc, rfl, ho⟩ | ⟨sos, rfl⟩
      · exact .inl ⟨acc, rfl, h7 ho⟩
      · exact .inr ⟨sos, rfl⟩
    have hX : Vt.step { v with pstate := q } c = { v.ctl c with pstate := q } :=
      string_esc_ctl v hu hq' (.inl hc) h18 h1a
    have hl : v.feed (pre ++ [0x1B, c]) = { v.ctl c with pstate := q } := by
      rw [show pre ++ [0x1B, c] = (pre ++ [0x1B]) ++ [c] by simp, Vt.feed_append, he v hg hu, feed1,
        hX]
    refine
      ⟨by
        rw [hl]; exact ctl_last v h1a, fun hn => ?_⟩
    have hV1 : v.step c = { v.ctl c with last := none } := ground_ctl_step hg hu (.inl ⟨hc, h1b⟩)
    have hu1 : (v.ctl c).u8need = 0 := by
      rw [un_ctl]; exact hu
    have hg1 : (v.ctl c).pstate = .ground := by
      rw [ps_ctl]; exact hg
    have hkeep : ({ v.ctl c with last := none } : Vt) = v.ctl c := by
      have h := ctl_last v h1a
      rw [show v.last = none from hn] at h
      rw [← h]
    rw [hl, show c :: pre ++ [0x1B] = c :: (pre ++ [0x1B]) by simp, feed_cons, hV1, hkeep,
      he (v.ctl c) hg1 hu1]
  · obtain ⟨intro, data, rfl, hintro, hd⟩ := hs
    have hsos : (intro == 0x58) = false := by rcases hintro with rfl | rfl | rfl <;> rfl
    have hintro' : intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F := by
      rcases hintro with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have hopen :
      ∀ w : Vt,
        w.pstate = .ground →
          w.u8need = 0 →
          w.feed (0x1B :: intro :: data) = { w with pstate := .str false false } := by
      intro w hw hwu
      rw [open_str_uniform hintro'
          (fun b hb => ⟨(hd b hb).2.1, (hd b hb).2.2.1, (hd b hb).2.2.2, .inr (hd b hb).1⟩) w hw
          hwu,
        hsos]
    have hl :
      v.feed ((0x1B :: intro :: data) ++ [0x07]) =
        { v.ctl 0x07 with pstate := .str false false } := by
      rw [Vt.feed_append, hopen v hg hu, feed1, str_bel_step v hu]
    refine
      ⟨by
        rw [hl]; exact ctl_last v (by decide), fun hn => ?_⟩
    have hV1 : v.step 0x07 = { v.ctl 0x07 with last := none } :=
      ground_ctl_step hg hu (.inl ⟨by decide, by decide⟩)
    have hu1 : (v.ctl 0x07).u8need = 0 := by
      rw [un_ctl]; exact hu
    have hg1 : (v.ctl 0x07).pstate = .ground := by
      rw [ps_ctl]; exact hg
    have hkeep : ({ v.ctl 0x07 with last := none } : Vt) = v.ctl 0x07 := by
      have h := ctl_last v (c := 0x07) (by decide)
      rw [show v.last = none from hn] at h
      rw [← h]
    rw [hl, feed_cons, hV1, hkeep, hopen (v.ctl 0x07) hg1 hu1]

/-- **Within a control sequence that a final byte but REP's ends, a control but ESC, CAN and SUB
leaves the terminal it leaves before the sequence**, whatever character REP repeats: the final
dispatches the same sequence either way, and leaves REP no character. -/
theorem csi_controls_kept (v : Vt) (body : List UInt8) (c f : UInt8) (between : v.atBoundary = true)
    (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) (control : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A)
    (final : 0x40 ≤ f ∧ f ≤ 0x7E) (notRep : f ≠ 0x62) :
    v.feed (0x1B :: 0x5B :: body ++ [c, f]) = v.feed (c :: 0x1B :: 0x5B :: body ++ [f]) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have hu1 : (v.ctl c).u8need = 0 := by
    rw [un_ctl]; exact hu
  have hg1 : (v.ctl c).pstate = .ground := by
    rw [ps_ctl]; exact hg
  obtain ⟨s, hopen⟩ :
    ∃ s : CsiState,
      ∀ w : Vt,
        w.pstate = .ground →
          w.u8need = 0 → w.feed (0x1B :: 0x5B :: body) = { w with pstate := .csi s } :=
    ⟨body.foldl Mediation.vtCollect {}, fun w hw hwu => by
      rw [feed_cons, feed_cons, csi_open_feed hw hwu,
        Mediation.feed_collect body { w with pstate := .csi {} } {} rfl hwu hbody]⟩
  have hX : Vt.step { v with pstate := .csi s } c = { v.ctl c with pstate := .csi s } :=
    csi_ctl_step v hu s control
  have hV1 : v.step c = { v.ctl c with last := none } :=
    ground_ctl_step hg hu (.inl ⟨control.1, control.2.1⟩)
  have hl :
    v.feed (0x1B :: 0x5B :: body ++ [c, f]) = Vt.step { v.ctl c with pstate := .csi s } f := by
    rw [show 0x1B :: 0x5B :: body ++ [c, f] = (0x1B :: 0x5B :: body) ++ [c] ++ [f] by simp,
      Vt.feed_append, Vt.feed_append, hopen v hg hu, feed1 { v with pstate := .csi s } c, hX, feed1]
  have hr :
    v.feed (c :: 0x1B :: 0x5B :: body ++ [f]) =
      Vt.step { { v.ctl c with last := none } with pstate := .csi s } f := by
    rw [show c :: 0x1B :: 0x5B :: body ++ [f] = c :: ((0x1B :: 0x5B :: body) ++ [f]) by simp,
      feed_cons, hV1, Vt.feed_append, hopen { v.ctl c with last := none } hg1 hu1, feed1]
  have hf : fold f = f := fold_of_le_7e final.2
  have hri : RepInert { v.ctl c with pstate := .csi s } f := fun _ _ e =>
    absurd (hf.symm.trans e) notRep
  rw [hl, hr]
  exact
    forgets_off (v := { v.ctl c with pstate := .csi s }) hri (by simp) (fun _ e => by simp at e) hu1
      (csi_final_step (v := { v.ctl c with pstate := .csi s }) f rfl final.1 final.2)

/-- Quiesced, a terminal that a control left between sequences and that is then in any parser
state is the terminal the control left. -/
theorem quiesce_ctl (v : Vt) (hg : v.pstate = .ground) (hu : v.u8need = 0) (ha : v.u8acc = 0)
    (c : UInt8) (P : PState) : Vt.quiesce { v.ctl c with pstate := P } = v.ctl c := by
  have e1 : (v.ctl c).pstate = .ground := (ps_ctl v c).trans hg
  have e2 : (v.ctl c).u8need = 0 := (un_ctl v c).trans hu
  have e3 : (v.ctl c).u8acc = 0 := (ua_ctl v c).trans ha
  generalize v.ctl c = w at e1 e2 e3 ⊢
  cases w
  simp_all [Vt.quiesce]

/-- **A control that `controls_inside` executes inside a sequence leaves, once quiesced, the
terminal the control leaves between sequences, but with REP's character**: DEL then leaves the
terminal the control alone leaves, and the open part of the sequence fed again leaves the terminal
the control did, at any character REP repeats. -/
theorem controls_between (v : Vt) (pre : List UInt8) (c : UInt8) (hv : LiveReachableVt v)
    (between : v.atBoundary = true) :
    (OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (v.feed (pre ++ [c])).quiesce.feed [0x7F] = v.feed [c] ∧
          (v.feed (pre ++ [c])).quiesce.feed pre = v.feed (pre ++ [c])) ∧
      (OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (OpenOsc pre → c ≠ 0x07) →
        (v.feed (pre ++ [0x1B, c])).quiesce.feed [0x7F] = v.feed [c] ∧
          (v.feed (pre ++ [0x1B, c])).quiesce.feed (pre ++ [0x1B]) = v.feed (pre ++ [0x1B, c])) ∧
      (OpenCommand pre →
        (v.feed (pre ++ [0x07])).quiesce.feed [0x7F] = v.feed [0x07] ∧
          (v.feed (pre ++ [0x07])).quiesce.feed pre = v.feed (pre ++ [0x07])) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have ha : v.u8acc = 0 := u8Ok_of_liveReachable hv hu
  have hu1 : ∀ c, (v.ctl c).u8need = 0 := fun c => by
    rw [un_ctl]; exact hu
  have hg1 : ∀ c, (v.ctl c).pstate = .ground := fun c => by
    rw [ps_ctl]; exact hg
  have hdel : ∀ c, (v.ctl c).feed [0x7F] = { v.ctl c with last := none } := fun c =>
    Conform.del_feed (hg1 c) (hu1 c)
  refine ⟨fun hs hc h18 h1a h1b => ?_, fun hs hc h18 h1a h1b h7 => ?_, fun hs => ?_⟩
  · obtain ⟨P, hP, he⟩ := open_sequence_uniform hs
    have hX : Vt.step { v with pstate := P } c = { v.ctl c with pstate := P } := by
      rcases hP with rfl | ⟨i, rfl⟩ | ⟨s, rfl⟩
      · exact seq_ctl_step v hu (.inl rfl) ⟨hc, h1b, h18, h1a⟩
      · exact seq_ctl_step v hu (.inr ⟨i, rfl⟩) ⟨hc, h1b, h18, h1a⟩
      · exact csi_ctl_step v hu s ⟨hc, h1b, h18, h1a⟩
    have hV1 : v.feed [c] = { v.ctl c with last := none } := by
      rw [feed1]
      exact ground_ctl_step hg hu (.inl ⟨hc, h1b⟩)
    have hl : v.feed (pre ++ [c]) = { v.ctl c with pstate := P } := by
      rw [Vt.feed_append, he v hg hu, feed1, hX]
    rw [hl, quiesce_ctl v hg hu ha c P, hdel c, hV1, he (v.ctl c) (hg1 c) (hu1 c)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨q, hq, he⟩ := open_string_esc hs
    have hq' : (∃ acc, q = .osc acc true ∧ c ≠ 0x07) ∨ ∃ sos, q = .str sos true := by
      rcases hq with ⟨acc, rfl, ho⟩ | ⟨sos, rfl⟩
      · exact .inl ⟨acc, rfl, h7 ho⟩
      · exact .inr ⟨sos, rfl⟩
    have hX : Vt.step { v with pstate := q } c = { v.ctl c with pstate := q } :=
      string_esc_ctl v hu hq' (.inl hc) h18 h1a
    have hV1 : v.feed [c] = { v.ctl c with last := none } := by
      rw [feed1]
      exact ground_ctl_step hg hu (.inl ⟨hc, h1b⟩)
    have hl : v.feed (pre ++ [0x1B, c]) = { v.ctl c with pstate := q } := by
      rw [show pre ++ [0x1B, c] = (pre ++ [0x1B]) ++ [c] by simp, Vt.feed_append, he v hg hu, feed1,
        hX]
    rw [hl, quiesce_ctl v hg hu ha c q, hdel c, hV1, he (v.ctl c) (hg1 c) (hu1 c)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨intro, data, rfl, hintro, hd⟩ := hs
    have hsos : (intro == 0x58) = false := by rcases hintro with rfl | rfl | rfl <;> rfl
    have hintro' : intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F := by
      rcases hintro with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have hopen :
      ∀ w : Vt,
        w.pstate = .ground →
          w.u8need = 0 →
          w.feed (0x1B :: intro :: data) = { w with pstate := .str false false } := by
      intro w hw hwu
      rw [open_str_uniform hintro'
          (fun b hb => ⟨(hd b hb).2.1, (hd b hb).2.2.1, (hd b hb).2.2.2, .inr (hd b hb).1⟩) w hw
          hwu,
        hsos]
    have hV1 : v.feed [0x07] = { v.ctl 0x07 with last := none } := by
      rw [feed1]
      exact ground_ctl_step hg hu (.inl ⟨by decide, by decide⟩)
    have hl :
      v.feed ((0x1B :: intro :: data) ++ [0x07]) =
        { v.ctl 0x07 with pstate := .str false false } := by
      rw [Vt.feed_append, hopen v hg hu, feed1, str_bel_step v hu]
    rw [hl, quiesce_ctl v hg hu ha 0x07 (.str false false), hdel 0x07, hV1,
      hopen (v.ctl 0x07) (hg1 0x07) (hu1 0x07)]
    exact ⟨rfl, rfl⟩

/-! ## What a terminal holds -/

/-- The OSC accumulator after a payload byte: kept, up to `oscKept` bytes. -/
def oscPush (acc : Array UInt8) (b : UInt8) : Array UInt8 :=
  if acc.size ≥ 2048 then acc else acc.push b

/-- An OSC's payload without BEL, ESC, CAN or SUB accumulates, up to the cap. -/
theorem osc_run (w : Vt) (hu : w.u8need = 0) :
    ∀ (bs : List UInt8) (acc : Array UInt8),
      (∀ b ∈ bs, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        Vt.feed { w with pstate := .osc acc false } bs =
          { w with pstate := .osc (bs.foldl oscPush acc) false }
  | [], _, _ => rfl
  | b :: bs, acc, h => by
    obtain ⟨h7, h1b, h18, h1a⟩ := h b List.mem_cons_self
    rw [feed_cons, osc_payload_step w hu acc h1b h7 h18 h1a]
    exact osc_run w hu bs _ fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- A full accumulator keeps no more, -/
theorem oscPush_full :
    ∀ (bs : List UInt8) (acc : Array UInt8), 2048 ≤ acc.size → bs.foldl oscPush acc = acc
  | [], _, _ => rfl
  | b :: bs, acc, h => by
    rw [List.foldl_cons, show oscPush acc b = acc from ite_eq_left h]
    exact oscPush_full bs acc h

/-- …so it keeps only the first bytes that fit. -/
theorem oscPush_take :
    ∀ (bs : List UInt8) (acc : Array UInt8),
      acc.size ≤ 2048 → bs.foldl oscPush acc = (bs.take (2048 - acc.size)).foldl oscPush acc
  | [], _, _ => by simp
  | b :: bs, acc, h => by
    by_cases hf : 2048 ≤ acc.size
    · rw [List.foldl_cons, show oscPush acc b = acc from ite_eq_left hf, oscPush_full bs acc hf,
        show 2048 - acc.size = 0 by omega, List.take_zero, List.foldl_nil]
    · rw [List.foldl_cons, show oscPush acc b = acc.push b from ite_eq_right hf,
        show 2048 - acc.size = (2048 - (acc.push b).size) + 1 by
          simp; omega,
        List.take_succ_cons, List.foldl_cons, show oscPush acc b = acc.push b from ite_eq_right hf]
      exact
        oscPush_take bs (acc.push b)
          (by
            simp; omega)

/-- Past an escape sequence's second intermediate byte, intermediate bytes change nothing. -/
theorem inter_zero_run (w : Vt) (hu : w.u8need = 0) :
    ∀ bs : List UInt8,
      (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x2F) →
        Vt.feed { w with pstate := .escInter 0 } bs = { w with pstate := .escInter 0 }
  | [], _ => rfl
  | b :: bs, h => by
    rw [feed_cons, inter_inter_step w hu 0 (h b List.mem_cons_self)]
    exact inter_zero_run w hu bs fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Output that does not begin with ESC is held as it came. -/
theorem held_other {bytes : List UInt8} (h : bytes.head? ≠ some 0x1B) : Ref.held bytes = bytes := by
  unfold Ref.held
  split
  · simp at h
  · rfl

/-- A character's first bytes do not begin with ESC. -/
theorem utf8_take_head (c : Char) (n : Nat) (h0 : 0 < n)
    (hn : n < (String.utf8EncodeChar c).length) :
    ((String.utf8EncodeChar c).take n).head? ≠ some 0x1B := by
  intro he
  have hle := char_le c
  have hm : min c.toNat 0x10FFFF = c.toNat := by omega
  have hlead : ∀ m, 0xC0 ≤ m → m < 256 → UInt8.ofNat m ≠ 0x1B := by
    intro m hm1 hm2 e
    have he' := congrArg UInt8.toNat e
    simp only [u8_ofNat_toNat m hm2, UInt8.reduceToNat] at he'
    omega
  rw [← utf8_eq_utf8EncodeChar] at hn he
  rw [List.head?_take, ite_eq_right (by omega)] at he
  unfold utf8 at hn he
  dsimp only at hn he
  rw [hm] at hn he
  by_cases h1 : c.toNat < 0x80
  · rw [ite_eq_left h1] at hn
    simp at hn
    omega
  rw [ite_eq_right h1] at he
  by_cases h2 : c.toNat < 0x800
  · rw [ite_eq_left h2] at he
    simp only [List.head?_cons, Option.some.injEq] at he
    exact hlead _ (by omega) (by omega) he
  rw [ite_eq_right h2] at he
  by_cases h3 : c.toNat < 0x10000
  · rw [ite_eq_left h3] at he
    simp only [List.head?_cons, Option.some.injEq] at he
    exact hlead _ (by omega) (by omega) he
  · rw [ite_eq_right h3] at he
    simp only [List.head?_cons, Option.some.injEq] at he
    exact hlead _ (by omega) (by omega) he

/-- **Unfinished output moves the terminal as what it holds of it does** (`Ref.held`). -/
theorem vt_holds (v : Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (unfinished : Unfinished pre) : v.feed pre = v.feed (Ref.held pre) := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  rcases unfinished with ⟨inter, rfl, hi⟩ | ⟨body, rfl, hbody⟩ | ⟨payload, st, rfl, hp, hst⟩ |
    ⟨intro, data, st, rfl, hintro, hd, hst⟩ | ⟨c, n, h0, hn, rfl⟩
  · match inter, hi with
    | [], _ => rfl
    | i :: rest, hi =>
      obtain ⟨i1, i2⟩ := hi i List.mem_cons_self
      have n5b : i ≠ 0x5B := by
        intro e; subst e; exact absurd i2 (by decide)
      have n5d : i ≠ 0x5D := by
        intro e; subst e; exact absurd i2 (by decide)
      have nst : ¬(i = 0x50 ∨ i = 0x58 ∨ i = 0x5E ∨ i = 0x5F) := by
        rintro (e | e | e | e) <;> subst e <;> exact absurd i2 (by decide)
      rw [Ref.held, ite_eq_right n5b, ite_eq_right n5d, ite_eq_right nst]
      match rest, hi with
      | [], _ => rfl
      | j :: rest', hi =>
        have hj := hi j (by simp)
        have hr : ∀ b ∈ rest', 0x20 ≤ b ∧ b ≤ 0x2F := fun b hb => hi b (by simp [hb])
        rw [show (0x1B :: i :: j :: rest').take 3 = [0x1B, i, j] from rfl, feed_cons,
          esc_step_eq hg hu, feed_cons, esc_inter_step v hu ⟨i1, i2⟩, feed_cons,
          inter_inter_step v hu i hj, inter_zero_run v hu rest' hr, feed_cons, esc_step_eq hg hu,
          feed_cons, esc_inter_step v hu ⟨i1, i2⟩, feed_cons, inter_inter_step v hu i hj]
        rfl
  · have hk := Mediation.kept_fold body Mediation.kept_init
    have hc := Mediation.capped_fold body (c := {}) ⟨Nat.zero_le _, fun _ h => by simp at h⟩
    have hs := Mediation.spelled_fold body Mediation.spelled_init
    rw [Ref.held, ite_eq_left rfl, show 0x1B :: 0x5B :: body = [0x1B, 0x5B] ++ body from rfl,
      Mediation.feed_body_toVt v body hbody,
      Mediation.feed_body_toVt v _ (Mediation.spelling_bytes hk), Mediation.toVt_spelling hk hc hs]
  · have hheld :
      Ref.held (0x1B :: 0x5D :: (payload ++ st)) = 0x1B :: 0x5D :: (payload.take 2048 ++ st) := by
      rw [Ref.held, ite_eq_right (by decide), ite_eq_left rfl]
      have f1 : (payload ++ st).filter (· != 0x1B) = payload := by
        rw [List.filter_append, List.filter_eq_self.mpr (fun a ha => by simp [(hp a ha).2.1])]
        rcases hst with rfl | rfl <;> simp
      have f2 : (payload ++ st).filter (· == 0x1B) = st := by
        rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun a ha => by simp [(hp a ha).2.1])]
        rcases hst with rfl | rfl <;> rfl
      rw [f1, f2]
      rfl
    have hopen :
      ∀ xs, v.feed (0x1B :: 0x5D :: xs) = Vt.feed { v with pstate := .osc #[] false } xs := by
      intro xs
      rw [feed_cons, esc_step_eq hg hu, feed_cons,
        show (Vt.step { v with pstate := .esc }) 0x5D = { v with pstate := .osc #[] false } from by
          rw [step_of_esc_quiet 0x5D rfl (by simpa using hu)]
          rfl]
    have htake : ∀ b ∈ payload.take 2048, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := fun b hb =>
      hp b (List.mem_of_mem_take hb)
    rw [hheld, hopen, hopen, Vt.feed_append, Vt.feed_append, osc_run v hu payload #[] hp,
      osc_run v hu _ #[] htake, oscPush_take payload #[] (by simp)]
    rfl
  · have n5b : intro ≠ 0x5B := by rcases hintro with rfl | rfl | rfl | rfl <;> decide
    have n5d : intro ≠ 0x5D := by rcases hintro with rfl | rfl | rfl | rfl <;> decide
    have hheld : Ref.held (0x1B :: intro :: (data ++ st)) = 0x1B :: intro :: st := by
      rw [Ref.held, ite_eq_right n5b, ite_eq_right n5d, ite_eq_left hintro]
      have f2 : (data ++ st).filter (· == 0x1B) = st := by
        rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun a ha => by simp [(hd a ha).1])]
        rcases hst with rfl | rfl <;> rfl
      rw [f2]
      rfl
    rw [hheld, show 0x1B :: intro :: (data ++ st) = (0x1B :: intro :: data) ++ st by simp,
      Vt.feed_append, open_str_uniform hintro hd v hg hu,
      show 0x1B :: intro :: st = [0x1B, intro] ++ st from rfl, Vt.feed_append,
      open_str_uniform hintro (data := []) (by simp) v hg hu]
  · rw [held_other (utf8_take_head c n h0 hn)]

/-- The bytes an OSC's accumulator holds only grow. -/
theorem oscPush_grows :
    ∀ (bs : List UInt8) (acc : Array UInt8), ∃ t, (bs.foldl oscPush acc).toList = acc.toList ++ t
  | [], acc => ⟨[], by simp⟩
  | b :: bs, acc => by
    obtain ⟨t, ht⟩ := oscPush_grows bs (oscPush acc b)
    rw [List.foldl_cons, ht]
    unfold oscPush
    split
    · exact ⟨t, rfl⟩
    · exact ⟨b :: t, by simp⟩

/-- An OSC's first payload byte is the first its accumulator holds. -/
theorem osc_first (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) (b : UInt8)
    (bs : List UInt8) (h : ∀ x ∈ b :: bs, x ≠ 0x07 ∧ x ≠ 0x1B ∧ x ≠ 0x18 ∧ x ≠ 0x1A) :
    ∃ acc t, (w.feed (0x1B :: 0x5D :: b :: bs)).pstate = .osc acc false ∧ acc.toList = b :: t := by
  have hopen :
    w.feed (0x1B :: 0x5D :: b :: bs) = Vt.feed { w with pstate := .osc #[] false } (b :: bs) := by
    rw [feed_cons, esc_step_eq hg hu, feed_cons,
      show (Vt.step { w with pstate := .esc }) 0x5D = { w with pstate := .osc #[] false } from by
        rw [step_of_esc_quiet 0x5D rfl (by simpa using hu)]
        rfl]
  rw [hopen, osc_run w hu (b :: bs) #[] h]
  obtain ⟨t, ht⟩ := oscPush_grows bs (oscPush #[] b)
  refine ⟨_, t, rfl, ?_⟩
  rw [List.foldl_cons, ht]
  rfl

/-- An accumulator with room for a payload keeps all of it. -/
theorem oscPush_fits :
    ∀ (bs : List UInt8) (acc : Array UInt8),
      acc.size + bs.length ≤ 2048 → bs.foldl oscPush acc = acc ++ bs.toArray
  | [], acc, _ => by simp
  | b :: bs, acc, h => by
    have h' : acc.size + bs.length + 1 ≤ 2048 := by
      simp only [List.length_cons] at h; omega
    rw [List.foldl_cons, show oscPush acc b = acc.push b from ite_eq_right (by omega),
      oscPush_fits bs (acc.push b)
        (by
          rw [Array.size_push]; omega)]
    apply Array.ext'
    simp

/-- An OSC whose payload holds no BEL, ESC, CAN or SUB, from a quiet ground state, is one
`oscFinish` of the payload's first `oscKept` bytes, and clears REP's character. -/
theorem osc_long_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (pl : List UInt8)
    (st : Bool) (hp : ∀ b ∈ pl, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    v.feed (Stream.Token.osc pl st).bytes =
      {
        Vt.oscFinish { v with pstate := .osc (pl.take 2048).toArray false }
          (pl.take 2048).toArray with
        last := none } := by
  have hk : pl.foldl oscPush #[] = (pl.take 2048).toArray := by
    have e :=
      oscPush_fits (pl.take 2048) #[]
        (by
          rw [Array.size_empty, List.length_take]; omega)
    rw [Array.empty_append] at e
    rw [oscPush_take pl #[] (by simp)]
    exact e
  rw [Stream.Token.bytes, List.append_assoc, feed_append, feed_cons, esc_step_eq hg hu, feed_cons,
    feed_nil, step_of_esc_quiet (v := { v with pstate := .esc }) 0x5D rfl hu,
    show Vt.stepEsc { v with pstate := .esc } 0x5D = { v with pstate := .osc #[] false } from rfl,
    settle_of_ps _ (by simp), feed_append, osc_run v hu pl #[] hp, hk]
  exact Conform.osc_end_feed (w := { v with pstate := .osc (pl.take 2048).toArray false }) rfl hu st

/-- A character that neither ends nor cancels an OSC (`Ref.titleStop`) encodes to no byte that
does. -/
theorem enc_plain (c : Char) (h : Ref.titleStop c = false) :
    ∀ b ∈ String.utf8EncodeChar c, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
  have hle := char_le c
  have hhi :
    ∀ m,
      0x80 ≤ m →
        m < 256 →
        UInt8.ofNat m ≠ 0x07 ∧
          UInt8.ofNat m ≠ 0x1B ∧ UInt8.ofNat m ≠ 0x18 ∧ UInt8.ofNat m ≠ 0x1A := by
    intro m h1 h2
    have hm := u8_ofNat_toNat m h2
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    all_goals
      rw [e] at hm
      simp only [UInt8.reduceToNat] at hm
      omega
  rw [← utf8_eq_utf8EncodeChar]
  unfold utf8
  dsimp only
  rw [show min c.toNat 0x10FFFF = c.toNat by omega]
  intro b hb
  by_cases h1 : c.toNat < 0x80
  · rw [ite_eq_left h1, List.mem_singleton] at hb
    subst hb
    have hm := u8_ofNat_toNat c.toNat (by omega)
    have hc : ∀ n, c.toNat = n → Ref.titleStop (Char.ofNat n) = false := fun n e => by
      rw [← e, Char.ofNat_toNat]; exact h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    all_goals
      rw [e] at hm
      simp only [UInt8.reduceToNat] at hm
      exact absurd (hc _ hm.symm) (by decide)
  rw [ite_eq_right h1] at hb
  by_cases h2 : c.toNat < 0x800
  · rw [ite_eq_left h2] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hhi _ (by omega) (by omega)
  rw [ite_eq_right h2] at hb
  by_cases h3 : c.toNat < 0x10000
  · rw [ite_eq_left h3] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact hhi _ (by omega) (by omega)
  · rw [ite_eq_right h3] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact hhi _ (by omega) (by omega)

/-- A text none of whose characters ends or cancels an OSC encodes to no byte that does. -/
theorem enc_plain_text (T : List Char) (h : ∀ c ∈ T, Ref.titleStop c = false) :
    ∀ b ∈ T.flatMap String.utf8EncodeChar, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
  intro b hb
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
  exact enc_plain c (h c hc) b hb

/-- **OSC 0 or 2 of a text none of whose characters ends or cancels it, from a quiet ground
state, sets the title as the text cuts**, however long the text. -/
theorem title_long_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (both st : Bool)
    (T : List Char) (h : ∀ c ∈ T, Ref.titleStop c = false) :
    (v.feed
          (Stream.Token.osc
              ((if both then 0x30 else 0x32) :: 0x3B :: T.flatMap String.utf8EncodeChar)
              st).bytes).title =
      String.ofList (Ref.titleCut T) := by
  have hp :
    ∀ b ∈ (if both then 0x30 else 0x32) :: 0x3B :: T.flatMap String.utf8EncodeChar,
      b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · cases both <;> decide
    rcases List.mem_cons.mp hb with rfl | hb
    · decide
    exact enc_plain_text T h b hb
  have hr :
    ∀ (t : String) (rest : List UInt8),
      Stream.Token.retitle t (.osc ((if both then 0x30 else 0x32) :: 0x3B :: rest) st) =
        (Cut.title rest).getD t := by
    intro t rest
    rw [Cut.title_eq]
    cases both <;> rfl
  rw [osc_long_feed hg hu _ st hp]
  show (Vt.oscFinish _ _).title = _
  rw [(Conform.oscFinish_title _ _ st).1, List.toList_toArray,
    show
      ((if both then (0x30 : UInt8) else 0x32) :: 0x3B :: T.flatMap String.utf8EncodeChar).take
          2048 =
        (if both then 0x30 else 0x32) ::
          0x3B :: (T.flatMap String.utf8EncodeChar).take (Ref.titleCap + 4)
      from rfl,
    hr, Cut.title_take]
  rfl

end Sequences

section Characters

open Terminal.Render Terminal.Vt.Decode

/-! ## A character cut short -/

/-- Between characters, a byte the decoder reads as a lead byte holds what it begins. -/
theorem decode_lead {x : UInt8} {d : Ref.Decoding} (h : Ref.Decoding.lead x = ([], d))
    (ys : List UInt8) : Ref.decode (x :: ys) = d.decode ys := by
  show Ref.Decoding.idle.decode (x :: ys) = _
  conv =>
    lhs; unfold Ref.Decoding.decode
  simp [Ref.Decoding.idle, h]

/-- Within a character with more to come, a byte within its bounds continues it. -/
theorem decode_cont {d : Ref.Decoding} (h2 : 2 ≤ d.need) {x : UInt8} (hlo : d.lo ≤ x)
    (hhi : x ≤ d.hi) (ys : List UInt8) :
    d.decode (x :: ys) =
      (⟨d.need - 1, d.acc * 64 + (x.toNat - 0x80), 0x80, 0xBF⟩ : Ref.Decoding).decode ys := by
  conv =>
    lhs; unfold Ref.Decoding.decode
  rw [ite_eq_left ⟨by omega, hlo, hhi⟩, ite_eq_right (by omega)]

/-- Within a character, a byte within its bounds leaves one character, or one U+FFFD where
the output ends with the character unfinished. -/
theorem decode_fit_length {d : Ref.Decoding} (hn : d.need ≠ 0) {x : UInt8} (hlo : d.lo ≤ x)
    (hhi : x ≤ d.hi) : (d.decode [x]).length = 1 := by
  unfold Ref.Decoding.decode
  rw [ite_eq_left ⟨hn, hlo, hhi⟩]
  split
  · simp [Ref.Decoding.decode, Ref.Decoding.idle]
  · simp only [Ref.Decoding.decode]
    rw [ite_eq_right (by omega)]
    rfl

/-- Between characters, every byte decodes to one character or a lead byte's U+FFFD at the end. -/
theorem decode_one (x : UInt8) : (Ref.decode [x]).length = 1 := by
  show (Ref.Decoding.idle.decode [x]).length = 1
  unfold Ref.Decoding.decode
  simp only [Ref.Decoding.idle, ne_eq, not_true_eq_false, false_and, ↓reduceIte, List.nil_append]
  unfold Ref.Decoding.lead
  repeat' split
  all_goals simp_all [Ref.Decoding.decode, Ref.Decoding.idle]

/-- A lead byte of two bytes, -/
theorem lead2 {m : Nat} (hm : 2 ≤ m ∧ m < 32) :
    Ref.Decoding.lead (UInt8.ofNat (0xC0 + m)) = ([], ⟨1, m, 0x80, 0xBF⟩) := by
  have h8 : (UInt8.ofNat (0xC0 + m)).toNat = 0xC0 + m := u8_ofNat_toNat _ (by omega)
  unfold Ref.Decoding.lead
  simp only [UInt8.lt_iff_toNat_lt, h8, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

/-- …of three, -/
theorem lead3 {m : Nat} (hm : m < 16) :
    Ref.Decoding.lead (UInt8.ofNat (0xE0 + m)) =
      ([], ⟨2, m, if m = 0 then 0xA0 else 0x80, if m = 0xD then 0x9F else 0xBF⟩) := by
  have h8 : (UInt8.ofNat (0xE0 + m)).toNat = 0xE0 + m := u8_ofNat_toNat _ (by omega)
  have e0 : (UInt8.ofNat (0xE0 + m) = 0xE0) ↔ m = 0 := by
    rw [← UInt8.toNat_inj, h8]; simp
  have ed : (UInt8.ofNat (0xE0 + m) = 0xED) ↔ m = 0xD := by
    rw [← UInt8.toNat_inj, h8]; simp only [UInt8.reduceToNat]; omega
  unfold Ref.Decoding.lead
  simp only [UInt8.lt_iff_toNat_lt, h8, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  simp only [e0, ed, Nat.add_sub_cancel_left]

/-- …and of four. -/
theorem lead4 {m : Nat} (hm : m < 5) :
    Ref.Decoding.lead (UInt8.ofNat (0xF0 + m)) =
      ([], ⟨3, m, if m = 0 then 0x90 else 0x80, if m = 4 then 0x8F else 0xBF⟩) := by
  have h8 : (UInt8.ofNat (0xF0 + m)).toNat = 0xF0 + m := u8_ofNat_toNat _ (by omega)
  have f0 : (UInt8.ofNat (0xF0 + m) = 0xF0) ↔ m = 0 := by
    rw [← UInt8.toNat_inj, h8]; simp
  have f4 : (UInt8.ofNat (0xF0 + m) = 0xF4) ↔ m = 4 := by
    rw [← UInt8.toNat_inj, h8]; simp only [UInt8.reduceToNat]; omega
  unfold Ref.Decoding.lead
  simp only [UInt8.lt_iff_toNat_lt, h8, UInt8.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [f0, f4, Nat.add_sub_cancel_left]

/-- A proper prefix of a character's UTF-8 encoding, fed between characters, leaves the emulator
holding what the reference decoder holds of it, a character it has not finished. -/
theorem prefix_decoding {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (c : Char) (n : Nat)
    (h0 : 0 < n) (hn : n < (utf8 c).length) :
    ∃ d : Ref.Decoding,
      DecInv d ∧
        d.need ≠ 0 ∧
        (∀ ys, Ref.decode ((utf8 c).take n ++ ys) = d.decode ys) ∧
        v.feed ((utf8 c).take n) =
          { v with
            u8need := d.need, u8acc := d.acc } := by
  have hle := char_le c
  have hsur := char_not_surrogate c
  have hm : min c.toNat 0x10FFFF = c.toNat := by omega
  have e2 : c.toNat / 64 / 64 = c.toNat / 4096 := by simp [Nat.div_div_eq_div_mul]
  have e1 : c.toNat / 4096 / 64 = c.toNat / 262144 := by simp [Nat.div_div_eq_div_mul]
  unfold utf8 at hn ⊢
  dsimp only at hn ⊢
  rw [hm] at hn ⊢
  by_cases h1 : c.toNat < 0x80
  · rw [ite_eq_left h1] at hn
    simp at hn
    omega
  rw [ite_eq_right h1] at hn ⊢
  by_cases h2 : c.toNat < 0x800
  · rw [ite_eq_left h2] at hn ⊢
    simp only [List.length_cons, List.length_nil] at hn
    obtain rfl : n = 1 := by omega
    refine ⟨⟨1, c.toNat / 64, 0x80, 0xBF⟩, ?_, by simp, fun ys => ?_, ?_⟩
    · unfold DecInv
      refine .inr (.inl ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩) <;> dsimp only <;> omega
    · rw [show ∀ (x y : UInt8), [x, y].take 1 = [x] from fun _ _ => rfl, List.cons_append,
        List.nil_append, decode_lead (lead2 ⟨by omega, by omega⟩)]
    · rw [show ∀ (x y : UInt8), [x, y].take 1 = [x] from fun _ _ => rfl, feed1,
        step_lead2 hg hu (by omega)]
  rw [ite_eq_right h2] at hn ⊢
  by_cases h3 : c.toNat < 0x10000
  · rw [ite_eq_left h3] at hn ⊢
    simp only [List.length_cons, List.length_nil] at hn
    have hl3 := lead3 (m := c.toNat / 4096) (by omega)
    have hd0 :
      DecInv
        ⟨2, c.toNat / 4096, if c.toNat / 4096 = 0 then 0xA0 else 0x80,
          if c.toNat / 4096 = 0xD then 0x9F else 0xBF⟩ := by
      unfold DecInv
      by_cases z : c.toNat / 4096 = 0
      · rw [ite_eq_left z, ite_eq_right (by omega)]
        exact .inr (.inr (.inl ⟨rfl, z, rfl, rfl⟩))
      by_cases t : c.toNat / 4096 = 0xD
      · rw [ite_eq_right z, ite_eq_left t]
        exact .inr (.inr (.inr (.inl ⟨rfl, t, rfl, rfl⟩)))
      · rw [ite_eq_right z, ite_eq_right t]
        refine .inr (.inr (.inr (.inr (.inl ⟨rfl, ?_, ?_, t, rfl, rfl⟩)))) <;> dsimp only <;> omega
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · refine ⟨_, hd0, by simp, fun ys => ?_, ?_⟩
      · rw [show ∀ (x y z : UInt8), [x, y, z].take 1 = [x] from fun _ _ _ => rfl, List.cons_append,
          List.nil_append, decode_lead hl3]
      · rw [show ∀ (x y z : UInt8), [x, y, z].take 1 = [x] from fun _ _ _ => rfl, feed1,
          step_lead3 hg hu (by omega)]
    · have h8 : (UInt8.ofNat (0x80 + c.toNat / 64 % 64)).toNat = 0x80 + c.toNat / 64 % 64 :=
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
      obtain ⟨hstep, hd1⟩ := cont_more (Q := v) hg hd0 (by simp) hlo hhi
      refine ⟨_, hd1, by simp, fun ys => ?_, ?_⟩
      · rw [show ∀ (x y z : UInt8), [x, y, z].take 2 = [x, y] from fun _ _ _ => rfl,
          List.cons_append, List.cons_append, List.nil_append, decode_lead hl3,
          decode_cont (by simp) hlo hhi]
      · rw [show ∀ (x y z : UInt8), [x, y, z].take 2 = [x, y] from fun _ _ _ => rfl, feed2,
          step_lead3 hg hu (by omega)]
        exact hstep
  rw [ite_eq_right h3] at hn ⊢
  simp only [List.length_cons, List.length_nil] at hn
  have hl4 := lead4 (m := c.toNat / 262144) (by omega)
  have hd0 :
    DecInv
      ⟨3, c.toNat / 262144, if c.toNat / 262144 = 0 then 0x90 else 0x80,
        if c.toNat / 262144 = 4 then 0x8F else 0xBF⟩ := by
    unfold DecInv
    by_cases z : c.toNat / 262144 = 0
    · rw [ite_eq_left z, ite_eq_right (by omega)]
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, z, rfl, rfl⟩)))))
    by_cases t : c.toNat / 262144 = 4
    · rw [ite_eq_right z, ite_eq_left t]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, t, rfl, rfl⟩))))))
    · rw [ite_eq_right z, ite_eq_right t]
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ?_, ?_, rfl, rfl⟩)))))) <;>
        dsimp only <;>
        omega
  have h8 : (UInt8.ofNat (0x80 + c.toNat / 4096 % 64)).toNat = 0x80 + c.toNat / 4096 % 64 :=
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
  obtain ⟨hstep1, hd1⟩ := cont_more (Q := v) hg hd0 (by simp) hlo hhi
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · refine ⟨_, hd0, by simp, fun ys => ?_, ?_⟩
    · rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 1 = [x] from fun _ _ _ _ => rfl,
        List.cons_append, List.nil_append, decode_lead hl4]
    · rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 1 = [x] from fun _ _ _ _ => rfl, feed1,
        step_lead4 hg hu (by omega)]
  · refine ⟨_, hd1, by simp, fun ys => ?_, ?_⟩
    · rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 2 = [x, y] from fun _ _ _ _ => rfl,
        List.cons_append, List.cons_append, List.nil_append, decode_lead hl4,
        decode_cont (by simp) hlo hhi]
    · rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 2 = [x, y] from fun _ _ _ _ => rfl, feed2,
        step_lead4 hg hu (by omega)]
      exact hstep1
  · have h8' : (UInt8.ofNat (0x80 + c.toNat / 64 % 64)).toNat = 0x80 + c.toNat / 64 % 64 :=
      u8_ofNat_toNat _ (by omega)
    have hlo' : (0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat / 64 % 64) := by
      rw [UInt8.le_iff_toNat_le, h8']; simp
    have hhi' : UInt8.ofNat (0x80 + c.toNat / 64 % 64) ≤ (0xBF : UInt8) := by
      rw [UInt8.le_iff_toNat_le, h8']; simp; omega
    obtain ⟨hstep2, hd2⟩ := cont_more (Q := v) hg hd1 (by simp) hlo' hhi'
    refine ⟨_, hd2, by simp, fun ys => ?_, ?_⟩
    · rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 3 = [x, y, z] from fun _ _ _ _ => rfl,
        List.cons_append, List.cons_append, List.cons_append, List.nil_append, decode_lead hl4,
        decode_cont (by simp) hlo hhi, decode_cont (by simp) hlo' hhi']
    · rw [show ∀ (x y z w : UInt8), [x, y, z, w].take 3 = [x, y, z] from fun _ _ _ _ => rfl, feed3,
        step_lead4 hg hu (by omega), hstep1]
      exact hstep2

/-- **A byte that cuts a character short is read after the U+FFFD the terminal draws for the
character's bytes.** -/
theorem char_cut (v : Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (unfinished : Unfinished pre) (cut : Ref.decode (pre ++ [b]) = '\uFFFD' :: Ref.decode [b]) :
    v.feed (pre ++ [b]) = v.feed [0xEF, 0xBF, 0xBD, b] := by
  obtain ⟨hg, hu⟩ : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at between
    simpa using between
  have hesc : ∀ rest : List UInt8, ¬Ref.decode (0x1B :: rest) = '\uFFFD' :: Ref.decode [b] := by
    intro rest h
    have hl : Ref.Decoding.lead 0x1B = ([Char.ofNat 0x1B], .idle) := rfl
    have hd : Ref.decode (0x1B :: rest) = Char.ofNat 0x1B :: Ref.Decoding.idle.decode rest := by
      show Ref.Decoding.idle.decode (0x1B :: rest) = _
      conv =>
        lhs; unfold Ref.Decoding.decode
      simp [Ref.Decoding.idle, hl]
    rw [hd] at h
    have := congrArg List.head? h
    simp at this
  rcases unfinished with ⟨inter, rfl, -⟩ | ⟨body, rfl, -⟩ | ⟨payload, st, rfl, -, -⟩ |
    ⟨intro, data, st, rfl, -, -, -⟩ | ⟨c, n, h0, hn, rfl⟩
  · exact absurd cut (hesc _)
  · exact absurd cut (hesc _)
  · exact absurd cut (hesc _)
  · exact absurd cut (hesc _)
  rw [← utf8_eq_utf8EncodeChar] at hn cut ⊢
  obtain ⟨d, hd, hdn, hdec, hfeed⟩ := prefix_decoding hg hu c n h0 hn
  let Q : Vt := { v with u8acc := 0 }
  have hQ :
    ({ Q with
          u8need := d.need, u8acc := d.acc } :
        Vt) =
      { v with
        u8need := d.need, u8acc := d.acc } :=
    rfl
  by_cases hf :
    Vt.fits
        { Q with
          u8need := d.need, u8acc := d.acc }
        b =
      true
  · obtain ⟨hlo, hhi⟩ := fits_bounds hd hdn hf
    have h1 := decode_fit_length hdn hlo hhi
    rw [hdec [b]] at cut
    have h2 := congrArg List.length cut
    rw [h1, List.length_cons, decode_one b] at h2
    omega
  · have hf' :
      Vt.fits
          { Q with
            u8need := d.need, u8acc := d.acc }
          b =
        false := by
      simpa using hf
    have hab := step_abort (Q := Q) hg hu rfl hdn hf'
    rw [hQ] at hab
    have hlead : v.step 0xEF = Q.step 0xEF := by
      have h := step_lead3 (v := v) (m := 15) hg hu (by omega)
      have h' := step_lead3 (v := Q) (m := 15) hg hu (by omega)
      exact h.trans h'.symm
    have hrep : Q.feed [0xEF, 0xBF, 0xBD] = Q.print '\uFFFD' := replacement_feed hg hu rfl
    have h3 : v.feed [0xEF, 0xBF, 0xBD] = Q.print '\uFFFD' := by
      rw [feed_cons, hlead, ← feed_cons]
      exact hrep
    rw [Vt.feed_append, hfeed, feed1, hab,
      show [(0xEF : UInt8), 0xBF, 0xBD, b] = [0xEF, 0xBF, 0xBD] ++ [b] from rfl, Vt.feed_append, h3,
      feed1]

end Characters

end Terminal.Vt.Held
