module

import all Terminal.CoreSpec
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Sent

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The tokens the old `Stream.Token.Ok` admitted

`Stream.Token.Ok` admits a control sequence written by its bytes of any length, REP and parameter
bytes after an intermediate byte among them, and a REP written with a raised byte. The definitions
it widened are copied here as they were (`Old`): every token the old one admitted, the new one
admits (`ok_old`), with the verdict (`verdict_old`), the standalone (`standalone_old`), but a
token restated (`Stream.Verdict.restates`), which they did not know, and, a stream of them fed
from any state of any terminal that keeps for REP the character they read from the tokens before
it (`Old.leaves`), none restated or VS16 (`Stream.Verdict.widens`), which they did not know
either, the visible (`visible_old`) the old definitions gave it (`tokens_old`). -/

namespace Terminal.Mediation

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

namespace Old

/-- `Stream.Token.Raisable` before it admitted REP. -/
def Raisable : Stream.Token → Prop
  | .csi m _ f => ¬(m = none ∧ f = 0x62)
  | .esc _ | .seq _ _ _ | .escSeq _ _ => True
  | _ => False

/-- `Stream.Token.Ok` before it admitted a control sequence written by its bytes that is REP, is
longer than the scanner holds of one or has a parameter byte after an intermediate byte, REP
written with a raised byte, and one written by its numbers with more than 16 parameters. -/
def Ok : Stream.Token → Prop
  | .text c => 0x20 ≤ c.toNat ∧ c.toNat < 0x7F
  | .control b => b < 0x20 ∧ b ≠ 0x1B ∨ b = 0x7F
  | .csi m ps f => (Stream.Token.csi m ps f).Ok ∧ ps.length ≤ 16
  | .osc p _ =>
    (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ p.length + 3 ≤ Mediation.oscCap
  | .str i d =>
    (i = 0x50 ∨ i = 0x58 ∨ i = 0x5E ∨ i = 0x5F) ∧ ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .esc f => 0x30 ≤ f ∧ f ≤ 0x7E ∧ f ≠ 0x50 ∧ f ≠ 0x58 ∧ f ≠ 0x5B ∧ f ≠ 0x5D ∧ f ≠ 0x5E ∧ f ≠ 0x5F
  | .raised t i => Ok t ∧ Raisable t ∧ 1 ≤ i ∧ i < t.bytes.length
  | .seq ps is f =>
    (∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
      (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) ∧
      0x40 ≤ f ∧ f ≤ 0x7E ∧ (is = [] → f ≠ 0x62) ∧ 2 + ps.length + is.length ≤ Mediation.csiCap
  | .escSeq is f => is ≠ [] ∧ (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ 0x30 ≤ f ∧ f ≤ 0x7E
  | .char c => 0x80 ≤ c.toNat
  | .stray b => 0x80 ≤ b ∧ b ≤ 0xC1 ∨ 0xF5 ≤ b

/-- `Stream.Token.unowned` before it read a control sequence written by its bytes longer than the
scanner holds of one by `Stream.longVerdict`. -/
def unowned : Stream.Token → Stream.Verdict
  | .text c => .reads [.print c]
  | .control b => Stream.controlVerdict b
  | .csi m ps f => Stream.csiVerdict (m.toList ++ Ref.params ps) f
  | .osc p st =>
    if Mediation.shownPayload p = p then Stream.oscVerdict p
    else .rewrites (Stream.Token.osc (Mediation.shownPayload p) st).bytes
  | .str i d => Stream.strVerdict i d
  | .esc f => Stream.escVerdict f
  | .raised t _ => (unowned t).lowered t.bytes
  | .seq ps is f => Stream.csiVerdict (ps ++ is) f
  | .escSeq is f => Stream.escSeqVerdict is f
  | .char c => Stream.charVerdict c
  | .stray _ => .rewrites [0xEF, 0xBF, 0xBD]

/-- `Stream.Token.verdict` with the old `unowned`. -/
def verdict (t : Stream.Token) : Stream.Verdict := if t.owned then .owned else unowned t

/-- `Stream.Token.shown` with the old `verdict`. -/
def shown (t : Stream.Token) : List UInt8 :=
  match verdict t with
  | .rewrites b => b
  | v => if v.written then t.bytes else []

/-- `Stream.Token.Standalone` when REP was only a control sequence written by its numbers,
unmarked, with the final byte `b`. -/
def Standalone (t : Stream.Token) : Prop :=
  (∀ ps, t ≠ .csi none ps 0x62) ∧ (∀ c, t ≠ .char c) ∧ ∀ b, t ≠ .stray b

/-- The character REP repeats after a token, from `last`, the one before it, as `Stream.visible`
read it from the tokens before it read the terminal's. -/
def leaves (last : Option Char) : Stream.Token → Option Char
  | .text c => some c
  | .char c =>
    if c.toNat < 0xA0 then none
    else
      if Ref.width c = 0 then if Ref.inRanges Ref.formatting c.toNat then none else last else some c
  | .stray _ => some '�'
  | _ => none

/-- `Stream.visible` when REP was only a control sequence written by its numbers, unmarked, with
the final byte `b`, with the old `shown`, and with REP's character read from the tokens before it
(`leaves`), each REP shown as `Stream.visible` shows it. -/
def visible {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) :
    V → Option Char → List Stream.Token → List UInt8
  | _, _, [] => []
  | v, last, .csi none ps 0x62 :: ts =>
    (match last with
      | some c =>
        (Stream.repRuns feed colCount cursorPos getModes v (some c)
              (min (Ref.count (ps.headD 0)) (colCount v * rowCount v))).flatMap
          fun m =>
          String.utf8EncodeChar (Render.scrub c) ++ if 2 ≤ m then Ref.csi [m - 1] 0x62 else []
      | none => []) ++
      visible feed colCount rowCount cursorPos getModes
        (feed v (Stream.Token.csi none ps 0x62).bytes) none ts
  | v, last, t :: ts =>
    shown t ++ visible feed colCount rowCount cursorPos getModes (feed v t.bytes) (leaves last t) ts

end Old

/-- Every token the old `Stream.Token.Raisable` admitted, the new one admits. -/
theorem raisable_old {t : Stream.Token} (h : Old.Raisable t) : t.Raisable := by cases t <;> trivial

/-- Every token the old `Stream.Token.Ok` admitted, the new one admits. -/
theorem ok_old : ∀ (t : Stream.Token), Old.Ok t → t.Ok
  | .text _, h | .control _, h | .osc _ _, h | .str _ _, h | .esc _, h | .escSeq _ _, h | .char _,
    h | .stray _, h => h
  | .csi _ _ _, h => h.1
  | .raised t _, h => by
    obtain ⟨h, hr, h1, h2⟩ := h
    exact ⟨ok_old t h, raisable_old hr, h1, h2⟩
  | .seq _ _ _, h => by
    obtain ⟨hp, hi, h1, h2, -, -⟩ := h
    refine ⟨hp, fun b hb => hi b (List.mem_of_mem_take hb), fun b hb => ⟨(hi b hb).1, ?_⟩, h1, h2⟩
    have := (hi b hb).2
    u8

/-- A token the old `Stream.Token.Ok` admitted is read as the old definitions read it: a control
sequence written by its bytes fits what the scanner holds of one. -/
theorem unowned_old : ∀ (t : Stream.Token), Old.Ok t → t.unowned = Old.unowned t
  | .text _, _ | .control _, _ | .csi _ _ _, _ | .osc _ _, _ | .str _ _, _ | .esc _, _ |
    .escSeq _ _, _ | .char _, _ | .stray _, _ => rfl
  | .raised t _, h => by
    obtain ⟨h, -, -, -⟩ := h
    show t.unowned.lowered t.bytes = (Old.unowned t).lowered t.bytes
    rw [unowned_old t h]
  | .seq ps is f, h => by
    obtain ⟨-, -, -, -, -, hc⟩ := h
    show
      (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        Stream.csiVerdict (ps ++ is) f
    rw [ite_eq_left hc]

/-- …so it gets the verdict the old definitions gave it… -/
theorem verdict_old {t : Stream.Token} (h : Old.Ok t) : t.verdict = Old.verdict t := by
  unfold Stream.Token.verdict Old.verdict
  rw [unowned_old t h]

/-- …and clients are shown what the old definitions showed them of it. -/
theorem shown_old {t : Stream.Token} (h : Old.Ok t) : t.shown = Old.shown t := by
  unfold Stream.Token.shown Old.shown
  rw [verdict_old h]
  cases Old.verdict t <;> rfl

/-- A control sequence written by its bytes with an intermediate byte is no REP the terminal acts
on. -/
theorem shaped_inters (ps : Bytes) {is : Bytes} (hne : is ≠ [])
    (hi : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) : repShaped (Stream.Csi.read (ps ++ is)) = false := by
  have e :
    (Stream.Csi.read (ps ++ is)).inters = (ps.foldl Stream.Csi.Collect.step {}).inters ++ is := by
    show ((ps ++ is).foldl Stream.Csi.Collect.step {}).close.inters = _
    simp only [List.foldl_append, fold_inters is _ hi, close_inters]
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold repShaped
  rw [e]
  simp

/-- A token that is no REP, as its verdict has it, and no REP written by its numbers. -/
theorem rep_iff_of {t : Stream.Token} (h : t.verdict ≠ .repeated)
    (hn : ∀ ps, t ≠ .csi none ps 0x62) : t.verdict = .repeated ↔ ∃ ps, t = .csi none ps 0x62 :=
  ⟨fun e => absurd e h, fun ⟨ps, e⟩ => absurd e (hn ps)⟩

/-- A token the old `Stream.Token.Ok` admitted is REP, as its verdict has it, exactly when it is a
control sequence written by its numbers, unmarked, with the final byte `b`, the one REP the old
definitions knew: one written by its bytes that the old one admitted has an intermediate byte,
and the old one raised no REP. -/
theorem rep_old :
    ∀ (t : Stream.Token), Old.Ok t → (t.verdict = .repeated ↔ ∃ ps, t = .csi none ps 0x62)
  | .text _, _ => rep_iff_of (verdict_ne (by simp [Stream.Token.unowned])) (fun _ e => nomatch e)
  | .control b, _ => rep_iff_of (verdict_ne (control_ne_rep b)) (fun _ e => nomatch e)
  | .osc p st, _ => rep_iff_of (verdict_ne (osc_unowned_ne_rep p st)) (fun _ e => nomatch e)
  | .str i d, _ => rep_iff_of (verdict_ne (str_ne_rep i d)) (fun _ e => nomatch e)
  | .esc f, _ => rep_iff_of (verdict_ne (esc_ne_rep f)) (fun _ e => nomatch e)
  | .escSeq is f, _ => rep_iff_of (verdict_ne (escSeq_ne_rep is f)) (fun _ e => nomatch e)
  | .char c, _ => rep_iff_of (verdict_ne (char_ne_rep c)) (fun _ e => nomatch e)
  | .stray _, _ => rep_iff_of (verdict_ne (by simp [Stream.Token.unowned])) (fun _ e => nomatch e)
  | .csi m ps f, h => by
    rw [csi_verdict_rep (ok_old _ h)]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨ps, rfl⟩
    · rintro ⟨_, e⟩
      cases e
      exact ⟨rfl, rfl⟩
  | .raised t _, h => by
    obtain ⟨h, hr, -, -⟩ := h
    rw [raised_verdict, rep_old t h]
    constructor
    · rintro ⟨ps, rfl⟩
      simp [Old.Raisable] at hr
    · rintro ⟨_, e⟩
      cases e
  | .seq ps is f, h => by
    obtain ⟨-, hi, -, -, hb, -⟩ := h
    rw [seq_verdict_rep]
    constructor
    · rintro ⟨rfl, hs⟩
      rw [shaped_inters ps (fun e => hb e rfl) hi] at hs
      cases hs
    · rintro ⟨_, e⟩
      cases e

/-- A token the old `Stream.Token.Ok` admitted and no verdict restates is standalone exactly when
the old definitions had it so. -/
theorem standalone_old {t : Stream.Token} (h : Old.Ok t) (hq : ∀ r, t.verdict ≠ .restates r) :
    t.Standalone ↔ Old.Standalone t := by
  have e := rep_old t h
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨fun ps hp => h1 (e.2 ⟨ps, hp⟩), h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    exact
      ⟨fun hr => by
        obtain ⟨ps, hp⟩ := e.1 hr; exact h1 ps hp, hq, h3, h4⟩

/-- What clients see of a stream of tokens the old `Stream.Token.Ok` admitted, none restated or
VS16, fed from any state of a terminal that keeps for REP the character the old definitions read
from the tokens (`Old.leaves`) and holds no regional indicator for it, whose REP clients are shown
otherwise (`Stream.repShown`): what the old definitions had them see. -/
theorem visible_old {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char)
    (hreg : ∀ w c, repeats w = some c → Ref.regional c = false) :
    ∀ (v : V) (ts : List Stream.Token),
      (∀ t ∈ ts, Old.Ok t ∧ (∀ r, t.verdict ≠ .restates r) ∧ t.verdict ≠ .widens) →
        (∀ w, ∀ t ∈ ts, repeats (feed w t.bytes) = Old.leaves (repeats w) t) →
        Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts =
          Old.visible feed colCount rowCount cursorPos getModes v (repeats v) ts
  | _, [], _, _ => by simp only [Stream.visible, Old.visible]
  | v, t :: ts, h, hk => by
    have ht := (h t List.mem_cons_self).1
    have hq := (h t List.mem_cons_self).2.1
    have hw := (h t List.mem_cons_self).2.2
    have hts : ∀ t' ∈ ts, Old.Ok t' ∧ (∀ r, t'.verdict ≠ .restates r) ∧ t'.verdict ≠ .widens :=
      fun t' m => h t' (List.mem_cons_of_mem t m)
    have hks : ∀ w, ∀ t' ∈ ts, repeats (feed w t'.bytes) = Old.leaves (repeats w) t' :=
      fun w t' m => hk w t' (List.mem_cons_of_mem t m)
    by_cases hr : ∃ ps, t = .csi none ps 0x62
    · obtain ⟨ps, rfl⟩ := hr
      rw [visible_cons_rep feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts
          ((rep_old _ ht).2 ⟨ps, rfl⟩),
        visible_old feed colCount rowCount getRow cursorPos getModes getSlots repeats hreg _ ts hts
          hks,
        hk v _ List.mem_cons_self]
      cases hr : repeats v with
      | none =>
        rw [Old.visible.eq_3]
        rfl
      | some c =>
        rw [Old.visible.eq_2]
        have he :
          Stream.repShown c = fun m =>
            String.utf8EncodeChar (Render.scrub c) ++
              if 2 ≤ m then Ref.csi [m - 1] 0x62 else [] := by
          funext m
          unfold Stream.repShown
          rw [ite_eq_right (by simp [hreg v c hr])]
        show List.flatMap _ _ ++ _ = _
        rw [he]
        rfl
    · rw [visible_cons_other feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts
          (fun e => hr ((rep_old t ht).1 e)) hq hw,
        visible_old feed colCount rowCount getRow cursorPos getModes getSlots repeats hreg _ ts hts
          hks,
        shown_old ht, Old.visible.eq_4, hk v t List.mem_cons_self]
      exact fun ps e => hr ⟨ps, e⟩

/-- **The widened `Stream.Token.Ok` is no weaker for the tokens the old one admitted**: it admits
each of them, with the verdict, the standalone, but a token restated (`Stream.Verdict.restates`),
which the old definitions did not know, and, a stream of them fed from any state of any terminal
that keeps for REP the character the old definitions read from the tokens (`Old.leaves`) and holds
no regional indicator for it, whose REP clients are shown otherwise (`Stream.repShown`), none
restated or VS16 (`Stream.Verdict.widens`), which they did not know either, the visible the old
definitions gave it. So each headline stated over the new definitions, `stream_exact`,
`passes_listed` and `listed_passes` among them, states of every token and stream the old one
admitted, neither restated nor VS16, what it stated over the old ones on such a terminal. -/
theorem tokens_old :
    (∀ t : Stream.Token,
        Old.Ok t →
          t.Ok ∧
            t.verdict = Old.verdict t ∧
            t.shown = Old.shown t ∧
            ((∀ r, t.verdict ≠ .restates r) → (t.Standalone ↔ Old.Standalone t))) ∧
      ∀ {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat) (getRow : V → Nat → Vt.Row)
        (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (getSlots : V → Vt.Slots)
        (repeats : V → Option Char) (v : V) (ts : List Stream.Token),
        (∀ w c, repeats w = some c → Ref.regional c = false) →
          (∀ t ∈ ts, Old.Ok t ∧ (∀ r, t.verdict ≠ .restates r) ∧ t.verdict ≠ .widens) →
          (∀ w, ∀ t ∈ ts, repeats (feed w t.bytes) = Old.leaves (repeats w) t) →
          Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts =
            Old.visible feed colCount rowCount cursorPos getModes v (repeats v) ts :=
  ⟨fun t h => ⟨ok_old t h, verdict_old h, shown_old h, standalone_old h⟩,
    fun feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts hreg h hk =>
    visible_old feed colCount rowCount getRow cursorPos getModes getSlots repeats hreg v ts h hk⟩

end Terminal.Mediation
