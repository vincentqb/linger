module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Conform.Parse
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # A control sequence as the terminal collects it

Fed the bytes between `CSI` and the final byte, from space to `?`, the terminal's collector
(`CsiState`) holds what the spec's (`Stream.Csi.Collect`) holds (`collect_fold`): the private
marker, the parameters, the one being read, the intermediate byte, 0xFF for more than one, and
whether it acts on nothing for the sequence (`toVt`). So what the mediator reads of the collector
at a final byte, for a sequence longer than it holds (`csiLongEnd`) and for REP (`repRelease`), is
what `Stream.Csi.read` states (`reading_read`, `inter_ff`, `rep_shaped`, `arg_count`). Beside it:
when a control sequence is REP (`csiVerdict_repeated`, `longVerdict_repeated`), what the
terminal reads in what linger writes for a reading (`read_spelling`), and when a control sequence
is restated (`csiVerdict_restates`): XTRESTORE, shown as sequences none of whose bytes is raised
or `r` (`restore_byte`), or a DECRST of mouse encodings. -/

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

/-! ## The terminal's collector -/

/-- The terminal's collector after a byte from space to `?` within a control sequence, as
`Vt.stepCsi` reads it: a digit, a separator, a private marker or an intermediate byte. -/
def vtCollect (s : CsiState) (b : UInt8) : CsiState :=
  if b ≥ 0x30 && b ≤ 0x39 then
    { s with
        cur := min (s.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true }.late
  else
    if b == 0x3B then (csiPush s false).late
    else
      if b == 0x3A then (csiPush s true).late
      else if b ≥ 0x3C && b ≤ 0x3F then s.mark b else s.withInter b

theorem stepCsi_collect (w : Vt) (s : CsiState) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    w.stepCsi s b = { w with pstate := .csi (vtCollect s b) } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  unfold Vt.stepCsi vtCollect
  dsimp only
  rw [hf, hc, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  by_cases hd : (b ≥ 0x30 && b ≤ 0x39) = true
  · rw [ite_eq_left hd, ite_eq_left hd]
  rw [ite_eq_right hd, ite_eq_right hd]
  by_cases hs : (b == 0x3B) = true
  · rw [ite_eq_left hs, ite_eq_left hs]
  rw [ite_eq_right hs, ite_eq_right hs]
  by_cases hcl : (b == 0x3A) = true
  · rw [ite_eq_left hcl, ite_eq_left hcl]
  rw [ite_eq_right hcl, ite_eq_right hcl]
  by_cases hm : (b ≥ 0x3C && b ≤ 0x3F) = true
  · rw [ite_eq_left hm, ite_eq_left hm]
  rw [ite_eq_right hm, ite_eq_right hm]
  have hi : (b ≥ 0x20 && b ≤ 0x2F) = true := by u8
  rw [ite_eq_left hi]

/-- A byte from space to `?` within a control sequence, with no character pending, steps the
terminal's collector as `vtCollect` does and nothing else. -/
theorem step_collect (w : Vt) {s : CsiState} (hw : w.pstate = .csi s) (hu : w.u8need = 0)
    {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    w.step b = { w with pstate := .csi (vtCollect s b) } := by
  rw [step_of_csi_quiet b hw hu, stepCsi_collect w s h1 h2]
  exact settle_of_ps _ (by simp)

theorem feed_collect :
    ∀ (bs : Bytes) (w : Vt) (s : CsiState),
      w.pstate = .csi s →
        w.u8need = 0 →
        (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) →
        w.feed bs = { w with pstate := .csi (bs.foldl vtCollect s) }
  | [], w, s, hw, _, _ => by
    show w = { w with pstate := .csi s }
    rw [← hw]
  | b :: bs, w, s, hw, hu, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    show (w.step b).feed bs = _
    rw [step_collect w hw hu h1 h2,
      feed_collect bs { w with pstate := .csi (vtCollect s b) } (vtCollect s b) rfl hu fun c hc =>
        hb c (List.mem_cons_of_mem b hc)]
    rfl

/-- `ESC [` and bytes from space to `?`, fed from any terminal, leave it collecting them from a
fresh collector, as `vtCollect` does. -/
theorem feed_body (v : Vt) (body : Bytes) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) :
    v.feed ([ESC, 0x5B] ++ body) =
      { (v.step 0x1B).step 0x5B with pstate := .csi (body.foldl vtCollect {}) } := by
  obtain ⟨hu, hc⟩ := Conform.esc_open_csi v
  rw [Vt.feed_append, show v.feed [ESC, 0x5B] = (v.step 0x1B).step 0x5B from rfl]
  exact feed_collect body _ {} hc hu hb

/-! ## What the spec's collector holds -/

/-- What a collector holds, whatever bytes it reads: a private marker from `<` to `?` and
intermediate bytes from ` ` to `/`. -/
def Kept (c : Stream.Csi.Collect) : Prop :=
  (∀ m ∈ c.marker, 0x3C ≤ m ∧ m ≤ 0x3F) ∧ ∀ i ∈ c.inters, 0x20 ≤ i ∧ i ≤ 0x2F

theorem kept_push {c : Stream.Csi.Collect} (h : Kept c) (sub : Bool) : Kept (c.push sub) := by
  unfold Stream.Csi.Collect.push
  split
  · exact h
  · exact h

theorem kept_step {c : Stream.Csi.Collect} (h : Kept c) (b : UInt8) : Kept (c.step b) := by
  unfold Stream.Csi.Collect.step
  dsimp only
  repeat' split
  · exact h
  · exact kept_push h false
  · exact kept_push h true
  · rename_i hb _
    refine ⟨fun m hm => ?_, h.2⟩
    simp only [Option.mem_def, Option.some.injEq] at hm
    subst hm
    exact hb
  · exact h
  · rename_i hb
    refine ⟨h.1, fun i hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact h.2 i hi
    · simp only [List.mem_singleton] at hi
      subst hi
      exact hb
  · exact h

theorem kept_close {c : Stream.Csi.Collect} (h : Kept c) : Kept c.close := by
  unfold Stream.Csi.Collect.close
  repeat' split
  · exact h
  · exact h
  · exact h
  · exact kept_push h false

theorem kept_fold :
    ∀ (bs : Bytes) {c : Stream.Csi.Collect}, Kept c → Kept (bs.foldl Stream.Csi.Collect.step c)
  | [], _, h => h
  | b :: bs, _, h => kept_fold bs (kept_step h b)

theorem kept_init : Kept {} := ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem kept_read (body : Bytes) : Kept (body.foldl Stream.Csi.Collect.step {}).close :=
  kept_close (kept_fold body kept_init)

theorem push_inters (c : Stream.Csi.Collect) (sub : Bool) : (c.push sub).inters = c.inters := by
  unfold Stream.Csi.Collect.push
  split <;> rfl

theorem push_marker (c : Stream.Csi.Collect) (sub : Bool) : (c.push sub).marker = c.marker := by
  unfold Stream.Csi.Collect.push
  split <;> rfl

theorem push_ignored (c : Stream.Csi.Collect) (sub : Bool) :
    (c.push sub).ignored = (c.ignored || decide (30 ≤ c.params.length)) := by
  unfold Stream.Csi.Collect.push
  split
  · next h => simp [h]
  · next h => simp [h]

/-! ## The terminal's collector holds what the spec's holds -/

/-- The intermediate byte the terminal holds for the spec's intermediate bytes: none, the one, or
0xFF for more than one. -/
def interOf : List UInt8 → UInt8
  | [] => 0
  | [i] => i
  | _ :: _ :: _ => 0xFF

/-- The terminal's collector that holds what the spec's collector `c` holds. -/
def toVt (c : Stream.Csi.Collect) : CsiState :=
  { priv := c.marker.getD 0, params := c.params.toArray, cur := c.cur, curSub := c.curSub,
    haveCur := c.haveCur, inter := interOf c.inters, ignore := c.ignored }

theorem interOf_zero {is : List UInt8} (h : ∀ i ∈ is, 0x20 ≤ i ∧ i ≤ 0x2F) :
    (interOf is == 0) = is.isEmpty := by
  match is, h with
  | [], _ => rfl
  | [i], h =>
    have := (h i List.mem_cons_self).1
    have hi : (i == 0) = false := by u8
    exact hi
  | _ :: _ :: _, _ => rfl

theorem interOf_ff {is : List UInt8} (h : ∀ i ∈ is, 0x20 ≤ i ∧ i ≤ 0x2F) :
    interOf is = 0xFF ↔ 2 ≤ is.length := by
  match is, h with
  | [], _ => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | [i], h =>
    have := (h i List.mem_cons_self).2
    exact
      ⟨fun hi =>
        absurd this
          (by
            show ¬interOf [i] ≤ 0x2F; rw [hi]; decide),
        fun h => absurd h (by simp)⟩
  | _ :: _ :: _, _ => exact ⟨fun _ => by simp, fun _ => rfl⟩

theorem interOf_append {is : List UInt8} (h : ∀ i ∈ is, 0x20 ≤ i ∧ i ≤ 0x2F) (b : UInt8) :
    interOf (is ++ [b]) = if interOf is == 0 then b else 0xFF := by
  match is, h with
  | [], _ => rfl
  | [i], h =>
    have := (h i List.mem_cons_self).1
    have hi : (i == 0) = false := by u8
    show (0xFF : UInt8) = if (i == 0) = true then b else 0xFF
    rw [hi]
    rfl
  | _ :: _ :: _, _ => rfl

theorem toVt_late {c : Stream.Csi.Collect} (hk : Kept c) :
    (toVt c).late = toVt { c with ignored := c.ignored || !c.inters.isEmpty } := by
  unfold CsiState.late
  have hz := interOf_zero hk.2
  split
  · next
      h =>
      have hne : c.inters.isEmpty = false := by
        rw [← hz]
        simpa [toVt] using h
      rw [hne]
      simp [toVt]
  · next
      h =>
      have he : c.inters.isEmpty = true := by
        rw [← hz]
        simpa [toVt] using h
      rw [he]
      simp [toVt]

theorem toVt_push (c : Stream.Csi.Collect) (sub : Bool) :
    csiPush (toVt c) sub = toVt (c.push sub) := by
  unfold csiPush Stream.Csi.Collect.push
  have hs : (toVt c).params.size = c.params.length := List.size_toArray
  rw [hs]
  by_cases hz : 30 ≤ c.params.length
  · rw [ite_eq_left (show c.params.length ≥ 30 from hz), ite_eq_left hz]
    rfl
  · rw [ite_eq_right (show ¬c.params.length ≥ 30 from hz), ite_eq_right hz]
    simp [toVt, List.push_toArray]

theorem toVt_mark {c : Stream.Csi.Collect} (hk : Kept c) (b : UInt8) :
    (toVt c).mark b =
      toVt
        (if c.marker = none ∧ c.params = [] ∧ c.haveCur = false ∧ c.inters = [] then
          { c with marker := some b }
        else { c with ignored := true }) := by
  unfold CsiState.mark
  have hz := interOf_zero hk.2
  have hp : ((toVt c).priv == 0) = c.marker.isNone := by
    cases hm : c.marker with
    | none => simp [toVt, hm]
    | some m =>
      have := (hk.1 m (by simp [hm])).1
      have hm0 : (m == 0) = false := by u8
      simp [toVt, hm, hm0]
  have hi : ((toVt c).inter == 0) = c.inters.isEmpty := hz
  have hpa : (toVt c).params.isEmpty = c.params.isEmpty := by simp [toVt]
  have hh : (toVt c).haveCur = c.haveCur := rfl
  by_cases hcnd : c.marker = none ∧ c.params = [] ∧ c.haveCur = false ∧ c.inters = []
  · rw [ite_eq_left hcnd]
    obtain ⟨hm, hpp, hhc, hii⟩ := hcnd
    rw [ite_eq_left
        (by
          rw [hp, hpa, hh, hi, hm, hpp, hhc, hii]; rfl)]
    rfl
  · rw [ite_eq_right hcnd]
    rw [ite_eq_right
        (by
          rw [hp, hpa, hh, hi]
          intro hc
          exact hcnd (by simpa [and_assoc] using hc))]
    rfl

theorem toVt_withInter {c : Stream.Csi.Collect} (hk : Kept c) (b : UInt8) :
    (toVt c).withInter b = toVt { c with inters := c.inters ++ [b] } := by
  unfold CsiState.withInter
  rw [show
      toVt { c with inters := c.inters ++ [b] } = { toVt c with inter := interOf (c.inters ++ [b]) }
      from rfl,
    interOf_append hk.2]
  rfl

theorem sep_or : ∀ x y z : Bool, (x || y || !z) = (x || !z || (x || y)) := by decide

/-- A byte from space to `?` steps the terminal's collector as it steps the spec's. -/
theorem collect_step {c : Stream.Csi.Collect} (hk : Kept c) {b : UInt8} (h1 : 0x20 ≤ b)
    (h2 : b ≤ 0x3F) : vtCollect (toVt c) b = toVt (c.step b) := by
  unfold vtCollect Stream.Csi.Collect.step
  dsimp only
  by_cases hd : 0x30 ≤ b ∧ b ≤ 0x39
  · rw [ite_eq_left (show (b ≥ 0x30 && b ≤ 0x39) = true by u8), ite_eq_left hd]
    exact
      toVt_late (c :=
        { c with
          cur := min (c.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true })
        hk
  rw [ite_eq_right (show ¬(b ≥ 0x30 && b ≤ 0x39) = true by u8), ite_eq_right hd]
  by_cases hs : b = 0x3B
  · rw [ite_eq_left (show (b == 0x3B) = true by u8), ite_eq_left hs, toVt_push,
      toVt_late (kept_push hk false), push_inters, push_ignored, sep_or]
  rw [ite_eq_right (show ¬(b == 0x3B) = true by u8), ite_eq_right hs]
  by_cases hcl : b = 0x3A
  · rw [ite_eq_left (show (b == 0x3A) = true by u8), ite_eq_left hcl, toVt_push,
      toVt_late (kept_push hk true), push_inters, push_ignored, sep_or]
  rw [ite_eq_right (show ¬(b == 0x3A) = true by u8), ite_eq_right hcl]
  by_cases hm : 0x3C ≤ b ∧ b ≤ 0x3F
  · rw [ite_eq_left (show (b ≥ 0x3C && b ≤ 0x3F) = true by u8), ite_eq_left hm]
    exact toVt_mark hk b
  rw [ite_eq_right (show ¬(b ≥ 0x3C && b ≤ 0x3F) = true by u8), ite_eq_right hm]
  rw [ite_eq_left (show 0x20 ≤ b ∧ b ≤ 0x2F by u8)]
  exact toVt_withInter hk b

theorem collect_fold :
    ∀ (bs : Bytes) {c : Stream.Csi.Collect},
      Kept c →
        (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) →
        bs.foldl vtCollect (toVt c) = toVt (bs.foldl Stream.Csi.Collect.step c)
  | [], _, _, _ => rfl
  | b :: bs, c, hk, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, collect_step hk h1 h2]
    exact collect_fold bs (kept_step hk b) fun x hx => hb x (List.mem_cons_of_mem b hx)

/-- A final byte closes the terminal's collector as it closes the spec's. -/
theorem collect_close (c : Stream.Csi.Collect) : (toVt c).close = toVt c.close := by
  unfold CsiState.close Stream.Csi.Collect.close
  have hs : (toVt c).params.size = c.params.length := List.size_toArray
  by_cases hh : c.haveCur = true
  · rw [show (toVt c).haveCur = c.haveCur from rfl, hh, ite_eq_left rfl, ite_eq_left rfl, hs]
    by_cases hz : 30 ≤ c.params.length
    · rw [ite_eq_left (show c.params.length ≥ 30 from hz), ite_eq_left hz]
      rfl
    · rw [ite_eq_right (show ¬c.params.length ≥ 30 from hz), ite_eq_right hz]
      simp [toVt, List.push_toArray]
  · rw [show (toVt c).haveCur = c.haveCur from rfl, ite_eq_right hh, ite_eq_right hh]
    cases hp : c.params with
    | nil =>
      rw [ite_eq_left rfl]
      simp [toVt, hp]
    | cons p ps =>
      rw [ite_eq_right (by simp)]
      have : (toVt c).params.toList = p :: ps := by simp [toVt, hp]
      rw [this]
      exact toVt_push c false

/-- The terminal's collector once `ESC [` and bytes from space to `?` have been fed, from any
terminal, holds what the spec's collector holds of those bytes. -/
theorem feed_body_toVt (v : Vt) (body : Bytes) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) :
    v.feed ([ESC, 0x5B] ++ body) =
      { (v.step 0x1B).step 0x5B with
        pstate := .csi (toVt (body.foldl Stream.Csi.Collect.step {})) } := by
  rw [feed_body v body hb, show ({} : CsiState) = toVt {} from rfl, collect_fold body kept_init hb]

/-! ## What the mediator reads of the collector -/

theorem close_inters (c : Stream.Csi.Collect) : c.close.inters = c.inters := by
  unfold Stream.Csi.Collect.close
  split
  · split <;> rfl
  · split
    · rfl
    · exact push_inters c false

theorem close_marker (c : Stream.Csi.Collect) : c.close.marker = c.marker := by
  unfold Stream.Csi.Collect.close
  split
  · split <;> rfl
  · split
    · rfl
    · exact push_marker c false

theorem close_ignored {c : Stream.Csi.Collect} (h : c.params.length < 30) :
    c.close.ignored = c.ignored := by
  unfold Stream.Csi.Collect.close
  split
  · rw [ite_eq_right (by omega)]
  · split
    · rfl
    · rw [push_ignored]
      simp [show ¬30 ≤ c.params.length by omega]

theorem marker_reading {m : Option UInt8} (hk : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) :
    (if m.getD 0 == 0 then none else some (m.getD 0)) = m := by
  cases m with
  | none => rfl
  | some x =>
    have := (hk x (by simp)).1
    have hx : (x == 0) = false := by u8
    show (if (x == 0) = true then none else some x) = some x
    rw [hx]
    rfl

theorem inters_reading {is : List UInt8} (hk : ∀ i ∈ is, 0x20 ≤ i ∧ i ≤ 0x2F) (h : is.length ≤ 1) :
    (if interOf is == 0 then [] else [interOf is]) = is := by
  match is, hk, h with
  | [], _, _ => rfl
  | [i], hk, _ =>
    have := (hk i List.mem_cons_self).1
    have hi : (i == 0) = false := by u8
    show (if (i == 0) = true then [] else [i]) = [i]
    rw [hi]
    rfl
  | _ :: _ :: _, _, h => exact absurd h (by simp)

/-- What the mediator reads of the terminal's collector (`reading`), when it holds what the spec's
collector `d` holds with at most one intermediate byte, is what `d` holds. -/
theorem reading_toVt {d : Stream.Csi.Collect} (hk : Kept d) (h : d.inters.length ≤ 1) :
    reading (toVt d) = ⟨d.marker, d.params, d.inters, d.ignored⟩ := by
  unfold reading
  rw [show (toVt d).priv = d.marker.getD 0 from rfl, marker_reading hk.1,
    show (toVt d).inter = interOf d.inters from rfl, inters_reading hk.2 h]
  simp [toVt]

theorem read_eq (body : Bytes) :
    Stream.Csi.read body =
      ⟨(body.foldl Stream.Csi.Collect.step {}).close.marker,
        (body.foldl Stream.Csi.Collect.step {}).close.params,
        (body.foldl Stream.Csi.Collect.step {}).close.inters,
        (body.foldl Stream.Csi.Collect.step {}).close.ignored⟩ := rfl

/-- At a final byte, what the mediator reads of the terminal's collector for a sequence with at
most one intermediate byte is what `Stream.Csi.read` states. -/
theorem reading_read (body : Bytes) (h : (Stream.Csi.read body).inters.length ≤ 1) :
    reading (toVt (body.foldl Stream.Csi.Collect.step {})).close = Stream.Csi.read body := by
  rw [collect_close, read_eq]
  exact reading_toVt (kept_read body) h

/-- …and the terminal's collector holds 0xFF for its intermediate byte exactly when the sequence
has more than one. -/
theorem inter_ff (body : Bytes) :
    ((toVt (body.foldl Stream.Csi.Collect.step {})).close.inter == 0xFF) =
      decide (2 ≤ (Stream.Csi.read body).inters.length) := by
  rw [collect_close]
  have h := interOf_ff (kept_read body).2
  show (interOf (body.foldl Stream.Csi.Collect.step {}).close.inters == 0xFF) = _
  rw [Bool.beq_eq_decide_eq, decide_eq_decide]
  exact h

/-- Whether a control sequence, by what the terminal reads in it, may be REP: one with no private
marker and no intermediate byte that the terminal acts on. -/
def repShaped (c : Stream.Csi) : Bool := c.marker.isNone && c.inters.isEmpty && !c.ignored

theorem and_rot : ∀ a b c : Bool, (b && c && a) = (a && b && c) := by decide

theorem and_four : ∀ a b c d : Bool, (a && b && c && d) = (a && (b && c && d)) := by decide

theorem marker_takes {d : Stream.Csi.Collect} (hk : ∀ x ∈ d.marker, 0x3C ≤ x ∧ x ≤ 0x3F) :
    (toVt d).takes 0x62 = d.marker.isNone := by
  unfold CsiState.takes
  cases hm : d.marker with
  | none => simp [toVt, hm]
  | some m =>
    have := (hk m (by simp [hm])).1
    have hm0 : (m == 0) = false := by u8
    simp [toVt, hm, hm0]

/-- The terminal's collector, once the final byte closes it, acts on REP exactly when its
sequence may be REP (`repShaped`). -/
theorem rep_shaped (body : Bytes) :
    ((toVt (body.foldl Stream.Csi.Collect.step {})).inter == 0 &&
        !(toVt (body.foldl Stream.Csi.Collect.step {})).close.ignore &&
        (toVt (body.foldl Stream.Csi.Collect.step {})).close.takes 0x62) =
      repShaped (Stream.Csi.read body) := by
  have hk := kept_fold body kept_init
  rw [collect_close, marker_takes (kept_close hk).1,
    show
      (toVt (body.foldl Stream.Csi.Collect.step {})).inter =
        interOf (body.foldl Stream.Csi.Collect.step {}).inters
      from rfl,
    interOf_zero hk.2, ← close_inters (body.foldl Stream.Csi.Collect.step {})]
  exact and_rot _ _ _

/-- The count the terminal reads in the first parameter of a collector holding what `c` holds,
as REP reads it: that parameter, or 1 when it is 0 or omitted. -/
theorem arg_count (c : Stream.Csi.Collect) :
    (toVt c).arg 0 1 = Ref.count ((c.params.map (·.1)).getD 0 0) := by
  have h : (toVt c).params.toList = c.params := by simp [toVt]
  unfold CsiState.arg
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  cases c.params with
  | nil => rfl
  | cons p ps =>
    obtain ⟨n, s⟩ := p
    cases n <;> rfl

/-- What the mediator releases for the byte `b` that may end REP, from `u`, the terminal before
it, whose collector holds what the spec's holds of `body`: when `b` folds to `b` and the sequence
may be REP, its prints, at most a screenful, as `repOut` writes them; and nothing else
otherwise. -/
theorem repRelease_body {u : Vt} {body : Bytes}
    (hu : u.pstate = .csi (toVt (body.foldl Stream.Csi.Collect.step {}))) (b : UInt8) :
    repRelease u b =
      if (fold b == 0x62 && repShaped (Stream.Csi.read body)) = true then
        some (repOut u (min (Ref.count ((Stream.Csi.read body).value 0)) (u.cols * u.rows)))
      else none := by
  unfold repRelease
  rw [resume_of_ps b
      (by
        rw [hu]; exact fun _ h => nomatch h),
    hu]
  dsimp only
  rw [and_four, rep_shaped body, collect_close, arg_count]
  rfl

/-! ## When a control sequence is REP -/

theorem sgr_ne_rep (body : Bytes) (ps : List (Nat × Bool)) :
    Stream.sgrVerdict body ps ≠ .repeated := by
  unfold Stream.sgrVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem modes_ne_rep (priv on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.modesVerdict priv on ns final ≠ .repeated := by
  unfold Stream.modesVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem ite3_ne {c1 c2 : Prop} [Decidable c1] [Decidable c2] {R : Stream.Restate}
    {B : Stream.Verdict} {X : Bytes} (hB : B ≠ .repeated) :
    (if c1 then Stream.Verdict.restates R else if c2 then B else .rewrites X) ≠ .repeated := by
  split
  · intro h
    cases h
  · split
    · exact hB
    · intro h
      cases h

theorem decModes_ne_rep (on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.decModes on ns final ≠ .repeated := by
  unfold Stream.decModes
  dsimp only
  exact ite3_ne (modes_ne_rep _ _ _ _)

theorem dec_ne_rep (vs : List Nat) (f : UInt8) : Stream.decVerdict vs f ≠ .repeated := by
  unfold Stream.decVerdict
  dsimp only
  split
  all_goals
    first
    | exact decModes_ne_rep _ _ _
    | ((repeat' split) <;> intro h <;> cases h)

theorem inter_ne_rep (vs : List Nat) (m : Option UInt8) (i f : UInt8) :
    Stream.interVerdict vs m i f ≠ .repeated := by
  unfold Stream.interVerdict
  (repeat' split) <;> intro h <;> cases h

theorem plain_rep {body : Bytes} {ps : List (Nat × Bool)} {f : UInt8}
    (h : Stream.plainVerdict body ps f = .repeated) : f = 0x62 := by
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals
    first
    | rfl
    | assumption
    | exact absurd h (modes_ne_rep _ _ _ _)
    | exact absurd h (sgr_ne_rep _ _)
    | ((repeat' split at h) <;> cases h)

theorem rew_repeated {r : Stream.Verdict} {b : Bool} {bs : Bytes} :
    (if (b && r.written) = true then Stream.Verdict.rewrites bs else r) = .repeated ↔
      r = .repeated := by
  cases r <;> cases b <;> simp [Stream.Verdict.written]

/-- A control sequence the terminal does not own is REP (`Stream.csiVerdict`) exactly when its
final byte is `b` and it may be REP (`repShaped`). -/
theorem csiVerdict_repeated (body : Bytes) (f : UInt8) :
    Stream.csiVerdict body f = .repeated ↔ f = 0x62 ∧ repShaped (Stream.Csi.read body) = true := by
  unfold Stream.csiVerdict
  dsimp only
  generalize Stream.Csi.read body = c
  split
  · rename_i hig
    simp [repShaped, hig]
  split
  · rename_i hs
    refine ⟨fun h => absurd h (sgr_ne_rep _ _), fun ⟨h, _⟩ => ?_⟩
    rw [hs.2.2] at h
    exact absurd h (by decide)
  rename_i hig _
  rw [rew_repeated]
  split
  · rename_i hm hi
    refine ⟨fun h => ⟨plain_rep h, ?_⟩, fun ⟨hf, _⟩ => ?_⟩
    · simp [repShaped, hm, hi, hig]
    · subst hf
      rfl
  · rename_i hm _
    refine ⟨fun h => absurd h (dec_ne_rep _ _), fun ⟨_, h⟩ => ?_⟩
    simp [repShaped, hm] at h
  · rename_i hi
    refine ⟨fun h => absurd h (inter_ne_rep _ _ _ _), fun ⟨_, h⟩ => ?_⟩
    simp [repShaped, hi] at h
  · refine ⟨fun h => (nomatch h), fun ⟨_, h⟩ => ?_⟩
    simp_all [repShaped]

/-- A control sequence with more than one intermediate byte is one no terminal acts on. -/
theorem csiVerdict_inters {body : Bytes} (f : UInt8)
    (h : 2 ≤ (Stream.Csi.read body).inters.length) : Stream.csiVerdict body f = .withheld := by
  unfold Stream.csiVerdict
  dsimp only
  generalize Stream.Csi.read body = c at h ⊢
  split
  · rfl
  split
  · simp_all
  split <;> simp_all [Stream.Verdict.written]

/-- A long control sequence's verdict never shows it as written. -/
theorem longVerdict_unwritten (c : Stream.Csi) (f : UInt8) :
    (Stream.longVerdict c f).written = false := by
  unfold Stream.longVerdict
  split
  · rfl
  split
  · rfl
  · rename_i h
    exact Bool.eq_false_iff.mpr h

/-- A long control sequence is REP exactly when the terminal acts on it and what linger writes
for what it reads is REP. -/
theorem longVerdict_repeated (c : Stream.Csi) (f : UInt8) :
    Stream.longVerdict c f = .repeated ↔
      c.ignored = false ∧ Stream.csiVerdict c.spelling f = .repeated := by
  unfold Stream.longVerdict
  constructor
  · intro h
    split at h
    · cases h
    rename_i hig
    split at h
    · cases h
    · exact ⟨Bool.eq_false_iff.mpr hig, h⟩
  · rintro ⟨hig, h⟩
    simp [hig, h, Stream.Verdict.written]

/-! ## A control sequence's separators -/

theorem dec_digit (n : Nat) : ∀ x ∈ Ref.dec n, 0x30 ≤ x ∧ x ≤ 0x39 := by
  rw [Conform.dec_eq_digits]
  exact digits_range n

/-- The separators among bytes, `;` and `:`. -/
def seps (bs : Bytes) : Nat := bs.countP fun b => b == 0x3B || b == 0x3A

theorem seps_append (a b : Bytes) : seps (a ++ b) = seps a + seps b := List.countP_append ..

theorem seps_dec (n : Nat) : seps (Ref.dec n) = 0 := by
  unfold seps
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨-, h2⟩ := dec_digit n x hx
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  constructor
  · rintro rfl
    exact absurd h2 (by decide)
  · rintro rfl
    exact absurd h2 (by decide)

theorem seps_params : ∀ (n : Nat) (ns : List Nat), seps (Ref.params (n :: ns)) = ns.length
  | n, [] => by simp only [Ref.params, seps_dec, List.length_nil]
  | n, m :: ms => by
    simp only [Ref.params, seps_append, seps_dec, seps_params m ms, List.length_cons]
    have : seps [(0x3B : UInt8)] = 1 := by decide
    omega

theorem push_len (c : Stream.Csi.Collect) (sub : Bool) :
    (c.push sub).params.length ≤ c.params.length + 1 := by
  unfold Stream.Csi.Collect.push
  split <;> simp

theorem step_len (c : Stream.Csi.Collect) (b : UInt8) :
    (c.step b).params.length ≤ c.params.length + seps [b] := by
  unfold Stream.Csi.Collect.step
  dsimp only
  repeat' split
  · exact Nat.le_add_right _ _
  · rename_i h
    subst h
    have : seps [(59 : UInt8)] = 1 := by decide
    rw [this]
    exact push_len c false
  · rename_i h
    subst h
    have : seps [(58 : UInt8)] = 1 := by decide
    rw [this]
    exact push_len c true
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

theorem close_len (c : Stream.Csi.Collect) : c.close.params.length ≤ c.params.length + 1 := by
  unfold Stream.Csi.Collect.close
  repeat' split
  · exact Nat.le_add_right _ _
  · simp
  · exact Nat.le_add_right _ _
  · exact push_len c false

theorem fold_len :
    ∀ (bs : Bytes) (c : Stream.Csi.Collect),
      (bs.foldl Stream.Csi.Collect.step c).params.length ≤ c.params.length + seps bs
  | [], c => by simp [seps]
  | b :: bs, c => by
    have h1 := fold_len bs (c.step b)
    have h2 := step_len c b
    have h3 : seps (b :: bs) = seps [b] + seps bs := seps_append [b] bs
    rw [List.foldl_cons, h3]
    omega

theorem read_len (body : Bytes) : (Stream.Csi.read body).params.length ≤ seps body + 1 := by
  have h1 := fold_len body {}
  have h2 := close_len (body.foldl Stream.Csi.Collect.step {})
  have h0 : ({} : Stream.Csi.Collect).params.length = 0 := rfl
  show ((body.foldl Stream.Csi.Collect.step {}).close).params.length ≤ _
  omega

/-! ## What the terminal reads in what linger writes -/

/-- What a collector holds of its parameters, whatever bytes it reads: at most 30, each at most
65535. -/
def Capped (c : Stream.Csi.Collect) : Prop := c.params.length ≤ 30 ∧ ∀ p ∈ c.params, p.1 ≤ 65535

theorem capped_push {c : Stream.Csi.Collect} (h : Capped c) (sub : Bool) : Capped (c.push sub) := by
  unfold Stream.Csi.Collect.push
  split
  · exact h
  · rename_i hl
    refine
      ⟨by
        simp only [List.length_append, List.length_singleton]; omega, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact h.2 p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact Nat.min_le_right _ _

theorem capped_step {c : Stream.Csi.Collect} (h : Capped c) (b : UInt8) : Capped (c.step b) := by
  unfold Stream.Csi.Collect.step
  dsimp only
  repeat' split
  all_goals
    first
    | exact h
    | exact capped_push h false
    | exact capped_push h true

theorem capped_close {c : Stream.Csi.Collect} (h : Capped c) : Capped c.close := by
  unfold Stream.Csi.Collect.close
  repeat' split
  · exact h
  · rename_i _ hl
    refine
      ⟨by
        simp only [List.length_append, List.length_singleton]; omega, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact h.2 p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact Nat.min_le_right _ _
  · exact h
  · exact capped_push h false

theorem capped_fold :
    ∀ (bs : Bytes) {c : Stream.Csi.Collect}, Capped c → Capped (bs.foldl Stream.Csi.Collect.step c)
  | [], _, h => h
  | b :: bs, _, h => capped_fold bs (capped_step h b)

/-- The terminal reads at most 30 parameters in a control sequence, each at most 65535. -/
theorem read_capped (body : Bytes) :
    (Stream.Csi.read body).params.length ≤ 30 ∧ ∀ p ∈ (Stream.Csi.read body).params, p.1 ≤ 65535 :=
  capped_close (capped_fold body ⟨Nat.zero_le _, fun _ h => by simp at h⟩)

theorem fold_marker {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) :
    m.toList.foldl Stream.Csi.Collect.step {} = { marker := m } := by
  cases m with
  | none => rfl
  | some x =>
    obtain ⟨h1, h2⟩ := hm x (by simp)
    show Stream.Csi.Collect.step {} x = _
    unfold Stream.Csi.Collect.step
    dsimp only
    rw [ite_eq_right (show ¬(0x30 ≤ x ∧ x ≤ 0x39) by u8), ite_eq_right (show ¬x = 0x3B by u8),
      ite_eq_right (show ¬x = 0x3A by u8), ite_eq_left (by exact ⟨h1, h2⟩),
      ite_eq_left (by exact ⟨rfl, rfl, rfl, rfl⟩)]

theorem step_param {c : Stream.Csi.Collect} {b : UInt8}
    (hb : (0x30 ≤ b ∧ b ≤ 0x39) ∨ b = 0x3A ∨ b = 0x3B) (hig : c.ignored = false)
    (hi : c.inters = []) (hl : c.params.length + seps [b] ≤ 29) :
    (c.step b).marker = c.marker ∧ (c.step b).inters = [] ∧ (c.step b).ignored = false := by
  rcases hb with hd | rfl | rfl
  · have he :
      c.step b =
        { c with
          cur := min (c.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true } := by
      unfold Stream.Csi.Collect.step
      dsimp only
      rw [ite_eq_left hd, hig, hi]
      rfl
    rw [he]
    exact ⟨rfl, hi, hig⟩
  · have h30 : ¬30 ≤ c.params.length := by
      have : seps [(0x3A : UInt8)] = 1 := by decide
      omega
    have he :
      c.step 0x3A =
        { c with
          params := c.params ++ [(min c.cur 65535, c.curSub)], cur := 0, curSub := true,
          haveCur := false } := by
      unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h30,
        hig, hi]
      rfl
    rw [he]
    exact ⟨rfl, hi, hig⟩
  · have h30 : ¬30 ≤ c.params.length := by
      have : seps [(0x3B : UInt8)] = 1 := by decide
      omega
    have he :
      c.step 0x3B =
        { c with
          params := c.params ++ [(min c.cur 65535, c.curSub)], cur := 0, curSub := false,
          haveCur := false } := by
      unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h30, hig, hi]
      rfl
    rw [he]
    exact ⟨rfl, hi, hig⟩

theorem fold_params :
    ∀ (bs : Bytes) (c : Stream.Csi.Collect),
      (∀ b ∈ bs, (0x30 ≤ b ∧ b ≤ 0x39) ∨ b = 0x3A ∨ b = 0x3B) →
        c.ignored = false →
        c.inters = [] →
        c.params.length + seps bs ≤ 29 →
        (bs.foldl Stream.Csi.Collect.step c).marker = c.marker ∧
          (bs.foldl Stream.Csi.Collect.step c).inters = [] ∧
          (bs.foldl Stream.Csi.Collect.step c).ignored = false
  | [], _, _, hig, hi, _ => ⟨rfl, hi, hig⟩
  | b :: bs, c, hb, hig, hi, hl => by
    have h3 : seps (b :: bs) = seps [b] + seps bs := seps_append [b] bs
    have hs := step_len c b
    obtain ⟨m1, i1, g1⟩ := step_param (hb b List.mem_cons_self) hig hi (by omega)
    obtain ⟨m2, i2, g2⟩ :=
      fold_params bs (c.step b) (fun x hx => hb x (List.mem_cons_of_mem b hx)) g1 i1 (by omega)
    rw [List.foldl_cons]
    exact ⟨m2.trans m1, i2, g2⟩

theorem step_inter (c : Stream.Csi.Collect) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x2F) :
    c.step b = { c with inters := c.inters ++ [b] } := by
  unfold Stream.Csi.Collect.step
  dsimp only
  rw [ite_eq_right (show ¬(0x30 ≤ b ∧ b ≤ 0x39) by u8), ite_eq_right (show ¬b = 0x3B by u8),
    ite_eq_right (show ¬b = 0x3A by u8), ite_eq_right (show ¬(0x3C ≤ b ∧ b ≤ 0x3F) by u8),
    ite_eq_left (show 0x20 ≤ b ∧ b ≤ 0x2F from ⟨h1, h2⟩)]

theorem fold_inters :
    ∀ (is : Bytes) (c : Stream.Csi.Collect),
      (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) →
        is.foldl Stream.Csi.Collect.step c = { c with inters := c.inters ++ is }
  | [], c, _ => by simp
  | b :: is, c, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    rw [List.foldl_cons, step_inter c h1 h2,
      fold_inters is _ fun x hx => hb x (List.mem_cons_of_mem b hx)]
    simp

theorem field_digit (o : Option Nat) : ∀ x ∈ o.elim [] Ref.dec, 0x30 ≤ x ∧ x ≤ 0x39 := by
  cases o with
  | none =>
    intro x hx; cases hx
  | some n => exact dec_digit n

theorem subFields_bytes :
    ∀ (fs : List (Option Nat × Bool)),
      ∀ x ∈ Stream.subFields fs, (0x30 ≤ x ∧ x ≤ 0x39) ∨ x = 0x3A ∨ x = 0x3B
  | [] => by simp [Stream.subFields]
  | (o, _) :: rest => by
    intro x hx
    simp only [Stream.subFields, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | ⟨p, -, hx | hx⟩
    · exact .inl (field_digit o x hx)
    · simp only [List.mem_singleton] at hx
      subst hx
      split <;> decide
    · exact .inl (field_digit p.1 x hx)

/-- Parameters as `subParams` writes them are fields with every value. -/
theorem subFields_some :
    ∀ qs : List (Nat × Bool),
      Stream.subFields (qs.map fun p => (some p.1, p.2)) = Stream.subParams qs
  | [] => rfl
  | (n, _) :: rest => by
    simp only [List.map_cons, Stream.subFields, Stream.subParams, List.flatMap_map,
      Option.elim_some]

theorem subParams_bytes (qs : List (Nat × Bool)) :
    ∀ x ∈ Stream.subParams qs, (0x30 ≤ x ∧ x ≤ 0x39) ∨ x = 0x3A ∨ x = 0x3B := by
  rw [← subFields_some]
  exact subFields_bytes _

theorem seps_sep (s : Bool) : seps [if s then (0x3A : UInt8) else 0x3B] = 1 := by cases s <;> decide

theorem seps_field (o : Option Nat) : seps (o.elim [] Ref.dec) = 0 := by
  cases o with
  | none => rfl
  | some n => exact seps_dec n

theorem seps_tail :
    ∀ rest : List (Option Nat × Bool),
      seps (rest.flatMap fun p => [if p.2 then (0x3A : UInt8) else 0x3B] ++ p.1.elim [] Ref.dec) =
        rest.length
  | [] => rfl
  | p :: rest => by
    rw [List.flatMap_cons, seps_append, seps_append, seps_sep, seps_field, seps_tail rest,
      List.length_cons]
    omega

theorem seps_subFields : ∀ fs : List (Option Nat × Bool), seps (Stream.subFields fs) = fs.length - 1
  | [] => rfl
  | (o, _) :: rest => by
    simp only [Stream.subFields]
    rw [seps_append, seps_field, seps_tail, List.length_cons]
    omega

theorem params_subParams : ∀ ps : List Nat, Ref.params ps = Stream.subParams (ps.map (·, false))
  | [] => rfl
  | [n] => by simp [Ref.params, Stream.subParams]
  | n :: m :: ns => by
    have ih := params_subParams (m :: ns)
    simp only [Ref.params] at ih ⊢
    rw [ih]
    simp [Stream.subParams]

/-- What the terminal reads in a private marker, fields as linger writes them and intermediate
bytes, at most 30 fields: that marker and those intermediate bytes, in a sequence it acts on. -/
theorem read_fields {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F)
    {fs : List (Option Nat × Bool)} (hq : fs.length ≤ 30) {is : Bytes}
    (hi : ∀ x ∈ is, 0x20 ≤ x ∧ x ≤ 0x2F) :
    (Stream.Csi.read (m.toList ++ Stream.subFields fs ++ is)).marker = m ∧
      (Stream.Csi.read (m.toList ++ Stream.subFields fs ++ is)).inters = is ∧
      (Stream.Csi.read (m.toList ++ Stream.subFields fs ++ is)).ignored = false := by
  have hs := seps_subFields fs
  have hl0 := fold_len (Stream.subFields fs) { marker := m }
  obtain ⟨m1, i1, g1⟩ :=
    fold_params (Stream.subFields fs) { marker := m } (subFields_bytes fs) rfl rfl
      (by
        show 0 + _ ≤ 29; omega)
  simp only [Stream.Csi.read]
  rw [List.foldl_append, List.foldl_append, fold_marker hm, fold_inters is _ hi]
  generalize (Stream.subFields fs).foldl Stream.Csi.Collect.step { marker := m } =
    d at m1 i1 g1 hl0 ⊢
  have hl : d.params.length < 30 := by
    have : ({ marker := m } : Stream.Csi.Collect).params.length = 0 := rfl
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [close_marker]
    exact m1
  · rw [close_inters]
    show d.inters ++ is = is
    rw [i1]
    rfl
  · rw [close_ignored (c := { d with inters := d.inters ++ is }) hl]
    exact g1

/-- What the terminal reads in a private marker, parameters as linger writes them and
intermediate bytes, at most 30 parameters: that marker and those intermediate bytes, in a sequence
it acts on. -/
theorem read_spelled {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) {qs : List (Nat × Bool)}
    (hq : qs.length ≤ 30) {is : Bytes} (hi : ∀ x ∈ is, 0x20 ≤ x ∧ x ≤ 0x2F) :
    (Stream.Csi.read (m.toList ++ Stream.subParams qs ++ is)).marker = m ∧
      (Stream.Csi.read (m.toList ++ Stream.subParams qs ++ is)).inters = is ∧
      (Stream.Csi.read (m.toList ++ Stream.subParams qs ++ is)).ignored = false := by
  rw [← subFields_some]
  exact read_fields hm (by simpa using hq) hi

/-- What the terminal reads in what linger writes for what it read (`Stream.Csi.spelling`): the
same private marker and intermediate bytes, in a sequence it acts on. -/
theorem read_spelling (body : Bytes) :
    (Stream.Csi.read (Stream.Csi.read body).spelling).marker = (Stream.Csi.read body).marker ∧
      (Stream.Csi.read (Stream.Csi.read body).spelling).inters = (Stream.Csi.read body).inters ∧
      (Stream.Csi.read (Stream.Csi.read body).spelling).ignored = false :=
  read_spelled (kept_read body).1 (read_capped body).1 (kept_read body).2

/-- What the terminal reads in a control sequence its numbers write (`Stream.Token.csi`): its
private marker, no intermediate byte, in a sequence it acts on. -/
theorem read_csi {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) {ps : List Nat}
    (hl : ps.length ≤ 30) :
    (Stream.Csi.read (m.toList ++ Ref.params ps)).marker = m ∧
      (Stream.Csi.read (m.toList ++ Ref.params ps)).inters = [] ∧
      (Stream.Csi.read (m.toList ++ Ref.params ps)).ignored = false := by
  have h := read_spelled hm (qs := ps.map (·, false)) (by simpa using hl) (is := []) (by simp)
  rwa [List.append_nil, ← params_subParams] at h

/-- The collector after a number's decimal digits, from one that reads no parameter, in a
sequence it acts on: the number, saturating at 65535, read since the last separator. -/
theorem fold_dec (marker : Option UInt8) (params : List (Nat × Bool)) (curSub haveCur : Bool)
    (n : Nat) :
    (Ref.dec n).foldl Stream.Csi.Collect.step
        { marker := marker, params := params, cur := 0, curSub := curSub, haveCur := haveCur } =
      { marker := marker, params := params, cur := min n 65535, curSub := curSub,
        haveCur := true } := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Conform.dec_unfold n]
    by_cases hn : n < 10
    · rw [ite_eq_left hn, List.foldl_cons, List.foldl_nil]
      have h8 : (UInt8.ofNat (0x30 + n)).toNat = 0x30 + n := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hd : 0x30 ≤ UInt8.ofNat (0x30 + n) ∧ UInt8.ofNat (0x30 + n) ≤ 0x39 := by
        simp only [UInt8.le_iff_toNat_le, h8, UInt8.reduceToNat]; omega
      unfold Stream.Csi.Collect.step
      dsimp only
      rw [ite_eq_left hd, h8]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel_left, Bool.false_or,
        List.isEmpty_nil, Bool.not_true]
    · rw [ite_eq_right hn, List.foldl_append, ih (n / 10) (by omega), List.foldl_cons,
        List.foldl_nil]
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
      have h8 : (UInt8.ofNat (0x30 + n % 10)).toNat = 0x30 + n % 10 := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hd : 0x30 ≤ UInt8.ofNat (0x30 + n % 10) ∧ UInt8.ofNat (0x30 + n % 10) ≤ 0x39 := by
        simp only [UInt8.le_iff_toNat_le, h8, UInt8.reduceToNat]; omega
      unfold Stream.Csi.Collect.step
      dsimp only
      rw [ite_eq_left hd, h8]
      simp only [Nat.add_sub_cancel_left, Bool.false_or, List.isEmpty_nil, Bool.not_true,
        Stream.Csi.Collect.mk.injEq, true_and, and_true]
      omega

/-- The collector after parameters as linger writes them (`Ref.params`) and the final byte, from
one that holds the parameters `acc` and reads none, in a sequence it acts on: `acc` and those
parameters, none a sub-parameter, when they are at most 30 in all and each at most 65535. -/
theorem close_params (marker : Option UInt8) :
    ∀ (n : Nat) (ns : List Nat) (acc : List (Nat × Bool)),
      acc.length + ns.length < 30 →
        n ≤ 65535 →
        (∀ k ∈ ns, k ≤ 65535) →
        ((Ref.params (n :: ns)).foldl Stream.Csi.Collect.step
              { marker := marker, params := acc }).close.params =
          acc ++ (n :: ns).map (·, false)
  | n, [], acc, hl, hn, _ => by
    rw [show Ref.params [n] = Ref.dec n from rfl]
    rw [fold_dec marker acc false false n]
    have hl' : ¬30 ≤ acc.length := by
      simp only [List.length_nil, Nat.add_zero] at hl; omega
    unfold Stream.Csi.Collect.close
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right hl']
    simp only [List.map_cons, List.map_nil]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  | n, k :: ks, acc, hl, hn, hks => by
    rw [show Ref.params (n :: k :: ks) = Ref.dec n ++ [0x3B] ++ Ref.params (k :: ks) from rfl,
      List.foldl_append, List.foldl_append, fold_dec marker acc false false n]
    have hl' : ¬30 ≤ acc.length := by
      simp only [List.length_cons] at hl; omega
    have hs :
      [(0x3B : UInt8)].foldl Stream.Csi.Collect.step
          { marker := marker, params := acc, cur := min n 65535, curSub := false,
            haveCur := true } =
        { marker := marker, params := acc ++ [(n, false)] } := by
      rw [List.foldl_cons, List.foldl_nil]
      unfold Stream.Csi.Collect.step Stream.Csi.Collect.push
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hl']
      simp only [Bool.false_or, List.isEmpty_nil, Bool.not_true, Nat.min_eq_left hn]
    rw [hs,
      close_params marker k ks (acc ++ [(n, false)])
        (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega)
        (hks k List.mem_cons_self) fun x hx => hks x (List.mem_cons_of_mem k hx)]
    simp

/-- What the terminal reads in a control sequence its numbers write (`Stream.Token.csi`): its
parameters, none a sub-parameter, when they are at most 30, each at most 65535. -/
theorem read_params {m : Option UInt8} (hm : ∀ x ∈ m, 0x3C ≤ x ∧ x ≤ 0x3F) {ps : List Nat}
    (hl : ps.length ≤ 30) (hv : ∀ n ∈ ps, n ≤ 65535) :
    (Stream.Csi.read (m.toList ++ Ref.params ps)).params = ps.map (·, false) := by
  show ((m.toList ++ Ref.params ps).foldl Stream.Csi.Collect.step {}).close.params = _
  rw [List.foldl_append, fold_marker hm]
  cases ps with
  | nil => rfl
  | cons n ns =>
    exact
      close_params m n ns []
        (by
          simp only [List.length_cons] at hl; simp; omega)
        (hv n List.mem_cons_self) fun k hk => hv k (List.mem_cons_of_mem n hk)

/-! ## Requests among long control sequences and REP -/

/-- No request the terminal answers with nothing ends with `b`. -/
theorem asks_rep (c : Stream.Csi) : c.asks 0x62 = false := by
  unfold Stream.Csi.asks
  split <;> simp_all

/-- No request the terminal answers with nothing has more than one intermediate byte. -/
theorem asks_inters {c : Stream.Csi} (h : 2 ≤ c.inters.length) (f : UInt8) : c.asks f = false := by
  unfold Stream.Csi.asks
  split <;> simp_all

/-- DECRQM ends with `p`, so that no REP is one… -/
theorem modeAsked_rep (c : Stream.Csi) : c.modeAsked 0x62 = false := by
  unfold Stream.Csi.modeAsked
  cases c.ignored <;> rfl

/-- …and has one intermediate byte. -/
theorem modeAsked_inters {c : Stream.Csi} (h : 2 ≤ c.inters.length) (f : UInt8) :
    c.modeAsked f = false := by
  have hne : (c.inters == [0x24]) = false := by
    refine Bool.eq_false_iff.mpr fun h' => ?_
    rw [beq_iff_eq.mp h'] at h
    simp at h
  unfold Stream.Csi.modeAsked
  rw [hne]
  simp

/-- A long control sequence with more than one intermediate byte is one no terminal acts on. -/
theorem longVerdict_inters (body : Bytes) (f : UInt8)
    (h : 2 ≤ (Stream.Csi.read body).inters.length) :
    Stream.longVerdict (Stream.Csi.read body) f = .withheld := by
  have hw : Stream.csiVerdict (Stream.Csi.read body).spelling f = .withheld :=
    csiVerdict_inters f
      (by
        rw [(read_spelling body).2.1]; exact h)
  unfold Stream.longVerdict
  rw [hw]
  split <;> simp [Stream.Verdict.written]

theorem repShaped_spelling (body : Bytes) :
    repShaped (Stream.Csi.read (Stream.Csi.read body).spelling) =
      ((Stream.Csi.read body).marker.isNone && (Stream.Csi.read body).inters.isEmpty) := by
  obtain ⟨h1, h2, h3⟩ := read_spelling body
  simp [repShaped, h1, h2, h3]

/-- A long control sequence is REP exactly when its final byte is `b` and it may be REP
(`repShaped`), as a short one is (`csiVerdict_repeated`). -/
theorem longVerdict_rep (body : Bytes) (f : UInt8) :
    Stream.longVerdict (Stream.Csi.read body) f = .repeated ↔
      f = 0x62 ∧ repShaped (Stream.Csi.read body) = true := by
  rw [longVerdict_repeated, csiVerdict_repeated, repShaped_spelling]
  unfold repShaped
  generalize (Stream.Csi.read body).ignored = g
  cases g <;> simp

/-- REP is no request `csiRequests` lists. -/
theorem rep_unlisted_bytes (body : Bytes) :
    Stream.csiRequests.contains ([0x1B, 0x5B] ++ body ++ [0x62]) = false := by
  have hl : ∀ r ∈ Stream.csiRequests, r.getLast? ≠ some 0x62 := by decide
  have hn : ([0x1B, 0x5B] ++ body ++ [0x62] : Bytes) ∉ Stream.csiRequests := fun hm =>
    hl _ hm List.getLast?_concat
  simpa using hn

/-- No REP is a request the terminal owns. -/
theorem csiOwned_rep (body : Bytes) : Stream.csiOwned body 0x62 = false := by
  unfold Stream.csiOwned
  simp only [rep_unlisted_bytes, asks_rep, modeAsked_rep, Bool.or_false]

/-- A sequence longer than every request `csiRequests` lists is none of them. -/
theorem long_unlisted {bs : Bytes} (h : 5 < bs.length) :
    Stream.csiRequests.contains bs = false := by
  have hl : ∀ r ∈ Stream.csiRequests, r.length ≤ 5 := by decide
  have hn : bs ∉ Stream.csiRequests := fun hm => absurd (hl _ hm) (by omega)
  simpa using hn

/-! ## How long what linger writes for a control sequence is -/

theorem dec_length_le : ∀ (k n : Nat), n < 10 ^ (k + 1) → (Ref.dec n).length ≤ k + 1
  | 0, n, h => by
    rw [Vt.Conform.dec_unfold]
    simp at h
    simp [h]
  | k + 1, n, h => by
    rw [Vt.Conform.dec_unfold]
    split
    · simp
    · have hq : n / 10 < 10 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        rw [Nat.pow_succ] at h
        exact h
      have := dec_length_le k (n / 10) hq
      simp only [List.length_append, List.length_singleton]
      omega

theorem params_length_le :
    ∀ ps : List Nat, (∀ n ∈ ps, n ≤ 65535) → (Ref.params ps).length ≤ 6 * ps.length
  | [], _ => by simp [Ref.params]
  | [n], h => by
    have hn : n < 10 ^ (4 + 1) := Nat.lt_of_le_of_lt (h n (by simp)) (by decide)
    have := dec_length_le 4 n hn
    simp only [Ref.params, List.length_singleton]
    omega
  | n :: m :: ns, h => by
    have hn : n < 10 ^ (4 + 1) := Nat.lt_of_le_of_lt (h n (by simp)) (by decide)
    have h1 := dec_length_le 4 n hn
    have h2 := params_length_le (m :: ns) (fun x hx => h x (by simp [hx]))
    simp only [Ref.params, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
    omega

theorem dec_five {n : Nat} (h : n ≤ 65535) : (Ref.dec n).length ≤ 5 :=
  dec_length_le 4 n (Nat.lt_of_le_of_lt h (by decide))

theorem field_len {o : Option Nat} (h : ∀ n ∈ o, n ≤ 65535) : (o.elim [] Ref.dec).length ≤ 5 := by
  cases o with
  | none => simp
  | some n => exact dec_five (h n rfl)

theorem tail_len :
    ∀ rest : List (Option Nat × Bool),
      (∀ p ∈ rest, ∀ n ∈ p.1, n ≤ 65535) →
        (rest.flatMap fun p =>
              [if p.2 then (0x3A : UInt8) else 0x3B] ++ p.1.elim [] Ref.dec).length ≤
          6 * rest.length
  | [], _ => by simp
  | p :: rest, h => by
    have h1 := field_len (h p List.mem_cons_self)
    have h2 := tail_len rest fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_singleton,
      List.length_cons]
    omega

theorem subFields_len (fs : List (Option Nat × Bool)) (h : ∀ p ∈ fs, ∀ n ∈ p.1, n ≤ 65535) :
    (Stream.subFields fs).length ≤ 6 * fs.length := by
  cases fs with
  | nil => simp [Stream.subFields]
  | cons p rest =>
    obtain ⟨o, s⟩ := p
    have h1 := field_len (o := o) (h (o, s) List.mem_cons_self)
    have h2 := tail_len rest fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [Stream.subFields]
    rw [List.length_append, List.length_cons]
    omega

theorem subParams_len (qs : List (Nat × Bool)) (h : ∀ p ∈ qs, p.1 ≤ 65535) :
    (Stream.subParams qs).length ≤ 6 * qs.length := by
  have :=
    subFields_len (qs.map fun p => (some p.1, p.2)) fun p hp n hn => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simp only [Option.mem_def, Option.some.injEq] at hn
      subst hn
      exact h q hq
  rwa [subFields_some, List.length_map] at this

theorem spelling_len (c : Stream.Csi) (hl : c.params.length ≤ 30)
    (hv : ∀ p ∈ c.params, p.1 ≤ 65535) : c.spelling.length ≤ 181 + c.inters.length := by
  have h1 := subParams_len c.params hv
  have h2 : c.marker.toList.length ≤ 1 := by cases c.marker <;> simp
  simp only [Stream.Csi.spelling, List.length_append]
  omega

/-- Parameters, at most `k` of them, each at most 65535. -/
def Fits (qs : List (Nat × Bool)) (k : Nat) : Prop := qs.length ≤ k ∧ ∀ q ∈ qs, q.1 ≤ 65535

theorem fits_append {a b : List (Nat × Bool)} {j k : Nat} (ha : Fits a j) (hb : Fits b k) :
    Fits (a ++ b) (j + k) :=
  ⟨by
    rw [List.length_append]; exact Nat.add_le_add ha.1 hb.1, fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact ha.2 q hq
    · exact hb.2 q hq⟩

theorem fits_mono {a : List (Nat × Bool)} {j k : Nat} (ha : Fits a j) (h : j ≤ k) : Fits a k :=
  ⟨Nat.le_trans ha.1 h, ha.2⟩

theorem u8_le (x : UInt8) : x.toNat ≤ 65535 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (UInt8.toNat_lt x) (by decide))

theorem sgr_params_le (a : Ref.Sgr) : ∀ n ∈ a.params, n ≤ 65535 := by
  cases a with
  | fg8 i =>
    have := i.isLt
    simp only [Ref.Sgr.params, List.mem_singleton, forall_eq]
    omega
  | bg8 i =>
    have := i.isLt
    simp only [Ref.Sgr.params, List.mem_singleton, forall_eq]
    omega
  | fg256 i => simp [Ref.Sgr.params, u8_le]
  | bg256 i => simp [Ref.Sgr.params, u8_le]
  | fgRgb r g b => simp [Ref.Sgr.params, u8_le]
  | bgRgb r g b => simp [Ref.Sgr.params, u8_le]
  | _ => simp [Ref.Sgr.params]

theorem fits_ref (a : Ref.Sgr) : Fits (Stream.SgrEntry.ref a).params a.params.length :=
  ⟨by simp [Stream.SgrEntry.params], fun q hq => by
    simp only [Stream.SgrEntry.params, List.mem_map] at hq
    obtain ⟨n, hn, rfl⟩ := hq
    exact sgr_params_le a n hn⟩

theorem fits_self {qs : List (Nat × Bool)} (h : ∀ q ∈ qs, q.1 ≤ 65535) : Fits qs qs.length :=
  ⟨Nat.le_refl _, h⟩

theorem sgrCode_fits {n : Nat} (h : n ≤ 65535) :
    Fits ((Stream.sgrCode n).flatMap Stream.SgrEntry.params) 1 := by
  unfold Stream.sgrCode
  repeat' split
  all_goals simp [Fits, Stream.SgrEntry.params, Ref.Sgr.params] <;> omega

theorem drop_le (l : List (Nat × Bool)) : (l.dropWhile fun p => p.2).length ≤ l.length :=
  (List.dropWhile_sublist _).length_le

/-- An SGR sequence's entries, as the terminal reads its parameters, take at most as many
parameters as it does, from the first that no colon introduces, each at most 65535 when its are. -/
theorem sgr_fits (ps : List (Nat × Bool)) :
    (∀ p ∈ ps, p.1 ≤ 65535) →
      Fits ((Stream.sgrEntries ps).flatMap Stream.SgrEntry.params)
        (ps.dropWhile fun p => p.2).length := by
  fun_induction Stream.sgrEntries ps
  case case1 | case10 =>
    intro; simp [Fits]
  case case2 fst rest ih =>
    intro h
    rw [List.dropWhile_cons_of_pos (by rfl)]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)
  case case3 r ih | case4 r ih | case5 r ih | case6 r _ ih | case7 r _
    ih =>
    intro h
    rw [List.flatMap_cons, List.dropWhile_cons_of_neg (by simp)]
    have := drop_le r
    refine fits_mono (fits_append (fits_ref _) (ih fun p hp => h p (by simp [hp]))) ?_
    split <;> simp [Ref.Sgr.params] <;> omega
  case case8 r _ _ _ ih | case9 r _ ih | case16 r _ _ _ _ _ _
    ih =>
    intro h
    rw [List.dropWhile_cons_of_neg (by simp)]
    have := drop_le r
    refine fits_mono (ih fun p hp => h p (by simp [hp])) ?_
    simp
    omega
  case case11 r _ ih | case12 r _ ih | case13 r _ ih | case14 r _ _ ih | case15 r _ _
    ih =>
    intro h
    rw [List.flatMap_cons, List.dropWhile_cons_of_neg (by simp)]
    have := drop_le r
    refine fits_mono (fits_append (fits_self fun q hq => ?_) (ih fun p hp => h p (by simp [hp]))) ?_
    · simp only [Stream.SgrEntry.params, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · simp only [Stream.SgrEntry.params, List.length_cons, List.length_nil]
      omega
  case case17 n rest _ _ ih =>
    intro h
    have hn : n ≤ 65535 := h (n, false) List.mem_cons_self
    have hr : ∀ p ∈ rest, p.1 ≤ 65535 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih' := ih hr
    have hd := drop_le rest
    have ht :=
      congrArg List.length
        (List.takeWhile_append_dropWhile (p := fun p : Nat × Bool => p.2) (l := rest))
    rw [List.length_append] at ht
    rw [List.flatMap_append, List.dropWhile_cons_of_neg (by simp)]
    rcases rest with _ | ⟨⟨k, _ | _⟩, tail⟩
    · exact fits_mono (fits_append (sgrCode_fits hn) ih') (by simp)
    · exact
        fits_mono (fits_append (sgrCode_fits hn) ih')
          (by
            simp at hd ⊢; omega)
    · dsimp only
      split
      · rename_i h4
        obtain ⟨rfl, -⟩ := h4
        have hA :
          Fits
            ([Stream.SgrEntry.departs
                    ((4, false) :: List.takeWhile (fun p => p.2) ((k, true) :: tail))].flatMap
              Stream.SgrEntry.params)
            (1 + (List.takeWhile (fun p => p.2) ((k, true) :: tail)).length) := by
          refine
            ⟨by
              simp [Stream.SgrEntry.params]; omega, fun q hq => ?_⟩
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Stream.SgrEntry.params,
            List.mem_cons] at hq
          rcases hq with rfl | hq
          · decide
          · exact hr q (List.takeWhile_subset _ hq)
        exact
          fits_mono (fits_append hA ih')
            (by
              simp only [List.length_cons] at ht ⊢; omega)
      · exact
          fits_mono
            (fits_append (k := (List.dropWhile (fun p => p.2) ((k, true) :: tail)).length) (j := 0)
              ⟨by simp, by simp⟩ ih')
            (by
              simp only [List.length_cons] at hd ⊢; omega)

theorem sgr_len {ps : List (Nat × Bool)} (h : ∀ p ∈ ps, p.1 ≤ 65535) :
    Fits ((Stream.sgrEntries ps).flatMap Stream.SgrEntry.params) ps.length :=
  fits_mono (sgr_fits ps h) (drop_le ps)

/-- An entry's fields with no colour space are its parameters. -/
theorem fields_false (e : Stream.SgrEntry) :
    e.fields false = e.params.map fun p => (some p.1, p.2) := by
  cases e <;> simp [Stream.SgrEntry.fields, Stream.SgrEntry.params]

/-- A field linger writes for an entry is one of its parameters or an empty colour space. -/
theorem fields_mem {e : Stream.SgrEntry} {space : Bool} {q : Option Nat × Bool}
    (h : q ∈ e.fields space) : q ∈ e.fields false ∨ q = (none, true) := by
  cases e with
  | ref a => exact .inl h
  | departs ps => exact .inl h
  | underlineRgb r g b =>
    cases space with
    | false => exact .inl h
    | true =>
      simp [Stream.SgrEntry.fields] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Stream.SgrEntry.fields]

theorem fields_vals {es : List Stream.SgrEntry}
    (h : ∀ p ∈ es.flatMap Stream.SgrEntry.params, p.1 ≤ 65535) (space : Bool) :
    ∀ q ∈ es.flatMap (Stream.SgrEntry.fields space), ∀ n ∈ q.1, n ≤ 65535 := by
  intro q hq n hn
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  rcases fields_mem hq with hq | rfl
  · rw [fields_false] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    simp only [Option.mem_def, Option.some.injEq] at hn
    subst hn
    exact h p (List.mem_flatMap.mpr ⟨e, he, hp⟩)
  · simp at hn

theorem fields_false_len :
    ∀ es : List Stream.SgrEntry,
      (es.flatMap (Stream.SgrEntry.fields false)).length =
        (es.flatMap Stream.SgrEntry.params).length
  | [] => rfl
  | e :: es => by
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, fields_false,
      List.length_map, fields_false_len es]

/-- What linger writes for entries whose parameters are at most 30, each at most 65535: at most
180 bytes, in at most 30 fields. -/
theorem written_len {es : List Stream.SgrEntry} (h : Fits (es.flatMap Stream.SgrEntry.params) 30) :
    (es.flatMap
            (Stream.SgrEntry.fields
              (decide ((es.flatMap (Stream.SgrEntry.fields true)).length ≤ 30)))).length ≤
        30 ∧
      (Stream.subFields
            (es.flatMap
              (Stream.SgrEntry.fields
                (decide ((es.flatMap (Stream.SgrEntry.fields true)).length ≤ 30))))).length ≤
        180 := by
  have hf :
    (es.flatMap
          (Stream.SgrEntry.fields
            (decide ((es.flatMap (Stream.SgrEntry.fields true)).length ≤ 30)))).length ≤
      30 := by
    by_cases hs : (es.flatMap (Stream.SgrEntry.fields true)).length ≤ 30
    · rw [decide_eq_true hs]
      exact hs
    · rw [decide_eq_false hs, fields_false_len]
      exact h.1
  have :=
    subFields_len _
      (fields_vals h.2 (decide ((es.flatMap (Stream.SgrEntry.fields true)).length ≤ 30)))
  exact ⟨hf, by omega⟩

/-! ## How long a control sequence rewritten is -/

theorem eraseSaved_eq : Ref.eraseSaved = [0x1B, 0x5B, 0x33, 0x4A] := by
  rw [Ref.eraseSaved, Ref.csi]
  simp only [Ref.params]
  rw [Conform.dec_unfold, ite_eq_left (by decide)]
  decide

theorem modes_rewrites {priv on : Bool} {ns : List Nat} {final : UInt8} {b : Bytes}
    (h : Stream.modesVerdict priv on ns final = .rewrites b) :
    ∃ kept : List Nat,
      kept ≠ [] ∧
        kept.length < ns.length ∧
        (∀ n ∈ kept, n ∈ ns) ∧
        b = [0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++ Ref.params kept ++ [final] := by
  unfold Stream.modesVerdict at h
  dsimp only at h
  repeat' split at h
  all_goals try (cases h; done)
  · rename_i hp hk hl
    subst hp
    exact
      ⟨_, hk, Nat.lt_of_le_of_ne (List.length_filter_le _ _) hl, fun n hn =>
        (List.mem_filter.mp hn).1, (Stream.Verdict.rewrites.inj h).symm⟩
  · rename_i hp hk hl
    rw [Bool.not_eq_true] at hp
    subst hp
    exact
      ⟨_, hk, Nat.lt_of_le_of_ne (List.length_filter_le _ _) hl, fun n hn =>
        (List.mem_filter.mp hn).1, (Stream.Verdict.rewrites.inj h).symm⟩

theorem modesVerdict_len {priv on : Bool} {ns : List Nat} {final : UInt8} {b : Bytes}
    (hl : ns.length ≤ 30) (hv : ∀ n ∈ ns, n ≤ 65535)
    (h : Stream.modesVerdict priv on ns final = .rewrites b) : b.length ≤ 184 := by
  obtain ⟨kept, -, hlt, hm, rfl⟩ := modes_rewrites h
  have hk := params_length_le kept fun n hn => hv n (hm n hn)
  cases priv <;> simp <;> omega

theorem sgrVerdict_len {body : Bytes} {ps : List (Nat × Bool)} (hv : ∀ p ∈ ps, p.1 ≤ 65535)
    (hl : ps.length ≤ 30) {b : Bytes} (h : Stream.sgrVerdict body ps = .rewrites b) :
    b.length ≤ 183 := by
  unfold Stream.sgrVerdict at h
  dsimp only at h
  repeat' split at h
  all_goals try (cases h; done)
  injection h with h
  subst h
  have := (written_len (fits_mono (sgr_len hv) hl)).2
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem plainVerdict_len {body : Bytes} {ps : List (Nat × Bool)} {f : UInt8} {b : Bytes}
    (hl : ps.length ≤ 30) (hv : ∀ p ∈ ps, p.1 ≤ 65535) (h6 : f ≠ 0x6D)
    (h : Stream.plainVerdict body ps f = .rewrites b) : b.length ≤ 184 := by
  have hl' : (ps.map fun p => p.1).length ≤ 30 := by
    rw [List.length_map]; exact hl
  have hv' : ∀ n ∈ ps.map (fun p => p.1), n ≤ 65535 := fun n hn => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact hv p hp
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals try (cases h; done)
  all_goals try (split at h <;> cases h; done)
  · repeat' split at h
    all_goals try (cases h; done)
    injection h with h
    subst h
    rw [eraseSaved_eq]
    decide
  · exact modesVerdict_len hl' hv' h
  · exact modesVerdict_len hl' hv' h
  · exact absurd rfl h6
  · split at h
    · injection h with h
      subst h
      have h0 : (ps.map fun p => p.1).getD 0 0 ≤ 65535 := by
        cases ps with
        | nil => simp
        | cons p ps => simpa using hv p List.mem_cons_self
      split
      · decide
      · have := dec_five h0
        simp only [Ref.csi, Ref.params, List.length_append, List.length_cons, List.length_nil]
        omega
    · cases h
  · split at h
    · cases h
    · injection h with h
      subst h
      decide

/-- Sequences each a set or reset of a DEC private mode whose number xterm reads, or the keypad's
mode: what `Stream.decModes` adds to the modes it keeps. -/
def Sets (L : List Ref.Seq) : Prop :=
  ∀ s ∈ L, (∃ m o, s = .set m o ∧ m.number ≤ 65535) ∨ ∃ o, s = .keypad o

theorem sets_append {L M : List Ref.Seq} (hL : Sets L) (hM : Sets M) : Sets (L ++ M) := by
  intro s hs
  rcases List.mem_append.1 hs with h | h
  · exact hL s h
  · exact hM s h

theorem sets_nil : Sets [] := fun _ h => nomatch h

theorem sets_mouseOff : Sets Ref.mouseOff := by
  intro s hs
  simp only [Ref.mouseOff, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨_, _, rfl, by decide⟩

theorem sets_mouseTo (p : Nat) : Sets (Ref.mouseTo p) := by
  unfold Ref.mouseTo
  refine sets_append sets_mouseOff ?_
  split
  · rename_i hp
    intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    exact
      .inl
        ⟨_, _, rfl, by
          simp only [Ref.Mode.number]; omega⟩
  · exact sets_nil

theorem sets_encodingOff : Sets Ref.encodingOff := by
  intro s hs
  simp only [Ref.encodingOff, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact .inl ⟨_, _, rfl, by decide⟩

theorem sets_encodingTo (e : Encoding) : Sets (Ref.encodingTo e) := by
  unfold Ref.encodingTo
  refine sets_append sets_encodingOff ?_
  split
  · exact sets_nil
  · intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    exact .inl ⟨_, _, rfl, by cases e <;> decide⟩

theorem sets_bytes {L : List Ref.Seq} (hL : Sets L) {s : Ref.Seq} (hs : s ∈ L) :
    ∃ t, s.bytes = 0x1B :: t ∧ t.length ≤ 8 := by
  rcases hL s hs with ⟨m, o, rfl, hm⟩ | ⟨o, rfl⟩
  · refine ⟨[0x5B, 0x3F] ++ Ref.dec m.number ++ [if o then 0x68 else 0x6C], rfl, ?_⟩
    have := dec_length_le 4 m.number (Nat.lt_of_le_of_lt hm (by decide))
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · exact ⟨[if o then 0x3D else 0x3E], rfl, by simp⟩

theorem ite3_rewrites {c1 c2 : Prop} [Decidable c1] [Decidable c2] {R : Stream.Restate}
    {B : Stream.Verdict} {X b : Bytes}
    (h : (if c1 then Stream.Verdict.restates R else if c2 then B else .rewrites X) = .rewrites b) :
    B = .rewrites b ∨ ¬c2 ∧ X = b := by
  split at h
  · cases h
  · split at h
    · exact .inl h
    · rename_i hc
      exact .inr ⟨hc, Stream.Verdict.rewrites.inj h⟩

/-- Bytes followed by sequences of `Sets`, at least one: at most 100 bytes, or with an ESC past
the first byte. -/
theorem sets_tail {head : Bytes} {L : List Ref.Seq} (hL : Sets L) (hne : L ≠ []) :
    (head ++ L.flatMap Ref.Seq.bytes).length ≤ 100 ∨
      0x1B ∈ (head ++ L.flatMap Ref.Seq.bytes).tail := by
  obtain ⟨s, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨t, hst, htl⟩ := sets_bytes hL List.mem_cons_self
  rw [List.flatMap_cons, hst]
  cases head with
  | cons x hs => exact .inr (by simp)
  | nil =>
    cases rest with
    | nil =>
      refine .inl ?_
      simp only [List.flatMap_nil, List.append_nil, List.nil_append, List.length_cons]
      omega
    | cons s'
      rest' =>
      obtain ⟨t', hst', -⟩ := sets_bytes hL (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.flatMap_cons, hst']
      exact .inr (by simp)

/-- What clients are shown for a DEC private mode set or reset rewritten: at most 184 bytes, or
more than one sequence, with an ESC past the first byte. -/
theorem decModes_len {on : Bool} {ns : List Nat} {final : UInt8} {b : Bytes} (hl : ns.length ≤ 30)
    (hv : ∀ n ∈ ns, n ≤ 65535) (h : Stream.decModes on ns final = .rewrites b) :
    b.length ≤ 184 ∨ 0x1B ∈ b.tail := by
  unfold Stream.decModes at h
  dsimp only at h
  rcases ite3_rewrites h with h | ⟨hne, rfl⟩
  · exact .inl (modesVerdict_len hl hv h)
  refine (sets_tail (sets_append (sets_append ?_ ?_) ?_) hne).imp_left fun h => by omega
  · split
    · split
      · exact sets_mouseTo _
      · exact sets_nil
    · split
      · exact sets_mouseOff
      · exact sets_nil
  · split
    · intro s hs
      rw [List.mem_singleton] at hs
      exact .inr ⟨_, hs⟩
    · exact sets_nil
  · split
    · split
      · exact sets_encodingTo _
      · exact sets_nil
    · exact sets_nil

theorem decVerdict_len {vs : List Nat} {f : UInt8} {b : Bytes} (hl : vs.length ≤ 30)
    (hv : ∀ n ∈ vs, n ≤ 65535) (h : Stream.decVerdict vs f = .rewrites b) :
    b.length ≤ 184 ∨ 0x1B ∈ b.tail := by
  unfold Stream.decVerdict at h
  dsimp only at h
  split at h
  all_goals try (cases h; done)
  · exact decModes_len hl hv h
  · exact decModes_len hl hv h
  · refine .inl ?_
    repeat' split at h
    all_goals try (cases h; done)
    injection h with h
    subst h
    rw [eraseSaved_eq]
    decide
  · split at h <;> cases h

theorem ite_written {p : Bool} {R : Stream.Verdict} {X b : Bytes}
    (h : (if (p && R.written) = true then Stream.Verdict.rewrites X else R) = .rewrites b) :
    (R.written = true ∧ X = b) ∨ R = .rewrites b := by
  split at h
  · rename_i hp
    exact .inl ⟨((Bool.and_eq_true _ _).mp hp).2, Stream.Verdict.rewrites.inj h⟩
  · exact .inr h

/-- What the mediator writes for DECSCUSR 7: the shape 0, then the cursor steady. -/
theorem seven_bytes :
    (Ref.Seq.shape 0).bytes ++ (Ref.Seq.set .blink false).bytes =
      [0x1B, 0x5B, 0x30, 0x20, 0x71, 0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C] := by
  decide +kernel

/-- The control sequences with an intermediate byte the mediator rewrites, DECSCUSR's: of a shape
the model reads, written with no parameter or several, as that shape alone, and of 7, as the shape
0 and the cursor steady. -/
theorem interVerdict_rewrites {vs : List Nat} {m : Option UInt8} {i f : UInt8} {b : Bytes}
    (h : Stream.interVerdict vs m i f = .rewrites b) :
    m = none ∧
      i = 0x20 ∧
      f = 0x71 ∧
      ((∃ k : Fin 7, vs.getD 0 0 = k.val ∧ vs.length ≠ 1 ∧ b = (Ref.Seq.shape k).bytes) ∨
        vs.getD 0 0 = 7 ∧ b = (Ref.Seq.shape 0).bytes ++ (Ref.Seq.set .blink false).bytes) := by
  unfold Stream.interVerdict at h
  split at h
  · split at h
    · rename_i hlt
      split at h
      · cases h
      · rename_i hlen
        injection h with h
        exact ⟨rfl, rfl, rfl, .inl ⟨⟨_, hlt⟩, rfl, hlen, h.symm⟩⟩
    · split at h
      · injection h with h
        exact ⟨rfl, rfl, rfl, .inr ⟨by assumption, h.symm⟩⟩
      · cases h
  · cases h
  · cases h

/-- What the mediator writes for DECSCUSR of a shape the model reads: five bytes, none raised, the
shape's digit and the intermediate byte between `CSI` and the final byte. -/
theorem shape_bytes (k : Fin 7) :
    (Ref.Seq.shape k).bytes.length = 5 ∧
      (∀ x ∈ (Ref.Seq.shape k).bytes, x < 0x80) ∧
      (Ref.Seq.shape k).bytes = [0x1B, 0x5B] ++ (Ref.dec k.val ++ [0x20]) ++ [0x71] := by
  revert k
  decide +kernel

/-- The terminal reads the bytes between `CSI` and the final byte of a shape's DECSCUSR as one
parameter, the shape. -/
theorem shape_read (k : Fin 7) : (Stream.Csi.read (Ref.dec k.val ++ [0x20])).values = [k.val] := by
  revert k
  decide +kernel

/-- What clients are shown for a control sequence rewritten, whatever its bytes: at most 185
bytes, or more than one sequence, with an ESC past the first byte. -/
theorem csiVerdict_len (body : Bytes) (f : UInt8) {b : Bytes}
    (h : Stream.csiVerdict body f = .rewrites b) : b.length ≤ 185 ∨ 0x1B ∈ b.tail := by
  have hcap := read_capped body
  unfold Stream.csiVerdict at h
  dsimp only at h
  generalize Stream.Csi.read body = c at h hcap
  obtain ⟨hl, hv⟩ := hcap
  have hvl : c.values.length ≤ 30 := by
    rw [Stream.Csi.values, List.length_map]; exact hl
  have hvv : ∀ n ∈ c.values, n ≤ 65535 := fun n hn => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact hv p hp
  have hfl : (c.params.map fun p => (p.1, false)).length ≤ 30 := by
    rw [List.length_map]; exact hl
  have hfv : ∀ q ∈ c.params.map (fun p => (p.1, false)), q.1 ≤ 65535 := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact hv p hp
  split at h
  · cases h
  split at h
  · exact .inl (Nat.le_trans (sgrVerdict_len hv hl h) (by decide))
  rename_i hs
  rcases ite_written h with ⟨hw, rfl⟩ | h
  · refine .inl ?_
    have hi : c.inters.length ≤ 1 := by split at hw <;> simp_all [Stream.Verdict.written]
    have hp := params_length_le c.values hvv
    have hm : c.marker.toList.length ≤ 1 := by cases c.marker <;> simp
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  split at h
  · rename_i hm hi
    exact .inl (Nat.le_trans (plainVerdict_len hfl hfv (fun h6 => hs ⟨hm, hi, h6⟩) h) (by decide))
  · exact (decVerdict_len hvl hvv h).imp_left fun h => Nat.le_trans h (by decide)
  · obtain ⟨-, -, -, ⟨k, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := interVerdict_rewrites h
    · rw [(shape_bytes k).1]
      exact .inl (by decide)
    · rw [seven_bytes]
      exact .inl (by decide)
  · cases h

/-- What clients are shown for a long control sequence rewritten: at most 185 bytes, or more than
one sequence, with an ESC past the first byte. -/
theorem longVerdict_len (body : Bytes) (f : UInt8) {b : Bytes}
    (h : Stream.longVerdict (Stream.Csi.read body) f = .rewrites b) :
    b.length ≤ 185 ∨ 0x1B ∈ b.tail := by
  unfold Stream.longVerdict at h
  split at h
  · cases h
  split at h
  · rename_i hw
    injection h with h
    subst h
    refine .inl ?_
    have hi : (Stream.Csi.read body).inters.length ≤ 1 := by
      refine Nat.le_of_not_lt fun hn => ?_
      rw [csiVerdict_inters f
          (by
            rw [(read_spelling body).2.1]; omega)] at hw
      exact absurd hw (by decide)
    obtain ⟨hl, hv⟩ := read_capped body
    have := spelling_len _ hl hv
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · exact csiVerdict_len _ f h

/-! ## Restated control sequences -/

/-- Bytes with an ESC past the first are no control sequence with no ESC between its `ESC [` and
its final byte, which is no ESC. -/
theorem tail_esc_ne {b body : Bytes} {final : UInt8} (hb : (0x1B : UInt8) ∈ b.tail)
    (hesc : ∀ x ∈ body, x ≠ 0x1B) (hfe : final ≠ 0x1B) : b ≠ [0x1B, 0x5B] ++ body ++ [final] := by
  rintro rfl
  have h : (0x1B : UInt8) ∈ [0x5B] ++ body ++ [final] := hb
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact absurd (List.mem_singleton.mp h) (by decide)
    · exact hesc _ h rfl
  · exact hfe (List.mem_singleton.mp h).symm

/-- Sequences of `Sets` are written in bytes none raised and none `r`, XTRESTORE's final byte. -/
theorem sets_byte {L : List Ref.Seq} (hL : Sets L) :
    ∀ x ∈ L.flatMap Ref.Seq.bytes, x < 0x80 ∧ x ≠ 0x72 := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
  rcases hL s hs with ⟨m, o, rfl, -⟩ | ⟨o, rfl⟩
  · change x ∈ [0x1B, 0x5B, 0x3F] ++ Ref.dec m.number ++ [if o then 0x68 else 0x6C] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (by decide : ∀ y ∈ ([0x1B, 0x5B, 0x3F] : Bytes), y < 0x80 ∧ y ≠ 0x72) x hx
      · obtain ⟨-, h2⟩ := dec_digit _ x hx
        refine ⟨UInt8.lt_of_le_of_lt h2 (by decide), ?_⟩
        rintro rfl
        exact absurd h2 (by decide)
    · rw [List.mem_singleton] at hx
      subst hx
      split <;> decide
  · change x ∈ [0x1B, if o then 0x3D else 0x3E] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rw [List.mem_singleton] at hx
      subst hx
      split <;> decide

/-- What XTRESTORE restores of a mode is sequences of `Sets`. -/
theorem sets_restoreSeqs (sl : Vt.Slots) (n : Nat) : Sets (Stream.restoreSeqs sl n) := by
  unfold Stream.restoreSeqs
  split
  all_goals
    first
    | exact sets_mouseTo _
    | exact sets_encodingTo _
    | exact sets_nil
    | ( intro s hs
        rw [List.mem_singleton] at hs
        subst hs
        first
        | exact .inr ⟨_, rfl⟩
        | exact .inl ⟨_, _, rfl, by decide⟩)

/-- XTRESTORE restated is shown as bytes none raised and none `r`. -/
theorem restore_byte (sl : Vt.Slots) (ns : List Nat) :
    ∀ x ∈ ns.flatMap (fun n => (Stream.restoreSeqs sl n).flatMap Ref.Seq.bytes),
      x < 0x80 ∧ x ≠ 0x72 := by
  intro x hx
  obtain ⟨n, -, hx⟩ := List.mem_flatMap.mp hx
  exact sets_byte (sets_restoreSeqs sl n) x hx

/-- No sequence, or at least two of `Sets`: what `Stream.decModes` adds for the mouse's protocols
and for its encodings. -/
def Several (L : List Ref.Seq) : Prop := L = [] ∨ Sets L ∧ 2 ≤ L.length

/-- No sequence, or the keypad's mode alone: what `Stream.decModes` adds for the keypad. -/
def Lone (L : List Ref.Seq) : Prop := L = [] ∨ ∃ o, L = [.keypad o]

theorem several_nil : Several [] := Or.inl rfl

theorem several_of {L : List Ref.Seq} (hL : Sets L) (h2 : 2 ≤ L.length) : Several L :=
  Or.inr ⟨hL, h2⟩

theorem mouseTo_len (p : Nat) : 5 ≤ (Ref.mouseTo p).length := by
  unfold Ref.mouseTo
  rw [List.length_append]
  have : Ref.mouseOff.length = 5 := rfl
  omega

theorem encodingTo_len (e : Encoding) : 4 ≤ (Ref.encodingTo e).length := by
  unfold Ref.encodingTo
  rw [List.length_append]
  have : Ref.encodingOff.length = 4 := rfl
  omega

/-- What `Stream.decModes` adds to the modes it keeps: sequences of `Sets`, none, at least two or
the keypad's mode alone. -/
theorem adds_kinds {M K E : List Ref.Seq} (hM : Several M) (hK : Lone K) (hE : Several E) :
    Sets (M ++ K ++ E) ∧
      (M ++ K ++ E = [] ∨ 2 ≤ (M ++ K ++ E).length ∨ ∃ o, M ++ K ++ E = [.keypad o]) := by
  have sM : Sets M := by
    rcases hM with rfl | ⟨h, -⟩
    · exact sets_nil
    · exact h
  have sK : Sets K := by
    rcases hK with rfl | ⟨o, rfl⟩
    · exact sets_nil
    · intro s hs
      exact .inr ⟨o, List.mem_singleton.mp hs⟩
  have sE : Sets E := by
    rcases hE with rfl | ⟨h, -⟩
    · exact sets_nil
    · exact h
  refine ⟨sets_append (sets_append sM sK) sE, ?_⟩
  rcases hM with rfl | ⟨-, hm⟩
  · rcases hK with rfl | ⟨o, rfl⟩
    · rcases hE with rfl | ⟨-, he⟩
      · exact .inl rfl
      · exact .inr (.inl he)
    · rcases hE with rfl | ⟨-, he⟩
      · exact .inr (.inr ⟨o, rfl⟩)
      · refine .inr (.inl ?_)
        rw [List.length_append, List.length_append, List.length_nil, List.length_singleton]
        omega
  · refine .inr (.inl ?_)
    rw [List.length_append, List.length_append]
    omega

/-- Bytes then sequences of `Sets`, at least two of them or the keypad's mode alone, are no
control sequence with no ESC between its `ESC [` and its final byte, which is no ESC. -/
theorem adds_ne {head : Bytes} {L : List Ref.Seq} (hL : Sets L)
    (hk : 2 ≤ L.length ∨ ∃ o, L = [.keypad o]) {body : Bytes} {final : UInt8}
    (hesc : ∀ x ∈ body, x ≠ 0x1B) (hfe : final ≠ 0x1B) :
    head ++ L.flatMap Ref.Seq.bytes ≠ [0x1B, 0x5B] ++ body ++ [final] := by
  rcases hk with hk | ⟨o, rfl⟩
  · have hne : L ≠ [] := by
      rintro rfl
      simp at hk
    obtain ⟨s, L', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hne' : L' ≠ [] := by
      rintro rfl
      simp at hk
    obtain ⟨s', rest, rfl⟩ := List.exists_cons_of_ne_nil hne'
    obtain ⟨t, hst, -⟩ := sets_bytes hL List.mem_cons_self
    obtain ⟨t', hst', -⟩ := sets_bytes hL (List.mem_cons_of_mem _ List.mem_cons_self)
    refine tail_esc_ne ?_ hesc hfe
    rw [List.flatMap_cons, List.flatMap_cons, hst, hst']
    cases head <;> simp
  · cases head with
    | nil =>
      intro h
      have h' : [0x1B, if o then (0x3D : UInt8) else 0x3E] = [0x1B, 0x5B] ++ body ++ [final] := h
      have := congrArg List.length h'
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    | cons x hs =>
      refine tail_esc_ne ?_ hesc hfe
      simp [Ref.Seq.bytes]

theorem modes_ne_restates (priv on : Bool) (ns : List Nat) (final : UInt8) (r : Stream.Restate) :
    Stream.modesVerdict priv on ns final ≠ .restates r := by
  unfold Stream.modesVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem sgr_ne_restates (body : Bytes) (ps : List (Nat × Bool)) (r : Stream.Restate) :
    Stream.sgrVerdict body ps ≠ .restates r := by
  unfold Stream.sgrVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem plain_ne_restates (body : Bytes) (ps : List (Nat × Bool)) (f : UInt8) (r : Stream.Restate) :
    Stream.plainVerdict body ps f ≠ .restates r := by
  intro h
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals
    first
    | exact absurd h (modes_ne_restates _ _ _ _ _)
    | exact absurd h (sgr_ne_restates _ _ _)
    | ((repeat' split at h) <;> cases h)

theorem inter_ne_restates (vs : List Nat) (m : Option UInt8) (i f : UInt8) (r : Stream.Restate) :
    Stream.interVerdict vs m i f ≠ .restates r := by
  unfold Stream.interVerdict
  (repeat' split) <;> intro h <;> cases h

theorem ite_restates {p : Bool} {R : Stream.Verdict} {X : Bytes} {r : Stream.Restate}
    (h : (if (p && R.written) = true then Stream.Verdict.rewrites X else R) = .restates r) :
    R = .restates r := by
  split at h
  · cases h
  · exact h

theorem ite3_restates {c1 c2 : Prop} [Decidable c1] [Decidable c2] {R : Stream.Restate}
    {B : Stream.Verdict} {X : Bytes} {r : Stream.Restate} (hB : ∀ r, B ≠ .restates r)
    (h : (if c1 then Stream.Verdict.restates R else if c2 then B else .rewrites X) = .restates r) :
    c1 ∧ R = r := by
  split at h
  · rename_i hc
    exact ⟨hc, Stream.Verdict.restates.inj h⟩
  · split at h
    · exact absurd h (hB r)
    · cases h

/-- A DEC private mode set or reset with the marker `?` and no intermediate byte is restated as
XTRESTORE, with the final byte `r`, or by `Stream.decModes`. -/
theorem dec_restates {vs : List Nat} {f : UInt8} {r : Stream.Restate}
    (h : Stream.decVerdict vs f = .restates r) :
    (f = 0x72 ∧ r = .restore vs) ∨ ∃ on, Stream.decModes on vs f = .restates r := by
  unfold Stream.decVerdict at h
  dsimp only at h
  split at h
  · exact .inr ⟨true, h⟩
  · exact .inr ⟨false, h⟩
  · (repeat' split at h) <;> cases h
  · split at h <;> cases h
  · exact .inl ⟨rfl, (Stream.Verdict.restates.inj h).symm⟩
  · cases h
  · cases h
  · cases h

/-- **A control sequence is restated only as XTRESTORE**, `CSI ? Pm r`, **or by
`Stream.decModes`**, a DECSET or DECRST: what the terminal reads in it gives the modes. -/
theorem csiVerdict_restates {body : Bytes} {f : UInt8} {r : Stream.Restate}
    (h : Stream.csiVerdict body f = .restates r) :
    (f = 0x72 ∧ r = .restore (Stream.Csi.read body).values) ∨
      ∃ on, Stream.decModes on (Stream.Csi.read body).values f = .restates r := by
  unfold Stream.csiVerdict at h
  dsimp only at h
  generalize Stream.Csi.read body = c at h ⊢
  split at h
  · cases h
  split at h
  · exact absurd h (sgr_ne_restates _ _ _)
  replace h := ite_restates h
  split at h
  · exact absurd h (plain_ne_restates _ _ _ _)
  · exact dec_restates h
  · exact absurd h (inter_ne_restates _ _ _ _ _)
  · cases h

/-- A long control sequence is restated as what linger writes for what the terminal reads in it
would be. -/
theorem long_restates {c : Stream.Csi} {f : UInt8} {r : Stream.Restate}
    (h : Stream.longVerdict c f = .restates r) : Stream.csiVerdict c.spelling f = .restates r := by
  unfold Stream.longVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  · exact h

theorem modes_ne_widens (priv on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.modesVerdict priv on ns final ≠ .widens := by
  unfold Stream.modesVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem sgr_ne_widens (body : Bytes) (ps : List (Nat × Bool)) :
    Stream.sgrVerdict body ps ≠ .widens := by
  unfold Stream.sgrVerdict
  dsimp only
  repeat' split
  all_goals intro h; cases h

theorem plain_ne_widens (body : Bytes) (ps : List (Nat × Bool)) (f : UInt8) :
    Stream.plainVerdict body ps f ≠ .widens := by
  intro h
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals
    first
    | exact absurd h (modes_ne_widens _ _ _ _)
    | exact absurd h (sgr_ne_widens _ _)
    | ((repeat' split at h) <;> cases h)

theorem inter_ne_widens (vs : List Nat) (m : Option UInt8) (i f : UInt8) :
    Stream.interVerdict vs m i f ≠ .widens := by
  unfold Stream.interVerdict
  (repeat' split) <;> intro h <;> cases h

theorem decModes_ne_widens (on : Bool) (ns : List Nat) (final : UInt8) :
    Stream.decModes on ns final ≠ .widens := by
  unfold Stream.decModes
  dsimp only
  repeat' split
  all_goals
    first
    | exact modes_ne_widens _ _ _ _
    | (intro h; cases h)

theorem dec_ne_widens (vs : List Nat) (f : UInt8) : Stream.decVerdict vs f ≠ .widens := by
  unfold Stream.decVerdict
  dsimp only
  split
  all_goals
    first
    | exact decModes_ne_widens _ _ _
    | ((repeat' split) <;> intro h <;> cases h)

theorem ite_widens {p : Bool} {R : Stream.Verdict} {X : Bytes}
    (h : (if (p && R.written) = true then Stream.Verdict.rewrites X else R) = .widens) :
    R = .widens := by
  split at h
  · cases h
  · exact h

/-- No control sequence the terminal does not own widens a glyph (`Stream.csiVerdict`). -/
theorem csi_ne_widens (body : Bytes) (f : UInt8) : Stream.csiVerdict body f ≠ .widens := by
  intro h
  unfold Stream.csiVerdict at h
  dsimp only at h
  generalize Stream.Csi.read body = c at h
  split at h
  · cases h
  split at h
  · exact absurd h (sgr_ne_widens _ _)
  replace h := ite_widens h
  split at h
  · exact absurd h (plain_ne_widens _ _ _)
  · exact absurd h (dec_ne_widens _ _)
  · exact absurd h (inter_ne_widens _ _ _ _)
  · cases h

/-- No long control sequence widens a glyph (`Stream.longVerdict`). -/
theorem long_ne_widens (c : Stream.Csi) (f : UInt8) : Stream.longVerdict c f ≠ .widens := by
  intro h
  unfold Stream.longVerdict at h
  split at h
  · cases h
  split at h
  · cases h
  · exact csi_ne_widens _ _ h

/-- An encoding's mode is none `Stream.decMode` reads. -/
theorem ofMode_decMode {n : Nat} {e : Encoding} (h : Encoding.ofMode n = some e) (on : Bool) :
    Stream.decMode on n = none := by
  have : n = 1005 ∨ n = 1006 ∨ n = 1015 ∨ n = 1016 := by
    unfold Encoding.ofMode at h
    split at h <;> simp_all
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- The bytes a control sequence's parameters are read from are no `?` then fewer parameters. -/
theorem plain_short (body : Bytes) (plain : List Nat) (hne : plain ≠ [])
    (hlt : plain.length < (Stream.Csi.read body).values.length) :
    body ≠ [0x3F] ++ Ref.params plain := by
  rintro rfl
  have hl := read_len ([0x3F] ++ Ref.params plain)
  rw [Stream.Csi.values, List.length_map] at hlt
  obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := seps_params k ks
  have h2 := seps_append [0x3F] (Ref.params (k :: ks))
  have h3 : seps [(0x3F : UInt8)] = 0 := by decide
  simp only [List.length_cons] at hlt
  omega

end Terminal.Mediation
