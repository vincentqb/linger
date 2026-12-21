module

public import Terminal.CoreCode.Vt
import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Relaid

/-! # VT reachability and stream boundaries

State bounds and frame lemmas support the independent parser and renderable-grid
invariants. This umbrella combines them into reachability and boundary guarantees;
`import all Terminal.Proofs.Vt` continues to expose the sealed-field theorem interface.
-/

namespace Terminal.Vt

/-! ### The states a running session can actually hold

`LiveReachableVt` — `Live` (`packages/terminal/Terminal/CoreSpec.lean`) over this emulator's
operations — is the predicate a replay theorem may assume: the least set containing a fresh
emulator and closed under the things a live session does to one — feed pty bytes, resize on
attach, forget partial parser state (what a checkpoint save/load does), **and come off disk
through the decoder's door**.

The fifth rung is safe to add because `Vt.ofDecoded` decides `Renderable` and the ruler as
well as `Good`: `ofDecoded_good`/`ofDecoded_renderable`/`ofDecoded_tabsOk` vouch
for the three components the door decides, and `ofDecoded_u8Ok` and `ofDecoded_csiOk` for the
parser state it resets: it *fixes* `u8need := 0` and `u8acc := 0` and starts the parser in
ground.

The premise is the door's own conclusion (`Vt.Decodable`: `Vt.ofDecoded` of the state's
own record returns it) and that is
load-bearing rather than stylistic. A rung premised on `Good v` is too weak: `Good`
implies neither the grid's shape nor a zeroed UTF-8 accumulator, so that rung breaks
`renderable_of_liveReachable` and `u8Ok_of_liveReachable` — the two lemmas the relation
exists to supply (`ofDecoded_u8Ok` quotes the error).

What the rung widens, deliberately: every `*_of_liveReachable` lemma speaks
of decoded states too, so every `Render.restore_*_reachable` theorem covers a receiver or
a subject that came off disk, and `Session.LiveVt` is provable for a **resumed** daemon
(`Session.liveVt_boot_of_load`, via `Checkpoint.load_live`). That last one is why
the rung exists at all: without it the resumed session's shape invariant travels
through `renderable_feed`/`renderable_resize` one operation at a time instead of
through one daemon-level theorem.

What it does **not** widen: nothing here says a ring row is the screen's width.
`Vt.resize` leaves the scrollback at its old width by design, so
`Render.restore_sb_exact`'s `hrok` is immovable by any amount of reachability, which is
also why the decoder deliberately does not hold the ring's rows to the screen's width, only to the
1000 cells no terminal exceeds. -/

/-- **Every state the decoder's door returns is `Decodable`**: decoding its own record again
returns it, so the resume rung admits exactly the door's outputs. -/
theorem decodable_of_ofDecoded {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    v.Decodable := by
  obtain ⟨-, hv, -⟩ := ofDecoded_eq_some h
  have hq : v.quiesce = v := by
    rw [hv]
    exact quiesce_eq_self (fit_pstate _) (fit_u8need _) (fit_u8acc _)
  have hh : ∀ r ∈ v.sb.toList, Ref.laid r = true := by
    rw [hv]
    exact sb_laid_of_laidOut ((laidOut_confine _).trans (laidOut_fit _))
  have hj : v.endsJudged = true := by
    rw [hv]
    exact endsJudged_of_laidOut ((laidOut_confine _).trans (laidOut_fit _))
  unfold Vt.Decodable
  rw [ofDecoded_of_good (ofDecoded_good h) (ofDecoded_renderable h) (ofDecoded_tabsOk h) hh
      (ofDecoded_narrow h) hj,
    hq]

/-- **The shape hypothesis, discharged.** Every state a live session can hold is
one the row painter can express — so the replay theorem needs no side condition
on the grid, and cannot be satisfied vacuously by excluding awkward states.

The `ofDecoded` arm is what widens this from "every state a fresh boot reaches" to
"every state the daemon can hold, resumed sessions included", and it is the arm a
`Good`-premised rung could not have closed (the section's note above says why). -/
theorem renderable_of_liveReachable {v : Vt} (h : LiveReachableVt v) : Renderable v := by
  induction h with
  | init c r => exact renderable_init c r
  | feed _ bytes ih => exact renderable_feed ih bytes
  | resize _ c r ih => exact renderable_resize ih c r
  | quiesce _ ih => exact renderable_quiesce ih
  | ofDecoded hd => exact ofDecoded_renderable hd

/-- …and `Good` likewise, so the two invariants travel together. -/
theorem good_of_liveReachable {v : Vt} (h : LiveReachableVt v) : Good v := by
  induction h with
  | init c r => exact good_init c r
  | feed _ bytes ih => exact Good.feed bytes ih
  | resize _ c r ih => exact Good.resize c r ih
  | quiesce _ ih => exact Good.set_ground (Good.set_u8 0 0 (by omega) ih)
  | ofDecoded hd => exact ofDecoded_good hd

/-- **The decoder invariant a live state carries.** Whenever no UTF-8 sequence is pending the
accumulator is zero — `stepGround` zeroes it on the byte that *completes* a sequence, and
`abortUtf8` zeroes it on the byte that abandons one. This is the precondition the grid claim
needs on its receiver and could not get from `Good` or `Renderable`: `Good` bounds `u8need`
but says nothing about `u8acc`. -/
def U8Ok (v : Vt) : Prop := v.u8need = 0 → v.u8acc = 0

theorem u8Ok_init (cols rows : Nat) : U8Ok (Vt.init cols rows) := fun _ => rfl

/-- An operation that keeps the decoder pair, or clears both, keeps `U8Ok`. -/
theorem u8Ok_of_pair {v w : Vt} (h : U8Ok v)
    (hp : (w.u8need = v.u8need ∧ w.u8acc = v.u8acc) ∨ (w.u8need = 0 ∧ w.u8acc = 0)) : U8Ok w := by
  rcases hp with ⟨hn, ha⟩ | ⟨-, ha⟩
  · intro hz
    rw [ha]
    exact h (hn.symm.trans hz)
  · intro _
    exact ha

theorem u8Ok_stepGround {v : Vt} (b : UInt8) (h : U8Ok v) : U8Ok (v.stepGround b) := by
  unfold Vt.stepGround
  split
  · exact h
  split
  · exact u8Ok_of_pair h (Or.inl ⟨un_ctl _ _, ua_ctl _ _⟩)
  split
  · exact h
  split
  · exact u8Ok_of_pair h (Or.inl ⟨un_acceptChar _ _, ua_acceptChar _ _⟩)
  split
  · dsimp only
    split
    · intro _
      rw [ua_acceptChar]
    · intro hz
      simp only [bne_iff_ne, ne_eq, beq_iff_eq] at *
      omega
  split
  · exact u8Ok_of_pair h (Or.inl ⟨un_print _ _, ua_print _ _⟩)
  split
  · intro hz
    exact absurd hz (by simp)
  split
  · intro hz
    exact absurd hz (by simp)
  split
  · intro hz
    exact absurd hz (by simp)
  · exact u8Ok_of_pair h (Or.inl ⟨un_print _ _, ua_print _ _⟩)

/-- REP's character is no part of the decoder. -/
theorem u8Ok_settle {p : Bool} {w : Vt} (h : U8Ok w) : U8Ok (Vt.settle p w) := h

theorem u8Ok_step {v : Vt} (b : UInt8) (h : U8Ok v) : U8Ok (v.step b) := by
  have hab : U8Ok ((v.resume b).abortUtf8 b) := by
    unfold Vt.abortUtf8
    split
    · intro _
      rw [ua_print]
    · exact u8Ok_of_pair h (Or.inl ⟨un_resume _ _, ua_resume _ _⟩)
  unfold Vt.step
  dsimp only
  apply u8Ok_settle
  split
  · exact u8Ok_stepGround _ hab
  · exact u8Ok_of_pair hab (u8pair_stepEsc _ _)
  · exact u8Ok_of_pair hab (Or.inl ⟨un_stepEscInter _ _ _, ua_stepEscInter _ _ _⟩)
  · exact u8Ok_of_pair hab (Or.inl ⟨un_stepCsi _ _ _, ua_stepCsi _ _ _⟩)
  · exact u8Ok_of_pair hab (u8pair_stepOsc _ _ _ _)
  · exact u8Ok_of_pair hab (u8pair_stepStr _ _ _ _)
  · exact hab

theorem u8Ok_feed : ∀ (bs : List UInt8) {v : Vt}, U8Ok v → U8Ok (v.feed bs) := fun bs {v} h =>
  invariant_foldl U8Ok Vt.step (fun _ b hw => u8Ok_step b hw) bs v h

/-- **The fourth component the resume rung needs, and the only one the door does not
already claim.** `Vt.ofDecoded` *fixes* `u8need := 0` and `u8acc := 0` rather than
validating them — parser state is deliberately not persisted (`Checkpoint.wVt`), so there
is nothing on disk to check — which makes `U8Ok` immediate at the door.

This is also the component that makes the premise's shape matter. `Good` bounds `u8need`
and says nothing whatever about `u8acc`, so a rung premised on `Good v` cannot reach this
claim: the attempt fails with `invalid ▸ notation, argument hg.u8Le has type
v.u8need ≤ 3, equality expected`. -/
theorem ofDecoded_u8Ok {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    U8Ok v := by
  obtain ⟨-, rfl, -⟩ := ofDecoded_eq_some h
  intro _
  exact fit_u8acc _

theorem u8Ok_of_liveReachable {v : Vt} (h : LiveReachableVt v) : U8Ok v := by
  induction h with
  | init c r => exact u8Ok_init c r
  | feed _ bytes ih => exact u8Ok_feed bytes ih
  | @resize w _ c r
    ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := resize_with w c r
    rw [hw]
    exact ih
  | quiesce _ _ =>
    intro _; rfl
  | ofDecoded hd => exact ofDecoded_u8Ok hd

/-- **…and the ruler.** The ruler
premise of `Render.restore_tabs_any` — `v.tabs.size = v.cols` — is a fact about every
state a live session can hold, so a caller with reachability discharges it here. Neither `Good` nor
`Renderable` implies it (the first bounds the dimensions, the second speaks of the
grid), which is why it has a layer of its own (the ruler section of
`packages/terminal/Terminal/Proofs/Vt/Parser.lean`) rather than a clause on one of them.

Note the two rungs that could have broken it and do not: `resize` keeps the ruler at the
same width and reinstalls `defaultTabs` at a new one, and the `feed` rung covers `TBC 3`,
which replaces the whole array — the invariant is *re-established* there rather than
preserved, which is the shape `tabsOk_csiDispatch` records. The `ofDecoded` rung is a third
that could, were the door to accept a ruler of any length; `ofDecoded_tabsOk` is the
claim that it does not. -/
theorem tabsOk_of_liveReachable {v : Vt} (h : LiveReachableVt v) : TabsOk v := by
  induction h with
  | init c r => exact tabsOk_init c r
  | feed _ bytes ih => exact tabsOk_feed bytes ih
  | resize _ c r ih => exact tabsOk_resize c r ih
  | quiesce _ ih => exact tabsOk_quiesce ih
  | ofDecoded hd => exact ofDecoded_tabsOk hd

/-! ## Absolute vertical motion

VPA shares CUP's origin and clamp. Screen bounds alone would not catch a cursor
below `top` under DECOM; the exact result and region bounds below do. -/

theorem csiDispatch_vpa (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x64 =
      if s.ignore || !s.takes 0x64 then v else v.moveTo v.cursor.x (s.arg 0 1 - 1) := by
  rfl

/-- Only the cursor changes: its column is preserved, the row uses the current
origin, and pending wrap is cleared. No premise constrains the requested row. -/
theorem csiDispatch_vpa_exact {v : Vt} (h : Good v) (s : CsiState) (hi : s.ignore = false)
    (hp : s.priv = 0) :
    v.csiDispatch s 0x64 =
      { v with
        cursor :=
          { x := v.cursor.x,
            y :=
              min ((if v.modes.origin then v.top else 0) + (s.arg 0 1 - 1))
                (if v.modes.origin then v.bot else v.rows - 1),
            pending := false } } := by
  rw [csiDispatch_vpa, CsiState.gate_unmarked hi hp]
  have hx : min v.cursor.x (v.cols - 1) = v.cursor.x :=
    Nat.min_eq_left
      (by
        have hc := h.curX
        omega)
  simp [Vt.moveTo, hx]

/-- Even a source cursor outside the region is placed inside it by VPA under
DECOM. Requiring the source cursor to be inside would conceal the original bug. -/
theorem csiDispatch_vpa_in_region {v : Vt} (h : Good v) (s : CsiState) (hi : s.ignore = false)
    (hp : s.priv = 0) (ho : v.modes.origin = true) :
    v.top ≤ (v.csiDispatch s 0x64).cursor.y ∧ (v.csiDispatch s 0x64).cursor.y ≤ v.bot := by
  rw [csiDispatch_vpa_exact h s hi hp]
  simp only [ho, ↓reduceIte]
  have ht := h.topLe
  constructor <;> omega

/-! ## CSI collection — bounds and omitted parameters

`Good.csiLe` bounds the parameter count. Numeric bounds and the empty accumulator
need their own invariant: without the latter, treating an omitted field as zero
would only be an assumption about the parser's caller. The private parser stages
and the reachability proof below establish it for every byte stream, including
after a decoded checkpoint. The exact collection contracts also distinguish a
missing parameter from a dropped one; a frame alone would not catch that bug. -/

/-- Closing a field below the cap appends exactly one slot, including when no
digits preceded the separator, and resets the accumulator for the next field. -/
theorem csiPush_of_lt (s : CsiState) (sub : Bool) (h : s.params.size < 30) :
    csiPush s sub =
      { s with
        params := s.params.push (min s.cur 65535, s.curSub), cur := 0, curSub := sub,
        haveCur := false } := by
  unfold csiPush
  rw [ite_eq_right (by omega)]

/-- Overflow retains the collected fields but ignores the entire sequence. -/
theorem csiPush_of_ge (s : CsiState) (sub : Bool) (h : 30 ≤ s.params.size) :
    csiPush s sub =
      { s with
        ignore := true, cur := 0, haveCur := false } := by
  unfold csiPush
  rw [ite_eq_left h]

/-- A trailing separator creates an omitted final field; it cannot silently
disappear at dispatch. This matters for SGR, whose omitted field is a reset. -/
theorem csiFinish_omitted (v : Vt) (s : CsiState) (final : UInt8) (hh : s.haveCur = false)
    (hp : 0 < s.params.size) :
    v.csiFinish s final = { v.csiDispatch (csiPush s false) final with pstate := .ground } := by
  unfold Vt.csiFinish
  rw [ite_eq_right (by simp [hh])]
  split
  · rename_i he
    simp [Array.toList_eq_nil_iff.mp he] at hp
  · rfl

/-- Thirty closed fields leave no room for the final field, whether explicit
or omitted. Dispatching the overflowing sequence changes only the parser state. -/
theorem csiFinish_overflow (v : Vt) (s : CsiState) (final : UInt8) (hp : 30 ≤ s.params.size) :
    v.csiFinish s final = { v with pstate := .ground } := by
  unfold Vt.csiFinish
  split
  · simp [Vt.csiDispatch]
  · split
    · rename_i he
      simp [Array.toList_eq_nil_iff.mp he] at hp
    · simp [csiPush_of_ge s false hp, Vt.csiDispatch]

/-- Numeric and omitted-value invariants; `Good.csiLe` separately bounds the count. -/
structure CsiValuesOk (s : CsiState) : Prop where
  curLe : s.cur ≤ 65535
  paramsLe : ∀ p ∈ s.params.toList, p.1 ≤ 65535
  emptyCur : s.haveCur = false → s.cur = 0

theorem csiValuesOk_empty : CsiValuesOk {} := by
  constructor
  · simp
  · simp
  · intro _; rfl

theorem csiValuesOk_push {s : CsiState} (h : CsiValuesOk s) (sub : Bool) :
    CsiValuesOk (csiPush s sub) := by
  by_cases hp : s.params.size < 30
  · rw [csiPush_of_lt s sub hp]
    constructor
    · simp
    · intro p hm
      simp only [Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      rcases hm with hm | rfl
      · exact h.paramsLe p hm
      · exact Nat.min_le_right _ _
    · intro _; rfl
  · rw [csiPush_of_ge s sub (by omega)]
    exact ⟨by simp, h.paramsLe, fun _ => rfl⟩

/-- A parameter byte after an intermediate byte keeps the values bounded: it sets only `ignore`. -/
theorem csiValuesOk_late {s : CsiState} (h : CsiValuesOk s) : CsiValuesOk s.late := by
  unfold CsiState.late
  split
  · exact ⟨h.curLe, h.paramsLe, h.emptyCur⟩
  · exact h

/-- Every CSI collector a parser state holds, pending or behind a held C1 byte, has bounded
values. -/
def PState.CsiOk : PState → Prop
  | .csi s => CsiValuesOk s
  | .c1 p => p.CsiOk
  | .ground | .esc | .escInter _ | .osc _ _ | .str _ _ => True

/-- The CSI collector a state holds, pending or behind a held C1 byte, has bounded values. -/
def CsiOk (v : Vt) : Prop := v.pstate.CsiOk

/-- A pending CSI's collector has bounded values. -/
theorem CsiOk.of_csi {v : Vt} {s : CsiState} (h : CsiOk v) (hs : v.pstate = .csi s) :
    CsiValuesOk s := by
  unfold CsiOk at h
  rw [hs] at h
  exact h

theorem csiOk_of_pstate_eq {v w : Vt} (hp : v.pstate = w.pstate) (h : CsiOk w) : CsiOk v := by
  unfold CsiOk
  rw [hp]
  exact h

/-- A state with no CSI collector, pending or held. -/
theorem csiOk_of_plain {v : Vt}
    (hp :
      v.pstate = .ground ∨
        v.pstate = .esc ∨
        (∃ i, v.pstate = .escInter i) ∨
        (∃ acc e, v.pstate = .osc acc e) ∨ (∃ sos e, v.pstate = .str sos e)) :
    CsiOk v := by
  unfold CsiOk
  rcases hp with h | h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> trivial

theorem csiOk_set {v : Vt} {s : CsiState} (h : CsiValuesOk s) :
    CsiOk { v with pstate := .csi s } := h

theorem csiOk_init (cols rows : Nat) : CsiOk (Vt.init cols rows) := csiOk_of_plain (.inl rfl)

theorem csiOk_cancel (v : Vt) (b : UInt8) : CsiOk (v.cancel b) := by
  unfold Vt.cancel
  exact csiOk_of_pstate_eq (ps_ctl _ _) (csiOk_of_plain (.inl rfl))

theorem csiOk_high {v : Vt} {p : PState} (hp : p.CsiOk) (b : UInt8) : CsiOk (v.high p b) := by
  unfold Vt.high CsiOk
  dsimp only
  split
  · exact hp
  · trivial

theorem csiOk_stepGround {v : Vt} (h : CsiOk v) (b : UInt8) : CsiOk (v.stepGround b) := by
  by_cases hb : b = 0x1B
  · subst hb
    exact csiOk_of_plain (.inr (.inl rfl))
  · exact csiOk_of_pstate_eq (ps_stepGround v b hb) h

/-- A state in ground holds no CSI collector. -/
theorem csiOk_ground {w : Vt} (h : w.pstate = .ground) : CsiOk w := csiOk_of_plain (.inl h)

/-- Both branches of a test that reads no collector. -/
theorem csiOk_ite {c : Prop} [Decidable c] {a b : Vt} (ha : c → CsiOk a) (hb : ¬c → CsiOk b) :
    CsiOk (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    exact ha h
  · simp only [h, ↓reduceIte]
    exact hb h

theorem csiOk_stepEsc {v : Vt} (h : CsiOk v) (b : UInt8) : CsiOk (v.stepEsc b) := by
  unfold Vt.stepEsc
  dsimp only
  split
  · exact csiOk_cancel _ _
  split
  · exact csiOk_high (by trivial) _
  repeat' split
  all_goals
    first
    | exact csiOk_ground rfl
    | exact csiOk_set csiValuesOk_empty
    | exact h
    | exact csiOk_of_plain (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
    | exact csiOk_of_plain (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))
    | exact csiOk_of_plain (.inr (.inr (.inl ⟨_, rfl⟩)))
    | exact csiOk_of_pstate_eq (ps_ctl _ _) h

theorem csiOk_stepEscInter (v : Vt) (i b : UInt8) (h : CsiOk v) : CsiOk (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  split
  · exact csiOk_cancel _ _
  split
  · exact csiOk_high (by trivial) _
  repeat' split
  all_goals
    first
    | exact csiOk_ground rfl
    | exact csiOk_of_plain (.inr (.inl rfl))
    | exact csiOk_of_plain (.inr (.inr (.inl ⟨_, rfl⟩)))
    | exact csiOk_of_pstate_eq (ps_ctl _ _) h

theorem csiOk_stepCsi {v : Vt} {s : CsiState} (h : CsiOk v) (hs : CsiValuesOk s) (b : UInt8) :
    CsiOk (v.stepCsi s b) := by
  unfold Vt.stepCsi
  dsimp -proj only
  repeat' with_reducible refine csiOk_ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    first
    | exact csiOk_cancel _ _
    | exact csiOk_high (p := .csi _) hs _
    | exact csiOk_set ⟨Nat.min_le_right _ _, hs.paramsLe, fun hc => Bool.noConfusion hc⟩
    | exact csiOk_set (csiValuesOk_push hs false)
    | exact csiOk_set (csiValuesOk_push hs true)
    |
      exact
        csiOk_set
          (csiValuesOk_late ⟨Nat.min_le_right _ _, hs.paramsLe, fun hc => Bool.noConfusion hc⟩)
    | exact csiOk_set (csiValuesOk_late (csiValuesOk_push hs false))
    | exact csiOk_set (csiValuesOk_late (csiValuesOk_push hs true))
    | ( refine csiOk_set ?_
        unfold CsiState.mark
        split <;> exact ⟨hs.curLe, hs.paramsLe, hs.emptyCur⟩)
    | exact csiOk_set ⟨hs.curLe, hs.paramsLe, hs.emptyCur⟩
    | ( unfold Vt.csiInterEnd Vt.softReset
        dsimp only
        split <;> exact csiOk_ground rfl)
    | ( unfold Vt.csiFinish
        exact csiOk_ground rfl)
    | exact csiOk_of_plain (.inr (.inl rfl))
    | exact h
    | exact csiOk_of_pstate_eq (ps_ctl v _) h
    | exact csiOk_ground rfl

theorem csiOk_oscEscape {v : Vt} (h : CsiOk v) (acc : Array UInt8) (b : UInt8) :
    CsiOk (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact csiOk_high (by trivial) _
  split
  · unfold Vt.oscFinish
    dsimp only
    repeat' split
    all_goals exact csiOk_ground rfl
  split
  · exact h
  split
  · exact csiOk_of_pstate_eq (ps_ctl _ _) h
  · exact csiOk_stepEsc (csiOk_of_plain (.inr (.inl rfl))) _

theorem csiOk_stepOsc {v : Vt} (h : CsiOk v) (acc : Array UInt8) (esc : Bool) (b : UInt8) :
    CsiOk (v.stepOsc acc esc b) := by
  unfold Vt.stepOsc
  split
  · exact csiOk_cancel _ _
  split
  · exact csiOk_oscEscape h _ _
  split
  · unfold Vt.oscFinish
    dsimp only
    repeat' split
    all_goals exact csiOk_ground rfl
  repeat' split
  all_goals exact csiOk_of_plain (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))

theorem csiOk_strEscape {v : Vt} (h : CsiOk v) (sos : Bool) (b : UInt8) :
    CsiOk (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact csiOk_high (by trivial) _
  split
  · exact csiOk_ground rfl
  split
  · exact h
  split
  · exact csiOk_of_pstate_eq (ps_ctl _ _) h
  · exact csiOk_stepEsc (csiOk_of_plain (.inr (.inl rfl))) _

theorem csiOk_stepStr {v : Vt} (h : CsiOk v) (sos esc : Bool) (b : UInt8) :
    CsiOk (v.stepStr sos esc b) := by
  unfold Vt.stepStr
  split
  · exact csiOk_cancel _ _
  split
  · exact csiOk_strEscape h _ _
  repeat' split
  all_goals
    first
    | exact csiOk_of_plain (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))
    | exact csiOk_of_pstate_eq (ps_ctl _ _) h

theorem csiOk_resume {v : Vt} (h : CsiOk v) (b : UInt8) : CsiOk (v.resume b) := by
  unfold Vt.resume
  split
  · rename_i inner hp
    unfold CsiOk at h ⊢
    rw [hp] at h
    dsimp only
    split
    · exact h
    · trivial
  · exact h

theorem csiOk_step {v : Vt} (h : CsiOk v) (b : UInt8) : CsiOk (v.step b) := by
  have hab : CsiOk ((v.resume b).abortUtf8 b) :=
    csiOk_of_pstate_eq (ps_abortUtf8 _ b) (csiOk_resume h b)
  unfold Vt.step
  dsimp only
  show
    CsiOk
      (match ((v.resume b).abortUtf8 b).pstate with
      | .ground => _
      | .esc => _
      | .escInter i => _
      | .csi s => _
      | .osc acc esc => _
      | .str sos esc => _
      | .c1 _ => _)
  split
  · exact csiOk_stepGround hab b
  · exact csiOk_stepEsc hab b
  · exact csiOk_stepEscInter _ _ _ hab
  · rename_i s hp
    exact csiOk_stepCsi hab (hab.of_csi hp) b
  · exact csiOk_stepOsc hab _ _ _
  · exact csiOk_stepStr hab _ _ _
  · exact csiOk_of_plain (.inl rfl)

theorem csiOk_feed : ∀ (bs : List UInt8) {v : Vt}, CsiOk v → CsiOk (v.feed bs) := fun bs {v} h =>
  invariant_foldl CsiOk Vt.step (fun _ b hw => csiOk_step hw b) bs v h

/-- The decoder starts in ground state, so it needs no new acceptance condition. -/
theorem ofDecoded_csiOk {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    CsiOk v := by
  obtain ⟨-, rfl, -⟩ := ofDecoded_eq_some h
  exact csiOk_of_plain (.inl (fit_pstate _))

/-- Every reachable CSI state has bounded values and a zero accumulator whenever
the current field is omitted. Arbitrary feeds, resize, quiesce and resume are covered. -/
theorem csiOk_of_liveReachable {v : Vt} (h : LiveReachableVt v) : CsiOk v := by
  induction h with
  | init c r => exact csiOk_init c r
  | feed _ bytes ih => exact csiOk_feed bytes ih
  | @resize w _ c r
    ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := resize_with w c r
    rw [hw]
    exact ih
  | quiesce _ _ => exact csiOk_of_plain (.inl rfl)
  | ofDecoded hd => exact ofDecoded_csiOk hd

/-- Omitted fields in a live parser contribute zero, rather than losing their
position or reusing the previous field's digits. -/
theorem csiPush_omitted_of_liveReachable {v : Vt} (h : LiveReachableVt v) {s : CsiState}
    (hp : v.pstate = .csi s) (hh : s.haveCur = false) (hs : s.params.size < 30) (sub : Bool) :
    (csiPush s sub).params = s.params.push (0, s.curSub) := by
  rw [csiPush_of_lt s sub hs]
  simp only [((csiOk_of_liveReachable h).of_csi hp).emptyCur hh, Nat.zero_min]

/-! ## The sticky receiver state, as one bundled projection

This layer supplies `Render.restore`'s receiver-quantified value
claims: the state the stream **establishes and must then leave alone** outside
the grid, cursor, pen, modes and parser — the scroll region, the two charset
designations, the shift state, and which screen is current. Its preservation
claims use the frames and `off_print` above.

Bundling was the idea the frames note rejected ("fixes only the fields we
happened to need"), and the objection is answered rather than ignored: this
bundle is not a chosen subset but a *closed* one. `rows` rides along because
`DECSTBM`'s transform reads it — it clamps the bottom to it and refuses a region
that does not fit — so a bundle without `rows` would not be closed under its own
transforms. Everything else the stream writes already has a layer.

The transforms are named (`stAlt`, `stStbm`, `stCharset`, `stSetMode`) so the
`Render` ladder composes them the way `MMap` composes `Modes` transforms. -/

/-! `Sticky`, the receiver fields `restore` establishes and then must not disturb, and its
projection `stick` are in `packages/terminal/Terminal/CoreCode/Vt.lean`. The projections, as rewrite rules. `rfl`
for a *variable* receiver, which is
what keeps the field corollaries in `Render` from asking the elaborator to whnf a
whole restore stream. -/

theorem stick_rows (u : Vt) : (stick u).rows = u.rows := by rfl

theorem stick_top (u : Vt) : (stick u).top = u.top := by rfl

theorem stick_bot (u : Vt) : (stick u).bot = u.bot := by rfl

theorem stick_g0 (u : Vt) : (stick u).g0 = u.g0Line := by rfl

theorem stick_g1 (u : Vt) : (stick u).g1 = u.g1Line := by rfl

theorem stick_so (u : Vt) : (stick u).so = u.shiftOut := by rfl

theorem stick_alt (u : Vt) : (stick u).alt = u.altGrid.isSome := by rfl

/-! ### The framed operations: one `rw` each, every field at once -/

theorem stick_moveTo (v : Vt) (x y : Nat) : stick (v.moveTo x y) = stick v := by
  rw [frame_moveTo]; rfl

theorem stick_setCol (v : Vt) (x : Nat) : stick (v.setCol x) = stick v := by
  rw [frame_setCol]; rfl

theorem stick_backspace (v : Vt) : stick v.backspace = stick v := by
  rw [frame_backspace]; rfl

theorem stick_lineFeed (v : Vt) : stick v.lineFeed = stick v := by
  rw [frame_lineFeed]; rfl

/-- **A line feed below the region bottom just moves the cursor down.** Its only scrolling
consumer is the `cursor.y == bot` branch, and `y < bot` rules that out — the grid, and every
row, is left exactly as it was. This is the no-scroll fact the grid walk turns each `CRLF`
on. -/
theorem lineFeed_interior (v : Vt) (hy : v.cursor.y < v.bot) (hlt : v.bot < v.rows) :
    v.lineFeed =
      { v with
        cursor :=
          { v.cursor with
            y := v.cursor.y + 1, pending := false, armed := false } } := by
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  rw [ite_eq_right
      (show ¬(v.cursor.y == v.bot) = true from by
        simp; omega),
    ite_eq_left (show v.cursor.y + 1 < v.rows from by omega)]

/-! ### The positive scroll specification

The frames above say what `scrollUpIn` leaves **alone**. These say what it **writes** —
the gap that the note on frames in `packages/terminal/Terminal/Proofs/Vt/State.lean` names in its
own words ("a frame says what an operation leaves alone, never what the written fields
*become*"), closed for the one operation the scrollback story rests on.

The fold is tractable for exactly one reason: it reads `v.getRow`, never the accumulator
it is building (`packages/terminal/Terminal/CoreCode/Vt.lean`, `Vt.scrollUpIn`), so the writes are independent and
one pointwise characterization covers all of them. `getD_foldl_setRange` is that
characterization, stated over an arbitrary source function so nothing in it depends on the
values being rows. Same shape as `foldl_setTab_mem`/`_not_mem` over the tab ruler. -/

theorem size_foldl_setRange {α} [Inhabited α] (f : Nat → α) (top : Nat) :
    ∀ (n : Nat) (a : Array α),
      ((List.range n).foldl (fun b i => b.setIfInBounds (top + i) (f i)) a).size = a.size
  | 0, _ => rfl
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.size_setIfInBounds, size_foldl_setRange f top n a]

/-- **The write lands**: index `top + i` holds the `i`-th source value. The later writes
are at strictly larger indices, so they cannot disturb it. -/
theorem getD_foldl_setRange {α} [Inhabited α] (f : Nat → α) (top : Nat) (d : α) :
    ∀ (n : Nat) (a : Array α) (i : Nat),
      i < n →
        top + i < a.size →
        ((List.range n).foldl (fun b k => b.setIfInBounds (top + k) (f k)) a).getD (top + i) d = f i
  | 0, _, _, hi, _ => absurd hi (by omega)
  | n + 1, a, i, hi, hlt => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_or_ge i n with h | h
    · rw [getD_set_ne _ (top + n) (top + i) (f n) d (by omega)]
      exact getD_foldl_setRange f top d n a i h hlt
    · have hin : i = n := by omega
      subst hin
      exact
        getD_set_self _ (top + i) (f i) d
          (by
            rw [size_foldl_setRange]; exact hlt)

/-- …and every index the fold never writes keeps what it had. -/
theorem getD_foldl_setRange_of_ne {α} [Inhabited α] (f : Nat → α) (top : Nat) (d : α) :
    ∀ (n : Nat) (a : Array α) (j : Nat),
      (∀ i, i < n → j ≠ top + i) →
        ((List.range n).foldl (fun b k => b.setIfInBounds (top + k) (f k)) a).getD j d = a.getD j d
  | 0, _, _, _ => rfl
  | n + 1, a, j, h => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_set_ne _ (top + n) j (f n) d (h n (by omega))]
    exact getD_foldl_setRange_of_ne f top d n a j fun i hi => h i (by omega)

/-- The grid `scrollUpIn` leaves, as one term. -/
theorem grid_scrollUpIn (v : Vt) (top bot : Nat) (a : Bool) :
    (v.scrollUpIn top bot a).grid =
      ((List.range (bot - top)).foldl
            (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1))) v.grid).setIfInBounds
        bot (blankRow v.cols v.pen) := rfl

/-- **What a scroll writes.** Row `y'` inside the region becomes the row below it, the
vacated bottom row is blank **in the pen currently in effect** (stated, not hidden — a
coloured session scrolls up a coloured blank), and everything outside the region is
untouched.

`top ≤ bot` is load-bearing for the third conjunct and nothing else: with an inverted
region `bot - top` is `0`, so the fold is empty and the blank write at `bot` is the only
one — and it lands *outside* `[top, bot]`, which would make "outside is untouched" false
at `y' = bot`. `Good.topLe` is where every caller gets it. -/
theorem scrollUpIn_rows (v : Vt) (top bot : Nat) (a : Bool) (htb : top ≤ bot)
    (hbot : bot < v.grid.size) :
    (∀ y', top ≤ y' → y' < bot → (v.scrollUpIn top bot a).getRow y' = v.getRow (y' + 1)) ∧
      (v.scrollUpIn top bot a).getRow bot = blankRow v.cols v.pen ∧
      ∀ y', (y' < top ∨ bot < y') → (v.scrollUpIn top bot a).getRow y' = v.getRow y' := by
  have hrow :
    ∀ y',
      (v.scrollUpIn top bot a).getRow y' =
        (((List.range (bot - top)).foldl
                  (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
                  v.grid).setIfInBounds
              bot (blankRow v.cols v.pen)).getD
          y' (blankRow v.cols v.pen) := by
    intro y'
    show
      (v.scrollUpIn top bot a).grid.getD y'
          (blankRow (v.scrollUpIn top bot a).cols (v.scrollUpIn top bot a).pen) =
        _
    rw [show (v.scrollUpIn top bot a).cols = v.cols from by rw [frame_scrollUpIn],
      show (v.scrollUpIn top bot a).pen = v.pen from by rw [frame_scrollUpIn], grid_scrollUpIn]
  refine ⟨fun y' hle hlt => ?_, ?_, fun y' hne => ?_⟩
  · rw [hrow y', getD_set_ne _ bot y' _ _ (by omega)]
    rw [show y' = top + (y' - top) from by omega]
    exact
      getD_foldl_setRange _ top _ (bot - top) v.grid (y' - top) (by omega)
        (by
          rw [show top + (y' - top) = y' from by omega]; omega)
  · rw [hrow bot,
      getD_set_self _ bot _ _
        (by
          rw [size_foldl_setRange]; exact hbot)]
  · rw [hrow y', getD_set_ne _ bot y' _ _ (by rcases hne with h | h <;> omega),
      getD_foldl_setRange_of_ne _ top _ (bot - top) v.grid y'
        (fun i hi => by rcases hne with h | h <;> omega)]
    unfold Vt.getRow
    rfl

/-- **What a scroll pushes**: the evicted top row, once, ending as it did, when the region's top
is the screen's, whatever its bottom, and the alt screen is not up. The `getRow 0` is the row
the guard's `top = 0` makes it. -/
theorem scrollUpIn_sb_push (v : Vt) (bot : Nat) (halt : v.altGrid = none) :
    (v.scrollUpIn 0 bot true).sb = v.sb.push (v.getRow 0) (v.rowEnd 0) := by
  show
    (if ((0 : Nat) == 0 && v.altGrid.isNone && true) = true then v.sb.push (v.getRow 0) (v.rowEnd 0)
      else v.sb) =
      _
  rw [ite_eq_left (by simp [halt])]

/-- **What a scroll that keeps history does to it**: it pushes the evicted row, ending as it did,
when the region's top is the main screen's, and leaves the history alone otherwise. -/
theorem sb_scrollUpIn_true (v : Vt) (top bot : Nat) :
    (v.scrollUpIn top bot true).sb =
      if (top == 0 && v.altGrid.isNone) = true then v.sb.push (v.getRow top) (v.rowEnd top)
      else v.sb := by
  by_cases ht : top = 0
  · subst ht
    show
      (if ((0 : Nat) == 0 && v.altGrid.isNone && true) = true then
          v.sb.push (v.getRow 0) (v.rowEnd 0)
        else v.sb) =
        _
    rw [Bool.and_true]
  · unfold Vt.scrollUpIn Vt.scrollUpPush
    dsimp only
    rw [sb_unpadAbove_ne _ _ _ ht]
    show
      (if (top == 0 && v.altGrid.isNone && true) = true then v.sb.push (v.getRow top) (v.rowEnd top)
        else v.sb) =
        _
    rw [Bool.and_true]

/-- **A line feed at the region bottom scrolls**: `lineFeed_interior`'s twin, and the
bridge `crlf_scroll_step` composes with the two theorems above. -/
theorem lineFeed_scroll (v : Vt) (hy : v.cursor.y = v.bot) :
    v.lineFeed = v.clearPending.scrollUp := by
  unfold Vt.lineFeed
  dsimp only
  rw [ite_eq_left
      (show (v.clearPending.cursor.y == v.clearPending.bot) = true from by
        simp [Vt.clearPending, hy])]

/-! ### The ring, below the cap

The receiver's ring is empty when `restore` starts pushing (`ED 3`) and the pushed run is
capped by `sbTake`, so the wrap branch is unreachable on the replay path. These are the
three facts that let a push be read as an append. -/

/-- Below the cap a push into a ring stored oldest first is an append, and the oldest index does
not move. -/
theorem ring_push_data {r : Ring} (row : Row) (e : End) (h : r.data.size < sbCap)
    (h0 : r.start = 0) :
    (r.push row e).data = r.data.push row ∧ (r.push row e).start = r.start := by
  unfold Ring.push
  rw [ite_eq_left h, ite_eq_left h0]
  exact ⟨rfl, rfl⟩

/-- A ring that never wrapped reads back as its own array, oldest first. -/
theorem ring_toList_of_start_zero {r : Ring} (h : r.start = 0) : r.toList = r.data.toList := by
  unfold Ring.toList
  rw [h]
  simp

/-- One `take` step, which is how the walk grows the expected history by a row. -/
theorem take_succ_getD {α} [Inhabited α] (l : List α) (n : Nat) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n default] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem stick_reverseIndex (v : Vt) : stick v.reverseIndex = stick v := by
  rw [frame_reverseIndex]; rfl

theorem stick_applySgr (v : Vt) (ps : List (Nat × Bool)) : stick (v.applySgr ps) = stick v := by
  rw [frame_applySgr]; rfl

theorem stick_oscFinish (v : Vt) (acc : Array UInt8) : stick (v.oscFinish acc) = stick v := by
  rw [frame_oscFinish]; rfl

theorem stick_eraseScreen (v : Vt) (m : Nat) : stick (v.eraseScreen m) = stick v := by
  rw [frame_eraseScreen]
  rfl

/-- With both charsets ASCII, `printChar` is the identity on anything the painter
emits — `safeChar` and `printableChar` agree on a non-control codepoint. -/
theorem printChar_id_of_ascii {v : Vt} (hg0 : v.g0Line = false) (hg1 : v.g1Line = false) {c : Char}
    (h : Render.Printable c) : v.printChar c = c := by
  unfold Vt.printChar printableChar Render.scrub
  rw [show ((v.shiftOut && v.g1Line) || (!v.shiftOut && v.g0Line)) = false from by
      rw [hg0, hg1]; cases v.shiftOut <;> rfl]
  rw [show (if (false : Bool) = true then Ref.decGraphic c else c) = c from rfl]
  rw [ite_eq_left_iff]
  exact fun hn => absurd h hn

/-! #### Where the cursor goes

`print_narrow_eq` and its siblings say what a print *writes*; the row induction also
needs where it leaves the cursor, because `harm : cursor.armed = false` is a hypothesis of
all three and has to be re-established for column `k+1`. The margin case is the interesting one
and it is why `pending` is in the invariant at all: at the right margin `printAdvance` clamps the
column, holds there and arms the wrap under autowrap, so the last cell of a row leaves a state no
absolute cursor move can express. -/

theorem off_putCell (v : Vt) (x y : Nat) (c : Cell) :
    offScreen (v.putCell x y c) = offScreen v := by
  rw [frame_putCell]; rfl

theorem off_mendRow (v : Vt) (x y : Nat) : offScreen (v.mendRow x y) = offScreen v := by
  rw [frame_mendRow]; rfl

theorem cursor_putCell (v : Vt) (x y : Nat) (c : Cell) : (v.putCell x y c).cursor = v.cursor := by
  rw [frame_putCell]

theorem cursor_mendRow (v : Vt) (x y : Nat) : (v.mendRow x y).cursor = v.cursor := by
  rw [frame_mendRow]

theorem cursor_printAdvance_lt (v : Vt) (n : Nat) (h : v.cursor.x + n < v.cols) :
    (v.printAdvance n).cursor =
      { v.cursor with
        x := v.cursor.x + n, pending := false, armed := false } := by
  unfold Vt.printAdvance
  rw [ite_eq_right (by omega)]

theorem cursor_printAdvance_ge (v : Vt) (n : Nat) (h : v.cols ≤ v.cursor.x + n) :
    (v.printAdvance n).cursor =
      { v.cursor with
        x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed } := by
  unfold Vt.printAdvance
  rw [ite_eq_left (by omega)]

/-- The three facts `printAdvance` needs about the state a cell write leaves, as one
lemma: a write touches only the grid, so the cursor is the `clearPending` one and the
columns and modes are `v`'s. -/
theorem write_frame (v : Vt) (f : Vt → Vt)
    (hf : ∀ u : Vt, offScreen (f u) = offScreen u ∧ (f u).cursor = u.cursor) :
    (f v.clearPending).cursor =
        { v.cursor with
          pending := false, armed := false } ∧
      (f v.clearPending).cols = v.cols ∧ (f v.clearPending).modes = v.modes := by
  obtain ⟨ho, hc⟩ := hf v.clearPending
  exact
    ⟨by
      rw [hc]; rfl, congrArg OffScreen.cols ho, congrArg OffScreen.modes ho⟩

theorem cursor_print_narrow_fits {v : Vt} {ch : Char} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 1) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hfit : v.cursor.x + 1 < v.cols) :
    (v.print ch).cursor =
      { v.cursor with
        x := v.cursor.x + 1, pending := false, armed := false } := by
  rw [print_narrow_eq hpc hw hins harm]
  simp only [cursor_unpadAbove]
  obtain ⟨hcur, hcol, -⟩ :=
    write_frame v
      (fun u =>
        (u.putCell v.cursor.x v.cursor.y
              { base := ch, marks := [], width := 1, pen := v.pen }).mendRow
          v.cursor.x v.cursor.y)
      (fun u =>
        ⟨(off_mendRow _ _ _).trans (off_putCell _ _ _ _),
          (cursor_mendRow _ _ _).trans (cursor_putCell _ _ _ _)⟩)
  rw [cursor_printAdvance_lt _ 1
      (by
        rw [hcur, hcol]; exact hfit),
    hcur]

theorem cursor_print_narrow_margin {v : Vt} {ch : Char} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 1) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hmar : v.cols ≤ v.cursor.x + 1) :
    (v.print ch).cursor =
      { v.cursor with
        x := v.cols - 1, pending := true, armed := v.modes.wrap } := by
  rw [print_narrow_eq hpc hw hins harm]
  simp only [cursor_unpadAbove]
  obtain ⟨hcur, hcol, hmod⟩ :=
    write_frame v
      (fun u =>
        (u.putCell v.cursor.x v.cursor.y
              { base := ch, marks := [], width := 1, pen := v.pen }).mendRow
          v.cursor.x v.cursor.y)
      (fun u =>
        ⟨(off_mendRow _ _ _).trans (off_putCell _ _ _ _),
          (cursor_mendRow _ _ _).trans (cursor_putCell _ _ _ _)⟩)
  rw [cursor_printAdvance_ge _ 1
      (by
        rw [hcur, hcol]; exact hmar),
    hcur, hcol, hmod, Bool.or_false]

theorem cursor_print_wide_fits {v : Vt} {ch : Char} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 2) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hfit : v.cursor.x + 1 < v.cols) (hfit2 : v.cursor.x + 2 < v.cols)
    (hj : v.joinsFlag ch = false) :
    (v.print ch).cursor =
      { v.cursor with
        x := v.cursor.x + 2, pending := false, armed := false } := by
  rw [print_wide_eq hpc hw hins harm hfit hj]
  simp only [cursor_unpadAbove]
  obtain ⟨hcur, hcol, -⟩ :=
    write_frame v
      (fun u =>
        ((u.putCell v.cursor.x v.cursor.y
                  { base := ch, marks := [], width := 2, pen := v.pen }).putCell
              (v.cursor.x + 1) v.cursor.y
              (Cell.shadow { base := ch, marks := [], width := 2, pen := v.pen })).mendRow
          v.cursor.x v.cursor.y)
      (fun u =>
        ⟨((off_mendRow _ _ _).trans (off_putCell _ _ _ _)).trans (off_putCell _ _ _ _),
          ((cursor_mendRow _ _ _).trans (cursor_putCell _ _ _ _)).trans (cursor_putCell _ _ _ _)⟩)
  rw [cursor_printAdvance_lt _ 2
      (by
        rw [hcur, hcol]; exact hfit2),
    hcur]

/-- The pair that ends exactly at the margin: the shadow occupies the last column, so
the advance clamps and arms wrap-pending — the state no absolute cursor move can
express. -/
theorem cursor_print_wide_margin {v : Vt} {ch : Char} (hpc : v.printChar ch = ch)
    (hw : charWidth ch = 2) (hins : v.modes.insert = false) (harm : v.cursor.armed = false)
    (hfit : v.cursor.x + 1 < v.cols) (hmar : v.cols ≤ v.cursor.x + 2)
    (hj : v.joinsFlag ch = false) :
    (v.print ch).cursor =
      { v.cursor with
        x := v.cols - 1, pending := true, armed := v.modes.wrap } := by
  rw [print_wide_eq hpc hw hins harm hfit hj]
  simp only [cursor_unpadAbove]
  obtain ⟨hcur, hcol, hmod⟩ :=
    write_frame v
      (fun u =>
        ((u.putCell v.cursor.x v.cursor.y
                  { base := ch, marks := [], width := 2, pen := v.pen }).putCell
              (v.cursor.x + 1) v.cursor.y
              (Cell.shadow { base := ch, marks := [], width := 2, pen := v.pen })).mendRow
          v.cursor.x v.cursor.y)
      (fun u =>
        ⟨((off_mendRow _ _ _).trans (off_putCell _ _ _ _)).trans (off_putCell _ _ _ _),
          ((cursor_mendRow _ _ _).trans (cursor_putCell _ _ _ _)).trans (cursor_putCell _ _ _ _)⟩)
  rw [cursor_printAdvance_ge _ 2
      (by
        rw [hcur, hcol]; exact hmar),
    hcur, hcol, hmod, Bool.or_false]

/-- A combining mark moves nothing: `print_mark_eq` is a write and a mend. -/
theorem cursor_print_mark {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = false) (hnw : (v.getCell (v.cursor.x - 1) v.cursor.y).width ≠ 0)
    (hcap : (v.getCell (v.cursor.x - 1) v.cursor.y).marks.length < 8) :
    (v.print m).cursor = v.cursor := by
  rw [print_mark_eq hpc hw hwd hpend hnw hcap, cursor_mendRow, cursor_putCell]

/-- …and it does not *disarm* wrap-pending either, which is what lets a run of marks on
a final-column glyph all land on the same cell. -/
theorem cursor_print_mark_pending {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = true) (hnw : (v.getCell v.cursor.x v.cursor.y).width ≠ 0)
    (hcap : (v.getCell v.cursor.x v.cursor.y).marks.length < 8) :
    (v.print m).cursor = v.cursor := by
  rw [print_mark_pending_eq hpc hw hwd hpend hnw hcap, cursor_mendRow, cursor_putCell]

/-- A mark aimed at a wide glyph's shadow moves nothing either: `print_mark_shadow_eq` is a
write on the glyph and a mend. -/
theorem cursor_print_mark_shadow {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = false) (hsh : (v.getCell (v.cursor.x - 1) v.cursor.y).width = 0)
    (hne : v.cursor.x - 1 ≠ 0)
    (hcap : (v.getCell (v.cursor.x - 1 - 1) v.cursor.y).marks.length < 8) :
    (v.print m).cursor = v.cursor := by
  rw [print_mark_shadow_eq hpc hw hwd hpend hsh hne hcap, cursor_mendRow, cursor_putCell]

/-- …nor one on the shadow with wrap pending, which it leaves armed. -/
theorem cursor_print_mark_pending_shadow {v : Vt} {m : Char} (hpc : v.printChar m = m)
    (hw : charWidth m = 0 ∨ v.joinsFlag m = true) (hwd : v.widens m = false)
    (hpend : v.cursor.pending = true) (hsh : (v.getCell v.cursor.x v.cursor.y).width = 0)
    (hne : v.cursor.x ≠ 0) (hcap : (v.getCell (v.cursor.x - 1) v.cursor.y).marks.length < 8) :
    (v.print m).cursor = v.cursor := by
  rw [print_mark_pending_shadow_eq hpc hw hwd hpend hsh hne hcap, cursor_mendRow, cursor_putCell]

/-! ### Sticky projections of a print

The complete print projects `off_print`. -/

/-- Printing a glyph cannot move the region, the charsets, the shift state or the
screen selection — it *reads* the charsets (`printChar` translates) and reads the
screen selection (a full-screen scroll goes to scrollback only on main), and
writes neither. -/
theorem stick_print (v : Vt) (ch : Char) : stick (v.print ch) = stick v :=
  congrArg (fun s => Sticky.mk s.rows s.top s.bot s.g0 s.g1 s.so s.alt.isSome) (off_print v ch)

theorem stick_abortUtf8 (v : Vt) (b : UInt8) : stick (v.abortUtf8 b) = stick v := by
  unfold Vt.abortUtf8
  split
  · exact (stick_print _ _).trans rfl
  · rfl

theorem stick_acceptChar (v : Vt) (n : Nat) : stick (v.acceptChar n) = stick v := by
  unfold Vt.acceptChar
  split
  · rfl
  · split <;> exact stick_print _ _

/-- `SO`/`SI` are the two C0 bytes that write a sticky field, so they are the two
excluded here — the reason `Render.charsetAnsi`'s shift state needs a claim of
its own and the rest of the stream can be transparent to it. -/
theorem stick_ctl (v : Vt) (b : UInt8) (h1 : b ≠ 0x0E) (h2 : b ≠ 0x0F) :
    stick (v.ctl b) = stick v := by
  unfold Vt.ctl
  split
  all_goals
    first
    | rfl
    | exact stick_backspace _
    | exact stick_lineFeed _
    | exact stick_print _ _
    | exact absurd rfl h1
    | exact absurd rfl h2

/-- CAN and SUB, which cancel, write no sticky field. -/
theorem stick_cancel (v : Vt) {b : UInt8} (h : (b == 0x18 || b == 0x1A) = true) :
    stick (v.cancel b) = stick v := by
  unfold Vt.cancel
  have h1 : b ≠ 0x0E := by
    rintro rfl
    exact absurd h (by decide)
  have h2 : b ≠ 0x0F := by
    rintro rfl
    exact absurd h (by decide)
  exact stick_ctl _ b h1 h2

theorem stick_high (v : Vt) (p : PState) (b : UInt8) : stick (v.high p b) = stick v := rfl

theorem stick_stepGround (v : Vt) (b : UInt8) (h1 : b ≠ 0x0E) (h2 : b ≠ 0x0F) :
    stick (v.stepGround b) = stick v := by
  unfold Vt.stepGround
  split
  · rfl
  split
  · exact stick_ctl _ _ h1 h2
  split
  · rfl
  split
  · exact stick_acceptChar _ _
  split
  · dsimp only
    split
    · exact (stick_acceptChar _ _).trans rfl
    · rfl
  split
  · exact stick_print _ _
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · exact stick_print _ _

/-! ### The transforms — the four things in a restore stream that DO write a
sticky field. Named, so the `Render` ladder composes them the way `MMap`
composes `Modes` transforms, and so "what can move this field" is a list. -/

/-- `?1049 h`/`l` (also `?47`, `?1047`): the screen switch, which keeps the region, as xterm
keeps it. Mirrors `toAlt`/`toMain` including their idempotence — which is why `alt` has to
be *in* the bundle and not just an output of it. -/
def stAlt (on : Bool) (s : Sticky) : Sticky :=
  match on with
  | true => if s.alt then s else { s with alt := true }
  | false => if s.alt then { s with alt := false } else s

/-- `CSI t ; b r` (DECSTBM), on the arguments after defaults, the bottom's clamp to
the screen and the 1-based decrement — including the receiver-side refusal of a
region of fewer than two lines or one that does not fit, which is why `rows` is in
the bundle. -/
def stStbm (t bo : Nat) (s : Sticky) : Sticky :=
  if t < bo && bo < s.rows then
    { s with
      top := t, bot := bo }
  else s

/-- `ESC ( x` / `ESC ) x`: a charset designation. -/
def stCharset (i x : UInt8) (s : Sticky) : Sticky :=
  if i == 0x28 then { s with g0 := x == 0x30 }
  else if i == 0x29 then { s with g1 := x == 0x30 } else s

/-- `SM`/`RM`: of the fourteen modes `setMode` knows, only the three
screen-switch numbers reach a sticky field. -/
def stSetMode (n : Nat) (on : Bool) (s : Sticky) : Sticky :=
  if n == 47 || n == 1047 || n == 1049 then stAlt on s else s

/-! The transforms' own arithmetic, so the value chain in `Render` can be a
sequence of rewrites rather than one giant `rfl`. -/

theorem stAlt_rows (on : Bool) (s : Sticky) : (stAlt on s).rows = s.rows := by
  unfold stAlt; cases on <;> (dsimp only; split <;> rfl)

theorem stAlt_top (on : Bool) (s : Sticky) : (stAlt on s).top = s.top := by
  unfold stAlt; cases on <;> (dsimp only; split <;> rfl)

theorem stAlt_bot (on : Bool) (s : Sticky) : (stAlt on s).bot = s.bot := by
  unfold stAlt; cases on <;> (dsimp only; split <;> rfl)

theorem stAlt_alt (on : Bool) (s : Sticky) : (stAlt on s).alt = on := by
  unfold stAlt
  cases on
  · dsimp only
    split
    · rfl
    · rename_i h; simpa using h
  · dsimp only
    split
    · rename_i h; exact h
    · rfl

/-- `DECSTBM` accepted: the receiver-side guard is exactly "at least two rows and
it fits". -/
theorem stStbm_of {t bo : Nat} {s : Sticky} (h1 : t < bo) (h2 : bo < s.rows) :
    stStbm t bo s =
      { s with
        top := t, bot := bo } := by
  unfold stStbm; rw [ite_eq_left (by simp [h1, h2])]

theorem stick_toAlt (v : Vt) : stick v.toAlt = stAlt true (stick v) := by
  unfold Vt.toAlt stAlt
  dsimp only
  by_cases h : v.altGrid.isSome = true
  · rw [ite_eq_left h, ite_eq_left (show (stick v).alt = true from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬((stick v).alt = true) from h)]
    rfl

theorem stick_toMain (v : Vt) : stick v.toMain = stAlt false (stick v) := by
  unfold Vt.toMain stAlt
  dsimp only
  rcases hv : v.altGrid with - | x
  · rw [ite_eq_right
        (show ¬((stick v).alt = true) from by
          show ¬(v.altGrid.isSome = true); rw [hv]; simp)]
  · rw [ite_eq_left
        (show (stick v).alt = true from by
          show v.altGrid.isSome = true; rw [hv]; simp)]
    rfl

theorem stick_enterAlt (v : Vt) : stick v.enterAlt = stAlt true (stick v) :=
  stick_toAlt v.saveCursor

theorem stick_leaveAltClear (v : Vt) : stick v.leaveAltClear = stAlt false (stick v) := by
  unfold Vt.leaveAltClear
  split
  · exact stick_toMain v.cleared
  · exact stick_toMain v

/-- Leaving the alternate screen with the cursor restore (`?1049 l`) restores the character sets
DECSC saved for the main screen, which no sticky field holds: the region and the screen move as
`stAlt false` moves them, and the character sets are the saved ones. -/
theorem stick_leaveAlt_restore (v : Vt) :
    ∃ g0 g1 so : Bool,
      stick v.leaveAlt =
        { stAlt false (stick v) with
          g0, g1, so } :=
  ⟨v.toMain.saved.g0Line, v.toMain.saved.g1Line, v.toMain.saved.shiftOut, by
    rw [show
        stick v.leaveAlt =
          { stick v.toMain with
            g0 := v.toMain.saved.g0Line, g1 := v.toMain.saved.g1Line,
            so := v.toMain.saved.shiftOut }
        from rfl,
      stick_toMain]⟩

theorem stick_stepEscInter (v : Vt) (i x : UInt8) (hlo : 0x30 ≤ x) (hhi : x ≤ 0x7E) :
    stick (v.stepEscInter i x) = stCharset i x (stick v) := by
  rw [stepEscInter_final v i x hlo hhi]
  unfold stCharset
  by_cases h28 : (i == 0x28) = true
  · rw [ite_eq_left h28, ite_eq_left h28]; rfl
  · rw [ite_eq_right h28, ite_eq_right h28]
    by_cases h29 : (i == 0x29) = true
    · rw [ite_eq_left h29, ite_eq_left h29]; rfl
    · rw [ite_eq_right h29, ite_eq_right h29]
      rfl

theorem stick_setMode (v : Vt) (n : Nat) (on : Bool) (hr : on = false → n ≠ 1048 ∧ n ≠ 1049) :
    stick (v.setMode true n on) = stSetMode n on (stick v) := by
  unfold stSetMode
  by_cases h : (n == 47 || n == 1047 || n == 1049) = true
  · rw [ite_eq_left h]
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> cases on <;>
      first
      | exact stick_toAlt v
      | exact stick_toMain v
      | exact stick_enterAlt v
      | exact stick_leaveAltClear v
      | exact absurd rfl (hr rfl).2
  · -- every remaining arm writes `modes`, the cursor or the saved slot only
    rw [ite_eq_right h]
    fun_cases Vt.setMode v true n on
    all_goals
      first
      | rfl
      | exact stick_moveTo _ _ _
      | (exfalso; simp_all)

/-- IRM is the only non-private mode we parse, and it is `modes`-only. -/
theorem stick_setMode_plain (v : Vt) (n : Nat) (on : Bool) :
    stick (v.setMode false n on) = stick v := by
  unfold Vt.setMode
  split <;> rename_i hpv
  · exact absurd hpv (by decide)
  · split <;> rfl

/-! ### Conditional sticky preservation through `csiDispatch`

One case-bash over every final byte, so that a new sequence in the emitter cannot
quietly acquire a sticky effect: the three finals that *can* have one are
hypotheses, not omissions. -/

/-- `SM` applies all parameters in order, as a state equation including every
mode's side effects. A first-parameter equation would discard requested modes. -/
theorem csiDispatch_sm (v : Vt) (s : CsiState) (hi : s.ignore = false) (ht : s.takes 0x68 = true) :
    v.csiDispatch s 0x68 = v.setModes (s.priv == 0x3F) s.params.toList true := by
  unfold Vt.csiDispatch;
  rw [ite_eq_right
      (by
        rw [hi, ht]; simp)];
  rfl

theorem csiDispatch_rm (v : Vt) (s : CsiState) (hi : s.ignore = false) (ht : s.takes 0x6C = true) :
    v.csiDispatch s 0x6C = v.setModes (s.priv == 0x3F) s.params.toList false := by
  unfold Vt.csiDispatch;
  rw [ite_eq_right
      (by
        rw [hi, ht]; simp)];
  rfl

/-- Single-mode emitters recover their exact old state equation from the full
parameter list, not just from a fact about its first element. -/
theorem csiDispatch_sm_one (v : Vt) (s : CsiState) (n : Nat) (sub : Bool) (hi : s.ignore = false)
    (hp : s.params = #[(n, sub)]) (ht : s.takes 0x68 = true) :
    v.csiDispatch s 0x68 = v.setMode (s.priv == 0x3F) n true := by
  rw [csiDispatch_sm v s hi ht, hp]
  exact setModes_one v _ n sub true

theorem csiDispatch_rm_one (v : Vt) (s : CsiState) (n : Nat) (sub : Bool) (hi : s.ignore = false)
    (hp : s.params = #[(n, sub)]) (ht : s.takes 0x6C = true) :
    v.csiDispatch s 0x6C = v.setMode (s.priv == 0x3F) n false := by
  rw [csiDispatch_rm v s hi ht, hp]
  exact setModes_one v _ n sub false

/-- `DECSTBM`, likewise as a state equation. -/
theorem csiDispatch_stbm (v : Vt) (s : CsiState) (hi : s.ignore = false) (hp : s.priv = 0) :
    v.csiDispatch s 0x72 =
      (if
          s.arg 0 1 - 1 < min (s.arg 1 v.rows) v.rows - 1 &&
            min (s.arg 1 v.rows) v.rows - 1 < v.rows then
        Vt.moveTo
          { v with
            top := s.arg 0 1 - 1, bot := min (s.arg 1 v.rows) v.rows - 1 }
          0 0
      else v) := by
  unfold Vt.csiDispatch
  rw [ite_eq_right
      (by
        rw [CsiState.gate_unmarked hi hp]; simp)]
  show (if s.priv == 0x3F then _ else _) = _
  rewrite [ite_eq_right (by simp [hp])]
  rfl

theorem stick_csiDispatch_stbm (v : Vt) (s : CsiState) (hi : s.ignore = false) (hp : s.priv = 0) :
    stick (v.csiDispatch s 0x72) =
      stStbm (s.arg 0 1 - 1) (min (s.arg 1 v.rows) v.rows - 1) (stick v) := by
  have hst :
    stStbm (s.arg 0 1 - 1) (min (s.arg 1 v.rows) v.rows - 1) (stick v) =
      (if
          s.arg 0 1 - 1 < min (s.arg 1 v.rows) v.rows - 1 &&
            min (s.arg 1 v.rows) v.rows - 1 < v.rows then
        { stick v with
          top := s.arg 0 1 - 1, bot := min (s.arg 1 v.rows) v.rows - 1 }
      else stick v) := by
    rfl
  rw [csiDispatch_stbm v s hi hp, hst]
  split
  · exact stick_moveTo _ 0 0
  · rfl

/-! #### The preservers, one per final byte the emitters use

Per-final rather than one bash over all thirty: the tail walk
(`Render.csi_tail_proj`) takes the dispatch fact as a *hypothesis*, and every
sequence linger emits has a concrete final byte, so a 30-way case split with a
variable scrutinee would be work nobody needs. The same shape as
`modes_csiDispatch_{cup,sgr,stbm}`. -/

theorem stick_csiDispatch_cup (v : Vt) (s : CsiState) : stick (v.csiDispatch s 0x48) = stick v := by
  rw [frame_csiDispatch_cup]; rfl

theorem stick_csiDispatch_cha (v : Vt) (s : CsiState) : stick (v.csiDispatch s 0x47) = stick v := by
  rw [frame_csiDispatch_cha]; rfl

theorem stick_csiDispatch_sgr (v : Vt) (s : CsiState) : stick (v.csiDispatch s 0x6D) = stick v := by
  rw [frame_csiDispatch_sgr]; rfl

theorem stick_csiDispatch_ed (v : Vt) (s : CsiState) : stick (v.csiDispatch s 0x4A) = stick v := by
  by_cases hi : (s.ignore || !s.takes 0x4A) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]
    show
      stick
          (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
          else v.eraseScreen (s.arg 0 0)) =
        stick v
    split <;> exact stick_eraseScreen _ _

theorem stick_csiDispatch_tbc (v : Vt) (s : CsiState) : stick (v.csiDispatch s 0x67) = stick v := by
  rw [frame_csiDispatch_tbc]; rfl

/-! ### The remaining parser states -/

/-- Four bytes after ESC, read folded, move a sticky field, and no linger stream emits them there:
`RIS` (`ESC c`) resets everything, DECRC (`ESC 8`) restores the character sets a DECSC saved, and
SO and SI, which execute with the ESC pending, shift the character sets. -/
@[reducible]
def EscKeeps (b : UInt8) : Prop := fold b ≠ 0x0E ∧ fold b ≠ 0x0F ∧ fold b ≠ 0x38 ∧ fold b ≠ 0x63

theorem stick_stepEsc (v : Vt) (b : UInt8) (h : EscKeeps b) : stick (v.stepEsc b) = stick v := by
  obtain ⟨h0e, h0f, h38, h63⟩ := h
  unfold Vt.stepEsc
  dsimp only
  generalize fold b = c at h0e h0f h38 h63 ⊢
  split
  · exact stick_cancel _ (by assumption)
  split
  · rfl
  split
  all_goals
    first
    | rfl
    | exact stick_lineFeed _
    | exact stick_reverseIndex _
    | exact absurd rfl h38
    | exact absurd rfl h63
    | ( repeat' split
        all_goals
          first
          | rfl
          | exact stick_ctl _ _ h0e h0f)

/-- An OSC's ESC and the byte after it, folded, as `Vt.stepEsc` reads it. -/
theorem stick_oscEscape (v : Vt) (acc : Array UInt8) (b : UInt8) (h : EscKeeps b) :
    stick (v.oscEscape acc b) = stick v := by
  unfold Vt.oscEscape
  split
  · rfl
  split
  · exact stick_oscFinish _ _
  split
  · rfl
  split
  · rename_i hlt
    have hf : fold b = b :=
      fold_of_lt
        (by
          simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at hlt ⊢
          omega)
    exact stick_ctl _ _ (hf ▸ h.1) (hf ▸ h.2.1)
  · exact stick_stepEsc { v with pstate := .esc } b h

theorem stick_stepOsc (v : Vt) (acc : Array UInt8) (e : Bool) (b : UInt8)
    (h : e = true → EscKeeps (fold b)) : stick (v.stepOsc acc e b) = stick v := by
  unfold Vt.stepOsc
  split
  · exact stick_cancel _ (by assumption)
  split
  · rename_i he
    exact stick_oscEscape _ _ _ (h he)
  repeat' split
  all_goals
    first
    | exact stick_oscFinish _ _
    | rfl

/-! ### `step`, one lemma per incoming parser state

Each is the `stick` analog of `ground_step` / `org_step_of_*`: `abortUtf8` cannot
move a sticky field (it drops pending UTF-8 and nothing else), so the incoming
state selects the arm and the arm's lemma finishes it. -/

/-- REP's character is no sticky field. -/
theorem stick_settle (p : Bool) (w : Vt) : stick (Vt.settle p w) = stick w := rfl

theorem stick_step_of_ground {v : Vt} (b : UInt8) (hg : v.pstate = .ground) (h1 : b ≠ 0x0E)
    (h2 : b ≠ 0x0F) : stick (v.step b) = stick v := by
  rw [step_of_ground b hg]
  exact (stick_stepGround _ b h1 h2).trans (stick_abortUtf8 v b)

theorem stick_step_of_esc {v : Vt} (b : UInt8) (hg : v.pstate = .esc) (h : EscKeeps b) :
    stick (v.step b) = stick v := by
  rw [step_of_esc b hg]
  exact (stick_stepEsc _ b h).trans (stick_abortUtf8 v b)

theorem stick_step_of_osc {v : Vt} {acc : Array UInt8} {e : Bool} (b : UInt8)
    (hg : v.pstate = .osc acc e) (h : e = true → EscKeeps (fold b)) :
    stick (v.step b) = stick v := by
  rw [step_of_osc b hg]
  exact (stick_stepOsc _ acc e b h).trans (stick_abortUtf8 v b)

theorem stick_step_of_escInter {v : Vt} {i : UInt8} (x : UInt8) (hg : v.pstate = .escInter i)
    (hlo : 0x30 ≤ x) (hhi : x ≤ 0x7E) : stick (v.step x) = stCharset i x (stick v) := by
  rw [step_of_escInter x hg, stick_settle, stick_stepEscInter _ i x hlo hhi, stick_abortUtf8]

/-- `SO` and `SI` from ground, the two bytes `stick_ctl` excludes. -/
theorem stick_step_si {v : Vt} (hg : v.pstate = .ground) :
    stick (v.step 0x0F) = { stick v with so := false } := by
  rw [step_of_ground 0x0F hg, stick_settle]
  unfold Vt.stepGround
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [show (v.abortUtf8 0x0F).ctl 0x0F = { (v.abortUtf8 0x0F) with shiftOut := false } from rfl,
    show
      stick { (v.abortUtf8 0x0F) with shiftOut := false } =
        { stick (v.abortUtf8 0x0F) with so := false }
      from rfl,
    stick_abortUtf8]

theorem stick_step_so {v : Vt} (hg : v.pstate = .ground) :
    stick (v.step 0x0E) = { stick v with so := true } := by
  rw [step_of_ground 0x0E hg, stick_settle]
  unfold Vt.stepGround
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [show (v.abortUtf8 0x0E).ctl 0x0E = { (v.abortUtf8 0x0E) with shiftOut := true } from rfl,
    show
      stick { (v.abortUtf8 0x0E) with shiftOut := true } =
        { stick (v.abortUtf8 0x0E) with so := true }
      from rfl,
    stick_abortUtf8]

/-! ## The clamp and the two tables, said out loud

Three pure-core values the tree uses everywhere, stated here once so that no proof
re-derives them inline. The clamp's own range (`clampDim_range`, `clampDim_eq_self_iff`) is
stated beside `Good` in `packages/terminal/Terminal/Proofs/Vt/State.lean`; each theorem
below is the postcondition its callers assume. -/

/-- **`Vt.init` applies the clamp, and the grid it builds is the clamped height.** -/
theorem init_shape (cols rows : Nat) :
    (Vt.init cols rows).cols = clampDim cols ∧
      (Vt.init cols rows).rows = clampDim rows ∧
      (Vt.init cols rows).grid.size = clampDim rows := ⟨rfl, rfl, by simp [Vt.init]⟩

/-- **A 256-colour parameter saturates rather than wraps**, which is why `color256` takes a
`min`: `UInt8.ofNat 256` is `0`, so without it `SGR 38;5;256` would silently select colour 0
instead of 255. -/
theorem color256_saturates : color256 256 = color256 255 := by rfl

/-- **The `ByteArray` convenience is the same machine.** `feedBytes` is the adapter the
`Tests/` and `Verify/` fixtures call (the daemon feeds `List UInt8` through `Mediation.feed`), and
this says it adds nothing — so every theorem stated over `feed` covers those fixtures. -/
theorem feedBytes_eq (v : Vt) (bytes : ByteArray) : v.feedBytes bytes = v.feed bytes.toList := by
  rfl

/-! ## Bytes the parser drops

With no UTF-8 sequence pending, DEL and every C0 control but BEL through SI (0x07 to
0x0F) and ESC leave the whole state unchanged but for REP's character in ground state, after
ESC, within an ESC intermediate or CSI sequence, and within a DCS, SOS, PM or APC body unless
the previous byte was ESC. In ground they clear REP's character, as xterm's do (`Vt.settle`), and
elsewhere they leave it too. The other string states are excluded because these bytes are data
there: an OSC payload collects them, and after ESC within a DCS, SOS, PM or APC body they show
that the ESC did not begin ST, so they clear the pending ESC. The claims are equations because an
invariant also holds for a model that stores DEL as U+FFFD and advances the cursor. -/

/-- With no UTF-8 sequence pending, the abort that starts every step changes nothing. -/
theorem abortUtf8_idle {v : Vt} (b : UInt8) (hu : v.u8need = 0) : v.abortUtf8 b = v := by
  unfold Vt.abortUtf8; rw [ite_eq_right (by simp [hu])]

/-- A byte below 0x80 continues no character. -/
theorem fits_of_lt (v : Vt) {b : UInt8} (h : b < 0x80) : v.fits b = false := by
  have hn : b.toNat < 0x80 := UInt8.lt_iff_toNat_lt.mp h
  have h80 : decide (0x80 ≤ b) = false := by
    simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  have h90 : decide (0x90 ≤ b) = false := by
    simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  have ha0 : decide (0xA0 ≤ b) = false := by
    simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  unfold Vt.fits
  simp only [h80, h90, ha0, Bool.false_and, ite_self]

/-- **A byte below 0x80 leaves no character pending, from any state.** It continues none
(`fits_of_lt`), so it ends whatever the decoder held, and no state's step on it starts one. -/
theorem uz_step_ascii (v : Vt) {b : UInt8} (hb : b < 0x80) : (v.step b).u8need = 0 := by
  have hab : ((v.resume b).abortUtf8 b).u8need = 0 := by
    unfold Vt.abortUtf8
    split
    · rw [un_print]
    · rename_i hne
      simp only [fits_of_lt (v.resume b) hb, Bool.not_false, Bool.and_true,
        decide_eq_true_eq] at hne
      omega
  unfold Vt.step
  dsimp only
  split
  all_goals try simp only [un_stepEscInter, un_stepCsi]
  all_goals
    with_reducible
      first
      | exact hab
      | exact uz_stepGround _ (ascii_lt_c0 hb) hab
      | exact uz_stepEsc _ hab
      | exact uz_stepOsc _ _ _ hab
      | exact uz_stepStr _ _ _ hab

/-- Only ground holds a partial character: the decoder runs in ground alone, and a step that
leaves ground leaves it with no character pending, so a pending character is always read in
ground. `U8Ok`'s companion, which the repaint needs to read a receiver mid-character. -/
def U8Ground (v : Vt) : Prop := v.u8need = 0 ∨ v.pstate = .ground

theorem u8Ground_step {v : Vt} (b : UInt8) (h : U8Ground v) : U8Ground (v.step b) := by
  have hesc : b = 0x1B → ((v.resume b).abortUtf8 b).u8need = 0 := by
    intro hb
    subst hb
    unfold Vt.abortUtf8
    split
    · exact (un_print _ _).trans rfl
    · rename_i hne
      simp only [fits_of_lt (v.resume 0x1B) (show (0x1B : UInt8) < 0x80 by decide), Bool.not_false,
        Bool.and_true, decide_eq_true_eq] at hne
      omega
  have hoff :
    ((v.resume b).abortUtf8 b).pstate ≠ .ground → ((v.resume b).abortUtf8 b).u8need = 0 := by
    intro hne
    rw [ps_abortUtf8] at hne
    have hv : v.u8need = 0 := by
      rcases h with h0 | hg
      · exact h0
      · exact
          absurd
            (by
              rw [resume_of_ps b
                  (by
                    rw [hg]; nofun),
                hg])
            hne
    have hr : (v.resume b).u8need = 0 := (un_resume v b).trans hv
    rw [abortUtf8_idle b hr]
    exact hr
  unfold Vt.step
  dsimp only
  generalize (v.resume b).abortUtf8 b = u at hesc hoff
  unfold U8Ground
  split
  · rename_i hg
    by_cases hb : b = 0x1B
    · left
      subst hb
      show (u.stepGround 0x1B).u8need = 0
      unfold Vt.stepGround
      rw [ite_eq_left (by decide)]
      exact hesc rfl
    · right
      show (u.stepGround b).pstate = .ground
      rw [ps_stepGround u b hb, hg]
  · rename_i hg
    left
    have h0 :=
      hoff
        (by
          rw [hg]; nofun)
    show (u.stepEsc b).u8need = 0
    rcases u8pair_stepEsc u b with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · rename_i i hg
    left
    have h0 :=
      hoff
        (by
          rw [hg]; nofun)
    exact (un_stepEscInter u i b).trans h0
  · rename_i s hg
    left
    have h0 :=
      hoff
        (by
          rw [hg]; nofun)
    exact (un_stepCsi u s b).trans h0
  · rename_i acc e hg
    left
    have h0 :=
      hoff
        (by
          rw [hg]; nofun)
    show (u.stepOsc acc e b).u8need = 0
    rcases u8pair_stepOsc u acc e b with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · rename_i sos e hg
    left
    have h0 :=
      hoff
        (by
          rw [hg]; nofun)
    show (u.stepStr sos e b).u8need = 0
    rcases u8pair_stepStr u sos e b with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · right
    rfl

theorem u8Ground_feed : ∀ (bs : List UInt8) {v : Vt}, U8Ground v → U8Ground (v.feed bs) :=
  fun bs {v} h => invariant_foldl U8Ground Vt.step (fun _ b hw => u8Ground_step b hw) bs v h

/-- The door fixes `pstate := .ground`, as it fixes the decoder (`ofDecoded_u8Ok`). -/
theorem ofDecoded_u8Ground {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    U8Ground v := by
  obtain ⟨-, rfl, -⟩ := ofDecoded_eq_some h
  exact .inl (fit_u8need _)

/-- **A pending character is read in ground, in every state a live session can hold.** -/
theorem u8Ground_of_liveReachable {v : Vt} (h : LiveReachableVt v) : U8Ground v := by
  induction h with
  | init c r => exact .inl rfl
  | feed _ bytes ih => exact u8Ground_feed bytes ih
  | @resize w _ c r
    ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := resize_with w c r
    rw [hw]
    exact ih
  | quiesce _ _ => exact .inl rfl
  | ofDecoded hd => exact ofDecoded_u8Ground hd

/-- A C0 control or DEL prints nothing, in any state. -/
theorem prints_ctl (v : Vt) {b : UInt8} (h : b < 0x20 ∨ b = 0x7F) : v.prints b = false := by
  have hn : b.toNat < 0x20 ∨ b.toNat = 0x7F := by
    rcases h with h | rfl
    · exact .inl (UInt8.lt_iff_toNat_lt.mp h)
    · exact .inr rfl
  have hf : v.fits b = false :=
    fits_of_lt v
      (by
        rw [UInt8.lt_iff_toNat_lt]; simp only [UInt8.reduceToNat]; omega)
  have hA : (decide (0x20 ≤ b) && decide (b < 0x7F)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le,
      UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
    omega
  have hB : decide (0x80 ≤ b) = false := by
    simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  have hC : decide (0xF5 ≤ b) = false := by
    simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  unfold Vt.prints
  simp only [hA, hB, hC, hf, Bool.false_and, Bool.and_false, Bool.or_false]

/-- **DEL is inert but for REP's character.** With no UTF-8 sequence pending, DEL leaves the
state as `Vt.settle` leaves it, with nothing printed: REP's character cleared in ground state and
the state unchanged after ESC, within an ESC intermediate or CSI sequence, and within a DCS, SOS,
PM or APC body. Three states keep it on purpose: an OSC payload collects it with the title text,
after ESC within a string it keeps the ESC pending, and after a held C1 byte it continues the
sequence that byte was in. -/
theorem step_del_inert {v : Vt} (hu : v.u8need = 0) (hosc : ∀ acc e, v.pstate ≠ .osc acc e)
    (hstr : ∀ sos, v.pstate ≠ .str sos true) (hc1 : ∀ p, v.pstate ≠ .c1 p) :
    v.step 0x7F = Vt.settle false v := by
  have hab := abortUtf8_idle 0x7F hu
  have hpr : v.prints 0x7F = false := prints_ctl v (.inr rfl)
  rcases hp : v.pstate with _ | _ | i | s | ⟨acc, e⟩ | ⟨sos, e⟩ | p
  · rw [step_of_ground 0x7F hp, hab, hpr]
    rfl
  · rw [step_of_esc 0x7F hp, hab, hpr]
    rfl
  · rw [step_of_escInter 0x7F hp, hab, hpr]
    show Vt.settle false { v with pstate := .escInter i } = _
    rw [← hp]
  · rw [step_of_csi 0x7F hp, hab, hpr]
    rfl
  · exact absurd hp (hosc acc e)
  · cases e
    · rw [step_of_str 0x7F hp, hab, hpr]
      show Vt.settle false { v with pstate := .str sos false } = _
      rw [← hp]
    · exact absurd hp (hstr sos)
  · exact absurd hp (hc1 p)

/-- **The C0 controls `ctl` ignores are inert but for REP's character**: every byte below 0x20
except BEL through SI (0x07 to 0x0F), CAN, SUB and ESC. With no UTF-8 sequence pending they leave
the state as DEL does (`step_del_inert`); an OSC payload collects them, after ESC within a string
they keep the ESC pending, and after a held C1 byte they drop the sequence that byte was in. -/
theorem step_c0_inert {v : Vt} {b : UInt8} (hc0 : b < 0x20) (hact : b < 0x07 ∨ 0x0F < b)
    (hesc : b ≠ 0x1B) (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) (hu : v.u8need = 0)
    (hosc : ∀ acc e, v.pstate ≠ .osc acc e) (hstr : ∀ sos, v.pstate ≠ .str sos true)
    (hc1 : ∀ p, v.pstate ≠ .c1 p) : v.step b = Vt.settle false v := by
  have hab := abortUtf8_idle b hu
  have hpr : v.prints b = false := prints_ctl v (.inl hc0)
  -- the stages' byte tests, read as numbers below 32 and not 24, 26 or 27
  have hn : b.toNat < 32 := UInt8.lt_iff_toNat_lt.mp hc0
  have h27 : b.toNat ≠ 27 := fun h => hesc (UInt8.toNat_inj.mp h)
  have h24 : b.toNat ≠ 24 := fun h => hcan (UInt8.toNat_inj.mp h)
  have h26 : b.toNat ≠ 26 := fun h => hsub (UInt8.toNat_inj.mp h)
  have hf : fold b = b :=
    fold_of_lt
      (by
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
        omega)
  have hcancel : (b == 0x18 || b == 0x1A) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨hcan, hsub⟩
  have hhigh : ¬0x80 ≤ b := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
    omega
  have hctl : v.ctl b = v := by
    unfold Vt.ctl; split <;> simp_all
  rcases hp : v.pstate with _ | _ | i | s | ⟨acc, e⟩ | ⟨sos, e⟩ | p
  · rw [step_of_ground b hp, hab, hpr]
    unfold Vt.stepGround
    rw [ite_eq_right (by simpa using hesc), ite_eq_left hc0, hctl]
  · rw [step_of_esc b hp, hab, hpr]
    unfold Vt.stepEsc
    dsimp only
    rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
    split
    all_goals
      first
      | (exfalso; simp_all; done)
      |
        simp (disch := omega) only [ge_iff_le, UInt8.le_iff_toNat_le, Bool.and_eq_true,
          decide_eq_true_eq, UInt8.reduceToNat, ite_eq_right, hctl]
  · rw [step_of_escInter b hp, hab, hpr]
    unfold Vt.stepEscInter
    dsimp only
    rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
    simp (disch := omega) only [ge_iff_le, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, beq_iff_eq,
      ← UInt8.toNat_inj, Bool.and_eq_true, decide_eq_true_eq, UInt8.reduceToNat, ite_eq_right,
      ite_eq_left, hctl]
  · rw [step_of_csi b hp, hab, hpr]
    unfold Vt.stepCsi
    dsimp only
    rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
    simp (disch := omega) only [ge_iff_le, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, beq_iff_eq,
      ← UInt8.toNat_inj, Bool.and_eq_true, decide_eq_true_eq, UInt8.reduceToNat, ite_eq_right,
      ite_eq_left, hctl]
  · exact absurd hp (hosc acc e)
  · cases e
    · rw [step_of_str b hp, hab, hpr]
      unfold Vt.stepStr
      rw [hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right (by simp),
        ite_eq_right (by simpa using hesc),
        ite_eq_right
          (by
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
            intro h7
            subst h7
            exact absurd hact (by decide)),
        ← hp]
    · exact absurd hp (hstr sos)
  · exact absurd hp (hc1 p)

/-! ## Repeat counts saturate

CHT, CBT, SU and SD take a count from input, and `Vt.repeatAtMost` clamps it by a screen
measurement. Of the statements below, only SU's need that clamp to hold: without it, SU
over the whole primary screen pushes one more blank row onto history for each scroll
past the screen's height, which falsifies the SU half of `csiDispatch_scroll_saturates`
and `csiDispatch_su_history`. The tab and SD statements hold either way. Tabs move only
the cursor, which stops at a margin within `cols` moves, and past their caps SD, IL and
DL leave the same blank rows and push no history. The repeat bounds of CHT, CBT, SD, IL
and DL therefore rest on `repeatAtMost_eq_repeat`, which pins the helper's clamp, and on
the loop gate in `scripts/gates.sh`, which rejects a loop that counts a CSI parameter
directly. -/

/-- **SU and SD saturate at the region's height.** Any two counts of at least
`v.bot - v.top + 1` dispatch to the same state, so `CSI 65535 S` on a region of `h` rows
is `CSI h S`. -/
theorem csiDispatch_scroll_saturates (v : Vt) {s t : CsiState} (hs : s.ignore = false)
    (ht : t.ignore = false) (hsp : s.priv = 0) (htp : t.priv = 0) (hsz : s.params.size ≤ 1)
    (htz : t.params.size ≤ 1) (hsn : v.bot - v.top + 1 ≤ s.arg 0 1)
    (htn : v.bot - v.top + 1 ≤ t.arg 0 1) :
    v.csiDispatch s 0x53 = v.csiDispatch t 0x53 ∧ v.csiDispatch s 0x54 = v.csiDispatch t 0x54 := by
  unfold Vt.csiDispatch
  simp only [CsiState.gate_unmarked hs hsp, CsiState.gate_unmarked ht htp, Bool.false_eq_true, hsz,
    htz, ↓reduceIte, repeatAtMost_eq_repeat, Nat.min_eq_right hsn, Nat.min_eq_right htn, and_self]

/-- **CHT and CBT saturate at the screen's width.** Any two counts of at least `v.cols`
dispatch to the same state. -/
theorem csiDispatch_tab_saturates (v : Vt) {s t : CsiState} (hs : s.ignore = false)
    (ht : t.ignore = false) (hsp : s.priv = 0) (htp : t.priv = 0) (hsn : v.cols ≤ s.arg 0 1)
    (htn : v.cols ≤ t.arg 0 1) :
    v.csiDispatch s 0x49 = v.csiDispatch t 0x49 ∧ v.csiDispatch s 0x5A = v.csiDispatch t 0x5A := by
  unfold Vt.csiDispatch
  simp only [CsiState.gate_unmarked hs hsp, CsiState.gate_unmarked ht htp, Bool.false_eq_true,
    ite_false, repeatAtMost_eq_repeat, Nat.min_eq_right hsn, Nat.min_eq_right htn, and_self]

/-- **One SU adds at most the region's height to history.** Whatever the count, the new
history is the old ring with at most `v.bot - v.top + 1` rows pushed, one region's rows
rather than a ring of blanks. -/
theorem csiDispatch_su_history (v : Vt) (s : CsiState) :
    ∃ rows : List (Row × End),
      rows.length ≤ v.bot - v.top + 1 ∧ (v.csiDispatch s 0x53).sb = v.sb.pushAll rows := by
  -- each scroll pushes the evicted row, with how it ends, or nothing
  have one (w : Vt) : w.scrollUp.sb = w.sb ∨ ∃ r e, w.scrollUp.sb = w.sb.push r e := by
    have hsb :
      w.scrollUp.sb =
        if (w.top == 0 && w.altGrid.isNone) = true then w.sb.push (w.getRow w.top) (w.rowEnd w.top)
        else w.sb :=
      sb_scrollUpIn_true w w.top w.bot
    by_cases h : (w.top == 0 && w.altGrid.isNone) = true
    · exact Or.inr ⟨w.getRow w.top, w.rowEnd w.top, by rw [hsb, ite_eq_left h]⟩
    · exact Or.inl (by rw [hsb, ite_eq_right h])
  have pushes (k : Nat) :
    ∃ rows : List (Row × End),
      rows.length ≤ k ∧ (Nat.repeat Vt.scrollUp k v).sb = v.sb.pushAll rows := by
    induction k with
    | zero => exact ⟨[], Nat.le_refl 0, rfl⟩
    | succ k ih =>
      obtain ⟨rows, hl, he⟩ := ih
      rcases one (Nat.repeat Vt.scrollUp k v) with h | ⟨r, e, h⟩
      · exact ⟨rows, by omega, h.trans he⟩
      · refine ⟨rows ++ [(r, e)], by simpa using Nat.succ_le_succ hl, ?_⟩
        unfold Ring.pushAll at he ⊢
        rw [List.foldl_append, ← he]
        exact h
  unfold Vt.csiDispatch
  split
  · exact ⟨[], Nat.zero_le _, rfl⟩
  · obtain ⟨rows, hl, he⟩ := pushes (min (s.arg 0 1) (v.bot - v.top + 1))
    refine ⟨rows, Nat.le_trans hl (Nat.min_le_right _ _), ?_⟩
    rw [← he]
    simp only [repeatAtMost_eq_repeat]

/-! ## Boundaries for injected titles

An ESC intermediate is pending until a final byte, even for sequences the emulator
does not interpret. DEL cannot publish a boundary in CSI, ESC or an intermediate
sequence. These claims allow any receiver title, screen, CSI parameters and UTF-8
state; only the parser state and the byte class select the transition.
-/

/-- The title is not written by a control. -/
theorem title_ctl (v : Vt) (b : UInt8) : (v.ctl b).title = v.title := by
  unfold Vt.ctl
  split
  all_goals
    first
    | rfl
    | rw [frame_backspace]
    | rw [frame_tab]
    | rw [frame_lineFeed]
    | exact congrArg OffScreen.title (off_print _ _)

/-- …nor by the decoder's abort. -/
theorem title_abortUtf8 (v : Vt) (b : UInt8) : (v.abortUtf8 b).title = v.title := by
  unfold Vt.abortUtf8
  split
  · exact congrArg OffScreen.title (off_print _ _)
  · rfl

/-- A byte below 0x80 that is neither CAN nor SUB reads as itself inside a sequence: no fold, no
cancel and no C1 byte. -/
theorem plain_byte {b : UInt8} (hb : b < 0x80) (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) :
    fold b = b ∧ (b == 0x18 || b == 0x1A) = false ∧ ¬0x80 ≤ b := by
  refine ⟨fold_of_lt ?_, ?_, ?_⟩
  · simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at hb ⊢
    omega
  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨hcan, hsub⟩
  · simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at hb ⊢
    omega

/-- Every byte in the full ESC intermediate range opens a pending sequence. -/
theorem stepEsc_intermediate (v : Vt) (b : UInt8) (hlo : 0x20 ≤ b) (hhi : b ≤ 0x2F) :
    v.stepEsc b = { v with pstate := .escInter b } := by
  obtain ⟨hf, hcancel, hhigh⟩ :=
    plain_byte (b := b)
      (by
        simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at hhi ⊢; omega)
      (by
        rintro rfl; exact absurd hlo (by decide))
      (by
        rintro rfl; exact absurd hlo (by decide))
  unfold Vt.stepEsc
  dsimp only
  rw [hf, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
  split
  all_goals
    first
    | exact False.elim ((of_decide_eq_false rfl) hhi)
    | exact False.elim ((of_decide_eq_false rfl) hlo)
    | simp [hlo, hhi]

/-- The shared parser uses that transition even with a pending UTF-8 decoder. -/
theorem step_esc_intermediate {v : Vt} (b : UInt8) (hp : v.pstate = .esc) (hlo : 0x20 ≤ b)
    (hhi : b ≤ 0x2F) : v.step b = { (v.abortUtf8 b) with pstate := .escInter b } := by
  rw [step_of_esc b hp, stepEsc_intermediate _ b hlo hhi]
  exact settle_of_ps _ (by simp)

/-- Further intermediates, controls and DEL retain a pending parser and the receiver's title. A
new ESC has its own restart transition below, CAN and SUB cancel the sequence, and a byte from
0x80 is folded or meets `Vt.high`. -/
theorem step_escInter_pending {v : Vt} {i : UInt8} (b : UInt8) (hp : v.pstate = .escInter i)
    (hb : b < 0x80) (hf : ¬(0x30 ≤ b ∧ b ≤ 0x7E)) (he : b ≠ 0x1B) (hcan : b ≠ 0x18)
    (hsub : b ≠ 0x1A) :
    (∃ j, (v.step b).pstate = .escInter j) ∧ (v.step b).windowTitle = v.windowTitle := by
  obtain ⟨hfold, hcancel, hhigh⟩ := plain_byte hb hcan hsub
  rw [step_of_escInter b hp]
  unfold Vt.stepEscInter
  dsimp only
  rw [hfold, hcancel, ite_eq_right Bool.false_ne_true, ite_eq_right hhigh]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hf, ite_false, beq_eq_false_iff_ne.mpr he,
    Bool.false_eq_true]
  have ht := title_abortUtf8 v b
  split
  · exact ⟨⟨_, rfl⟩, ht⟩
  split
  · exact ⟨⟨i, (ps_ctl _ _).trans ((ps_abortUtf8 _ _).trans hp)⟩, (title_ctl _ _).trans ht⟩
  · exact ⟨⟨_, rfl⟩, ht⟩

/-- Discarding scrollback after each byte cannot introduce a false boundary.
The observer waits through the whole unfinished sequence, preserving its title. -/
theorem observe_escInter_pending (bytes : List UInt8) {v : Vt} {i : UInt8}
    (hp : v.pstate = .escInter i)
    (hb : ∀ b ∈ bytes, b < 0x80 ∧ ¬(0x30 ≤ b ∧ b ≤ 0x7E) ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    (∃ j, (v.observe bytes).pstate = .escInter j) ∧
      (v.observe bytes).atBoundary = false ∧ (v.observe bytes).windowTitle = v.windowTitle := by
  induction bytes generalizing v i with
  | nil => exact ⟨⟨i, hp⟩, by simp [Vt.observe, Vt.atBoundary, hp], rfl⟩
  | cons b bs ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb b (by simp)
    obtain ⟨⟨j, hj⟩, ht⟩ := step_escInter_pending b hp h1 h2 h3 h4 h5
    have hi := ih (v := { (v.step b) with sb := {} }) hj (fun c hc => hb c (by simp [hc]))
    exact ⟨hi.1, hi.2.1, hi.2.2.trans ht⟩

/-- Starting after ESC, any intermediate followed by any unfinished suffix
keeps the public title observer away from a write boundary. -/
theorem observe_esc_intermediates (i : UInt8) (bytes : List UInt8) {v : Vt} (hp : v.pstate = .esc)
    (hlo : 0x20 ≤ i) (hhi : i ≤ 0x2F)
    (hb : ∀ b ∈ bytes, b < 0x80 ∧ ¬(0x30 ≤ b ∧ b ≤ 0x7E) ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) :
    (v.observe (i :: bytes)).atBoundary = false ∧
      (v.observe (i :: bytes)).windowTitle = v.windowTitle := by
  change
    (Vt.observe { (v.step i) with sb := {} } bytes).atBoundary = false ∧
      (Vt.observe { (v.step i) with sb := {} } bytes).windowTitle = _
  rw [step_esc_intermediate i hp hlo hhi]
  have h :=
    observe_escInter_pending bytes (v :=
      { (v.abortUtf8 i) with
        pstate := .escInter i, sb := {} })
      rfl hb
  exact ⟨h.2.1, h.2.2.trans (title_abortUtf8 v i)⟩

/-- A final completes both the control sequence and any stray partial UTF-8
decoder, so waiting for an intermediate sequence does not block forever. -/
theorem step_escInter_final_boundary {v : Vt} {i : UInt8} (b : UInt8) (hp : v.pstate = .escInter i)
    (hlo : 0x30 ≤ b) (hhi : b ≤ 0x7E) :
    (v.step b).atBoundary = true ∧ (v.step b).windowTitle = v.windowTitle := by
  have ha : b < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt]
    rw [UInt8.le_iff_toNat_le] at hhi
    change b.toNat ≤ 126 at hhi
    change b.toNat < 128
    omega
  have hu : (v.abortUtf8 b).u8need = 0 := by
    unfold Vt.abortUtf8
    split
    · exact un_print _ _
    · rename_i h
      have hf := fits_of_lt v ha
      simp only [hf, Bool.not_false, Bool.and_true, decide_eq_true_eq, Nat.not_lt] at h
      omega
  rw [step_of_escInter b hp, stepEscInter_final _ i b hlo hhi]
  have ht := title_abortUtf8 v b
  repeat' split
  all_goals constructor
  all_goals
    first
    | simpa [Vt.atBoundary, Vt.settle] using hu
    | exact ht

/-- ESC abandons an intermediate sequence by starting a new ESC sequence,
never by briefly reporting a boundary where an OSC title could be injected. -/
theorem step_escInter_restart {v : Vt} {i : UInt8} (hp : v.pstate = .escInter i) :
    (v.step 0x1B).pstate = .esc ∧
      (v.step 0x1B).atBoundary = false ∧ (v.step 0x1B).windowTitle = v.windowTitle := by
  rw [step_of_escInter 0x1B hp]
  refine ⟨rfl, rfl, ?_⟩
  exact title_abortUtf8 v 0x1B

/-- DEL leaves the entire parser state intact, including every CSI parameter
and the selected charset bank; in ground state it stores nothing and moves no
cursor. Its only possible effects are UTF-8 neutralization and, in ground, clearing REP's
character. -/
theorem step_del_preserves_parser {v : Vt}
    (hp :
      v.pstate = .ground ∨
        v.pstate = .esc ∨ (∃ i, v.pstate = .escInter i) ∨ (∃ s, v.pstate = .csi s)) :
    v.step 0x7F = Vt.settle false (v.abortUtf8 0x7F) := by
  have hu : (v.abortUtf8 0x7F).u8need = 0 := by
    unfold Vt.abortUtf8
    split
    · exact un_print _ _
    · rename_i h
      have hf := fits_of_lt v (b := 0x7F) (by decide)
      simp only [hf, Bool.not_false, Bool.and_true, decide_eq_true_eq, Nat.not_lt] at h
      omega
  have hps := ps_abortUtf8 v 0x7F
  have hc1 : ∀ p, v.pstate ≠ .c1 p := by
    intro p h
    rcases hp with h' | h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] at h <;> cases h
  have hw :=
    step_del_inert hu (fun _ _ h => by rcases hp with h' | h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp_all)
      (fun _ h => by rcases hp with h' | h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp_all)
      (fun _ h => by rcases hp with h' | h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp_all)
  have hstep : v.step 0x7F = (v.abortUtf8 0x7F).step 0x7F := by
    unfold Vt.step
    dsimp only
    rw [resume_of_ps 0x7F hc1,
      resume_of_ps 0x7F
        (by
          rw [hps]; exact hc1),
      abortUtf8_idle 0x7F hu]
  rw [hstep, hw]

/-- The public observer cannot permit title output after DEL in an incomplete
CSI, ESC or intermediate sequence; the application title remains unchanged. -/
theorem observe_del_boundary {v : Vt}
    (hp : v.pstate = .esc ∨ (∃ i, v.pstate = .escInter i) ∨ (∃ s, v.pstate = .csi s)) :
    (v.observe [0x7F]).pstate = v.pstate ∧
      (v.observe [0x7F]).atBoundary = false ∧ (v.observe [0x7F]).windowTitle = v.windowTitle := by
  change (v.step 0x7F).pstate = _ ∧ (v.step 0x7F).atBoundary = false ∧ (v.step 0x7F).windowTitle = _
  rw [step_del_preserves_parser (Or.inr hp)]
  refine ⟨ps_abortUtf8 _ _, ?_, title_abortUtf8 _ _⟩
  rcases hp with hp | ⟨i, hp⟩ | ⟨s, hp⟩ <;> simp [Vt.atBoundary, ps_abortUtf8, hp]

theorem atBoundary_iff (v : Vt) : v.atBoundary = true ↔ v.pstate = .ground ∧ v.u8need = 0 := by
  simp [Vt.atBoundary]

/-- Observing a concatenation is observing each part in turn. -/
public theorem observe_append (v : Vt) (a b : List UInt8) :
    v.observe (a ++ b) = (v.observe a).observe b := by simp [Vt.observe, List.foldl_append]

/-- Every observer byte is the existing parser step, changing only discarded
history. In particular its title, parser state and partial UTF-8 agree exactly. -/
theorem observe_singleton (v : Vt) (b : UInt8) : v.observe [b] = { (v.step b) with sb := {} } := rfl

theorem observe_no_history (v : Vt) (bytes : List UInt8) (h : v.sb = {}) :
    (v.observe bytes).sb = {} := invariant_foldl (·.sb = {}) _ (fun _ _ _ => rfl) bytes v h

theorem observe_good (v : Vt) (bytes : List UInt8) (h : Good v) : Good (v.observe bytes) :=
  invariant_foldl Good (fun w b => { (w.step b) with sb := {} })
    (fun _ b hw => { Good.step b hw with sbLe := by simp [Ring.size, sbCap] }) bytes v h

/-- Discarding history preserves every invariant required of a public VT
transformer; screen shape and parser state still come from the usual step. -/
theorem observe_invariants (v : Vt) (bytes : List UInt8) (hr : Renderable v) (hu : U8Ok v)
    (ht : TabsOk v) (hc : CsiOk v) :
    Renderable (v.observe bytes) ∧
      U8Ok (v.observe bytes) ∧ TabsOk (v.observe bytes) ∧ CsiOk (v.observe bytes) :=
  invariant_foldl (fun w => Renderable w ∧ U8Ok w ∧ TabsOk w ∧ CsiOk w)
    (fun w b => { (w.step b) with sb := {} })
    (fun _ b hw =>
      ⟨renderable_congr (renderable_step hw.1 b) rfl rfl rfl rfl rfl, u8Ok_step b hw.2.1,
        tabsOk_step b hw.2.2.1, csiOk_step hw.2.2.2 b⟩)
    bytes v ⟨hr, hu, ht, hc⟩

theorem observe_dims (v : Vt) (bytes : List UInt8) (h : Good v) :
    (v.observe bytes).colCount = v.colCount ∧ (v.observe bytes).rowCount = v.rowCount := by
  have hi :=
    invariant_foldl (fun w => Good w ∧ dims w = dims v) (fun w b => { (w.step b) with sb := {} })
      (fun w b hw =>
        ⟨{ Good.step b hw.1 with sbLe := by simp [Ring.size, sbCap] },
          (dims_step b hw.1).trans hw.2⟩)
      bytes v ⟨h, rfl⟩
  exact Prod.mk.inj hi.2

/-! ## What a terminal shows

The observations the headline theorems read: on a fresh terminal, after a resize and after
forgetting partial parser state, in general; and after a few short inputs to a fresh terminal,
which a terminal that ignored its input would fail. -/

/-- A fresh terminal has the clamped size, blank rows, the cursor at the top left, default
modes and pen, no history, the whole screen as its scroll region, ASCII character sets with G0
selected, the main screen current, an empty title, and its parser at a boundary. -/
theorem init_observed (cols rows : Nat) :
    (Vt.init cols rows).colCount = clampDim cols ∧
      (Vt.init cols rows).rowCount = clampDim rows ∧
      (∀ y < clampDim rows,
        (Vt.init cols rows).getRow y = Array.replicate (clampDim cols) ({} : Cell)) ∧
      (Vt.init cols rows).cursorPos = (0, 0) ∧
      (Vt.init cols rows).getModes = {} ∧
      (Vt.init cols rows).getPen = {} ∧
      (Vt.init cols rows).scrollback = [] ∧
      stick (Vt.init cols rows) =
        { rows := clampDim rows, top := 0, bot := clampDim rows - 1, g0 := false, g1 := false,
          so := false, alt := false } ∧
      (Vt.init cols rows).windowTitle = "" ∧ (Vt.init cols rows).atBoundary = true := by
  refine ⟨rfl, rfl, fun y hy => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Vt.getRow, Vt.init, blankRow, Cell.erased, Array.getD, hy]

/-- A resize sets the clamped size and keeps every mode but a synchronized update, the pen, the
title and the parser state. What it does to the screen, the cursor and the history is
`resized_resize`'s, and to a synchronized update `resize_sync`'s. -/
theorem resize_observed (v : Vt) (cols rows : Nat) :
    (v.resize cols rows).colCount = clampDim cols ∧
      (v.resize cols rows).rowCount = clampDim rows ∧
      { (v.resize cols rows).getModes with synchronized := v.getModes.synchronized } = v.getModes ∧
      (v.resize cols rows).getPen = v.getPen ∧
      (v.resize cols rows).windowTitle = v.windowTitle ∧
      (v.resize cols rows).atBoundary = v.atBoundary := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := resize_with v cols rows
  rw [hw]
  exact ⟨rfl, rfl, by split <;> rfl, rfl, rfl, rfl⟩

/-- **A resize that changes the size closes a synchronized update**, as the client's terminal,
resized with the session, closes its own. -/
theorem resize_sync (v : Vt) (cols rows : Nat)
    (resized : clampDim cols ≠ v.colCount ∨ clampDim rows ≠ v.rowCount) :
    (v.resize cols rows).getModes.synchronized = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := resize_with v cols rows
  rw [hw]
  show
    (if clampDim cols = v.cols ∧ clampDim rows = v.rows then v.modes
        else { v.modes with synchronized := false }).synchronized =
      false
  rw [ite_eq_right (fun h => resized.elim (fun h1 => h1 h.1) (fun h2 => h2 h.2))]

/-- Forgetting partial parser state puts the parser at a boundary and keeps everything the
terminal shows. -/
theorem quiesce_observed (v : Vt) :
    v.quiesce.atBoundary = true ∧
      v.quiesce.colCount = v.colCount ∧
      v.quiesce.rowCount = v.rowCount ∧
      (∀ y, v.quiesce.getRow y = v.getRow y) ∧
      v.quiesce.cursorPos = v.cursorPos ∧
      v.quiesce.getModes = v.getModes ∧
      v.quiesce.getPen = v.getPen ∧
      v.quiesce.scrollback = v.scrollback ∧
      stick v.quiesce = stick v ∧ v.quiesce.windowTitle = v.windowTitle :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Printing `A` on a fresh two-column, one-row terminal puts it under the cursor and moves the
cursor right; a line feed on that bottom row then moves the row into the history. -/
theorem print_observed :
    ((Vt.init 2 1).feed [0x41]).getRow 0 = #[{ base := 'A' }, {}] ∧
      ((Vt.init 2 1).feed [0x41]).cursorPos = (1, 0) ∧
      ((Vt.init 2 1).feed [0x41, 0x0A]).scrollback = [#[{ base := 'A' }, {}]] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- On a fresh terminal, SGR 1 makes the pen bold, DECSET 6 turns on origin mode, DECSTBM sets
the scroll region, `ESC ( 0` and `ESC ) 0` give G0 and G1 the DEC line-drawing set and SO
shifts to G1, DECSET 1049 switches to the alternate screen, and a lone ESC leaves the parser
inside a control sequence. -/
theorem controls_observed :
    ((Vt.init 2 1).feed [0x1B, 0x5B, 0x31, 0x6D]).getPen = { bold := true } ∧
      ((Vt.init 2 1).feed [0x1B, 0x5B, 0x3F, 0x36, 0x68]).getModes = { origin := true } ∧
      stick ((Vt.init 1 3).feed [0x1B, 0x5B, 0x32, 0x3B, 0x33, 0x72]) =
        { rows := 3, top := 1, bot := 2, g0 := false, g1 := false, so := false, alt := false } ∧
      stick ((Vt.init 1 3).feed [0x1B, 0x28, 0x30, 0x1B, 0x29, 0x30, 0x0E]) =
        { rows := 3, top := 0, bot := 2, g0 := true, g1 := true, so := true, alt := false } ∧
      stick ((Vt.init 1 3).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68]) =
        { rows := 3, top := 0, bot := 2, g0 := false, g1 := false, so := false, alt := true } ∧
      ((Vt.init 2 1).feed [0x1B]).atBoundary = false :=
  ⟨by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel⟩

/-- A quiet parser is what `quiesce` leaves: forgetting the partial parser state of a terminal
whose parser holds none changes nothing. -/
theorem quiesce_of_quiet {v : Vt} (h : v.quiet = true) : v.quiesce = v := by
  simp only [Vt.quiet, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, ha⟩ := h
  cases v
  simp_all [Vt.quiesce]

end Terminal.Vt
