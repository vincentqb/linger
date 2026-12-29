module

import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Cut
public import Terminal.CoreSpec

namespace Terminal.Vt

@[simp]
theorem colCount_eq (v : Vt) : v.colCount = v.cols := rfl

@[simp]
theorem rowCount_eq (v : Vt) : v.rowCount = v.rows := rfl

@[simp]
theorem cursorPos_eq (v : Vt) : v.cursorPos = (v.cursor.x, v.cursor.y) := rfl

@[simp]
theorem inAlt_eq (v : Vt) : v.inAlt = v.altGrid.isSome := rfl

@[simp]
theorem getModes_eq (v : Vt) : v.getModes = v.modes := rfl

@[simp]
theorem getPen_eq (v : Vt) : v.getPen = v.pen := rfl

@[simp]
theorem scrollback_eq (v : Vt) : v.scrollback = v.sb.toList := rfl

theorem fold_of_lt {b : UInt8} (h : b < 0xA0) : fold b = b := by
  unfold fold
  rw [ite_eq_right]
  rintro ⟨h1, -⟩
  simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h h1
  omega

theorem fold_of_le_7e {b : UInt8} (h : b ≤ 0x7E) : fold b = b :=
  fold_of_lt
    (by
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h ⊢; omega)

theorem fold_fold (b : UInt8) : fold (fold b) = fold b := by
  by_cases h : 0xA0 ≤ b ∧ b < 0xFF
  · have e : fold b = b - 0x80 := by
      unfold fold; simp only [h, and_self, ↓reduceIte]
    rw [e]
    apply fold_of_lt
    obtain ⟨h1, h2⟩ := h
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2 ⊢
    rw [UInt8.toNat_sub_of_le _ _
        (by
          simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega)]
    simp only [UInt8.reduceToNat]
    omega
  · have e : fold b = b := by
      unfold fold; simp only [h, ↓reduceIte]
    rw [e, e]

theorem stepEscInter_final (v : Vt) (i b : UInt8) (hlo : 0x30 ≤ b) (hhi : b ≤ 0x7E) :
    v.stepEscInter i b =
      if i == 0x28 then
        { v with
          pstate := .ground, g0Line := b == 0x30 }
      else
        if i == 0x29 then
          { v with
            pstate := .ground, g1Line := b == 0x30 }
        else { v with pstate := .ground } := by
  have hf := fold_of_le_7e hhi
  have h18 : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (rfl | rfl) <;> exact absurd hlo (by decide)
  have h80 : ¬(0x80 ≤ b) := fun h => absurd (UInt8.le_trans h hhi) (by decide)
  simp [Vt.stepEscInter, hf, h18, h80, hlo, hhi]

def PState.Capped : PState → Prop
  | .ground | .esc | .escInter _ | .str _ _ => True
  | .csi s => s.params.size ≤ 30
  | .osc acc _ => acc.size ≤ 2048 ∧ ∀ b ∈ acc.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .c1 p => p.Capped

structure Good (v : Vt) : Prop where
  colsPos : 1 ≤ v.cols
  rowsPos : 1 ≤ v.rows
  colsLe : v.cols ≤ 1000
  rowsLe : v.rows ≤ 1000
  curX : v.cursor.x < v.cols
  curY : v.cursor.y < v.rows
  savX : v.saved.cur.x < v.cols
  savY : v.saved.cur.y < v.rows
  altCur : ∀ g s, v.altGrid = some (g, s) → s.cur.x < v.cols ∧ s.cur.y < v.rows
  topLe : v.top ≤ v.bot
  botLt : v.bot < v.rows
  sbLe : v.sb.size ≤ sbCap
  u8Le : v.u8need ≤ 3
  capped : v.pstate.Capped
  originIn :
    v.modes.origin = true →
      Vt.originRow v.top v.bot v.cursor.y v.saved (Vt.otherOf v.altGrid v.altSaved) = true
  pendX : v.cursor.pending = true → v.cursor.x + 1 = v.cols
  savPendX : v.saved.cur.pending = true → v.saved.cur.x + 1 = v.cols
  altPendX : ∀ g s, v.altGrid = some (g, s) → s.cur.pending = true → s.cur.x + 1 = v.cols
  region : v.top < v.bot ∨ v.rows = 1
  lastOk : ∀ c, v.last = some c → Vt.repeatable c = true
  keptX : v.altSaved.cur.x < v.cols
  keptY : v.altSaved.cur.y < v.rows
  keptPendX : v.altSaved.cur.pending = true → v.altSaved.cur.x + 1 = v.cols
  keptBlank : ∀ g s, v.altGrid = some (g, s) → v.altSaved = {}
  mouseOk : Ref.Tracking v.modes.mouse
  x10Ok : Ref.Tracking v.slots.x10
  slotOk : Ref.Tracking v.slots.mouse
  titleOk : Ref.Titled v.title
  armHeld : v.cursor.armed = true → v.cursor.pending = true
  savArmHeld : v.saved.cur.armed = true → v.saved.cur.pending = true
  altArmHeld : ∀ g s, v.altGrid = some (g, s) → s.cur.armed = true → s.cur.pending = true
  keptArmHeld : v.altSaved.cur.armed = true → v.altSaved.cur.pending = true

theorem Good.csiLe {v : Vt} (h : Good v) (s : CsiState) (hs : v.pstate = .csi s) :
    s.params.size ≤ 30 := by
  have hc := h.capped
  rw [hs] at hc
  exact hc

theorem Good.oscLe {v : Vt} (h : Good v) (acc : Array UInt8) (e : Bool)
    (hs : v.pstate = .osc acc e) : acc.size ≤ 2048 := by
  have hc := h.capped
  rw [hs] at hc
  exact hc.1

theorem Good.oscClean {v : Vt} (h : Good v) (acc : Array UInt8) (e : Bool)
    (hs : v.pstate = .osc acc e) : ∀ b ∈ acc.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
  have hc := h.capped
  rw [hs] at hc
  exact hc.2

theorem clampDim_range (n : Nat) :
    1 ≤ clampDim n ∧ clampDim n ≤ 1000 ∧ (1000 ≤ n → clampDim n = 1000) := by
  unfold clampDim
  omega

theorem clampDim_eq_self_iff (n : Nat) : clampDim n = n ↔ 1 ≤ n ∧ n ≤ 1000 := by
  unfold clampDim
  omega

theorem good_init (cols rows : Nat) : Good (Vt.init cols rows) := by
  refine
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Vt.init, clampDim, Ring.size, sbCap, PState.Capped, Ref.Tracking, Ref.Titled] <;>
    omega

theorem titled_iff {t : String} : Vt.titled t = true ↔ Ref.Titled t := by
  simp [Vt.titled, Ref.Titled]

theorem tracked_iff {p : Nat} : Vt.tracked p = true ↔ Ref.Tracking p := by
  unfold Vt.tracked Ref.Tracking
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem decodedOk_iff {cols rows top bot : Nat} {cursor : Cursor} {modes : Modes} {sb : Ring}
    {saved altSaved : Saved} {altGrid : Option (Array Row × Saved)} {slots : Slots} :
    Vt.decodedOk cols rows cursor modes top bot sb altGrid saved altSaved slots = true ↔
      cursor.x < cols ∧
        cursor.y < rows ∧
        saved.cur.x < cols ∧
        saved.cur.y < rows ∧
        top ≤ bot ∧
        bot < rows ∧
        (∀ r ∈ sb.data, r.size ≤ 1000) ∧
        (modes.origin = true →
          Vt.originRow top bot cursor.y saved (Vt.otherOf altGrid altSaved) = true) ∧
        (cursor.pending = true → cursor.x + 1 = cols) ∧
        (saved.cur.pending = true → saved.cur.x + 1 = cols) ∧
        (top < bot ∨ rows = 1) ∧
        altSaved.cur.x < cols ∧
        altSaved.cur.y < rows ∧
        (altSaved.cur.pending = true → altSaved.cur.x + 1 = cols) ∧
        Ref.Tracking modes.mouse ∧
        Ref.Tracking slots.x10 ∧
        Ref.Tracking slots.mouse ∧
        ∀ g s,
          altGrid = some (g, s) →
            s.cur.x < cols ∧
              s.cur.y < rows ∧ (s.cur.pending = true → s.cur.x + 1 = cols) ∧ altSaved = {} := by
  unfold Vt.decodedOk
  have imp (a : Bool) (p : Prop) : ((!a) = true ∨ p) ↔ (a = true → p) := by cases a <;> simp
  cases altGrid with
  | none =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, imp, beq_iff_eq, and_true,
      reduceCtorEq, false_implies, implies_true, and_assoc, List.all_eq_true, Array.mem_toList_iff,
      tracked_iff]
  | some x =>
    obtain ⟨g₀, s₀⟩ := x
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, imp, beq_iff_eq, and_assoc,
      Option.some.injEq, Prod.mk.injEq, List.all_eq_true, Array.mem_toList_iff, tracked_iff]
    constructor
    · rintro
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hx, hy, hp, he⟩
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, ?_⟩
      rintro g s ⟨rfl, rfl⟩
      exact ⟨hx, hy, hp, he⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, halt⟩
      obtain ⟨hx, hy, hp, he⟩ := halt g₀ s₀ ⟨rfl, rfl⟩
      exact
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hx, hy, hp, he⟩

theorem frame_fit (v : Vt) :
    v.fit =
      { v with
        grid := v.fit.grid, ends := v.fit.ends, sb := v.fit.sb, cursor := v.fit.cursor,
        saved := v.fit.saved, altGrid := v.fit.altGrid, stashEnds := v.fit.stashEnds,
        altKept := v.fit.altKept, keptEnds := v.fit.keptEnds, altSaved := v.fit.altSaved } := by
  unfold Vt.fit
  split
  · rfl
  · unfold Vt.relayout
    split <;> rfl

theorem fit_cols (v : Vt) : v.fit.cols = v.cols := by rw [frame_fit]

theorem fit_rows (v : Vt) : v.fit.rows = v.rows := by rw [frame_fit]

theorem fit_pen (v : Vt) : v.fit.pen = v.pen := by rw [frame_fit]

theorem fit_modes (v : Vt) : v.fit.modes = v.modes := by rw [frame_fit]

theorem fit_top (v : Vt) : v.fit.top = v.top := by rw [frame_fit]

theorem fit_bot (v : Vt) : v.fit.bot = v.bot := by rw [frame_fit]

theorem fit_tabs (v : Vt) : v.fit.tabs = v.tabs := by rw [frame_fit]

theorem fit_title (v : Vt) : v.fit.title = v.title := by rw [frame_fit]

theorem fit_g0Line (v : Vt) : v.fit.g0Line = v.g0Line := by rw [frame_fit]

theorem fit_g1Line (v : Vt) : v.fit.g1Line = v.g1Line := by rw [frame_fit]

theorem fit_shiftOut (v : Vt) : v.fit.shiftOut = v.shiftOut := by rw [frame_fit]

theorem fit_bell (v : Vt) : v.fit.bell = v.bell := by rw [frame_fit]

theorem fit_last (v : Vt) : v.fit.last = v.last := by rw [frame_fit]

theorem fit_slots (v : Vt) : v.fit.slots = v.slots := by rw [frame_fit]

theorem fit_pstate (v : Vt) : v.fit.pstate = v.pstate := by rw [frame_fit]

theorem fit_u8need (v : Vt) : v.fit.u8need = v.u8need := by rw [frame_fit]

theorem fit_u8acc (v : Vt) : v.fit.u8acc = v.u8acc := by rw [frame_fit]

theorem fit_sb_le (v : Vt) : v.fit.sb.size ≤ sbCap := by
  unfold Vt.fit
  split
  · rename_i h
    unfold Vt.laidOut at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  · unfold Vt.relayout
    split <;>
      simp only [Ring.size, Ring.ofEnded, List.size_toArray, List.length_map, Ref.mainKept, newest,
        List.length_drop] <;>
      omega

theorem quiesce_eq_self {v : Vt} (hp : v.pstate = .ground) (hn : v.u8need = 0) (ha : v.u8acc = 0) :
    v.quiesce = v := by
  cases v
  simp_all [Vt.quiesce]

theorem frame_confine (v : Vt) :
    v.confine =
      { v with
        cursor := v.confine.cursor, saved := v.confine.saved, altSaved := v.confine.altSaved,
        altGrid := v.confine.altGrid } := rfl

theorem settled_held (c : Cursor) : c.settled.armed = true → c.settled.pending = true := by
  simp only [Cursor.settled, Bool.and_eq_true]
  exact fun h => h.2

theorem settled_eq_self {c : Cursor} (h : c.armed = true → c.pending = true) : c.settled = c := by
  obtain ⟨x, y, p, a⟩ := c
  cases a <;> cases p <;> simp_all [Cursor.settled]

theorem confine_held (v : Vt) :
    (v.confine.cursor.armed = true → v.confine.cursor.pending = true) ∧
      (v.confine.saved.cur.armed = true → v.confine.saved.cur.pending = true) ∧
      (∀ g s, v.confine.altGrid = some (g, s) → s.cur.armed = true → s.cur.pending = true) ∧
      (v.confine.altSaved.cur.armed = true → v.confine.altSaved.cur.pending = true) := by
  refine ⟨settled_held _, settled_held _, fun g s e => ?_, settled_held _⟩
  simp only [Vt.confine] at e
  cases hv : v.altGrid with
  | none =>
    rw [hv] at e
    cases e
  | some p =>
    rw [hv] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact settled_held _

theorem confine_cols (v : Vt) : v.confine.cols = v.cols := rfl

theorem confine_rows (v : Vt) : v.confine.rows = v.rows := rfl

theorem confine_u8need (v : Vt) : v.confine.u8need = v.u8need := rfl

theorem confine_u8acc (v : Vt) : v.confine.u8acc = v.u8acc := rfl

theorem confine_pstate (v : Vt) : v.confine.pstate = v.pstate := rfl

theorem confine_last (v : Vt) : v.confine.last = v.last := rfl

theorem confine_title (v : Vt) : v.confine.title = v.title := rfl

theorem confine_eq_self {v : Vt}
    (h :
      v.modes.origin = true →
        Vt.originRow v.top v.bot v.cursor.y v.saved (Vt.otherOf v.altGrid v.altSaved) = true)
    (hc : v.cursor.armed = true → v.cursor.pending = true)
    (hs : v.saved.cur.armed = true → v.saved.cur.pending = true)
    (ha : ∀ g s, v.altGrid = some (g, s) → s.cur.armed = true → s.cur.pending = true)
    (hk : v.altSaved.cur.armed = true → v.altSaved.cur.pending = true) : v.confine = v := by
  have hg :
    (v.altGrid.map fun gs => (gs.1, { gs.2 with cur := gs.2.cur.settled })) = v.altGrid := by
    cases e : v.altGrid with
    | none => rfl
    | some p =>
      obtain ⟨g, s⟩ := p
      simp [settled_eq_self (ha g s e)]
  have hc' :
    (v.modes.origin &&
        !Vt.originRow v.top v.bot v.cursor.y v.saved (Vt.otherOf v.altGrid v.altSaved)) =
      false := by
    cases ho : v.modes.origin
    · rfl
    · simp [h ho]
  unfold Vt.confine
  simp only [hc', Bool.false_eq_true, ↓reduceIte, settled_eq_self hc, settled_eq_self hs,
    settled_eq_self hk, hg]

theorem laidOut_confine (v : Vt) : v.confine.laidOut = v.laidOut := by
  cases e : v.altGrid with
  | none =>
    have ha : v.confine.altGrid = none := by simp [Vt.confine, e]
    unfold Vt.laidOut Vt.endsJudged
    rw [ha, e]
    rfl
  | some
    p =>
    have ha : v.confine.altGrid = some (p.1, { p.2 with cur := p.2.cur.settled }) := by
      simp [Vt.confine, e]
    unfold Vt.laidOut Vt.endsJudged
    rw [ha, e]
    rfl

theorem settleCursors_eq_self {v : Vt} (hc : v.cursor.armed = true → v.cursor.pending = true)
    (hs : v.saved.cur.armed = true → v.saved.cur.pending = true)
    (ha : ∀ g s, v.altGrid = some (g, s) → s.cur.armed = true → s.cur.pending = true)
    (hk : v.altSaved.cur.armed = true → v.altSaved.cur.pending = true) : v.settleCursors = v := by
  have hg :
    (v.altGrid.map fun gs => (gs.1, { gs.2 with cur := gs.2.cur.settled })) = v.altGrid := by
    cases e : v.altGrid with
    | none => rfl
    | some p =>
      obtain ⟨g, s⟩ := p
      simp [settled_eq_self (ha g s e)]
  unfold Vt.settleCursors
  simp only [settled_eq_self hc, settled_eq_self hs, settled_eq_self hk, hg]

theorem laidOut_settleCursors (v : Vt) : v.settleCursors.laidOut = v.laidOut := by
  cases e : v.altGrid with
  | none =>
    have ha : v.settleCursors.altGrid = none := by simp [Vt.settleCursors, e]
    unfold Vt.laidOut Vt.endsJudged
    rw [ha, e]
    rfl
  | some
    p =>
    have ha : v.settleCursors.altGrid = some (p.1, { p.2 with cur := p.2.cur.settled }) := by
      simp [Vt.settleCursors, e]
    unfold Vt.laidOut Vt.endsJudged
    rw [ha, e]
    rfl

theorem settleCursors_isSome (v : Vt) : v.settleCursors.altGrid.isSome = v.altGrid.isSome := by
  unfold Vt.settleCursors
  cases v.altGrid <;> rfl

theorem settled_armed (c : Cursor) : c.settled.armed = (c.pending && (c.armed || !c.pending)) := by
  obtain ⟨x, y, p, a⟩ := c
  cases a <;> cases p <;> rfl

theorem ofDecoded_eq_some {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    Vt.dimsOk cols rows = true ∧
      v =
        (Vt.fit
            { cols, rows, grid, cursor, pen, modes, top, bot, tabs, sb, altGrid, saved, title,
              g0Line, g1Line, shiftOut, bell, last := last.filter Vt.repeatable, slots, altKept,
              altSaved, pstate := .ground, u8need := 0, u8acc := 0, ends, stashEnds, keptEnds,
              pushed, taken, erased }).confine ∧
      (Vt.decodedOk v.cols v.rows v.cursor v.modes v.top v.bot v.sb v.altGrid v.saved v.altSaved
            v.slots &&
          Vt.decodedRenderable v.cols v.grid v.tabs v.altGrid v.altKept) =
        true ∧
      Ref.Titled title := by
  unfold Vt.ofDecoded at h
  split at h
  · rename_i hd
    dsimp only at h
    split at h
    · rename_i hg
      cases h
      exact ⟨hd, rfl, (Bool.and_eq_true_iff.mp hg).2, titled_iff.mp (Bool.and_eq_true_iff.mp hg).1⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem ofDecoded_good {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    Good v := by
  obtain ⟨hd, rfl, hg, ht⟩ := ofDecoded_eq_some h
  simp only [Bool.and_eq_true] at hg
  simp only [Vt.dimsOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
  obtain ⟨h5, h6, h7, h8, h9, h10, -, hor, hpe, hspe, hreg, hkx, hky, hkp, hmo, hxo, hso, halt⟩ :=
    decodedOk_iff.mp hg.1
  refine
    ⟨by
      rw [confine_cols, fit_cols]; exact h1, by
      rw [confine_rows, fit_rows]; exact h3, by
      rw [confine_cols, fit_cols]; exact h2, by
      rw [confine_rows, fit_rows]; exact h4, h5, h6, h7, h8, fun g s e =>
      ⟨(halt g s e).1, (halt g s e).2.1⟩, h9, h10, fit_sb_le _, ?_, ?_, hor, hpe, hspe, fun g s e =>
      (halt g s e).2.2.1, hreg, fun c e => ?_, hkx, hky, hkp, fun g s e => (halt g s e).2.2.2, hmo,
      hxo, hso, ?_, (confine_held _).1, (confine_held _).2.1, (confine_held _).2.2.1,
      (confine_held _).2.2.2⟩
  · rw [confine_u8need, fit_u8need]
    exact Nat.zero_le 3
  · rw [confine_pstate, fit_pstate]
    trivial
  · rw [confine_last, fit_last] at e
    exact (Option.filter_eq_some_iff.mp e).2
  · rw [confine_title, fit_title]
    exact ht

theorem ofDecoded_none_of_cols_zero {rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} :
    Vt.ofDecoded 0 rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
        shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
      none := by
  unfold Vt.ofDecoded
  simp [Vt.dimsOk]

theorem invariant_foldl {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ acc a, P acc → P (f acc a)) : ∀ (l : List α) (acc : β), P acc → P (l.foldl f acc)
  | [], _, h => h
  | a :: as, acc, h => invariant_foldl P f hf as (f acc a) (hf acc a h)

theorem repeatAtMost_eq_repeat (v : Vt) (cap count : Nat) (f : Vt → Vt) :
    v.repeatAtMost cap count f = Nat.repeat f (min count cap) v := by
  unfold Vt.repeatAtMost
  induction min count cap with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]; rfl

theorem setModes_nil (v : Vt) (priv on : Bool) : v.setModes priv [] on = v := rfl

theorem setModes_cons (v : Vt) (priv : Bool) (p : Nat × Bool) (ps : List (Nat × Bool)) (on : Bool) :
    v.setModes priv (p :: ps) on = (v.setMode priv p.1 on).setModes priv ps on := rfl

theorem setModes_one (v : Vt) (priv : Bool) (n : Nat) (sub on : Bool) :
    v.setModes priv [(n, sub)] on = v.setMode priv n on := rfl

theorem setModes_invariant (P : Vt → Prop) (priv on : Bool) (ps : List (Nat × Bool))
    (hstep : ∀ w p, p ∈ ps → P w → P (w.setMode priv p.1 on)) (v : Vt) (h : P v) :
    P (v.setModes priv ps on) := by
  induction ps generalizing v with
  | nil => exact h
  | cons p ps ih =>
    rw [setModes_cons]
    exact ih (fun w q hq => hstep w q (List.mem_cons_of_mem p hq)) _ (hstep v p (by simp) h)

theorem ring_push_le {r : Ring} (row : Row) (e : End) (h : r.size ≤ sbCap) :
    (r.push row e).size ≤ sbCap := by
  unfold Ring.size at h ⊢
  unfold Ring.push
  split
  · split
    · simp only [Array.size_push]
      omega
    · have : r.toList.length = r.data.size := by
        simp only [Ring.toList, List.length_append, List.length_drop, List.length_take,
          Array.length_toList]
        omega
      simp only [Array.size_push, List.size_toArray, this]
      omega
  · simpa [Array.size_setIfInBounds] using h

theorem ring_pushAll_le {r : Ring} (rows : List (Row × End)) (h : r.size ≤ sbCap) :
    (r.pushAll rows).size ≤ sbCap := by
  induction rows generalizing r with
  | nil => exact h
  | cons p rows ih => exact ih (ring_push_le p.1 p.2 h)

theorem ring_hardenNewest_data (r : Ring) : r.hardenNewest.data = r.data := rfl

theorem ring_hardenNewest_start (r : Ring) : r.hardenNewest.start = r.start := rfl

theorem ring_hardenNewest_toList (r : Ring) : r.hardenNewest.toList = r.toList := rfl

theorem ring_hardenNewest_le {r : Ring} (h : r.size ≤ sbCap) : r.hardenNewest.size ≤ sbCap := h

theorem resize_with (v : Vt) (cols rows : Nat) :
    ∃ (grid : Array Row) (sb : Ring) (altGrid : Option (Array Row × Saved)) (cursor : Cursor) (saved
      : Saved) (top bot : Nat) (tabs : Array Bool) (altKept : Array Row) (altSaved : Saved) (ends
      stashEnds keptEnds : Array End) (pushed taken : Nat),
      v.resize cols rows =
        { v with
          cols := clampDim cols, rows := clampDim rows, grid, sb, altGrid, cursor, saved, top, bot,
          tabs, altKept, altSaved, ends, stashEnds, keptEnds, pushed, taken,
          modes :=
            if clampDim cols = v.cols ∧ clampDim rows = v.rows then v.modes
            else { v.modes with synchronized := false } } := by
  unfold Vt.resize
  dsimp only
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [ite_eq_left hsame, ite_eq_left hsame]
    exact
      ⟨v.grid, v.sb, v.altGrid, v.cursor, v.saved, v.top, v.bot, v.tabs, v.altKept, v.altSaved,
        v.ends, v.stashEnds, v.keptEnds, v.pushed, v.taken, by rw [hsame.1, hsame.2]⟩
  · rw [ite_eq_right hsame, ite_eq_right hsame]
    cases v.altGrid with
    | none => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    | some x => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem resize_dims (v : Vt) (cols rows : Nat) :
    (v.resize cols rows).colCount = clampDim cols ∧
      (v.resize cols rows).rowCount = clampDim rows := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := resize_with v cols rows
  rw [hw]
  exact ⟨rfl, rfl⟩

theorem dropNewest_size (rg : Ring) (p : Nat) (h : rg.data.size ≤ sbCap) :
    (rg.dropNewest p).data.size ≤ sbCap := by
  unfold Ring.dropNewest
  split
  · exact h
  · have hl : rg.toList.length = rg.data.size := by
      simp only [Ring.toList, List.length_append, List.length_drop, List.length_take,
        Array.length_toList]
      omega
    simp only [List.size_toArray, List.length_take]
    omega

theorem refit_x_lt (cur : Cursor) (c0 c y : Nat) (hc : 1 ≤ c) : (cur.refit c0 c y).x < c := by
  unfold Cursor.refit
  dsimp only
  split <;> omega

theorem refit_y (cur : Cursor) (c0 c y : Nat) : (cur.refit c0 c y).y = y := rfl

theorem refit_armHeld (cur : Cursor) (c0 c y : Nat) (h : cur.armed = true → cur.pending = true) :
    (cur.refit c0 c y).armed = true → (cur.refit c0 c y).pending = true := by
  unfold Cursor.refit
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact fun ha => ⟨h ha.1, ha.2⟩

theorem refit_pendX (cur : Cursor) (c0 c y : Nat) (hc : 1 ≤ c)
    (h : cur.pending = true → cur.x + 1 = c0) :
    (cur.refit c0 c y).pending = true → (cur.refit c0 c y).x + 1 = c := by
  unfold Cursor.refit
  dsimp only
  intro hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hp, hle⟩ := hp
  have := h hp
  rw [ite_eq_right
      (by
        simp [hp]; omega)]
  omega

theorem csiPush_le (s : CsiState) (sub : Bool) (hp : s.params.size ≤ 30) :
    (csiPush s sub).params.size ≤ 30 := by
  unfold csiPush
  split
  · exact hp
  · simp only [Array.size_push]
    omega

theorem CsiState.mark_params (s : CsiState) (b : UInt8) : (s.mark b).params = s.params := by
  unfold CsiState.mark; split <;> rfl

theorem CsiState.mark_cur (s : CsiState) (b : UInt8) : (s.mark b).cur = s.cur := by
  unfold CsiState.mark; split <;> rfl

theorem CsiState.mark_fresh (b : UInt8) : ({} : CsiState).mark b = { priv := b } := rfl

theorem CsiState.late_params (s : CsiState) : s.late.params = s.params := by
  unfold CsiState.late; split <;> rfl

theorem CsiState.late_priv (s : CsiState) : s.late.priv = s.priv := by
  unfold CsiState.late; split <;> rfl

theorem CsiState.late_inter (s : CsiState) : s.late.inter = s.inter := by
  unfold CsiState.late; split <;> rfl

theorem CsiState.late_cur (s : CsiState) : s.late.cur = s.cur := by
  unfold CsiState.late; split <;> rfl

theorem CsiState.late_curSub (s : CsiState) : s.late.curSub = s.curSub := by
  unfold CsiState.late; split <;> rfl

theorem CsiState.late_haveCur (s : CsiState) : s.late.haveCur = s.haveCur := by
  unfold CsiState.late; split <;> rfl

theorem CsiState.late_ignore (s : CsiState) : s.late.ignore = (s.ignore || s.inter != 0) := by
  unfold CsiState.late
  split
  · next h => simp [h]
  · next h => simp_all

theorem CsiState.late_of_inter {s : CsiState} (h : s.inter = 0) : s.late = s := by
  unfold CsiState.late; simp [h]

theorem CsiState.late_digit {s : CsiState} (h : s.inter = 0) (c : Nat) :
    ({ s with
            cur := c, haveCur := true } :
          CsiState).late =
      { s with
        cur := c, haveCur := true } :=
  CsiState.late_of_inter (s :=
    { s with
      cur := c, haveCur := true })
    h

theorem CsiState.late_push {s : CsiState} (h : s.inter = 0) (sub : Bool) :
    (csiPush s sub).late = csiPush s sub :=
  CsiState.late_of_inter (s := csiPush s sub)
    (by
      unfold csiPush; split <;> exact h)

theorem CsiState.gate_unmarked {s : CsiState} (hi : s.ignore = false) (hp : s.priv = 0)
    (final : UInt8) : (s.ignore || !s.takes final) = false := by simp [CsiState.takes, hi, hp]

theorem CsiState.of_gate {s : CsiState} {final : UInt8} (h : ¬(s.ignore || !s.takes final) = true) :
    s.ignore = false ∧ s.takes final = true := by
  cases hi : s.ignore <;> cases ht : s.takes final <;> simp_all

theorem CsiState.takes_mode {s : CsiState} (hp : s.priv = 0 ∨ s.priv = 0x3F) {final : UInt8}
    (hf : final = 0x68 ∨ final = 0x6C) : s.takes final = true := by
  rcases hp with hp | hp <;> rcases hf with rfl | rfl <;> simp [CsiState.takes, hp]

theorem csiDispatch_private_u (v : Vt) (s : CsiState) (hi : s.ignore = false) (hp : s.priv ≠ 0) :
    v.csiDispatch s 0x75 = v := by
  unfold Vt.csiDispatch; rw [ite_eq_left (by simp [CsiState.takes, hi, hp])]

theorem csiDispatch_public_u (v : Vt) (s : CsiState) (hi : s.ignore = false) (hp : s.priv = 0) :
    v.csiDispatch s 0x75 = v.restoreCursor := by simp [Vt.csiDispatch, CsiState.takes, hi, hp]

theorem cursorSaved_eq (v : Vt) :
    v.cursorSaved =
      { cur := v.cursor, pen := v.pen, origin := v.modes.origin, g0Line := v.g0Line,
        g1Line := v.g1Line, shiftOut := v.shiftOut } := rfl

theorem restoreCursor_saveCursor (v : Vt) : v.saveCursor.restoreCursor = v.saveCursor := rfl

theorem originRow_inside {top bot y : Nat} {s o : Saved} (h1 : top ≤ y) (h2 : y ≤ bot) :
    Vt.originRow top bot y s o = true := by simp [Vt.originRow, h1, h2]

theorem originRow_side {top bot y y' : Nat} {s o : Saved} (ht : top ≤ bot)
    (h : Vt.originRow top bot y s o = true)
    (hs : top ≤ y' ∧ y' ≤ bot ∨ y < top ∧ y' < top ∨ bot < y ∧ bot < y') :
    Vt.originRow top bot y' s o = true := by
  unfold Vt.originRow Vt.anchors at *
  cases hso : s.origin <;> cases hoo : o.origin <;>
    simp only [hso, hoo, Bool.false_and, Bool.true_and, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;>
    omega

theorem originRow_comm (top bot y : Nat) (s o : Saved) :
    Vt.originRow top bot y s o = Vt.originRow top bot y o s := by
  unfold Vt.originRow
  cases Vt.anchors top bot y s <;> cases Vt.anchors top bot y o <;> simp

theorem originRow_saved {top bot y : Nat} {s : Saved} (o : Saved) (hs : s.origin = true)
    (hy : s.cur.y = y) : Vt.originRow top bot y s o = true := by
  subst hy
  simp only [Vt.originRow, Bool.or_eq_true]
  left
  simp only [Vt.anchors, hs, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem width_regional {c : Char} (h : Ref.regional c = true) : Ref.width c = 2 := by
  have hr : 0x1F1E6 ≤ c.toNat ∧ c.toNat ≤ 0x1F1FF := by
    unfold Ref.regional at h
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have key : ∀ k < 26, Ref.width (Char.ofNat (0x1F1E6 + k)) = 2 := by decide +kernel
  have e := key (c.toNat - 0x1F1E6) (by omega)
  rwa [show 0x1F1E6 + (c.toNat - 0x1F1E6) = c.toNat by omega, Char.ofNat_toNat] at e

theorem regional_of_width {c : Char} (h : charWidth c ≠ 2) : Ref.regional c = false := by
  cases hr : Ref.regional c
  · rfl
  · exact absurd (width_regional hr) h

theorem joinsFlag_of_regional {v : Vt} {c : Char} (h : Ref.regional c = false) :
    v.joinsFlag c = false := by
  unfold Vt.joinsFlag
  simp only [h, Bool.false_and]

theorem tracking_zero : Ref.Tracking 0 := Or.inl rfl

theorem tracking_x10 : Ref.Tracking 9 := Or.inr (Or.inl rfl)

theorem tracking_normal : Ref.Tracking 1000 := Or.inr (Or.inr (Or.inl rfl))

theorem tracking_button : Ref.Tracking 1002 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem tracking_any : Ref.Tracking 1003 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem tracking_if (on : Bool) {p : Nat} (hp : Ref.Tracking p) :
    Ref.Tracking (if on then p else 0) := by
  cases on
  · exact tracking_zero
  · exact hp

theorem tracking_protocolOf (p : Nat) : Ref.Tracking (protocolOf p) := by
  unfold protocolOf
  split
  · rename_i hp
    unfold Ref.Tracking
    omega
  · exact tracking_zero

theorem length_keptMarks (b : Char) (ms : List Char) : (Ref.keptMarks b ms).length ≤ 8 := by
  cases ms with
  | nil => exact Nat.zero_le _
  | cons m rest =>
    rw [Ref.keptMarks]
    split <;> exact List.length_take_le _ _

end Terminal.Vt

namespace Terminal.Vt.Good

theorem set_grid {v : Vt} (g : Array Row) (h : Good v) : Good { v with grid := g } := { h with }

theorem set_pen {v : Vt} (p : Pen) (h : Good v) : Good { v with pen := p } := { h with }

theorem set_ends {v : Vt} (e : Array End) (h : Good v) : Good { v with ends := e } := { h with }

theorem set_modes {v : Vt} (m : Modes) (ho : m.origin = v.modes.origin) (hm : Ref.Tracking m.mouse)
    (h : Good v) : Good { v with modes := m } :=
  { h with
    originIn := fun hm => h.originIn (ho ▸ hm), mouseOk := hm }

theorem set_ground {v : Vt} (h : Good v) : Good { v with pstate := .ground } :=
  { h with capped := trivial }

theorem softReset {v : Vt} (h : Good v) : Good v.softReset := by
  have hr := h.rowsPos
  have hc := h.colsPos
  exact
    { h with
      savX := hc, savY := hr, topLe := Nat.zero_le _,
      botLt := by
        show v.rows - 1 < v.rows; omega,
      originIn := fun hf => False.elim (Eq.mp Bool.false_eq_true hf),
      savPendX := fun hf => False.elim (Eq.mp Bool.false_eq_true hf),
      savArmHeld := fun hf => False.elim (Eq.mp Bool.false_eq_true hf),
      region := by
        show 0 < v.rows - 1 ∨ v.rows = 1; omega }

theorem csiInterEnd {v : Vt} (s : CsiState) (final : UInt8) (h : Good v) :
    Good (v.csiInterEnd s final) := by
  have hw :
    Good
      { v with
        pstate := .ground,
        modes :=
          { v.modes with
            cursorShape := s.close.shape final v.modes.cursorShape,
            cursorBlink := s.close.blink final v.modes.cursorBlink } } :=
    { h with capped := trivial }
  unfold Vt.csiInterEnd
  dsimp only
  split
  · exact softReset hw
  · exact hw

theorem set_tabs {v : Vt} (t : Array Bool) (h : Good v) : Good { v with tabs := t } := { h with }

theorem set_last {v : Vt} (l : Option Char) (hl : ∀ c, l = some c → Vt.repeatable c = true)
    (h : Good v) : Good { v with last := l } := { h with lastOk := hl }

theorem set_last_none {v : Vt} (h : Good v) : Good { v with last := none } :=
  set_last none (fun _ e => nomatch e) h

theorem repeatable_kept (r : Char) :
    ∀ c, (if Vt.repeatable r = true then some r else none) = some c → Vt.repeatable c = true := by
  intro c hc
  split at hc
  · cases hc
    assumption
  · cases hc

theorem pend_of_false {c : Cursor} {n : Nat} (h : c.pending = false) :
    c.pending = true → c.x + 1 = n := fun hc => absurd (h ▸ hc) (by decide)

theorem arm_of_false {c : Cursor} (h : c.armed = false) : c.armed = true → c.pending = true :=
  fun hc => absurd (h ▸ hc) (by decide)

theorem set_cursor_modes (v : Vt) (m : Modes) (c : Cursor) (hx : c.x < v.cols) (hy : c.y < v.rows)
    (ho :
      m.origin = true →
        Vt.originRow v.top v.bot c.y v.saved (Vt.otherOf v.altGrid v.altSaved) = true)
    (hp : c.pending = true → c.x + 1 = v.cols) (ha : c.armed = true → c.pending = true)
    (hm : Ref.Tracking m.mouse) (h : Good v) :
    Good
      { v with
        modes := m, cursor := c } :=
  { h with
    curX := hx, curY := hy, originIn := ho, pendX := hp, mouseOk := hm, armHeld := ha }

theorem set_cursor (v : Vt) (c : Cursor) (hx : c.x < v.cols) (hy : c.y < v.rows)
    (ho :
      v.modes.origin = true →
        Vt.originRow v.top v.bot c.y v.saved (Vt.otherOf v.altGrid v.altSaved) = true)
    (hp : c.pending = true → c.x + 1 = v.cols) (ha : c.armed = true → c.pending = true)
    (h : Good v) : Good { v with cursor := c } :=
  set_cursor_modes v v.modes c hx hy ho hp ha h.mouseOk h

theorem clearPending {v : Vt} (h : Good v) : Good v.clearPending :=
  set_cursor v _ h.curX h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h

theorem moveTo_modes {v : Vt} (m : Modes) (x y : Nat) (hm : Ref.Tracking m.mouse) (h : Good v) :
    Good (Vt.moveTo { v with modes := m } x y) := by
  have := h.colsPos
  have := h.rowsPos
  have := h.botLt
  have := h.topLe
  unfold Vt.moveTo
  refine set_cursor_modes v m _ ?_ ?_ ?_ (pend_of_false rfl) (arm_of_false rfl) hm h
  · dsimp only; omega
  · by_cases ho : m.origin <;> simp [ho] <;> omega
  · intro ho
    apply originRow_inside <;> simp [ho] <;> omega

theorem moveTo {v : Vt} (x y : Nat) (h : Good v) : Good (v.moveTo x y) :=
  moveTo_modes v.modes x y h.mouseOk h

theorem moveRel {v : Vt} (dx dy : Int) (h : Good v) : Good (v.moveRel dx dy) := by
  have := h.colsPos
  have := h.rowsPos
  have := h.botLt
  have := h.topLe
  unfold Vt.moveRel
  refine set_cursor v _ ?_ ?_ ?_ (pend_of_false rfl) (arm_of_false rfl) h
  · dsimp only; omega
  · by_cases hl : v.cursor.y ≥ v.top <;> by_cases hh : v.cursor.y ≤ v.bot <;> simp [hl, hh] <;>
      omega
  · intro ho
    refine originRow_side h.topLe (h.originIn ho) ?_
    by_cases hl : v.cursor.y ≥ v.top <;> by_cases hh : v.cursor.y ≤ v.bot <;> simp [hl, hh] <;>
      omega

theorem carriageReturn {v : Vt} (h : Good v) : Good v.carriageReturn :=
  set_cursor v _
    (by
      have := h.colsPos; dsimp only; omega)
    h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h

theorem backspace {v : Vt} (h : Good v) : Good v.backspace := by
  unfold Vt.backspace
  exact
    set_cursor v _
      (by
        have := h.curX; dsimp only; omega)
      h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h

theorem tab {v : Vt} (h : Good v) : Good v.tab := by
  unfold Vt.tab
  refine
    set_cursor v _
      (by
        have := h.colsPos; dsimp only; omega)
      h.curY h.originIn (fun hp => ?_) h.armHeld h
  have hx := h.pendX hp
  dsimp only
  rw [nextTabStop, ite_eq_right (by omega)]
  omega

theorem backTab {v : Vt} (h : Good v) : Good v.backTab := by
  unfold Vt.backTab
  exact
    set_cursor v _
      (by
        have := h.colsPos; dsimp only; omega)
      h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h

theorem setEnd {v : Vt} (y : Nat) (e : End) (h : Good v) : Good (v.setEnd y e) := { h with }

theorem unpadAbove {v : Vt} (y : Nat) (on : Bool) (h : Good v) : Good (v.unpadAbove y on) :=
  { h with }

theorem scrollUpPush {v : Vt} (t b : Nat) (allowSb : Bool) (e : End) (h : Good v) :
    Good (v.scrollUpPush t b allowSb e) := by
  have hsb : (v.scrollUpPush t b allowSb e).sb.size ≤ sbCap := by
    show
      (if t == 0 && v.altGrid.isNone && allowSb then v.sb.push (v.getRow t) e else v.sb).size ≤
        sbCap
    split
    · exact ring_push_le _ _ h.sbLe
    · exact h.sbLe
  exact { h with sbLe := hsb }

theorem scrollUpIn {v : Vt} (t b : Nat) (allowSb : Bool) (h : Good v) :
    Good (v.scrollUpIn t b allowSb) := scrollUpPush t b allowSb _ h

theorem scrollDownIn {v : Vt} (t b : Nat) (h : Good v) : Good (v.scrollDownIn t b) := { h with }

theorem scrollUp {v : Vt} (h : Good v) : Good v.scrollUp := scrollUpIn _ _ _ h

theorem scrollDown {v : Vt} (h : Good v) : Good v.scrollDown := scrollDownIn _ _ h

theorem lineFeed {v : Vt} (h : Good v) : Good v.lineFeed := by
  have h' := clearPending h
  unfold Vt.lineFeed
  dsimp only
  split
  · exact scrollUp h'
  · split
    · rename_i hne hlt
      refine
        set_cursor v.clearPending _ h'.curX
          (by
            dsimp only; omega)
          (fun ho => originRow_side h'.topLe (h'.originIn ho) ?_) (pend_of_false rfl) h'.armHeld h'
      have := h'.topLe
      simp only [beq_iff_eq] at hne
      dsimp only
      omega
    · exact h'

theorem reverseIndex {v : Vt} (h : Good v) : Good v.reverseIndex := by
  have h' := clearPending h
  unfold Vt.reverseIndex
  dsimp only
  split
  · exact scrollDown h'
  · rename_i hne
    refine
      set_cursor v.clearPending _ h'.curX
        (by
          have := h'.curY; dsimp only; omega)
        (fun ho => originRow_side h'.topLe (h'.originIn ho) ?_) (pend_of_false rfl) h'.armHeld h'
    have := h'.topLe
    simp only [beq_iff_eq] at hne
    dsimp only
    omega

theorem setCol {v : Vt} (x : Nat) (h : Good v) : Good (v.setCol x) :=
  set_cursor v _
    (by
      have := h.curX; have := h.colsPos; dsimp only; omega)
    h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h

theorem good_foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ v a, Good v → Good (f v a)) :
    ∀ (l : List α) {v : Vt}, Good v → Good (l.foldl f v) := fun l _ h =>
  Terminal.Vt.invariant_foldl Good f hf l _ h

theorem eraseRowSpan {v : Vt} (y a b : Nat) (h : Good v) : Good (v.eraseRowSpan y a b) := { h with }

theorem eraseLine {v : Vt} (m : Nat) (h : Good v) : Good (v.eraseLine m) := by
  unfold Vt.eraseLine
  split
  iterate 3 exact eraseRowSpan _ _ _ h
  exact h

theorem eraseScreen {v : Vt} (m : Nat) (h : Good v) : Good (v.eraseScreen m) := by
  unfold Vt.eraseScreen
  split
  · exact good_foldl (fun v' i hh => eraseRowSpan _ _ _ hh) _ (eraseLine _ h)
  · exact good_foldl (fun v' y hh => eraseRowSpan _ _ _ hh) _ (eraseLine _ h)
  · exact good_foldl (fun v' y hh => eraseRowSpan _ _ _ hh) _ h
  · exact { h with sbLe := by simp [Ring.size] }
  · exact h

theorem insertLines {v : Vt} (n : Nat) (h : Good v) : Good (v.insertLines n) := by
  unfold Vt.insertLines
  split
  · exact h
  · exact carriageReturn (good_foldl (fun v a hh => scrollDownIn _ _ hh) _ h)

theorem deleteLines {v : Vt} (n : Nat) (h : Good v) : Good (v.deleteLines n) := by
  unfold Vt.deleteLines
  split
  · exact h
  · exact carriageReturn (good_foldl (fun v a hh => scrollUpIn _ _ _ hh) _ h)

theorem deleteChars {v : Vt} (n : Nat) (h : Good v) : Good (v.deleteChars n) := { h with }

theorem insertChars {v : Vt} (n : Nat) (h : Good v) : Good (v.insertChars n) := { h with }

theorem eraseChars {v : Vt} (n : Nat) (h : Good v) : Good (v.eraseChars n) := eraseRowSpan _ _ _ h

theorem applySgr {v : Vt} (ps : List (Nat × Bool)) (h : Good v) : Good (v.applySgr ps) := { h with }

theorem saveCursor {v : Vt} (h : Good v) : Good v.saveCursor :=
  { h with
    savX := h.curX, savY := h.curY, savPendX := h.pendX, savArmHeld := h.armHeld,
    originIn := fun ho => originRow_saved _ ho rfl }

theorem restoreFrom {v : Vt} (s : Saved) (hx : s.cur.x < v.cols) (hy : s.cur.y < v.rows)
    (hp : s.cur.pending = true → s.cur.x + 1 = v.cols)
    (ha : s.cur.armed = true → s.cur.pending = true)
    (ho :
      s.origin = true →
        Vt.originRow v.top v.bot s.cur.y v.saved (Vt.otherOf v.altGrid v.altSaved) = true)
    (h : Good v) : Good (v.restoreFrom s) :=
  {
    set_pen s.pen
      (set_cursor_modes v { v.modes with origin := s.origin } s.cur hx hy ho hp ha h.mouseOk
        h) with }

theorem restoreCursor {v : Vt} (h : Good v) : Good v.restoreCursor :=
  restoreFrom v.saved h.savX h.savY h.savPendX h.savArmHeld (fun ho => originRow_saved _ ho rfl) h

theorem toAlt {v : Vt} (h : Good v) : Good v.toAlt := by
  have := h.colsPos
  have := h.rowsPos
  unfold Vt.toAlt
  split
  · exact h
  · rename_i hs
    have hn : v.altGrid = none := by
      cases e : v.altGrid
      · rfl
      · rw [e] at hs
        exact absurd rfl hs
    exact
      { h with
        savX := h.keptX, savY := h.keptY, savPendX := h.keptPendX, savArmHeld := h.keptArmHeld,
        originIn := fun ho => by
          have e := h.originIn ho
          rw [hn] at e
          rw [originRow_comm]
          exact e,
        altCur := fun g s hs => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          exact ⟨h.savX, h.savY⟩,
        altPendX := fun g s hs => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          exact h.savPendX,
        altArmHeld := fun g s hs => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          exact h.savArmHeld,
        keptX := by
          show 0 < v.cols; omega,
        keptY := by
          show 0 < v.rows; omega,
        keptPendX := fun hf => absurd hf (by simp), keptArmHeld := fun hf => absurd hf (by simp),
        keptBlank := fun _ _ _ => rfl }

theorem toMain {v : Vt} (h : Good v) : Good v.toMain := by
  unfold Vt.toMain
  split
  · exact h
  · rename_i g s heq
    obtain ⟨hax, hay⟩ := h.altCur g s heq
    exact
      { h with
        savX := hax, savY := hay, savPendX := h.altPendX g s heq,
        savArmHeld := h.altArmHeld g s heq,
        originIn := fun ho => by
          have e := h.originIn ho
          rw [heq] at e
          rw [originRow_comm]
          exact e,
        altCur := fun _ _ hh => (nomatch hh), altPendX := fun _ _ hh => (nomatch hh),
        keptX := h.savX, keptY := h.savY, keptPendX := h.savPendX,
        altArmHeld := fun _ _ hh => (nomatch hh), keptArmHeld := h.savArmHeld,
        keptBlank := fun _ _ hh => (nomatch hh) }

theorem cleared {v : Vt} (h : Good v) : Good v.cleared :=
  { h with
    pendX := pend_of_false rfl, armHeld := arm_of_false rfl }

theorem enterAlt {v : Vt} (h : Good v) : Good v.enterAlt := cleared (toAlt (saveCursor h))

theorem leaveAltClear {v : Vt} (h : Good v) : Good v.leaveAltClear := by
  unfold Vt.leaveAltClear
  split
  · exact toMain (cleared h)
  · exact toMain h

theorem leaveAlt {v : Vt} (h : Good v) : Good v.leaveAlt := restoreCursor (toMain h)

theorem setMode {v : Vt} (priv : Bool) (n : Nat) (on : Bool) (h : Good v) :
    Good (v.setMode priv n on) := by
  unfold Vt.setMode
  split <;> split
  all_goals
    with_reducible
      first
      | exact h
      | exact set_modes _ rfl h.mouseOk h
      | exact set_modes _ rfl (tracking_if _ tracking_x10) h
      | exact set_modes _ rfl (tracking_if _ tracking_normal) h
      | exact set_modes _ rfl (tracking_if _ tracking_button) h
      | exact set_modes _ rfl (tracking_if _ tracking_any) h
      | exact moveTo_modes _ 0 0 h.mouseOk h
      |
        (split <;>
            with_reducible
              first
              | exact h
              | exact set_modes _ rfl h.mouseOk h
              | exact set_modes _ rfl tracking_zero h
              | exact toAlt h
              | exact toMain h
              | exact enterAlt h
              | exact leaveAltClear h
              | exact leaveAlt h
              | exact saveCursor h
              | exact restoreCursor h)

theorem restoreMode {v : Vt} (n : Nat) (h : Good v) : Good (v.restoreMode n) := by
  unfold Vt.restoreMode
  split
  all_goals
    first
    | exact setMode _ _ _ h
    | exact set_modes _ rfl h.mouseOk h
    | exact set_modes _ rfl (tracking_protocolOf _) h

theorem saveMode {v : Vt} (n : Nat) (h : Good v) : Good (v.saveMode n) :=
  { h with
    x10Ok := by
      show Ref.Tracking (Ref.saveSlot v.modes v.slots n).x10
      unfold Ref.saveSlot
      split <;>
        first
        | exact h.x10Ok
        | exact h.mouseOk
    slotOk := by
      show Ref.Tracking (Ref.saveSlot v.modes v.slots n).mouse
      unfold Ref.saveSlot
      split <;>
        first
        | exact h.slotOk
        | exact h.mouseOk }

theorem setModes {v : Vt} (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) (h : Good v) :
    Good (v.setModes priv ps on) :=
  setModes_invariant Good priv on ps (fun _ p _ hh => setMode priv p.1 on hh) v h

theorem putCell {v : Vt} (x y : Nat) (c : Cell) (h : Good v) : Good (v.putCell x y c) := { h with }

theorem mendRow {v : Vt} (x y : Nat) (h : Good v) : Good (v.mendRow x y) := set_grid _ h

theorem wrapEnding {v : Vt} (e : End) (h : Good v) : Good (v.wrapEnding e) := by
  unfold Vt.wrapEnding
  split
  · split
    · exact setEnd _ _ (lineFeed (carriageReturn h))
    · exact scrollUpPush _ _ _ _ (carriageReturn h)
  · split
    · exact setEnd _ _ (lineFeed (carriageReturn h))
    · exact lineFeed (carriageReturn h)

theorem printWrap {v : Vt} (h : Good v) : Good v.printWrap := by
  unfold Vt.printWrap
  split
  · split
    · exact wrapEnding _ h
    · exact h
  · exact clearPending h

theorem printWideWrap {v : Vt} (w : Nat) (h : Good v) : Good (v.printWideWrap w) := by
  unfold Vt.printWideWrap
  split
  · exact wrapEnding _ (unpadAbove _ _ (mendRow _ _ (putCell _ _ _ h)))
  · exact h

theorem printEnds {v : Vt} (w : Nat) (h : Good v) : Good (v.printEnds w) := { h with }

theorem printShift {v : Vt} (w : Nat) (h : Good v) : Good (v.printShift w) := by
  unfold Vt.printShift
  split
  · exact set_grid _ h
  · exact h

theorem printPut {v : Vt} (ch : Char) (w : Nat) (h : Good v) : Good (v.printPut ch w) := by
  unfold Vt.printPut
  dsimp only
  split
  · exact mendRow _ _ (putCell _ _ _ h)
  · split
    · exact mendRow _ _ (putCell _ _ _ (putCell _ _ _ h))
    · exact mendRow _ _ (putCell _ _ _ h)

theorem printAdvance {v : Vt} (w : Nat) (h : Good v) : Good (v.printAdvance w) := by
  have := h.colsPos
  unfold Vt.printAdvance
  dsimp only
  split
  · have h' :
      Good
        { v with
          cursor :=
            { v.cursor with
              x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed } } :=
      set_cursor v _
        (by
          dsimp only; omega)
        h.curY h.originIn
        (fun _ => by
          dsimp only; omega)
        (fun _ => rfl) h
    exact { h' with }
  · rename_i hlt
    have h' :
      Good
        { v with
          cursor :=
            { v.cursor with
              x := v.cursor.x + w, pending := false, armed := false } } :=
      set_cursor v _
        (by
          dsimp only; omega)
        h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h
    exact { h' with }

theorem printMark {v : Vt} (ch : Char) (h : Good v) : Good (v.printMark ch) := by
  unfold Vt.printMark
  dsimp only
  repeat' split
  all_goals
    first
    | with_reducible exact h
    | exact set_ends _ (mendRow _ _ (putCell _ _ _ h))

theorem markCol_lt {v : Vt} (h : Good v) : v.markCol < v.cols := by
  have := h.curX
  unfold Vt.markCol
  dsimp only
  split <;> split <;> omega

theorem wrapEarly {v : Vt} (p : Pen) (h : Good v) : Good (v.wrapEarly p) :=
  wrapEnding _ (unpadAbove _ _ (mendRow _ _ (putCell _ _ _ h)))

theorem layWide {v : Vt} (g : Cell) (h : Good v) : Good (v.layWide g) := by
  have := h.colsPos
  have := h.curX
  have hu :=
    mendRow v.cursor.x v.cursor.y
      (putCell (v.cursor.x + 1) v.cursor.y (Cell.shadow g) (putCell v.cursor.x v.cursor.y g h))
  unfold Vt.layWide
  dsimp only
  split
  · have h' :=
      set_cursor
        (((v.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y
              (Cell.shadow g)).mendRow
          v.cursor.x v.cursor.y)
        { v.cursor with
          x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed }
        (show v.cols - 1 < v.cols by omega) h.curY h.originIn
        (fun _ => show v.cols - 1 + 1 = v.cols by omega) (fun _ => rfl) hu
    exact unpadAbove _ _ { h' with }
  · rename_i hlt
    have h' :=
      set_cursor
        (((v.putCell v.cursor.x v.cursor.y g).putCell (v.cursor.x + 1) v.cursor.y
              (Cell.shadow g)).mendRow
          v.cursor.x v.cursor.y)
        { v.cursor with
          x := v.cursor.x + 2, pending := false, armed := false }
        (show v.cursor.x + 2 < v.cols by omega) h.curY h.originIn (pend_of_false rfl)
        (arm_of_false rfl) hu
    exact unpadAbove _ _ { h' with }

theorem printWiden {v : Vt} (c : Char) (h : Good v) : Good (v.printWiden c) := by
  have hw :
    Good
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    set_cursor v _ (markCol_lt h) h.curY h.originIn (pend_of_false rfl) (arm_of_false rfl) h
  unfold Vt.printWiden
  dsimp only
  split
  · exact layWide _ hw
  · split
    · exact layWide _ (wrapEarly _ hw)
    · exact h

theorem print {v : Vt} (ch : Char) (h : Good v) : Good (v.print ch) := by
  have hm :
    Good
      (if v.widens (v.printChar ch) = true then v.printWiden (v.printChar ch)
      else v.printMark (v.printChar ch)) := by
    split
    · exact printWiden _ h
    · exact printMark _ h
  have ha :=
    printAdvance (charWidth (v.printChar ch))
      (printPut (v.printChar ch) (charWidth (v.printChar ch))
        (printShift (charWidth (v.printChar ch))
          (printWideWrap (charWidth (v.printChar ch)) (printWrap h))))
  unfold Vt.print
  dsimp only
  split
  · split
    · exact set_last_none hm
    · exact hm
  · exact set_last _ (repeatable_kept _) (unpadAbove _ _ ha)

theorem acceptChar {v : Vt} (n : Nat) (h : Good v) : Good (v.acceptChar n) := by
  unfold Vt.acceptChar
  split
  · exact h
  · split
    · exact print _ h
    · exact print _ h

theorem stbm {v : Vt} (t b : Nat) (htb : t < b) (hb : b < v.rows) (h : Good v) :
    Good
      (Vt.moveTo
        { v with
          top := t, bot := b }
        0 0) := by
  have := h.colsPos
  have := h.rowsPos
  unfold Vt.moveTo
  refine
    { h with
      curX := ?_, curY := ?_, topLe := ?_, botLt := hb, originIn := ?_, pendX := pend_of_false rfl,
      region := Or.inl htb, armHeld := arm_of_false rfl }
  · dsimp only; omega
  · by_cases ho : v.modes.origin <;> simp [ho] <;> omega
  · dsimp only; omega
  · intro ho
    dsimp only at ho ⊢
    simp only [ho, ↓reduceIte]
    exact originRow_inside (by omega) (by omega)

theorem csiDispatch {v : Vt} (s : CsiState) (final : UInt8) (h : Good v) :
    Good (v.csiDispatch s final) := by
  unfold Vt.csiDispatch Vt.repeatAtMost
  split
  · exact h
  · split
    all_goals
      with_reducible
        first
        | exact h
        | exact good_foldl (fun v' i hh => tab hh) _ h
        | exact good_foldl (fun v' i hh => scrollUp hh) _ h
        | exact good_foldl (fun v' i hh => scrollDown hh) _ h
        | exact good_foldl (fun v' i hh => backTab hh) _ h
        | exact clearPending (insertChars _ h)
        | exact clearPending (deleteChars _ h)
        | exact clearPending (eraseChars _ h)
        |
          (split <;>
              first
              | exact clearPending (eraseScreen _ h)
              | exact eraseScreen _ h
              | exact clearPending (eraseLine _ h)
              | exact eraseLine _ h)
        | exact moveRel _ _ h
        | exact carriageReturn (moveRel _ _ h)
        | exact setCol _ h
        | exact moveTo _ _ h
        | exact eraseScreen _ h
        | exact eraseLine _ h
        | exact insertLines _ h
        | exact deleteLines _ h
        | exact deleteChars _ h
        | exact eraseChars _ h
        | exact setModes _ _ _ h
        | exact saveCursor h
        | exact applySgr _ h
        | exact restoreCursor h
        | ( dsimp only
            split
            · exact good_foldl (fun v' p hh => restoreMode p.1 hh) _ h
            · split
              · rename_i hg
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                exact stbm _ _ hg.1 hg.2 h
              · exact h)
        | ( dsimp only
            split
            · exact good_foldl (fun v' p hh => saveMode p.1 hh) _ h
            · split
              · exact saveCursor h
              · exact h)
        |
          (split <;>
              with_reducible
                first
                | exact h
                | exact saveCursor h
                | exact restoreCursor h
                | exact good_foldl (fun v' i hh => print _ hh) _ h)
        | ( dsimp only
            split <;>
              with_reducible
                first
                | exact set_tabs _ h
                | exact h
                | exact good_foldl (fun v' i hh => scrollDown hh) _ h)

theorem ctl {v : Vt} (b : UInt8) (h : Good v) : Good (v.ctl b) := by
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | exact h
      | exact backspace h
      | exact tab h
      | exact lineFeed h
      | exact carriageReturn h
      | exact print _ h
      | exact { h with }

theorem cancel {v : Vt} (b : UInt8) (h : Good v) : Good (v.cancel b) := by
  unfold Vt.cancel
  exact ctl _ (set_ground h)

theorem oscFinish {v : Vt} (acc : Array UInt8)
    (hcl : ∀ b ∈ acc.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (h : Good v) :
    Good (v.oscFinish acc) := by
  have hg := set_ground h
  have hpay :
    ∀ (p : UInt8) (text : List UInt8) (t : String),
      acc.toList = p :: 0x3B :: text →
        Cut.title text = some t →
        Good
          { v with
            pstate := .ground, title := t } :=
    fun p text t he ht =>
    { hg with
      titleOk :=
        Cut.title_titled ht fun b hb =>
          hcl b (he ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) }
  unfold Vt.oscFinish
  dsimp only
  split
  all_goals
    first
    | exact hg
    | exact { hg with titleOk := ⟨by simp [Ref.titleCap], by simp⟩ }
    | ( split
        · rename_i t ht
          exact hpay _ _ t (by assumption) ht
        · exact hg)

theorem csiFinish {v : Vt} (s : CsiState) (final : UInt8) (h : Good v) :
    Good (v.csiFinish s final) := by
  unfold Vt.csiFinish
  exact set_ground (csiDispatch _ _ h)

theorem set_pstate_csi {v : Vt} (s : CsiState) (hp : s.params.size ≤ 30) (h : Good v) :
    Good { v with pstate := .csi s } := { h with capped := hp }

theorem set_pstate_osc {v : Vt} (acc : Array UInt8) (e : Bool) (hacc : acc.size ≤ 2048)
    (hcl : ∀ b ∈ acc.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (h : Good v) :
    Good { v with pstate := .osc acc e } := { h with capped := ⟨hacc, hcl⟩ }

theorem set_pstate_esc {v : Vt} (h : Good v) : Good { v with pstate := .esc } :=
  { h with capped := trivial }

theorem set_pstate_escInter {v : Vt} (b : UInt8) (h : Good v) :
    Good { v with pstate := .escInter b } := { h with capped := trivial }

theorem set_pstate_str {v : Vt} (sos e : Bool) (h : Good v) :
    Good { v with pstate := .str sos e } := { h with capped := trivial }

theorem high {v : Vt} (p : PState) (b : UInt8) (hp : p.Capped) (h : Good v) :
    Good (v.high p b) := by
  unfold Vt.high
  exact
    { h with
      capped := by
        dsimp only;
        split <;>
          first
          | exact hp
          | trivial }

theorem set_u8 {v : Vt} (n a : Nat) (hn : n ≤ 3) (h : Good v) :
    Good
      { v with
        u8need := n, u8acc := a } := { h with u8Le := hn }

theorem set_sb {v : Vt} (r : Ring) (hr : r.size ≤ sbCap) (h : Good v) : Good { v with sb := r } :=
  { h with sbLe := hr }

theorem capped_of_fits : ∀ {p : PState}, p.fits = true → p.Capped
  | .ground, _ | .esc, _ | .escInter _, _ | .str _ _, _ => trivial
  | .csi s, h => by
    simp only [PState.fits, CsiState.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  | .osc acc _, h => by
    simp only [PState.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
    refine ⟨h.1, fun b mem => ?_⟩
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h.2 b mem
    exact ⟨a, b, c, d⟩
  | .c1 p, h => capped_of_fits (p := p) h

theorem of_quiesce {v : Vt} (h : Good v.quiesce) (fits : v.begun.fits = true) : Good v := by
  simp only [Begun.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  exact
    { h with
      u8Le := fits.1.2, capped := capped_of_fits fits.1.1 }

theorem stepGround {v : Vt} (b : UInt8) (h : Good v) : Good (v.stepGround b) := by
  unfold Vt.stepGround
  have u8 := h.u8Le
  split
  · exact set_pstate_esc h
  split
  · exact ctl _ h
  split
  · exact h
  split
  · exact acceptChar _ h
  split
  · dsimp only
    split
    · exact acceptChar _ (set_u8 0 0 (by omega) h)
    · exact set_u8 (v.u8need - 1) _ (by omega) h
  split
  · exact print _ h
  split
  · exact set_u8 1 _ (by omega) h
  split
  · exact set_u8 2 _ (by omega) h
  split
  · exact set_u8 3 _ (by omega) h
  · exact print _ h

theorem stepEsc {v : Vt} (b : UInt8) (h : Good v) : Good (v.stepEsc b) := by
  unfold Vt.stepEsc
  dsimp only
  split
  · exact cancel _ h
  split
  · exact high _ _ trivial h
  split
  all_goals
    with_reducible
      first
      | exact h
      | exact set_pstate_csi {} (by simp) h
      | exact set_pstate_osc #[] false (by simp) (by simp) h
      | exact set_pstate_str _ _ h
      | exact set_pstate_escInter _ h
      | exact set_ground h
      | exact set_ground (lineFeed h)
      | exact set_ground (lineFeed (carriageReturn h))
      | exact set_ground (reverseIndex h)
      | exact set_ground (saveCursor h)
      | exact set_ground (restoreCursor h)
      | exact { set_ground h with }
      | exact { good_init v.cols v.rows with titleOk := h.titleOk }
      | ( repeat' split
          all_goals
            with_reducible
              first
              | exact set_pstate_escInter _ h
              | exact set_ground h
              | exact ctl _ h)

theorem stepEscInter {v : Vt} (i b : UInt8) (h : Good v) : Good (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  split
  · exact cancel _ h
  split
  · exact high _ _ trivial h
  repeat' split
  all_goals
    first
    | exact { h with capped := trivial }
    | exact ctl _ h

theorem stepCsi {v : Vt} (s : CsiState) (b : UInt8) (hs : s.params.size ≤ 30) (h : Good v) :
    Good (v.stepCsi s b) := by
  fun_cases Vt.stepCsi v s b
  all_goals
    first
    |
      with_reducible
        first
        | exact h
        | exact set_pstate_csi _ hs h
        | exact set_pstate_csi _ (csiPush_le s _ hs) h
        | exact csiFinish _ _ h
        | exact set_pstate_esc h
        | exact ctl _ h
        | exact set_ground h
        | exact csiInterEnd _ _ h
    | exact set_pstate_csi (s.withInter _) hs h
    |
      exact
        set_pstate_csi (s.mark _)
          (by
            rw [CsiState.mark_params]; exact hs)
          h
    |
      exact
        set_pstate_csi _
          (by
            rw [CsiState.late_params]; exact hs)
          h
    |
      exact
        set_pstate_csi _
          (by
            rw [CsiState.late_params]; exact csiPush_le s _ hs)
          h
    | exact cancel _ h
    | exact high _ _ hs h

theorem oscEscape {v : Vt} (acc : Array UInt8) (b : UInt8) (hacc : acc.size ≤ 2048)
    (hcl : ∀ b ∈ acc.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (h : Good v) :
    Good (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact high _ _ ⟨hacc, hcl⟩ h
  split
  · exact oscFinish _ hcl h
  split
  · exact h
  split
  · exact ctl _ h
  · exact stepEsc _ (set_pstate_esc h)

theorem stepOsc {v : Vt} (acc : Array UInt8) (e : Bool) (b : UInt8) (hacc : acc.size ≤ 2048)
    (hcl : ∀ b ∈ acc.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) (h : Good v) :
    Good (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact cancel _ h
  rename_i hcan
  split
  · exact oscEscape _ _ hacc hcl h
  split
  · exact oscFinish _ hcl h
  rename_i hbel
  split
  · exact set_pstate_osc _ _ hacc hcl h
  rename_i hesc
  split
  · exact set_pstate_osc _ _ hacc hcl h
  · rename_i hlt
    refine set_pstate_osc _ _ ?_ ?_ h
    · simp only [Array.size_push]
      omega
    · intro x hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hcl x hx
      · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcan
        simp only [beq_iff_eq] at hbel hesc
        exact ⟨hbel, hesc, hcan.1, hcan.2⟩

theorem strEscape {v : Vt} (sos : Bool) (b : UInt8) (h : Good v) : Good (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact high _ _ trivial h
  split
  · exact set_ground h
  split
  · exact h
  split
  · exact ctl _ h
  · exact stepEsc _ (set_pstate_esc h)

theorem stepStr {v : Vt} (sos e : Bool) (b : UInt8) (h : Good v) : Good (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact cancel _ h
  split
  · exact strEscape _ _ h
  split
  · exact set_pstate_str _ _ h
  split
  · exact ctl _ h
  · exact set_pstate_str _ _ h

theorem resume {v : Vt} (b : UInt8) (h : Good v) : Good (v.resume b) := by
  unfold Vt.resume
  split
  · rename_i inner heq
    have hc := h.capped
    rw [heq] at hc
    exact
      { h with
        capped := by
          dsimp only;
          split <;>
            first
            | exact hc
            | trivial }
  · exact h

theorem abortUtf8 {v : Vt} (b : UInt8) (h : Good v) : Good (v.abortUtf8 b) := by
  unfold Vt.abortUtf8
  split
  · exact print _ (set_u8 0 0 (by omega) h)
  · exact h

theorem settle {w : Vt} (p : Bool) (h : Good w) : Good (Vt.settle p w) :=
  { h with
    lastOk := fun c e => by
      simp only at e
      split at e
      · exact nomatch e
      · exact h.lastOk c e }

theorem step {v : Vt} (b : UInt8) (h : Good v) : Good (v.step b) := by
  unfold Vt.step
  dsimp only
  apply settle
  have h' := abortUtf8 b (resume b h)
  split
  all_goals
    with_reducible
      first
      | exact stepGround _ h'
      | exact stepEsc _ h'
      | exact stepEscInter _ _ h'
      | (rename_i heq; exact stepCsi _ _ (h'.csiLe _ heq) h')
      | (rename_i heq; exact stepOsc _ _ _ (h'.oscLe _ _ heq) (h'.oscClean _ _ heq) h')
      | exact stepStr _ _ _ h'
      | exact set_ground h'

theorem feed {v : Vt} (bytes : List UInt8) (h : Good v) : Good (v.feed bytes) :=
  good_foldl (fun _ b hh => step b hh) bytes h

theorem resize {v : Vt} (cols rows : Nat) (h : Good v) : Good (v.resize cols rows) := by
  unfold Vt.resize
  dsimp only
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [ite_eq_left hsame]; exact h
  rw [ite_eq_right hsame]
  obtain ⟨hc1, hc2, -⟩ := clampDim_range cols
  obtain ⟨hr1, hr2, -⟩ := clampDim_range rows
  have hsb := dropNewest_size v.sb (min (clampDim rows - v.rows) v.sb.toList.length) h.sbLe
  have hp := Nat.min_le_left (clampDim rows - v.rows) v.sb.toList.length
  have hy := h.curY
  have hsy := h.savY
  split
  · next
      hv =>
      refine
        ⟨hc1, hr1, hc2, hr2, refit_x_lt _ _ _ _ hc1, ?_, refit_x_lt _ _ _ _ hc1, ?_, fun g s hs =>
          ?_, ?_, ?_, ring_pushAll_le _ hsb, h.u8Le, h.capped, fun _ =>
          originRow_inside (Nat.zero_le _) ?_, refit_pendX _ _ _ _ hc1 h.pendX,
          refit_pendX _ _ _ _ hc1 h.savPendX, fun g s hs => ?_, ?_, h.lastOk,
          refit_x_lt _ _ _ _ hc1, ?_, refit_pendX _ _ _ _ hc1 h.keptPendX, fun g s hs => ?_,
          h.mouseOk, h.x10Ok, h.slotOk, h.titleOk, refit_armHeld _ _ _ _ h.armHeld,
          refit_armHeld _ _ _ _ h.savArmHeld, fun g s hs => ?_, refit_armHeld _ _ _ _ h.keptArmHeld⟩
      all_goals
        first
        | ( have hs' : v.altGrid = some (g, s) := hs
            rw [hv] at hs'
            exact nomatch hs')
        | (simp only [refit_y]; omega)
  · next g s hv =>
      have hac := h.altCur g s hv
      refine
        ⟨hc1, hr1, hc2, hr2, refit_x_lt _ _ _ _ hc1, ?_, refit_x_lt _ _ _ _ hc1, ?_, fun g' s' hs =>
          ?_, ?_, ?_, ring_pushAll_le _ hsb, h.u8Le, h.capped, fun _ =>
          originRow_inside (Nat.zero_le _) ?_, refit_pendX _ _ _ _ hc1 h.pendX,
          refit_pendX _ _ _ _ hc1 h.savPendX, fun g' s' hs => ?_, ?_, h.lastOk, ?_, ?_, fun hf =>
          ?_, fun _ _ _ => h.keptBlank g s hv, h.mouseOk, h.x10Ok, h.slotOk, h.titleOk,
          refit_armHeld _ _ _ _ h.armHeld, refit_armHeld _ _ _ _ h.savArmHeld, fun g' s' hs => ?_,
          h.keptArmHeld⟩
      all_goals
        first
        | (simp only [refit_y]; omega)
        | skip
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        exact
          ⟨refit_x_lt _ _ _ _ hc1, by
            simp only [refit_y]; omega⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        exact refit_pendX _ _ _ _ hc1 (h.altPendX g s hv)
      · dsimp only; rw [h.keptBlank g s hv]; show 0 < _; omega
      · dsimp only; rw [h.keptBlank g s hv]; show 0 < _; omega
      · dsimp only at hf; rw [h.keptBlank g s hv] at hf; exact absurd hf (by decide)
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        exact refit_armHeld _ _ _ _ (h.altArmHeld g s hv)

end Terminal.Vt.Good

namespace Terminal.Vt

theorem feed_nil (v : Vt) : v.feed [] = v := rfl

theorem feed_cons (v : Vt) (b : UInt8) (bs : List UInt8) : v.feed (b :: bs) = (v.step b).feed bs :=
  rfl

theorem feed_append (v : Vt) (a b : List UInt8) : v.feed (a ++ b) = (v.feed a).feed b := by
  simp [Vt.feed]

theorem frame_putCell (v : Vt) (x y : Nat) (c : Cell) :
    v.putCell x y c = { v with grid := (v.putCell x y c).grid } := by rfl

theorem setIfInBounds_getD_eq_modify {α : Type} (xs : Array α) (i : Nat) (d : α) (f : α → α) :
    xs.setIfInBounds i (f (xs.getD i d)) = xs.modify i f := by
  apply Array.ext (by simp)
  intro j h1 _
  simp only [Array.size_setIfInBounds] at h1
  rw [Array.getElem_setIfInBounds h1, Array.getElem_modify]
  split <;> simp_all

theorem putCell_eq (v : Vt) (x y : Nat) (c : Cell) :
    v.putCell x y c =
      { v with grid := v.grid.setIfInBounds y ((v.getRow y).setIfInBounds x c) } := by
  rw [Vt.putCell, Vt.getRow, setIfInBounds_getD_eq_modify v.grid y _ (·.setIfInBounds x c)]

theorem mendRow_eq (v : Vt) (x y : Nat) :
    v.mendRow x y = { v with grid := v.grid.setIfInBounds y ((v.getRow y).mendNear x) } := by
  rw [Vt.mendRow, Vt.getRow, setIfInBounds_getD_eq_modify v.grid y _ (·.mendNear x)]

theorem frame_moveTo (v : Vt) (x y : Nat) :
    v.moveTo x y = { v with cursor := (v.moveTo x y).cursor } := by rfl

theorem frame_eraseRowSpan (v : Vt) (y a b : Nat) :
    v.eraseRowSpan y a b =
      { v with
        grid := (v.eraseRowSpan y a b).grid, ends := (v.eraseRowSpan y a b).ends,
        sb := { v.sb with ends := (v.eraseRowSpan y a b).sb.ends } } := by
  rfl

theorem eraseRowSpan_eq (v : Vt) (y a b : Nat) :
    v.eraseRowSpan y a b =
      Vt.unpadAbove
        { v with
          grid :=
            v.grid.setIfInBounds y
              ((List.range (b - a)).foldl
                  (fun (r : Row) i => r.setIfInBounds (a + i) (Cell.erased v.pen))
                  (v.getRow y)).mend,
          ends := if a ≤ v.cols - 1 ∧ v.cols - 1 < b then setEndAt v.ends y .hard else v.ends }
        y := by
  rw [Vt.eraseRowSpan, Vt.getRow,
    setIfInBounds_getD_eq_modify v.grid y _ fun row =>
      ((List.range (b - a)).foldl (fun (r : Row) i => r.setIfInBounds (a + i) (Cell.erased v.pen))
          row).mend]

theorem frame_scrollUpPush (v : Vt) (t b : Nat) (a : Bool) (e : End) :
    v.scrollUpPush t b a e =
      { v with
        grid := (v.scrollUpPush t b a e).grid, sb := (v.scrollUpPush t b a e).sb,
        ends := (v.scrollUpPush t b a e).ends, pushed := (v.scrollUpPush t b a e).pushed } := by
  rfl

theorem frame_scrollUpIn (v : Vt) (t b : Nat) (a : Bool) :
    v.scrollUpIn t b a =
      { v with
        grid := (v.scrollUpIn t b a).grid, sb := (v.scrollUpIn t b a).sb,
        ends := (v.scrollUpIn t b a).ends, pushed := (v.scrollUpIn t b a).pushed } := by
  rfl

theorem frame_scrollUpIn_false (v : Vt) (t b : Nat) :
    v.scrollUpIn t b false =
      { v with
        grid := (v.scrollUpIn t b false).grid, ends := (v.scrollUpIn t b false).ends,
        sb := { v.sb with ends := (v.scrollUpIn t b false).sb.ends } } := by
  unfold Vt.scrollUpIn Vt.scrollUpPush
  dsimp only
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem frame_lineFeed (v : Vt) :
    v.lineFeed =
      { v with
        grid := v.lineFeed.grid, cursor := v.lineFeed.cursor, sb := v.lineFeed.sb,
        ends := v.lineFeed.ends, pushed := v.lineFeed.pushed } := by
  unfold Vt.lineFeed Vt.scrollUp Vt.scrollUpIn Vt.clearPending
  dsimp only
  repeat' split
  all_goals rfl

example (v : Vt) (t b : Nat) (a : Bool) : (v.scrollUpIn t b a).pstate = v.pstate := by
  rw [frame_scrollUpIn]

example (v : Vt) (t b : Nat) (a : Bool) : (v.scrollUpIn t b a).u8need = v.u8need := by
  rw [frame_scrollUpIn]

example (v : Vt) (t b : Nat) (a : Bool) : (v.scrollUpIn t b a).cols = v.cols := by
  rw [frame_scrollUpIn]

example (v : Vt) (t b : Nat) (a : Bool) : (v.scrollUpIn t b a).modes.origin = v.modes.origin := by
  rw [frame_scrollUpIn]

example (v : Vt) (t b : Nat) (a : Bool) : (v.scrollUpIn t b a).top = v.top := by
  rw [frame_scrollUpIn]

example (v : Vt) : v.lineFeed.saved = v.saved := by rw [frame_lineFeed]

theorem frame_clearPending (v : Vt) :
    v.clearPending = { v with cursor := v.clearPending.cursor } := by rfl

theorem frame_carriageReturn (v : Vt) :
    v.carriageReturn = { v with cursor := v.carriageReturn.cursor } := by rfl

theorem frame_setCol (v : Vt) (x : Nat) :
    v.setCol x = { v with cursor := (v.setCol x).cursor } := by rfl

theorem frame_scrollDownIn (v : Vt) (t b : Nat) :
    v.scrollDownIn t b =
      { v with
        grid := (v.scrollDownIn t b).grid, ends := (v.scrollDownIn t b).ends,
        sb := { v.sb with ends := (v.scrollDownIn t b).sb.ends } } := by
  rfl

theorem frame_applySgr (v : Vt) (ps : List (Nat × Bool)) :
    v.applySgr ps = { v with pen := (v.applySgr ps).pen } := by rfl

theorem restoreModes_keeps {α : Type} (π : Vt → α) (hπ : ∀ w n, π (w.restoreMode n) = π w) :
    ∀ (ps : List (Nat × Bool)) (v : Vt), π (ps.foldl (fun w p => w.restoreMode p.1) v) = π v
  | [], _ => rfl
  | p :: ps, v => (restoreModes_keeps π hπ ps (v.restoreMode p.1)).trans (hπ v p.1)

theorem saveModes_keeps {α : Type} (π : Vt → α) (hπ : ∀ w n, π (w.saveMode n) = π w) :
    ∀ (ps : List (Nat × Bool)) (v : Vt), π (ps.foldl (fun w p => w.saveMode p.1) v) = π v
  | [], _ => rfl
  | p :: ps, v => (saveModes_keeps π hπ ps (v.saveMode p.1)).trans (hπ v p.1)

theorem frame_backTab (v : Vt) : v.backTab = { v with cursor := v.backTab.cursor } := by rfl

theorem frame_backspace (v : Vt) : v.backspace = { v with cursor := v.backspace.cursor } := by rfl

theorem frame_tab (v : Vt) : v.tab = { v with cursor := v.tab.cursor } := by rfl

theorem frame_eraseLine (v : Vt) (m : Nat) :
    v.eraseLine m =
      { v with
        grid := (v.eraseLine m).grid, ends := (v.eraseLine m).ends,
        sb := { v.sb with ends := (v.eraseLine m).sb.ends } } := by
  unfold Vt.eraseLine; repeat' split
  all_goals rfl

theorem frame_grid_foldl {α : Type} (f : Vt → α → Vt)
    (hf : ∀ w a, f w a = { w with grid := (f w a).grid }) (l : List α) (v : Vt) :
    l.foldl f v = { v with grid := (l.foldl f v).grid } := by
  refine invariant_foldl (fun w => w = { v with grid := w.grid }) f ?_ l v rfl
  intro w a hw
  exact (hf w a).trans (congrArg (fun u => { u with grid := (f w a).grid }) hw)

theorem frame_gridEnds_foldl {α : Type} (f : Vt → α → Vt)
    (hf :
      ∀ w a,
        f w a =
          { w with
            grid := (f w a).grid, ends := (f w a).ends })
    (l : List α) (v : Vt) :
    l.foldl f v =
      { v with
        grid := (l.foldl f v).grid, ends := (l.foldl f v).ends } := by
  refine
    invariant_foldl
      (fun w =>
        w =
          { v with
            grid := w.grid, ends := w.ends })
      f ?_ l v rfl
  intro w a hw
  exact
    (hf w a).trans
      (congrArg
        (fun u =>
          { u with
            grid := (f w a).grid, ends := (f w a).ends })
        hw)

theorem frame_screen_foldl {α : Type} (f : Vt → α → Vt)
    (hf :
      ∀ w a,
        f w a =
          { w with
            grid := (f w a).grid, ends := (f w a).ends,
            sb := { w.sb with ends := (f w a).sb.ends } })
    (l : List α) (v : Vt) :
    l.foldl f v =
      { v with
        grid := (l.foldl f v).grid, ends := (l.foldl f v).ends,
        sb := { v.sb with ends := (l.foldl f v).sb.ends } } := by
  refine
    invariant_foldl
      (fun w =>
        w =
          { v with
            grid := w.grid, ends := w.ends, sb := { v.sb with ends := w.sb.ends } })
      f ?_ l v rfl
  intro w a hw
  exact
    (hf w a).trans
      (congrArg
        (fun u =>
          { u with
            grid := (f w a).grid, ends := (f w a).ends,
            sb := { u.sb with ends := (f w a).sb.ends } })
        hw)

theorem frame_insertLines (v : Vt) (n : Nat) :
    v.insertLines n =
      { v with
        grid := (v.insertLines n).grid, cursor := (v.insertLines n).cursor,
        ends := (v.insertLines n).ends,
        sb := { v.sb with ends := (v.insertLines n).sb.ends } } := by
  unfold Vt.insertLines Vt.repeatAtMost
  dsimp only
  split
  · rfl
  · rw [frame_screen_foldl _ (fun w _ => frame_scrollDownIn w _ _) _ _]
    rfl

theorem frame_deleteLines (v : Vt) (n : Nat) :
    v.deleteLines n =
      { v with
        grid := (v.deleteLines n).grid, cursor := (v.deleteLines n).cursor,
        ends := (v.deleteLines n).ends,
        sb := { v.sb with ends := (v.deleteLines n).sb.ends } } := by
  unfold Vt.deleteLines Vt.repeatAtMost
  dsimp only
  split
  · rfl
  · rw [frame_screen_foldl _ (fun w _ => frame_scrollUpIn_false w _ _) _ _]
    rfl

theorem frame_eraseScreen (v : Vt) (m : Nat) :
    v.eraseScreen m =
      { v with
        grid := (v.eraseScreen m).grid, ends := (v.eraseScreen m).ends,
        sb := if m = 3 then {} else { v.sb with ends := (v.eraseScreen m).sb.ends },
        erased := if m = 3 then v.erased + 1 else v.erased } := by
  unfold Vt.eraseScreen
  split
  · exact
      (frame_screen_foldl _ (fun w _ => frame_eraseRowSpan w _ _ _) _ _).trans
        (congrArg
          (fun (w : Vt) =>
            { w with
              grid := (v.eraseScreen 0).grid, ends := (v.eraseScreen 0).ends,
              sb := { w.sb with ends := (v.eraseScreen 0).sb.ends } })
          (frame_eraseLine v 0))
  · exact
      (frame_screen_foldl _ (fun w _ => frame_eraseRowSpan w _ _ _) _ _).trans
        (congrArg
          (fun (w : Vt) =>
            { w with
              grid := (v.eraseScreen 1).grid, ends := (v.eraseScreen 1).ends,
              sb := { w.sb with ends := (v.eraseScreen 1).sb.ends } })
          (frame_eraseLine v 1))
  · exact frame_screen_foldl _ (fun w _ => frame_eraseRowSpan w _ _ _) _ v
  · rfl
  · simp only [ite_eq_right (by assumption : m ≠ 3)]

theorem frame_reverseIndex (v : Vt) :
    v.reverseIndex =
      { v with
        grid := v.reverseIndex.grid, cursor := v.reverseIndex.cursor, ends := v.reverseIndex.ends,
        sb := { v.sb with ends := v.reverseIndex.sb.ends } } := by
  unfold Vt.reverseIndex Vt.scrollDown Vt.scrollDownIn Vt.clearPending
  dsimp only
  repeat' split
  all_goals rfl

theorem frame_setEnd (v : Vt) (y : Nat) (e : End) :
    v.setEnd y e = { v with ends := (v.setEnd y e).ends } := by rfl

theorem frame_unpadAbove (v : Vt) (y : Nat) (on : Bool) :
    v.unpadAbove y on =
      { v with
        ends := (v.unpadAbove y on).ends,
        sb := { v.sb with ends := (v.unpadAbove y on).sb.ends } } := by
  rfl

theorem grid_unpadAbove (v : Vt) (y : Nat) (on : Bool) : (v.unpadAbove y on).grid = v.grid := rfl

theorem cursor_unpadAbove (v : Vt) (y : Nat) (on : Bool) :
    (v.unpadAbove y on).cursor = v.cursor := rfl

theorem getRow_unpadAbove (v : Vt) (y : Nat) (on : Bool) (z : Nat) :
    (v.unpadAbove y on).getRow z = v.getRow z := rfl

theorem getCell_unpadAbove (v : Vt) (y : Nat) (on : Bool) (x z : Nat) :
    (v.unpadAbove y on).getCell x z = v.getCell x z := rfl

theorem sbData_unpadAbove (v : Vt) (y : Nat) (on : Bool) :
    (v.unpadAbove y on).sb.data = v.sb.data := rfl

theorem sbStart_unpadAbove (v : Vt) (y : Nat) (on : Bool) :
    (v.unpadAbove y on).sb.start = v.sb.start := rfl

theorem sbToList_unpadAbove (v : Vt) (y : Nat) (on : Bool) :
    (v.unpadAbove y on).sb.toList = v.sb.toList := rfl

theorem Ring.softenNewest_false (r : Ring) : r.softenNewest false = r := rfl

theorem sb_unpadAbove_ne (v : Vt) (y : Nat) (on : Bool) (hy : y ≠ 0) :
    (v.unpadAbove y on).sb = v.sb := by
  have h0 : (y == 0) = false := by simp [hy]
  show
    v.sb.softenNewest
        (on && y == 0 && v.altGrid.isNone && v.sb.newestPadded &&
          !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0)) =
      v.sb
  simp only [h0, Bool.and_false, Bool.false_and, Ring.softenNewest_false]

theorem getD_setEndAt (es : Array End) (y y' : Nat) (e : End) :
    (setEndAt es y e).getD y' .hard = if y' = y then e else es.getD y' .hard := by
  unfold setEndAt
  split
  · rename_i h
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases h1 : y = y'
    · subst h1; simp [h]
    · simp [h1, Ne.symm h1]
  · rename_i h
    have hy : es.size + (y - es.size) = y := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_append,
      Array.size_replicate, hy, Array.getElem?_append, Array.getElem?_replicate]
    by_cases h1 : y' = y
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : y' < es.size
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, Array.getElem?_eq_none (by omega)]
        split <;> rfl

theorem endOf_setEndAt (es : Array End) (rows y y' : Nat) (e : End) :
    endOf (setEndAt es y e) rows y' = if y' = y ∧ y' + 1 < rows then e else endOf es rows y' := by
  unfold endOf
  rw [getD_setEndAt]
  by_cases h1 : y' + 1 < rows
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : y' = y
    · rw [ite_eq_left h2, ite_eq_left ⟨h2, h1⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2), ite_eq_right h1]

theorem rowEnd_unpadAbove_self (v : Vt) (y : Nat) (on : Bool) :
    (v.unpadAbove y on).rowEnd y = v.rowEnd y := by
  unfold Vt.unpadAbove Vt.rowEnd
  dsimp only
  split
  · rename_i h
    have hy0 : y ≠ 0 := by
      intro h0
      subst h0
      simp at h
    rw [endOf_setEndAt, ite_eq_right (fun h' => by omega)]
  · rfl

def Ring.Like (a b : Ring) : Prop := a.data = b.data ∧ a.start = b.start

theorem Ring.Like.refl (r : Ring) : r.Like r := ⟨rfl, rfl⟩

theorem Ring.Like.symm {a b : Ring} (h : a.Like b) : b.Like a := ⟨h.1.symm, h.2.symm⟩

theorem Ring.Like.trans {a b c : Ring} (h₁ : a.Like b) (h₂ : b.Like c) : a.Like c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem Ring.Like.of_eq {a b : Ring} (h : a = b) : a.Like b := h ▸ .refl a

theorem Ring.like_ends (r : Ring) (es : Array End) : Ring.Like { r with ends := es } r := ⟨rfl, rfl⟩

theorem Ring.like_hardenNewest (r : Ring) : r.hardenNewest.Like r := ⟨rfl, rfl⟩

theorem Ring.Like.toList {a b : Ring} (h : a.Like b) : a.toList = b.toList := by
  unfold Ring.toList
  rw [h.1, h.2]

theorem Ring.Like.size {a b : Ring} (h : a.Like b) : a.data.size = b.data.size := by rw [h.1]

theorem Ring.Like.push {a b : Ring} (h : a.Like b) (row : Row) (e e' : End) :
    (a.push row e).Like (b.push row e') := by
  obtain ⟨da, sa, ea⟩ := a
  obtain ⟨db, sb, eb⟩ := b
  obtain ⟨hd, hs⟩ := h
  dsimp only at hd hs
  subst hd hs
  unfold Ring.push
  by_cases h1 : da.size < sbCap
  · by_cases h2 : sa = 0
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨rfl, rfl⟩
  · simp only [h1, ↓reduceIte]
    exact ⟨rfl, rfl⟩

theorem Ring.like_softenNewest (r : Ring) (on : Bool) : (r.softenNewest on).Like r := ⟨rfl, rfl⟩

theorem like_unpadAbove (v : Vt) (y : Nat) (on : Bool) : (v.unpadAbove y on).sb.Like v.sb :=
  ⟨rfl, rfl⟩

theorem frame_wrapEnding (v : Vt) (e : End) :
    v.wrapEnding e =
      { v with
        grid := (v.wrapEnding e).grid, cursor := (v.wrapEnding e).cursor, sb := (v.wrapEnding e).sb,
        ends := (v.wrapEnding e).ends, pushed := (v.wrapEnding e).pushed } := by
  unfold Vt.wrapEnding Vt.carriageReturn Vt.lineFeed Vt.clearPending Vt.scrollUp Vt.scrollUpIn
    Vt.setEnd
  dsimp only
  repeat' split
  all_goals rfl

theorem frame_printWrap (v : Vt) :
    v.printWrap =
      { v with
        grid := v.printWrap.grid, cursor := v.printWrap.cursor, sb := v.printWrap.sb,
        ends := v.printWrap.ends, pushed := v.printWrap.pushed } := by
  unfold Vt.printWrap
  split
  · split
    · exact frame_wrapEnding v _
    · rfl
  · rfl

theorem frame_printWideWrap (v : Vt) (w : Nat) :
    v.printWideWrap w =
      { v with
        grid := (v.printWideWrap w).grid, cursor := (v.printWideWrap w).cursor,
        sb := (v.printWideWrap w).sb, ends := (v.printWideWrap w).ends,
        pushed := (v.printWideWrap w).pushed } := by
  unfold Vt.printWideWrap
  split
  · exact frame_wrapEnding _ _
  · rfl

theorem frame_printEnds (v : Vt) (w : Nat) :
    v.printEnds w = { v with ends := (v.printEnds w).ends } := by rfl

theorem frame_printShift (v : Vt) (w : Nat) :
    v.printShift w = { v with grid := (v.printShift w).grid } := by
  unfold Vt.printShift; dsimp only; split <;> rfl

theorem frame_mendRow (v : Vt) (x y : Nat) :
    v.mendRow x y = { v with grid := (v.mendRow x y).grid } := by rfl

theorem frame_printPut (v : Vt) (ch : Char) (w : Nat) :
    v.printPut ch w = { v with grid := (v.printPut ch w).grid } := by
  unfold Vt.printPut
  dsimp only
  repeat' split
  all_goals (rw [frame_mendRow]; rfl)

theorem frame_printMark (v : Vt) (ch : Char) :
    v.printMark ch =
      { v with
        grid := (v.printMark ch).grid, ends := (v.printMark ch).ends } := by
  unfold Vt.printMark
  dsimp only
  repeat' split
  all_goals rfl

def Vt.markEnds (v : Vt) (cx : Nat) : Array End :=
  if cx + 1 ≥ v.cols && v.rowEnd v.cursor.y == .padded then setEndAt v.ends v.cursor.y .soft
  else v.ends

theorem markEnds_of_unpadded (v : Vt) (cx : Nat) (h : (v.rowEnd v.cursor.y == .padded) = false) :
    v.markEnds cx = v.ends := by
  unfold Vt.markEnds
  simp only [h, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem frame_printAdvance (v : Vt) (w : Nat) :
    v.printAdvance w =
      { v with
        cursor := (v.printAdvance w).cursor, ends := (v.printAdvance w).ends } := by
  unfold Vt.printAdvance; dsimp only; split <;> rfl

theorem cursorY_printAdvance (v : Vt) (w : Nat) : (v.printAdvance w).cursor.y = v.cursor.y := by
  unfold Vt.printAdvance; dsimp only; split <;> rfl

theorem frame_toAlt (v : Vt) :
    v.toAlt =
      { v with
        grid := v.toAlt.grid, saved := v.toAlt.saved, altGrid := v.toAlt.altGrid,
        altKept := v.toAlt.altKept, altSaved := v.toAlt.altSaved, ends := v.toAlt.ends,
        stashEnds := v.toAlt.stashEnds, keptEnds := v.toAlt.keptEnds } := by
  unfold Vt.toAlt; split <;> rfl

theorem frame_toMain (v : Vt) :
    v.toMain =
      { v with
        grid := v.toMain.grid, saved := v.toMain.saved, altGrid := v.toMain.altGrid,
        altKept := v.toMain.altKept, altSaved := v.toMain.altSaved, ends := v.toMain.ends,
        stashEnds := v.toMain.stashEnds, keptEnds := v.toMain.keptEnds } := by
  unfold Vt.toMain; split <;> rfl

theorem frame_cleared (v : Vt) :
    v.cleared =
      { v with
        grid := v.cleared.grid, cursor := v.cleared.cursor, ends := v.cleared.ends } := rfl

theorem frame_enterAlt (v : Vt) :
    v.enterAlt =
      { v with
        grid := v.enterAlt.grid, cursor := v.enterAlt.cursor, saved := v.enterAlt.saved,
        altGrid := v.enterAlt.altGrid, altKept := v.enterAlt.altKept,
        altSaved := v.enterAlt.altSaved, ends := v.enterAlt.ends, stashEnds := v.enterAlt.stashEnds,
        keptEnds := v.enterAlt.keptEnds } := by
  unfold Vt.enterAlt Vt.cleared Vt.saveCursor Vt.toAlt; dsimp only; split <;> rfl

theorem frame_leaveAltClear (v : Vt) :
    v.leaveAltClear =
      { v with
        grid := v.leaveAltClear.grid, cursor := v.leaveAltClear.cursor,
        saved := v.leaveAltClear.saved, altGrid := v.leaveAltClear.altGrid,
        altKept := v.leaveAltClear.altKept, altSaved := v.leaveAltClear.altSaved,
        ends := v.leaveAltClear.ends, stashEnds := v.leaveAltClear.stashEnds,
        keptEnds := v.leaveAltClear.keptEnds } := by
  unfold Vt.leaveAltClear Vt.cleared Vt.toMain
  dsimp only
  repeat' split
  all_goals rfl

theorem frame_leaveAlt (v : Vt) :
    v.leaveAlt =
      { v with
        grid := v.leaveAlt.grid, cursor := v.leaveAlt.cursor, pen := v.leaveAlt.pen,
        modes := v.leaveAlt.modes, saved := v.leaveAlt.saved, altGrid := v.leaveAlt.altGrid,
        altKept := v.leaveAlt.altKept, altSaved := v.leaveAlt.altSaved, g0Line := v.leaveAlt.g0Line,
        g1Line := v.leaveAlt.g1Line, shiftOut := v.leaveAlt.shiftOut, ends := v.leaveAlt.ends,
        stashEnds := v.leaveAlt.stashEnds, keptEnds := v.leaveAlt.keptEnds } := by
  unfold Vt.leaveAlt Vt.restoreCursor Vt.restoreFrom Vt.toMain
  split <;> rfl

theorem frame_oscFinish (v : Vt) (acc : Array UInt8) :
    v.oscFinish acc =
      { v with
        pstate := (v.oscFinish acc).pstate, title := (v.oscFinish acc).title } := by
  unfold Vt.oscFinish; dsimp only; repeat' split
  all_goals rfl

theorem csiDispatch_skipped (v : Vt) {s : CsiState} {final : UInt8}
    (hi : (s.ignore || !s.takes final) = true) : v.csiDispatch s final = v := by
  unfold Vt.csiDispatch; rw [ite_eq_left hi]

theorem csiDispatch_ignored (v : Vt) {s : CsiState} (final : UInt8) (hi : s.ignore = true) :
    v.csiDispatch s final = v := csiDispatch_skipped v
    (by
      rw [hi]; rfl)

theorem csiDispatch_untaken (v : Vt) {s : CsiState} {final : UInt8} (ht : s.takes final = false) :
    v.csiDispatch s final = v := csiDispatch_skipped v (by rw [ht, Bool.not_false, Bool.or_true])

theorem frame_csiDispatch_cup (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x48 = { v with cursor := (v.csiDispatch s 0x48).cursor } := by
  by_cases hi : (s.ignore || !s.takes 0x48) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]; exact frame_moveTo _ _ _

theorem frame_csiDispatch_cha (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x47 = { v with cursor := (v.csiDispatch s 0x47).cursor } := by
  by_cases hi : (s.ignore || !s.takes 0x47) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]; exact frame_setCol _ _

theorem frame_csiDispatch_sgr (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x6D = { v with pen := (v.csiDispatch s 0x6D).pen } := by
  by_cases hi : (s.ignore || !s.takes 0x6D) = true
  · rw [csiDispatch_skipped v hi]
  · unfold Vt.csiDispatch; rw [ite_eq_right hi]; exact frame_applySgr _ _

theorem frame_csiDispatch_tbc (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x67 = { v with tabs := (v.csiDispatch s 0x67).tabs } := by
  generalize hw : v.csiDispatch s 0x67 = w
  by_cases hi : (s.ignore || !s.takes 0x67) = true
  · rw [csiDispatch_skipped v hi] at hw; subst hw; rfl
  · unfold Vt.csiDispatch at hw; rw [ite_eq_right hi] at hw
    change
      (match s.arg 0 0 with
        | 0 => { v with tabs := v.tabs.setIfInBounds v.cursor.x false }
        | 3 => { v with tabs := Array.replicate v.cols false }
        | _ => v) =
        w at hw
    subst hw
    split <;> rfl

theorem frame_csiDispatch_stbm (v : Vt) (s : CsiState) (hp : (s.priv == 0x3F) = false) :
    v.csiDispatch s 0x72 =
      { v with
        top := (v.csiDispatch s 0x72).top, bot := (v.csiDispatch s 0x72).bot,
        cursor := (v.csiDispatch s 0x72).cursor } := by
  generalize hw : v.csiDispatch s 0x72 = w
  by_cases hi : (s.ignore || !s.takes 0x72) = true
  · rw [csiDispatch_skipped v hi] at hw; subst hw; rfl
  · unfold Vt.csiDispatch at hw; rw [ite_eq_right hi] at hw
    change
      (if s.priv == 0x3F then s.params.toList.foldl (fun w p => w.restoreMode p.1) v
        else
          if
              s.arg 0 1 - 1 < min (s.arg 1 v.rows) v.rows - 1 &&
                min (s.arg 1 v.rows) v.rows - 1 < v.rows then
            Vt.moveTo
              { v with
                top := s.arg 0 1 - 1, bot := min (s.arg 1 v.rows) v.rows - 1 }
              0 0
          else v) =
        w at hw
    rw [ite_eq_right (by simp [hp])] at hw
    subst hw
    split <;> rfl

theorem frame_restoreMode (v : Vt) (n : Nat) :
    v.restoreMode n =
      { v with
        modes := (v.restoreMode n).modes, cursor := (v.restoreMode n).cursor } := by
  unfold Vt.restoreMode Vt.setMode
  split <;> (try split) <;> rfl

theorem frame_csiDispatch_restore (v : Vt) (s : CsiState) (hp : (s.priv == 0x3F) = true) :
    v.csiDispatch s 0x72 =
      { v with
        modes := (v.csiDispatch s 0x72).modes, cursor := (v.csiDispatch s 0x72).cursor } := by
  generalize hw : v.csiDispatch s 0x72 = w
  by_cases hi : (s.ignore || !s.takes 0x72) = true
  · rw [csiDispatch_skipped v hi] at hw; subst hw; rfl
  · unfold Vt.csiDispatch at hw; rw [ite_eq_right hi] at hw
    change
      (if s.priv == 0x3F then s.params.toList.foldl (fun w p => w.restoreMode p.1) v
        else
          if
              s.arg 0 1 - 1 < min (s.arg 1 v.rows) v.rows - 1 &&
                min (s.arg 1 v.rows) v.rows - 1 < v.rows then
            Vt.moveTo
              { v with
                top := s.arg 0 1 - 1, bot := min (s.arg 1 v.rows) v.rows - 1 }
              0 0
          else v) =
        w at hw
    rw [ite_eq_left hp] at hw
    subst hw
    generalize s.params.toList = l
    induction l generalizing v with
    | nil => rfl
    | cons p ps ih => rw [List.foldl_cons, ih (v.restoreMode p.1), frame_restoreMode v p.1]

structure OffScreen where
  cols : Nat
  rows : Nat
  pen : Pen
  modes : Modes
  top : Nat
  bot : Nat
  tabs : Array Bool
  saved : Saved
  title : String
  g0 : Bool
  g1 : Bool
  so : Bool
  alt : Option (Array Row × Saved)
  pstate : PState
  u8need : Nat
  u8acc : Nat
  bell : Bool
  kept : Array Row
  keptSaved : Saved

def offScreen (v : Vt) : OffScreen :=
  { cols := v.cols, rows := v.rows, pen := v.pen, modes := v.modes, top := v.top, bot := v.bot,
    tabs := v.tabs, saved := v.saved, title := v.title, g0 := v.g0Line, g1 := v.g1Line,
    so := v.shiftOut, alt := v.altGrid, pstate := v.pstate, u8need := v.u8need, u8acc := v.u8acc,
    bell := v.bell, kept := v.altKept, keptSaved := v.altSaved }

theorem off_set_last (v : Vt) (l : Option Char) : offScreen { v with last := l } = offScreen v :=
  rfl

theorem off_printWrap (v : Vt) : offScreen v.printWrap = offScreen v := by
  rw [frame_printWrap]; rfl

theorem off_printWideWrap (v : Vt) (w : Nat) : offScreen (v.printWideWrap w) = offScreen v := by
  rw [frame_printWideWrap]; rfl

theorem off_printShift (v : Vt) (w : Nat) : offScreen (v.printShift w) = offScreen v := by
  rw [frame_printShift]; rfl

theorem off_printEnds (v : Vt) (w : Nat) : offScreen (v.printEnds w) = offScreen v := by
  rw [frame_printEnds]; rfl

theorem off_printPut (v : Vt) (ch : Char) (w : Nat) :
    offScreen (v.printPut ch w) = offScreen v := by
  rw [frame_printPut]; rfl

theorem off_printAdvance (v : Vt) (w : Nat) : offScreen (v.printAdvance w) = offScreen v := by
  rw [frame_printAdvance]; rfl

theorem off_printMark (v : Vt) (ch : Char) : offScreen (v.printMark ch) = offScreen v := by
  rw [frame_printMark]; rfl

theorem off_layWide (v : Vt) (g : Cell) : offScreen (v.layWide g) = offScreen v := by
  unfold Vt.layWide
  dsimp only
  split <;> rfl

theorem off_wrapEarly (v : Vt) (p : Pen) : offScreen (v.wrapEarly p) = offScreen v := by
  unfold Vt.wrapEarly
  rw [frame_wrapEnding]
  rfl

theorem off_printWiden (v : Vt) (c : Char) : offScreen (v.printWiden c) = offScreen v := by
  unfold Vt.printWiden
  dsimp only
  split
  · exact off_layWide _ _
  · split
    · exact (off_layWide _ _).trans (off_wrapEarly _ _)
    · rfl

theorem crlf_cursor (u : Vt) :
    u.carriageReturn.lineFeed.cursor.x = 0 ∧ u.carriageReturn.lineFeed.cursor.pending = false := by
  unfold Vt.carriageReturn Vt.lineFeed Vt.clearPending Vt.scrollUp Vt.scrollUpIn
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem wrapEnding_cursor (u : Vt) (e : End) :
    (u.wrapEnding e).cursor.x = 0 ∧ (u.wrapEnding e).cursor.pending = false := by
  unfold Vt.wrapEnding
  split
  · split
    · exact crlf_cursor u
    · exact ⟨rfl, rfl⟩
  · split
    · exact crlf_cursor u
    · exact crlf_cursor u

theorem wrapEarly_cursor (u : Vt) (p : Pen) :
    (u.wrapEarly p).cursor.x = 0 ∧ (u.wrapEarly p).cursor.pending = false := wrapEnding_cursor _ _

theorem off_unpadAbove (v : Vt) (y : Nat) (on : Bool) :
    offScreen (v.unpadAbove y on) = offScreen v := rfl

theorem off_print (v : Vt) (ch : Char) : offScreen (v.print ch) = offScreen v := by
  have hm :
    offScreen
        (if v.widens (v.printChar ch) = true then v.printWiden (v.printChar ch)
        else v.printMark (v.printChar ch)) =
      offScreen v := by
    split
    · exact off_printWiden _ _
    · exact off_printMark _ _
  unfold Vt.print
  dsimp only
  split
  · split
    · exact (off_set_last _ _).trans hm
    · exact hm
  · exact
      ((off_set_last _ _).trans (off_unpadAbove _ _ _)).trans
        (((((off_printAdvance _ _).trans (off_printPut _ _ _)).trans (off_printShift _ _)).trans
              (off_printWideWrap _ _)).trans
          (off_printWrap _))

theorem pen_print (v : Vt) (ch : Char) : (v.print ch).pen = v.pen :=
  congrArg OffScreen.pen (off_print v ch)

theorem modes_print (v : Vt) (ch : Char) : (v.print ch).modes = v.modes :=
  congrArg OffScreen.modes (off_print v ch)

theorem ins_print (v : Vt) (ch : Char) : (v.print ch).modes.insert = v.modes.insert :=
  congrArg Modes.insert (modes_print v ch)

theorem wrap_print (v : Vt) (ch : Char) : (v.print ch).modes.wrap = v.modes.wrap :=
  congrArg Modes.wrap (modes_print v ch)

theorem cols_print (v : Vt) (ch : Char) : (v.print ch).cols = v.cols :=
  congrArg OffScreen.cols (off_print v ch)

theorem g0_print (v : Vt) (ch : Char) : (v.print ch).g0Line = v.g0Line :=
  congrArg OffScreen.g0 (off_print v ch)

theorem g1_print (v : Vt) (ch : Char) : (v.print ch).g1Line = v.g1Line :=
  congrArg OffScreen.g1 (off_print v ch)

theorem ps_clearPending (v : Vt) : v.clearPending.pstate = v.pstate := by rfl

theorem ps_carriageReturn (v : Vt) : v.carriageReturn.pstate = v.pstate := by rfl

theorem ps_setCol (v : Vt) (x : Nat) : (v.setCol x).pstate = v.pstate := by rfl

theorem ps_lineFeed (v : Vt) : v.lineFeed.pstate = v.pstate := by rw [frame_lineFeed]

theorem ps_backspace (v : Vt) : v.backspace.pstate = v.pstate := by rfl

theorem ps_tab (v : Vt) : v.tab.pstate = v.pstate := by rfl

theorem ps_print (v : Vt) (c : Char) : (v.print c).pstate = v.pstate :=
  congrArg OffScreen.pstate (off_print v c)

theorem ps_acceptChar (v : Vt) (n : Nat) : (v.acceptChar n).pstate = v.pstate := by
  unfold Vt.acceptChar; split
  · rfl
  · split <;> exact ps_print _ _

theorem ua_print (v : Vt) (c : Char) : (v.print c).u8acc = v.u8acc :=
  congrArg OffScreen.u8acc (off_print v c)

theorem ua_acceptChar (v : Vt) (n : Nat) : (v.acceptChar n).u8acc = v.u8acc := by
  unfold Vt.acceptChar; split
  · rfl
  · split <;> exact ua_print _ _

theorem ps_ctl (v : Vt) (b : UInt8) : (v.ctl b).pstate = v.pstate := by
  unfold Vt.ctl
  repeat' split
  all_goals
    with_reducible
      first
      | exact ps_backspace v
      | exact ps_tab v
      | exact ps_lineFeed v
      | exact ps_carriageReturn v
      | exact ps_print v _
      | rfl

theorem ps_abortUtf8 (v : Vt) (b : UInt8) : (v.abortUtf8 b).pstate = v.pstate := by
  unfold Vt.abortUtf8; split
  · exact ps_print _ _
  · rfl

theorem resume_of_ps {v : Vt} (b : UInt8) (h : ∀ p, v.pstate ≠ .c1 p) : v.resume b = v := by
  unfold Vt.resume
  split
  · rename_i inner heq
    exact absurd heq (h inner)
  · rfl

theorem step_of_ground {v : Vt} (b : UInt8) (hg : v.pstate = .ground) :
    v.step b = Vt.settle ((v.abortUtf8 b).prints b) ((v.abortUtf8 b).stepGround b) := by
  unfold Vt.step; dsimp only;
  rw [resume_of_ps b
      (by
        rw [hg]; nofun),
    ps_abortUtf8, hg]

theorem step_of_esc {v : Vt} (b : UInt8) (hg : v.pstate = .esc) :
    v.step b = Vt.settle ((v.abortUtf8 b).prints b) ((v.abortUtf8 b).stepEsc b) := by
  unfold Vt.step; dsimp only;
  rw [resume_of_ps b
      (by
        rw [hg]; nofun),
    ps_abortUtf8, hg]

theorem step_of_escInter {v : Vt} {i : UInt8} (b : UInt8) (hg : v.pstate = .escInter i) :
    v.step b = Vt.settle ((v.abortUtf8 b).prints b) ((v.abortUtf8 b).stepEscInter i b) := by
  unfold Vt.step; dsimp only;
  rw [resume_of_ps b
      (by
        rw [hg]; nofun),
    ps_abortUtf8, hg]

theorem step_of_csi {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s) :
    v.step b = Vt.settle ((v.abortUtf8 b).prints b) ((v.abortUtf8 b).stepCsi s b) := by
  unfold Vt.step; dsimp only;
  rw [resume_of_ps b
      (by
        rw [hg]; nofun),
    ps_abortUtf8, hg]

theorem step_of_osc {v : Vt} {acc : Array UInt8} {e : Bool} (b : UInt8)
    (hg : v.pstate = .osc acc e) :
    v.step b = Vt.settle ((v.abortUtf8 b).prints b) ((v.abortUtf8 b).stepOsc acc e b) := by
  unfold Vt.step; dsimp only;
  rw [resume_of_ps b
      (by
        rw [hg]; nofun),
    ps_abortUtf8, hg]

theorem step_of_str {v : Vt} {sos e : Bool} (b : UInt8) (hg : v.pstate = .str sos e) :
    v.step b = Vt.settle ((v.abortUtf8 b).prints b) ((v.abortUtf8 b).stepStr sos e b) := by
  unfold Vt.step; dsimp only;
  rw [resume_of_ps b
      (by
        rw [hg]; nofun),
    ps_abortUtf8, hg]

theorem settle_true (w : Vt) : Vt.settle true w = w := by simp [Vt.settle]

theorem settle_of_ps {w : Vt} (p : Bool) (h : w.pstate ≠ .ground) : Vt.settle p w = w := by
  simp [Vt.settle, h]

theorem settle_of_u8 {w : Vt} (p : Bool) (h : w.u8need ≠ 0) : Vt.settle p w = w := by
  simp [Vt.settle, h]

theorem settle_of_none {w : Vt} (p : Bool) (h : w.last = none) : Vt.settle p w = w := by
  unfold Vt.settle
  rw [h, ite_self, ← h]

theorem settle_false {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    Vt.settle false w = { w with last := none } := by simp [Vt.settle, hg, hu]

theorem ps_stepGround (v : Vt) (b : UInt8) (hb : b ≠ 0x1B) :
    (v.stepGround b).pstate = v.pstate := by
  have hesc : (b == 0x1B) = false := beq_eq_false_iff_ne.mpr hb
  unfold Vt.stepGround
  simp only [hesc, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals try simp only [ps_ctl, ps_acceptChar, ps_print]

def TabsOk (v : Vt) : Prop := v.tabs.size = v.cols

theorem nextTabStop_spec (tabs : Array Bool) (cols i : Nat) :
    min i (cols - 1) ≤ nextTabStop tabs cols i ∧
      nextTabStop tabs cols i ≤ cols - 1 ∧
      (nextTabStop tabs cols i = cols - 1 ∨ tabs.getD (nextTabStop tabs cols i) false = true) ∧
      ∀ j, i ≤ j → j < nextTabStop tabs cols i → tabs.getD j false = false := by
  fun_induction nextTabStop tabs cols i with
  | case1 i _ hstop =>
    exact ⟨Nat.min_le_left _ _, by omega, Or.inr hstop, fun j hj hj' => absurd hj' (by omega)⟩
  | case2 i _ hstop ih =>
    obtain ⟨hge, hle, hend, hgap⟩ := ih
    refine ⟨by omega, hle, hend, fun j hj hj' => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · simpa using hstop
    · exact hgap j (by omega) hj'
  | case3 i _ => exact ⟨Nat.min_le_right _ _, Nat.le_refl _, Or.inl rfl, fun j hj hj' => by omega⟩

theorem prevTabStop_spec (tabs : Array Bool) (x : Nat) :
    prevTabStop tabs x ≤ x - 1 ∧
      (prevTabStop tabs x = 0 ∨ tabs.getD (prevTabStop tabs x) false = true) ∧
      ∀ j, prevTabStop tabs x < j → j < x → tabs.getD j false = false := by
  induction x with
  | zero => exact ⟨Nat.zero_le _, Or.inl rfl, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ x ih =>
    unfold prevTabStop
    split
    · rename_i hstop
      exact ⟨by omega, Or.inr hstop, fun j hj hj' => absurd hj' (by omega)⟩
    · rename_i hstop
      obtain ⟨hle, hend, hgap⟩ := ih
      refine ⟨by omega, hend, fun j hj hj' => ?_⟩
      rcases Nat.lt_or_ge j x with hlt | hge
      · exact hgap j hj hlt
      · rw [show j = x from by omega]; simpa using hstop

end Terminal.Vt
