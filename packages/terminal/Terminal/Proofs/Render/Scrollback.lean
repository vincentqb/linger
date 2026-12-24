module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Tabs
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Rows

/-! # The scrollback stage

What `Render.scrollbackAnsi` sends is built from three pieces, and this file
proves the two that are about *rows* rather than about the receiver's state: the
fit (`cellFit`/`fitRow` produce rows a repaint can reproduce, with **no**
hypothesis, which is what keeps the ring out of the screen theorems' statements)
and the budget (`sbTake`/`sbLines` never count past `sbReplayBytes`, and what they
keep is a contiguous newest run). It then shows that the rest of `restore` leaves the ring
the stage built alone (`restore_sb_of_paint`), from which `Terminal.Proofs.Render.Shows`
assembles the history claim for any receiver (`restore_sb_any`, `restore_sb_reachable`), which
`replay_history` rests on.

The receiver-state piece — `scrollback_entry`, that feeding the stage preserves
every conjunct the screen paint needs — is in `packages/terminal/Terminal/Proofs/Render/Grid.lean` beside
`paint_entry`, because it re-establishes exactly `paint_entry`'s outputs.

`sbTake_budget`/`sbLines_budget` bound the *counted* cost `sbRowCost`.
`scrollbackAnsi_le_cost` connects that cost to the complete emitted stage:
`(scrollbackAnsi v).length ≤ Σ sbRowCost (sbLines v) + 2 * (v.rows - 1) + 21`.
It accounts for the incoming pen, the SGR 0 a line may end in, the CR LF that ends each line,
the screen flush and the control sequences. `scrollbackAnsi_le` then substitutes the budget.
The bound is *sharp*: the fixture whose rows each start in the default pen and end in a
truecolour foreground attains it with zero slack.
This bounds the history stage; the visible screen paints remain unbudgeted. -/

namespace Terminal.Render

open Terminal.Vt

/-! ## The cost of a row, from any incoming pen

`sbRowCost` counts a row's paint seeded with the **default** pen, but the stage
paints each row seeded with whatever pen the row above left in effect. The gap is
at most one `SGR`, and exactly four bytes: `rowSlot`'s width-0 branch returns the
pen accumulator untouched, so the two folds diverge only at the first non-shadow
cell and agree from that cell on. -/

/-- `rowSlot`'s non-shadow branch, from any accumulator. The shadow branch is
`rowSlot_eq_shadow`; `rowSlot_eq_glyph` in `packages/terminal/Terminal/Proofs/Render/Row.lean`
is this branch from an empty one. -/
theorem rowSlot_eq_nonzero (B : Bytes) (p : Pen) (c : Cell) (hw : ¬c.width = 0) :
    rowSlot (B, p) c = ((if c.pen == p then B else B ++ penSgr c.pen) ++ cellText c, c.pen) := by
  unfold rowSlot
  dsimp only
  rw [ite_eq_right (by simp [hw] : ¬(c.width == 0))]

/-- **The seed lemma.** Painting a row from pen `p` instead of pen `q` costs at
most one `penSgr q` more, however long the row is: the excess is one optional
`SGR` at the first non-shadow cell and never accumulates. The disjunction is the
induction's invariant — either the two folds have converged (same pen, bounded
byte excess) or they have not yet diverged (`p2` is still the seed `q`, equal
lengths). -/
theorem foldl_rowSlot_seed (q : Pen) :
    ∀ (cs : List Cell) (B1 B2 : Bytes) (p1 p2 : Pen),
      ((p1 = p2 ∧ B1.length ≤ B2.length + (penSgr q).length) ∨ (p2 = q ∧ B1.length = B2.length)) →
        (cs.foldl rowSlot (B1, p1)).1.length ≤
          (cs.foldl rowSlot (B2, p2)).1.length + (penSgr q).length
  | [], B1, B2, p1, p2, h => by
    simp only [List.foldl_nil]
    rcases h with ⟨_, hle⟩ | ⟨_, he⟩
    · exact hle
    · omega
  | c :: cs, B1, B2, p1, p2, h => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hw : c.width = 0
    · rw [rowSlot_eq_shadow c B1 p1 hw, rowSlot_eq_shadow c B2 p2 hw]
      exact foldl_rowSlot_seed q cs B1 B2 p1 p2 h
    · rw [rowSlot_eq_nonzero B1 p1 c hw, rowSlot_eq_nonzero B2 p2 c hw]
      refine foldl_rowSlot_seed q cs _ _ _ _ (Or.inl ⟨rfl, ?_⟩)
      have key :
        (if c.pen == p1 then B1 else B1 ++ penSgr c.pen).length ≤
          (if c.pen == p2 then B2 else B2 ++ penSgr c.pen).length + (penSgr q).length := by
        rcases h with ⟨hp, hle⟩ | ⟨hp, he⟩
        · rw [hp]
          by_cases hq : c.pen == p2
          · rw [ite_eq_left hq, ite_eq_left hq]; omega
          · rw [ite_eq_right hq, ite_eq_right hq]; simp only [List.length_append]; omega
        · by_cases hq : c.pen == p2
          · rw [ite_eq_left hq]
            have hcq : penSgr c.pen = penSgr q := by rw [show c.pen = p2 from by simpa using hq, hp]
            by_cases hq1 : c.pen == p1
            · rw [ite_eq_left hq1]; omega
            · rw [ite_eq_right hq1]; simp only [List.length_append, hcq]; omega
          · rw [ite_eq_right hq]
            by_cases hq1 : c.pen == p1
            · rw [ite_eq_left hq1]; simp only [List.length_append]; omega
            · rw [ite_eq_right hq1]; simp only [List.length_append]; omega
      simp only [List.length_append]
      omega

/-- The array-level form of the seed lemma. -/
theorem rowAnsi_len_seed (row : Row) (p q : Pen) :
    (rowAnsi row p).1.length ≤ (rowAnsi row q).1.length + (penSgr q).length := by
  unfold rowAnsi
  rw [foldl_rowSlot_range row ([], p), foldl_rowSlot_range row ([], q)]
  exact foldl_rowSlot_seed q _ [] [] p q (Or.inr ⟨rfl, rfl⟩)

/-- A row's paint leaves in effect the same pen from any two seeds, unless no cell of the row
paints. -/
theorem foldl_rowSlot_pen :
    ∀ (cs : List Cell) (B1 B2 : Bytes) (p1 p2 : Pen),
      (cs.foldl rowSlot (B1, p1)).2 = (cs.foldl rowSlot (B2, p2)).2 ∨ ∀ c ∈ cs, c.width = 0
  | [], _, _, _, _ => Or.inr fun _ h => absurd h List.not_mem_nil
  | c :: cs, B1, B2, p1, p2 => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hw : c.width = 0
    · rw [rowSlot_eq_shadow c B1 p1 hw, rowSlot_eq_shadow c B2 p2 hw]
      rcases foldl_rowSlot_pen cs B1 B2 p1 p2 with h | h
      · exact Or.inl h
      · refine Or.inr fun d hd => ?_
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hw
        · exact h d hd
    · rw [rowSlot_eq_nonzero B1 p1 c hw, rowSlot_eq_nonzero B2 p2 c hw]
      exact Or.inl ((rowSlot_fold_split cs _ c.pen).2.trans (rowSlot_fold_split cs _ c.pen).2.symm)

/-- The array-level form of `foldl_rowSlot_pen`. -/
theorem rowAnsi_pen_seed (row : Row) (p q : Pen) :
    (rowAnsi row p).2 = (rowAnsi row q).2 ∨ ∀ c ∈ row.toList, c.width = 0 := by
  unfold rowAnsi
  simp only [← Array.foldl_toList]
  exact foldl_rowSlot_pen row.toList [] [] p q

/-- A row that holds no cell back writes nothing after its paint. -/
theorem heldAnsi_of_none {row : Row} (h : ∀ x, x < row.size → heldBack row x = false) (p : Pen) :
    heldAnsi row p = ([], p) := by
  unfold heldAnsi
  rw [show (List.range row.size).reverse.filter (heldBack row) = [] from by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_reverse, List.mem_range] at hx
      simp [h x hx]]
  rfl

/-- A row holds no cell back when no cell of it with its held cells blank paints. -/
theorem heldBack_of_blank {row : Row} (h : ∀ c ∈ (withHeld row).toList, c.width = 0) :
    ∀ x, x < row.size → heldBack row x = false := by
  intro x hx
  cases hb : heldBack row x
  · rfl
  · have hx' : x < (withHeld row).size := by
      rw [size_withHeld]; exact hx
    have hat := at_withHeld_of_true hx (by rw [hb, Bool.true_or])
    have hmem := h _ (Array.getElem_mem_toList hx')
    rw [← getD_lt' (withHeld row) x default hx',
      show (withHeld row).getD x default = (withHeld row).at x from rfl, hat] at hmem
    exact absurd hmem Nat.one_ne_zero

/-- **The seed lemma, for a painted row**: from pen `p` instead of pen `q` the paint, its held
cells included, costs at most one `penSgr q` more. The held cells are written from the pen the row
leaves, the same from both seeds unless no cell paints, and then none is held. -/
theorem rowPaint_len_seed (row : Row) (p q : Pen) :
    (rowPaint row p).1.length ≤ (rowPaint row q).1.length + (penSgr q).length := by
  have hs := rowAnsi_len_seed (withHeld row) p q
  rw [rowPaint_fst, rowPaint_fst, List.length_append, List.length_append]
  rcases rowAnsi_pen_seed (withHeld row) p q with he | hz
  · rw [he]; omega
  · have hn := heldBack_of_blank hz
    rw [heldAnsi_of_none hn, heldAnsi_of_none hn]
    simp only [List.length_nil]
    omega

/-- A single decimal digit. `digits` is well-founded recursion, so `decide` and `rfl` get
stuck on it and unfolding it inside `simp` loops; this is the rewrite to use instead. -/
theorem digits_of_lt {n : Nat} (h : n < 10) : digits n = [UInt8.ofNat (0x30 + n)] := by
  rw [digits, ite_eq_left h]

/-- `penSgr {}` is four bytes — the `+ 4` inside `sbRowCost`. -/
theorem penSgr_default_len : (penSgr ({} : Pen)).length = 4 := by
  simp [penSgr, sgrColorSeq, colorCodes, penAttrCodes, sgrOf, joinSemi, csiB, digits_of_lt]

/-- A row that does not end hard is written whole. -/
theorem written_of_ne (row : Row) {e : End} (h : e ≠ .hard) : written row e = row := by
  unfold written
  rw [ite_eq_right h]

/-- The cost of a row that ends soft pays for its paint from any incoming pen and a CR LF. -/
theorem rowPaint_len_add_crlf_le_cost (row : Row) (p : Pen) :
    (rowPaint row p).1.length + 2 ≤ sbRowCost row .soft := by
  have h := rowPaint_len_seed row p ({} : Pen)
  rw [penSgr_default_len] at h
  unfold sbRowCost
  rw [written_of_ne row (e := .soft) (by decide)]
  omega

/-- Two paints of the same cells leave the same pen, or each leaves the pen it started from. -/
theorem foldl_rowSlot_pen_or_seed :
    ∀ (cs : List Cell) (B1 B2 : Bytes) (p1 p2 : Pen),
      (cs.foldl rowSlot (B1, p1)).2 = (cs.foldl rowSlot (B2, p2)).2 ∨
        ((cs.foldl rowSlot (B1, p1)).2 = p1 ∧ (cs.foldl rowSlot (B2, p2)).2 = p2)
  | [], _, _, _, _ => Or.inr ⟨rfl, rfl⟩
  | c :: cs, B1, B2, p1, p2 => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hw : c.width = 0
    · rw [rowSlot_eq_shadow c B1 p1 hw, rowSlot_eq_shadow c B2 p2 hw]
      exact foldl_rowSlot_pen_or_seed cs B1 B2 p1 p2
    · rw [rowSlot_eq_nonzero B1 p1 c hw, rowSlot_eq_nonzero B2 p2 c hw]
      rcases
        foldl_rowSlot_pen_or_seed cs
          ((if c.pen == p1 then B1 else B1 ++ penSgr c.pen) ++ cellText c)
          ((if c.pen == p2 then B2 else B2 ++ penSgr c.pen) ++ cellText c) c.pen c.pen with
        h | h
      · exact Or.inl h
      · exact Or.inl (h.1.trans h.2.symm)

/-- Two paints of a row leave the same pen, or each leaves the pen it started from. -/
theorem rowAnsi_pen (row : Row) (p q : Pen) :
    (rowAnsi row p).2 = (rowAnsi row q).2 ∨ ((rowAnsi row p).2 = p ∧ (rowAnsi row q).2 = q) := by
  unfold rowAnsi
  rw [foldl_rowSlot_range row ([], p), foldl_rowSlot_range row ([], q)]
  exact foldl_rowSlot_pen_or_seed _ [] [] p q

/-- Two folds of `heldStep` leave the same pen, or each leaves the pen it started from. -/
theorem foldl_heldStep_pen (g : Row) :
    ∀ (L : List Nat) (B1 B2 : Bytes) (p1 p2 : Pen),
      (L.foldl (heldStep g) (B1, p1)).2 = (L.foldl (heldStep g) (B2, p2)).2 ∨
        ((L.foldl (heldStep g) (B1, p1)).2 = p1 ∧ (L.foldl (heldStep g) (B2, p2)).2 = p2)
  | [], _, _, _, _ => Or.inr ⟨rfl, rfl⟩
  | x :: L, B1, B2, p1, p2 => by
    rw [List.foldl_cons, List.foldl_cons]
    rcases
      foldl_heldStep_pen g L (heldStep g (B1, p1) x).1 (heldStep g (B2, p2) x).1 (g.at x).pen
        (g.at x).pen with
      h | h
    · exact Or.inl h
    · exact Or.inl (h.1.trans h.2.symm)

/-- Two paints of a row's held cells leave the same pen, or each leaves the pen it started
from. -/
theorem heldAnsi_pen (row : Row) (p q : Pen) :
    (heldAnsi row p).2 = (heldAnsi row q).2 ∨
      ((heldAnsi row p).2 = p ∧ (heldAnsi row q).2 = q) := by
  rw [heldAnsi_eq, heldAnsi_eq]
  exact foldl_heldStep_pen row _ [] [] p q

/-- Two paints of a row, its held cells included, leave the same pen, or each leaves the pen it
started from. -/
theorem rowPaint_pen (row : Row) (p q : Pen) :
    (rowPaint row p).2 = (rowPaint row q).2 ∨
      ((rowPaint row p).2 = p ∧ (rowPaint row q).2 = q) := by
  rw [rowPaint_snd, rowPaint_snd]
  rcases rowAnsi_pen (withHeld row) p q with h | ⟨h1, h2⟩
  · rw [h]
    exact Or.inl rfl
  · rw [h1, h2]
    exact heldAnsi_pen row p q

/-- The length of the SGR 0 a history line may end in. -/
theorem sgr0_len (c : Prop) [Decidable c] :
    (if c then ([] : Bytes) else [0x1B, 0x5B, 0x30, 0x6D]).length = if c then 0 else 4 := by
  split <;> rfl

/-- A history line painted from a pen with the default background, with the SGR 0 it may end
in and its CR LF, costs no more than its row. -/
theorem line_len_le_cost (row : Row) (e : End) (p : Pen) (hp : p.bg = .default) :
    (rowPaint (written row e) p).1.length +
        (if (rowPaint (written row e) p).2.bg = .default then 0 else 4) +
        2 ≤
      sbRowCost row e := by
  have hs := rowPaint_len_seed (written row e) p ({} : Pen)
  rw [penSgr_default_len] at hs
  have hc :
    sbRowCost row e =
      (rowPaint (written row e) {}).1.length + 6 +
        (if (rowPaint (written row e) {}).2.bg = .default then 0 else 4) :=
    rfl
  rw [hc]
  rcases rowPaint_pen (written row e) p {} with h | ⟨h1, -⟩
  · rw [h]; omega
  · rw [h1, ite_eq_left hp]; omega

/-- The history lines written from a pen with the default background cost no more than their
rows. -/
theorem historyLines_len_le :
    ∀ (ls : List (Row × End)) (p : Pen),
      p.bg = .default →
        (historyLines rowPaint ls p).length ≤ (ls.map fun l => sbRowCost l.1 l.2).sum
  | [], _, _ => by simp [historyLines]
  | (r, e) :: ls, p, hp => by
    have hl := line_len_le_cost r e p hp
    have hn :
      (if (rowPaint (written r e) p).2.bg = .default then (rowPaint (written r e) p).2 else {}).bg =
        .default := by
      split
      · assumption
      · rfl
    have ht := historyLines_len_le ls _ hn
    simp only [historyLines, List.length_append, sgr0_len, List.map_cons, List.sum_cons,
      List.length_cons, List.length_nil]
    omega

/-- The history lines written from the default pen leave four bytes of their rows' cost
unused: the first line's paint starts in the pen the cost counts from. -/
theorem historyLines_len_le_default (r : Row) (e : End) (ls : List (Row × End)) :
    (historyLines rowPaint ((r, e) :: ls) {}).length + 4 ≤
      (((r, e) :: ls).map fun l => sbRowCost l.1 l.2).sum := by
  have hc :
    sbRowCost r e =
      (rowPaint (written r e) {}).1.length + 6 +
        (if (rowPaint (written r e) {}).2.bg = .default then 0 else 4) :=
    rfl
  have hn :
    (if (rowPaint (written r e) {}).2.bg = .default then (rowPaint (written r e) {}).2 else {}).bg =
      .default := by
    split
    · assumption
    · rfl
  have ht := historyLines_len_le ls _ hn
  simp only [historyLines, List.length_append, sgr0_len, List.map_cons, List.sum_cons,
    List.length_cons, List.length_nil]
  omega

/-! ## The fit — reproducible rows with no hypothesis

Because `rowOk_fitRow` is
unconditional, no theorem about the *screen* ever needs a hypothesis about
`v.sb`. A bare `Vt.resizeRow` here would have carried
`∀ x, CellOk (row.at x)` — a hypothesis the ring is exactly the place that cannot
supply it (`Vt.resize` leaves the ring's rows at the widths they had, and the repaint is
stated of every `Vt`, whose ring is arbitrary). -/

/-- **The anti-vacuity receipt.** On the rows a live session actually stores the
fit changes nothing, so comparing a receiver's replayed ring against `sbRows v`
is not a weakened target dressed up as a claim — it is the session's own history.
(`Vt.scrollUpIn` pushes `v.getRow 0`, and `rowOk_getRow` holds of every
`Renderable` state; a *decoded checkpoint's* ring is the case where the fit has
work to do.) -/
theorem fitRow_id_of_rowOk {cols : Nat} {row : Row} (h : RowOk cols row) :
    fitRow row cols = row := by
  have hcells : (Array.range cols).map (fun i => cellFit (row.at i)) = row := by
    refine Array.ext (by simp [h.size]) (fun i hi1 hi2 => ?_)
    have hlt : i < (Array.range cols).size := by simpa using (by simpa using hi1 : i < cols)
    rw [Array.getElem_map _ hi1, Array.getElem_range hlt]
    show cellFit (row.at i) = row[i]
    rw [cellFit_id (h.cells i)]
    show row.getD i default = row[i]
    rw [Array.getD, dite_eq_left hi2]
    rfl
  unfold fitRow
  rw [hcells]
  exact mend_of_pairOk h.pairs

/-! ## The budget

`sbTake` stops at the first row that does not fit rather than skipping it, which
is what makes the two claims below both true: the kept rows never exceed the
budget, and they are the **newest** contiguous run. -/

/-- The counted cost of what a budget admits never exceeds that budget. -/
theorem sbTake_budget (cols : Nat) :
    ∀ (budget : Nat) (l : List (Row × End)),
      ((sbTake cols budget l).map fun l => sbRowCost l.1 l.2).sum ≤ budget
  | _, [] => by simp [sbTake]
  | budget, (r, e) :: rs => by
    rw [sbTake]
    dsimp only
    split
    · rename_i hfits
      have hrec := sbTake_budget cols (budget - sbRowCost (fitRow r cols) e) rs
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp

/-- **The kept lines are a prefix of the walk**, i.e. a contiguous run of the
newest history rows, each fitted and with how it ends — never a subsequence with holes. This is
what licenses "the oldest lines are dropped first" in the docs, and it is the shape the
receiver-side claim consumes. -/
theorem sbTake_prefix (cols : Nat) :
    ∀ (budget : Nat) (l : List (Row × End)),
      sbTake cols budget l =
        (l.take (sbTake cols budget l).length).map (fun l => (fitRow l.1 cols, l.2))
  | _, [] => by simp [sbTake]
  | budget, (r, e) :: rs => by
    rw [sbTake]
    dsimp only
    split
    · have hrec := sbTake_prefix cols (budget - sbRowCost (fitRow r cols) e) rs
      simp only [List.length_cons, List.take_succ_cons, List.map_cons]
      exact congrArg _ hrec
    · simp

/-- What a reattaching client is sent stays inside `sbReplayBytes` of counted
cost, for **every** `Vt` — including one whose ring was decoded from a
checkpoint. The double reverse is invisible to a sum, which is exactly why it
needs the order fixtures rather than this theorem. -/
theorem sbLines_budget (v : Vt) :
    ((sbLines v).map fun l => sbRowCost l.1 l.2).sum ≤ sbReplayBytes := by
  unfold sbLines
  rw [List.map_reverse, List.sum_reverse]
  exact sbTake_budget v.cols sbReplayBytes _

/-- The whole history stage fits the counted lines plus the flush of `v.rows - 1` CR LFs
and twenty-one control bytes. No well-formedness hypothesis on the source or its
history is needed. -/
theorem scrollbackAnsi_le_cost (v : Vt) :
    (scrollbackAnsi v).length ≤
      ((sbLines v).map fun l => sbRowCost l.1 l.2).sum + 2 * (v.rows - 1) + 21 := by
  unfold scrollbackAnsi
  split
  · simp only [List.length_append, csiNum, csiPriv, csiB, modeSet,
      digits_of_lt (n := 4) (by decide), digits_of_lt (n := 6) (by decide),
      digits_of_lt (n := 7) (by decide), Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil]
    omega
  · rename_i hne
    have hf : (List.replicate (v.rows - 1) crlfB).flatten.length = 2 * (v.rows - 1) := by
      simp [crlfB, Nat.mul_comm]
    cases hl : sbLines v with
    | nil => exact (hne (by simp [sbRows, hl])).elim
    | cons l ls =>
      obtain ⟨r, e⟩ := l
      have hh := historyLines_len_le_default r e ls
      simp only [List.length_append, hf, csiNum, csiPriv, csiB, modeSet,
        digits_of_lt (n := 0) (by decide), digits_of_lt (n := 3) (by decide),
        digits_of_lt (n := 4) (by decide), digits_of_lt (n := 6) (by decide),
        digits_of_lt (n := 7) (by decide), Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil]
      omega

/-- The complete emitted history stage is bounded independently of ring size
and cell contents. Screen paints in `screensAnsi` are a separate term. -/
theorem scrollbackAnsi_le (v : Vt) :
    (scrollbackAnsi v).length ≤ sbReplayBytes + 2 * (v.rows - 1) + 21 :=
  Nat.le_trans (scrollbackAnsi_le_cost v)
    (Nat.add_le_add_right (Nat.add_le_add_right (sbLines_budget v) _) _)

/-- The rows of the replayed history, as a list, are the lines' rows. -/
theorem sbRows_toList (v : Vt) : (sbRows v).toList = (sbLines v).map Prod.fst := by simp [sbRows]

/-- The replayed history holds as many rows as it has lines. -/
theorem sbRows_size (v : Vt) : (sbRows v).size = (sbLines v).length := by simp [sbRows]

/-- The history the budget walks, each row with how it ends, newest first, is as long as the
ring. -/
theorem history_zip_length (v : Vt) :
    (v.scrollback.reverse.zip v.historyEnds.reverse).length = v.sb.size := by
  have h1 : v.scrollback.reverse.length = v.sb.size := by
    simp [Vt.scrollback, Ring.toList, Ring.size]
    omega
  have h2 : v.historyEnds.reverse.length = v.sb.size := by
    rw [List.length_reverse]
    exact ring_endsList_length v.sb
  rw [List.length_zip, h1, h2, Nat.min_self]

/-- The replayed lines are the newest lines of the history, each fitted, oldest first. -/
theorem sbLines_take (v : Vt) :
    sbLines v =
      (((v.scrollback.reverse.zip v.historyEnds.reverse).take (sbLines v).length).map
          (fun l => (fitRow l.1 v.cols, l.2))).reverse := by
  have h := sbTake_prefix v.cols sbReplayBytes (v.scrollback.reverse.zip v.historyEnds.reverse)
  have hl :
    (sbLines v).length =
      (sbTake v.cols sbReplayBytes (v.scrollback.reverse.zip v.historyEnds.reverse)).length := by
    unfold sbLines
    rw [List.length_reverse]
  rw [hl]
  unfold sbLines
  exact congrArg List.reverse h

/-- **The budget keeps a prefix, so it can never keep more lines than the ring holds.**

`sbTake_budget`/`sbLines_budget` bound the byte *cost* and are silent about the line count — a
budget that admits every line satisfies them — so this comes from `sbTake_prefix` instead: what
is kept is a `take` of the reversed history, and a `take` is never longer than its list. -/
theorem sbLines_length_le (v : Vt) : (sbLines v).length ≤ v.sb.size := by
  have h := congrArg List.length (sbLines_take v)
  simp only [List.length_reverse, List.length_map, List.length_take, history_zip_length] at h
  omega

/-- **The replayed rows are no more than the ring holds.** This is the `v` half of the room
`push_walk`'s `hroom` needs; `Good.sbLe` is the other. The bound is attained, so there is no
`<` to be had: a 6×3 session fed seven lines holds four rows and the stage replays all four. -/
theorem sbRows_size_le (v : Vt) : (sbRows v).size ≤ v.sb.size := by
  rw [sbRows_size]
  exact sbLines_length_le v

/-- **When the budget kept every row and each is already the session's width, the replay list
IS the session's history** — not a fitted copy of it. `rowOk_mem_sbRows` says the replayed rows
are well-formed; this says they are the session's own.

Neither hypothesis is decoration. `hall` is *implied by* the conclusion — equal lists have equal
lengths — so dropping it would not weaken the claim, it would falsify it. `hrok` is false-if-
dropped too, and cheaply: a one-row ring holding a width-0 row at `v.cols = 6` satisfies `hall`,
`fitRow` pads that row to six cells, and the two lists then agree in length and differ in their
rows. On a live session `hrok` costs nothing — `Vt.scrollUpIn` pushes `v.getRow 0` and
`rowOk_getRow` holds of every `Renderable` state — which is what keeps the fitted target from
being a weakened one. -/
theorem sbRows_toList_eq (v : Vt) (hall : (sbRows v).size = v.sb.size)
    (hrok : ∀ r ∈ v.sb.toList, RowOk v.cols r) : (sbRows v).toList = v.sb.toList := by
  have hZ := history_zip_length v
  have hfull : (v.scrollback.reverse.zip v.historyEnds.reverse).length ≤ (sbLines v).length := by
    rw [sbRows_size] at hall
    omega
  have hfst :
    (v.scrollback.reverse.zip v.historyEnds.reverse).map Prod.fst = v.scrollback.reverse := by
    apply List.map_fst_zip
    have h1 : v.scrollback.reverse.length = v.sb.size := by
      simp [Vt.scrollback, Ring.toList, Ring.size]
      omega
    have h2 : v.historyEnds.reverse.length = v.sb.size := by
      rw [List.length_reverse]
      exact ring_endsList_length v.sb
    omega
  have hcomp :
    ((v.scrollback.reverse.zip v.historyEnds.reverse).map (fun l => (fitRow l.1 v.cols, l.2))).map
        Prod.fst =
      ((v.scrollback.reverse.zip v.historyEnds.reverse).map Prod.fst).map
        (fun r => fitRow r v.cols) := by
    rw [List.map_map, List.map_map]
    rfl
  have hid : v.sb.toList.map (fun r => fitRow r v.cols) = v.sb.toList := by
    rw [List.map_congr_left (g := fun r => r) (fun r hr => fitRow_id_of_rowOk (hrok r hr))]
    exact List.map_id' _
  rw [sbRows_toList, sbLines_take v, List.take_of_length_le hfull, List.map_reverse, hcomp, hfst,
    List.map_reverse, List.reverse_reverse]
  exact hid

/-- The replayed lines are the replayed rows, each with how the newest rows of the history end. -/
theorem sbLines_eq (v : Vt) :
    sbLines v = (sbRows v).toList.zip (Vt.newest (sbRows v).size v.historyEnds) := by
  have hS : v.scrollback.reverse.length = v.sb.size := by
    simp [Vt.scrollback, Ring.toList, Ring.size]
    omega
  have hE : v.historyEnds.reverse.length = v.sb.size := by
    rw [List.length_reverse]
    exact ring_endsList_length v.sb
  have hcomp :
    (((v.scrollback.reverse.zip v.historyEnds.reverse).take (sbLines v).length).map
            (fun l => (fitRow l.1 v.cols, l.2))).map
        Prod.snd =
      ((v.scrollback.reverse.zip v.historyEnds.reverse).take (sbLines v).length).map Prod.snd := by
    rw [List.map_map]
    rfl
  have hsnd : (sbLines v).map Prod.snd = Vt.newest (sbLines v).length v.historyEnds := by
    conv =>
      lhs; rw [sbLines_take v]
    have hz :
      (v.scrollback.reverse.zip v.historyEnds.reverse).map Prod.snd = v.historyEnds.reverse :=
      List.map_snd_zip (by omega)
    rw [List.map_reverse, hcomp, List.map_take, hz, List.take_reverse, List.reverse_reverse]
    rfl
  rw [sbRows_size, sbRows_toList, ← hsnd, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-! ## The ring frames for restore's control sequences

The mirror of `packages/terminal/Terminal/Proofs/Render/Tabs.lean`'s ruler tail, at `π := (·.sb)`. The `Fixes`/
`PsBlind` layer there is already field-generic, so most of this is a projection rename
over scripts whose every leaf is `rfl` on a record update that omits `sb`.

Two places it is **not** a rename, and both matter.

* **`ESC H` is admitted here and excluded there.** `0x48` as an ESC final is `HTS`, which
  sets a tab stop — so the ruler's own tail must refuse it, and `Tabs.lean` says so. It
  writes no scrollback, so this family admits it, which is what lets `tabsAnsi` be covered
  below. The exclusions that stay are `0x63` (`RIS`, which clears the ring outright) and
  `0x44`/`0x45`/`0x4D` (`IND`/`NEL`/`RI`, which run `lineFeed` and may scroll).
* **There is no total `sb_csiDispatch_any`, and there cannot be.** `0x4A` reaches `ED 3`,
  which wipes the ring, and `0x53` (`SU`) scrolls with `allowSb := true` and pushes. The
  per-final family is therefore mandatory rather than tidiness — which is also why
  `gridAnsi` gets no `Fixes` lemma at all: a `CRLF` at the region bottom pushes, so its
  invariance is conditional and lives in the paint ladder as `OffRow.sb`. -/

theorem sb_moveTo (v : Vt) (x y : Nat) : (v.moveTo x y).sb = v.sb := by rw [frame_moveTo]

theorem sb_toAlt (v : Vt) : v.toAlt.sb = v.sb := by rw [frame_toAlt]

theorem sb_toMain (v : Vt) : v.toMain.sb = v.sb := by rw [frame_toMain]

theorem sb_enterAlt (v : Vt) : v.enterAlt.sb = v.sb := by rw [frame_enterAlt]

theorem sb_leaveAltClear (v : Vt) : v.leaveAltClear.sb = v.sb := by rw [frame_leaveAltClear]

theorem sb_leaveAlt (v : Vt) : v.leaveAlt.sb = v.sb := by rw [frame_leaveAlt]

theorem sb_saveCursor (v : Vt) : v.saveCursor.sb = v.sb := rfl

theorem sb_restoreCursor (v : Vt) : v.restoreCursor.sb = v.sb := rfl

/-- **A mode set never touches the ring**, for any mode number — including `47`/`1047`/
`1049`, which swap the *grid*: `enterAlt`/`leaveAlt` stash and restore cells, never
history, which is why a session's scrollback survives a full-screen program. -/
theorem sb_setMode (v : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    (v.setMode priv n on).sb = v.sb := by
  unfold Vt.setMode
  repeat' split
  all_goals
    try
      simp only [sb_moveTo, sb_toAlt, sb_toMain, sb_enterAlt, sb_leaveAltClear, sb_leaveAlt,
        sb_saveCursor, sb_restoreCursor]

theorem sb_setModes (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    (v.setModes priv ps on).sb = v.sb :=
  setModes_invariant (fun w => w.sb = v.sb) priv on ps
    (fun w p _ h => (sb_setMode w priv p.1 on).trans h) v rfl

theorem sb_csiDispatch_sm (v : Vt) (s : CsiState) : (v.csiDispatch s 0x68).sb = v.sb := by
  by_cases hi : (s.ignore || !s.takes 0x68) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    exact sb_setModes v _ _ true

theorem sb_csiDispatch_rm (v : Vt) (s : CsiState) : (v.csiDispatch s 0x6C).sb = v.sb := by
  by_cases hi : (s.ignore || !s.takes 0x6C) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    exact sb_setModes v _ _ false

theorem sb_oscFinish (v : Vt) (acc : Array UInt8) : (v.oscFinish acc).sb = v.sb := by
  rw [frame_oscFinish]

theorem sb_csiDispatch_cha (v : Vt) (s : CsiState) : (v.csiDispatch s 0x47).sb = v.sb := by
  rw [frame_csiDispatch_cha]

theorem sb_csiDispatch_tbc (v : Vt) (s : CsiState) : (v.csiDispatch s 0x67).sb = v.sb := by
  rw [frame_csiDispatch_tbc]

theorem sb_csiDispatch_stbm (v : Vt) (s : CsiState) : (v.csiDispatch s 0x72).sb = v.sb := by
  cases hp : s.priv == 0x3F
  · rw [frame_csiDispatch_stbm v s hp]
  · rw [frame_csiDispatch_restore v s hp]

/-- `ESC x` for the singles `restore` emits, plus `0x48` (`HTS`) — see the header for why
this family is broader than the ruler's and which bytes stay out of it. -/
theorem fixes_sb_escSeq (b : UInt8) (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x3E ∨ b = 0x5C ∨ b = 0x48) :
    Fixes (fun v : Vt => v.sb) (escSeq b) := by
  intro v hg hu
  rw [show escSeq b = [0x1B] ++ [b] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [b]) = (w.step 0x1B).step b from fun _ => rfl]
  rw [esc_step_eq hg hu, step_of_esc_quiet b rfl (by simpa using hu)]
  rcases hb with h | h | h | h | h <;> subst h <;> show _ ∧ _ ∧ _ <;>
    unfold Vt.stepEsc Vt.saveCursor <;>
    rw [fold_of_lt (by decide)] <;>
    dsimp only <;>
    exact ⟨rfl, by simpa using hu, rfl⟩

theorem fixes_sb_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x)
    (hhi : x ≤ 0x7E) : Fixes (fun v : Vt => v.sb) (escCharset i x) := fun v hg hu => by
  rw [charset_feed_eq i x hi hlo hhi hg hu]
  split <;> exact ⟨hg, hu, rfl⟩

theorem fixes_sb_shiftOut : Fixes (fun v : Vt => v.sb) [0x0E] := fun v hg hu => by
  have h :
    v.feed [0x0E] =
      { v with
        shiftOut := true, last := none } :=
    shift_feed_eq true hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

theorem fixes_sb_modeSet (n : Nat) (on : Bool) : Fixes (fun v : Vt => v.sb) (modeSet n on) := by
  unfold modeSet
  cases on
  · exact fixes_csiPriv psBlind_sb n 0x6C (by decide) (by decide) sb_csiDispatch_rm
  · exact fixes_csiPriv psBlind_sb n 0x68 (by decide) (by decide) sb_csiDispatch_sm

theorem fixes_sb_irm (on : Bool) :
    Fixes (fun v : Vt => v.sb) (csiNum 4 (if on then 0x68 else 0x6C)) := by
  cases on
  · exact fixes_csiNum psBlind_sb 4 0x6C (by decide) (by decide) sb_csiDispatch_rm
  · exact fixes_csiNum psBlind_sb 4 0x68 (by decide) (by decide) sb_csiDispatch_sm

theorem fixes_sb_modesAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (modesAnsi v) :=
  (Fixes.streamPred _).modesAnsi v (fun n on _ => fixes_sb_modeSet n on)
    (fun _ => fixes_sb_modeSet _ _) (fixes_sb_modeSet 6 _) (fixes_sb_escSeq 0x3D (by decide))
    (fixes_sb_escSeq 0x3E (by decide)) fixes_sb_irm (fixes_shapeAnsi (fun _ _ _ => rfl) _)

theorem fixes_sb_titleAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (titleAnsi v) := by
  unfold titleAnsi
  exact fixes_osc psBlind_sb _ sb_oscFinish

theorem fixes_sb_charsetAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (charsetAnsi v) :=
  (Fixes.streamPred _).charsetAnsi
    (fun _ _ hi hx => fixes_sb_escCharset _ _ hi (by grind) (by grind)) fixes_sb_shiftOut v

theorem fixes_sb_cursorAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (cursorAnsi v) :=
  (Fixes.streamPred _).cursorAnsi
    (fun _ _ => fixes_csiNum2 psBlind_sb _ _ 0x48 (by decide) (by decide) sb_csiDispatch_cup) v

/-- **The scroll region replay leaves the ring alone.** `DECSTBM` writes `top`/`bot` and
homes the cursor. -/
theorem fixes_sb_regionAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (regionAnsi v) :=
  (Fixes.streamPred _).regionAnsi
    (fun _ _ => fixes_csiNum2 psBlind_sb _ _ 0x72 (by decide) (by decide) sb_csiDispatch_stbm) v

/-- **The ruler replay leaves the ring alone**: `TBC 3` writes `tabs`, and each stop is a
`CHA` (cursor column) plus an `HTS` (`ESC H`, one stop). This is the stage whose bytes the
ruler's own tail had to refuse, which is why `fixes_sb_escSeq` admits `0x48`. -/
theorem fixes_sb_tabsAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (tabsAnsi v) :=
  (Fixes.streamPred _).tabsAnsi
    (fixes_csiNum psBlind_sb 3 0x67 (by decide) (by decide) sb_csiDispatch_tbc)
    (fun n => fixes_csiNum psBlind_sb n 0x47 (by decide) (by decide) sb_csiDispatch_cha)
    (fixes_sb_escSeq 0x48 (by decide)) v

/-! ### `CRLF` at the region bottom — the step the history walk runs once per row

`packages/terminal/Terminal/Proofs/Render/Grid.lean`'s `crlf_step` is the *interior* case, where the line feed moves
the cursor down and the grid is untouched; that is what makes the screen paint scroll-free.
The history push is the other case on purpose: each `CRLF` at `bot` scrolls the region and
pushes the row that was on top into the receiver's ring, which is the only way to put a line
into a terminal's own scrollback. -/

/-- **`CRLF` at the region bottom scrolls**, as a full state equation. `crlf_step`'s twin:
the controls clear REP's character. -/
theorem crlf_scroll_step {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hy : v.cursor.y = v.bot) :
    v.feed [0x0D, 0x0A] = { v.carriageReturn.scrollUp with last := none } := by
  rw [crlf_feed hg hu,
    lineFeed_scroll v.carriageReturn
      (by
        rw [show v.carriageReturn.cursor.y = v.cursor.y from rfl,
          show v.carriageReturn.bot = v.bot from rfl, hy])]
  rfl

/-- **…and what it pushes: the row that was on top of the screen, exactly once, ending as it
did.** The hypotheses are part of the entry state `paint_entry`/`scrollback_entry` establish — a
region from the screen's top, main screen — so a caller in the walk has them already. -/
theorem crlf_scroll_sb {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hy : v.cursor.y = v.bot) (htop : v.top = 0) (halt : v.altGrid = none) :
    (v.feed [0x0D, 0x0A]).sb = v.sb.push (v.getRow 0) (v.rowEnd 0) := by
  rw [crlf_scroll_step hg hu hy]
  show v.carriageReturn.scrollUp.sb = _
  unfold Vt.scrollUp
  rw [show v.carriageReturn.top = 0 from by
      rw [frame_carriageReturn]; exact htop,
    scrollUpIn_sb_push v.carriageReturn v.carriageReturn.bot
      (by
        rw [frame_carriageReturn]; exact halt)]
  rw [show v.carriageReturn.sb = v.sb from by rw [frame_carriageReturn],
    show v.carriageReturn.getRow 0 = v.getRow 0 from by
      unfold Vt.getRow; rw [frame_carriageReturn],
    show v.carriageReturn.rowEnd 0 = v.rowEnd 0 from by
      unfold Vt.rowEnd; rw [frame_carriageReturn]]

/-! ### `ED 3` — the erase that is not a `Fixes` lemma because it is not invariance

`ED 3` empties the receiver's ring, preventing a second attach from stacking another copy
of the history. This is a state change, so it uses the exact `csi_digits_tail_eq` rather
than the preservation-only `Fixes` contract. The same parser equation serves both. -/

/-- **`ED 3` empties the ring** — the one erase that discards history. The mode-3 arm is a
record update naming `sb` alone, so the whole claim is one `rfl` for an arbitrary `v`. Neither `dsimp only` nor `unfold` reduces the
`match 3 with`, so reach for `rfl` (or a `show`) and not for them. -/
theorem sb_eraseScreen_three (v : Vt) : (v.eraseScreen 3).sb = ({} : Ring) := by rfl

/-- **`ED 3` at the dispatch.** Unlike its `ED 1` twin this needs `s.ignore = false`:
`csiDispatch` opens with `if s.ignore then v`, so on the ignore branch the claim collapses to
`v.sb = {}`, which is false for any `v` that has history. `sb_csiDispatch_ed1` closes that
branch with `v.sb = v.sb` and can therefore quantify over every collector; this one cannot, and
the hypothesis is where the difference is paid. -/
theorem sb_csiDispatch_ed3 (v : Vt) (s : CsiState) (hi : s.ignore = false) (ha : s.arg 0 0 = 3)
    (hp : s.priv = 0) : (v.csiDispatch s 0x4A).sb = ({} : Ring) := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false (CsiState.gate_unmarked hi hp 0x4A))]
  show
    (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
        else v.eraseScreen (s.arg 0 0)).sb =
      ({} : Ring)
  rw [ha, ite_eq_right (show ¬3 ≤ 2 by decide)]
  exact sb_eraseScreen_three v

/-- `CSI 3 J` empties the ring and leaves a quiescent parser. The exact collector
state retains `ignore = false`, which distinguishes this reset from preservation
on an ignored dispatch. No shape or content premise is imposed on the receiver. -/
theorem ed3_empties (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (w.feed (csiNum 3 0x4A)).sb = ({} : Ring) ∧
      (w.feed (csiNum 3 0x4A)).pstate = .ground ∧ (w.feed (csiNum 3 0x4A)).u8need = 0 := by
  rw [show csiNum 3 0x4A = [0x1B, 0x5B] ++ (digits 3 ++ [0x4A]) from by simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq 3 0x4A (by decide) (by decide) (v := { w with pstate := .csi {} }) rfl hu rfl
      rfl (by decide)]
  exact
    ⟨sb_csiDispatch_ed3 _ _ rfl rfl rfl, rfl, by
      rw [un_csiDispatch]; exact hu⟩

/-- `SI` (shift in). `fixes_sb_shiftOut` is `SO` (`0x0E`), which `charsetAnsi` emits; the
prologue emits this one. -/
theorem fixes_sb_shiftIn : Fixes (fun v : Vt => v.sb) [0x0F] := fun v hg hu => by
  have h :
    v.feed [0x0F] =
      { v with
        shiftOut := false, last := none } :=
    shift_feed_eq false hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

/-- **The prologue keeps the ring.** Thirteen stages, and every byte is inside the family: no
`J`, no `RIS` (`0x63`, which clears the ring), no `IND`/`NEL`/`RI` (`0x44`/`0x45`/`0x4D`,
which scroll). -/
theorem fixes_sb_prologueAnsi (v : Vt) : Fixes (fun v : Vt => v.sb) (prologueAnsi v) := by
  unfold prologueAnsi
  refine Fixes.append ?_ fixes_sb_shiftIn
  refine Fixes.append ?_ (fixes_sb_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
  refine Fixes.append ?_ (fixes_sb_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
  refine
    Fixes.append ?_
      (fixes_csiNum2 psBlind_sb 1 v.rows 0x72 (by decide) (by decide) sb_csiDispatch_stbm)
  refine Fixes.append ?_ (fixes_sb_modeSet 7 true)
  refine Fixes.append ?_ (fixes_sb_modeSet 6 false)
  refine Fixes.append ?_ (fixes_csiNum psBlind_sb 4 0x6C (by decide) (by decide) sb_csiDispatch_rm)
  rw [lead_eq]
  exact
    (((((fixes_sb_escSeq 0x5C (by decide)).append (fixes_sb_modeSet 69 false)).append
                  (fixes_sb_modeSet 1049 false)).append
              (fixes_unlink psBlind_sb)).append
          (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3E) (final := 0x6D) (by decide)
            (by decide) [4] (by decide) (by decide))).append
      (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75) (by decide) (by decide)
        [99] (by decide) (by decide))

/-- **The whole clear-and-paint prefix keeps the ring's rows where they are** — the prefix
`ascii_paint_prefix` quotes, which is what lets `restore_sb_keeps_of_empty` walk past it. -/
theorem fixes_sb_paint_prefix (v : Vt) :
    Fixes sbPlaced (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) :=
  ((fixes_sb_prologueAnsi v).placed.append
        (fixes_csiNum psBlind_sb 0 0x6D (by decide) (by decide) sb_csiDispatch_sgr).placed).append
    fixes_sb_cleanAnsi

/-! ### The history's counts across the stages that keep the ring

The stages that keep the ring count nothing either: none pushes a row, takes one back or erases
the history, which is what lets a replay's counts be those of its history stage alone. -/

/-- A mode set counts nothing. -/
theorem counts_csiDispatch_sm (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x68) = counts v := by
  by_cases hi : (s.ignore || !s.takes 0x68) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    exact Pushes.counts_setModes v _ _ true

/-- A mode reset counts nothing. -/
theorem counts_csiDispatch_rm (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x6C) = counts v := by
  by_cases hi : (s.ignore || !s.takes 0x6C) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    exact Pushes.counts_setModes v _ _ false

/-- A CHA counts nothing. -/
theorem counts_csiDispatch_cha (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x47) = counts v := by rw [frame_csiDispatch_cha]

/-- A TBC counts nothing. -/
theorem counts_csiDispatch_tbc (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x67) = counts v := by rw [frame_csiDispatch_tbc]

/-- A DECSTBM, or the XTRESTORE that shares its final byte, counts nothing. -/
theorem counts_csiDispatch_stbm (v : Vt) (s : CsiState) :
    counts (v.csiDispatch s 0x72) = counts v := by
  cases hp : s.priv == 0x3F
  · rw [frame_csiDispatch_stbm v s hp]
  · rw [frame_csiDispatch_restore v s hp]

/-- The `ESC x` singles of `fixes_sb_escSeq` count nothing. -/
theorem fixes_counts_escSeq (b : UInt8)
    (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x3E ∨ b = 0x5C ∨ b = 0x48) : Fixes counts (escSeq b) := by
  intro v hg hu
  rw [show escSeq b = [0x1B] ++ [b] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [b]) = (w.step 0x1B).step b from fun _ => rfl]
  rw [esc_step_eq hg hu, step_of_esc_quiet b rfl (by simpa using hu)]
  rcases hb with h | h | h | h | h <;> subst h <;> show _ ∧ _ ∧ _ <;>
    unfold Vt.stepEsc Vt.saveCursor <;>
    rw [fold_of_lt (by decide)] <;>
    dsimp only <;>
    exact ⟨rfl, by simpa using hu, rfl⟩

/-- A character set's designation counts nothing. -/
theorem fixes_counts_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x)
    (hhi : x ≤ 0x7E) : Fixes counts (escCharset i x) := fun v hg hu => by
  rw [charset_feed_eq i x hi hlo hhi hg hu]
  split <;> exact ⟨hg, hu, rfl⟩

/-- `SO` counts nothing. -/
theorem fixes_counts_shiftOut : Fixes counts [0x0E] := fun v hg hu => by
  have h :
    v.feed [0x0E] =
      { v with
        shiftOut := true, last := none } :=
    shift_feed_eq true hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

/-- `SI` counts nothing. -/
theorem fixes_counts_shiftIn : Fixes counts [0x0F] := fun v hg hu => by
  have h :
    v.feed [0x0F] =
      { v with
        shiftOut := false, last := none } :=
    shift_feed_eq false hg hu
  rw [h]; exact ⟨hg, hu, rfl⟩

/-- A private mode set or reset counts nothing, for any mode number. -/
theorem fixes_counts_modeSet (n : Nat) (on : Bool) : Fixes counts (modeSet n on) := by
  unfold modeSet
  cases on
  · exact fixes_csiPriv psBlind_counts n 0x6C (by decide) (by decide) counts_csiDispatch_rm
  · exact fixes_csiPriv psBlind_counts n 0x68 (by decide) (by decide) counts_csiDispatch_sm

/-- IRM counts nothing. -/
theorem fixes_counts_irm (on : Bool) : Fixes counts (csiNum 4 (if on then 0x68 else 0x6C)) := by
  cases on
  · exact fixes_csiNum psBlind_counts 4 0x6C (by decide) (by decide) counts_csiDispatch_rm
  · exact fixes_csiNum psBlind_counts 4 0x68 (by decide) (by decide) counts_csiDispatch_sm

/-- The modes' replay counts nothing. -/
theorem fixes_counts_modesAnsi (v : Vt) : Fixes counts (modesAnsi v) :=
  (Fixes.streamPred _).modesAnsi v (fun n on _ => fixes_counts_modeSet n on)
    (fun _ => fixes_counts_modeSet _ _) (fixes_counts_modeSet 6 _)
    (fixes_counts_escSeq 0x3D (by decide)) (fixes_counts_escSeq 0x3E (by decide)) fixes_counts_irm
    (fixes_shapeAnsi (fun _ _ _ => rfl) _)

/-- The title's replay counts nothing. -/
theorem fixes_counts_titleAnsi (v : Vt) : Fixes counts (titleAnsi v) := by
  unfold titleAnsi
  exact fixes_osc psBlind_counts _ Pushes.counts_oscFinish

/-- The character sets' replay counts nothing. -/
theorem fixes_counts_charsetAnsi (v : Vt) : Fixes counts (charsetAnsi v) :=
  (Fixes.streamPred _).charsetAnsi
    (fun _ _ hi hx => fixes_counts_escCharset _ _ hi (by grind) (by grind)) fixes_counts_shiftOut v

/-- The cursor's address counts nothing. -/
theorem fixes_counts_cursorAnsi (v : Vt) : Fixes counts (cursorAnsi v) :=
  (Fixes.streamPred _).cursorAnsi
    (fun _ _ =>
      fixes_csiNum2 psBlind_counts _ _ 0x48 (by decide) (by decide) counts_csiDispatch_cup)
    v

/-- The scroll region's replay counts nothing. -/
theorem fixes_counts_regionAnsi (v : Vt) : Fixes counts (regionAnsi v) :=
  (Fixes.streamPred _).regionAnsi
    (fun _ _ =>
      fixes_csiNum2 psBlind_counts _ _ 0x72 (by decide) (by decide) counts_csiDispatch_stbm)
    v

/-- The ruler's replay counts nothing. -/
theorem fixes_counts_tabsAnsi (v : Vt) : Fixes counts (tabsAnsi v) :=
  (Fixes.streamPred _).tabsAnsi
    (fixes_csiNum psBlind_counts 3 0x67 (by decide) (by decide) counts_csiDispatch_tbc)
    (fun n => fixes_csiNum psBlind_counts n 0x47 (by decide) (by decide) counts_csiDispatch_cha)
    (fixes_counts_escSeq 0x48 (by decide)) v

/-- **The prologue counts nothing**: its thirteen stages are those `fixes_sb_prologueAnsi` walks. -/
theorem fixes_counts_prologueAnsi (v : Vt) : Fixes counts (prologueAnsi v) := by
  unfold prologueAnsi
  refine Fixes.append ?_ fixes_counts_shiftIn
  refine Fixes.append ?_ (fixes_counts_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
  refine Fixes.append ?_ (fixes_counts_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
  refine
    Fixes.append ?_
      (fixes_csiNum2 psBlind_counts 1 v.rows 0x72 (by decide) (by decide) counts_csiDispatch_stbm)
  refine Fixes.append ?_ (fixes_counts_modeSet 7 true)
  refine Fixes.append ?_ (fixes_counts_modeSet 6 false)
  refine
    Fixes.append ?_
      (fixes_csiNum psBlind_counts 4 0x6C (by decide) (by decide) counts_csiDispatch_rm)
  rw [lead_eq]
  exact
    (((((fixes_counts_escSeq 0x5C (by decide)).append (fixes_counts_modeSet 69 false)).append
                  (fixes_counts_modeSet 1049 false)).append
              (fixes_unlink psBlind_counts)).append
          (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3E) (final := 0x6D) (by decide)
            (by decide) [4] (by decide) (by decide))).append
      (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75) (by decide) (by decide)
        [99] (by decide) (by decide))

/-- **The whole clear-and-paint prefix counts nothing.** -/
theorem fixes_counts_paint_prefix (v : Vt) :
    Fixes counts (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi) :=
  ((fixes_counts_prologueAnsi v).append
        (fixes_csiNum psBlind_counts 0 0x6D (by decide) (by decide) counts_csiDispatch_sgr)).append
    fixes_counts_cleanAnsi

/-- The stage's mode tail counts nothing. -/
theorem fixes_counts_sbTail : Fixes counts (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true) :=
  ((fixes_csiNum psBlind_counts 4 0x6C (by decide) (by decide) counts_csiDispatch_rm).append
        (fixes_counts_modeSet 6 false)).append
    (fixes_counts_modeSet 7 true)

/-! ### The cells a line writes

A history line that ends hard is written without the blank cells `{}` that end its row
(`written`). Painted onto a row of blank cells, what it leaves is the whole row. -/

/-- A row is the cells a line writes of it followed by blank cells. -/
theorem written_split (row : Row) (e : End) :
    ∃ t : List Cell, row.toList = (written row e).toList ++ t ∧ ∀ c ∈ t, c = {} := by
  unfold written
  split
  · refine ⟨(row.toList.reverse.takeWhile (· == Vt.Ref.blank {})).reverse, ?_, ?_⟩
    · rw [List.toList_toArray, ← List.reverse_append, List.takeWhile_append_dropWhile,
        List.reverse_reverse]
    · intro c hc
      have hc' : c ∈ row.toList.reverse.takeWhile (· == Vt.Ref.blank {}) := List.mem_reverse.mp hc
      have hb : (c == Vt.Ref.blank {}) = true := List.all_eq_true.mp List.all_takeWhile c hc'
      exact (beq_iff_eq.mp hb).trans rfl
  · exact ⟨[], (List.append_nil _).symm, fun c hc => by simp at hc⟩

/-- A line writes no more cells than its row holds. -/
theorem written_size_le (row : Row) (e : End) : (written row e).size ≤ row.size := by
  obtain ⟨t, ht, -⟩ := written_split row e
  have h := congrArg List.length ht
  simp only [Array.length_toList, List.length_append] at h
  omega

/-- A cell a line writes is its row's cell. -/
theorem written_at (row : Row) (e : End) {i : Nat} (hi : i < (written row e).size) :
    (written row e).at i = row.at i := by
  obtain ⟨t, ht, -⟩ := written_split row e
  have h1 : (written row e)[i]? = row[i]? := by
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, ht,
      List.getElem?_append_left (by simpa only [Array.length_toList] using hi)]
  unfold Row.at
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, h1]

/-- A cell of a row past the cells its line writes is blank. -/
theorem written_rest (row : Row) (e : End) {i : Nat} (h1 : (written row e).size ≤ i)
    (h2 : i < row.size) : row.at i = {} := by
  obtain ⟨t, ht, hb⟩ := written_split row e
  have hlen := congrArg List.length ht
  simp only [Array.length_toList, List.length_append] at hlen
  have hk : i - (written row e).size < t.length := by omega
  have hget : row.toList[i]? = t[i - (written row e).size]? := by
    rw [ht, List.getElem?_append_right (by simpa only [Array.length_toList] using h1),
      Array.length_toList]
  unfold Row.at
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hget, List.getElem?_eq_getElem hk,
    Option.getD_some]
  exact hb _ (List.getElem_mem hk)

/-- A line that writes every cell of its row writes the row. -/
theorem written_full (row : Row) (e : End) (h : (written row e).size = row.size) :
    written row e = row := by
  obtain ⟨t, ht, -⟩ := written_split row e
  have hlen := congrArg List.length ht
  simp only [Array.length_toList, List.length_append] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ht0, List.append_nil] at ht
  exact Array.ext' ht.symm

/-- No cell is held back within two columns of the end of the cells a line writes. -/
theorem heldBack_written_rest (row : Row) (e : End) {x : Nat} (h : (written row e).size ≤ x + 2) :
    heldBack row x = false := by
  by_cases hx : x + 2 < row.size
  · exact
      heldBack_of_regional (row := row) (x := x)
        (by
          rw [written_rest row e h hx]; decide)
  · exact heldBack_of_size_le (row := row) (x := x) (by omega)

/-- The cells a line writes hold back the cells its row holds back. -/
theorem heldBack_written (row : Row) (e : End) (x : Nat) :
    heldBack (written row e) x = heldBack row x := by
  by_cases hx : x + 2 < (written row e).size
  · rw [heldBack_eq, heldBack_eq, written_at row e (show x < (written row e).size by omega),
      written_at row e hx]
  · rw [heldBack_of_size_le (row := written row e) (x := x) (by omega),
      heldBack_written_rest row e (x := x) (by omega)]

/-- A cell a line writes, with the cells it holds back blank, is its row's so. -/
theorem withHeld_written_at (row : Row) (e : End) {i : Nat} (hi : i < (written row e).size) :
    (withHeld (written row e)).at i = (withHeld row).at i := by
  rw [at_withHeld hi, at_withHeld (Nat.lt_of_lt_of_le hi (written_size_le row e)), heldBack_written,
    heldBack_written, written_at row e hi]

/-- The paint of the cells a line writes, with the cells they hold back blank, is the fold over
its row's first cells with its held cells blank. -/
theorem rowAnsi_withHeld_written (row : Row) (e : End) (p : Pen) :
    rowAnsi (withHeld (written row e)) p =
      ((List.range (written row e).size).map (fun i => (withHeld row).at (0 + i))).foldl rowSlot
        ([], p) := by
  unfold rowAnsi
  rw [foldl_rowSlot_range, size_withHeld]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [Nat.zero_add]
  exact withHeld_written_at row e (List.mem_range.mp hi)

/-- `heldStep`'s fold reads only the cells at the columns it writes. -/
theorem foldl_heldStep_congr {g g' : Row} :
    ∀ (L : List Nat) (acc : Bytes × Pen),
      (∀ x ∈ L, g.at x = g'.at x) → L.foldl (heldStep g) acc = L.foldl (heldStep g') acc
  | [], _, _ => rfl
  | x :: L, acc, h => by
    have hx : heldStep g acc x = heldStep g' acc x := by
      unfold heldStep
      rw [h x List.mem_cons_self]
    rw [List.foldl_cons, List.foldl_cons, hx]
    exact foldl_heldStep_congr L _ fun y hy => h y (List.mem_cons_of_mem x hy)

/-- **A line written onto a blank row leaves its whole row there.** The paint of the cells the
line writes, its held cells included, ends with the cursor on the row, the decoder idle and every
other row as it was, and the row then holds the row's every cell: those the line writes from the
paint, the blank ones past them from the row as it was. -/
theorem written_writes_row {w : Vt} {r : Row} {e : End} {p : Pen} {Y : Nat} (hrow : RowOk w.cols r)
    (hpos : 0 < w.cols) (hcl : w.cols < 65535)
    (hm : Matches w { x := 0, y := Y, pen := p, pending := false } r 0) (hC : Clear Y 0 w) :
    (w.feed (rowPaint (written r e) p).1).pstate = .ground ∧
      (w.feed (rowPaint (written r e) p).1).u8need = 0 ∧
      (w.feed (rowPaint (written r e) p).1).u8acc = 0 ∧
      (w.feed (rowPaint (written r e) p).1).modes.insert = false ∧
      (w.feed (rowPaint (written r e) p).1).modes.wrap = true ∧
      (w.feed (rowPaint (written r e) p).1).cursor.y = Y ∧
      (w.feed (rowPaint (written r e) p).1).pen = (rowPaint (written r e) p).2 ∧
      OffRow Y w (w.feed (rowPaint (written r e) p).1) ∧
      (w.feed (rowPaint (written r e) p).1).getRow Y = r := by
  suffices h :
    ∃ (X : Nat) (pd : Bool),
      Matches (w.feed (rowPaint (written r e) p).1)
          { x := X, y := Y, pen := (rowPaint (written r e) p).2, pending := pd } r w.cols ∧
        OffRow Y w (w.feed (rowPaint (written r e) p).1)
    by
    obtain ⟨X, pd, hM, hO⟩ := h
    exact
      ⟨hM.ground, hM.u8need, hM.u8acc, hM.ins, hM.wrap, hM.curY, hM.pen, hO,
        row_eq_of_paint (cols := w.cols) hO.cols hrow hM⟩
  by_cases hfull : (written r e).size = r.size
  · rw [written_full r e hfull]
    exact rowPaint_writes_row hrow hpos hcl hm
  · have hle := written_size_le r e
    have hsz : r.size = w.cols := hrow.size
    have hlt : (written r e).size < w.cols := by omega
    have hblank : r.at (written r e).size = {} := written_rest r e (Nat.le_refl _) (by omega)
    have hkeep : (withHeld r).at (0 + (written r e).size) = r.at (written r e).size := by
      rw [Nat.zero_add]
      refine at_withHeld_of_false ?_
      rw [heldBack_written_rest r e (x := (written r e).size) (by omega),
        heldBack_written_rest r e (x := (written r e).size - 1) (by omega), Bool.and_false,
        Bool.false_or]
    obtain ⟨hM, hO, hC'⟩ :=
      paint_upto (rowOk_withHeld hrow) (joinless_withHeld r) (written r e).size 0 w p rfl (by omega)
        (by
          rw [hkeep, hblank]; decide)
        (matches_below (fun _ hj => absurd hj (Nat.not_lt_zero _)) hm) (hC.mono (Nat.zero_le _))
    rw [← rowAnsi_withHeld_written] at hM hO hC'
    have hMh :
      Matches (w.feed (rowAnsi (withHeld (written r e)) p).1)
        { x := 0 + (written r e).size, y := Y, pen := (rowAnsi (withHeld (written r e)) p).2,
          pending := false }
        (heldFrom r (written r e).size) w.cols := by
      refine
        ⟨hM.curX, hM.curY, hM.pend, hM.arm, hM.pen, hM.ground, hM.u8need, hM.u8acc, hM.ins, hM.wrap,
          hM.ascii0, hM.ascii1, hM.rowLen, hM.inGrid, frontier_cols (rowOk_heldFrom _ hrow),
          fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (written r e).size with hjk | hjk
      · rw [at_heldFrom_withHeld (Or.inl hjk)]
        exact hM.cells j (by omega)
      · have hb : blankAt r (written r e).size j = false := by
          unfold blankAt heldBelow
          rw [heldBack_written_rest r e (x := j) (by omega),
            heldBack_written_rest r e (x := j - 1) (by omega), Bool.false_and, Bool.false_and,
            Bool.and_false, Bool.false_or]
        rw [at_heldFrom_of_false hb, written_rest r e hjk (by omega)]
        exact hC' j (by omega)
    obtain ⟨X', pd', hM2, hO2⟩ := held_fold hrow hcl (written r e).size _ _ false _ hO.cols hMh
    have hA :
      heldAnsi (written r e) (rowAnsi (withHeld (written r e)) p).2 =
        ((List.range (written r e).size).reverse.filter (heldBack r)).foldl (heldStep r)
          ([], (rowAnsi (withHeld (written r e)) p).2) := by
      rw [heldAnsi_eq, show heldBack (written r e) = heldBack r from funext (heldBack_written r e)]
      exact
        foldl_heldStep_congr _ _ fun x hx =>
          written_at r e (List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hx).1))
    rw [rowPaint_fst, rowPaint_snd, feed_append, hA]
    exact ⟨X', pd', hM2, hO.trans hO2⟩

/-- A cell erased in a pen with the default background is the blank cell. -/
theorem erased_default {p : Pen} (h : p.bg = .default) : Cell.erased p = {} := by
  unfold Cell.erased
  rw [h]
  try rfl

/-- A change of pen leaves the rows of the grid. -/
theorem getRow_pen (u : Vt) (P : Pen) {y : Nat} (hy : y < u.grid.size) :
    Vt.getRow
        { u with
          pen := P, last := none }
        y =
      u.getRow y := getD_of_lt u.grid y _ _ hy

/-- `SGR 0` from ground sets the default pen and changes nothing else. -/
theorem sgr0_feed {u : Vt} (hg : u.pstate = .ground) (hu : u.u8need = 0) :
    u.feed (csiNum 0 0x6D) =
      { u with
        pen := {}, last := none } := by
  rw [show csiNum 0 0x6D = sgrOf [0] from by simp [csiNum, sgrOf, joinSemi],
    sgrOf_feed [0] (by decide) (by decide) (by decide) hg hu,
    show penAfter u.pen [0] = ({} : Pen) from by
      simp [penAfter, sgrParamsOf, Vt.applySgr.go, Vt.sgrAttr]]

structure Painted (cols rows : Nat) (L B : List Row) (off D Y : Nat) (p : Pen) (c : Nat × Nat × Nat)
    (u : Vt) : Prop where
  colsEq : u.cols = cols
  rowsEq : u.rows = rows
  top : u.top = 0
  bot : u.bot = rows - 1
  alt : u.altGrid = none
  ground : u.pstate = .ground
  u8need : u.u8need = 0
  u8acc : u.u8acc = 0
  ins : u.modes.insert = false
  wrap : u.modes.wrap = true
  g0 : u.g0Line = false
  g1 : u.g1Line = false
  cury : u.cursor.y = Y
  pen : u.pen = p
  gsz : u.grid.size = rows
  rlens : ∀ y', (u.getRow y').size = cols
  known : ∀ y', y' < D → u.getRow y' = L.getD (off + y') default
  dle : D ≤ rows
  ylt : Y < rows
  sbStart : u.sb.start = 0
  sbData : u.sb.data.toList = B ++ L.take off
  sum : off + D ≤ L.length
  /-- Its counts are `c` and a push for each row the walk evicted. -/
  counted : counts u = (c.1 + off, c.2.1, c.2.2)
  fresh : ∀ y', D ≤ y' → y' < rows → Clear y' 0 u

structure Pushing (cols rows : Nat) (L B : List Row) (off D Y : Nat) (p : Pen) (c : Nat × Nat × Nat)
    (u : Vt) : Prop extends Painted cols rows L B off D Y p c u where
  curx : u.cursor.x = 0
  cpend : u.cursor.pending = false
  carm : u.cursor.armed = false

/-- Rows a paint left alone are the same rows. -/
theorem row_eq_of_offRow {y y' : Nat} {u u' : Vt} (hO : OffRow y u u') (hne : y' ≠ y)
    (hlt : y' < u.grid.size) : u'.getRow y' = u.getRow y' := by
  apply Array.ext
  · exact hO.sizes y'
  · intro i hi1 hi2
    show (u'.getRow y')[i] = (u.getRow y')[i]
    rw [show (u'.getRow y')[i] = u'.getCell i y' from (getD_lt' _ i default hi1).symm,
      show (u.getRow y')[i] = u.getCell i y' from (getD_lt' _ i default hi2).symm]
    exact hO.cells i y' hne hlt

/-- **The paint of one history line.** At the frontier (`D = Y`) the receiver paints the cells
the line writes of `L[off + Y]` on row `Y`, which leaves that row there; the row walk's
`OffRow`/`SMap` layers carry every other field, the ring included (`OffRow.sb`). -/
theorem pushing_paint {cols rows : Nat} {L B : List Row} {off Y : Nat} {p : Pen}
    {c : Nat × Nat × Nat} {u : Vt} {r : Row} {e : End} (hpos : 0 < cols) (hcl : cols < 65535)
    (hP : Pushing cols rows L B off Y Y p c u) (hrok : RowOk cols r)
    (hval : r = L.getD (off + Y) default) (hsum : off + (Y + 1) ≤ L.length) :
    Painted cols rows L B off (Y + 1) Y (rowPaint (written r e) p).2 c
      (u.feed (rowPaint (written r e) p).1) := by
  have hrow_u : RowOk u.cols r := by
    rw [hP.colsEq]; exact hrok
  have hgsY : Y < u.grid.size := by
    rw [hP.gsz]; exact hP.ylt
  have hm0 : Matches u { x := 0, y := Y, pen := p, pending := false } r 0 :=
    matches_zero hP.curx hP.cury hP.cpend hP.carm hP.pen hP.ground hP.u8need hP.u8acc hP.ins hP.wrap
      hP.g0 hP.g1 (by rw [hP.rlens Y, hP.colsEq]) hgsY
  obtain ⟨hg', hu', hua', hins', hwrap', hcy', hpen', hO, hrowY⟩ :=
    written_writes_row (e := e) hrow_u
      (by
        rw [hP.colsEq]; exact hpos)
      (by
        rw [hP.colsEq]; exact hcl)
      hm0 (hP.fresh Y (Nat.le_refl _) hP.ylt)
  have hstick : stick (u.feed (rowPaint (written r e) p).1) = stick u :=
    (smap_id_rowPaint (written r e) p u hP.ground).2
  have hylt := hP.ylt
  refine
    ⟨?_, ?_, ?_, ?_, ?_, hg', hu', hua', hins', hwrap', ?_, ?_, hcy', hpen', ?_, ?_, ?_, by omega,
      hylt, ?_, ?_, hsum, hO.counted.trans hP.counted, ?_⟩
  · rw [hO.cols]; exact hP.colsEq
  · have := congrArg Sticky.rows hstick; rw [stick_rows, stick_rows] at this
    rw [this]; exact hP.rowsEq
  · have := congrArg Sticky.top hstick; rw [stick_top, stick_top] at this
    rw [this]; exact hP.top
  · have := congrArg Sticky.bot hstick; rw [stick_bot, stick_bot] at this
    rw [this]; exact hP.bot
  · have h : (u.feed (rowPaint (written r e) p).1).altGrid.isSome = false := by
      have := congrArg Sticky.alt hstick; rw [stick_alt, stick_alt] at this
      rw [this, hP.alt]; rfl
    exact
      Option.not_isSome_iff_eq_none.mp
        (by
          rw [h]; simp)
  · have := congrArg Sticky.g0 hstick; rw [stick_g0, stick_g0] at this
    rw [this]; exact hP.g0
  · have := congrArg Sticky.g1 hstick; rw [stick_g1, stick_g1] at this
    rw [this]; exact hP.g1
  · rw [hO.gridSize]; exact hP.gsz
  · intro y'; rw [hO.sizes y']; exact hP.rlens y'
  · intro y' hy'
    rcases Nat.lt_or_ge y' Y with h | h
    · rw [row_eq_of_offRow hO (by omega)
          (by
            rw [hP.gsz]; omega)]
      exact hP.known y' h
    · have hyY : y' = Y := by omega
      subst hyY
      rw [hrowY, hval]
  · rw [hO.sb.2]; exact hP.sbStart
  · rw [hO.sb.1]; exact hP.sbData
  · intro y' h1 h2 j hj
    rw [hO.cells j y' (by omega)
        (by
          rw [hP.gsz]; exact h2)]
    exact hP.fresh y' (by omega) h2 j hj

/-- **The `SGR 0` a line ends in when its paint leaves a background.** It sets the default pen
and keeps every row. -/
theorem painted_reset {cols rows : Nat} {L B : List Row} {off D Y : Nat} {p : Pen}
    {c : Nat × Nat × Nat} {u : Vt} (hP : Painted cols rows L B off D Y p c u) :
    Painted cols rows L B off D Y (if p.bg = .default then p else {}) c
      (u.feed (if p.bg = .default then [] else [0x1B, 0x5B, 0x30, 0x6D])) := by
  by_cases hb : p.bg = .default
  · rw [ite_eq_left hb, ite_eq_left hb, feed_nil]
    exact hP
  · rw [ite_eq_right hb, ite_eq_right hb, ← sgr0_eq, sgr0_feed hP.ground hP.u8need]
    have hdle := hP.dle
    have hgsz := hP.gsz
    exact
      ⟨hP.colsEq, hP.rowsEq, hP.top, hP.bot, hP.alt, hP.ground, hP.u8need, hP.u8acc, hP.ins,
        hP.wrap, hP.g0, hP.g1, hP.cury, rfl, hP.gsz, fun y' =>
        (size_getRow_congr (v :=
              { u with
                pen := {}, last := none })
              (w := u) rfl rfl y').trans
          (hP.rlens y'),
        fun y' hy' =>
        (getRow_pen u {}
              (by
                rw [hgsz]; omega)).trans
          (hP.known y' hy'),
        hP.dle, hP.ylt, hP.sbStart, hP.sbData, hP.sum, hP.counted, fun y' h1 h2 j hj => by
        show
          (Vt.getRow
                  { u with
                    pen := {}, last := none }
                  y').getD
              j default =
            {}
        rw [getRow_pen u {}
            (by
              rw [hgsz]; exact h2)]
        exact hP.fresh y' h1 h2 j hj⟩

/-- **The interior `CRLF`.** Above the region bottom the line feed only moves the cursor
down, so nothing but the cursor changes — `off` and `D` are untouched. -/
theorem painted_crlf_down {cols rows : Nat} {L B : List Row} {off D Y : Nat} {p : Pen}
    {c : Nat × Nat × Nat} {u : Vt} (hP : Painted cols rows L B off D Y p c u) (hy : Y < rows - 1) :
    Pushing cols rows L B off D (Y + 1) p c (u.feed crlfB) := by
  have hylt := hP.ylt
  have hcury := hP.cury
  have hrowsEq := hP.rowsEq
  have hstate :
    u.feed crlfB =
      { u with
        cursor := { x := 0, y := u.cursor.y + 1, pending := false }, last := none } := by
    rw [show (crlfB : Bytes) = [0x0D, 0x0A] from rfl,
      crlf_step hP.ground hP.u8need
        (by
          rw [hP.cury, hP.bot]; omega)
        (by
          rw [hP.bot, hP.rowsEq]; omega)]
  rw [hstate]
  exact
    ⟨⟨hP.colsEq, hP.rowsEq, hP.top, hP.bot, hP.alt, hP.ground, hP.u8need, hP.u8acc, hP.ins, hP.wrap,
        hP.g0, hP.g1, by
        show u.cursor.y + 1 = Y + 1
        omega, hP.pen, hP.gsz, hP.rlens, hP.known, hP.dle, by omega, hP.sbStart, hP.sbData, hP.sum,
        hP.counted, hP.fresh⟩,
      rfl, rfl, rfl⟩

/-- **The `CRLF` at the region bottom.** It scrolls: the oldest on-screen history row is
pushed into the receiver's ring (`off + 1`), the rest shift up by one (`D - 1`), and the
cursor stays where it is. Row `y'` becomes what row `y' + 1` was, and the row it vacates is
blank, the pen's background being the default. -/
theorem painted_crlf_push {cols rows : Nat} {L B : List Row} {off D Y : Nat} {p : Pen}
    {c : Nat × Nat × Nat} {u : Vt} (hroom : B.length + L.length ≤ sbCap)
    (hP : Painted cols rows L B off D Y p c u) (hy : Y = rows - 1) (hD : 1 ≤ D)
    (hbg : p.bg = .default) : Pushing cols rows L B (off + 1) (D - 1) Y p c (u.feed crlfB) := by
  have hylt := hP.ylt
  have hdle := hP.dle
  have hsum := hP.sum
  have hoff : off < L.length := by omega
  have hcrRow : ∀ z, u.carriageReturn.getRow z = u.getRow z := fun z => by
    unfold Vt.getRow; rw [frame_carriageReturn]
  have hcrGsz : u.carriageReturn.grid.size = rows := by
    rw [show u.carriageReturn.grid = u.grid from by rw [frame_carriageReturn]]; exact hP.gsz
  have hsu : u.carriageReturn.scrollUp = u.carriageReturn.scrollUpIn 0 (rows - 1) true := by
    unfold Vt.scrollUp
    rw [show u.carriageReturn.top = 0 from by
        rw [frame_carriageReturn]; exact hP.top,
      show u.carriageReturn.bot = rows - 1 from by
        rw [frame_carriageReturn]; exact hP.bot]
  have hsbEq :
    (u.carriageReturn.scrollUpIn 0 (rows - 1) true).sb = u.sb.push (u.getRow 0) (u.rowEnd 0) := by
    rw [scrollUpIn_sb_push u.carriageReturn (rows - 1)
        (by
          rw [frame_carriageReturn]; exact hP.alt),
      show u.carriageReturn.sb = u.sb from by rw [frame_carriageReturn], hcrRow 0,
      show u.carriageReturn.rowEnd 0 = u.rowEnd 0 from by
        unfold Vt.rowEnd; rw [frame_carriageReturn]]
  obtain ⟨hshift, hvac, hout⟩ :=
    scrollUpIn_rows u.carriageReturn 0 (rows - 1) true (by omega)
      (by
        rw [hcrGsz]; omega)
  have hGsz : (u.carriageReturn.scrollUpIn 0 (rows - 1) true).grid.size = rows := by
    rw [grid_scrollUpIn, Array.size_setIfInBounds, size_foldl_setRange]; exact hcrGsz
  have hstate :
    u.feed crlfB =
      { u with
        cursor := { x := 0, y := u.cursor.y, pending := false }
        grid := (u.carriageReturn.scrollUpIn 0 (rows - 1) true).grid
        ends := (u.carriageReturn.scrollUpIn 0 (rows - 1) true).ends
        sb := u.sb.push (u.getRow 0) (u.rowEnd 0)
        last := none
        pushed := (u.carriageReturn.scrollUpIn 0 (rows - 1) true).pushed } := by
    rw [show (crlfB : Bytes) = [0x0D, 0x0A] from rfl,
      crlf_scroll_step hP.ground hP.u8need (by rw [hP.cury, hP.bot, hy]), hsu, frame_scrollUpIn,
      hsbEq]
    rfl
  have hrowEq :
    ∀ y', (u.feed crlfB).getRow y' = (u.carriageReturn.scrollUpIn 0 (rows - 1) true).getRow y' := by
    intro y'
    unfold Vt.getRow
    rw [hstate,
      show (u.carriageReturn.scrollUpIn 0 (rows - 1) true).cols = u.cols from by
        rw [frame_scrollUpIn, frame_carriageReturn],
      show (u.carriageReturn.scrollUpIn 0 (rows - 1) true).pen = u.pen from by
        rw [frame_scrollUpIn, frame_carriageReturn]]
  have hsize : u.sb.data.size = B.length + off := by
    rw [show u.sb.data.size = u.sb.data.toList.length from by simp, hP.sbData]
    simp only [List.length_append, List.length_take]
    omega
  have hcap : u.sb.data.size < sbCap := by
    rw [hsize]; omega
  obtain ⟨hpd, hps⟩ := ring_push_data (r := u.sb) (u.getRow 0) (u.rowEnd 0) hcap hP.sbStart
  refine
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hylt, ?_, ?_, by
        omega, ?_, ?_⟩,
      ?_, ?_, ?_⟩
  · rw [hstate]; exact hP.colsEq
  · rw [hstate]; exact hP.rowsEq
  · rw [hstate]; exact hP.top
  · rw [hstate]; exact hP.bot
  · rw [hstate]; exact hP.alt
  · rw [hstate]; exact hP.ground
  · rw [hstate]; exact hP.u8need
  · rw [hstate]; exact hP.u8acc
  · rw [hstate]; exact hP.ins
  · rw [hstate]; exact hP.wrap
  · rw [hstate]; exact hP.g0
  · rw [hstate]; exact hP.g1
  · rw [hstate]; exact hP.cury
  · rw [hstate]; exact hP.pen
  · rw [hstate]; exact hGsz
  · intro y'
    rw [hrowEq y']
    rcases Nat.lt_trichotomy y' (rows - 1) with h | h | h
    · rw [hshift y' (Nat.zero_le _) h, hcrRow (y' + 1)]; exact hP.rlens (y' + 1)
    · subst h
      rw [hvac,
        show (blankRow u.carriageReturn.cols u.carriageReturn.pen).size = u.cols from by
          simp [blankRow, show u.carriageReturn.cols = u.cols from by rw [frame_carriageReturn]]]
      exact hP.colsEq
    · rw [hout y' (Or.inr h), hcrRow y']; exact hP.rlens y'
  · intro y' hy'
    rw [hrowEq y', hshift y' (Nat.zero_le _) (by omega), hcrRow (y' + 1),
      hP.known (y' + 1) (by omega), show off + (y' + 1) = off + 1 + y' from by omega]
  · rw [hstate]
    show (u.sb.push (u.getRow 0) (u.rowEnd 0)).start = 0
    rw [hps]; exact hP.sbStart
  · rw [hstate]
    show (u.sb.push (u.getRow 0) (u.rowEnd 0)).data.toList = B ++ L.take (off + 1)
    rw [hpd]
    simp only [Array.toList_push]
    rw [hP.sbData, hP.known 0 (by omega), Nat.add_zero, take_succ_getD L off hoff,
      List.append_assoc]
  · obtain ⟨c1, c2, c3⟩ := counts_eq hP.counted
    have hx : (u.carriageReturn.scrollUpIn 0 (rows - 1) true).pushed = u.pushed + 1 := by
      have h :=
        Pushes.counts_scrollUpPush u.carriageReturn 0 (rows - 1) true (u.carriageReturn.rowEnd 0)
      rw [show u.carriageReturn.altGrid = none from by
          rw [frame_carriageReturn]; exact hP.alt] at h
      exact congrArg Prod.fst h
    rw [hstate]
    show ((u.carriageReturn.scrollUpIn 0 (rows - 1) true).pushed, u.taken, u.erased) = _
    rw [hx, c1, c2, c3, Nat.add_assoc]
  · intro y' h1 h2 j _
    show ((u.feed crlfB).getRow y').getD j default = {}
    rw [hrowEq y']
    rcases Nat.lt_or_ge y' (rows - 1) with h | h
    · rw [hshift y' (Nat.zero_le _) h, hcrRow (y' + 1)]
      exact hP.fresh (y' + 1) (by omega) (by omega) j (Nat.zero_le _)
    · have hy' : y' = rows - 1 := by omega
      subst hy'
      rw [hvac, getD_blankRow]
      split
      · rw [show u.carriageReturn.pen = p from by
            rw [frame_carriageReturn]; exact hP.pen]
        exact erased_default hbg
      · rfl
  · rw [hstate]
  · rw [hstate]
  · rw [hstate]

/-! ### The three inductions -/

/-- **The line walk.** Each unit paints one history line, ends it in `SGR 0` when its paint
leaves a background, and pushes it down by a `CRLF`; the `CRLF` either descends (`Y < bot`,
`off` and `D` unchanged) or scrolls (`Y = bot`, one row evicted). Either way the frontier
invariant `D = Y` comes back with a pen whose background is the default, so the two phases are
one induction and no height is special. -/
theorem push_units {cols rows : Nat} {L B : List Row} (hpos : 0 < cols) (hcl : cols < 65535)
    {c : Nat × Nat × Nat} (hroom : B.length + L.length ≤ sbCap) :
    ∀ (ls : List (Row × End)) (off Y : Nat) (p : Pen) (u : Vt),
      Pushing cols rows L B off Y Y p c u →
        p.bg = .default →
        off + Y + ls.length = L.length →
        (∀ i (hi : i < ls.length), RowOk cols ls[i].1) →
        (∀ i (hi : i < ls.length), ls[i].1 = L.getD (off + Y + i) default) →
        ∃ off' Y' p',
          Pushing cols rows L B off' Y' Y' p' c (u.feed (historyLines rowPaint ls p)) ∧
            p'.bg = .default ∧ off' + Y' = L.length
  | [], off, Y, p, u, hP, hbg, hlen, _, _ =>
    ⟨off, Y, p, by
      show Pushing cols rows L B off Y Y p c (u.feed [])
      rw [feed_nil]
      exact hP, hbg, by simpa using hlen⟩
  | (r, e) :: ls, off, Y, p, u, hP, _, hlen, hrok, hval => by
    have hlen' : off + Y + ls.length + 1 = L.length := by
      simp only [List.length_cons] at hlen; omega
    have hylt := hP.ylt
    have hr0 : r = L.getD (off + Y) default := by
      have := hval 0 (by simp)
      simpa using this
    have hrok0 : RowOk cols r := by
      have := hrok 0 (by simp)
      simpa using this
    have hreset := painted_reset (pushing_paint (e := e) hpos hcl hP hrok0 hr0 (by omega))
    have hbg' :
      (if (rowPaint (written r e) p).2.bg = .default then (rowPaint (written r e) p).2
          else ({} : Pen)).bg =
        .default := by
      split
      · assumption
      · rfl
    rw [show
        historyLines rowPaint ((r, e) :: ls) p =
          (rowPaint (written r e) p).1 ++
            (if (rowPaint (written r e) p).2.bg = .default then [] else [0x1B, 0x5B, 0x30, 0x6D]) ++
            crlfB ++
            historyLines rowPaint ls
              (if (rowPaint (written r e) p).2.bg = .default then (rowPaint (written r e) p).2
              else {})
        from rfl,
      feed_append, feed_append, feed_append]
    rcases Nat.lt_or_ge Y (rows - 1) with hlt | hge
    · have hstep := painted_crlf_down hreset hlt
      exact
        push_units hpos hcl hroom ls off (Y + 1) _ _ hstep hbg' (by omega)
          (fun i hi => by
            have :=
              hrok (i + 1)
                (by
                  simp only [List.length_cons]; omega)
            simpa using this)
          (fun i hi => by
            have :=
              hval (i + 1)
                (by
                  simp only [List.length_cons]; omega)
            rw [show off + Y + (i + 1) = off + (Y + 1) + i from by omega] at this
            simpa using this)
    · have hYb : Y = rows - 1 := by omega
      have hstep := painted_crlf_push hroom hreset hYb (by omega) hbg'
      rw [show Y + 1 - 1 = Y from by omega] at hstep
      exact
        push_units hpos hcl hroom ls (off + 1) Y _ _ hstep hbg' (by omega)
          (fun i hi => by
            have :=
              hrok (i + 1)
                (by
                  simp only [List.length_cons]; omega)
            simpa using this)
          (fun i hi => by
            have :=
              hval (i + 1)
                (by
                  simp only [List.length_cons]; omega)
            rw [show off + Y + (i + 1) = off + 1 + Y + i from by omega] at this
            simpa using this)

/-- **The flush, phase one.** From above the region bottom, a `CRLF` only walks the cursor
down; nothing is evicted. -/
theorem push_descend {cols rows : Nat} {L B : List Row} {c : Nat × Nat × Nat} :
    ∀ (j off D Y : Nat) (p : Pen) (u : Vt),
      Pushing cols rows L B off D Y p c u →
        Y + j ≤ rows - 1 →
        Pushing cols rows L B off D (Y + j) p c (u.feed (List.replicate j crlfB).flatten)
  | 0, _, _, Y, _, u, hP, _ => by
    rw [show (List.replicate 0 crlfB).flatten = ([] : Bytes) from rfl,
      show u.feed ([] : Bytes) = u from rfl, Nat.add_zero]
    exact hP
  | j + 1, off, D, Y, p, u, hP, hle => by
    have hstep := painted_crlf_down hP.toPainted (by omega)
    have := push_descend j off D (Y + 1) p _ hstep (by omega)
    rw [show Y + (j + 1) = Y + 1 + j from by omega]
    rw [show (List.replicate (j + 1) crlfB).flatten = crlfB ++ (List.replicate j crlfB).flatten from
        by simp [List.replicate_succ],
      feed_append]
    exact this

/-- **The flush, phase two.** At the region bottom every `CRLF` evicts the oldest on-screen
history row into the receiver's ring. -/
theorem push_evict {cols rows : Nat} {L B : List Row} {c : Nat × Nat × Nat}
    (hroom : B.length + L.length ≤ sbCap) :
    ∀ (j off D : Nat) (p : Pen) (u : Vt),
      Pushing cols rows L B off D (rows - 1) p c u →
        p.bg = .default →
        j ≤ D →
        Pushing cols rows L B (off + j) (D - j) (rows - 1) p c
          (u.feed (List.replicate j crlfB).flatten)
  | 0, off, D, _, u, hP, _, _ => by
    rw [show (List.replicate 0 crlfB).flatten = ([] : Bytes) from rfl,
      show u.feed ([] : Bytes) = u from rfl, Nat.add_zero, Nat.sub_zero]
    exact hP
  | j + 1, off, D, p, u, hP, hbg, hle => by
    have hstep := painted_crlf_push hroom hP.toPainted rfl (by omega) hbg
    have := push_evict hroom j (off + 1) (D - 1) p _ hstep hbg (by omega)
    rw [show off + (j + 1) = off + 1 + j from by omega, show D - (j + 1) = D - 1 - j from by omega]
    rw [show (List.replicate (j + 1) crlfB).flatten = crlfB ++ (List.replicate j crlfB).flatten from
        by simp [List.replicate_succ],
      feed_append]
    exact this

/-! ### The claim -/

/-- Every row the history stage paints is `RowOk` at the session's width, with **no**
hypothesis: `sbTake` fuses `fitRow` in and `rowOk_fitRow` is unconditional. This is what
keeps a `v.sb` hypothesis out of the walk. -/
theorem rowOk_mem_sbRows (v : Vt) : ∀ r ∈ (sbRows v).toList, RowOk v.cols r := by
  intro r hr
  rw [sbRows_toList, sbLines_take v, List.map_reverse, List.mem_reverse, List.map_map] at hr
  obtain ⟨q, -, hq⟩ := List.mem_map.mp hr
  rw [← hq]
  exact rowOk_fitRow q.1 v.cols

/-- **The walk, from the stage's entry state.** The line units push the lines' rows into the
ring one row at a time and the `rows - 1` flush `CRLF`s drain whatever is still on screen; the
two together evict exactly those rows, oldest first, and leave the decoder idle. -/
theorem push_run {cols rows : Nat} {L B : List Row} {u : Vt} {ls : List (Row × End)}
    {c : Nat × Nat × Nat} (hls : ls.map Prod.fst = L) (hpos : 0 < cols) (hcl : cols < 65535)
    (hroom : B.length + L.length ≤ sbCap) (hP : Pushing cols rows L B 0 0 0 {} c u)
    (hrok : ∀ i (hi : i < ls.length), RowOk cols ls[i].1) :
    (u.feed (historyLines rowPaint ls {} ++ (List.replicate (rows - 1) crlfB).flatten)).sb.toList =
        B ++ L ∧
      (u.feed (historyLines rowPaint ls {} ++ (List.replicate (rows - 1) crlfB).flatten)).pstate =
        .ground ∧
      (u.feed (historyLines rowPaint ls {} ++ (List.replicate (rows - 1) crlfB).flatten)).u8need =
        0 ∧
      counts (u.feed (historyLines rowPaint ls {} ++ (List.replicate (rows - 1) crlfB).flatten)) =
        (c.1 + L.length, c.2.1, c.2.2) := by
  subst hls
  obtain ⟨off', Y', p', hP', hbg', hsum'⟩ :=
    push_units hpos hcl hroom ls 0 0 {} u hP rfl (by simp) hrok
      (fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  have hylt := hP'.ylt
  have hd := push_descend ((rows - 1) - Y') off' Y' Y' p' _ hP' (by omega)
  rw [show Y' + ((rows - 1) - Y') = rows - 1 from by omega] at hd
  have he := push_evict hroom Y' off' Y' p' _ hd hbg' (Nat.le_refl _)
  rw [Nat.sub_self] at he
  have hfeed :
    u.feed (historyLines rowPaint ls {} ++ (List.replicate (rows - 1) crlfB).flatten) =
      ((u.feed (historyLines rowPaint ls {})).feed
            (List.replicate ((rows - 1) - Y') crlfB).flatten).feed
        (List.replicate Y' crlfB).flatten := by
    rw [feed_append,
      show
        (List.replicate (rows - 1) crlfB).flatten =
          (List.replicate ((rows - 1) - Y') crlfB).flatten ++ (List.replicate Y' crlfB).flatten
        from by
        rw [← List.flatten_append, List.replicate_append_replicate,
          show rows - 1 - Y' + Y' = rows - 1 from by omega],
      feed_append]
  rw [hfeed]
  refine ⟨?_, he.ground, he.u8need, ?_⟩
  · rw [ring_toList_of_start_zero he.sbStart, he.sbData,
      show (ls.map Prod.fst).take (off' + Y') = ls.map Prod.fst from
        List.take_of_length_le (by omega)]
  · rw [he.counted, hsum']

/-- **`push_walk`.** Painting the history lines from home in the default pen and then flushing
with `v.rows - 1` CRLFs pushes exactly the lines' rows into the receiver's ring, oldest first,
and leaves the decoder idle.

The hypotheses are the state `scrollback_entry` hands the stage — a full-screen scroll
region on the main screen, a quiesced decoder, autowrap on, IRM and DECOM off, ASCII
charsets, every row of the screen blank — plus the two the ring needs: the receiver never
wrapped (`ED 3` leaves `start = 0`) and the push has room, which after `ED 3` is
`(sbRows v).size ≤ sbCap` from `Good v` and `sbTake_prefix`. `rows = 1` is not a special case:
at one row every `CRLF` evicts, and the walk's frontier invariant is vacuous there rather than
absent. -/
theorem push_walk (v w : Vt) (hw : Good w) (hren : Renderable w) (hcols : w.cols = v.cols)
    (hrows : w.rows = v.rows) (halt : w.altGrid = none) (htop : w.top = 0)
    (hbot : w.bot = v.rows - 1) (hgr : w.pstate = .ground) (hun : w.u8need = 0) (hua : w.u8acc = 0)
    (hins : w.modes.insert = false) (hwrap : w.modes.wrap = true) (horg : w.modes.origin = false)
    (hz0 : w.g0Line = false) (hz1 : w.g1Line = false) (hstart : w.sb.start = 0)
    (hroom : w.sb.size + (sbRows v).size ≤ sbCap) (hblank : ∀ y', y' < v.rows → Clear y' 0 w) :
    let z :=
      w.feed
        (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {}) ++
          (List.replicate (v.rows - 1) crlfB).flatten)
    z.sb.toList = w.sb.toList ++ (sbRows v).toList ∧
      z.pstate = .ground ∧
      z.u8need = 0 ∧ counts z = (w.pushed + (sbRows v).size, w.taken, w.erased) := by
  intro z
  have hposc : 0 < v.cols := by
    rw [← hcols]; exact hw.colsPos
  have hposr : 0 < v.rows := by
    rw [← hrows]; exact hw.rowsPos
  have hu1 :
    w.feed (csiNum 0 0x6D ++ (csiB ++ [0x48])) =
      (Vt.moveTo
          { w with
            pen := ({} : Pen), last := none })
        0 0 := by
    rw [feed_append, sgr0_feed hgr hun,
      home_feed_eq (v :=
        { w with
          pen := ({} : Pen), last := none })
        hgr hun,
      show
        ({
              Vt.moveTo
                { w with
                  pen := ({} : Pen), last := none }
                0 0 with
              last := none } :
            Vt) =
          Vt.moveTo
            { w with
              pen := ({} : Pen), last := none }
            0 0
        from rfl]
  have hcur :
    ((Vt.moveTo
              { w with
                pen := ({} : Pen), last := none })
            0 0).cursor.x =
        0 ∧
      ((Vt.moveTo
              { w with
                pen := ({} : Pen), last := none })
            0 0).cursor.y =
        0 ∧
      ((Vt.moveTo
              { w with
                pen := ({} : Pen), last := none })
            0 0).cursor.pending =
        false ∧
      ((Vt.moveTo
              { w with
                pen := ({} : Pen), last := none })
            0 0).cursor.armed =
        false := by
    simp [Vt.moveTo, horg]
  have hrlw : ∀ (P : Pen) (y' : Nat), ((Vt.getRow { w with pen := P }) y').size = v.cols := by
    intro P y'
    obtain ⟨-, hrok⟩ := hren.main
    show (w.grid.getD y' (blankRow w.cols P)).size = v.cols
    by_cases hy : y' < w.grid.size
    · rw [getD_lt' w.grid y' (blankRow w.cols P) hy]
      have h := (hrok y').size
      rw [getD_lt' w.grid y' (blankRow w.cols {}) hy] at h
      rw [h]; exact hcols
    · rw [Array.getD, dite_eq_right hy]
      show (blankRow w.cols P).size = v.cols
      rw [show (blankRow w.cols P).size = w.cols from by simp [blankRow]]; exact hcols
  have hP :
    Pushing v.cols v.rows (sbRows v).toList w.sb.data.toList 0 0 0 {} (counts w)
      (w.feed (csiNum 0 0x6D ++ (csiB ++ [0x48]))) := by
    rw [hu1]
    refine
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcur.2.1, ?_, ?_, ?_, fun y' h =>
          absurd h (by omega), by omega, hposr, ?_, ?_, by simp, ?_, ?_⟩,
        hcur.1, hcur.2.2.1, hcur.2.2.2⟩
    · rw [frame_moveTo]; exact hcols
    · rw [frame_moveTo]; exact hrows
    · rw [frame_moveTo]; exact htop
    · rw [frame_moveTo]; exact hbot
    · rw [frame_moveTo]; exact halt
    · rw [frame_moveTo]; exact hgr
    · rw [frame_moveTo]; exact hun
    · rw [frame_moveTo]; exact hua
    · rw [frame_moveTo]; exact hins
    · rw [frame_moveTo]; exact hwrap
    · rw [frame_moveTo]; exact hz0
    · rw [frame_moveTo]; exact hz1
    · rw [frame_moveTo]
    · rw [frame_moveTo]
      show w.grid.size = v.rows
      obtain ⟨hgsz, -⟩ := hren.main
      rw [hgsz]; exact hrows
    · intro y'
      rw [show
          ((Vt.moveTo
                    { w with
                      pen := ({} : Pen), last := none })
                  0 0).getRow
              y' =
            (Vt.getRow { w with pen := ({} : Pen) }) y'
          from by
          unfold Vt.getRow; rw [frame_moveTo]]
      exact hrlw {} y'
    · rw [frame_moveTo]; exact hstart
    · rw [frame_moveTo]; simp
    · rw [Nat.add_zero, frame_moveTo]
    · intro y' _ hy' j hj
      have hgs : y' < w.grid.size := by
        obtain ⟨hgsz, -⟩ := hren.main
        rw [hgsz, hrows]; exact hy'
      show
        ((Vt.moveTo
                    { w with
                      pen := ({} : Pen), last := none }
                    0 0).getRow
                y').getD
            j default =
          {}
      rw [show
          ((Vt.moveTo
                    { w with
                      pen := ({} : Pen), last := none })
                  0 0).getRow
              y' =
            Vt.getRow
              { w with
                pen := ({} : Pen), last := none }
              y'
          from by
          unfold Vt.getRow; rw [frame_moveTo],
        getRow_pen w {} hgs]
      exact hblank y' hy' j hj
  have hroom' : (w.sb.data.toList).length + ((sbRows v).toList).length ≤ sbCap := by
    rw [show (w.sb.data.toList).length = w.sb.size from by simp [Ring.size],
      show ((sbRows v).toList).length = (sbRows v).size from by simp]
    exact hroom
  obtain ⟨h1, h2, h3, h4⟩ :=
    push_run (cols := v.cols) (rows := v.rows) (ls := sbLines v) (sbRows_toList v).symm hposc
      (by
        have := hw.colsLe; omega)
      hroom' hP fun i hi =>
      rowOk_mem_sbRows v _
        (by
          rw [sbRows_toList]
          exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
  have hz :
    z =
      (w.feed (csiNum 0 0x6D ++ (csiB ++ [0x48]))).feed
        (historyLines rowPaint (sbLines v) {} ++ (List.replicate (v.rows - 1) crlfB).flatten) := by
    show w.feed _ = _
    rw [← feed_append]
    simp only [List.append_assoc]
  rw [hz]
  refine ⟨?_, h2, h3, ?_⟩
  · rw [h1, ring_toList_of_start_zero hstart]
  · rw [h4, Array.length_toList]

/-! ### The clean slate

The clean slate (`cleanAnsi`) leaves every cell of the screen blank: its `CUP` puts the cursor on
the last cell and its `ED 1` erases from there back to the first in the default pen. The `ED 3`
that opens the history stage keeps every cell. -/

/-- `ED 3` at the dispatch empties the ring, counts the erasure and changes nothing else. -/
theorem csiDispatch_ed3_eq (v : Vt) (s : CsiState) (hi : s.ignore = false) (ha : s.arg 0 0 = 3)
    (hp : s.priv = 0) :
    v.csiDispatch s 0x4A =
      { v with
        sb := {}, erased := v.erased + 1 } := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false (CsiState.gate_unmarked hi hp 0x4A))]
  show
    (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
      else v.eraseScreen (s.arg 0 0)) =
      { v with
        sb := {}, erased := v.erased + 1 }
  rw [ha, ite_eq_right (show ¬3 ≤ 2 by decide)]
  rfl

/-- `ED 3` at the dispatch counts one erasure of the history and nothing else. -/
theorem counts_csiDispatch_ed3 (v : Vt) (s : CsiState) (hi : s.ignore = false) (ha : s.arg 0 0 = 3)
    (hp : s.priv = 0) : counts (v.csiDispatch s 0x4A) = (v.pushed, v.taken, v.erased + 1) := by
  rw [csiDispatch_ed3_eq v s hi ha hp]

/-- **`CSI 3 J` counts one erasure of the history**, and no push. -/
theorem ed3_counts (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    counts (w.feed (csiNum 3 0x4A)) = (w.pushed, w.taken, w.erased + 1) := by
  rw [show csiNum 3 0x4A = [0x1B, 0x5B] ++ (digits 3 ++ [0x4A]) from by simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq 3 0x4A (by decide) (by decide) (v := { w with pstate := .csi {} }) rfl hu rfl
      rfl (by decide)]
  exact counts_csiDispatch_ed3 _ _ rfl rfl rfl

/-- `ED 1` at the dispatch erases from the cursor back to the first cell and drops a pending
wrap. -/
theorem csiDispatch_ed1_eq (v : Vt) (s : CsiState) (hi : s.ignore = false) (ha : s.arg 0 0 = 1)
    (hp : s.priv = 0) : v.csiDispatch s 0x4A = (v.eraseScreen 1).clearPending := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false (CsiState.gate_unmarked hi hp 0x4A))]
  show
    (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
      else v.eraseScreen (s.arg 0 0)) =
      (v.eraseScreen 1).clearPending
  rw [ha, ite_eq_left (show 1 ≤ 2 by decide)]

/-- `CSI 3 J` from ground is the dispatch of `ED 3` on a state with the same grid, dimensions,
pen and cursor. -/
theorem ed3_feed_eq {u : Vt} (hg : u.pstate = .ground) (hu : u.u8need = 0) :
    ∃ (X : Vt) (s : CsiState),
      u.feed (csiNum 3 0x4A) =
          { X.csiDispatch s 0x4A with
            pstate := .ground, last := none } ∧
        s.ignore = false ∧
        s.arg 0 0 = 3 ∧
        s.priv = 0 ∧
        X.grid = u.grid ∧
        X.cols = u.cols ∧ X.rows = u.rows ∧ X.pen = u.pen ∧ X.cursor = u.cursor := by
  rw [show csiNum 3 0x4A = [0x1B, 0x5B] ++ (digits 3 ++ [0x4A]) from by simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq 3 0x4A (by decide) (by decide) (v := { u with pstate := .csi {} }) rfl hu rfl
      rfl (by decide)]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CSI 1 J` from ground is the dispatch of `ED 1` on a state with the same grid, dimensions,
pen and cursor. -/
theorem ed1_feed_eq {u : Vt} (hg : u.pstate = .ground) (hu : u.u8need = 0) :
    ∃ (X : Vt) (s : CsiState),
      u.feed (csiNum 1 0x4A) =
          { X.csiDispatch s 0x4A with
            pstate := .ground, last := none } ∧
        s.ignore = false ∧
        s.arg 0 0 = 1 ∧
        s.priv = 0 ∧
        X.grid = u.grid ∧
        X.cols = u.cols ∧ X.rows = u.rows ∧ X.pen = u.pen ∧ X.cursor = u.cursor := by
  rw [show csiNum 1 0x4A = [0x1B, 0x5B] ++ (digits 1 ++ [0x4A]) from by simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq 1 0x4A (by decide) (by decide) (v := { u with pstate := .csi {} }) rfl hu rfl
      rfl (by decide)]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CSI 3 J` keeps every cell. -/
theorem ed3_cells {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) (j y : Nat) :
    (w.feed (csiNum 3 0x4A)).getCell j y = w.getCell j y := by
  obtain ⟨X, s, heq, hi, ha, hp, hgr, hc, -, hpen, -⟩ := ed3_feed_eq hg hu
  rw [heq, csiDispatch_ed3_eq X s hi ha hp]
  show
    (X.grid.getD y (blankRow X.cols X.pen)).getD j default =
      (w.grid.getD y (blankRow w.cols w.pen)).getD j default
  rw [hgr, hc, hpen]

/-- An erase of a whole row of the screen leaves it the blank row of the pen. -/
theorem getRow_eraseRowSpan_whole {v : Vt} {y b : Nat} (hsz : (v.getRow y).size = v.cols)
    (hb : v.cols ≤ b) (y' : Nat) :
    (v.eraseRowSpan y 0 b).getRow y' =
      if y' = y ∧ y < v.grid.size then blankRow v.cols v.pen else v.getRow y' := by
  have hR :
    (List.range (b - 0)).foldl (fun (r : Row) i => r.setIfInBounds (0 + i) (Cell.erased v.pen))
        (v.getRow y) =
      blankRow v.cols v.pen := by
    apply Array.ext
    · rw [size_foldl_set, hsz]
      simp [blankRow]
    · intro j hj1 hj2
      have hjc : j < v.cols := by simpa [blankRow] using hj2
      rw [← getD_lt' _ j default hj1, ← getD_lt' _ j default hj2, foldl_set_fwd, getD_blankRow,
        ite_eq_left ⟨Nat.zero_le _, by omega, by omega⟩, ite_eq_left hjc]
  rw [eraseRowSpan_eq, getRow_unpadAbove, hR, mend_narrow (narrow_blankRow _ _)]
  show
    (v.grid.setIfInBounds y (blankRow v.cols v.pen)).getD y' (blankRow v.cols v.pen) =
      if y' = y ∧ y < v.grid.size then blankRow v.cols v.pen
      else v.grid.getD y' (blankRow v.cols v.pen)
  exact getD_setIfInBounds' _ _ _ _ _

/-- An erase keeps the number of rows. -/
theorem eraseRowSpan_gridSize (v : Vt) (y a b : Nat) :
    (v.eraseRowSpan y a b).grid.size = v.grid.size := by
  rw [eraseRowSpan_eq, grid_unpadAbove]
  show (v.grid.setIfInBounds y _).size = v.grid.size
  simp only [Array.size_setIfInBounds]

/-- Erasing whole rows of the screen in a pen with the default background leaves them blank and
keeps the rows that were blank. -/
theorem clear_eraseRows {p : Pen} (hbg : p.bg = .default) :
    ∀ (l : List Nat) (u : Vt),
      u.pen = p →
        (∀ y', (u.getRow y').size = u.cols) →
        (∀ y ∈ l, y < u.grid.size) →
        ∀ y',
          (y' ∈ l ∨ Clear y' 0 u) → Clear y' 0 (l.foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) u)
  | [], u, _, _, _, y', h => by
    rcases h with h | h
    · simp at h
    · exact h
  | y :: l, u, hpen, hrs, hin, y', h => by
    show Clear y' 0 (l.foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) (u.eraseRowSpan y 0 u.cols))
    have hrow := getRow_eraseRowSpan_whole (v := u) (y := y) (b := u.cols) (hrs y) (Nat.le_refl _)
    have hpen' : (u.eraseRowSpan y 0 u.cols).pen = p := hpen
    have hsz' :
      ∀ y'', ((u.eraseRowSpan y 0 u.cols).getRow y'').size = (u.eraseRowSpan y 0 u.cols).cols := by
      intro y''
      rw [hrow y'', show (u.eraseRowSpan y 0 u.cols).cols = u.cols from rfl]
      split
      · simp [blankRow]
      · exact hrs y''
    have hin' : ∀ z ∈ l, z < (u.eraseRowSpan y 0 u.cols).grid.size := by
      intro z hz
      rw [eraseRowSpan_gridSize]
      exact hin z (List.mem_cons_of_mem y hz)
    have hclear : Clear y 0 (u.eraseRowSpan y 0 u.cols) := by
      intro j _
      show ((u.eraseRowSpan y 0 u.cols).getRow y).getD j default = {}
      rw [hrow y, ite_eq_left ⟨rfl, hin y (List.mem_cons.mpr (Or.inl rfl))⟩, getD_blankRow]
      split
      · rw [hpen]
        exact erased_default hbg
      · rfl
    have hor : y' ∈ l ∨ Clear y' 0 (u.eraseRowSpan y 0 u.cols) := by
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h
          exact Or.inr hclear
        · exact Or.inl h
      · by_cases hy : y' = y
        · subst hy
          exact Or.inr hclear
        · refine Or.inr fun j hj => ?_
          show ((u.eraseRowSpan y 0 u.cols).getRow y').getD j default = {}
          rw [hrow y', ite_eq_right (show ¬(y' = y ∧ y < u.grid.size) from fun hc => hy hc.1)]
          exact h j hj
    exact clear_eraseRows hbg l _ hpen' hsz' hin' y' hor

/-- `ED 1` from the last cell of the screen, in a pen with the default background, leaves every
row of the screen blank. -/
theorem clear_eraseScreen_one {X : Vt} (hbg : X.pen.bg = .default) (hx : X.cursor.x + 1 = X.cols)
    (hy : X.cursor.y + 1 = X.rows) (hgs : X.grid.size = X.rows)
    (hrs : ∀ y', (X.getRow y').size = X.cols) : ∀ y' < X.rows, Clear y' 0 (X.eraseScreen 1) := by
  intro y' hy'
  have hE :
    X.eraseScreen 1 =
      (List.range X.cursor.y).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols)
        (X.eraseRowSpan X.cursor.y 0 (X.cursor.x + 1)) :=
    rfl
  rw [hE]
  have hrow :=
    getRow_eraseRowSpan_whole (v := X) (y := X.cursor.y) (b := X.cursor.x + 1) (hrs X.cursor.y)
      (by omega)
  have hlast : Clear X.cursor.y 0 (X.eraseRowSpan X.cursor.y 0 (X.cursor.x + 1)) := by
    intro j _
    show ((X.eraseRowSpan X.cursor.y 0 (X.cursor.x + 1)).getRow X.cursor.y).getD j default = {}
    rw [hrow X.cursor.y, ite_eq_left ⟨rfl, by omega⟩, getD_blankRow]
    split
    · exact erased_default hbg
    · rfl
  refine
    clear_eraseRows hbg (List.range X.cursor.y) (X.eraseRowSpan X.cursor.y 0 (X.cursor.x + 1)) rfl
      ?_ ?_ y' ?_
  · intro y''
    rw [show (X.eraseRowSpan X.cursor.y 0 (X.cursor.x + 1)).cols = X.cols from rfl, hrow y'']
    split
    · simp [blankRow]
    · exact hrs y''
  · intro z hz
    rw [eraseRowSpan_gridSize]
    have := List.mem_range.mp hz
    omega
  · by_cases h : y' < X.cursor.y
    · exact Or.inl (List.mem_range.mpr h)
    · have h' : y' = X.cursor.y := by omega
      subst h'
      exact Or.inr hlast

/-- `CSI 1 J` from ground with the cursor on the last cell of the screen and a pen with the
default background leaves every row of the screen blank. -/
theorem ed1_clear {u : Vt} (hg : u.pstate = .ground) (hu : u.u8need = 0) (hbg : u.pen.bg = .default)
    (hx : u.cursor.x + 1 = u.cols) (hy : u.cursor.y + 1 = u.rows) (hgs : u.grid.size = u.rows)
    (hrs : ∀ y', (u.getRow y').size = u.cols) :
    ∀ y' < u.rows, Clear y' 0 (u.feed (csiNum 1 0x4A)) := by
  obtain ⟨X, s, heq, hi, ha, hp, hgr, hc, hr, hpen, hcur⟩ := ed1_feed_eq hg hu
  have hC :=
    clear_eraseScreen_one (X := X)
      (by
        rw [hpen]; exact hbg)
      (by
        rw [hcur, hc]; exact hx)
      (by
        rw [hcur, hr]; exact hy)
      (by
        rw [hgr, hr]; exact hgs)
      fun y' => (size_getRow_congr (v := X) (w := u) hgr hc y').trans (by rw [hrs y', hc])
  intro y' hy' j hj
  rw [heq, csiDispatch_ed1_eq X s hi ha hp]
  exact
    hC y'
      (by
        rw [hr]; exact hy')
      j hj

/-- `CUP 9999;9999` without origin mode puts the cursor on the last cell of a screen of at most
9999 columns and rows. -/
theorem moveTo_last (u : Vt) (hc1 : 1 ≤ u.cols) (hc : u.cols ≤ 9999) (hr1 : 1 ≤ u.rows)
    (hr : u.rows ≤ 9999) (ho : u.modes.origin = false) :
    (u.moveTo (9999 - 1) (9999 - 1)).cursor.x + 1 = u.cols ∧
      (u.moveTo (9999 - 1) (9999 - 1)).cursor.y + 1 = u.rows := by
  have hx : (u.moveTo (9999 - 1) (9999 - 1)).cursor.x = min (9999 - 1) (u.cols - 1) := rfl
  have hy : (u.moveTo (9999 - 1) (9999 - 1)).cursor.y = min (0 + (9999 - 1)) (u.rows - 1) := by
    show
      min ((if u.modes.origin then u.top else 0) + (9999 - 1))
          (if u.modes.origin then u.bot else u.rows - 1) =
        _
    rw [ho]
    rfl
  rw [hx, hy, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  constructor <;> omega

/-- **The clean slate leaves every row of the screen blank**, from any ground state without
origin mode of at most 1000 columns and rows. -/
theorem slate_blank {x : Vt} (hgood : Good x) (hrx : Renderable x) (hgx : x.pstate = .ground)
    (hux : x.u8need = 0) (ho : x.modes.origin = false) :
    ∀ y' < x.rows, Clear y' 0 (x.feed (csiNum 0 0x6D ++ cleanAnsi)) := by
  have hm :=
    moveTo_last
      ({ x with
          pen := {}, last := none } :
        Vt)
      hgood.colsPos
      (by
        show x.cols ≤ 9999
        have := hgood.colsLe
        omega)
      hgood.rowsPos
      (by
        show x.rows ≤ 9999
        have := hgood.rowsLe
        omega)
      ho
  have hy1 :
    x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48) =
      {
        Vt.moveTo
          { x with
            pen := {}, last := none }
          (9999 - 1) (9999 - 1) with
        last := none } := by
    rw [feed_append, sgr0_feed hgx hux,
      cup_feed_eq 9999 9999 (by decide) (by decide) (by decide) (by decide) (v :=
        ({ x with
            pen := {}, last := none } :
          Vt))
        hgx hux]
  have hren1 := renderable_feed hrx (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)
  obtain ⟨hgs1, -⟩ := hren1.main
  have hg1 : (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).pstate = .ground :=
    (congrArg (fun v : Vt => v.pstate) hy1).trans hgx
  have hu1 : (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).u8need = 0 :=
    (congrArg (fun v : Vt => v.u8need) hy1).trans hux
  have hpen1 : (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).pen.bg = .default :=
    (congrArg (fun v : Vt => v.pen.bg) hy1).trans rfl
  have hrows1 : (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).rows = x.rows :=
    (congrArg (fun v : Vt => v.rows) hy1).trans rfl
  have hx1 :
    (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).cursor.x + 1 =
      (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).cols := by
    rw [hy1]; exact hm.1
  have hyy1 :
    (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).cursor.y + 1 =
      (x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).rows := by
    rw [hy1]; exact hm.2
  have hC := ed1_clear hg1 hu1 hpen1 hx1 hyy1 hgs1 fun y' => (rowOk_getRow hren1 y').size
  have hf := fixes_sb_ed1 _ hg1 hu1
  have hsplit :
    x.feed (csiNum 0 0x6D ++ cleanAnsi) =
      ((x.feed (csiNum 0 0x6D ++ csiNum2 9999 9999 0x48)).feed (csiNum 1 0x4A)).feed
        (csiB ++ [0x48]) := by
    simp only [cleanAnsi, csiPlain, feed_append]
  rw [hsplit, home_feed_eq hf.1 hf.2.1]
  intro y' hy' j hj
  exact
    hC y'
      (by
        rw [hrows1]; exact hy')
      j hj

/-- **The paint's prefix leaves every row of the screen blank**: the prologue, `SGR 0` and the
clean slate, fed to a receiver of the session's dimensions. -/
theorem clean_blank (v w : Vt) (hgood : Good w) (hren : Renderable w) (hrows : w.rows = v.rows)
    (hua : w.u8acc = 0) (hun : w.u8need = 0) :
    ∀ y' < v.rows, Clear y' 0 (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi)) := by
  intro y' hy'
  rw [List.append_assoc, feed_append]
  have hd := dims_feed (prologueAnsi v) hgood
  have hx :=
    slate_blank (x := w.feed (prologueAnsi v)) (Good.feed _ hgood) (renderable_feed hren _)
      (prologue_grounds v w)
      (uaz_feed (prologueAnsi v)
          (fun b hb => ascii_paint_prefix v b (List.mem_append_left _ (List.mem_append_left _ hb)))
          hun hua).1
      (prologue_modes v w).2.2
  exact
    hx y'
      (by
        rw [← dims_snd (w.feed (prologueAnsi v)), hd, dims_snd, hrows]; exact hy')

/-! ### The composition: the receiver's ring IS the session's replayed history

`push_walk` ends the walk, and three things stand between it and a claim about the bytes
`restore` actually sends. The `ED 3` in front of it has to be crossed *carrying*
`paint_entry`'s conjuncts (`ed3_entry`) and the blank screen the clean slate left
(`clean_blank`, `ed3_cells`); the mode tail behind it has to be shown not to write history
(`sbTail_sb`), from the decoder the flush leaves idle, since a character pending at the tail's
`ESC` would print a U+FFFD and could scroll; and the room the walk demands has to come from the
**session**, not the receiver. -/

/-- The stage's mode tail writes no history: `4l`, `?6l` and `?7h` are three `setMode`s and
`sb_setMode` is blind to every mode number, the grid-swapping ones included. -/
theorem fixes_sb_sbTail :
    Fixes (fun v : Vt => v.sb) (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true) :=
  ((fixes_csiNum psBlind_sb 4 0x6C (by decide) (by decide) sb_csiDispatch_rm).append
        (fixes_sb_modeSet 6 false)).append
    (fixes_sb_modeSet 7 true)

/-- **The mode tail leaves the ring alone.** The state the tail is fed is the one the paint and
the flush left, ground, and with no character pending, since the flush ends in a line feed. That
is a second, independent reason the fourteen mode bytes must stay contiguous at the end of the
stage: `Modes.lean` needs the shape for `insert`/`wrap`/`origin`, and the ring needs it here. -/
theorem sbTail_sb {y : Vt} (hg : y.pstate = .ground) (hu : y.u8need = 0) :
    (y.feed (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)).sb = y.sb :=
  (fixes_sb_sbTail y hg hu).2.2

/-- **The walk's entry state, across the `ED 3`.** `paint_entry` stops one sequence short of
where `push_walk` starts; this is the joint. Thirteen of the fourteen outputs restate
`paint_entry`'s own conjuncts across one `CSI 3 J`, and twelve of those are carried by families
that are generic in the `ED` parameter and therefore free at `n = 3`: the sticky bundle by
`smap_id_ed` (region, both charsets, which screen), the three modes by `mmap_id_ed` (whose
`modes_eraseScreen` is what makes an `ED` a mode no-op), the dimensions by `dims_feed`, and the
parser plus the pending count by `ed3_empties` itself. `u8acc` is the thirteenth and the one
re-derived rather than carried: `CSI 3 J` is four ASCII bytes, so `uaz_feed` closes it.

The fourteenth output is `sb = {}`, and it is why the byte is in the emitter at all. **`ED 3`
is load-bearing, not cosmetic.** Drop it and `push_walk`'s conclusion stays
`w.sb.toList ++ (sbRows v).toList` — a second attach stacks a second copy of the history — and
worse, *neither* ring hypothesis the walk needs is then available: `Good` bounds `sb.size` and
says nothing whatever about `sb.start`, because `Ring` ties the two by no invariant and `Good`
adds no field for it. Nothing else in the repo produces `sb.start = 0` for a receiver that is
merely `Good`; the only other route is `Vt.init`'s default, which would restrict the claim to a
receiver nobody has typed into yet.

No `Renderable` hypothesis: `push_walk` takes that directly and derives the row shapes from its
`.main`, so restating `grid.size`/`rlens` here would be two conjuncts nothing reads. -/
theorem ed3_entry {u v : Vt} (hgood : Good u) (hcols : u.cols = v.cols) (hrows : u.rows = v.rows)
    (htop : u.top = 0) (hbot : u.bot = v.rows - 1) (hg : u.pstate = .ground) (hun : u.u8need = 0)
    (hua : u.u8acc = 0) (hins : u.modes.insert = false) (hwrap : u.modes.wrap = true)
    (horg : u.modes.origin = false) (hg0 : u.g0Line = false) (hg1 : u.g1Line = false)
    (halt : u.altGrid = none) :
    let y := u.feed (csiNum 3 0x4A)
    y.cols = v.cols ∧
      y.rows = v.rows ∧
      y.top = 0 ∧
      y.bot = v.rows - 1 ∧
      y.pstate = .ground ∧
      y.u8need = 0 ∧
      y.u8acc = 0 ∧
      y.modes.insert = false ∧
      y.modes.wrap = true ∧
      y.modes.origin = false ∧
      y.g0Line = false ∧ y.g1Line = false ∧ y.altGrid = none ∧ y.sb = ({} : Ring) := by
  intro y
  obtain ⟨hsb, hyg, hyun⟩ := ed3_empties u hg hun
  have hstick : stick y = stick u := by
    show stick (u.feed (csiNum 3 0x4A)) = stick u
    rw [(smap_id_ed 3 u hg).2, id_eq]
  have hmodes : y.modes = u.modes := by
    show (u.feed (csiNum 3 0x4A)).modes = u.modes
    rw [(mmap_id_ed 3 u hg hun).2.2, id_eq]
  have hd : dims y = dims u := dims_feed _ hgood
  have hyua : y.u8acc = 0 := (uaz_feed (csiNum 3 0x4A) (ascii_csiNum 3 0x4A (by decide)) hun hua).2
  have hyins : y.modes.insert = false := by
    rw [hmodes]; exact hins
  have hywrap : y.modes.wrap = true := by
    rw [hmodes]; exact hwrap
  have hyorg : y.modes.origin = false := by
    rw [hmodes]; exact horg
  refine ⟨?_, ?_, ?_, ?_, hyg, hyun, hyua, hyins, hywrap, hyorg, ?_, ?_, ?_, hsb⟩
  · rw [← dims_fst y, hd, dims_fst]; exact hcols
  · rw [← dims_snd y, hd, dims_snd]; exact hrows
  · rw [← stick_top y, hstick, stick_top]; exact htop
  · rw [← stick_bot y, hstick, stick_bot]; exact hbot
  · rw [← stick_g0 y, hstick, stick_g0]; exact hg0
  · rw [← stick_g1 y, hstick, stick_g1]; exact hg1
  · have hns : y.altGrid.isSome = false := by
      rw [← stick_alt y, hstick, stick_alt, halt]; rfl
    exact
      Option.not_isSome_iff_eq_none.mp
        (by
          rw [hns]; simp)

/-- **The history stage, from the paint's entry state: the receiver's ring becomes the
session's replayed history.** The ring counterpart of `scrollback_entry`, on the same entry
hypotheses, and it answers the question that one deliberately does not: `scrollback_entry`
proves the *screen* conjuncts survive the stage, this proves what the stage *did*.

**`Good v` is the hypothesis `Good u` cannot substitute for**, because the two bound different
rings. `push_walk`'s `hroom` is `receiver.sb.size + (sbRows v).size ≤ sbCap`; the `ED 3` makes
the first summand zero, so what is left to bound is `(sbRows v).size` — a fact about the
**session's** history. `sbRows_size_le` reduces it to `v.sb.size ≤ sbCap`, which is `Good.sbLe`
at `v`. `hgood : Good u` gives `u.sb.size ≤ sbCap`, about the receiver, and the receiver's ring
is precisely the thing the `ED 3` just emptied — it is the summand that is already zero. Only
`.sbLe` of `Good v` is consumed here, so the honest weakest form of this hypothesis is
`v.sb.size ≤ sbCap`; `Good v` is kept because every caller has it and reachability supplies
it. -/
theorem scrollback_sb {u v : Vt} (hgood : Good u) (hren : Renderable u) (hgv : Good v)
    (hcols : u.cols = v.cols) (hrows : u.rows = v.rows) (htop : u.top = 0)
    (hbot : u.bot = v.rows - 1) (hg : u.pstate = .ground) (hun : u.u8need = 0) (hua : u.u8acc = 0)
    (hins : u.modes.insert = false) (hwrap : u.modes.wrap = true) (horg : u.modes.origin = false)
    (hg0 : u.g0Line = false) (hg1 : u.g1Line = false) (halt : u.altGrid = none)
    (hblank : ∀ y', y' < v.rows → Clear y' 0 u) (hne : (sbRows v).isEmpty = false) :
    (u.feed (scrollbackAnsi v)).sb.toList = (sbRows v).toList ∧
      counts (u.feed (scrollbackAnsi v)) = (u.pushed + (sbRows v).size, u.taken, u.erased + 1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, fsb⟩ :=
    ed3_entry hgood hcols hrows htop hbot hg hun hua hins hwrap horg hg0 hg1 halt
  have hsplit :
    scrollbackAnsi v =
      csiNum 3 0x4A ++
        ((csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {}) ++
            (List.replicate (v.rows - 1) crlfB).flatten) ++
          (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true)) := by
    unfold scrollbackAnsi
    rw [ite_eq_right (show ¬((sbRows v).isEmpty = true) from by simp [hne])]
    simp only [List.append_assoc]
  have hchain :
    u.feed (scrollbackAnsi v) =
      ((u.feed (csiNum 3 0x4A)).feed
            (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {}) ++
              (List.replicate (v.rows - 1) crlfB).flatten)).feed
        (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true) := by
    rw [hsplit]
    simp only [feed_append]
  have hroom : (u.feed (csiNum 3 0x4A)).sb.size + (sbRows v).size ≤ sbCap := by
    have h1 := sbRows_size_le v
    have h2 := hgv.sbLe
    rw [fsb, show ({} : Ring).size = 0 from rfl]
    omega
  have hblank' : ∀ y', y' < v.rows → Clear y' 0 (u.feed (csiNum 3 0x4A)) := fun y' hy' j hj => by
    rw [ed3_cells hg hun j y']
    exact hblank y' hy' j hj
  obtain ⟨hwalk, hzg, hzu, hzc⟩ :=
    push_walk v (u.feed (csiNum 3 0x4A)) (Good.feed _ hgood) (renderable_feed hren _) f1 f2 f13 f3
      f4 f5 f6 f7 f8 f9 f10 f11 f12 (by rw [fsb]) hroom hblank'
  obtain ⟨e1, e2, e3⟩ := counts_eq (ed3_counts u hg hun)
  rw [hchain]
  refine ⟨?_, ?_⟩
  · rw [sbTail_sb hzg hzu, hwalk, fsb]
    rfl
  · rw [(fixes_counts_sbTail _ hzg hzu).2.2, hzc, e1, e2, e3]

/-- **The guarded branch.** With nothing to replay the stage *is* the fourteen mode bytes, so the
receiver keeps the history it arrived with. That is the user-facing half of the guard rather
than a weaker version of `scrollback_sb`: an unconditional `ED 3` would wipe the scrollback of
any window a session is attached in, including the common case of a session with nothing to
put there. -/
theorem scrollback_sb_empty {u v : Vt} (hg : u.pstate = .ground) (hu : u.u8need = 0)
    (hne : (sbRows v).isEmpty = true) : (u.feed (scrollbackAnsi v)).sb = u.sb := by
  rw [show scrollbackAnsi v = csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true from by
      unfold scrollbackAnsi
      rw [ite_eq_left hne]
      simp]
  exact sbTail_sb hg hu

/-- **The ring, after the establishing prefix and the history stage.** For **any**
`Good`/`Renderable` receiver of the session's dimensions — including one that arrives with a
history of its own, which the `ED 3` discards rather than stacks onto.

**No `v.rows < 65535`.** `DECSTBM`'s parameter cap is what wants it, and wherever `Good w` and
`hrows` are already present it is *derivable*: `Good.rowsLe` caps `w.rows` at 1000 and `hrows`
transports that to `v.rows`. A stated binder would claim this theorem needs a bound the
receiver's own `Good` supplies, so it is discharged inline instead. `prologue_sticky` — the one
place the bound is actually consumed — does the same, so no theorem in the `paint_entry` chain
states it any more. -/
theorem restore_sb_stage (v w : Vt) (hgood : Good w) (hren : Renderable w) (hgv : Good v)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (hne : (sbRows v).isEmpty = false) :
    (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb.toList =
      (sbRows v).toList := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -, -, e15, -⟩ :=
    paint_entry v w hgood hren hcols hrows hua hun
  rw [feed_append]
  exact
    (scrollback_sb (Good.feed _ hgood) (renderable_feed hren _) hgv e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
        e11 e12 e15 (clean_blank v w hgood hren hrows hua hun) hne).1

/-- **The history stage counts one erasure and a push for each row it replays**, after the
establishing prefix, which counts nothing, for a receiver fed it between sequences. -/
theorem restore_counts_stage (v w : Vt) (hgood : Good w) (hren : Renderable w) (hgv : Good v)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (hg : w.pstate = .ground) (hne : (sbRows v).isEmpty = false) :
    counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) =
      (w.pushed + (sbRows v).size, w.taken, w.erased + 1) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -, -, e15, -⟩ :=
    paint_entry v w hgood hren hcols hrows hua hun
  obtain ⟨p1, p2, p3⟩ := counts_eq (fixes_counts_paint_prefix v w hg hun).2.2
  rw [feed_append,
    (scrollback_sb (Good.feed _ hgood) (renderable_feed hren _) hgv e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
        e11 e12 e15 (clean_blank v w hgood hren hrows hua hun) hne).2,
    p1, p2, p3]

/-! ### Nothing after the stage touches what it built

The full tail combines control-sequence frames with the saved and active
existing-cell reprints. `restore_grid_of_paint` carries the canonical paint
context into those reprints; its ring counterpart does the same below. The screen
paint establishes the grid while preserving the history built by the earlier stage. -/

/-- The ring claim follows from the paint's canonical receiver and exact grid.
The two margin reprints keep the ring's rows where they are by complete-state equations; the
intervening control sequences preserve the ring independently of cell contents, and
none of them pushes a row or erases the history: the counts are those the history stage left. -/
theorem restore_sb_of_paint (v w : Vt) (hgood : Good w) (hren : Renderable w)
    (hcols : w.cols = v.cols) (hrows : w.rows = v.rows) (hua : w.u8acc = 0) (hun : w.u8need = 0)
    (hps :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).pstate = .ground)
    (hn : (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).u8need = 0)
    (hsb :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).sb.Like
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb)
    (hcnt :
      counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)) =
        counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)))
    (hgrid : (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).grid = v.grid)
    (hins :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).modes.insert = false)
    (hwrap :
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)).modes.wrap = true)
    (hland :
      outsideRegion v = true →
        Good v ∧
          (w.feed (restoreBody v ++ cursorAnsi v)).altGrid.isSome = v.altGrid.isSome ∧
          (anchorFrom v (w.feed (restoreBody v ++ cursorAnsi v))).cur.y = (anchorSlot v).cur.y) :
    (w.feed (restore v)).sb.Like
        (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb ∧
      counts (w.feed (restore v)) =
        counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) := by
  let u := w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v)
  obtain ⟨uc, ur, ut, ub, u0, u1, uo⟩ := restore_paint_canonical v w hgood hren hcols hrows hua hun
  have ua : u.u8acc = 0 := u8Ok_feed _ (fun _ => hua) hn
  have hf :=
    pending_tail_frames v u (Good.feed _ hgood) (renderable_feed hren _) uc ur hgrid ut ub u0 u1
      hins hwrap uo hps hn ua
  let a := u.feed (savedAnsi v)
  let c :=
    a.feed
      (regionAnsi v ++ tabsAnsi v ++ titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++ penSgr v.pen ++
        cursorAnsi v)
  have hc :=
    ((((((fixes_sb_regionAnsi v).append (fixes_sb_tabsAnsi v)).append (fixes_sb_titleAnsi v)).append
                  (fixes_sb_modesAnsi v)).append
              (fixes_sb_charsetAnsi v)).append
          (fixes_penSgr psBlind_sb v.pen sb_csiDispatch_sgr)).append
      (fixes_sb_cursorAnsi v) a hf.1 hf.2.1
  have hl :
    outsideRegion v = true →
      Good v ∧
        c.altGrid.isSome = v.altGrid.isSome ∧ (anchorFrom v c).cur.y = (anchorSlot v).cur.y := by
    simpa only [restoreBody, u, a, c, feed_append] using hland
  have hcc :=
    ((((((fixes_counts_regionAnsi v).append (fixes_counts_tabsAnsi v)).append
                      (fixes_counts_titleAnsi v)).append
                  (fixes_counts_modesAnsi v)).append
              (fixes_counts_charsetAnsi v)).append
          (fixes_penSgr psBlind_counts v.pen counts_csiDispatch_sgr)).append
      (fixes_counts_cursorAnsi v) a hf.1 hf.2.1
  have he :
    (c.feed (cursorPendingAnsi v)).sb.Like
      (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)).sb :=
    (hf.2.2.2.2.2.2.2 hl).2.1.trans ((Ring.Like.of_eq hc.2.2).trans (hf.2.2.2.1.trans hsb))
  have hec :
    counts (c.feed (cursorPendingAnsi v)) =
      counts (w.feed (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ scrollbackAnsi v)) :=
    (hf.2.2.2.2.2.2.2 hl).2.2.trans (hcc.2.2.trans (hf.2.2.2.2.1.trans hcnt))
  constructor
  · simpa only [restore_split, u, a, c, feed_append] using he
  · simpa only [restore_split, u, a, c, feed_append] using hec

/-- A terminal two columns wide whose one history row is `A` and a blank replays that row. -/
theorem sbRows_A (v : Vt) (e : End) (hsb : v.sb.toList = [#[{ base := 'A' }, {}]])
    (hends : v.sb.endsList = [e]) (hcols : v.cols = 2) : sbRows v = #[#[{ base := 'A' }, {}]] := by
  have hfit : fitRow #[{ base := 'A' }, {}] 2 = #[{ base := 'A' }, {}] := by
    unfold fitRow
    have hcells :
      (Array.range 2).map (fun i => cellFit (Row.at #[{ base := 'A' }, {}] i)) =
        #[{ base := 'A' }, {}] := by
      apply Array.ext'
      rw [Array.toList_map, Array.toList_range]
      rfl
    rw [hcells]
    rfl
  have hcost : sbRowCost #[{ base := 'A' }, {}] e ≤ sbReplayBytes := by cases e <;> decide +kernel
  unfold sbRows sbLines Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.historyEnds
  rw [hsb, hends, hcols]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.zip_cons_cons,
    List.zip_nil_left, sbTake, hfit, hcost, ite_true, List.map_cons, List.map_nil]

/-- A repaint of a fresh two-column, one-row terminal that printed `A` and a line feed carries
the history row `A`. -/
theorem sbRows_observed : sbRows ((Vt.init 2 1).feed [0x41, 0x0A]) = #[#[{ base := 'A' }, {}]] :=
  sbRows_A _ .hard (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A repaint of a fresh two-column, one-row terminal that printed `A`, a space and `B` carries the
history row `A` and the space, which wrapped. -/
theorem sbRows_wrapped :
    sbRows ((Vt.init 2 1).feed [0x41, 0x20, 0x42]) = #[#[{ base := 'A' }, {}]] :=
  sbRows_A _ .soft (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A repaint of a fresh two-column, one-row terminal that printed `A` and a wide character
carries the history row `A` and the pad the wide character left. -/
theorem sbRows_padded :
    sbRows ((Vt.init 2 1).feed [0x41, 0xE4, 0xB8, 0xAD]) = #[#[{ base := 'A' }, {}]] :=
  sbRows_A _ .padded (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Terminal.Render
