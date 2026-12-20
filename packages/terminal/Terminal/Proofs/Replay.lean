module

public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Render
public import Terminal.Proofs.Vt -- shake: keep (re-exports `observe_append` to plain importers)
import Terminal.CoreSpec
import all Terminal.CoreCode.Replay
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.Row
import all Terminal.Proofs.Render.Scrollback

/-! A replay cursor denotes the exact remaining renderer stream. These
definitions are proof observations, never runtime allocations. -/

namespace Terminal.Replay

open Terminal.Vt

def partBytes : Part → Render.Bytes
  | .bytes bytes => bytes
  | .rows rows pen => Render.joinCRLF (Render.rowsAnsi rows pen)
  | .text text => Render.utf8s text.copy.toList
  | .walk lead after newest cols push _ _ =>
    lead ++ hist (select cols Render.sbReplayBytes newest []) push after

def partsBytes (parts : List Part) : Render.Bytes := parts.flatMap partBytes

def remaining (p : Plan) : Render.Bytes := p.pending ++ partsBytes p.parts

/-- `bytesOnto`'s loop: the first `i` bytes, then `acc`. -/
theorem bytesOnto_go (b : ByteArray) :
    ∀ (i : Nat) (h : i ≤ b.size) (acc : Render.Bytes),
      bytesOnto.go b i h acc = b.data.toList.take i ++ acc
  | 0, _, acc => by simp [bytesOnto.go]
  | i + 1, h, acc => by
    rw [bytesOnto.go, bytesOnto_go b i _ _]
    have hi : i < b.data.toList.length := by
      simp only [Array.length_toList]; exact h
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp [List.append_assoc, ByteArray.getElem_eq_getElem_data]

theorem bytesOnto_eq (b : ByteArray) (tail : Render.Bytes) :
    bytesOnto b tail = b.data.toList ++ tail := by
  unfold bytesOnto
  rw [bytesOnto_go,
    List.take_of_length_le (l := b.data.toList) (i := b.size) (Nat.le_of_eq Array.length_toList)]

theorem bytesOnto_toByteArray (l tail : Render.Bytes) :
    bytesOnto l.toByteArray tail = l ++ tail := by rw [bytesOnto_eq, List.toList_data_toByteArray]

/-- A row's paint from any pen is the optional SGR of its first cell that paints, then the rest
of its paint from that cell's pen. -/
theorem foldl_rowSlot_lead :
    ∀ (cs : List Cell) (p : Pen),
      cs.foldl Render.rowSlot ([], p) =
        match cs.find? (fun c => c.width != 0) with
        | none => ([], p)
        | some c =>
          ((if c.pen == p then [] else Render.penSgr c.pen) ++
              (cs.foldl Render.rowSlot ([], c.pen)).1,
            (cs.foldl Render.rowSlot ([], c.pen)).2)
  | [], p => rfl
  | c :: cs, p => by
    by_cases hw : c.width = 0
    · have hf : (c :: cs).find? (fun c => c.width != 0) = cs.find? (fun c => c.width != 0) := by
        simp [hw]
      rw [hf, List.foldl_cons, Render.rowSlot_eq_shadow c [] p hw, foldl_rowSlot_lead cs p]
      split
      · rfl
      · rename_i d _
        rw [List.foldl_cons, Render.rowSlot_eq_shadow c [] d.pen hw]
    · have hf : (c :: cs).find? (fun c => c.width != 0) = some c := by simp [hw]
      rw [hf]
      simp only [List.foldl_cons]
      rw [Render.rowSlot_eq_nonzero [] p c hw, Render.rowSlot_eq_nonzero [] c.pen c hw]
      obtain ⟨h1, h2⟩ :=
        Render.rowSlot_fold_split cs
          ((if c.pen == p then [] else [] ++ Render.penSgr c.pen) ++ Render.cellText c) c.pen
      obtain ⟨h3, h4⟩ :=
        Render.rowSlot_fold_split cs
          ((if c.pen == c.pen then [] else [] ++ Render.penSgr c.pen) ++ Render.cellText c) c.pen
      ext
      · rw [h1, h3]; simp [List.append_assoc]
      · rw [h2, h4]

theorem rowAnsi_lead (f : Row) (p : Pen) :
    Render.rowAnsi f p =
      match f.find? (fun c => c.width != 0) with
      | none => ([], p)
      | some c =>
        ((if c.pen == p then [] else Render.penSgr c.pen) ++ (Render.rowAnsi f c.pen).1,
          (Render.rowAnsi f c.pen).2) := by
  unfold Render.rowAnsi
  simp only [← Array.foldl_toList, ← Array.find?_toList]
  exact foldl_rowSlot_lead f.toList p

/-- The first cell of `withHeld f` that paints is in the pen of `f`'s first: a held cell becomes a
blank of one column in its own pen, and the blank of its shadow follows it. -/
theorem find?_withHeld (f : Row) :
    ((Render.withHeld f).find? (fun c => c.width != 0)).map Cell.pen =
      (f.find? (fun c => c.width != 0)).map Cell.pen := by
  have hsz := Render.size_withHeld f
  have hwf :
    ∀ j (hj : j < (Render.withHeld f).size), (Render.withHeld f)[j] = (Render.withHeld f).at j :=
    fun j hj => (Render.getD_lt' _ j default hj).symm
  have hff : ∀ j (hj : j < f.size), f[j] = f.at j := fun j hj =>
    (Render.getD_lt' _ j default hj).symm
  have hkept : ∀ j, (∀ k, k ≤ j → (f.at k).width = 0) → (Render.withHeld f).at j = f.at j := by
    intro j hz
    apply Render.at_withHeld_of_false
    rw [Render.heldBack_of_width (row := f) (x := j)
        (by
          rw [hz j (Nat.le_refl j)]; decide)]
    cases j with
    | zero => rfl
    | succ
      k =>
      rw [Nat.add_sub_cancel,
        Render.heldBack_of_width (row := f) (x := k)
          (by
            rw [hz k (by omega)]; decide)]
      rfl
  cases hf : f.find? (fun c => c.width != 0) with
  | none =>
    have hz : ∀ k, k < f.size → (f.at k).width = 0 := by
      intro k hk
      have := Array.find?_eq_none.mp hf _ (Array.getElem_mem hk)
      rw [hff k hk] at this
      simpa using this
    have hW : (Render.withHeld f).find? (fun c => c.width != 0) = none := by
      rw [Array.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      have hj' : j < f.size := by
        rw [← hsz]; exact hj
      rw [hwf j hj, hkept j fun k hk => hz k (by omega)]
      simp [hz j hj']
    rw [hW]
  | some c =>
    obtain ⟨hc, i, hi, hfi, hbefore⟩ := Array.find?_eq_some_iff_getElem.mp hf
    have hi' : i < (Render.withHeld f).size := by
      rw [hsz]; exact hi
    have hz : ∀ k, k < i → (f.at k).width = 0 := by
      intro k hk
      have := hbefore k hk
      rw [hff k (by omega)] at this
      simpa using this
    have hpen : ((Render.withHeld f).at i).pen = c.pen := by
      rw [Render.at_withHeld hi, ← hfi, hff i hi]
      split <;> rfl
    have hfind :
      (Render.withHeld f).find? (fun c => c.width != 0) = some ((Render.withHeld f).at i) := by
      rw [Array.find?_eq_some_iff_getElem]
      refine ⟨?_, i, hi', hwf i hi', fun j hj => ?_⟩
      · rw [Render.at_withHeld hi]
        split
        · rfl
        · rw [← hff i hi, hfi]; exact hc
      · rw [hwf j (by omega), hkept j fun k hk => hz k (by omega)]
        simp [hz j hj]
    rw [hfind]
    simp [hpen]

/-- A row's paint, held cells included, from any pen is the optional SGR of its first cell that
paints, then the rest of its paint from that cell's pen (`rowAnsi_lead`, `find?_withHeld`). -/
theorem rowPaint_lead (f : Row) (p : Pen) :
    Render.rowPaint f p =
      match f.find? (fun c => c.width != 0) with
      | none => ([], p)
      | some c =>
        ((if c.pen == p then [] else Render.penSgr c.pen) ++ (Render.rowPaint f c.pen).1,
          (Render.rowPaint f c.pen).2) := by
  have hw := find?_withHeld f
  have hl := rowAnsi_lead (Render.withHeld f) p
  cases hf : f.find? (fun c => c.width != 0) with
  | none =>
    rw [hf] at hw
    have hW : (Render.withHeld f).find? (fun c => c.width != 0) = none := by
      cases h : (Render.withHeld f).find? (fun c => c.width != 0)
      · rfl
      · rw [h] at hw; exact absurd hw (by simp)
    rw [hW] at hl
    have hnone : ∀ x, x < f.size → Render.heldBack f x = false := by
      intro x hx
      apply Render.heldBack_of_width
      have := Array.find?_eq_none.mp hf _ (Array.getElem_mem hx)
      have h0 : f[x].width = 0 := by simpa using this
      rw [show f.at x = f[x] from Render.getD_lt' f x default hx, h0]; decide
    show Render.rowPaint f p = ([], p)
    ext
    · simp only [Render.rowPaint_fst, hl, Render.heldAnsi_of_none hnone, List.nil_append]
    · simp only [Render.rowPaint_snd, hl, Render.heldAnsi_of_none hnone]
  | some c =>
    rw [hf] at hw
    cases hW : (Render.withHeld f).find? (fun c => c.width != 0) with
    | none =>
      rw [hW] at hw; exact absurd hw (by simp)
    | some c' =>
      rw [hW] at hw hl
      have hpen : c'.pen = c.pen := by simpa using hw
      have hl' :
        Render.rowAnsi (Render.withHeld f) p =
          ((if c.pen == p then [] else Render.penSgr c.pen) ++
              (Render.rowAnsi (Render.withHeld f) c.pen).1,
            (Render.rowAnsi (Render.withHeld f) c.pen).2) := by
        rw [hl, ← hpen]
      show
        Render.rowPaint f p =
          ((if c.pen == p then [] else Render.penSgr c.pen) ++ (Render.rowPaint f c.pen).1,
            (Render.rowPaint f c.pen).2)
      ext
      · rw [Render.rowPaint_fst, Render.rowPaint_fst, hl']
        simp only [List.append_assoc]
      · rw [Render.rowPaint_snd, Render.rowPaint_snd, hl']

theorem trimmed_eq (row : Row) (e : End) : trimmed row e = Render.written row e := by
  unfold trimmed Render.written
  rfl

theorem after_ofFitted (f : Row) (e : End) (pen : Pen) :
    (Paint.ofFitted f e).after pen = (Render.rowPaint (Render.written f e) pen).2 := by
  simp only [Paint.ofFitted, trimmed_eq]
  generalize Render.written f e = w
  rw [rowPaint_lead w pen]
  cases w.find? (fun c => c.width != 0) <;> simp [Paint.after]

theorem next_ofFitted (f : Row) (e : End) (pen : Pen) :
    (Paint.ofFitted f e).next pen =
      if (Render.rowPaint (Render.written f e) pen).2.bg = .default then
        (Render.rowPaint (Render.written f e) pen).2
      else {} := by
  unfold Paint.next
  rw [after_ofFitted]

theorem onto_ofFitted (f : Row) (e : End) (pen : Pen) (tail : Render.Bytes) :
    (Paint.ofFitted f e).onto pen tail =
      (Render.rowPaint (Render.written f e) pen).1 ++
        ((if (Render.rowPaint (Render.written f e) pen).2.bg = .default then []
          else [0x1B, 0x5B, 0x30, 0x6D]) ++
          (0x0D :: 0x0A :: tail)) := by
  have hend :
    (if ((Paint.ofFitted f e).after pen).bg = .default then (0x0D :: 0x0A :: tail : Render.Bytes)
      else Render.csiNum 0 0x6D ++ 0x0D :: 0x0A :: tail) =
      (if (Render.rowPaint (Render.written f e) pen).2.bg = .default then []
        else [0x1B, 0x5B, 0x30, 0x6D]) ++
        (0x0D :: 0x0A :: tail) := by
    rw [after_ofFitted, Render.sgr0_eq]
    split <;> rfl
  unfold Paint.onto
  rw [hend]
  generalize
    (if (Render.rowPaint (Render.written f e) pen).2.bg = .default then []
      else [0x1B, 0x5B, 0x30, 0x6D]) ++
      (0x0D :: 0x0A :: tail) =
    T
  simp only [Paint.ofFitted, trimmed_eq]
  generalize Render.written f e = w
  rw [rowPaint_lead w pen]
  cases w.find? (fun c => c.width != 0) <;> simp [bytesOnto_toByteArray]

theorem cost_ofFitted (f : Row) (e : End) : (Paint.ofFitted f e).cost = Render.sbRowCost f e := by
  unfold Render.sbRowCost
  simp only [Paint.ofFitted, trimmed_eq]
  generalize Render.written f e = w
  rw [rowPaint_lead w {}]
  cases w.find? (fun c => c.width != 0) with
  | none => rfl
  | some c => by_cases hc : c.pen = ({} : Pen) <;> simp [hc]

theorem fitList_eq (row : Row) (cols : Nat) : fitList row cols = fitRow row cols := by
  rw [fitList_eq_fitArr]
  rfl

theorem select_eq (cols : Nat) :
    ∀ (left : Nat) (rows : List (Row × End)) (acc : List Paint),
      select cols left rows acc =
        ((Render.sbTake cols left rows).map fun l => Paint.ofFitted l.1 l.2).reverse ++ acc
  | _, [], acc => by simp [select, Render.sbTake]
  | left, (row, e) :: rows, acc => by
    simp only [select, Render.sbTake, Paint.of, fitList_eq, cost_ofFitted]
    split
    · rw [select_eq cols _ rows _]
      simp [List.reverse_cons, List.append_assoc]
    · simp

theorem paintsOnto_map :
    ∀ (ls : List (Row × End)) (pen : Pen) (tail : Render.Bytes),
      paintsOnto (ls.map fun l => Paint.ofFitted l.1 l.2) pen tail =
        Render.historyLines Render.rowPaint ls pen ++ tail
  | [], pen, tail => by simp [paintsOnto, Render.historyLines]
  | (f, e) :: ls, pen, tail => by
    simp only [List.map_cons, paintsOnto]
    rw [next_ofFitted, paintsOnto_map ls, onto_ofFitted]
    simp only [Render.historyLines, List.append_assoc, List.cons_append, List.nil_append]

theorem hist_ne (ps : List Paint) (h : ps ≠ []) (push : Nat) (tail : Render.Bytes) :
    hist ps push tail =
      Render.csiNum 3 0x4A ++
        (Render.csiNum 0 0x6D ++
          (Render.csiB ++ [0x48] ++
            paintsOnto ps {} ((List.replicate (push - 1) Render.crlfB).flatten ++ tail))) := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p ps => rfl

/-- The history a repaint walks to is the history stage's lines and their push, then what follows
it. -/
theorem walk_bytes (v : Vt) (after : Render.Bytes) :
    hist (select v.cols Render.sbReplayBytes (v.scrollback.reverse.zip v.historyEnds.reverse) [])
        v.rows after =
      (if (Render.sbRows v).isEmpty then []
        else
          Render.csiNum 3 0x4A ++
            (Render.csiNum 0 0x6D ++
              (Render.csiB ++ [0x48] ++
                Render.historyLines Render.rowPaint (Render.sbLines v) {})) ++
            (List.replicate (v.rows - 1) Render.crlfB).flatten) ++
        after := by
  rw [select_eq, List.append_nil, ← List.map_reverse]
  unfold Render.sbRows Render.sbLines
  generalize
    (Render.sbTake v.cols Render.sbReplayBytes
        (v.scrollback.reverse.zip v.historyEnds.reverse)).reverse =
    ls
  cases ls with
  | nil => simp [hist]
  | cons l ls =>
    rw [hist_ne _ (by simp), paintsOnto_map]
    simp [List.append_assoc]

/-- The snapshot cursor denotes the same stream as the complete renderer,
including both screens, inherited row pens, separators and final controls, between the
brackets of one synchronized update. -/
theorem start_faithful (v : Vt) : remaining (start v) = Render.synced v := by
  unfold start remaining partsBytes Render.synced Render.restore Render.restoreBody
    Render.screensAnsi Render.keptAnsi
  cases v.altGrid with
  | none =>
    simp [-scrollback_eq, partBytes, walk_bytes, Render.scrollbackAnsi, Render.gridAnsi_eq,
      Render.titleAnsi, List.append_assoc]
  | some saved =>
    rcases saved with ⟨grid, cur, pen⟩
    simp [-scrollback_eq, partBytes, walk_bytes, Render.scrollbackAnsi, Render.gridAnsi_eq,
      Render.titleAnsi, List.append_assoc]

theorem text_uncons (text : String.Slice) :
    partBytes (.text text) =
      Render.utf8s (text.take 4096).copy.toList ++ partBytes (.text (text.drop 4096)) := by
  simp only [partBytes, String.Slice.toList_copy_take, String.Slice.toList_copy_drop]
  unfold Render.utf8s
  rw [← List.flatMap_append, List.take_append_drop]

theorem rows_uncons (row : Row) (rows : List Row) (pen : Pen) :
    partBytes (.rows (row :: rows) pen) =
      (Render.rowPaint row pen).1 ++ (if rows.isEmpty then [] else [0x0D, 0x0A]) ++
        partBytes (.rows rows (Render.rowPaint row pen).2) := by
  cases rows <;> simp [partBytes, Render.rowsAnsi, Render.joinCRLF, List.append_assoc]

/-- Every emitted piece is precisely a prefix, and the new cursor is precisely
the suffix. This also covers zero-byte transitions between stages. -/
theorem next_faithful {budget : Nat} {p q : Plan} {bytes : Render.Bytes}
    (h : next budget p = some (bytes, q)) : remaining p = bytes ++ remaining q := by
  revert h
  fun_cases next budget p
  all_goals
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · simp [remaining, ← List.append_assoc, List.take_append_drop]
  · simp [remaining, partsBytes, partBytes, *]
  · simp [remaining, partsBytes, partBytes, String.Slice.copy_eq_empty_iff.mpr ‹_›, Render.utf8s, *]
  · simp only [remaining, partsBytes, List.flatMap_cons, List.nil_append, *]
    rw [text_uncons]
    simp [List.append_assoc]
  · simp [remaining, partsBytes, partBytes, Render.rowsAnsi, Render.joinCRLF, *]
  · simp only [remaining, partsBytes, List.flatMap_cons, List.nil_append, *]
    rw [rows_uncons, ‹Render.rowPaint _ _ = _›]
    simp [List.append_assoc]
  · simp [remaining, partsBytes, partBytes, List.append_assoc, *]

/-- A step never emits more bytes than its budget. -/
public theorem next_bounded {budget : Nat} {p q : Plan} {bytes : Render.Bytes}
    (h : next budget p = some (bytes, q)) : bytes.length ≤ budget := by
  revert h
  fun_cases next budget p
  all_goals
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp [List.length_take, Nat.min_le_left]

theorem next_done {budget : Nat} {p : Plan} (h : next budget p = none) : remaining p = [] := by
  revert h
  fun_cases next budget p
  all_goals
    intro h
    simp only [reduceCtorEq] at h
  simp [remaining, partsBytes, *]

/-- A positive step consumes bytes or one unit of structural work. The measure
does not appear in the running program; it just rules out a stuck cursor. -/
def sourceCount (parts : List Part) : Nat :=
  (parts.map
      (fun part =>
        match part with
        | .bytes _ => 0
        | .rows rows _ => rows.length
        | .text text => text.copy.toList.length
        | .walk .. => 0)).sum

def work (p : Plan) : Nat := (remaining p).length + sourceCount p.parts + p.parts.length

theorem next_progress {budget : Nat} {p q : Plan} {bytes : Render.Bytes} (positive : 0 < budget)
    (h : next budget p = some (bytes, q)) : work q < work p := by
  have lengths := congrArg List.length (next_faithful h)
  simp only [List.length_append] at lengths
  revert h
  fun_cases next budget p
  all_goals
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · simp only [work]
    simp only [List.length_take, ‹p.pending = _›, List.length_cons] at lengths ⊢
    omega
  · simp_all [work, sourceCount]
  · simp_all [work, sourceCount, String.Slice.copy_eq_empty_iff.mpr ‹_›]
  · rename_i nonempty
    have pos : 0 < (‹String.Slice›).copy.toList.length :=
      List.length_pos_iff.mpr (by simpa using nonempty)
    simp_all [work, sourceCount]
    omega
  · simp_all [work, sourceCount]
  · simp_all [work, sourceCount]
  · simp_all [work, sourceCount]

/-- Sum of literal stages, the history's among them, independent of all screen paints. -/
def literalBytes (parts : List Part) : Nat :=
  (parts.map
      (fun part =>
        match part with
        | .bytes bytes => bytes.length
        | .walk .. => (partBytes part).length
        | _ => 0)).sum

def largestRow (rows : List Row) : Nat :=
  rows.foldr (fun row n => max (Render.sbRowCost row .soft) n) 0

def largestPaint (parts : List Part) : Nat :=
  parts.foldr
    (fun part n =>
      match part with
      | .bytes _ => n
      | .rows rows _ => max (largestRow rows) n
      | .text _ => max 16384 n
      | .walk .. => n)
    0

/-- A cursor's serialized storage is paid for by its literal stages plus just
the larger of the current pending piece and the largest remaining row. -/
def storageBudget (p : Plan) : Nat :=
  literalBytes p.parts + max p.pending.length (largestPaint p.parts)

theorem next_storage {budget : Nat} {p q : Plan} {bytes : Render.Bytes}
    (h : next budget p = some (bytes, q)) : storageBudget q ≤ storageBudget p := by
  revert h
  fun_cases next budget p
  all_goals
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · simp only [storageBudget, List.length_drop]
    omega
  · simp_all [storageBudget, literalBytes, largestPaint]
    omega
  · simp_all [storageBudget, literalBytes, largestPaint]
    omega
  · have bound := Render.utf8s_length_le (‹String.Slice›.take 4096).copy.toList
    simp only [String.Slice.toList_copy_take, List.length_take] at bound
    simp_all [storageBudget, literalBytes, largestPaint]
    omega
  · simp_all [storageBudget, literalBytes, largestPaint, largestRow]
  · rename_i row rows pen _ _ _ _ hrow
    have cost := Render.rowPaint_len_add_crlf_le_cost row pen
    rw [hrow] at cost
    have sep : (if rows.isEmpty = true then ([] : Render.Bytes) else [0x0D, 0x0A]).length ≤ 2 := by
      split <;> simp
    simp_all [storageBudget, literalBytes, largestPaint, largestRow]
    omega
  · simp_all [storageBudget, literalBytes, largestPaint, partBytes]
    omega

theorem next_parts {budget : Nat} {p q : Plan} {bytes : Render.Bytes}
    (h : next budget p = some (bytes, q)) : q.parts.length ≤ p.parts.length := by
  revert h
  fun_cases next budget p
  all_goals
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp_all

/-- Finite prefixes of actual cursor steps, with their concatenated payload. -/
inductive Steps : Plan → Render.Bytes → Plan → Prop where
  | refl (p) : Steps p [] p
  |
  step {p q r bytes rest budget} :
    next budget p = some (bytes, q) → Steps q rest r → Steps p (bytes ++ rest) r

theorem steps_faithful {p q : Plan} {bytes : Render.Bytes} (h : Steps p bytes q) :
    remaining p = bytes ++ remaining q := by
  induction h with
  | refl => simp
  | step step _ ih => rw [next_faithful step, ih, List.append_assoc]

/-- Serialized bytes retained after any prefix fit in the initial setup plus
one row or title chunk's storage budget. Advances never build a parts backlog. -/
theorem steps_storage {p q : Plan} {bytes : Render.Bytes} (h : Steps p bytes q) :
    literalBytes q.parts + q.pending.length ≤ storageBudget p ∧
      q.parts.length ≤ p.parts.length := by
  have bounds : storageBudget q ≤ storageBudget p ∧ q.parts.length ≤ p.parts.length := by
    induction h with
    | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | step step _ ih =>
      exact ⟨Nat.le_trans ih.1 (next_storage step), Nat.le_trans ih.2 (next_parts step)⟩
  refine ⟨?_, bounds.2⟩
  have retained : literalBytes q.parts + q.pending.length ≤ storageBudget q := by
    unfold storageBudget
    omega
  exact Nat.le_trans retained bounds.1

theorem start_parts (v : Vt) : (start v).parts.length ≤ 7 := by
  unfold start
  cases v.altGrid <;> simp

/-- A mathematical complete walk. The runtime never constructs this list;
termination proves that positive-budget advances always finish. -/
public def drain (budget : Nat) (positive : 0 < budget) (p : Plan) : Render.Bytes :=
  match _h : next budget p with
  | none => []
  | some (bytes, q) => bytes ++ drain budget positive q
termination_by work p
decreasing_by exact next_progress positive _h

theorem drain_faithful (budget : Nat) (positive : 0 < budget) (p : Plan) :
    drain budget positive p = remaining p := by
  rw [drain]
  split
  next h => exact (next_done h).symm
  next bytes q h =>
    rw [drain_faithful budget positive q]
    exact (next_faithful h).symm
termination_by work p
decreasing_by exact next_progress positive (by assumption)

/-- End-to-end exactness without any assumption on the snapshot's contents. -/
public theorem drain_start (budget : Nat) (positive : 0 < budget) (v : Vt) :
    drain budget positive (start v) = Render.synced v := by rw [drain_faithful, start_faithful]

/-- **Streaming emits exactly what remains.** With a positive budget the walk from any plan
ends, and its chunks, each within the budget, concatenate to the plan's remaining bytes. -/
theorem emits_remaining (budget : Nat) (positive : 0 < budget) (p : Plan) :
    Emits next budget p (remaining p) := by
  match h : next budget p with
  | none =>
    rw [next_done h]
    exact .done h
  | some (bytes, q) =>
    rw [next_faithful h]
    exact .step h (next_bounded h) (emits_remaining budget positive q)
termination_by work p
decreasing_by exact next_progress positive h

/-- A plan's stream is one: two streams of the same plan with the same budget are equal. -/
theorem Emits.unique {P : Type} {next : Nat → P → Option (Render.Bytes × P)} {budget : Nat} {p : P}
    {a b : Render.Bytes} (ha : Emits next budget p a) (hb : Emits next budget p b) : a = b := by
  induction ha generalizing b with
  | done h =>
    cases hb with
    | done => rfl
    | step h' =>
      rw [h] at h'; cases h'
  | step h _ _ ih =>
    cases hb with
    | done h' =>
      rw [h] at h'; cases h'
    | step h' _ more' =>
      rw [h] at h'
      cases h'
      rw [ih more']

/-- An entry's paint of a row is the row's paint, whatever the entry holds. -/
theorem Entry.paintOf_eq (en : Entry) (row : Row) (e : End) (cols : Nat) :
    en.paintOf row e cols = Paint.of row e cols := by
  unfold Entry.paintOf
  split
  · rename_i h
    obtain ⟨hc, hf, hr⟩ := h
    simp only [withPtrEq, decide_eq_true_eq] at hr
    rw [en.valid, hr, hc, hf]
  · rfl

/-- A cache's paint of a row is the row's paint, whatever the cache holds. -/
theorem Cache.paint_eq (c : Cache) (row : Row) (e : End) (cols age : Nat) :
    c.paint row e cols age = Paint.of row e cols := by
  unfold Cache.paint
  split
  · exact Entry.paintOf_eq _ row e cols
  · rfl

theorem selectWith_eq (c : Cache) (cols : Nat) :
    ∀ (left age : Nat) (rows : List (Row × End)) (acc : List Paint),
      selectWith c cols left age rows acc = select cols left rows acc
  | _, _, [], _ => rfl
  | left, age, (row, e) :: rows, acc => by
    simp only [selectWith, select, Cache.paint_eq]
    by_cases h : (Paint.of row e cols).cost ≤ left
    · simp only [h, ↓reduceIte]
      exact selectWith_eq c cols _ _ rows _
    · simp only [h, ↓reduceIte]

/-- A step with a cache is the step without it. -/
theorem nextWith_eq (c : Cache) (budget : Nat) (p : Plan) :
    nextWith c budget p = next budget p := by
  rcases p with ⟨parts, pending⟩
  cases pending with
  | cons b bs => rfl
  | nil =>
    cases parts with
    | nil => rfl
    | cons part parts =>
      cases part with
      | walk lead after newest cols push size oldest => simp only [nextWith, next, selectWith_eq]
      | bytes _ => rfl
      | rows _ _ => rfl
      | text _ => rfl

/-- A plan whose next step differs at budgets one and two. -/
theorem next_widens : ∃ p : Plan, next 2 p ≠ next 1 p :=
  ⟨{ parts := [], pending := [0, 0] }, by decide⟩

/-- A plan with a step. -/
theorem next_steps : ∃ p : Plan, next 1 p ≠ none := ⟨{ parts := [], pending := [0] }, by decide⟩

end Terminal.Replay
