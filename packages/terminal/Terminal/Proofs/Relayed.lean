module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Relaid
public import Terminal.CoreSpec

/-! # The fit relays what a state shows

The fit at the decoder's door (`Vt.fit`) keeps a state these widths laid out, each cursor waiting to
wrap only where it holds (`Vt.settleCursors`), and lays any other out anew (`Vt.relayout`), and does
what the spec says a fit does (`Vt.Relayed`): it shows what the state shows laid out
(`Ref.FitShows`); with the main screen shown, on a terminal two columns wide or more, it keeps the
glyphs of every line of the main screen and its history, all but the first once the cap may cut it;
it leaves a cursor that holds away from the last column where it is; and between sequences it puts
the cursor where `Ref.fitPlace` puts it, lays the other screen out too, puts the cursor DECSC saved
where DECRC finds it and keeps the tab stops. It keeps the pen, the modes, the character sets, the
title, what REP repeats and whether the state is between sequences (`fit_relayed`). -/

namespace Terminal.Vt.Relays

/-! ## What a line holds

Blanks at a line's end, glyphs, the lines of rows that end hard, runs and suffixes. -/

section

/-! ### Blanks at a line's end -/

theorem dropWhile_replicate_append (k : Nat) (L : List Vt.Cell) :
    (List.replicate k (default : Vt.Cell) ++ L).dropWhile (· == default) =
      L.dropWhile (· == default) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem trimBlanks_append_replicate (l : List Vt.Cell) (k : Nat) :
    Vt.trimBlanks (l ++ List.replicate k default) = Vt.trimBlanks l := by
  unfold Vt.trimBlanks
  rw [List.reverse_append, List.reverse_replicate, dropWhile_replicate_append]

theorem replicate_append_dropWhile (r : List Vt.Cell) :
    ∃ k, r = List.replicate k default ++ r.dropWhile (· == default) := by
  induction r with
  | nil => exact ⟨0, rfl⟩
  | cons b r ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hb : b = default
    · subst hb
      refine ⟨k + 1, ?_⟩
      rw [List.dropWhile_cons, ite_eq_left (beq_self_eq_true _), List.replicate_succ,
        List.cons_append]
      exact congrArg _ hk
    · refine ⟨0, ?_⟩
      have hb' : ¬((b == default) = true) := by simpa using hb
      rw [List.dropWhile_cons, ite_eq_right hb', List.replicate_zero, List.nil_append]

theorem eq_trimBlanks_append (l : List Vt.Cell) :
    ∃ k, l = Vt.trimBlanks l ++ List.replicate k default := by
  obtain ⟨k, hk⟩ := replicate_append_dropWhile l.reverse
  refine ⟨k, ?_⟩
  unfold Vt.trimBlanks
  calc
    l = l.reverse.reverse := (List.reverse_reverse l).symm
    _ = (List.replicate k default ++ l.reverse.dropWhile (· == default)).reverse := by rw [← hk]
    _ = (l.reverse.dropWhile (· == default)).reverse ++ List.replicate k default := by
      rw [List.reverse_append, List.reverse_replicate]

/-! ### Glyphs -/

/-- Blanks in the default pen after cells add as many to their glyphs: they are glyphs, and none
is a regional indicator that a flag pairs (`Ref.paired`). -/
theorem glyphsOf_append_replicate (a : List Vt.Cell) (k : Nat) :
    Vt.Ref.glyphsOf (a ++ List.replicate k default) =
      Vt.Ref.glyphsOf a ++ List.replicate k default := by
  have hf :
    (List.replicate k (default : Vt.Cell)).filter (fun c => c.width != 0) =
      List.replicate k default :=
    List.filter_eq_self.2 fun c hc => by
      rw [List.eq_of_mem_replicate hc]; rfl
  have hm :
    (List.replicate k (default : Vt.Cell)).map Vt.Ref.glyphOf = List.replicate k default := by
    rw [List.map_replicate, glyph_default]
  have hn : ∀ c ∈ List.replicate k (default : Vt.Cell), Vt.Ref.regional c.base = false :=
    fun c hc => by
    rw [List.eq_of_mem_replicate hc]; decide
  unfold Vt.Ref.glyphsOf
  rw [List.filter_append, List.map_append, hf, hm,
    paired_append (List.replicate k default) (fun c hc => hn c (List.mem_of_mem_head? hc)),
    paired_of_not_regional _ hn]

theorem trimBlanks_glyphsOf_trimBlanks (l : List Vt.Cell) :
    Vt.trimBlanks (Vt.Ref.glyphsOf (Vt.trimBlanks l)) = Vt.trimBlanks (Vt.Ref.glyphsOf l) := by
  obtain ⟨k, hk⟩ := eq_trimBlanks_append l
  conv =>
    rhs; rw [hk]
  rw [glyphsOf_append_replicate, trimBlanks_append_replicate]

theorem glyphsOf_width (X : List Vt.Cell) : ∀ g ∈ Vt.Ref.glyphsOf X, g.width = 1 ∨ g.width = 2 := by
  intro g hg
  rw [← glyphsOf_glyph X g hg]
  exact glyphOf_width g

/-- Glyphs as a print lays them: each of two columns followed by its shadow. -/
def expand : List Vt.Cell → List Vt.Cell
  | [] => []
  | g :: rest => (if g.width = 2 then [g, Vt.Ref.shadowOf g] else [g]) ++ expand rest

theorem expand_append (a b : List Vt.Cell) : expand (a ++ b) = expand a ++ expand b := by
  induction a with
  | nil => rfl
  | cons g a ih => simp only [List.cons_append, expand, ih, List.append_assoc]

theorem expand_single (c : Vt.Cell) :
    expand [c] = if c.width = 2 then [c, Vt.Ref.shadowOf c] else [c] := by simp [expand]

theorem filter_expand (G : List Vt.Cell) (hG : ∀ g ∈ G, g.width = 1 ∨ g.width = 2) :
    (expand G).filter (fun c => c.width != 0) = G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have hg := hG g List.mem_cons_self
    have ih := ih (fun x hx => hG x (List.mem_cons_of_mem _ hx))
    simp only [expand, List.filter_append, ih]
    rcases hg with h | h
    · simp [h]
    · simp [h, Vt.Ref.shadowOf]

theorem glyphsOf_expand (X : List Vt.Cell) :
    Vt.Ref.glyphsOf (expand (Vt.Ref.glyphsOf X)) = Vt.Ref.glyphsOf X := by
  have e1 :
    ((expand (Vt.Ref.glyphsOf X)).filter fun c => c.width != 0).map Vt.Ref.glyphOf =
      Vt.Ref.glyphsOf X := by
    rw [filter_expand _ (glyphsOf_width X), List.map_congr_left (glyphsOf_glyph X), List.map_id']
  have e2 : Vt.Ref.glyphsOf (expand (Vt.Ref.glyphsOf X)) = Vt.Ref.paired (Vt.Ref.glyphsOf X) :=
    congrArg Vt.Ref.paired e1
  rw [e2]
  exact paired_paired _

/-! ### Lines -/

/-- What a row gives its line (`linesOf`): its cells, but a padded row's last, its pad. -/
def rowCells (r : Vt.Row × Vt.End) : List Vt.Cell :=
  match r.2 with
  | .padded => r.1.toList.dropLast
  | _ => r.1.toList

theorem linesOf_run (s : List (Vt.Row × Vt.End)) (hs : s ≠ [])
    (hsoft : ∀ r ∈ s.dropLast, r.2 ≠ .hard) :
    ∀ acc, Vt.linesOf false acc s = [Vt.trimBlanks (acc.getD [] ++ s.flatMap rowCells)] := by
  induction s with
  | nil => exact absurd rfl hs
  | cons r s ih =>
    intro acc
    obtain ⟨row, e⟩ := r
    cases s with
    | nil => cases e <;> simp [Vt.linesOf, rowCells]
    | cons r' s' =>
      have he : e ≠ .hard := hsoft (row, e) (by simp [List.dropLast_cons_cons])
      have hsoft' : ∀ x ∈ (r' :: s').dropLast, x.2 ≠ .hard := fun x hx =>
        hsoft x
          (by
            rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx)
      have ih' := ih (by simp) hsoft'
      cases e with
      | hard => exact absurd rfl he
      | soft =>
        simp only [Vt.linesOf]
        rw [ih']
        simp [rowCells, List.append_assoc]
      | padded =>
        simp only [Vt.linesOf]
        rw [ih']
        simp [rowCells, List.append_assoc]

/-- Rows whose last ends hard. -/
def EndsHard (A : List (Vt.Row × Vt.End)) : Prop := A.getLast?.map Prod.snd = some .hard

theorem linesOf_append_hard (k : Bool) (A B : List (Vt.Row × Vt.End)) :
    EndsHard A → ∀ acc, Vt.linesOf k acc (A ++ B) = Vt.linesOf k acc A ++ Vt.linesOf k none B := by
  induction A with
  | nil =>
    intro hA; simp [EndsHard] at hA
  | cons r A ih =>
    intro hA acc
    obtain ⟨row, e⟩ := r
    cases A with
    | nil =>
      have he : e = .hard := by simpa [EndsHard] using hA
      subst he
      simp [Vt.linesOf]
    | cons r' A' =>
      have hA' : EndsHard (r' :: A') := by simpa [EndsHard] using hA
      cases e with
      | hard =>
        rw [List.cons_append]
        simp only [Vt.linesOf]
        rw [ih hA']
        rfl
      | soft =>
        rw [List.cons_append]
        simp only [Vt.linesOf]
        rw [ih hA']
      | padded =>
        rw [List.cons_append]
        simp only [Vt.linesOf]
        rw [ih hA']

theorem glyphLines_append (A B : List (Vt.Row × Vt.End)) (hA : EndsHard A) :
    Vt.Ref.glyphLines (A ++ B) = Vt.Ref.glyphLines A ++ Vt.Ref.glyphLines B := by
  unfold Vt.Ref.glyphLines Vt.lines
  rw [linesOf_append_hard false A B hA none, List.map_append, List.filter_append]

theorem glyphLines_flatten (segs : List (List (Vt.Row × Vt.End))) :
    (∀ s ∈ segs.dropLast, EndsHard s) →
      Vt.Ref.glyphLines segs.flatten = segs.flatMap Vt.Ref.glyphLines := by
  induction segs with
  | nil =>
    intro _; rfl
  | cons s segs ih =>
    intro h
    cases segs with
    | nil => simp
    | cons s' segs' =>
      have hs : EndsHard s := h s (by simp [List.dropLast_cons_cons])
      have h' : ∀ x ∈ (s' :: segs').dropLast, EndsHard x := fun x hx =>
        h x
          (by
            rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx)
      rw [List.flatten_cons, glyphLines_append _ _ hs, ih h']
      simp only [List.flatMap_cons]

/-! ### Runs -/

theorem mem_dropLast_cons {α : Type} {x s : α} {T : List α} (h : s ∈ (x :: T).dropLast) :
    s = x ∨ s ∈ T.dropLast := by
  cases T with
  | nil => simp at h
  | cons y T =>
    rw [List.dropLast_cons_cons] at h
    exact List.mem_cons.mp h

theorem runsOf_ne_nil (L : List (Vt.Row × Vt.End)) : ∀ acc, ∀ s ∈ Vt.Ref.runsOf acc L, s ≠ [] := by
  induction L with
  | nil =>
    intro acc s hs
    cases acc with
    | nil => simp [Vt.Ref.runsOf] at hs
    | cons a acc =>
      simp [Vt.Ref.runsOf] at hs
      simp [hs]
  | cons r L ih =>
    intro acc s hs
    simp only [Vt.Ref.runsOf] at hs
    split at hs
    · rcases List.mem_cons.mp hs with h | h
      · subst h
        simp
      · exact ih [] s h
    · exact ih _ s hs

theorem runsOf_soft (L : List (Vt.Row × Vt.End)) :
    ∀ acc, (∀ r ∈ acc, r.2 ≠ .hard) → ∀ s ∈ Vt.Ref.runsOf acc L, ∀ r ∈ s.dropLast, r.2 ≠ .hard := by
  induction L with
  | nil =>
    intro acc hacc s hs r hr
    cases acc with
    | nil => simp [Vt.Ref.runsOf] at hs
    | cons a acc =>
      simp [Vt.Ref.runsOf] at hs
      subst hs
      exact hacc r ((List.dropLast_sublist _).subset hr)
  | cons x L ih =>
    intro acc hacc s hs r hr
    simp only [Vt.Ref.runsOf] at hs
    split at hs
    · rcases List.mem_cons.mp hs with h | h
      · subst h
        rw [List.dropLast_concat] at hr
        exact hacc r hr
      · exact ih [] (by simp) s h r hr
    · rename_i hx
      refine ih (acc ++ [x]) (fun y hy => ?_) s hs r hr
      rcases List.mem_append.mp hy with h | h
      · exact hacc y h
      · rw [List.mem_singleton] at h
        subst h
        exact hx

theorem runsOf_hard (L : List (Vt.Row × Vt.End)) :
    ∀ acc, ∀ s ∈ (Vt.Ref.runsOf acc L).dropLast, EndsHard s := by
  induction L with
  | nil =>
    intro acc s hs
    cases acc with
    | nil => simp [Vt.Ref.runsOf] at hs
    | cons a acc => simp [Vt.Ref.runsOf] at hs
  | cons x L ih =>
    intro acc s hs
    simp only [Vt.Ref.runsOf] at hs
    split at hs
    · rename_i hx
      rcases mem_dropLast_cons hs with h | h
      · subst h
        simp [EndsHard, hx]
      · exact ih [] s h
    · exact ih _ s hs

theorem runs_flatten (L : List (Vt.Row × Vt.End)) : (Vt.Ref.runs L).flatten = L := by
  unfold Vt.Ref.runs
  rw [runsOf_flatten]
  simp

/-! ### Suffixes -/

theorem linesOf_tail (k : Bool) (L : List (Vt.Row × Vt.End)) :
    ∀ a b, (Vt.linesOf k a L).tail = (Vt.linesOf k b L).tail := by
  induction L with
  | nil =>
    intro a b; cases a <;> cases b <;> rfl
  | cons r L ih =>
    intro a b
    obtain ⟨row, e⟩ := r
    cases e <;> simp only [Vt.linesOf] <;>
      first
      | rfl
      | exact ih _ _

theorem lines_tail_cons (r : Vt.Row × Vt.End) (L : List (Vt.Row × Vt.End)) :
    (Vt.lines L).tail <:+ (Vt.lines (r :: L)).tail := by
  obtain ⟨row, e⟩ := r
  unfold Vt.lines
  cases e with
  | hard =>
    simp only [Vt.linesOf, List.tail_cons]
    exact List.tail_suffix _
  | soft =>
    simp only [Vt.linesOf]
    rw [linesOf_tail false L (some _) none]
    exact List.suffix_refl _
  | padded =>
    simp only [Vt.linesOf]
    rw [linesOf_tail false L (some _) none]
    exact List.suffix_refl _

theorem lines_drop_tail (m : Nat) :
    ∀ L : List (Vt.Row × Vt.End), (Vt.lines (L.drop m)).tail <:+ (Vt.lines L).tail := by
  induction m with
  | zero =>
    intro L; exact List.suffix_refl _
  | succ m ih =>
    intro L
    cases L with
    | nil => simp [Vt.lines, Vt.linesOf]
    | cons r L =>
      rw [List.drop_succ_cons]
      exact (ih L).trans (lines_tail_cons r L)

theorem glyphLines_drop_tail (m : Nat) (L : List (Vt.Row × Vt.End)) :
    (Vt.Ref.glyphLines (L.drop m)).tail <:+ Vt.Ref.glyphLines L := by
  have h := (lines_drop_tail m L).trans (List.tail_suffix _)
  unfold Vt.Ref.glyphLines
  generalize Vt.lines (L.drop m) = X at h ⊢
  generalize Vt.lines L = Y at h ⊢
  cases X with
  | nil => simp
  | cons x X =>
    simp only [List.tail_cons] at h
    rw [List.map_cons, List.filter_cons]
    split
    · simp only [List.tail_cons]
      exact (h.map _).filter _
    · exact (List.tail_suffix _).trans ((h.map _).filter _)

end

/-! ## A line printed anew

A line's print, a run printed anew (`Ref.relay`), the main screen and its history, and the
text conjunct of `Vt.Relayed` over any `V`. -/

section

/-! ### A line's print -/

/-- `LinePrint.print`'s wrap before a character two columns wide that does not fit. -/
def wide (cols : Nat) (c : Vt.Cell) (s : Vt.LinePrint) : Vt.LinePrint :=
  if c.width = 2 ∧ 2 ≤ cols ∧ cols ≤ s.x + 1 then
    s.next cols (s.row.setIfInBounds s.x (Vt.Ref.blank c.pen)) .padded
  else s

/-- `LinePrint.print`'s row after the character. -/
def newRow (cols : Nat) (c : Vt.Cell) (s : Vt.LinePrint) : Vt.Row :=
  if c.width = 2 ∧ cols ≤ s.x + 1 then s.row.setIfInBounds s.x (Vt.narrowed c)
  else
    if c.width = 2 then
      (s.row.setIfInBounds s.x c).setIfInBounds (s.x + 1) { width := 0, pen := c.pen }
    else s.row.setIfInBounds s.x c

/-- `LinePrint.print`'s last step. -/
def finish (cols : Nat) (c : Vt.Cell) (s : Vt.LinePrint) : Vt.LinePrint :=
  if cols ≤ s.x + c.width then
    { s with
      row := newRow cols c s, x := cols - 1, pending := true }
  else
    { s with
      row := newRow cols c s, x := s.x + c.width, pending := false }

theorem print_eq (cols : Nat) (s : Vt.LinePrint) (c : Vt.Cell) :
    Vt.LinePrint.print cols s c =
      if c.width = 0 then s
      else finish cols c (wide cols c (if s.pending then s.next cols s.row .soft else s)) := rfl

/-- What a print `s` of the cells `P` holds: its rows done end soft or padded, its column is in
the row and is the last when it holds, and its row holds what it wrote, `W`, then blanks,
where the cells of its rows done and `W` are the cells `P` lays out (`expand`). -/
def Inv (cols : Nat) (P : List Vt.Cell) (s : Vt.LinePrint) : Prop :=
  (∀ r ∈ s.done, r.2 ≠ .hard) ∧
    s.x < cols ∧
    (s.pending = true → s.x + 1 = cols) ∧
    ∃ W : List Vt.Cell,
      W.length = (if s.pending then cols else s.x) ∧
        s.row.toList = W ++ List.replicate (cols - W.length) default ∧
        s.done.flatMap rowCells ++ W = expand P

theorem inv_start (cols : Nat) (hc : 1 ≤ cols) : Inv cols [] (Vt.LinePrint.start cols) := by
  refine
    ⟨by simp [Vt.LinePrint.start], by
      simp [Vt.LinePrint.start]; omega, by simp [Vt.LinePrint.start], [], by
      simp [Vt.LinePrint.start], by simp [Vt.LinePrint.start], by simp [Vt.LinePrint.start, expand]⟩

theorem inv_unpend (cols : Nat) (hc : 1 ≤ cols) (P : List Vt.Cell) (s : Vt.LinePrint)
    (h : Inv cols P s) :
    Inv cols P (if s.pending then s.next cols s.row .soft else s) ∧
      (if s.pending then s.next cols s.row .soft else s).pending = false := by
  obtain ⟨hd, hx, hp, W, hW, hrow, hcells⟩ := h
  cases hpend : s.pending with
  | false =>
    rw [ite_eq_right (by simp)]
    exact ⟨⟨hd, hx, hp, W, hW, hrow, hcells⟩, hpend⟩
  | true =>
    rw [ite_eq_left rfl]
    rw [hpend, ite_eq_left rfl] at hW
    refine ⟨⟨?_, ?_, ?_, [], ?_, ?_, ?_⟩, rfl⟩
    · intro r hr
      simp only [Vt.LinePrint.next, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hd r hr
      · simp
    · simp only [Vt.LinePrint.next]
      omega
    · simp [Vt.LinePrint.next]
    · simp [Vt.LinePrint.next]
    · simp [Vt.LinePrint.next]
    · simp only [Vt.LinePrint.next, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [show rowCells (s.row, Vt.End.soft) = s.row.toList from rfl, hrow, hW, Nat.sub_self,
        List.replicate_zero, List.append_nil, hcells]

theorem set_at (W R : List Vt.Cell) (a b : Vt.Cell) :
    (W ++ a :: R).set W.length b = W ++ b :: R := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

theorem set_after (W R : List Vt.Cell) (a b c : Vt.Cell) :
    (W ++ a :: b :: R).set (W.length + 1) c = W ++ a :: c :: R := by
  rw [List.set_append_right _ _ (Nat.le_add_right _ 1), Nat.add_sub_cancel_left, List.set_cons_succ,
    List.set_cons_zero]

theorem inv_wide (cols : Nat) (hc : 2 ≤ cols) (P : List Vt.Cell) (s : Vt.LinePrint) (c : Vt.Cell)
    (h : Inv cols P s) (hp : s.pending = false) :
    Inv cols P (wide cols c s) ∧
      (wide cols c s).pending = false ∧ ¬(c.width = 2 ∧ cols ≤ (wide cols c s).x + 1) := by
  unfold wide
  by_cases hcond : c.width = 2 ∧ 2 ≤ cols ∧ cols ≤ s.x + 1
  · rw [ite_eq_left hcond]
    obtain ⟨hd, hx, _, W, hW, hrow, hcells⟩ := h
    rw [hp] at hW
    simp only [Bool.false_eq_true, ite_false] at hW
    have hx1 : s.x + 1 = cols := by omega
    refine ⟨⟨?_, ?_, ?_, [], ?_, ?_, ?_⟩, rfl, ?_⟩
    · intro r hr
      simp only [Vt.LinePrint.next, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hd r hr
      · simp
    · simp only [Vt.LinePrint.next]
      omega
    · simp [Vt.LinePrint.next]
    · simp [Vt.LinePrint.next]
    · simp [Vt.LinePrint.next]
    · simp only [Vt.LinePrint.next, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hrow' : s.row.toList = W ++ [default] := by
        rw [hrow, hW]
        have : cols - s.x = 1 := by omega
        rw [this]
        rfl
      have hset :
        (s.row.setIfInBounds s.x (Vt.Ref.blank c.pen)).toList = W ++ [Vt.Ref.blank c.pen] := by
        rw [Array.toList_setIfInBounds, hrow', ← hW, set_at]
      rw [show
          rowCells (s.row.setIfInBounds s.x (Vt.Ref.blank c.pen), Vt.End.padded) =
            (s.row.setIfInBounds s.x (Vt.Ref.blank c.pen)).toList.dropLast
          from rfl,
        hset, List.dropLast_concat, hcells]
    · simp only [Vt.LinePrint.next]
      omega
  · rw [ite_eq_right hcond]
    refine ⟨h, hp, ?_⟩
    intro h2
    exact hcond ⟨h2.1, hc, h2.2⟩

theorem inv_finish (cols : Nat) (hc : 2 ≤ cols) (P : List Vt.Cell) (s : Vt.LinePrint) (c : Vt.Cell)
    (hw : c.width = 1 ∨ c.width = 2) (h : Inv cols P s) (hp : s.pending = false)
    (hn : ¬(c.width = 2 ∧ cols ≤ s.x + 1)) : Inv cols (P ++ [c]) (finish cols c s) := by
  obtain ⟨hd, hx, _, W, hW, hrow, hcells⟩ := h
  rw [hp] at hW
  simp only [Bool.false_eq_true, ite_false] at hW
  have hnew :
    ∃ W',
      (newRow cols c s).toList = W' ++ List.replicate (cols - W'.length) default ∧
        W'.length = s.x + c.width ∧ s.done.flatMap rowCells ++ W' = expand (P ++ [c]) := by
    rcases hw with h1 | h2
    · have hk : ∃ k, cols - s.x = k + 1 := ⟨cols - s.x - 1, by omega⟩
      obtain ⟨k, hk⟩ := hk
      have hk' : cols - W.length = k + 1 := by
        rw [hW]; exact hk
      refine ⟨W ++ [c], ?_, ?_, ?_⟩
      · unfold newRow
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Array.toList_setIfInBounds, hrow, ←
          hW, hk', List.replicate_succ, set_at]
        simp only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append]
        rw [show cols - (W.length + 1) = k by omega]
      · simp [hW, h1]
      · rw [← List.append_assoc, hcells, expand_append, expand_single, ite_eq_right (by omega)]
    · have hk : ∃ k, cols - s.x = k + 2 := ⟨cols - s.x - 2, by omega⟩
      obtain ⟨k, hk⟩ := hk
      have hk' : cols - W.length = k + 2 := by
        rw [hW]; exact hk
      refine ⟨W ++ [c, Vt.Ref.shadowOf c], ?_, ?_, ?_⟩
      · unfold newRow
        rw [ite_eq_right (by omega), ite_eq_left h2, Array.toList_setIfInBounds,
          Array.toList_setIfInBounds, hrow, ← hW, hk', List.replicate_succ, List.replicate_succ,
          set_at, set_after]
        simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [show cols - (W.length + (0 + 1 + 1)) = k by omega]
        rfl
      · simp [hW, h2]
      · rw [← List.append_assoc, hcells, expand_append, expand_single, ite_eq_left h2]
  obtain ⟨W', hrow', hlen, hcells'⟩ := hnew
  unfold finish
  by_cases hf : cols ≤ s.x + c.width
  · rw [ite_eq_left hf]
    refine
      ⟨hd, by
        simp only; omega, fun _ => by
        simp only; omega, W', ?_, hrow', hcells'⟩
    show W'.length = cols
    rcases hw with h1 | h2
    · omega
    · have hlt : s.x + 1 < cols := Nat.lt_of_not_le (fun h => hn ⟨h2, h⟩)
      omega
  · rw [ite_eq_right hf]
    refine
      ⟨hd, by
        simp only; omega, by simp, W', ?_, hrow', hcells'⟩
    simp only [Bool.false_eq_true, ite_false]
    exact hlen

theorem inv_print (cols : Nat) (hc : 2 ≤ cols) (P : List Vt.Cell) (s : Vt.LinePrint) (c : Vt.Cell)
    (hw : c.width = 1 ∨ c.width = 2) (h : Inv cols P s) :
    Inv cols (P ++ [c]) (Vt.LinePrint.print cols s c) := by
  rw [print_eq, ite_eq_right (by omega)]
  obtain ⟨h1, hp1⟩ := inv_unpend cols (by omega) P s h
  obtain ⟨h2, hp2, hn⟩ := inv_wide cols hc P _ c h1 hp1
  exact inv_finish cols hc P _ c hw h2 hp2 hn

theorem inv_fold (cols : Nat) (hc : 2 ≤ cols) (G : List Vt.Cell) :
    ∀ (P : List Vt.Cell) (s : Vt.LinePrint),
      (∀ g ∈ G, g.width = 1 ∨ g.width = 2) →
        Inv cols P s → Inv cols (P ++ G) (G.foldl (Vt.LinePrint.print cols) s) := by
  induction G with
  | nil =>
    intro P s _ h; simpa using h
  | cons g G ih =>
    intro P s hG h
    rw [List.foldl_cons]
    have h1 := inv_print cols hc P s g (hG g List.mem_cons_self) h
    have := ih (P ++ [g]) _ (fun x hx => hG x (List.mem_cons_of_mem _ hx)) h1
    simpa [List.append_assoc] using this

theorem wrapLine_hard_eq (cols : Nat) (pad : Vt.Pen) (G : List Vt.Cell) :
    Vt.wrapLine cols .hard pad G =
      (G.foldl (Vt.LinePrint.print cols) (Vt.LinePrint.start cols)).done ++
        [((G.foldl (Vt.LinePrint.print cols) (Vt.LinePrint.start cols)).row, .hard)] := by
  unfold Vt.wrapLine Vt.LinePrint.close
  simp

theorem lines_wrapLine (cols : Nat) (hc : 2 ≤ cols) (pad : Vt.Pen) (G : List Vt.Cell)
    (hG : ∀ g ∈ G, g.width = 1 ∨ g.width = 2) :
    Vt.lines (Vt.wrapLine cols .hard pad G) = [Vt.trimBlanks (expand G)] := by
  have hinv := inv_fold cols hc G [] (Vt.LinePrint.start cols) hG (inv_start cols (by omega))
  rw [List.nil_append] at hinv
  rw [wrapLine_hard_eq]
  generalize G.foldl (Vt.LinePrint.print cols) (Vt.LinePrint.start cols) = s at hinv ⊢
  obtain ⟨hd, _, _, W, _, hrow, hcells⟩ := hinv
  unfold Vt.lines
  rw [linesOf_run _ (by simp)
      (by
        rw [List.dropLast_concat]; exact hd)
      none]
  simp only [Option.getD_none, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [show rowCells (s.row, Vt.End.hard) = s.row.toList from rfl, hrow, ← List.append_assoc, hcells,
    trimBlanks_append_replicate]

theorem endsHard_wrapLine (cols : Nat) (pad : Vt.Pen) (G : List Vt.Cell) :
    EndsHard (Vt.wrapLine cols .hard pad G) := by
  rw [wrapLine_hard_eq]
  simp [EndsHard]

/-! ### A run printed anew -/

theorem endsHard_append_replicate (A : List (Vt.Row × Vt.End)) (hA : EndsHard A) (n : Nat)
    (row : Vt.Row) : EndsHard (A ++ List.replicate n (row, Vt.End.hard)) := by
  cases n with
  | zero => simpa using hA
  | succ n =>
    unfold EndsHard
    rw [List.getLast?_append, List.getLast?_replicate]
    simp

theorem glyphLines_blank (w : Nat) :
    Vt.Ref.glyphLines [(Array.replicate w (default : Vt.Cell), Vt.End.hard)] = [] := by
  unfold Vt.Ref.glyphLines Vt.lines
  simp only [Vt.linesOf, Option.getD_none, List.nil_append, Array.toList_replicate]
  rw [show List.replicate w (default : Vt.Cell) = [] ++ List.replicate w default from rfl,
    trimBlanks_append_replicate]
  decide +kernel

theorem glyphLines_blanks (n w : Nat) :
    Vt.Ref.glyphLines (List.replicate n (Array.replicate w (default : Vt.Cell), Vt.End.hard)) =
      [] := by
  induction n with
  | zero => rfl
  | succ n
    ih =>
    rw [List.replicate_succ, ← List.singleton_append, glyphLines_append _ _ (by simp [EndsHard]),
      ih, glyphLines_blank]
    rfl

/-! ### `relay` -/

/-! ### The conjunct over any `V` -/

theorem ended_map_fst (rows : List Vt.Row) : ∀ es, (Vt.ended rows es).map Prod.fst = rows := by
  induction rows with
  | nil =>
    intro es; simp [Vt.ended]
  | cons r rows ih =>
    intro es; cases es <;> simp [Vt.ended, ih]

theorem ended_length (rows : List Vt.Row) (es : List Vt.End) :
    (Vt.ended rows es).length = rows.length := by
  have := congrArg List.length (ended_map_fst rows es)
  simpa using this

end

/-! ## The text at two columns at least

The relay prints a run anew at `min 2 (colCount v)` columns at least: the text conjunct of
`Vt.Relayed` on the main screen of a terminal two columns wide or more, with no hypothesis on the
history's rows or the screen's. -/

section

/-! ### A run printed anew -/

theorem relaidRun_endsHard (least : Nat) (run : List (Vt.Row × Vt.End)) (h : EndsHard run) :
    EndsHard (Vt.Ref.relaidRun least run) := by
  unfold Vt.Ref.relaidRun
  split
  · exact h
  · exact endsHard_append_replicate _ (endsHard_wrapLine _ _ _) _ _

theorem glyphLines_relaidRun (least : Nat) (hl : 2 ≤ least) (run : List (Vt.Row × Vt.End))
    (hne : run ≠ []) (hsoft : ∀ r ∈ run.dropLast, r.2 ≠ .hard) :
    Vt.Ref.glyphLines (Vt.Ref.relaidRun least run) = Vt.Ref.glyphLines run := by
  unfold Vt.Ref.relaidRun
  split
  · rfl
  · have hw : 2 ≤ max least (Vt.Ref.runWidth run) := Nat.le_trans hl (Nat.le_max_left _ _)
    have hl' : Vt.lines run = [Vt.trimBlanks (run.flatMap rowCells)] := by
      unfold Vt.lines
      rw [linesOf_run run hne hsoft none]
      simp
    rw [glyphLines_append _ _ (endsHard_wrapLine _ _ _), glyphLines_blanks, List.append_nil]
    unfold Vt.Ref.glyphLines
    rw [lines_wrapLine _ hw _ _ (glyphsOf_width _), hl']
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil]
    rw [trimBlanks_glyphsOf_trimBlanks (expand _), glyphsOf_expand]

/-! ### `relay` -/

/-- Rows that end as the decoder's door loads them load as themselves. -/
theorem loadedEnds_of_endsLoaded :
    ∀ {l : List (Vt.Row × Vt.End)}, Vt.endsLoaded l = true → Vt.Ref.loadedEnds l = l
  | [], _ => rfl
  | [(row, e)], h => by
    have he : e = .hard := of_decide_eq_true h
    subst he
    rfl
  | (row, e) :: next :: rest, h => by
    obtain ⟨h1, h2⟩ := (Vt.endsLoaded_cons _ _).mp h
    have h1' : Vt.Ref.loadedEnd row next.1 e = e := h1
    show (row, Vt.Ref.loadedEnd row next.1 e) :: Vt.Ref.loadedEnds (next :: rest) = _
    rw [h1', loadedEnds_of_endsLoaded h2]

/-- The door's load keeps each row, changing at most how it ends. -/
theorem getElem?_loadedEnds (X : List (Vt.Row × Vt.End)) (k : Nat) :
    ((Vt.Ref.loadedEnds X)[k]?).map (·.1) = (X[k]?).map (·.1) := by
  rw [← List.getElem?_map, ← List.getElem?_map, Vt.map_fst_loadedEnds]

theorem glyphLines_relay (least : Nat) (hl : 2 ≤ least) (L : List (Vt.Row × Vt.End)) :
    Vt.Ref.glyphLines (Vt.Ref.relay least L) = Vt.Ref.glyphLines (Vt.Ref.loadedEnds L) := by
  unfold Vt.Ref.relay
  generalize Vt.Ref.loadedEnds L = L
  have hflat := runs_flatten L
  have hne := runsOf_ne_nil L []
  have hsoft := runsOf_soft L [] (by simp)
  have hhard := runsOf_hard L []
  have e1 :
    Vt.Ref.glyphLines ((Vt.Ref.runs L).flatMap (Vt.Ref.relaidRun least)) =
      ((Vt.Ref.runs L).map (Vt.Ref.relaidRun least)).flatMap Vt.Ref.glyphLines := by
    rw [List.flatMap_def, glyphLines_flatten]
    intro s hs
    rw [← List.map_dropLast] at hs
    obtain ⟨run, hrun, rfl⟩ := List.mem_map.mp hs
    exact relaidRun_endsHard least run (hhard run hrun)
  have e2 : Vt.Ref.glyphLines L = (Vt.Ref.runs L).flatMap Vt.Ref.glyphLines := by
    conv =>
      lhs; rw [← hflat]
    exact glyphLines_flatten _ hhard
  rw [e1, e2, List.flatMap_map]
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro run hrun
  exact glyphLines_relaidRun least hl run (hne run hrun) (hsoft run hrun)

theorem length_relaidRun (least : Nat) (run : List (Vt.Row × Vt.End)) :
    run.length ≤ (Vt.Ref.relaidRun least run).length := by
  unfold Vt.Ref.relaidRun
  split
  · exact Nat.le_refl _
  · rw [List.length_append, List.length_replicate]
    omega

theorem length_relay (least : Nat) (L : List (Vt.Row × Vt.End)) :
    L.length ≤ (Vt.Ref.relay least L).length := by
  unfold Vt.Ref.relay
  rw [← Vt.length_loadedEnds L]
  generalize Vt.Ref.loadedEnds L = L
  have hflat := runs_flatten L
  conv =>
    lhs; rw [← hflat]
  generalize Vt.Ref.runs L = segs
  induction segs with
  | nil => exact Nat.le_refl _
  | cons s segs
    ih =>
    rw [List.flatten_cons, List.flatMap_cons, List.length_append, List.length_append]
    have := length_relaidRun least s
    omega

/-! ### The main screen and its history -/

theorem kept_shown (cap least : Nat) (H S : List (Vt.Row × Vt.End)) :
    Vt.Ref.mainKept cap least H S ++ Vt.Ref.mainShown least H S =
      (Vt.Ref.relay least (H ++ S)).drop
        ((Vt.Ref.relay least (H ++ S)).length - S.length - cap) := by
  unfold Vt.Ref.mainKept Vt.Ref.mainShown Vt.newest
  generalize Vt.Ref.relay least (H ++ S) = R
  rw [List.length_take]
  have hm : min (R.length - S.length) R.length = R.length - S.length := by omega
  rw [hm]
  have hk : R.length - S.length - cap ≤ (R.take (R.length - S.length)).length := by
    rw [List.length_take]
    omega
  have := List.drop_append_of_le_length (l₂ := R.drop (R.length - S.length)) hk
  rw [List.take_append_drop] at this
  rw [this]

theorem kept_length (cap least : Nat) (H S : List (Vt.Row × Vt.End)) :
    (Vt.Ref.mainKept cap least H S).length =
      min cap ((Vt.Ref.relay least (H ++ S)).length - S.length) := by
  unfold Vt.Ref.mainKept Vt.newest
  simp only [List.length_drop, List.length_take]
  omega

theorem shown_length (least : Nat) (H S : List (Vt.Row × Vt.End)) :
    (Vt.Ref.mainShown least H S).length = S.length := by
  unfold Vt.Ref.mainShown Vt.newest
  have := length_relay least (H ++ S)
  simp only [List.length_drop, List.length_append] at *
  omega

theorem text_fit (cap least : Nat) (hl : 2 ≤ least) (H S : List (Vt.Row × Vt.End)) :
    ((Vt.Ref.mainKept cap least H S).length < cap →
        Vt.Ref.glyphLines
            (Vt.Ref.loadedEnds (Vt.Ref.mainKept cap least H S ++ Vt.Ref.mainShown least H S)) =
          Vt.Ref.glyphLines (Vt.Ref.loadedEnds (H ++ S))) ∧
      (Vt.Ref.glyphLines
            (Vt.Ref.loadedEnds
              (Vt.Ref.mainKept cap least H S ++ Vt.Ref.mainShown least H S))).tail <:+
        Vt.Ref.glyphLines (Vt.Ref.loadedEnds (H ++ S)) := by
  rw [kept_shown,
    loadedEnds_of_endsLoaded (Vt.endsLoaded_drop (Vt.endsLoaded_relay least (H ++ S)) _)]
  refine ⟨fun hlt => ?_, ?_⟩
  · rw [kept_length] at hlt
    have h0 : (Vt.Ref.relay least (H ++ S)).length - S.length - cap = 0 := by omega
    rw [h0, List.drop_zero, glyphLines_relay least hl]
  · rw [← glyphLines_relay least hl (H ++ S)]
    exact glyphLines_drop_tail _ _

/-- What `u` shows of its text, when it shows what `v` shows laid out (`FitShows`) on the main
screen: the glyph lines of the history and the screen that the relay keeps, and its history as
long as the history kept. -/
theorem shows_text {V : Type} (cap : Nat) (colCount rowCount : V → Nat) (getRow : V → Nat → Vt.Row)
    (rowEnd : V → Nat → Vt.End) (scrollback : V → List Vt.Row) (historyEnds : V → List Vt.End)
    (stick : V → Vt.Sticky) (u v : V)
    (hf : Vt.Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick u v)
    (halt : (stick v).alt = false) :
    Vt.ended (scrollback u) (historyEnds u) ++ Vt.Ref.screenOf rowCount getRow rowEnd u =
        Vt.Ref.mainKept cap (min 2 (colCount v)) (Vt.ended (scrollback v) (historyEnds v))
            (Vt.Ref.screenOf rowCount getRow rowEnd v) ++
          Vt.Ref.mainShown (min 2 (colCount v)) (Vt.ended (scrollback v) (historyEnds v))
            (Vt.Ref.screenOf rowCount getRow rowEnd v) ∧
      (scrollback u).length =
        (Vt.Ref.mainKept cap (min 2 (colCount v)) (Vt.ended (scrollback v) (historyEnds v))
            (Vt.Ref.screenOf rowCount getRow rowEnd v)).length := by
  obtain ⟨_, hrow, _, hscreen, hhist⟩ := hf
  have hk := hhist halt
  have hfit :
    Vt.Ref.fitRows colCount rowCount getRow rowEnd scrollback historyEnds stick v =
      Vt.Ref.mainShown (min 2 (colCount v)) (Vt.ended (scrollback v) (historyEnds v))
        (Vt.Ref.screenOf rowCount getRow rowEnd v) := by
    unfold Vt.Ref.fitRows
    simp [halt]
  have hSlen : (Vt.Ref.screenOf rowCount getRow rowEnd v).length = rowCount v := by
    simp [Vt.Ref.screenOf]
  have hshown :
    Vt.Ref.screenOf rowCount getRow rowEnd u =
      Vt.Ref.mainShown (min 2 (colCount v)) (Vt.ended (scrollback v) (historyEnds v))
        (Vt.Ref.screenOf rowCount getRow rowEnd v) := by
    apply List.ext_getElem
    · rw [shown_length, hSlen]
      simp [Vt.Ref.screenOf, hrow]
    · intro y h1 h2
      have hy : y < rowCount v := by
        simp [Vt.Ref.screenOf] at h1
        omega
      have := hscreen y hy
      rw [hfit] at this
      simp only [Vt.Ref.screenOf, List.getElem_map, List.getElem_range]
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      rfl
  refine ⟨by rw [hk, hshown], ?_⟩
  rw [← hk, ended_length]

/-- **The text conjunct under the fix**, with no hypothesis on the rows: for any `u` that shows
what `v` shows laid out (`FitShows`), on the main screen of a terminal two columns wide or more. -/
theorem relayed_text {V : Type} (cap : Nat) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (rowEnd : V → Nat → Vt.End) (scrollback : V → List Vt.Row)
    (historyEnds : V → List Vt.End) (stick : V → Vt.Sticky) (u v : V)
    (hf : Vt.Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick u v)
    (halt : (stick v).alt = false) (hc : 2 ≤ colCount v) :
    ((scrollback u).length < cap →
        Vt.Ref.glyphLines
            (Vt.Ref.loadedEnds
              (Vt.ended (scrollback u) (historyEnds u) ++
                Vt.Ref.screenOf rowCount getRow rowEnd u)) =
          Vt.Ref.glyphLines
            (Vt.Ref.loadedEnds
              (Vt.ended (scrollback v) (historyEnds v) ++
                Vt.Ref.screenOf rowCount getRow rowEnd v))) ∧
      (Vt.Ref.glyphLines
            (Vt.Ref.loadedEnds
              (Vt.ended (scrollback u) (historyEnds u) ++
                Vt.Ref.screenOf rowCount getRow rowEnd u))).tail <:+
        Vt.Ref.glyphLines
          (Vt.Ref.loadedEnds
            (Vt.ended (scrollback v) (historyEnds v) ++
              Vt.Ref.screenOf rowCount getRow rowEnd v)) := by
  obtain ⟨h1, h2⟩ :=
    shows_text cap colCount rowCount getRow rowEnd scrollback historyEnds stick u v hf halt
  have hl : 2 ≤ min 2 (colCount v) := by omega
  rw [h1, h2]
  exact text_fit cap _ hl _ _

end

/-! ## Where `Ref.fitPlace` puts the cursor

In the screen, and at the last column when it holds, for a record whose screen rows are
as wide as it; and where it leaves a cursor whose rows are laid out already. -/

section

/-! ### A print's column -/

/-- A print's column is in its row, and the last when it holds. -/
def XInv (cols : Nat) (s : Vt.LinePrint) : Prop := s.x < cols ∧ (s.pending = true → s.x + 1 = cols)

theorem xinv_start (cols : Nat) (hc : 1 ≤ cols) : XInv cols (Vt.LinePrint.start cols) := by
  refine ⟨?_, ?_⟩
  · show 0 < cols
    omega
  · intro h
    exact absurd h (by simp [Vt.LinePrint.start])

theorem xinv_finish (cols : Nat) (hc : 1 ≤ cols) (c : Vt.Cell) (t : Vt.LinePrint) :
    XInv cols (finish cols c t) := by
  unfold finish
  by_cases hf : cols ≤ t.x + c.width
  · rw [ite_eq_left hf]
    refine ⟨?_, fun _ => ?_⟩
    · show cols - 1 < cols
      omega
    · show cols - 1 + 1 = cols
      omega
  · rw [ite_eq_right hf]
    refine ⟨?_, fun hp => absurd hp (by simp)⟩
    show t.x + c.width < cols
    omega

theorem xinv_print (cols : Nat) (hc : 1 ≤ cols) (s : Vt.LinePrint) (c : Vt.Cell) (h : XInv cols s) :
    XInv cols (Vt.LinePrint.print cols s c) := by
  rw [print_eq]
  by_cases h0 : c.width = 0
  · rw [ite_eq_left h0]
    exact h
  · rw [ite_eq_right h0]
    exact xinv_finish cols hc c _

theorem xinv_fold (cols : Nat) (hc : 1 ≤ cols) (G : List Vt.Cell) :
    ∀ s, XInv cols s → XInv cols (G.foldl (Vt.LinePrint.print cols) s) := by
  induction G with
  | nil =>
    intro s h; exact h
  | cons g G ih =>
    intro s h; exact ih _ (xinv_print cols hc s g h)

theorem xinv_printed (cols : Nat) (hc : 1 ≤ cols) (cells : List Vt.Cell) :
    XInv cols (Vt.Ref.printed cols cells) := xinv_fold cols hc _ _ (xinv_start cols hc)

/-! ### A print's rows -/

theorem done_length_print (cols : Nat) (s : Vt.LinePrint) (c : Vt.Cell) :
    s.done.length ≤ (Vt.LinePrint.print cols s c).done.length := by
  rw [print_eq]
  split
  · exact Nat.le_refl _
  · have h1 : s.done.length ≤ (if s.pending then s.next cols s.row .soft else s).done.length := by
      split
      · simp [Vt.LinePrint.next]
      · exact Nat.le_refl _
    have h2 : ∀ t : Vt.LinePrint, t.done.length ≤ (wide cols c t).done.length := by
      intro t
      unfold wide
      split
      · simp [Vt.LinePrint.next]
      · exact Nat.le_refl _
    have h3 : ∀ t : Vt.LinePrint, (finish cols c t).done.length = t.done.length := by
      intro t
      unfold finish
      split <;> rfl
    rw [h3]
    exact Nat.le_trans h1 (h2 _)

theorem done_length_fold (cols : Nat) (G : List Vt.Cell) :
    ∀ s : Vt.LinePrint, s.done.length ≤ (G.foldl (Vt.LinePrint.print cols) s).done.length := by
  induction G with
  | nil =>
    intro s; exact Nat.le_refl _
  | cons g G ih =>
    intro s; exact Nat.le_trans (done_length_print cols s g) (ih _)

theorem wrapLine_length (cols : Nat) (pad : Vt.Pen) (G : List Vt.Cell) :
    (Vt.wrapLine cols .hard pad G).length =
      (G.foldl (Vt.LinePrint.print cols) (Vt.LinePrint.start cols)).done.length + 1 := by
  rw [wrapLine_hard_eq, List.length_append, List.length_singleton]

/-- What a print's rows done, column and wait come to, whatever its rows hold. -/
def printShape (s : Vt.LinePrint) : Nat × Nat × Bool := (s.done.length, s.x, s.pending)

theorem printShape_next (cols : Nat) {s t : Vt.LinePrint} (h : printShape s = printShape t)
    (r r' : Vt.Row) (e : Vt.End) :
    printShape (s.next cols r e) = printShape (t.next cols r' e) := by
  have hd : s.done.length = t.done.length := congrArg (·.1) h
  show ((s.done ++ [(r, e)]).length, 0, false) = ((t.done ++ [(r', e)]).length, 0, false)
  rw [List.length_append, List.length_append, hd, List.length_singleton, List.length_singleton]

theorem printShape_pend (cols : Nat) {s t : Vt.LinePrint} (h : printShape s = printShape t) :
    printShape (if s.pending then s.next cols s.row .soft else s) =
      printShape (if t.pending then t.next cols t.row .soft else t) := by
  have hp : s.pending = t.pending := congrArg (·.2.2) h
  rw [hp]
  split
  · exact printShape_next cols h _ _ _
  · exact h

theorem printShape_wide (cols : Nat) {c d : Vt.Cell} (hw : c.width = d.width) {s t : Vt.LinePrint}
    (h : printShape s = printShape t) :
    printShape (wide cols c s) = printShape (wide cols d t) := by
  have hx : s.x = t.x := congrArg (·.2.1) h
  unfold wide
  rw [hx, hw]
  split
  · exact printShape_next cols h _ _ _
  · exact h

theorem printShape_finish (cols : Nat) {c d : Vt.Cell} (hw : c.width = d.width) {s t : Vt.LinePrint}
    (h : printShape s = printShape t) :
    printShape (finish cols c s) = printShape (finish cols d t) := by
  have hd : s.done.length = t.done.length := congrArg (·.1) h
  have hx : s.x = t.x := congrArg (·.2.1) h
  unfold finish
  rw [hx, hw]
  split
  · show (s.done.length, cols - 1, true) = (t.done.length, cols - 1, true)
    rw [hd]
  · show (s.done.length, t.x + d.width, false) = (t.done.length, t.x + d.width, false)
    rw [hd]

/-- A print's rows done, column and wait follow from those before it and the width of what it
prints. -/
theorem printShape_print (cols : Nat) {s t : Vt.LinePrint} (h : printShape s = printShape t)
    {c d : Vt.Cell} (hw : c.width = d.width) :
    printShape (Vt.LinePrint.print cols s c) = printShape (Vt.LinePrint.print cols t d) := by
  rw [print_eq, print_eq]
  by_cases h0 : d.width = 0
  · rw [ite_eq_left (hw.trans h0), ite_eq_left h0]
    exact h
  · rw [ite_eq_right (fun h' => h0 (hw.symm.trans h')), ite_eq_right h0]
    exact printShape_finish cols hw (printShape_wide cols hw (printShape_pend cols h))

/-- Cells of the same widths print into as many rows, to the same column and wait. -/
theorem printShape_fold (cols : Nat) :
    ∀ (G H : List Vt.Cell),
      G.map (·.width) = H.map (·.width) →
        ∀ (s t : Vt.LinePrint),
          printShape s = printShape t →
            printShape (G.foldl (Vt.LinePrint.print cols) s) =
              printShape (H.foldl (Vt.LinePrint.print cols) t)
  | [], [], _, _, _, h => h
  | [], _ :: _, hw, _, _, _ => by simp at hw
  | _ :: _, [], hw, _, _, _ => by simp at hw
  | _ :: G, _ :: H, hw, _, _, h => by
    simp only [List.map_cons, List.cons.injEq] at hw
    exact printShape_fold cols G H hw.2 _ _ (printShape_print cols h hw.1)

theorem printed_le (cols : Nat) (text : List Vt.Cell) (n : Nat) :
    (Vt.Ref.printed cols (text.take n)).done.length ≤ (Vt.Ref.printed cols text).done.length := by
  unfold Vt.Ref.printed
  obtain ⟨g₁, g₂, e, hw⟩ :=
    paired_prefix (((text.take n).filter fun c => c.width != 0).map Vt.Ref.glyphOf)
      (((text.drop n).filter fun c => c.width != 0).map Vt.Ref.glyphOf)
  have ht : Vt.Ref.glyphsOf text = g₁ ++ g₂ := by
    rw [← e]
    conv =>
      lhs; rw [← List.take_append_drop n text]
    simp only [Vt.Ref.glyphsOf, List.filter_append, List.map_append]
  have h1 :
    ((Vt.Ref.glyphsOf (text.take n)).foldl (Vt.LinePrint.print cols)
          (Vt.LinePrint.start cols)).done.length =
      (g₁.foldl (Vt.LinePrint.print cols) (Vt.LinePrint.start cols)).done.length :=
    congrArg (·.1)
      (printShape_fold cols (Vt.Ref.glyphsOf (text.take n)) g₁ hw.symm (Vt.LinePrint.start cols)
        (Vt.LinePrint.start cols) rfl)
  rw [ht, List.foldl_append]
  exact Nat.le_trans (Nat.le_of_eq h1) (done_length_fold cols _ _)

/-! ### `wrappedAt` -/

theorem wrappedAt_col (cols : Nat) (hc : 1 ≤ cols) (text : List Vt.Cell) (o : Nat) (p : Bool) :
    (Vt.Ref.wrappedAt cols text o p).2.1 < cols ∧
      ((Vt.Ref.wrappedAt cols text o p).2.2 = true →
        (Vt.Ref.wrappedAt cols text o p).2.1 + 1 = cols) := by
  unfold Vt.Ref.wrappedAt
  split
  · dsimp only
    split
    · dsimp only
      have h := xinv_printed cols hc (text.take (o + 1))
      exact ⟨h.1, h.2⟩
    · dsimp only
      exact ⟨by omega, by simp⟩
  · dsimp only
    split
    · dsimp only
      exact ⟨by omega, fun _ => by omega⟩
    · rename_i hn
      have h2 := (not_or.mp hn).2
      dsimp only
      exact ⟨by omega, by simp⟩

theorem wrappedAt_row (cols : Nat) (text : List Vt.Cell) (o : Nat) (p : Bool) :
    (Vt.Ref.wrappedAt cols text o p).1 <
      (Vt.wrapLine cols .hard default (Vt.Ref.glyphsOf text)).length := by
  rw [wrapLine_length]
  have hfull :
    (Vt.Ref.glyphsOf text).foldl (Vt.LinePrint.print cols) (Vt.LinePrint.start cols) =
      Vt.Ref.printed cols text :=
    rfl
  rw [hfull]
  unfold Vt.Ref.wrappedAt
  split
  · dsimp only
    have := printed_le cols text (o + 1)
    split <;> (dsimp only; omega)
  · dsimp only
    split <;> (dsimp only; omega)

/-! ### `placeIn` -/

theorem placeIn_col (least c : Nat) (hl : least ≤ c) (hc : 1 ≤ c) :
    ∀ (rs : List (List (Vt.Row × Vt.End))) (before i x : Nat) (p : Bool),
      x < c →
        (p = true → x + 1 = c) →
        (∀ j run,
          rs[j]? = some run → i < ((rs.take (j + 1)).flatten).length → Vt.Ref.runWidth run = c) →
        (Vt.Ref.placeIn least rs before i x p).2.1 < c ∧
          ((Vt.Ref.placeIn least rs before i x p).2.2 = true →
            (Vt.Ref.placeIn least rs before i x p).2.1 + 1 = c) := by
  intro rs
  induction rs with
  | nil =>
    intro before i x p hx hp _; exact ⟨hx, hp⟩
  | cons run rest ih =>
    intro before i x p hx hp hw
    simp only [Vt.Ref.placeIn]
    split
    · rename_i hi
      split
      · exact ⟨hx, hp⟩
      · have hrun : Vt.Ref.runWidth run = c := hw 0 run rfl (by simpa using hi)
        dsimp only
        rw [hrun, Nat.max_eq_right hl]
        exact wrappedAt_col c hc _ _ _
    · rename_i hi
      refine ih _ _ x p hx hp (fun j run' hj hlt => hw (j + 1) run' (by simpa using hj) ?_)
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega

theorem placeIn_row (least : Nat) :
    ∀ (rs : List (List (Vt.Row × Vt.End))) (before i x : Nat) (p : Bool),
      i < rs.flatten.length →
        (Vt.Ref.placeIn least rs before i x p).1 <
          before + (rs.flatMap (Vt.Ref.relaidRun least)).length := by
  intro rs
  induction rs with
  | nil =>
    intro before i x p hi; simp at hi
  | cons run rest ih =>
    intro before i x p hi
    simp only [Vt.Ref.placeIn, List.flatMap_cons, List.length_append]
    split
    · rename_i hi'
      split
      · rename_i hl
        have : Vt.Ref.relaidRun least run = run := by
          unfold Vt.Ref.relaidRun
          rw [ite_eq_left hl]
        rw [this]
        dsimp only
        omega
      · rename_i hl
        dsimp only
        have h1 :=
          wrappedAt_row (max least (Vt.Ref.runWidth run)) (Vt.lines run).flatten
            ((Vt.linesOf true none (run.take i)).flatten.length + x) p
        have h2 :
          (Vt.wrapLine (max least (Vt.Ref.runWidth run)) .hard default
                (Vt.Ref.glyphsOf (Vt.lines run).flatten)).length ≤
            (Vt.Ref.relaidRun least run).length := by
          unfold Vt.Ref.relaidRun
          rw [ite_eq_right hl, List.length_append]
          omega
        omega
    · rename_i hi'
      simp only [List.flatten_cons, List.length_append] at hi
      have := ih (before + (Vt.Ref.relaidRun least run).length) (i - run.length) x p (by omega)
      omega

/-! ### The run a cursor's row lies in -/

theorem runWidth_late (L : List (Vt.Row × Vt.End)) (t c : Nat)
    (hL : ∀ k (r : Vt.Row × Vt.End), L[k]? = some r → t ≤ k → r.1.size = c) :
    ∀ j run,
      (Vt.Ref.runs L)[j]? = some run →
        t < ((Vt.Ref.runs L).take (j + 1)).flatten.length → Vt.Ref.runWidth run = c := by
  intro j run hj ht
  have hne : run ≠ [] := runsOf_ne_nil L [] run (List.mem_of_getElem? hj)
  have hlen : j < (Vt.Ref.runs L).length := (List.getElem?_eq_some_iff.mp hj).1
  have htake : (Vt.Ref.runs L).take (j + 1) = (Vt.Ref.runs L).take j ++ [run] := by
    rw [List.take_add_one, hj]
    rfl
  have hsplit :
    L = ((Vt.Ref.runs L).take (j + 1)).flatten ++ ((Vt.Ref.runs L).drop (j + 1)).flatten := by
    rw [← List.flatten_append, List.take_append_drop, runs_flatten]
  generalize hA : ((Vt.Ref.runs L).take (j + 1)).flatten = A at ht hsplit
  have hA' : A = ((Vt.Ref.runs L).take j).flatten ++ run := by
    rw [← hA, htake, List.flatten_append, List.flatten_singleton]
  obtain ⟨r, hr⟩ : ∃ r, run.getLast? = some r := by
    cases h : run.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some r => exact ⟨r, rfl⟩
  have hAr : A.getLast? = some r := by
    rw [hA', List.getLast?_append, hr]
    rfl
  have hk : L[A.length - 1]? = some r := by
    rw [hsplit, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?, hAr]
  unfold Vt.Ref.runWidth
  rw [hr]
  exact hL _ r hk (by omega)

/-! ### `fitCursor` and `fitPlace` -/

theorem fitCursor_col (cols : Nat) (H S : List (Vt.Row × Vt.End)) (x y : Nat) (p : Bool)
    (hc : 1 ≤ cols) (hx : x < cols) (hp : p = true → x + 1 = cols) (hS : ∀ r ∈ S, r.1.size = cols) :
    (Vt.Ref.fitCursor cols H S x y p).2.1 < cols ∧
      ((Vt.Ref.fitCursor cols H S x y p).2.2 = true →
        (Vt.Ref.fitCursor cols H S x y p).2.1 + 1 = cols) := by
  unfold Vt.Ref.fitCursor
  dsimp only
  refine placeIn_col (min 2 cols) cols (Nat.min_le_right _ _) hc _ 0 _ x p hx hp ?_
  intro j run hj hlt
  refine runWidth_late (Vt.Ref.loadedEnds (H ++ S)) H.length cols ?_ j run hj (by omega)
  intro k r hk hle
  have hm := getElem?_loadedEnds (H ++ S) k
  rw [hk, List.getElem?_append_right hle] at hm
  cases hs : S[k - H.length]? with
  | none =>
    rw [hs] at hm
    simp at hm
  | some r' =>
    rw [hs] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    rw [hm]
    exact hS r' (List.mem_of_getElem? hs)

theorem fitCursor_row (cols : Nat) (H S : List (Vt.Row × Vt.End)) (x y : Nat) (p : Bool)
    (hy : y < S.length) : (Vt.Ref.fitCursor cols H S x y p).1 < S.length := by
  unfold Vt.Ref.fitCursor
  dsimp only
  have h :=
    placeIn_row (min 2 cols) (Vt.Ref.runs (Vt.Ref.loadedEnds (H ++ S))) 0 (H.length + y) x p
      (by
        rw [runs_flatten, Vt.length_loadedEnds, List.length_append]; omega)
  have hR := length_relay (min 2 cols) (H ++ S)
  unfold Vt.Ref.relay at hR ⊢
  rw [List.length_append] at hR
  omega

theorem clippedAt_col (row : Vt.Row) (x : Nat) (p : Bool) (hs : 1 ≤ row.size) (hx : x < row.size)
    (hp : p = true → x + 1 = row.size) :
    (Vt.Ref.clippedAt row x p).1 < row.size ∧
      ((Vt.Ref.clippedAt row x p).2 = true → (Vt.Ref.clippedAt row x p).1 + 1 = row.size) := by
  unfold Vt.Ref.clippedAt
  dsimp only
  split
  · exact ⟨hx, hp⟩
  · refine ⟨by omega, ?_⟩
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2

/-! ### Rows laid out already -/

theorem relaidRun_laid (least : Nat) (run : List (Vt.Row × Vt.End))
    (h : ∀ r ∈ run, Vt.Ref.laid r.1 = true) : Vt.Ref.relaidRun least run = run := by
  unfold Vt.Ref.relaidRun
  rw [ite_eq_left (List.all_eq_true.mpr h)]

theorem relay_laid (least : Nat) (L : List (Vt.Row × Vt.End)) (h : ∀ r ∈ L, Vt.Ref.laid r.1 = true)
    (hj : Vt.endsLoaded L = true) : Vt.Ref.relay least L = L := by
  have hflat := runs_flatten L
  unfold Vt.Ref.relay
  rw [loadedEnds_of_endsLoaded hj, List.flatMap_def]
  have hmap : (Vt.Ref.runs L).map (Vt.Ref.relaidRun least) = (Vt.Ref.runs L).map id := by
    apply List.map_congr_left
    intro run hrun
    exact
      relaidRun_laid least run fun r hr =>
        h r
          (by
            rw [← hflat]
            exact List.mem_flatten.mpr ⟨run, hrun, hr⟩)
  rw [hmap, List.map_id]
  exact hflat

/-! ### One column: the place does not depend on the wait -/

theorem printed_x_one (cells : List Vt.Cell) : (Vt.Ref.printed 1 cells).x = 0 := by
  have := (xinv_printed 1 (Nat.le_refl 1) cells).1
  omega

theorem wrappedAt_one (text : List Vt.Cell) (o : Nat) :
    (Vt.Ref.wrappedAt 1 text o true).1 = (Vt.Ref.wrappedAt 1 text o false).1 ∧
      (Vt.Ref.wrappedAt 1 text o true).2.1 = (Vt.Ref.wrappedAt 1 text o false).2.1 := by
  by_cases ho : o < text.length
  · have e1 :
      Vt.Ref.wrappedAt 1 text o true =
        ((Vt.Ref.printed 1 (text.take (o + 1))).done.length,
          (Vt.Ref.printed 1 (text.take (o + 1))).x,
          (Vt.Ref.printed 1 (text.take (o + 1))).pending) := by
      unfold Vt.Ref.wrappedAt
      rw [ite_eq_left ho]
      rfl
    have e2 :
      (Vt.Ref.wrappedAt 1 text o false).1 = (Vt.Ref.printed 1 (text.take (o + 1))).done.length ∧
        (Vt.Ref.wrappedAt 1 text o false).2.1 = 0 := by
      unfold Vt.Ref.wrappedAt
      rw [ite_eq_left ho]
      exact ⟨rfl, Nat.zero_min _⟩
    rw [e1, e2.1, e2.2, printed_x_one]
    exact ⟨rfl, rfl⟩
  · unfold Vt.Ref.wrappedAt
    rw [ite_eq_right ho, ite_eq_right ho]
    exact ⟨rfl, rfl⟩

end

/-! ## Rows laid out already

The reference keeps them, the history within the cap and the cursor where it is, so that a state
laid out shows what it shows (`Ref.FitShows` of itself) and its place is its cursor. The branch
of the fit that keeps a state laid out rests on these. -/

section

theorem mainShown_laid (least : Nat) (H S : List (Vt.Row × Vt.End))
    (h : ∀ r ∈ H ++ S, Vt.Ref.laid r.1 = true) (hj : Vt.endsLoaded (H ++ S) = true) :
    Vt.Ref.mainShown least H S = S := by
  unfold Vt.Ref.mainShown Vt.newest
  rw [relay_laid _ _ h hj]
  have : (H ++ S).length - S.length = H.length := by simp
  rw [this, List.drop_left]

theorem mainKept_laid (cap least : Nat) (H S : List (Vt.Row × Vt.End))
    (h : ∀ r ∈ H ++ S, Vt.Ref.laid r.1 = true) (hj : Vt.endsLoaded (H ++ S) = true)
    (hc : H.length ≤ cap) : Vt.Ref.mainKept cap least H S = H := by
  unfold Vt.Ref.mainKept Vt.newest
  rw [relay_laid _ _ h hj]
  have : (H ++ S).length - S.length = H.length := by simp
  rw [this, List.take_left, Nat.sub_eq_zero_of_le hc, List.drop_zero]

theorem altRelaid_laid (S : List (Vt.Row × Vt.End)) (h : ∀ r ∈ S, Vt.Ref.laid r.1 = true)
    (hj : Vt.endsLoaded S = true) : Vt.Ref.altRelaid S = S := by
  unfold Vt.Ref.altRelaid
  have hm : S.map (fun r => Vt.Ref.clipped r.1 r.2) = S := by
    conv =>
      rhs; rw [← List.map_id S]
    apply List.map_congr_left
    intro r hr
    unfold Vt.Ref.clipped
    rw [ite_eq_left (h r hr)]
    rfl
  rw [hm, loadedEnds_of_endsLoaded hj]

theorem ended_laid (rows : List Vt.Row) (es : List Vt.End) (h : ∀ r ∈ rows, Vt.Ref.laid r = true) :
    ∀ r ∈ Vt.ended rows es, Vt.Ref.laid r.1 = true := by
  intro r hr
  apply h
  rw [← ended_map_fst rows es]
  exact List.mem_map_of_mem hr

theorem screenOf_laid {V : Type} (rowCount : V → Nat) (getRow : V → Nat → Vt.Row)
    (rowEnd : V → Nat → Vt.End) (v : V) (h : ∀ y < rowCount v, Vt.Ref.laid (getRow v y) = true) :
    ∀ r ∈ Vt.Ref.screenOf rowCount getRow rowEnd v, Vt.Ref.laid r.1 = true := by
  intro r hr
  simp only [Vt.Ref.screenOf, List.mem_map, List.mem_range] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact h y hy

theorem screenOf_getD {V : Type} (rowCount : V → Nat) (getRow : V → Nat → Vt.Row)
    (rowEnd : V → Nat → Vt.End) (v : V) (y : Nat) (hy : y < rowCount v) :
    (Vt.Ref.screenOf rowCount getRow rowEnd v).getD y (#[], .hard) = (getRow v y, rowEnd v y) := by
  simp [Vt.Ref.screenOf, hy]

/-- **A state laid out shows what it shows laid out**: with its screen's rows and its history's
laid out, ending as the door loads them, the alternate screen's alone and the main screen's after
the history's, and its history within the cap. -/
theorem fitShows_self {V : Type} (cap : Nat) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (rowEnd : V → Nat → Vt.End) (scrollback : V → List Vt.Row)
    (historyEnds : V → List Vt.End) (stick : V → Vt.Sticky) (v : V)
    (hS : ∀ y < rowCount v, Vt.Ref.laid (getRow v y) = true)
    (hH : ∀ r ∈ scrollback v, Vt.Ref.laid r = true) (hcap : (scrollback v).length ≤ cap)
    (hjA : (stick v).alt = true → Vt.endsLoaded (Vt.Ref.screenOf rowCount getRow rowEnd v) = true)
    (hjM :
      (stick v).alt = false →
        Vt.endsLoaded
            (Vt.ended (scrollback v) (historyEnds v) ++ Vt.Ref.screenOf rowCount getRow rowEnd v) =
          true) :
    Vt.Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick v v := by
  have hS' := screenOf_laid rowCount getRow rowEnd v hS
  have hH' := ended_laid (scrollback v) (historyEnds v) hH
  have hall :
    ∀ r ∈ Vt.ended (scrollback v) (historyEnds v) ++ Vt.Ref.screenOf rowCount getRow rowEnd v,
      Vt.Ref.laid r.1 = true := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hH' r h
    · exact hS' r h
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro y hy
    unfold Vt.Ref.fitRows
    by_cases ha : (stick v).alt = true
    · rw [ite_eq_left ha, altRelaid_laid _ hS' (hjA ha),
        screenOf_getD rowCount getRow rowEnd v y hy]
    · rw [ite_eq_right ha, mainShown_laid _ _ _ hall (hjM (Bool.eq_false_iff.mpr ha)),
        screenOf_getD rowCount getRow rowEnd v y hy]
  · intro halt
    rw [mainKept_laid cap _ _ _ hall (hjM halt)
        (by
          rw [ended_length]; exact hcap)]

theorem placeIn_laid (least : Nat) :
    ∀ (rs : List (List (Vt.Row × Vt.End))) (before i x : Nat) (p : Bool),
      (∀ run ∈ rs, ∀ r ∈ run, Vt.Ref.laid r.1 = true) →
        Vt.Ref.placeIn least rs before i x p = (before + i, x, p)
  | [], before, i, x, p, _ => rfl
  | run :: rest, before, i, x, p, h => by
    have hrun : ∀ r ∈ run, Vt.Ref.laid r.1 = true := h run (List.mem_cons_self ..)
    by_cases hi : i < run.length
    · simp only [Vt.Ref.placeIn, hi, ite_true, List.all_eq_true.mpr hrun]
    · simp only [Vt.Ref.placeIn, hi, ite_false]
      rw [relaidRun_laid least run hrun,
        placeIn_laid least rest _ _ x p (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      congr 1
      omega

theorem fitCursor_laid (cols : Nat) (H S : List (Vt.Row × Vt.End)) (x y : Nat) (p : Bool)
    (h : ∀ r ∈ H ++ S, Vt.Ref.laid r.1 = true) (hj : Vt.endsLoaded (H ++ S) = true) :
    Vt.Ref.fitCursor cols H S x y p = (y, x, p) := by
  unfold Vt.Ref.fitCursor
  have hruns : ∀ run ∈ Vt.Ref.runs (H ++ S), ∀ r ∈ run, Vt.Ref.laid r.1 = true := by
    intro run hrun r hr
    apply h
    rw [← runs_flatten (H ++ S)]
    exact List.mem_flatten.mpr ⟨run, hrun, hr⟩
  dsimp only
  rw [loadedEnds_of_endsLoaded hj, placeIn_laid _ _ 0 _ x p hruns, relay_laid _ _ h hj]
  simp only [List.length_append]
  congr 1
  omega

/-- **A state laid out keeps its place**: its cursor, holding as it holds, with its screen's rows,
its history's and the cursor's row laid out, and the main screen's rows ending as the door loads
them after the history's. -/
theorem fitPlace_laid {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (rowEnd : V → Nat → Vt.End) (cursorPos : V → Nat × Nat)
    (cursorHolds : V → Bool) (scrollback : V → List Vt.Row) (historyEnds : V → List Vt.End)
    (stick : V → Vt.Sticky) (getModes : V → Vt.Modes) (v : V)
    (hS : ∀ y < rowCount v, Vt.Ref.laid (getRow v y) = true)
    (hH : ∀ r ∈ scrollback v, Vt.Ref.laid r = true)
    (hrow : Vt.Ref.laid (getRow v (cursorPos v).2) = true)
    (hjM :
      (stick v).alt = false →
        Vt.endsLoaded
            (Vt.ended (scrollback v) (historyEnds v) ++ Vt.Ref.screenOf rowCount getRow rowEnd v) =
          true) :
    Vt.Ref.fitPlace feed colCount rowCount getRow rowEnd cursorPos cursorHolds scrollback
        historyEnds stick getModes v =
      (cursorPos v, cursorHolds v) := by
  have hS' := screenOf_laid rowCount getRow rowEnd v hS
  have hH' := ended_laid (scrollback v) (historyEnds v) hH
  have hall :
    ∀ r ∈ Vt.ended (scrollback v) (historyEnds v) ++ Vt.Ref.screenOf rowCount getRow rowEnd v,
      Vt.Ref.laid r.1 = true := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hH' r h
    · exact hS' r h
  unfold Vt.Ref.fitPlace
  dsimp only
  split
  · rfl
  · rename_i hs
    split
    · unfold Vt.Ref.clippedAt
      simp only [hrow, ite_true]
    · split
      · rename_i hna ho
        have hr1 : (Vt.Ref.region feed cursorPos v).1 ≤ (cursorPos v).2 :=
          Decidable.byContradiction fun hn => hs (by simp [ho, hn])
        have hr2 : (cursorPos v).2 ≤ (Vt.Ref.region feed cursorPos v).2 :=
          Decidable.byContradiction fun hn => hs (by simp [ho, hn])
        rw [fitCursor_laid _ _ _ _ _ _ hall (hjM (Bool.eq_false_iff.mpr hna))]
        dsimp only
        rw [show
            min (max (cursorPos v).2 (Vt.Ref.region feed cursorPos v).1)
                (Vt.Ref.region feed cursorPos v).2 =
              (cursorPos v).2
            by omega]
      · rename_i hna _
        rw [fitCursor_laid _ _ _ _ _ _ hall (hjM (Bool.eq_false_iff.mpr hna))]

end

/-! ## What the fit keeps

The screens it shows (`Ref.FitShows`) and the cursor it leaves waiting. -/

section

/-! ### The two branches -/

theorem fit_of_laid {v : Vt} (h : v.laidOut = true) : v.fit = v.settleCursors := by
  unfold Vt.fit
  rw [ite_eq_left h]

theorem fit_of_not {v : Vt} (h : v.laidOut = false) : v.fit = v.relayout := by
  unfold Vt.fit
  rw [ite_eq_right
      (by
        rw [h]; decide)]

theorem relayout_none {v : Vt} (h : v.altGrid = none) :
    v.relayout =
      { v with
        grid :=
          ((Ref.mainShown (min 2 v.cols) (ended v.sb.toList v.sb.endsList)
                  (rowsEnded v.grid v.ends v.rows v.cols v.pen)).map
              (·.1)).toArray,
        ends :=
          ((Ref.mainShown (min 2 v.cols) (ended v.sb.toList v.sb.endsList)
                  (rowsEnded v.grid v.ends v.rows v.cols v.pen)).map
              (·.2)).toArray,
        sb :=
          Ring.ofEnded
            (Ref.mainKept sbCap (min 2 v.cols) (ended v.sb.toList v.sb.endsList)
              (rowsEnded v.grid v.ends v.rows v.cols v.pen)),
        cursor :=
          v.relaid v.modes.origin (ended v.sb.toList v.sb.endsList)
            (rowsEnded v.grid v.ends v.rows v.cols v.pen) v.cursor,
        saved :=
          { v.saved with
            cur :=
              v.relaid false (ended v.sb.toList v.sb.endsList)
                (rowsEnded v.grid v.ends v.rows v.cols v.saved.pen) v.saved.cur },
        altKept :=
          ((Ref.altRelaid (rowsEnded v.altKept v.keptEnds v.rows v.cols v.pen)).map (·.1)).toArray,
        keptEnds :=
          ((Ref.altRelaid (rowsEnded v.altKept v.keptEnds v.rows v.cols v.pen)).map (·.2)).toArray,
        altSaved :=
          { v.altSaved with
            cur :=
              v.clipped false (v.altKept.getD v.altSaved.cur.y (blankRow v.cols v.altSaved.pen))
                v.altSaved.cur } } := by
  unfold Vt.relayout
  rw [h]

theorem relayout_some {v : Vt} {g : Array Row} {s : Saved} (h : v.altGrid = some (g, s)) :
    v.relayout =
      { v with
        grid := ((Ref.altRelaid (rowsEnded v.grid v.ends v.rows v.cols v.pen)).map (·.1)).toArray,
        ends := ((Ref.altRelaid (rowsEnded v.grid v.ends v.rows v.cols v.pen)).map (·.2)).toArray,
        cursor :=
          v.clipped v.modes.origin (v.grid.getD v.cursor.y (blankRow v.cols v.pen)) v.cursor,
        saved :=
          { v.saved with
            cur :=
              v.clipped false (v.grid.getD v.saved.cur.y (blankRow v.cols v.saved.pen))
                v.saved.cur },
        altGrid :=
          some
            (((Ref.mainShown (min 2 v.cols) (ended v.sb.toList v.sb.endsList)
                      (rowsEnded g v.stashEnds v.rows v.cols v.pen)).map
                  (·.1)).toArray,
              { s with
                cur :=
                  v.relaid false (ended v.sb.toList v.sb.endsList)
                    (rowsEnded g v.stashEnds v.rows v.cols s.pen) s.cur }),
        stashEnds :=
          ((Ref.mainShown (min 2 v.cols) (ended v.sb.toList v.sb.endsList)
                  (rowsEnded g v.stashEnds v.rows v.cols v.pen)).map
              (·.2)).toArray,
        sb :=
          Ring.ofEnded
            (Ref.mainKept sbCap (min 2 v.cols) (ended v.sb.toList v.sb.endsList)
              (rowsEnded g v.stashEnds v.rows v.cols v.pen)) } := by
  unfold Vt.relayout
  rw [h]

/-! ### What a fit keeps -/

/-- A fit changes the screens, how their rows end, the history and the cursors, and keeps every
other field. -/
theorem fit_frame (v : Vt) :
    v.fit.cols = v.cols ∧
      v.fit.rows = v.rows ∧
      v.fit.pen = v.pen ∧
      v.fit.modes = v.modes ∧
      v.fit.top = v.top ∧
      v.fit.bot = v.bot ∧
      v.fit.tabs = v.tabs ∧
      v.fit.title = v.title ∧
      v.fit.g0Line = v.g0Line ∧
      v.fit.g1Line = v.g1Line ∧
      v.fit.shiftOut = v.shiftOut ∧
      v.fit.pstate = v.pstate ∧
      v.fit.u8need = v.u8need ∧
      v.fit.last = v.last ∧ v.fit.slots = v.slots ∧ v.fit.altGrid.isSome = v.altGrid.isSome := by
  cases hl : v.laidOut
  · rw [fit_of_not hl]
    cases ha : v.altGrid with
    | none =>
      rw [relayout_none ha]
      exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [ha]⟩
    | some p =>
      obtain ⟨g, s⟩ := p
      rw [relayout_some ha]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [fit_of_laid hl]
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        settleCursors_isSome v⟩

/-- What `fit_relays` asks a fit to keep besides the screens and the cursor. -/
theorem fit_fields (v : Vt) :
    v.fit.getPen = v.getPen ∧
      v.fit.getModes = v.getModes ∧
      v.fit.getSlots = v.getSlots ∧
      v.fit.windowTitle = v.windowTitle ∧
      v.fit.repeats = v.repeats ∧ v.fit.atBoundary = v.atBoundary := by
  obtain ⟨_, _, hp, hm, _, _, _, ht, _, _, _, hs, hu, hl, hsl, _⟩ := fit_frame v
  refine ⟨hp, hm, hsl, ht, hl, ?_⟩
  unfold Vt.atBoundary
  rw [hs, hu]

/-! ### A cursor that holds away from the last column -/

theorem stays_holds (v : Vt) (o : Bool) (c : Cursor) (hw : c.pending = true)
    (hx : c.x + 1 ≠ v.cols) : v.stays o c = true := by
  unfold Vt.stays
  simp [hw, hx]

/-- **A fit leaves a cursor that holds away from the last column where it is.** -/
theorem fit_holds (v : Vt) (hw : v.cursor.pending = true) (hx : v.cursor.x + 1 ≠ v.cols) :
    v.fit.cursor = v.cursor := by
  cases hl : v.laidOut
  · rw [fit_of_not hl]
    cases ha : v.altGrid with
    | none =>
      rw [relayout_none ha]
      show v.relaid _ _ _ v.cursor = v.cursor
      unfold Vt.relaid
      rw [ite_eq_left (stays_holds v _ _ hw hx)]
      exact settled_eq_self fun _ => hw
    | some p =>
      obtain ⟨g, s⟩ := p
      rw [relayout_some ha]
      show v.clipped _ _ v.cursor = v.cursor
      unfold Vt.clipped
      rw [ite_eq_left (stays_holds v _ _ hw hx)]
      exact settled_eq_self fun _ => hw
  · rw [fit_of_laid hl]
    exact settled_eq_self fun _ => hw

/-! ### Rows, read back -/

theorem ended_unzip : ∀ h : List (Row × End), ended (h.map Prod.fst) (h.map Prod.snd) = h
  | [] => rfl
  | (r, e) :: t => by
    show (r, e) :: ended (t.map Prod.fst) (t.map Prod.snd) = (r, e) :: t
    rw [ended_unzip t]

theorem ofEnded_toList (h : List (Row × End)) : (Ring.ofEnded h).toList = h.map Prod.fst := by
  simp [Ring.ofEnded, Ring.toList]

theorem ofEnded_endsList (h : List (Row × End)) : (Ring.ofEnded h).endsList = h.map Prod.snd := by
  simp [Ring.ofEnded, Ring.endsList, Ring.endsArr]

theorem ended_ofEnded (h : List (Row × End)) :
    ended (Ring.ofEnded h).toList (Ring.ofEnded h).endsList = h := by
  rw [ofEnded_toList, ofEnded_endsList, ended_unzip]

theorem endsHard_append {A B : List (Row × End)} (hB : EndsHard B) : EndsHard (A ++ B) := by
  unfold EndsHard at *
  rw [List.getLast?_append]
  cases h : B.getLast? with
  | none =>
    rw [h] at hB; simp at hB
  | some r =>
    rw [h] at hB
    simpa using hB

theorem endsHard_ne {A : List (Row × End)} (h : EndsHard A) : A ≠ [] := by
  rintro rfl
  simp [EndsHard] at h

/-- The rows of `L` stored as an array of rows and one of ends, read back through `getD` and
`endOf`: `L`'s, when `L` is a screen's worth whose last row ends hard. -/
theorem read_rows (L : List (Row × End)) (rows cols : Nat) (p : Pen) (hlen : L.length = rows)
    (hlast : 1 ≤ rows → EndsHard L) (y : Nat) (hy : y < rows) :
    ((L.map (·.1)).toArray.getD y (blankRow cols p), endOf (L.map (·.2)).toArray rows y) =
      L.getD y (#[], .hard) := by
  have hyL : y < L.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyL, Option.getD_some]
  refine Prod.ext ?_ ?_
  · show (L.map (·.1)).toArray.getD y (blankRow cols p) = L[y].1
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hyL]
    rfl
  · show endOf (L.map (·.2)).toArray rows y = L[y].2
    unfold endOf
    split
    · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem hyL]
      rfl
    · have hy1 : y = L.length - 1 := by omega
      have h := hlast (by omega)
      unfold EndsHard at h
      rw [List.getLast?_eq_getElem?, ← hy1, List.getElem?_eq_getElem hyL] at h
      simp at h
      exact h.symm

theorem rowsEnded_length (g : Array Row) (es : Array End) (rows cols : Nat) (p : Pen) :
    (rowsEnded g es rows cols p).length = rows := by simp [rowsEnded]

theorem rowsEnded_endsHard (g : Array Row) (es : Array End) (rows cols : Nat) (p : Pen)
    (hr : 1 ≤ rows) : EndsHard (rowsEnded g es rows cols p) := by
  unfold EndsHard rowsEnded
  rw [List.getLast?_map, List.getLast?_range, ite_eq_right (by omega)]
  show some (endOf es rows (rows - 1)) = some .hard
  unfold endOf
  rw [ite_eq_right (by omega)]

/-- Rows that end as the door loads them, some at least, end hard. -/
theorem endsHard_of_endsLoaded {L : List (Row × End)} (h : endsLoaded L = true)
    (hL : 0 < L.length) : EndsHard L := by
  unfold EndsHard
  cases hr : L.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hr
    rw [hr, List.length_nil] at hL
    exact absurd hL (Nat.lt_irrefl 0)
  | some r => rw [Option.map_some, hard_of_endsLoaded h hr]

theorem relay_endsHard (least : Nat) (L : List (Row × End)) (h : EndsHard L) :
    EndsHard (Ref.relay least L) :=
  endsHard_of_endsLoaded (endsLoaded_relay least L)
    (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (endsHard_ne h)) (length_relay least L))

theorem mainShown_endsHard (least : Nat) (H S : List (Row × End)) (h : EndsHard S) :
    EndsHard (Ref.mainShown least H S) := by
  have hR := relay_endsHard least (H ++ S) (endsHard_append h)
  have hlen := length_relay least (H ++ S)
  have hS : 0 < S.length := List.length_pos_iff.mpr (endsHard_ne h)
  unfold Ref.mainShown newest
  unfold EndsHard at hR ⊢
  rw [List.getLast?_drop,
    ite_eq_right
      (by
        simp only [List.length_append] at hlen; omega)]
  exact hR

theorem altRelaid_endsHard (S : List (Row × End)) (h : EndsHard S) : EndsHard (Ref.altRelaid S) :=
  endsHard_of_endsLoaded (endsLoaded_altRelaid S)
    (by
      rw [length_altRelaid]; exact List.length_pos_iff.mpr (endsHard_ne h))

theorem altRelaid_length (S : List (Row × End)) : (Ref.altRelaid S).length = S.length :=
  length_altRelaid S

/-! ### Laid out already -/

theorem laidOut_parts {v : Vt} (h : v.laidOut = true) :
    v.grid.size = v.rows ∧
      (∀ r ∈ v.grid, Ref.laid r = true) ∧
      (∀ r ∈ v.sb.data, Ref.laid r = true) ∧
      v.sb.data.size ≤ sbCap ∧
      (v.altGrid = none → v.altKept.size = v.rows ∧ ∀ r ∈ v.altKept, Ref.laid r = true) ∧
      (∀ g s, v.altGrid = some (g, s) → g.size = v.rows ∧ ∀ r ∈ g, Ref.laid r = true) ∧
      v.endsJudged = true := by
  unfold Vt.laidOut at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.mem_toList_iff,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h4, h5, ?_, ?_, h6⟩
  · intro hn
    rw [hn] at h3
    simpa only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.mem_toList_iff] using h3
  · intro g s hs
    rw [hs] at h3
    simpa only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.mem_toList_iff] using h3

/-- With its ends judged and the main screen shown, a state's history's rows and its screen's end
as the door loads them. -/
theorem judged_main {v : Vt} (hj : v.endsJudged = true) (h : v.altGrid = none) :
    endsLoaded
        (ended v.scrollback v.historyEnds ++ Ref.screenOf Vt.rowCount Vt.getRow Vt.rowEnd v) =
      true := by
  unfold Vt.endsJudged at hj
  rw [h] at hj
  dsimp only at hj
  rw [Bool.and_eq_true] at hj
  exact hj.1

/-- A state that does not show the alternate screen stashes none. -/
theorem altGrid_of_stick {v : Vt} (ha : (stick v).alt = false) : v.altGrid = none := by
  cases hv : v.altGrid with
  | none => rfl
  | some _ => simp [stick, hv] at ha

/-- With its ends judged, the rows of the screen a state shows end as the door loads them. -/
theorem judged_shown {v : Vt} (hj : v.endsJudged = true) :
    endsLoaded (Ref.screenOf Vt.rowCount Vt.getRow Vt.rowEnd v) = true := by
  rcases h : v.altGrid with _ | ⟨_, _⟩
  · exact endsLoaded_of_append (judged_main hj h)
  · unfold Vt.endsJudged at hj
    rw [h] at hj
    dsimp only at hj
    rw [Bool.and_eq_true] at hj
    exact hj.1

theorem width_space : Ref.width ' ' = 1 := by decide +kernel

theorem glyphOf_erased (p : Pen) : Ref.glyphOf (Cell.erased p) = Cell.erased p := by
  have hp : Render.Printable ' ' := by decide
  have hw : Ref.width ' ' ≠ 0 := by
    rw [width_space]; decide
  unfold Ref.glyphOf
  split
  · simp [Cell.erased, Ref.keptMarks, Ref.glyphWidth, width_space]
  · rename_i h
    exact (h ⟨hp, hw⟩).elim

theorem getD_blankRow (cols : Nat) (p : Pen) (x : Nat) (hx : x < cols) :
    (blankRow cols p).getD x default = Cell.erased p := by
  unfold blankRow
  rw [Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem
      (by
        rw [Array.size_replicate]; exact hx),
    Option.getD_some, Array.getElem_replicate]

theorem laid_blankRow (cols : Nat) (p : Pen) : Ref.laid (blankRow cols p) = true := by
  unfold Ref.laid
  rw [List.all_eq_true]
  intro x hx
  have hx' : x < cols := by
    rw [List.mem_range] at hx
    simpa [blankRow] using hx
  simp only [getD_blankRow cols p x hx', glyphOf_erased]
  simp [Cell.erased]

theorem scrollback_laid {v : Vt} (h : ∀ r ∈ v.sb.data, Ref.laid r = true) :
    ∀ r ∈ v.scrollback, Ref.laid r = true := by
  intro r hr
  apply h
  unfold Vt.scrollback Ring.toList at hr
  rw [← Array.mem_toList_iff]
  rcases List.mem_append.mp hr with h' | h'
  · exact List.mem_of_mem_drop h'
  · exact List.mem_of_mem_take h'

theorem scrollback_length (v : Vt) : v.scrollback.length = v.sb.data.size := by
  unfold Vt.scrollback Ring.toList
  simp only [List.length_append, List.length_drop, List.length_take, Array.length_toList]
  omega

theorem getRow_laid {v : Vt} (hl : ∀ r ∈ v.grid, Ref.laid r = true) (y : Nat) :
    Ref.laid (v.getRow y) = true := by
  unfold Vt.getRow Array.getD
  split
  · rename_i hy
    exact hl _ (Array.getElem_mem hy)
  · exact laid_blankRow _ _

/-! ### The screens a fit shows -/

theorem screenOf_eq (v : Vt) :
    Ref.screenOf Vt.rowCount Vt.getRow Vt.rowEnd v = rowsEnded v.grid v.ends v.rows v.cols v.pen :=
  rfl

theorem shows_laid {v : Vt} (h : v.laidOut = true) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick v v := by
  obtain ⟨_, hl, hsb, hcap, _, _, hj⟩ := laidOut_parts h
  exact
    fitShows_self sbCap _ _ _ _ _ _ _ v (fun y _ => getRow_laid hl y) (scrollback_laid hsb)
      (by
        rw [scrollback_length]; exact hcap)
      (fun _ => judged_shown hj) (fun ha => judged_main hj (altGrid_of_stick ha))

/-- Settling the cursors keeps the sticky fields. -/
theorem stick_settleCursors (v : Vt) : stick v.settleCursors = stick v := by
  unfold stick
  rw [settleCursors_isSome]
  rfl

/-- What a state shows does not hang on where its cursors wait to wrap (`Vt.settleCursors`). -/
theorem fitShows_settleCursors {u w : Vt}
    (h :
      Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
        stick u w) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick u.settleCursors w :=
  ⟨h.1, h.2.1, (stick_settleCursors u).trans h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Settling the cursors, then showing the alternate screen, settles the cursors it shows. -/
theorem settleCursors_toAlt (v : Vt) : v.settleCursors.toAlt = v.toAlt.settleCursors := by
  unfold Vt.toAlt
  rw [settleCursors_isSome]
  by_cases h : v.altGrid.isSome = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- Settling the cursors, then showing the main screen, settles the cursors it shows. -/
theorem settleCursors_toMain (v : Vt) : v.settleCursors.toMain = v.toMain.settleCursors := by
  unfold Vt.toMain
  cases h : v.altGrid with
  | none =>
    have hs : v.settleCursors.altGrid = none := by simp [Vt.settleCursors, h]
    rw [hs]
  | some p =>
    obtain ⟨g, s⟩ := p
    have hs : v.settleCursors.altGrid = some (g, { s with cur := s.cur.settled }) := by
      simp [Vt.settleCursors, h]
    rw [hs]
    rfl

theorem shows_none {v : Vt} (h : v.altGrid = none) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick v.relayout v := by
  have halt : (stick v).alt = false := by simp [stick, h]
  rw [relayout_none h]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro y hy
    unfold Ref.fitRows
    rw [ite_eq_right
        (by
          rw [halt]; decide),
      screenOf_eq]
    exact
      read_rows _ v.rows v.cols v.pen (by rw [shown_length, rowsEnded_length])
        (fun hr => mainShown_endsHard _ _ _ (rowsEnded_endsHard _ _ _ _ _ hr)) y hy
  · intro _
    rw [screenOf_eq]
    exact ended_ofEnded _

theorem shows_some {v : Vt} {g : Array Row} {s : Saved} (h : v.altGrid = some (g, s)) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick v.relayout v := by
  have halt : (stick v).alt = true := by simp [stick, h]
  rw [relayout_some h]
  refine ⟨rfl, rfl, by simp [stick, h], ?_, ?_⟩
  · intro y hy
    unfold Ref.fitRows
    rw [ite_eq_left halt, screenOf_eq]
    exact
      read_rows _ v.rows v.cols v.pen (by rw [altRelaid_length, rowsEnded_length])
        (fun hr => altRelaid_endsHard _ (rowsEnded_endsHard _ _ _ _ _ hr)) y hy
  · intro ha
    rw [halt] at ha
    cases ha

/-- **A fit shows what the state shows, laid out** (`Ref.FitShows`). -/
theorem fit_shows (v : Vt) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick v.fit v := by
  cases hl : v.laidOut
  · rw [fit_of_not hl]
    cases ha : v.altGrid with
    | none => exact shows_none ha
    | some p =>
      obtain ⟨g, s⟩ := p
      exact shows_some ha
  · rw [fit_of_laid hl]
    exact fitShows_settleCursors (shows_laid hl)

end

/-! ## The sequences `Vt.Relayed` feeds

Each as an equation of states, from a quiet state between sequences. -/

section

open Terminal.Render

theorem csiDispatch_cup (v : Vt) (s : CsiState) :
    v.csiDispatch s 0x48 =
      if s.ignore || !s.takes 0x48 then v else v.moveTo (s.arg 1 1 - 1) (s.arg 0 1 - 1) := by
  rfl

/-- Under origin mode, CUP `a`;1 puts the cursor on row `a` of the scroll region, or on its bottom
row when that is past it. -/
theorem cup_row {v : Vt} (a : Nat) (ha : a ≤ 65535) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (ho : v.modes.origin = true) :
    (Vt.cursorPos (v.feed (Ref.Seq.bytes (.cup a 1)))).2 =
      min (v.top + (Ref.count a - 1)) v.bot := by
  obtain ⟨t, p, hp, hi, h0, _, hf⟩ :=
    Conform.csi2 (v := v) a 1 0x48 ha (by decide) (by decide) (by decide) hg hu
  show (Vt.cursorPos (v.feed (Ref.csi [a, 1] 0x48))).2 = _
  rw [hf, csiDispatch_cup, ite_eq_right (by simp [hi, CsiState.takes, hp])]
  show
    min ((if v.modes.origin then v.top else 0) + (t.arg 0 1 - 1))
        (if v.modes.origin then v.bot else v.rows - 1) =
      _
  rw [ho, h0]
  rfl

/-- **The scroll region, as the cursor tells it under origin mode** (`Ref.region`), is the fit's
(`Vt.region`). -/
theorem region_eq {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (ho : v.modes.origin = true) : Ref.region Vt.feed Vt.cursorPos v = v.region := by
  unfold Ref.region
  rw [cup_row 1 (by decide) hg hu ho, cup_row 1000 (by decide) hg hu ho]
  rfl

theorem screens_bytes (on : Bool) : Ref.Seq.bytes (.set .altScreen on) = modeSet 47 on := by
  show [0x1B, 0x5B, 0x3F] ++ Ref.dec 47 ++ [if on then 0x68 else 0x6C] = _
  rw [Conform.dec_eq_digits]
  rfl

/-- Mode 47 set shows the alternate screen (`Vt.toAlt`). -/
theorem screens_on_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (Ref.Seq.bytes (.set .altScreen true)) =
      { v.toAlt with
        pstate := .ground, last := none } := by
  rw [screens_bytes, modeSet_feed_eq 47 true (by decide) (by decide) hg hu]
  rfl

/-- Mode 47 reset shows the main screen (`Vt.toMain`). -/
theorem screens_off_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (Ref.Seq.bytes (.set .altScreen false)) =
      { v.toMain with
        pstate := .ground, last := none } := by
  rw [screens_bytes, modeSet_feed_eq 47 false (by decide) (by decide) hg hu]
  rfl

/-- DECRC restores what DECSC saved (`Vt.restoreCursor`). -/
theorem decrc_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (Ref.Seq.bytes .decrc) =
      { v.restoreCursor with
        pstate := .ground, last := none } := by
  show v.feed [0x1B, 0x38] = _
  rw [Conform.esc_feed_ground 0x38 hg hu rfl hu]
  rfl

/-- CHA `n` sets the column, its parameter read as the parser reads it, at most 65535. -/
theorem cha_feed {w : Vt} (n : Nat) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (Ref.Seq.bytes (.cha n)) =
      { w.setCol (min (Ref.count n) 65535 - 1) with last := none } := by
  rw [show Ref.Seq.bytes (.cha n) = [0x1B, 0x5B] ++ (digits n ++ [(0x47 : UInt8)]) from by
      show [0x1B, 0x5B] ++ Ref.dec n ++ [0x47] = _
      rw [Conform.dec_eq_digits, List.append_assoc],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq n 0x47 (by decide) (by decide) (v := { w with pstate := .csi {} }) rfl hu rfl
      rfl (by decide)]
  change
    {
        (Vt.setCol { w with pstate := .csi { cur := min n 65535, haveCur := true } })
          (({ params := #[(min n 65535, false)] } : CsiState).arg 0 1 - 1) with
        pstate := .ground, last := none } =
      _
  rw [arg_of_one_of 1 rfl]
  have hA : (if min n 65535 = 0 then 1 else min n 65535) = min (Ref.count n) 65535 := by
    unfold Ref.count
    split <;> split <;> omega
  rw [hA]
  unfold Vt.setCol
  rw [hg]

/-- **CHA `x + 1`, then HT**: the column the tab stops after the column CHA sets give. -/
theorem tab_col {w : Vt} (x : Nat) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    (Vt.cursorPos (w.feed (Ref.Seq.bytes (.cha (x + 1)) ++ Ref.Seq.bytes .ht))).1 =
      min (nextTabStop w.tabs w.cols (min (min (Ref.count (x + 1)) 65535 - 1) (w.cols - 1) + 1))
        (w.cols - 1) := by
  rw [feed_append, cha_feed (x + 1) hg hu, show Ref.Seq.bytes .ht = [0x09] from rfl,
    Conform.ctl_feed 0x09 (by decide) (by decide) (by exact hg) (by exact hu)]
  rfl

end

/-! ## The fit between sequences

What `Vt.Relayed` asks of a fit between sequences, its fourth conjunct: where the cursor goes,
the screen each mode switch shows, what DECRC restores and where HT stops. -/

section

theorem fit_ground {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.fit.pstate = .ground ∧ v.fit.u8need = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hn, _, _, _⟩ := fit_frame v
  exact ⟨hs.trans hg, hn.trans hu⟩

theorem fit_isSome (v : Vt) : v.fit.altGrid.isSome = v.altGrid.isSome :=
  (fit_frame v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem fit_none {v : Vt} (h : v.altGrid = none) : v.fit.altGrid = none := by
  cases hl : v.laidOut
  · rw [fit_of_not hl, relayout_none h]
    exact h
  · rw [fit_of_laid hl]
    simp [Vt.settleCursors, h]

/-! ### Where the cursor goes (`Ref.fitPlace`) -/

/-- `Ref.fitPlace` of a state between sequences, as the fit reads it: the scroll region under
origin mode is `Vt.region` (`region_eq`). -/
theorem fitPlace_eq {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    Ref.fitPlace Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos Vt.cursorHolds
        Vt.scrollback Vt.historyEnds stick Vt.getModes v =
      if v.stays v.modes.origin v.cursor then ((v.cursor.x, v.cursor.y), v.cursor.pending)
      else
        if v.altGrid.isSome then
          let a := Ref.clippedAt (v.getRow v.cursor.y) v.cursor.x v.cursor.pending
          ((a.1, v.cursor.y), a.2)
        else
          let m :=
            Ref.fitCursor v.cols (ended v.sb.toList v.sb.endsList)
              (rowsEnded v.grid v.ends v.rows v.cols v.pen) v.cursor.x v.cursor.y v.cursor.pending
          ((m.2.1, if v.modes.origin then min (max m.1 v.region.1) v.region.2 else m.1),
            m.2.2) := by
  unfold Ref.fitPlace
  by_cases ho : v.modes.origin = true
  · rw [region_eq hg hu ho]
    simp only [Vt.getModes, ho]
    rfl
  · have hf : v.modes.origin = false := by simpa using ho
    simp only [Vt.getModes, Vt.stays, hf, Bool.false_and, Bool.or_false]
    rfl

/-- **Between sequences, a fit puts the cursor where its cell goes** (`Ref.fitPlace`), holding where
it holds there and waiting to wrap where it holds but where it held without waiting. -/
theorem fit_place {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    Vt.cursorPos v.fit =
        (Ref.fitPlace Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos
            Vt.cursorHolds Vt.scrollback Vt.historyEnds stick Vt.getModes v).1 ∧
      v.fit.cursorHolds =
        (Ref.fitPlace Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos
            Vt.cursorHolds Vt.scrollback Vt.historyEnds stick Vt.getModes v).2 ∧
      v.fit.cursorWaits =
        ((Ref.fitPlace Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos
              Vt.cursorHolds Vt.scrollback Vt.historyEnds stick Vt.getModes v).2 &&
          (v.cursorWaits || !v.cursorHolds)) := by
  cases hl : v.laidOut
  · rw [fit_of_not hl, fitPlace_eq hg hu]
    cases ha : v.altGrid with
    | none =>
      rw [relayout_none ha]
      unfold Vt.relaid
      cases v.stays v.modes.origin v.cursor
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, settled_armed _⟩
    | some p =>
      obtain ⟨g, s⟩ := p
      rw [relayout_some ha]
      unfold Vt.clipped
      cases v.stays v.modes.origin v.cursor
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, settled_armed _⟩
  · rw [fit_of_laid hl]
    obtain ⟨_, hgl, hsb, _, _, _, hj⟩ := laidOut_parts hl
    rw [fitPlace_laid Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos
        Vt.cursorHolds Vt.scrollback Vt.historyEnds stick Vt.getModes v
        (fun y _ => getRow_laid hgl y) (scrollback_laid hsb) (getRow_laid hgl _)
        (fun ha => judged_main hj (altGrid_of_stick ha))]
    exact ⟨rfl, rfl, settled_armed _⟩

/-! ### The other screen (mode 47) -/

theorem toAlt_none {w : Vt} (h : w.altGrid = none) :
    w.toAlt =
      { w with
        altGrid := some (w.grid, w.saved), grid := w.altKept, saved := w.altSaved, altKept := #[],
        altSaved := {}, stashEnds := w.ends, ends := w.keptEnds, keptEnds := #[] } := by
  unfold Vt.toAlt
  rw [h, ite_eq_right (by simp)]

theorem toAlt_some {w : Vt} (h : w.altGrid.isSome = true) : w.toAlt = w := by
  unfold Vt.toAlt
  rw [ite_eq_left h]

theorem toMain_none {w : Vt} (h : w.altGrid = none) : w.toMain = w := by simp only [Vt.toMain, h]

theorem toMain_some {w : Vt} {g : Array Row} {s : Saved} (h : w.altGrid = some (g, s)) :
    w.toMain =
      { w with
        altGrid := none, grid := g, saved := s, altKept := w.grid, altSaved := w.saved,
        ends := w.stashEnds, keptEnds := w.ends, stashEnds := #[] } := by
  simp only [Vt.toMain, h]

/-- Showing the alternate screen keeps every end as judged as it was. -/
theorem endsJudged_toAlt_none {w : Vt} (h : w.altGrid = none) :
    w.toAlt.endsJudged = w.endsJudged := by
  rw [toAlt_none h]
  unfold Vt.endsJudged
  rw [h]
  dsimp only
  rw [Bool.and_comm]

/-- Showing the main screen again keeps every end as judged as it was. -/
theorem endsJudged_toMain_some {w : Vt} {g : Array Row} {s : Saved} (h : w.altGrid = some (g, s)) :
    w.toMain.endsJudged = w.endsJudged := by
  rw [toMain_some h]
  unfold Vt.endsJudged
  rw [h]
  dsimp only
  rw [Bool.and_comm]

/-- What a record shows does not hang on the parser's state or on REP's character. -/
theorem fitShows_ground {u w : Vt}
    (h : Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback
      Vt.historyEnds stick u w) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick { u with pstate := .ground, last := none } { w with pstate := .ground, last := none } :=
  h

theorem shows_toAlt_none {v : Vt} (ha : v.altGrid = none) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick v.fit.toAlt v.toAlt := by
  cases hl : v.laidOut
  · rw [fit_of_not hl, relayout_none ha, toAlt_none ha, toAlt_none (by exact ha)]
    refine ⟨rfl, rfl, rfl, ?_, fun h => absurd h (by simp [stick])⟩
    intro y hy
    show _ = (Ref.altRelaid _).getD y _
    rw [screenOf_eq]
    exact read_rows _ v.rows v.cols v.pen (by rw [altRelaid_length, rowsEnded_length])
      (fun hr => altRelaid_endsHard _ (rowsEnded_endsHard _ _ _ _ _ hr)) y hy
  · rw [fit_of_laid hl, settleCursors_toAlt]
    refine fitShows_settleCursors ?_
    obtain ⟨_, _, hsb, hcap, hK, _, hj⟩ := laidOut_parts hl
    obtain ⟨_, hK'⟩ := hK ha
    have hg : ∀ r ∈ v.toAlt.grid, Ref.laid r = true := by rw [toAlt_none ha]; exact hK'
    have hs : ∀ r ∈ v.toAlt.sb.data, Ref.laid r = true := by rw [toAlt_none ha]; exact hsb
    have hc : v.toAlt.sb.data.size ≤ sbCap := by rw [toAlt_none ha]; exact hcap
    have hj' : v.toAlt.endsJudged = true := (endsJudged_toAlt_none ha).trans hj
    exact fitShows_self sbCap _ _ _ _ _ _ _ v.toAlt (fun y _ => getRow_laid hg y)
      (scrollback_laid hs) (by rw [scrollback_length]; exact hc)
      (fun _ => judged_shown hj') (fun ha' => judged_main hj' (altGrid_of_stick ha'))

theorem shows_toMain_some {v : Vt} {g : Array Row} {s : Saved} (ha : v.altGrid = some (g, s)) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick v.fit.toMain v.toMain := by
  cases hl : v.laidOut
  · rw [fit_of_not hl, relayout_some ha, toMain_some ha, toMain_some (by exact rfl)]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro y hy
      show _ = (Ref.mainShown _ _ _).getD y _
      rw [screenOf_eq]
      exact read_rows _ v.rows v.cols v.pen (by rw [shown_length, rowsEnded_length])
        (fun hr => mainShown_endsHard _ _ _ (rowsEnded_endsHard _ _ _ _ _ hr)) y hy
    · intro _
      rw [screenOf_eq]
      exact ended_ofEnded _
  · rw [fit_of_laid hl, settleCursors_toMain]
    refine fitShows_settleCursors ?_
    obtain ⟨_, _, hsb, hcap, _, hG, hj⟩ := laidOut_parts hl
    obtain ⟨_, hG'⟩ := hG g s ha
    have hg : ∀ r ∈ v.toMain.grid, Ref.laid r = true := by rw [toMain_some ha]; exact hG'
    have hs : ∀ r ∈ v.toMain.sb.data, Ref.laid r = true := by rw [toMain_some ha]; exact hsb
    have hc : v.toMain.sb.data.size ≤ sbCap := by rw [toMain_some ha]; exact hcap
    have hj' : v.toMain.endsJudged = true := (endsJudged_toMain_some ha).trans hj
    exact fitShows_self sbCap _ _ _ _ _ _ _ v.toMain (fun y _ => getRow_laid hg y)
      (scrollback_laid hs) (by rw [scrollback_length]; exact hc)
      (fun _ => judged_shown hj') (fun ha' => judged_main hj' (altGrid_of_stick ha'))

/-- **A fit lays the other screen out too**: mode 47 shows the same screen, laid out, after a fit
as before it. -/
theorem fit_screens {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (on : Bool) :
    Ref.FitShows sbCap Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.scrollback Vt.historyEnds
      stick (v.fit.feed (Ref.Seq.bytes (.set .altScreen on)))
      (v.feed (Ref.Seq.bytes (.set .altScreen on))) := by
  obtain ⟨hg', hu'⟩ := fit_ground hg hu
  cases on
  · rw [screens_off_feed hg' hu', screens_off_feed hg hu]
    refine fitShows_ground (u := v.fit.toMain) (w := v.toMain) ?_
    cases ha : v.altGrid with
    | none =>
      rw [toMain_none (fit_none ha), toMain_none ha]
      exact fit_shows v
    | some p =>
      obtain ⟨g, s⟩ := p
      exact shows_toMain_some ha
  · rw [screens_on_feed hg' hu', screens_on_feed hg hu]
    refine fitShows_ground (u := v.fit.toAlt) (w := v.toAlt) ?_
    cases ha : v.altGrid with
    | none => exact shows_toAlt_none ha
    | some p =>
      have hs : v.altGrid.isSome = true := by rw [ha]; rfl
      rw [toAlt_some ((fit_isSome v).trans hs), toAlt_some hs]
      exact fit_shows v

/-! ### DECRC after mode 47 -/

theorem toAlt_u8need (w : Vt) : w.toAlt.u8need = w.u8need := by
  unfold Vt.toAlt
  split <;> rfl

theorem toMain_u8need (w : Vt) : w.toMain.u8need = w.u8need := by
  unfold Vt.toMain
  split <;> rfl

theorem restore_on_feed {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (Ref.Seq.bytes (.set .altScreen true) ++ Ref.Seq.bytes .decrc) =
      { Vt.restoreCursor ({ w.toAlt with pstate := .ground, last := none } : Vt) with
        pstate := .ground, last := none } := by
  rw [feed_append, screens_on_feed hg hu,
    decrc_feed (by rfl) (by exact (toAlt_u8need w).trans hu)]

theorem restore_off_feed {w : Vt} (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (Ref.Seq.bytes (.set .altScreen false) ++ Ref.Seq.bytes .decrc) =
      { Vt.restoreCursor ({ w.toMain with pstate := .ground, last := none } : Vt) with
        pstate := .ground, last := none } := by
  rw [feed_append, screens_off_feed hg hu,
    decrc_feed (by rfl) (by exact (toMain_u8need w).trans hu)]

theorem restoreCursor_of {w : Vt} (h : w.saved.origin = false) :
    w.restoreCursor =
      { w with
        cursor := w.saved.cur, pen := w.saved.pen, modes := { w.modes with origin := false },
        g0Line := w.saved.g0Line, g1Line := w.saved.g1Line, shiftOut := w.saved.shiftOut } := by
  unfold Vt.restoreCursor Vt.restoreFrom
  rw [h]

theorem saved_eta {s : Saved} (h : s.origin = false) : s = { s with origin := false } := by
  cases s
  cases h
  rfl

/-- `a && b` and `a && c` agree when `b` and `c` agree wherever `a` holds. -/
theorem and_congr_of {a b c : Bool} (h : a = true → b = c) : (a && b) = (a && c) := by
  cases a
  · rfl
  · rw [h rfl]

/-- The rows of a screen that holds as many as it shows do not hang on the pen that would blank
more. -/
theorem rowsEnded_pen {g : Array Row} {es : Array End} {rows cols : Nat} (p q : Pen)
    (h : g.size = rows) : rowsEnded g es rows cols p = rowsEnded g es rows cols q := by
  unfold rowsEnded
  apply List.map_congr_left
  intro y hy
  have hy' : y < g.size := by
    rw [List.mem_range] at hy
    omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy', Option.getD_some]

/-- Whether the rows of screens that hold as many as they show end as the door judges them does
not hang on the pen. -/
theorem endsJudged_pen {v : Vt} (p : Pen) (hg : v.grid.size = v.rows)
    (hk : v.altGrid = none → v.altKept.size = v.rows)
    (ha : ∀ g s, v.altGrid = some (g, s) → g.size = v.rows) :
    Vt.endsJudged { v with pen := p } = v.endsJudged := by
  unfold Vt.endsJudged
  dsimp only
  cases h : v.altGrid with
  | none =>
    dsimp only
    rw [rowsEnded_pen p v.pen hg, rowsEnded_pen p v.pen (hk h)]
  | some x =>
    obtain ⟨g, s⟩ := x
    dsimp only
    rw [rowsEnded_pen p v.pen hg, rowsEnded_pen p v.pen (ha g s h)]

/-- Whether a state is laid out does not hang on its pen. -/
theorem laidOut_pen (v : Vt) (p : Pen) : Vt.laidOut { v with pen := p } = v.laidOut := by
  unfold Vt.laidOut
  dsimp only
  apply and_congr_of
  intro hP
  simp only [Bool.and_eq_true, beq_iff_eq] at hP
  obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩ := hP
  refine endsJudged_pen p h1 (fun hn => ?_) (fun g s hs => ?_)
  · rw [hn] at h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    exact h3.1
  · rw [hs] at h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    exact h3.1

theorem laidOut_toAlt {v : Vt} (ha : v.altGrid = none) : v.toAlt.laidOut = v.laidOut := by
  unfold Vt.laidOut
  rw [endsJudged_toAlt_none ha]
  congr 1
  rw [toAlt_none ha, ha]
  simp only [Bool.and_comm, Bool.and_left_comm]

theorem laidOut_toMain {v : Vt} {g : Array Row} {s : Saved} (ha : v.altGrid = some (g, s)) :
    v.toMain.laidOut = v.laidOut := by
  unfold Vt.laidOut
  rw [endsJudged_toMain_some ha]
  congr 1
  rw [toMain_some ha, ha]
  simp only [Bool.and_comm, Bool.and_left_comm]

theorem laidOut_restore {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (on : Bool) :
    (v.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).laidOut =
      v.laidOut := by
  cases on
  · rw [restore_off_feed hg hu]
    show Vt.laidOut { v.toMain with pen := v.toMain.saved.pen } = v.laidOut
    rw [laidOut_pen v.toMain]
    cases ha : v.altGrid with
    | none => rw [toMain_none ha]
    | some p =>
      obtain ⟨g, s⟩ := p
      exact laidOut_toMain ha
  · rw [restore_on_feed hg hu]
    show Vt.laidOut { v.toAlt with pen := v.toAlt.saved.pen } = v.laidOut
    rw [laidOut_pen v.toAlt]
    cases ha : v.altGrid with
    | none => exact laidOut_toAlt ha
    | some p =>
      have hs : v.altGrid.isSome = true := by rw [ha]; rfl
      rw [toAlt_some hs]

theorem fit_restore_cursor {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (on : Bool)
    (ho : (Vt.getModes (v.feed (Ref.Seq.bytes (.set .altScreen on) ++
      Ref.Seq.bytes .decrc))).origin = false) :
    (v.fit.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).cursor =
      (v.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).fit.cursor := by
  have hR := laidOut_restore hg hu on
  cases hl : v.laidOut
  · rw [fit_of_not hl, fit_of_not (hR.trans hl)]
    obtain ⟨hg', hu'⟩ : v.relayout.pstate = .ground ∧ v.relayout.u8need = 0 := by
      have := fit_ground hg hu
      rwa [fit_of_not hl] at this
    cases on
    · rw [restore_off_feed hg' hu', restore_off_feed hg hu]
      rw [restore_off_feed hg hu] at ho
      cases ha : v.altGrid with
      | none =>
        rw [toMain_none ha] at ho ⊢
        have ho' : v.saved.origin = false := ho
        rw [relayout_none ha, toMain_none (by exact ha), relayout_none (by exact ha),
          restoreCursor_of (by exact ho'), restoreCursor_of (by exact ho')]
        rfl
      | some p =>
        obtain ⟨g, s⟩ := p
        obtain ⟨scur, spen, sorig, sg0, sg1, sso⟩ := s
        rw [toMain_some ha] at ho ⊢
        have ho' : sorig = false := ho
        subst ho'
        rw [relayout_some ha, relayout_none (by exact rfl)]
        rfl
    · rw [restore_on_feed hg' hu', restore_on_feed hg hu]
      rw [restore_on_feed hg hu] at ho
      cases ha : v.altGrid with
      | none =>
        rw [toAlt_none ha] at ho ⊢
        have ho' : v.altSaved.origin = false := ho
        rw [relayout_none ha, toAlt_none (by exact ha), relayout_some (by exact rfl),
          saved_eta ho']
        rfl
      | some p =>
        obtain ⟨g, s⟩ := p
        have hs : v.altGrid.isSome = true := by rw [ha]; rfl
        rw [toAlt_some hs] at ho
        rw [toAlt_some (w := v) hs]
        have ho' : v.saved.origin = false := ho
        rw [relayout_some ha, relayout_some (by exact ha), restoreCursor_of (by exact ho'),
          restoreCursor_of (by exact ho')]
        rfl
  · rw [fit_of_laid hl, fit_of_laid (hR.trans hl)]
    cases on
    · rw [restore_off_feed (w := v.settleCursors) hg hu, restore_off_feed hg hu]
      show v.settleCursors.toMain.saved.cur = v.toMain.saved.cur.settled
      rw [settleCursors_toMain]
      rfl
    · rw [restore_on_feed (w := v.settleCursors) hg hu, restore_on_feed hg hu]
      show v.settleCursors.toAlt.saved.cur = v.toAlt.saved.cur.settled
      rw [settleCursors_toAlt]
      rfl

/-- **A fit puts the cursor DECSC saved for each screen where its cell goes**, holding and waiting
to wrap where it does, as DECRC restores it without origin mode. -/
theorem fit_restore {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (on : Bool)
    (ho : (Vt.getModes (v.feed (Ref.Seq.bytes (.set .altScreen on) ++
      Ref.Seq.bytes .decrc))).origin = false) :
    Vt.cursorPos (v.fit.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)) =
        Vt.cursorPos (v.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).fit ∧
      (v.fit.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).cursorHolds =
        (v.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).fit.cursorHolds ∧
      (v.fit.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).cursorWaits =
        (v.feed (Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc)).fit.cursorWaits := by
  have h := fit_restore_cursor hg hu on ho
  exact
    ⟨by unfold Vt.cursorPos; rw [h], by unfold Vt.cursorHolds; rw [h],
      by unfold Vt.cursorWaits; rw [h]⟩

/-! ### The tab stops -/

/-- **A fit keeps the tab stops**: CHA then HT goes to the same column after a fit as before. -/
theorem fit_tab {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (x : Nat) :
    (Vt.cursorPos (v.fit.feed (Ref.Seq.bytes (.cha (x + 1)) ++ Ref.Seq.bytes .ht))).1 =
      (Vt.cursorPos (v.feed (Ref.Seq.bytes (.cha (x + 1)) ++ Ref.Seq.bytes .ht))).1 := by
  obtain ⟨hc, _, _, _, _, _, ht, _, _, _, _, hs, hn, _, _, _⟩ := fit_frame v
  rw [tab_col x (hs.trans hg) (hn.trans hu), tab_col x hg hu, ht, hc]

end

/-! ## The fit relays what a state shows

`Vt.Relayed` of `Vt.fit`, and the fit keeps the pen, the modes, the character sets, the title,
what REP repeats and whether the state is between sequences. -/

section

/-- **The fit relays what a state shows** (`Vt.Relayed`) **and keeps the rest.** -/
theorem fit_relayed (v : Vt) :
    Relayed sbCap Vt.feed Vt.fit Vt.colCount Vt.rowCount Vt.getRow Vt.rowEnd Vt.cursorPos
        Vt.cursorHolds Vt.cursorWaits Vt.scrollback Vt.historyEnds stick Vt.getModes Vt.atBoundary
        v ∧
      v.fit.getPen = v.getPen ∧ v.fit.getModes = v.getModes ∧ v.fit.getSlots = v.getSlots ∧
      v.fit.windowTitle = v.windowTitle ∧ v.fit.repeats = v.repeats ∧
      v.fit.atBoundary = v.atBoundary := by
  refine ⟨?_, fit_fields v⟩
  unfold Relayed
  dsimp only
  refine ⟨fit_shows v,
    fun halt hc => relayed_text sbCap _ _ _ _ _ _ _ _ v (fit_shows v) halt hc,
    fun hw hx => ?_, fun hb => ?_⟩
  · have h := fit_holds v hw hx
    exact
      ⟨by unfold Vt.cursorPos; rw [h], by unfold Vt.cursorHolds; rw [h]; exact hw,
        by unfold Vt.cursorWaits; rw [h]⟩
  · obtain ⟨hg, hu⟩ := (atBoundary_iff v).mp hb
    exact ⟨fun _ => fit_place hg hu, fun on => fit_screens hg hu on,
      fun on ho => fit_restore hg hu on ho, fun x => fit_tab hg hu x⟩

end

/-! ## The fit, read through lists -/

section

/-- `Vt.fit` spelled out: kept when laid out (`Vt.laidOut`), each array read through its list, and
else laid out (`Vt.relayout`). -/
theorem fit_list : Vt.fit = fun v =>
    if (v.grid.size == v.rows && v.grid.toList.all Ref.laid &&
        v.altGrid.elim (v.altKept.size == v.rows && v.altKept.toList.all Ref.laid)
          (fun p => p.1.size == v.rows && p.1.toList.all Ref.laid) &&
        v.sb.data.toList.all Ref.laid && decide (v.sb.data.size ≤ sbCap) &&
        v.endsJudged) = true then v.settleCursors
    else v.relayout := by
  funext v
  unfold Vt.fit Vt.laidOut
  cases v.altGrid <;> rfl

end

end Terminal.Vt.Relays
