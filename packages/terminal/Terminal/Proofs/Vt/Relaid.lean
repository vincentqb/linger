module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.State
public import Terminal.CoreSpec

/-! # What the fit makes of a record is laid out

The fit at the decoder's door (`Vt.fit`) lays a record that other widths laid out, or a damaged
one, out at these widths (`Vt.relayout`), as the spec's reference does (`Ref.mainShown`,
`Ref.mainKept`, `Ref.altRelaid`): each line that holds a row other widths laid out printed anew
(`wrapLine`), each row of the alternate screen laid out in place (`Ref.placeFrom`), and rows of
blanks where a line printed anew takes fewer rows than it took. Every row it writes is laid out as
these widths lay glyphs out (`Ref.laid`), each screen holds the rows the record says and the
history `sbCap` rows at most, so what comes out of the fit is laid out (`laidOut_fit`), and a
second fit keeps it as it is. -/

namespace Terminal.Vt

/-! ## Glyphs -/

/-- No character takes more than two columns. -/
theorem width_le_two (c : Char) : Ref.width c ≤ 2 := by
  unfold Ref.width
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- A mark is no regional indicator. -/
theorem regional_of_isMark {m : Char} (h : Ref.isMark m = true) : Ref.regional m = false := by
  cases hr : Ref.regional m
  · rfl
  · unfold Ref.isMark at h
    rw [width_regional hr, Bool.and_eq_true] at h
    exact absurd h.2 (by decide)

/-- Marks, eight at most, are what any glyph keeps of them. -/
theorem keptMarks_of_marks (b : Char) {ms : List Char} (hm : ∀ m ∈ ms, Ref.isMark m = true)
    (hn : ms.length ≤ 8) : Ref.keptMarks b ms = ms := by
  cases ms with
  | nil => rfl
  | cons m
    rest =>
    have hr : ¬(Ref.regional b && Ref.regional m) = true := by
      rw [regional_of_isMark (hm m List.mem_cons_self), Bool.and_false]
      exact Bool.false_ne_true
    rw [Ref.keptMarks, ite_eq_right hr, List.filter_eq_self.mpr hm, List.take_of_length_le hn]

/-- What a glyph whose base is no regional indicator keeps are marks. -/
theorem isMark_of_mem_keptMarks {b m : Char} {ms : List Char} (hb : Ref.regional b = false)
    (hm : m ∈ Ref.keptMarks b ms) : Ref.isMark m = true := by
  cases ms with
  | nil => exact absurd hm List.not_mem_nil
  | cons m'
    rest =>
    have hr : ¬(Ref.regional b && Ref.regional m') = true := by
      rw [hb, Bool.false_and]
      exact Bool.false_ne_true
    rw [Ref.keptMarks, ite_eq_right hr] at hm
    exact (List.mem_filter.1 (List.mem_of_mem_take hm)).2

/-- The marks a glyph keeps keep themselves. -/
theorem keptMarks_keptMarks (b : Char) (ms : List Char) :
    Ref.keptMarks b (Ref.keptMarks b ms) = Ref.keptMarks b ms := by
  cases ms with
  | nil => rfl
  | cons m rest =>
    by_cases hr : (Ref.regional b && Ref.regional m) = true
    · have hall : ∀ x ∈ (rest.filter Ref.isMark).take 7, Ref.isMark x = true := fun x hx =>
        (List.mem_filter.1 (List.mem_of_mem_take hx)).2
      have hn : (m :: (rest.filter Ref.isMark).take 7).length ≤ 8 := by
        have := List.length_take_le 7 (rest.filter Ref.isMark)
        simp only [List.length_cons]
        omega
      have e : Ref.keptMarks b (m :: rest) = m :: (rest.filter Ref.isMark).take 7 := by
        rw [Ref.keptMarks, ite_eq_left hr]
        rfl
      rw [e, Ref.keptMarks, ite_eq_left hr, List.filter_eq_self.mpr hall, List.take_of_length_le hn]
    · rw [Ref.keptMarks, ite_eq_right hr]
      exact
        keptMarks_of_marks b (fun x hx => (List.mem_filter.1 (List.mem_of_mem_take hx)).2)
          (List.length_take_le _ _)

/-- **A glyph is its own glyph** (`Ref.glyphOf`). -/
theorem glyphOf_glyphOf (c : Cell) : Ref.glyphOf (Ref.glyphOf c) = Ref.glyphOf c := by
  by_cases h : Render.Printable c.base ∧ Ref.width c.base ≠ 0
  · unfold Ref.glyphOf
    rw [ite_eq_left h]
    dsimp only
    rw [ite_eq_left h, keptMarks_keptMarks]
  · have hs : Render.Printable ' ' ∧ Ref.width ' ' ≠ 0 := by decide
    unfold Ref.glyphOf
    rw [ite_eq_right h]
    dsimp only
    rw [ite_eq_left hs]
    rfl

/-- A glyph takes one column or two. -/
theorem glyphOf_width (c : Cell) : (Ref.glyphOf c).width = 1 ∨ (Ref.glyphOf c).width = 2 := by
  unfold Ref.glyphOf
  split
  · rename_i h
    have h2 := width_le_two c.base
    have h0 := h.2
    show
      Ref.glyphWidth c.base (Ref.keptMarks c.base c.marks) = 1 ∨
        Ref.glyphWidth c.base (Ref.keptMarks c.base c.marks) = 2
    unfold Ref.glyphWidth
    split
    · exact .inr rfl
    · omega
  · exact .inl rfl

/-- A cell that is its own glyph takes one column or two. -/
theorem glyph_width {c : Cell} (h : Ref.glyphOf c = c) : c.width = 1 ∨ c.width = 2 :=
  h ▸ glyphOf_width c

/-- A glyph's base that is a regional indicator is printable and takes columns. -/
theorem glyph_regional {c : Cell} (h : Ref.glyphOf c = c) (hr : Ref.regional c.base = true) :
    Render.Printable c.base ∧ Ref.width c.base ≠ 0 := by
  by_cases hc : Render.Printable c.base ∧ Ref.width c.base ≠ 0
  · exact hc
  · have e : (Ref.glyphOf c).base = c.base := by rw [h]
    unfold Ref.glyphOf at e
    rw [ite_eq_right hc] at e
    rw [← e] at hr
    exact absurd hr (show ¬Ref.regional ' ' = true by decide)

/-- A regional indicator with no marks joined by a regional indicator after it (`Ref.paired`), as
a flag, is a glyph. -/
theorem glyph_flag {a b : Cell} (ha : Ref.glyphOf a = a)
    (hab : (Ref.regional a.base && a.marks.isEmpty && Ref.regional b.base) = true) :
    Ref.glyphOf { a with marks := Ref.keptMarks a.base (b.base :: b.marks) } =
      { a with marks := Ref.keptMarks a.base (b.base :: b.marks) } := by
  simp only [Bool.and_eq_true] at hab
  have hra := hab.1.1
  have hc := glyph_regional ha hra
  have hgw : ∀ ms, Ref.glyphWidth a.base ms = 2 := fun ms => by
    unfold Ref.glyphWidth
    rw [ite_eq_right fun h => absurd (h.1.symm.trans (width_regional hra)) (by decide)]
    exact width_regional hra
  have hw : a.width = 2 := by
    have e : (Ref.glyphOf a).width = a.width := by rw [ha]
    unfold Ref.glyphOf at e
    rw [ite_eq_left hc] at e
    rw [← e]
    exact hgw _
  unfold Ref.glyphOf
  dsimp only
  rw [ite_eq_left hc, keptMarks_keptMarks, hgw, ← hw]

/-- Glyphs with their flags paired (`Ref.paired`) are glyphs. -/
theorem paired_glyph :
    ∀ l : List Cell, (∀ c ∈ l, Ref.glyphOf c = c) → ∀ c ∈ Ref.paired l, Ref.glyphOf c = c
  | [], _ => fun c hc => absurd hc List.not_mem_nil
  | [a], h => fun c hc => h c hc
  | a :: b :: rest, h => by
    intro c hc
    rw [Ref.paired] at hc
    split at hc
    · rename_i hab
      rcases List.mem_cons.1 hc with rfl | hc
      · exact glyph_flag (h a List.mem_cons_self) hab
      · exact
          paired_glyph rest (fun c hc => h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) c
            hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h _ List.mem_cons_self
      · exact paired_glyph (b :: rest) (fun c hc => h c (List.mem_cons_of_mem _ hc)) c hc

/-- A flag's marks after its first regional indicator: the second, then the marks of the second
it keeps, seven at most. -/
theorem keptMarks_flag {a b : Char} (ha : Ref.regional a = true) (hb : Ref.regional b = true)
    (ms : List Char) : Ref.keptMarks a (b :: ms) = b :: (ms.filter Ref.isMark).take 7 := by
  rw [Ref.keptMarks, ite_eq_left (by simp [ha, hb])]
  rfl

/-- Pairing cells (`Ref.paired`) starts with a cell of the first's base and width. -/
theorem paired_head (a : Cell) (rest : List Cell) :
    ∃ h t, Ref.paired (a :: rest) = h :: t ∧ h.base = a.base ∧ h.width = a.width := by
  cases rest with
  | nil => exact ⟨a, [], rfl, rfl, rfl⟩
  | cons b rest =>
    rw [Ref.paired.eq_1]
    split
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl⟩

/-- A cell with marks pairs with none after it. -/
theorem paired_cons_marks {a : Cell} (ha : a.marks.isEmpty = false) (l : List Cell) :
    Ref.paired (a :: l) = a :: Ref.paired l := by
  cases l with
  | nil => rfl
  | cons b rest => rw [Ref.paired.eq_1, ite_eq_right (by simp [ha])]

/-- Cells of which none is a regional indicator pair as they are. -/
theorem paired_of_not_regional :
    ∀ l : List Cell, (∀ c ∈ l, Ref.regional c.base = false) → Ref.paired l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    rw [Ref.paired.eq_1, ite_eq_right (by simp [h a List.mem_cons_self])]
    exact
      congrArg (a :: ·)
        (paired_of_not_regional (b :: rest) fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Pairing cells side by side, the second part's first no regional indicator, pairs each part. -/
theorem paired_append (b : List Cell) (hb : ∀ c, b.head? = some c → Ref.regional c.base = false) :
    ∀ a : List Cell, Ref.paired (a ++ b) = Ref.paired a ++ Ref.paired b
  | [] => rfl
  | [x] => by
    cases b with
    | nil => rfl
    | cons y rest =>
      have e := Ref.paired.eq_1 x y rest
      rw [ite_eq_right (by simp [hb y rfl])] at e
      exact e
  | x :: y :: rest => by
    have ih1 := paired_append b hb rest
    have ih2 : Ref.paired (y :: (rest ++ b)) = Ref.paired (y :: rest) ++ Ref.paired b :=
      paired_append b hb (y :: rest)
    show Ref.paired (x :: y :: (rest ++ b)) = Ref.paired (x :: y :: rest) ++ Ref.paired b
    rw [Ref.paired.eq_1, Ref.paired.eq_1]
    split
    · rw [ih1, List.cons_append]
    · rw [ih2, List.cons_append]

/-- Pairing what pairing made pairs nothing more. -/
theorem paired_paired : ∀ l : List Cell, Ref.paired (Ref.paired l) = Ref.paired l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Ref.paired.eq_1]
    split
    · rename_i hab
      simp only [Bool.and_eq_true] at hab
      rw [paired_cons_marks (by simp [keptMarks_flag hab.1.1 hab.2]), paired_paired rest]
    · rename_i hab
      obtain ⟨h, t, e, hbase, -⟩ := paired_head b rest
      have ih := paired_paired (b :: rest)
      rw [e] at ih ⊢
      rw [Ref.paired.eq_1, ite_eq_right (by rwa [hbase]), ih]

/-- What pairing makes of a first part of cells takes the columns that some first part of what it
makes of them all takes. -/
theorem paired_prefix :
    ∀ a b : List Cell,
      ∃ g₁ g₂, Ref.paired (a ++ b) = g₁ ++ g₂ ∧ g₁.map (·.width) = (Ref.paired a).map (·.width)
  | [], b => ⟨[], Ref.paired b, rfl, rfl⟩
  | [x], b => by
    cases b with
    | nil => exact ⟨[x], [], rfl, rfl⟩
    | cons y
      rest =>
      show ∃ g₁ g₂, Ref.paired (x :: y :: rest) = g₁ ++ g₂ ∧ g₁.map (·.width) = [x.width]
      rw [Ref.paired.eq_1]
      split
      · exact ⟨[{ x with marks := Ref.keptMarks x.base (y.base :: y.marks) }], _, rfl, rfl⟩
      · exact ⟨[x], _, rfl, rfl⟩
  | x :: y :: rest, b => by
    show
      ∃ g₁ g₂,
        Ref.paired (x :: y :: (rest ++ b)) = g₁ ++ g₂ ∧
          g₁.map (·.width) = (Ref.paired (x :: y :: rest)).map (·.width)
    rw [Ref.paired.eq_1, Ref.paired.eq_1]
    split
    · obtain ⟨g₁, g₂, e, hw⟩ := paired_prefix rest b
      exact
        ⟨{ x with marks := Ref.keptMarks x.base (y.base :: y.marks) } :: g₁, g₂, by
          rw [e, List.cons_append], by rw [List.map_cons, List.map_cons, hw]⟩
    · obtain ⟨g₁, g₂, e, hw⟩ := paired_prefix (y :: rest) b
      have e' : Ref.paired (y :: (rest ++ b)) = g₁ ++ g₂ := e
      exact ⟨x :: g₁, g₂, by rw [e', List.cons_append], by rw [List.map_cons, List.map_cons, hw]⟩

/-- The glyphs of cells are glyphs (`Ref.glyphsOf`). -/
theorem glyphsOf_glyph (cells : List Cell) : ∀ c ∈ Ref.glyphsOf cells, Ref.glyphOf c = c := by
  unfold Ref.glyphsOf
  refine paired_glyph _ fun c hc => ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  exact glyphOf_glyphOf d

/-- A blank in a pen's background (`Ref.blank`) takes one column. -/
theorem blank_width (p : Pen) : (Ref.blank p).width = 1 := rfl

/-- A blank in a pen's background is a glyph. -/
theorem glyph_blank (p : Pen) : Ref.glyphOf (Ref.blank p) = Ref.blank p := by
  have hs : Render.Printable ' ' ∧ Ref.width ' ' ≠ 0 := by decide
  unfold Ref.glyphOf Ref.blank
  rw [ite_eq_left hs]
  rfl

/-- The blank a row holds where nothing was written is a glyph. -/
theorem glyph_default : Ref.glyphOf (default : Cell) = default := by
  have hs : Render.Printable ' ' ∧ Ref.width ' ' ≠ 0 := by decide
  show Ref.glyphOf {} = {}
  unfold Ref.glyphOf
  rw [ite_eq_left hs]
  rfl

/-- What a print leaves of a cell of two columns on a terminal one column wide: a blank with the
marks a blank keeps but VS16 (U+FE0F). -/
def narrowed (c : Cell) : Cell :=
  { c with
    base := ' ', marks := (Ref.keptMarks ' ' c.marks).filter (· != '\uFE0F'), width := 1 }

/-- What a print leaves of any cell of two columns on a terminal one column wide is a glyph. -/
theorem glyph_narrow (c : Cell) : Ref.glyphOf (narrowed c) = narrowed c := by
  have hs : Render.Printable ' ' ∧ Ref.width ' ' ≠ 0 := by decide
  have hm : ∀ m ∈ (Ref.keptMarks ' ' c.marks).filter (· != '\uFE0F'), Ref.isMark m = true :=
    fun m hm => isMark_of_mem_keptMarks (by decide) (List.mem_filter.1 hm).1
  have hn : ((Ref.keptMarks ' ' c.marks).filter (· != '\uFE0F')).length ≤ 8 :=
    Nat.le_trans (List.length_filter_le _ _) (length_keptMarks _ _)
  have hv : '\uFE0F' ∉ (Ref.keptMarks ' ' c.marks).filter (· != '\uFE0F') := fun h =>
    absurd (List.mem_filter.1 h).2 (by decide)
  unfold Ref.glyphOf narrowed
  dsimp only
  rw [ite_eq_left hs, keptMarks_of_marks ' ' hm hn]
  unfold Ref.glyphWidth
  rw [ite_eq_right fun h => hv h.2]
  rfl

/-! ## Rows laid out, as lists of cells -/

/-- What `Ref.laid` asks of the cell at column `x` of `row`: a cell of no column is the shadow of a
glyph of two columns on its left, and any other is a glyph, of two columns only with a cell of no
column on its right. -/
def LaidAt (row : Row) (x : Nat) : Prop :=
  if (row.getD x default).width = 0 then
    x ≠ 0 ∧
      (row.getD (x - 1) default).width = 2 ∧
      row.getD x default = Ref.shadowOf (row.getD (x - 1) default)
  else
    row.getD x default = Ref.glyphOf (row.getD x default) ∧
      ((row.getD x default).width = 2 → x + 1 < row.size ∧ (row.getD (x + 1) default).width = 0)

/-- `Ref.laid`, as a proposition: each column is as `LaidAt` asks. -/
theorem laid_iff (row : Row) : Ref.laid row = true ↔ ∀ x < row.size, LaidAt row x := by
  unfold Ref.laid
  rw [List.all_eq_true]
  refine forall_congr' fun x => ?_
  rw [List.mem_range]
  refine imp_congr_right fun _ => ?_
  dsimp only
  unfold LaidAt
  by_cases h0 : (row.getD x default).width = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, and_assoc]
  · rw [ite_eq_right h0, ite_eq_right h0]
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
      Decidable.imp_iff_not_or]

/-- A row of cells read past the cells of a first part reads the second. -/
theorem getD_append (a b : List Cell) (i : Nat) :
    (a ++ b).toArray.getD i default =
      if i < a.length then a.toArray.getD i default else b.toArray.getD (i - a.length) default := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_append]
  split <;> rfl

/-- **Rows laid out, side by side, are laid out**: a glyph of two columns keeps its shadow within
its part, and a shadow its glyph. -/
theorem laid_append {a b : List Cell} (ha : Ref.laid a.toArray = true)
    (hb : Ref.laid b.toArray = true) : Ref.laid (a ++ b).toArray = true := by
  rw [laid_iff] at ha hb ⊢
  have sa : a.toArray.size = a.length := by simp
  have sb : b.toArray.size = b.length := by simp
  have sab : (a ++ b).toArray.size = a.length + b.length := by simp
  intro x hx
  have e := getD_append a b
  by_cases hxa : x < a.length
  · have h := ha x (by omega)
    unfold LaidAt at h ⊢
    have e0 : (a ++ b).toArray.getD x default = a.toArray.getD x default := by
      rw [e, ite_eq_left hxa]
    have e1 : (a ++ b).toArray.getD (x - 1) default = a.toArray.getD (x - 1) default := by
      have h1 : x - 1 < a.length := by omega
      rw [e, ite_eq_left h1]
    rw [e0, e1]
    by_cases h0 : (a.toArray.getD x default).width = 0
    · rw [ite_eq_left h0] at h ⊢
      exact h
    · rw [ite_eq_right h0] at h ⊢
      refine ⟨h.1, fun h2 => ?_⟩
      obtain ⟨hlt, hw⟩ := h.2 h2
      refine ⟨by omega, ?_⟩
      have h1 : x + 1 < a.length := by omega
      rw [e, ite_eq_left h1]
      exact hw
  · have hy : x - a.length < b.length := by omega
    have h := hb (x - a.length) (by omega)
    unfold LaidAt at h ⊢
    have e0 : (a ++ b).toArray.getD x default = b.toArray.getD (x - a.length) default := by
      rw [e, ite_eq_right hxa]
    rw [e0]
    by_cases h0 : (b.toArray.getD (x - a.length) default).width = 0
    · rw [ite_eq_left h0] at h ⊢
      obtain ⟨hx0, h2, hs⟩ := h
      have h1 : ¬x - 1 < a.length := by omega
      have h3 : x - 1 - a.length = x - a.length - 1 := by omega
      have e1 :
        (a ++ b).toArray.getD (x - 1) default = b.toArray.getD (x - a.length - 1) default := by
        rw [e, ite_eq_right h1, h3]
      rw [e1]
      exact ⟨by omega, h2, hs⟩
    · rw [ite_eq_right h0] at h ⊢
      refine ⟨h.1, fun h2 => ?_⟩
      obtain ⟨hlt, hw⟩ := h.2 h2
      refine ⟨by omega, ?_⟩
      have h1 : ¬x + 1 < a.length := by omega
      have h3 : x + 1 - a.length = x - a.length + 1 := by omega
      rw [e, ite_eq_right h1, h3]
      exact hw

/-- A glyph of one column, alone, is laid out. -/
theorem laid_single {c : Cell} (hc : Ref.glyphOf c = c) (hw : c.width ≠ 2) :
    Ref.laid [c].toArray = true := by
  rw [laid_iff]
  intro x hx
  have hx0 : x = 0 := by
    simp at hx; omega
  subst hx0
  have h1 : c.width = 1 := by rcases glyph_width hc with h | h <;> omega
  have hn : ¬c.width = 0 := by omega
  unfold LaidAt
  have g0 : [c].toArray.getD 0 default = c := rfl
  rw [g0, ite_eq_right hn]
  exact ⟨hc.symm, fun h2 => absurd h2 hw⟩

/-- A glyph of two columns and its shadow (`Ref.shadowOf`) are laid out. -/
theorem laid_pair {g : Cell} (hg : Ref.glyphOf g = g) (hw : g.width = 2) :
    Ref.laid [g, Ref.shadowOf g].toArray = true := by
  rw [laid_iff]
  intro x hx
  have hx2 : x < 2 := by simpa using hx
  unfold LaidAt
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
  · have g0 : [g, Ref.shadowOf g].toArray.getD 0 default = g := rfl
    have g1 : [g, Ref.shadowOf g].toArray.getD (0 + 1) default = Ref.shadowOf g := rfl
    have hn : ¬g.width = 0 := by omega
    rw [g0, ite_eq_right hn, g1]
    exact ⟨hg.symm, fun _ => ⟨by simp, rfl⟩⟩
  · have g0 : [g, Ref.shadowOf g].toArray.getD (1 - 1) default = g := rfl
    have g1 : [g, Ref.shadowOf g].toArray.getD 1 default = Ref.shadowOf g := rfl
    have h0 : (Ref.shadowOf g).width = 0 := rfl
    rw [g1, ite_eq_left h0, g0]
    exact ⟨by omega, hw, rfl⟩

/-- Glyphs of one column, side by side, are laid out. -/
theorem laid_replicate {c : Cell} (hc : Ref.glyphOf c = c) (hw : c.width ≠ 2) (k : Nat) :
    Ref.laid (List.replicate k c).toArray = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ← List.singleton_append]
    exact laid_append (laid_single hc hw) ih

/-- Cells laid out, then blanks where nothing was written, are laid out. -/
theorem laid_blanks {pre : List Cell} (hp : Ref.laid pre.toArray = true) (k : Nat) :
    Ref.laid (pre ++ List.replicate k default).toArray = true :=
  laid_append hp (laid_replicate glyph_default (by decide) k)

/-! ## How rows end, as the door loads them

The decoder's door loads each row's end as `Ref.loadedEnd` judges it before the row after it, the
last hard (`Ref.loadedEnds`), and keeps rows that end as it would load them (`endsLoaded`). Rows
that end so end so in each run of them, each part of them that ends hard and each newest part, and
parts that end so end so side by side. -/

/-- How a row and its end `r` end before the rows `l` after it, as the door keeps them: as
`Ref.loadedEnd` judges before the first of them, and hard when none follows. -/
def LoadsBefore (r : Row × End) : List (Row × End) → Prop
  | [] => r.2 = .hard
  | next :: _ => Ref.loadedEnd r.1 next.1 r.2 = r.2

/-- Rows end as the door keeps them when the first does before the others and the others do. -/
theorem endsLoaded_cons (r : Row × End) (l : List (Row × End)) :
    endsLoaded (r :: l) = true ↔ LoadsBefore r l ∧ endsLoaded l = true := by
  obtain ⟨row, e⟩ := r
  cases l with
  | nil => simp [endsLoaded, LoadsBefore]
  | cons next l => simp [endsLoaded, LoadsBefore]

/-- A row that ends hard ends so before any rows. -/
theorem loadsBefore_of_hard {r : Row × End} (h : r.2 = .hard) (l : List (Row × End)) :
    LoadsBefore r l := by
  cases l with
  | nil => exact h
  | cons next l =>
    show Ref.loadedEnd r.1 next.1 r.2 = r.2
    rw [h]
    rfl

/-- The door judges an end it judged as it is. -/
theorem loadedEnd_loadedEnd (row next : Row) (e : End) :
    Ref.loadedEnd row next (Ref.loadedEnd row next e) = Ref.loadedEnd row next e := by
  cases e with
  | hard => rfl
  | soft =>
    by_cases hs : row.size = next.size
    · simp [Ref.loadedEnd, hs]
    · simp [Ref.loadedEnd, hs]
  | padded =>
    by_cases hs : row.size = next.size
    · by_cases hp : Ref.padsBefore row next = true
      · simp [Ref.loadedEnd, hs, hp]
      · simp [Ref.loadedEnd, hs, hp]
    · simp [Ref.loadedEnd, hs]

/-- The door judges an end as it did before a row as wide that begins with the same cell, or one
as wide alone when the end is not padded. -/
theorem loadedEnd_congr {row next next' : Row} {e : End} (h : Ref.loadedEnd row next e = e)
    (hs : next'.size = next.size) (h0 : next'.getD 0 default = next.getD 0 default ∨ e ≠ .padded) :
    Ref.loadedEnd row next' e = e := by
  cases e with
  | hard => rfl
  | soft =>
    simp only [Ref.loadedEnd] at h ⊢
    rw [hs]
    exact h
  | padded =>
    rcases h0 with h0 | h0
    · have hp : Ref.padsBefore row next' = Ref.padsBefore row next := by
        unfold Ref.padsBefore
        rw [h0]
      simp only [Ref.loadedEnd] at h ⊢
      rw [hs, hp]
      exact h
    · exact absurd rfl h0

/-- The door keeps the rows, judging their ends alone (`Ref.loadedEnds`). -/
theorem map_fst_loadedEnds : ∀ l : List (Row × End), (Ref.loadedEnds l).map (·.1) = l.map (·.1)
  | [] => rfl
  | [(_, _)] => rfl
  | (row, _) :: next :: rest => by
    show row :: (Ref.loadedEnds (next :: rest)).map (·.1) = row :: (next :: rest).map (·.1)
    rw [map_fst_loadedEnds (next :: rest)]

/-- …and as many of them. -/
theorem length_loadedEnds (l : List (Row × End)) : (Ref.loadedEnds l).length = l.length := by
  rw [← List.length_map (f := (·.1)), map_fst_loadedEnds, List.length_map]

/-- **The door's ends are kept as they are** (`Ref.loadedEnds`): each judged before the row after
it, and the last hard. -/
theorem endsLoaded_loadedEnds : ∀ l : List (Row × End), endsLoaded (Ref.loadedEnds l) = true
  | [] => rfl
  | [(_, _)] => rfl
  | (row, e) :: next :: rest => by
    have ih := endsLoaded_loadedEnds (next :: rest)
    show endsLoaded ((row, Ref.loadedEnd row next.1 e) :: Ref.loadedEnds (next :: rest)) = true
    rw [endsLoaded_cons]
    refine ⟨?_, ih⟩
    obtain ⟨n, ne⟩ := next
    cases rest with
    | nil => exact loadedEnd_loadedEnd row n e
    | cons m rest => exact loadedEnd_loadedEnd row n e

/-- Rows that end as the door keeps them, then more that do: rows that do. -/
theorem endsLoaded_append {A B : List (Row × End)} (hA : endsLoaded A = true)
    (hB : endsLoaded B = true) : endsLoaded (A ++ B) = true := by
  induction A with
  | nil => exact hB
  | cons a A ih =>
    rw [endsLoaded_cons] at hA
    rw [List.cons_append, endsLoaded_cons]
    refine ⟨?_, ih hA.2⟩
    cases A with
    | nil => exact loadsBefore_of_hard hA.1 B
    | cons n A => exact hA.1

/-- Parts that each end as the door keeps them, side by side, end so. -/
theorem endsLoaded_flatMap {α : Type} (L : List α) (f : α → List (Row × End))
    (h : ∀ x ∈ L, endsLoaded (f x) = true) : endsLoaded (L.flatMap f) = true := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons]
    exact
      endsLoaded_append (h x (List.mem_cons_self ..))
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Rows end as the door keeps them through a row `r` when those before `r` do, the last before
`r`'s row, and `r` with those after it do. -/
theorem endsLoaded_append_cons (A : List (Row × End)) (r : Row × End) (B : List (Row × End)) :
    endsLoaded (A ++ r :: B) = true ↔
      endsLoaded (A ++ [(r.1, .hard)]) = true ∧ endsLoaded (r :: B) = true := by
  induction A with
  | nil => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | cons a A
    ih =>
    rw [List.cons_append, List.cons_append, endsLoaded_cons a (A ++ r :: B),
      endsLoaded_cons a (A ++ [(r.1, End.hard)]), ih]
    have h : LoadsBefore a (A ++ r :: B) ↔ LoadsBefore a (A ++ [(r.1, .hard)]) := by
      cases A <;> exact Iff.rfl
    rw [h, and_assoc]

/-- The rows after some that end as the door keeps them end so. -/
theorem endsLoaded_of_append {A B : List (Row × End)} (h : endsLoaded (A ++ B) = true) :
    endsLoaded B = true := by
  induction A with
  | nil => exact h
  | cons a A ih => exact ih ((endsLoaded_cons a (A ++ B)).1 h).2

/-- …so the newest of them do. -/
theorem endsLoaded_drop {l : List (Row × End)} (h : endsLoaded l = true) (n : Nat) :
    endsLoaded (l.drop n) = true := by
  rw [← List.take_append_drop n l] at h
  exact endsLoaded_of_append h

/-- The rows up to one that ends hard, of rows that end as the door keeps them, end so. -/
theorem endsLoaded_left {A B : List (Row × End)} {r : Row × End}
    (h : endsLoaded (A ++ r :: B) = true) (hr : r.2 = .hard) : endsLoaded (A ++ [r]) = true := by
  have h1 := ((endsLoaded_append_cons A r B).1 h).1
  obtain ⟨row, e⟩ := r
  cases hr
  exact h1

/-- Rows that end as the door keeps them end hard. -/
theorem hard_of_endsLoaded {l : List (Row × End)} (h : endsLoaded l = true) {r : Row × End}
    (hr : l.getLast? = some r) : r.2 = .hard := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    rw [endsLoaded_cons] at h
    cases l with
    | nil =>
      rw [List.getLast?_singleton, Option.some.injEq] at hr
      subst hr
      exact h.1
    | cons n l =>
      rw [List.getLast?_cons_cons] at hr
      exact ih h.2 hr

/-- Rows that end hard end as the door keeps them. -/
theorem endsLoaded_replicate (n : Nat) (row : Row) :
    endsLoaded (List.replicate n (row, .hard)) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, endsLoaded_cons]
    exact ⟨loadsBefore_of_hard rfl _, ih⟩

/-- The runs of rows that end as the door keeps them end so (`Ref.runsOf`). -/
theorem endsLoaded_of_mem_runsOf :
    ∀ (rows acc : List (Row × End)),
      endsLoaded (acc ++ rows) = true → ∀ run ∈ Ref.runsOf acc rows, endsLoaded run = true
  | [], acc, h, run, hr => by
    unfold Ref.runsOf at hr
    split at hr
    · exact nomatch hr
    · rw [List.mem_singleton] at hr
      subst hr
      rwa [List.append_nil] at h
  | r :: rest, acc, h, run, hr => by
    unfold Ref.runsOf at hr
    split at hr
    · rename_i hh
      rcases List.mem_cons.1 hr with rfl | hr
      · exact endsLoaded_left h hh
      · rw [← List.singleton_append, ← List.append_assoc] at h
        exact endsLoaded_of_mem_runsOf rest [] (endsLoaded_of_append h) run hr
    · rw [← List.singleton_append, ← List.append_assoc] at h
      exact endsLoaded_of_mem_runsOf rest (acc ++ [r]) h run hr

/-- …and so do those of `Ref.runs`. -/
theorem endsLoaded_of_mem_runs {rows : List (Row × End)} (h : endsLoaded rows = true) :
    ∀ run ∈ Ref.runs rows, endsLoaded run = true := endsLoaded_of_mem_runsOf rows [] h

/-- Rows that end as the door keeps them before a row `r` that ends hard do so before a row as
wide as `r` that begins as `r` does, or one as wide alone when the last of them does not end
padded. -/
theorem endsLoaded_last {l : List (Row × End)} {r r' : Row}
    (h : endsLoaded (l ++ [(r, .hard)]) = true) (hs : r'.size = r.size)
    (h0 : r'.getD 0 default = r.getD 0 default ∨ ∀ d, l.getLast? = some d → d.2 ≠ .padded) :
    endsLoaded (l ++ [(r', .hard)]) = true := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l₀, d, rfl⟩
  · rfl
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, endsLoaded_append_cons,
      endsLoaded_cons] at h ⊢
    exact ⟨h.1, loadedEnd_congr h.2.1 hs (h0.imp_right fun hd => hd d (by simp)), rfl⟩

/-! ## The alternate screen's rows -/

/-- **Glyphs put from a column are laid out** (`Ref.placeFrom`): each that fits with its shadow
when it takes two columns, then blanks. -/
theorem placeFrom_laid (n : Nat) (gs : List Cell) (hg : ∀ g ∈ gs, Ref.glyphOf g = g) (x : Nat) :
    Ref.laid (Ref.placeFrom n x gs).toArray = true := by
  induction gs generalizing x with
  | nil =>
    unfold Ref.placeFrom
    exact laid_replicate glyph_default (by decide) _
  | cons g rest ih =>
    have hg0 := hg g (List.mem_cons_self ..)
    unfold Ref.placeFrom
    split
    · apply laid_append
      · split
        · exact laid_pair hg0 ‹_›
        · exact laid_single hg0 ‹_›
      · exact ih (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) _
    · exact
        laid_replicate (glyph_blank g.pen)
          (by
            rw [blank_width]; decide)
          _

/-- **The alternate screen laid out in place is laid out** (`Ref.altRelaid`): a row kept is laid
out, and any other is its glyphs put from its first column. -/
theorem laid_of_mem_altRelaid (rows : List (Row × End)) :
    ∀ r ∈ Ref.altRelaid rows, Ref.laid r.1 = true := by
  intro r hr
  have h1 : r.1 ∈ (rows.map fun r => Ref.clipped r.1 r.2).map (·.1) := by
    rw [← map_fst_loadedEnds]
    exact List.mem_map_of_mem hr
  obtain ⟨q, hq, hq1⟩ := List.mem_map.1 h1
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
  rw [← hq1]
  unfold Ref.clipped
  split
  · assumption
  · exact placeFrom_laid _ _ (glyphsOf_glyph _) 0

/-- The alternate screen laid out in place keeps its rows' count. -/
theorem length_altRelaid (rows : List (Row × End)) : (Ref.altRelaid rows).length = rows.length := by
  rw [Ref.altRelaid, length_loadedEnds, List.length_map]

/-- **The alternate screen laid out in place ends its rows as the door keeps them**
(`Ref.altRelaid`). -/
theorem endsLoaded_altRelaid (rows : List (Row × End)) : endsLoaded (Ref.altRelaid rows) = true :=
  endsLoaded_loadedEnds _

/-! ## A line printed anew -/

/-- A line's print whose row holds laid-out cells `pre` and then blanks in the default pen, the
next character printing at `pre`'s end unless it waits to wrap. -/
def RowInv (cols : Nat) (s : LinePrint) : Prop :=
  ∃ pre : List Cell,
    Ref.laid pre.toArray = true ∧
      pre.length ≤ cols ∧
      s.row = (pre ++ List.replicate (cols - pre.length) default).toArray ∧
      (s.pending = false → s.x = pre.length)

/-- A line's print whose rows done are laid out and whose row is as `RowInv` says. -/
structure PrintInv (cols : Nat) (s : LinePrint) : Prop where
  /-- The rows done are laid out. -/
  done : ∀ r ∈ s.done, Ref.laid r.1 = true
  /-- The row being printed into is laid-out cells, then blanks. -/
  row : RowInv cols s

/-- The row being printed into is laid out. -/
theorem RowInv.laid {cols : Nat} {s : LinePrint} (h : RowInv cols s) : Ref.laid s.row = true := by
  obtain ⟨pre, hp, -, he, -⟩ := h
  rw [he]
  exact laid_blanks hp _

/-- A print into the first blank of a row as `RowInv` says. -/
theorem set_blank (pre : List Cell) (c : Cell) (k : Nat) :
    (pre ++ List.replicate (k + 1) default).toArray.setIfInBounds pre.length c =
      ((pre ++ [c]) ++ List.replicate k default).toArray := by
  rw [List.setIfInBounds_toArray, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.replicate_succ, List.set_cons_zero, List.append_assoc, List.singleton_append]

/-- …and past the last column, none. -/
theorem set_full (pre : List Cell) (c : Cell) :
    (pre ++ List.replicate 0 default).toArray.setIfInBounds pre.length c =
      (pre ++ List.replicate 0 default).toArray := by
  rw [List.setIfInBounds_toArray, List.set_eq_of_length_le (by simp)]

/-- A print into the first blank of a row as `RowInv` says, when the row has one: the cells laid
out gain the cell printed. -/
theorem set_next {pre : List Cell} {cols : Nat} (h : pre.length < cols) (c : Cell) :
    (pre ++ List.replicate (cols - pre.length) default).toArray.setIfInBounds pre.length c =
      ((pre ++ [c]) ++ List.replicate (cols - (pre ++ [c]).length) default).toArray := by
  obtain ⟨k, hk⟩ : ∃ k, cols - pre.length = k + 1 := ⟨cols - pre.length - 1, by omega⟩
  have hk' : cols - (pre ++ [c]).length = k := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hk, set_blank, hk']

/-- A glyph of one column printed where the next character prints leaves the row laid out. -/
theorem RowInv.laid_set {cols : Nat} {s : LinePrint} (h : RowInv cols s) (hp : s.pending = false)
    {c : Cell} (hc : Ref.glyphOf c = c) (hw : c.width ≠ 2) :
    Ref.laid (s.row.setIfInBounds s.x c) = true := by
  obtain ⟨pre, hl, -, he, hx⟩ := h
  rw [he, hx hp]
  rcases Nat.eq_zero_or_pos (cols - pre.length) with h0 | h0
  · rw [h0, set_full]
    exact laid_blanks hl 0
  · obtain ⟨k, hk⟩ : ∃ k, cols - pre.length = k + 1 := ⟨cols - pre.length - 1, by omega⟩
    rw [hk, set_blank, List.append_assoc]
    exact laid_append hl (laid_blanks (laid_single hc hw) k)

/-- A line's print before its first character is as `PrintInv` says. -/
theorem printInv_start (cols : Nat) : PrintInv cols (LinePrint.start cols) :=
  ⟨(fun _ h => nomatch h), ⟨[], rfl, Nat.zero_le _, by simp [LinePrint.start], fun _ => rfl⟩⟩

/-- A row laid out, done, keeps a line's print as `PrintInv` says. -/
theorem printInv_next {cols : Nat} {s : LinePrint} (h : PrintInv cols s) {row : Row} (e : End)
    (hr : Ref.laid row = true) : PrintInv cols (s.next cols row e) := by
  refine ⟨fun r hm => ?_, ⟨[], rfl, Nat.zero_le _, by simp [LinePrint.next], fun _ => rfl⟩⟩
  simp only [LinePrint.next, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h.done r hm
  · exact hr

/-- A print's first move: the row a print before it filled ends soft. -/
def wrapFirst (cols : Nat) (s : LinePrint) : LinePrint :=
  if s.pending then s.next cols s.row .soft else s

/-- A print's second: a glyph of two columns that does not fit in the last column leaves a pad. -/
def padFirst (cols : Nat) (s : LinePrint) (c : Cell) : LinePrint :=
  if c.width = 2 ∧ 2 ≤ cols ∧ cols ≤ s.x + 1 then
    s.next cols (s.row.setIfInBounds s.x (Ref.blank c.pen)) .padded
  else s

/-- The row a print writes its glyph into. -/
def putRow (cols : Nat) (s : LinePrint) (c : Cell) : Row :=
  if c.width = 2 ∧ cols ≤ s.x + 1 then s.row.setIfInBounds s.x (narrowed c)
  else
    if c.width = 2 then
      (s.row.setIfInBounds s.x c).setIfInBounds (s.x + 1) { width := 0, pen := c.pen }
    else s.row.setIfInBounds s.x c

/-- A print's last move: the glyph written, and the column after it. -/
def putGlyph (cols : Nat) (s : LinePrint) (c : Cell) : LinePrint :=
  if cols ≤ s.x + c.width then
    { s with
      row := putRow cols s c, x := cols - 1, pending := true }
  else
    { s with
      row := putRow cols s c, x := s.x + c.width, pending := false }

/-- A print of a cell that takes a column is its three moves. -/
theorem linePrint_eq {cols : Nat} {s : LinePrint} {c : Cell} (h : c.width ≠ 0) :
    LinePrint.print cols s c = putGlyph cols (padFirst cols (wrapFirst cols s) c) c := by
  unfold LinePrint.print
  rw [ite_eq_right h]
  rfl

theorem printInv_wrapFirst {cols : Nat} {s : LinePrint} (h : PrintInv cols s) :
    PrintInv cols (wrapFirst cols s) ∧ (wrapFirst cols s).pending = false := by
  unfold wrapFirst
  split
  · exact ⟨printInv_next h .soft h.row.laid, rfl⟩
  · rename_i hp
    exact ⟨h, by simpa using hp⟩

theorem printInv_padFirst {cols : Nat} {s : LinePrint} (h : PrintInv cols s)
    (hp : s.pending = false) (c : Cell) :
    PrintInv cols (padFirst cols s c) ∧ (padFirst cols s c).pending = false := by
  unfold padFirst
  split
  · exact
      ⟨printInv_next h .padded
          (h.row.laid_set hp (glyph_blank _)
            (by
              rw [blank_width]; decide)),
        rfl⟩
  · exact ⟨h, hp⟩

/-- The row a print writes a glyph into is laid-out cells, then blanks, and, when the print does
not wait to wrap, the cells end where the next character prints. -/
theorem putRow_inv {cols : Nat} {s : LinePrint} (h : RowInv cols s) (hp : s.pending = false)
    {c : Cell} (hc : Ref.glyphOf c = c) :
    ∃ pre : List Cell,
      Ref.laid pre.toArray = true ∧
        pre.length ≤ cols ∧
        putRow cols s c = (pre ++ List.replicate (cols - pre.length) default).toArray ∧
        (¬cols ≤ s.x + c.width → pre.length = s.x + c.width) := by
  obtain ⟨pre, hl, hlen, he, hx⟩ := h
  have hx' := hx hp
  have hw := glyph_width hc
  unfold putRow
  rw [he, hx']
  split
  · rename_i h2
    obtain ⟨h2a, h2b⟩ := h2
    rcases Nat.eq_zero_or_pos (cols - pre.length) with h0 | h0
    · exact ⟨pre, hl, hlen, by rw [h0, set_full], fun hn => by omega⟩
    · refine ⟨pre ++ [narrowed c], ?_, ?_, set_next (by omega) _, fun hn => by omega⟩
      · exact laid_append hl (laid_single (glyph_narrow c) (by simp [narrowed]))
      · simp only [List.length_append, List.length_singleton]
        omega
  · split
    · rename_i hn h2
      obtain ⟨k, hk⟩ : ∃ k, cols - pre.length = k + 1 + 1 := ⟨cols - pre.length - 2, by omega⟩
      refine
        ⟨pre ++ [c, Ref.shadowOf c], ?_, by
          simp; omega, ?_, fun _ => by
          simp; omega⟩
      · exact laid_append hl (laid_pair hc h2)
      · rw [hk, set_blank, show pre.length + 1 = (pre ++ [c]).length by simp, set_blank,
          show cols - (pre ++ [c, Ref.shadowOf c]).length = k by
            simp; omega]
        simp [Ref.shadowOf]
    · rename_i hn h2
      have h1 : c.width = 1 := by omega
      rcases Nat.eq_zero_or_pos (cols - pre.length) with h0 | h0
      · exact ⟨pre, hl, hlen, by rw [h0, set_full], fun hn => by omega⟩
      · obtain ⟨k, hk⟩ : ∃ k, cols - pre.length = k + 1 := ⟨cols - pre.length - 1, by omega⟩
        refine
          ⟨pre ++ [c], laid_append hl (laid_single hc h2), by
            simp; omega, ?_, fun _ => by
            simp; omega⟩
        rw [hk, set_blank,
          show cols - (pre ++ [c]).length = k by
            simp; omega]

theorem printInv_put {cols : Nat} {s : LinePrint} (h : PrintInv cols s) (hp : s.pending = false)
    {c : Cell} (hc : Ref.glyphOf c = c) : PrintInv cols (putGlyph cols s c) := by
  obtain ⟨pre, hl, hlen, he, hx⟩ := putRow_inv h.row hp hc
  unfold putGlyph
  split
  · exact ⟨h.done, ⟨pre, hl, hlen, he, fun h' => absurd h' (by simp)⟩⟩
  · rename_i hn
    exact ⟨h.done, ⟨pre, hl, hlen, he, fun _ => (hx hn).symm⟩⟩

/-- A print of a glyph keeps a line's print as `PrintInv` says. -/
theorem printInv_print {cols : Nat} {s : LinePrint} (h : PrintInv cols s) {c : Cell}
    (hc : Ref.glyphOf c = c) : PrintInv cols (s.print cols c) := by
  have hw : c.width ≠ 0 := by rcases glyph_width hc with h | h <;> omega
  rw [linePrint_eq hw]
  obtain ⟨h1, hp1⟩ := printInv_wrapFirst h
  obtain ⟨h2, hp2⟩ := printInv_padFirst h1 hp1 c
  exact printInv_put h2 hp2 hc

/-- …and so does a print of glyphs, one by one. -/
theorem printInv_foldl {cols : Nat} (line : List Cell) (hg : ∀ c ∈ line, Ref.glyphOf c = c) :
    ∀ s, PrintInv cols s → PrintInv cols (line.foldl (LinePrint.print cols) s) := by
  induction line with
  | nil => exact fun s h => h
  | cons c rest ih =>
    intro s h
    exact
      ih (fun c' h' => hg c' (List.mem_cons_of_mem _ h')) _
        (printInv_print h (hg c (List.mem_cons_self ..)))

/-- The rows a line's print closes with are laid out (`LinePrint.close`). -/
theorem close_laid {cols : Nat} {s : LinePrint} (h : PrintInv cols s) (e : End) (pad : Pen) :
    ∀ r ∈ s.close cols e pad, Ref.laid r.1 = true := by
  intro r hr
  unfold LinePrint.close at hr
  split at hr
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h.done r hr
    · exact h.row.laid
  · rename_i hn
    split at hr
    · rename_i hm
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h.done r hr
      · have hp : s.pending = false := by
          cases hq : s.pending
          · rfl
          · exact absurd ⟨hm.1, hq⟩ hn
        exact
          h.row.laid_set hp (glyph_blank _)
            (by
              rw [blank_width]; decide)
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h.done r hr
      · exact h.row.laid

/-- **A line printed into rows is laid out** (`wrapLine`), when its cells are glyphs: at every
width, whatever its end and its pad. -/
theorem wrapLine_laid (cols : Nat) (e : End) (pad : Pen) (line : List Cell)
    (hg : ∀ c ∈ line, Ref.glyphOf c = c) : ∀ r ∈ wrapLine cols e pad line, Ref.laid r.1 = true :=
  close_laid (printInv_foldl line hg _ (printInv_start cols)) e pad

/-! ### How the rows of a line printed anew end -/

/-- A line's print whose rows end as the door keeps them (`endsLoaded`), the row it prints into
ending hard; that row is as wide as the terminal, the next character prints within it unless one
waits to wrap, and it follows no padded row when the next character prints at its first column. -/
structure EndsInv (cols : Nat) (s : LinePrint) : Prop where
  /-- The row printed into is as wide as the terminal. -/
  size : s.row.size = cols
  /-- The rows end as the door keeps them, the row printed into ending hard. -/
  loaded : endsLoaded (s.done ++ [(s.row, .hard)]) = true
  /-- The next character prints within the row, unless one waits to wrap. -/
  room : s.pending = false → s.x < cols ∨ cols = 0
  /-- A row whose next character prints at its first column follows no padded row. -/
  head : s.pending = false → s.x = 0 → ∀ d, s.done.getLast? = some d → d.2 ≠ .padded

/-- A line's print before its first character is as `EndsInv` says. -/
theorem endsInv_start (cols : Nat) : EndsInv cols (LinePrint.start cols) where
  size := Array.size_replicate
  loaded := rfl
  room _ := by
    show 0 < cols ∨ cols = 0
    omega
  head _ _ _ hd := nomatch hd

theorem endsInv_wrapFirst {cols : Nat} {s : LinePrint} (h : EndsInv cols s) :
    EndsInv cols (wrapFirst cols s) ∧ (wrapFirst cols s).pending = false := by
  unfold wrapFirst
  split
  · refine ⟨⟨Array.size_replicate, ?_, fun _ => ?_, fun _ _ d hd => ?_⟩, rfl⟩
    · show
        endsLoaded ((s.done ++ [(s.row, .soft)]) ++ [(Array.replicate cols default, .hard)]) = true
      rw [List.append_assoc, List.singleton_append, endsLoaded_append_cons, endsLoaded_cons]
      refine ⟨h.loaded, ?_, rfl⟩
      show Ref.loadedEnd s.row (Array.replicate cols default) .soft = .soft
      simp [Ref.loadedEnd, h.size]
    · show 0 < cols ∨ cols = 0
      omega
    · change (s.done ++ [(s.row, End.soft)]).getLast? = some d at hd
      rw [List.getLast?_concat, Option.some.injEq] at hd
      subst hd
      exact nofun
  · rename_i hp
    exact ⟨h, by simpa using hp⟩

/-- A glyph written where the next character prints, with no pad before it, keeps a line's print
as `EndsInv` says. -/
theorem endsInv_put {cols : Nat} {s : LinePrint} (h : EndsInv cols s) (hp : s.pending = false)
    {c : Cell} (hw : c.width ≠ 0) : EndsInv cols (putGlyph cols s c) := by
  have hsize : (putRow cols s c).size = cols := by
    unfold putRow
    split
    · rw [Array.size_setIfInBounds, h.size]
    · split
      · rw [Array.size_setIfInBounds, Array.size_setIfInBounds, h.size]
      · rw [Array.size_setIfInBounds, h.size]
  have hloaded : endsLoaded (s.done ++ [(putRow cols s c, .hard)]) = true := by
    refine endsLoaded_last h.loaded (hsize.trans h.size.symm) ?_
    by_cases hx : s.x = 0
    · exact Or.inr (h.head hp hx)
    · left
      have hx1 : s.x + 1 ≠ 0 := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
      unfold putRow
      split
      · rw [Array.getElem?_setIfInBounds_ne hx]
      · split
        · rw [Array.getElem?_setIfInBounds_ne hx1, Array.getElem?_setIfInBounds_ne hx]
        · rw [Array.getElem?_setIfInBounds_ne hx]
  unfold putGlyph
  split
  · exact ⟨hsize, hloaded, nofun, nofun⟩
  · rename_i hn
    refine ⟨hsize, hloaded, fun _ => Or.inl ?_, fun _ hx => ?_⟩
    · show s.x + c.width < cols
      omega
    · have hx' : s.x + c.width = 0 := hx
      omega

/-- A glyph of two columns that wraps early, its pad `R` done before it, keeps a line's print as
`EndsInv` says. -/
theorem endsInv_pad {cols : Nat} {s : LinePrint} {R : Row} {c : Cell}
    (hR : endsLoaded (s.done ++ [(R, .hard)]) = true) (hRs : R.size = cols)
    (hRl : R.getD (cols - 1) default = Ref.blank c.pen) (h2 : c.width = 2) (hcols : 2 ≤ cols) :
    EndsInv cols (putGlyph cols (s.next cols R .padded) c) := by
  have hrow :
    putRow cols (s.next cols R .padded) c =
      ((Array.replicate cols default).setIfInBounds 0 c).setIfInBounds 1
        { width := 0, pen := c.pen } := by
    unfold putRow
    dsimp only [LinePrint.next]
    split
    · rename_i h
      omega
    · rfl
  have hs2 : (putRow cols (s.next cols R .padded) c).size = cols := by
    rw [hrow, Array.size_setIfInBounds, Array.size_setIfInBounds, Array.size_replicate]
  have h0 : (putRow cols (s.next cols R .padded) c).getD 0 default = c := by
    have h10 : (1 : Nat) ≠ 0 := by decide
    have h0c : 0 < (Array.replicate cols (default : Cell)).size := by
      rw [Array.size_replicate]
      omega
    rw [hrow, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h10,
      Array.getElem?_setIfInBounds_self_of_lt h0c, Option.getD_some]
  have hp : Ref.padsBefore R (putRow cols (s.next cols R .padded) c) = true := by
    unfold Ref.padsBefore
    rw [hRs, hRl, h0, h2, decide_eq_true hcols,
      decide_eq_true (show Ref.blank c.pen = Ref.blank (Ref.blank c.pen).pen from rfl)]
    rfl
  have hpair : Ref.loadedEnd R (putRow cols (s.next cols R .padded) c) .padded = .padded := by
    simp only [Ref.loadedEnd]
    rw [ite_eq_left (hRs.trans hs2.symm), ite_eq_left hp]
  have hloaded :
    endsLoaded ((s.done ++ [(R, .padded)]) ++ [(putRow cols (s.next cols R .padded) c, .hard)]) =
      true := by
    rw [List.append_assoc, List.singleton_append, endsLoaded_append_cons, endsLoaded_cons]
    exact ⟨hR, hpair, rfl⟩
  unfold putGlyph
  split
  · exact ⟨hs2, hloaded, nofun, nofun⟩
  · rename_i hn
    have hn' : ¬cols ≤ 0 + c.width := hn
    refine ⟨hs2, hloaded, fun _ => Or.inl ?_, fun _ hx => ?_⟩
    · show 0 + c.width < cols
      omega
    · have hx' : 0 + c.width = 0 := hx
      omega

/-- A print keeps a line's print as `EndsInv` says. -/
theorem endsInv_print {cols : Nat} {s : LinePrint} (h : EndsInv cols s) (c : Cell) :
    EndsInv cols (s.print cols c) := by
  by_cases hw : c.width = 0
  · unfold LinePrint.print
    rw [ite_eq_left hw]
    exact h
  rw [linePrint_eq hw]
  obtain ⟨h1, hp1⟩ := endsInv_wrapFirst h
  unfold padFirst
  split
  · rename_i hc
    obtain ⟨h2, hcols, hx⟩ := hc
    have hx' : (wrapFirst cols s).x = cols - 1 := by rcases h1.room hp1 with h' | h' <;> omega
    have hlt : (wrapFirst cols s).x < (wrapFirst cols s).row.size := by
      rw [h1.size]
      omega
    have hx0 : (wrapFirst cols s).x ≠ 0 := by omega
    have hR :
      endsLoaded
          ((wrapFirst cols s).done ++
            [((wrapFirst cols s).row.setIfInBounds (wrapFirst cols s).x (Ref.blank c.pen),
                .hard)]) =
        true := by
      refine endsLoaded_last h1.loaded Array.size_setIfInBounds (Or.inl ?_)
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne hx0]
    have hRl :
      ((wrapFirst cols s).row.setIfInBounds (wrapFirst cols s).x (Ref.blank c.pen)).getD (cols - 1)
          default =
        Ref.blank c.pen := by
      rw [Array.getD_eq_getD_getElem?, ← hx', Array.getElem?_setIfInBounds_self_of_lt hlt,
        Option.getD_some]
    exact endsInv_pad hR (by rw [Array.size_setIfInBounds, h1.size]) hRl h2 hcols
  · exact endsInv_put h1 hp1 hw

/-- …and so does a print of characters, one by one. -/
theorem endsInv_foldl {cols : Nat} (line : List Cell) :
    ∀ s, EndsInv cols s → EndsInv cols (line.foldl (LinePrint.print cols) s) := by
  induction line with
  | nil => exact fun s h => h
  | cons c rest ih => exact fun s h => ih _ (endsInv_print h c)

/-- **A line printed anew ends its rows as the door keeps them** (`wrapLine`), at every width and
with any pad. -/
theorem endsLoaded_wrapLine (cols : Nat) (pad : Pen) (line : List Cell) :
    endsLoaded (wrapLine cols .hard pad line) = true := by
  unfold wrapLine LinePrint.close
  rw [ite_eq_right fun h => h.1 rfl, ite_eq_right fun h => h.1 rfl]
  exact (endsInv_foldl line _ (endsInv_start cols)).loaded

/-! ## The main screen and its history -/

/-- The runs of rows hold the rows, in order (`Ref.runsOf`). -/
theorem runsOf_flatten (acc rows : List (Row × End)) :
    (Ref.runsOf acc rows).flatten = acc ++ rows := by
  induction rows generalizing acc with
  | nil =>
    unfold Ref.runsOf
    split
    · rename_i h
      simp only [List.isEmpty_iff] at h
      simp [h]
    · simp
  | cons r rest ih =>
    unfold Ref.runsOf
    split
    · simp [ih]
    · rw [ih]
      simp

/-- Lists each made no shorter make a list no shorter. -/
theorem length_le_flatMap {α β : Type} (L : List (List α)) (f : List α → List β)
    (hf : ∀ l ∈ L, l.length ≤ (f l).length) : L.flatten.length ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.flatten_cons, List.flatMap_cons, List.length_append]
    have h1 := hf l (List.mem_cons_self ..)
    have h2 := ih (fun l' h' => hf l' (List.mem_cons_of_mem _ h'))
    omega

/-- A run laid out takes no fewer rows than it took (`Ref.relaidRun`). -/
theorem length_le_relaidRun (least : Nat) (run : List (Row × End)) :
    run.length ≤ (Ref.relaidRun least run).length := by
  unfold Ref.relaidRun
  split
  · exact Nat.le_refl _
  · simp only [List.length_append, List.length_replicate]
    omega

/-- **Rows laid out take no fewer rows than they took** (`Ref.relay`). -/
theorem length_le_relay (least : Nat) (rows : List (Row × End)) :
    rows.length ≤ (Ref.relay least rows).length := by
  have h :=
    length_le_flatMap (Ref.runs (Ref.loadedEnds rows)) (Ref.relaidRun least)
      (fun run _ => length_le_relaidRun least run)
  unfold Ref.runs at h
  rw [runsOf_flatten, List.nil_append, length_loadedEnds] at h
  exact h

/-- A run laid out is laid out: kept when each of its rows is, and else its line printed anew
(`wrapLine`) and then blank rows. -/
theorem laid_of_mem_relaidRun (least : Nat) (run : List (Row × End)) :
    ∀ r ∈ Ref.relaidRun least run, Ref.laid r.1 = true := by
  intro r hr
  unfold Ref.relaidRun at hr
  split at hr
  · rename_i h
    exact List.all_eq_true.1 h r hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact wrapLine_laid _ _ _ _ (glyphsOf_glyph _) r hr
    · rw [List.eq_of_mem_replicate hr]
      show Ref.laid (Array.replicate _ default) = true
      rw [← List.toArray_replicate]
      exact laid_replicate glyph_default (by decide) _

/-- **Rows as these widths lay them out are laid out** (`Ref.relay`). -/
theorem laid_of_mem_relay (least : Nat) (rows : List (Row × End)) :
    ∀ r ∈ Ref.relay least rows, Ref.laid r.1 = true := by
  intro r hr
  obtain ⟨run, -, hr⟩ := List.mem_flatMap.1 hr
  exact laid_of_mem_relaidRun least run r hr

/-- A run that ends as the door keeps it does so laid out. -/
theorem endsLoaded_relaidRun (least : Nat) {run : List (Row × End)} (h : endsLoaded run = true) :
    endsLoaded (Ref.relaidRun least run) = true := by
  unfold Ref.relaidRun
  split
  · exact h
  · exact endsLoaded_append (endsLoaded_wrapLine _ _ _) (endsLoaded_replicate _ _)

/-- **Rows as these widths lay them out end as the door keeps them** (`Ref.relay`). -/
theorem endsLoaded_relay (least : Nat) (rows : List (Row × End)) :
    endsLoaded (Ref.relay least rows) = true :=
  endsLoaded_flatMap _ _ fun run hr =>
    endsLoaded_relaidRun least (endsLoaded_of_mem_runs (endsLoaded_loadedEnds rows) run hr)

/-- The newest `n` entries of a list that holds `n` at least are `n` entries. -/
theorem length_newest {α : Type} (n : Nat) (l : List α) (h : n ≤ l.length) :
    (newest n l).length = n := by
  unfold newest
  simp only [List.length_drop]
  omega

/-- The newest `n` entries of a list are `n` at most. -/
theorem length_newest_le {α : Type} (n : Nat) (l : List α) : (newest n l).length ≤ n := by
  unfold newest
  simp only [List.length_drop]
  omega

/-- The newest entries of a list are entries of it. -/
theorem mem_of_mem_newest {α : Type} {n : Nat} {l : List α} {a : α} (h : a ∈ newest n l) :
    a ∈ l := List.mem_of_mem_drop h

/-- The rows the main screen shows once laid out are as many as it has, and laid out
(`Ref.mainShown`). -/
theorem mainShown_relaid (least : Nat) (H S : List (Row × End)) :
    (Ref.mainShown least H S).length = S.length ∧
      ∀ r ∈ Ref.mainShown least H S, Ref.laid r.1 = true := by
  refine
    ⟨length_newest _ _ ?_, fun r hr => laid_of_mem_relay least (H ++ S) r (mem_of_mem_newest hr)⟩
  have := length_le_relay least (H ++ S)
  simp only [List.length_append] at this
  omega

/-- The history the main screen keeps once laid out is `cap` rows at most, laid out
(`Ref.mainKept`). -/
theorem mainKept_relaid (cap least : Nat) (H S : List (Row × End)) :
    (Ref.mainKept cap least H S).length ≤ cap ∧
      ∀ r ∈ Ref.mainKept cap least H S, Ref.laid r.1 = true :=
  ⟨length_newest_le _ _, fun r hr =>
    laid_of_mem_relay least (H ++ S) r (List.mem_of_mem_take (mem_of_mem_newest hr))⟩

/-- The history the main screen keeps once laid out, and then the rows it shows, are the newest
rows laid out (`Ref.mainKept`, `Ref.mainShown`). -/
theorem kept_shown (cap least : Nat) (H S : List (Row × End)) :
    Ref.mainKept cap least H S ++ Ref.mainShown least H S =
      (Ref.relay least (H ++ S)).drop ((Ref.relay least (H ++ S)).length - S.length - cap) := by
  unfold Ref.mainKept Ref.mainShown newest
  generalize Ref.relay least (H ++ S) = R
  rw [List.length_take]
  have hm : min (R.length - S.length) R.length = R.length - S.length := by omega
  rw [hm]
  have hk : R.length - S.length - cap ≤ (R.take (R.length - S.length)).length := by
    rw [List.length_take]
    omega
  have := List.drop_append_of_le_length (l₂ := R.drop (R.length - S.length)) hk
  rw [List.take_append_drop] at this
  rw [this]

/-- **The history the main screen keeps once laid out, and then the rows it shows, end as the
door keeps them** (`Ref.mainKept`, `Ref.mainShown`). -/
theorem endsLoaded_kept_shown (cap least : Nat) (H S : List (Row × End)) :
    endsLoaded (Ref.mainKept cap least H S ++ Ref.mainShown least H S) = true := by
  rw [kept_shown]
  exact endsLoaded_drop (endsLoaded_relay least (H ++ S)) _

/-- …and so do the rows it shows alone. -/
theorem endsLoaded_mainShown (least : Nat) (H S : List (Row × End)) :
    endsLoaded (Ref.mainShown least H S) = true :=
  endsLoaded_of_append (endsLoaded_kept_shown 0 least H S)

/-! ## The state laid out -/

/-- The rows of a grid with their ends are `rows` of them (`rowsEnded`). -/
theorem length_rowsEnded (g : Array Row) (es : Array End) (rows cols : Nat) (p : Pen) :
    (rowsEnded g es rows cols p).length = rows := by simp [rowsEnded]

/-- The rows of rows laid out are laid out, each of them checked. -/
theorem all_laid_map (l : List (Row × End)) (h : ∀ r ∈ l, Ref.laid r.1 = true) :
    (l.map (·.1)).all Ref.laid = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact h r hr

/-- Rows with their ends, split into the rows and the ends and paired again, are themselves. -/
theorem ended_unzip : ∀ h : List (Row × End), ended (h.map Prod.fst) (h.map Prod.snd) = h
  | [] => rfl
  | (r, e) :: t => by
    show (r, e) :: ended (t.map Prod.fst) (t.map Prod.snd) = (r, e) :: t
    rw [ended_unzip t]

/-- A history made of rows with their ends reads back their rows (`Ring.ofEnded`)… -/
theorem ofEnded_toList (h : List (Row × End)) : (Ring.ofEnded h).toList = h.map Prod.fst := by
  simp [Ring.ofEnded, Ring.toList]

/-- …and their ends… -/
theorem ofEnded_endsList (h : List (Row × End)) : (Ring.ofEnded h).endsList = h.map Prod.snd := by
  simp [Ring.ofEnded, Ring.endsList, Ring.endsArr]

/-- …so the rows with their ends. -/
theorem ended_ofEnded (h : List (Row × End)) :
    ended (Ring.ofEnded h).toList (Ring.ofEnded h).endsList = h := by
  rw [ofEnded_toList, ofEnded_endsList, ended_unzip]

/-- Rows that end as the door keeps them, a screen's worth, stored as an array of rows and one of
ends, read back as `Vt.getRow` and `Vt.rowEnd` read them (`rowsEnded`): themselves. -/
theorem rowsEnded_of_endsLoaded {l : List (Row × End)} {rows : Nat} (hl : l.length = rows)
    (hj : endsLoaded l = true) (cols : Nat) (p : Pen) :
    rowsEnded (l.map (·.1)).toArray (l.map (·.2)).toArray rows cols p = l := by
  apply List.ext_getElem
  · rw [length_rowsEnded, hl]
  · intro y _ h2
    simp only [rowsEnded, List.getElem_map, List.getElem_range]
    refine Prod.ext ?_ ?_
    · show (l.map (·.1)).toArray.getD y (blankRow cols p) = l[y].1
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem h2]
      rfl
    · show endOf (l.map (·.2)).toArray rows y = l[y].2
      unfold endOf
      split
      · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_eq_getElem h2]
        rfl
      · have hy : y = l.length - 1 := by omega
        refine (hard_of_endsLoaded hj ?_).symm
        rw [List.getLast?_eq_getElem?, ← hy, List.getElem?_eq_getElem h2]

/-- **The relayout ends its rows as the door keeps them** (`Vt.relayout`, `Vt.endsJudged`): the
main screen's with the history before them, and the alternate screen's, shown, kept or
stashed. -/
theorem endsJudged_relayout (v : Vt) : v.relayout.endsJudged = true := by
  unfold Vt.relayout
  dsimp only
  split
  · rename_i hv
    unfold Vt.endsJudged
    dsimp only
    rw [hv]
    dsimp only
    rw [ended_ofEnded, Bool.and_eq_true,
      rowsEnded_of_endsLoaded ((mainShown_relaid _ _ _).1.trans (length_rowsEnded _ _ _ _ _))
        (endsLoaded_mainShown _ _ _),
      rowsEnded_of_endsLoaded ((length_altRelaid _).trans (length_rowsEnded _ _ _ _ _))
        (endsLoaded_altRelaid _)]
    exact ⟨endsLoaded_kept_shown _ _ _ _, endsLoaded_altRelaid _⟩
  · unfold Vt.endsJudged
    dsimp only
    rw [ended_ofEnded, Bool.and_eq_true,
      rowsEnded_of_endsLoaded ((mainShown_relaid _ _ _).1.trans (length_rowsEnded _ _ _ _ _))
        (endsLoaded_mainShown _ _ _),
      rowsEnded_of_endsLoaded ((length_altRelaid _).trans (length_rowsEnded _ _ _ _ _))
        (endsLoaded_altRelaid _)]
    exact ⟨endsLoaded_altRelaid _, endsLoaded_kept_shown _ _ _ _⟩

/-- A state laid out ends its rows as the door keeps them (`Vt.laidOut`, `Vt.endsJudged`). -/
theorem endsJudged_of_laidOut {v : Vt} (h : v.laidOut = true) : v.endsJudged = true := by
  unfold Vt.laidOut at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-- **The relayout lays a state out** (`Vt.relayout`, `Vt.laidOut`): each screen holds the rows
the state says, every row of the screens and the history is laid out, the history is `sbCap`
rows at most, and every row ends as the door keeps it. -/
theorem laidOut_relayout (v : Vt) : v.relayout.laidOut = true := by
  have hj := endsJudged_relayout v
  revert hj
  unfold Vt.relayout
  dsimp only
  split
  · rename_i hv
    intro hj
    unfold Vt.laidOut
    rw [hj, Bool.and_true]
    dsimp only
    rw [hv]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.size_toArray, List.length_map,
      Ring.ofEnded]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [(mainShown_relaid _ _ _).1, length_rowsEnded]
    · exact all_laid_map _ (mainShown_relaid _ _ _).2
    · rw [length_altRelaid, length_rowsEnded]
    · exact all_laid_map _ (laid_of_mem_altRelaid _)
    · exact all_laid_map _ (mainKept_relaid _ _ _ _).2
    · exact (mainKept_relaid _ _ _ _).1
  · intro hj
    unfold Vt.laidOut
    rw [hj, Bool.and_true]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.size_toArray, List.length_map,
      Ring.ofEnded]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [length_altRelaid, length_rowsEnded]
    · exact all_laid_map _ (laid_of_mem_altRelaid _)
    · rw [(mainShown_relaid _ _ _).1, length_rowsEnded]
    · exact all_laid_map _ (mainShown_relaid _ _ _).2
    · exact all_laid_map _ (mainKept_relaid _ _ _ _).2
    · exact (mainKept_relaid _ _ _ _).1

/-- **What comes out of the fit is laid out** (`Vt.fit`): it was laid out already, which settling
its cursors keeps, or the relayout lays it out. -/
theorem laidOut_fit (v : Vt) : v.fit.laidOut = true := by
  unfold Vt.fit
  split
  · rename_i h
    exact (laidOut_settleCursors v).trans h
  · exact laidOut_relayout v

end Terminal.Vt
