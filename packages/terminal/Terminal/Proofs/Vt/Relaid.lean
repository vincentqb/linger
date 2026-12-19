module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.State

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

/-- The marks a glyph keeps keep themselves. -/
theorem keptMarks_keptMarks (b b' : Char) (ms : List Char) :
    Ref.keptMarks b (Ref.keptMarks b' ms) = Ref.keptMarks b' ms := by
  unfold Ref.keptMarks
  rw [List.filter_eq_self.mpr fun m hm => (List.mem_filter.1 (List.mem_of_mem_take hm)).2,
    List.take_take, Nat.min_self]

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
    show Ref.width c.base = 1 ∨ Ref.width c.base = 2
    omega
  · exact .inl rfl

/-- A cell that is its own glyph takes one column or two. -/
theorem glyph_width {c : Cell} (h : Ref.glyphOf c = c) : c.width = 1 ∨ c.width = 2 :=
  h ▸ glyphOf_width c

/-- What a glyph keeps of its marks is its marks. -/
theorem glyph_marks {c : Cell} (h : Ref.glyphOf c = c) (b : Char) :
    Ref.keptMarks b c.marks = c.marks := by
  rw [← h]
  unfold Ref.glyphOf
  split
  · exact keptMarks_keptMarks b c.base c.marks
  · rfl

/-- The glyphs of cells are glyphs (`Ref.glyphsOf`). -/
theorem glyphsOf_glyph (cells : List Cell) : ∀ c ∈ Ref.glyphsOf cells, Ref.glyphOf c = c := by
  intro c hc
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

/-- What a print leaves of a glyph of two columns on a terminal one column wide, a blank of one
column with the glyph's marks and pen, is a glyph. -/
theorem glyph_narrow {c : Cell} (h : Ref.glyphOf c = c) :
    Ref.glyphOf
        { c with
          base := ' ', width := 1 } =
      { c with
        base := ' ', width := 1 } := by
  have hs : Render.Printable ' ' ∧ Ref.width ' ' ≠ 0 := by decide
  unfold Ref.glyphOf
  dsimp only
  rw [ite_eq_left hs, glyph_marks h]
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
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr
  unfold Ref.clipped
  split
  · assumption
  · exact placeFrom_laid _ _ (glyphsOf_glyph _) 0

/-- The alternate screen laid out in place keeps its rows' count. -/
theorem length_altRelaid (rows : List (Row × End)) : (Ref.altRelaid rows).length = rows.length := by
  simp [Ref.altRelaid]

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
  if c.width = 2 ∧ cols ≤ s.x + 1 then
    s.row.setIfInBounds s.x
      { c with
        base := ' ', width := 1 }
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
    · refine
        ⟨pre ++
            [{ c with
                base := ' ', width := 1 }],
          ?_, ?_, set_next (by omega) _, fun hn => by omega⟩
      · exact laid_append hl (laid_single (glyph_narrow hc) (by simp))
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
    length_le_flatMap (Ref.runs rows) (Ref.relaidRun least)
      (fun run _ => length_le_relaidRun least run)
  unfold Ref.runs at h
  rw [runsOf_flatten, List.nil_append] at h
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

/-- **The relayout lays a state out** (`Vt.relayout`, `Vt.laidOut`): each screen holds the rows
the state says, every row of the screens and the history is laid out, and the history is `sbCap`
rows at most. -/
theorem laidOut_relayout (v : Vt) : v.relayout.laidOut = true := by
  unfold Vt.relayout
  dsimp only
  split
  · rename_i hv
    unfold Vt.laidOut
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
  · unfold Vt.laidOut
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

/-- **What comes out of the fit is laid out** (`Vt.fit`): it was laid out already and is kept, or
the relayout lays it out. -/
theorem laidOut_fit (v : Vt) : v.fit.laidOut = true := by
  unfold Vt.fit
  split
  · assumption
  · exact laidOut_relayout v

end Terminal.Vt
