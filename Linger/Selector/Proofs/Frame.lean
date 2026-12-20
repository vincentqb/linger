module

public import Linger.Selector.CoreCode.Picker
public import Linger.Display.CoreSpec
public import Terminal.CoreSpec
public import Terminal.CoreCode.Render
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.CoreCode.Picker
import all Linger.Display.CoreCode.Listing
import Linger.Display.Proofs.Clean
import Input.Proofs
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
-- The proof layer is module-private, so `safeChar_eq_self` arrives through `import all`.
import all Terminal.Proofs.Render
import all Terminal.Proofs.Vt

public section

/-! # The selector's frame is clean

What the selector writes is made of the pieces `Display.Clean` lists: its frame (an SGR reset,
the cursor home, then rows of printable characters in SGR pens joined by CR LF), each row's own
paint, an update (cursor moves and rows' paints) and the sequences that take and give back the
terminal. A row is the glyphs of the cells `styledCells` builds from a frame line, laid out as the
emulator's reference lays glyphs out (`Ref.laid`), each `Fit`: a printable base and at most eight
printable marks, its base taking a column unless the cell is a shadow, so a row's paint never parks
the cursor between a wide glyph and its shadow. Pairing joins each flag, so a row holds no cell
back (`Terminal.Render.Joinless`), which the repaint proofs read (`Linger.Selector.Proofs.Repaint`).
-/

namespace Linger.Selector.Picker

open Linger.Display
open Terminal.Vt (Cell Pen charWidth)

/-- A cell as the picker lays one out: a printable base, at most eight printable marks, each of no
width or a regional indicator, and a base that takes a column unless the cell is a shadow. -/
def Fit (c : Cell) : Prop :=
  Printable c.base ∧
    (∀ m ∈ c.marks, Printable m ∧ (charWidth m = 0 ∨ Terminal.Vt.Ref.regional m = true)) ∧
    c.marks.length ≤ 8 ∧ (c.width ≠ 0 → charWidth c.base ≠ 0)

/-- A colour as the picker sets one: the default, or one of the eight (SGR 30 to 37 and 40 to
47). -/
def PlainColor (c : Terminal.Vt.Color) : Prop :=
  c = .default ∨ ∃ i : UInt8, c = .idx i ∧ i.toNat < 8

/-- A pen as the picker builds one (`penOf`): neither blinking nor struck through, and each of its
colours the default or one of the eight, so that the model states each of its attributes. -/
def Plain (p : Pen) : Prop := p.blink = false ∧ p.strike = false ∧ PlainColor p.fg ∧ PlainColor p.bg

private theorem frameChar_printable (raw : Char) : Printable (frameChar raw) := by
  unfold frameChar
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact printable_of_bounds ((Input.printable_iff raw).mp h.1)
  · simp only [Printable]
    decide

private theorem frameChar_bidi (raw : Char) :
    Linger.Target.Name.bidiControl (frameChar raw) = false := by
  unfold frameChar
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  · decide

/-- A cell as a terminal draws it as written: its base and its marks hold no bidirectional
control. -/
def Bidiless (c : Cell) : Prop :=
  Linger.Target.Name.bidiControl c.base = false ∧
    ∀ m ∈ c.marks, Linger.Target.Name.bidiControl m = false

private theorem plain_empty : Plain ({} : Pen) := ⟨rfl, rfl, .inl rfl, .inl rfl⟩

/-- An attribute but a palette colour and a direct one keeps a pen plain. -/
private theorem plain_apply {p : Pen} (hp : Plain p) :
    ∀ a : Terminal.Vt.Ref.Sgr,
      (match a with
          | .fg256 _ | .bg256 _ | .fgRgb _ _ _ | .bgRgb _ _ _ => false
          | _ => true) =
          true →
        Plain (Terminal.Vt.Ref.Sgr.apply p a) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  intro a ha
  cases a with
  | reset => exact plain_empty
  | bold => exact ⟨h1, h2, h3, h4⟩
  | faint => exact ⟨h1, h2, h3, h4⟩
  | italic => exact ⟨h1, h2, h3, h4⟩
  | underline => exact ⟨h1, h2, h3, h4⟩
  | inverse => exact ⟨h1, h2, h3, h4⟩
  | conceal => exact ⟨h1, h2, h3, h4⟩
  | doubleUnderline => exact ⟨h1, h2, h3, h4⟩
  | notUnderlined => exact ⟨h1, h2, h3, h4⟩
  | reveal => exact ⟨h1, h2, h3, h4⟩
  | fg8 i =>
    refine ⟨h1, h2, .inr ⟨_, rfl, ?_⟩, h4⟩
    revert i
    decide
  | bg8 i =>
    refine ⟨h1, h2, h3, .inr ⟨_, rfl, ?_⟩⟩
    revert i
    decide
  | fg256 _ => cases ha
  | bg256 _ => cases ha
  | fgRgb _ _ _ => cases ha
  | bgRgb _ _ _ => cases ha
  | fgDefault => exact ⟨h1, h2, .inl rfl, h4⟩
  | bgDefault => exact ⟨h1, h2, h3, .inl rfl⟩

/-- **A style's pen is plain**: each attribute a style selects is one of the model's but a
palette colour and a direct one. -/
theorem plain_penOf (params : List Nat) : Plain (penOf params) := by
  unfold penOf
  suffices
    ∀ (attrs : List Terminal.Vt.Ref.Sgr) (p : Pen),
      (∀ a ∈ attrs, ∃ n, attributeOf n = some a) →
        Plain p → Plain (attrs.foldl Terminal.Vt.Ref.Sgr.apply p)
    by
    refine this _ {} (fun a ha => ?_) plain_empty
    obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp ha
    exact ⟨n, hn⟩
  intro attrs
  induction attrs with
  | nil =>
    intro p _ hp; exact hp
  | cons a rest ih =>
    intro p hall hp
    refine ih _ (fun b hb => hall b (List.mem_cons_of_mem _ hb)) (plain_apply hp a ?_)
    obtain ⟨n, hn⟩ := hall a List.mem_cons_self
    have hmem := List.mem_of_find?_eq_some hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl

/-! ## A frame line's row

A row's cells are the glyphs of the line's characters, their shadows and blanks
(`mem_placeFrom`), each drawn as written in a plain pen (`Made`) and each `Fit`. Pairing leaves no
regional indicator with no marks before a regional indicator (`flagsJoined_paired`), so a row
holds no cell back (`Terminal.Render.Joinless`). -/

/-- A cell the picker's characters make: its base and its marks drawn as written, in a plain
pen. -/
private def Made (c : Cell) : Prop := Drawable c.base ∧ (∀ m ∈ c.marks, Drawable m) ∧ Plain c.pen

private theorem space_drawable :
    Drawable ' ' := ⟨by
    simp only [Printable]; decide, by decide⟩

private theorem made_empty : Made ({} : Cell) :=
  ⟨space_drawable, fun _ h => absurd h List.not_mem_nil, plain_empty⟩

private theorem made_blank {p : Pen} (hp : Plain p) : Made (Terminal.Vt.Ref.blank p) :=
  ⟨space_drawable, fun _ h => absurd h List.not_mem_nil, ⟨rfl, rfl, .inl rfl, hp.2.2.2⟩⟩

private theorem made_shadowOf {g : Cell} (h : Made g) : Made (Terminal.Vt.Ref.shadowOf g) :=
  ⟨space_drawable, fun _ h => absurd h List.not_mem_nil, h.2.2⟩

/-- The cells `styledCells` adds are drawn as written, in the pens of the characters it reads, and
it keeps the cells it is given so. -/
private theorem made_styledCells :
    ∀ (input : List (Char × Pen)) (cells : List Cell),
      (∀ x ∈ input, Plain x.2) → (∀ c ∈ cells, Made c) → ∀ c ∈ styledCells cells input, Made c := by
  intro input
  induction input with
  | nil =>
    intro cells _ hc; simpa [styledCells] using hc
  | cons head rest ih =>
    obtain ⟨raw, pen⟩ := head
    intro cells hin hc
    have hp : Plain pen := hin (raw, pen) List.mem_cons_self
    have hin' := fun x (hx : x ∈ rest) => hin x (List.mem_cons_of_mem _ hx)
    have hd : Drawable (frameChar raw) := ⟨frameChar_printable raw, frameChar_bidi raw⟩
    unfold styledCells
    split
    · split
      · rename_i last before
        refine ih _ hin' fun c hcm => ?_
        simp only [List.mem_cons] at hcm
        rcases hcm with rfl | hcm
        · obtain ⟨hb, hm, hpen⟩ := hc last List.mem_cons_self
          refine ⟨hb, fun m hm' => ?_, hpen⟩
          simp only [List.mem_append, List.mem_singleton] at hm'
          rcases hm' with hm' | rfl
          · exact hm m hm'
          · exact hd
        · exact hc c (List.mem_cons_of_mem _ hcm)
      · exact ih [] hin' fun _ h => absurd h List.not_mem_nil
    · refine ih _ hin' fun c hcm => ?_
      simp only [List.mem_cons] at hcm
      rcases hcm with rfl | hcm
      · exact ⟨hd, fun _ h => absurd h List.not_mem_nil, hp⟩
      · exact hc c hcm

private theorem mem_keptMarks {b m : Char} :
    ∀ {ms : List Char}, m ∈ Terminal.Vt.Ref.keptMarks b ms → m ∈ ms
  | [], h => absurd h List.not_mem_nil
  | m0 :: rest, h => by
    rw [Terminal.Vt.Ref.keptMarks] at h
    split at h
    · rcases List.mem_cons.1 (List.mem_of_mem_take h) with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.1 h).1
    · exact (List.mem_filter.1 (List.mem_of_mem_take h)).1

private theorem made_glyphOf {c : Cell} (h : Made c) : Made (Terminal.Vt.Ref.glyphOf c) := by
  obtain ⟨hb, hm, hp⟩ := h
  unfold Terminal.Vt.Ref.glyphOf
  split
  · exact ⟨hb, fun m hm' => hm m (mem_keptMarks (b := c.base) hm'), hp⟩
  · exact ⟨space_drawable, fun _ h => absurd h List.not_mem_nil, hp⟩

private theorem made_paired :
    ∀ l : List Cell, (∀ c ∈ l, Made c) → ∀ c ∈ Terminal.Vt.Ref.paired l, Made c
  | [], _ => fun c hc => absurd hc List.not_mem_nil
  | [_], h => fun c hc => h c hc
  | a :: b :: rest, h => by
    intro c hc
    rw [Terminal.Vt.Ref.paired] at hc
    split at hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨ha, -, hpa⟩ := h a List.mem_cons_self
        obtain ⟨hb, hmb, -⟩ := h b (List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨ha, fun m hm => ?_, hpa⟩
        rcases List.mem_cons.1 (mem_keptMarks (b := a.base) hm) with rfl | hm
        · exact hb
        · exact hmb m hm
      · exact
          made_paired rest (fun c hc => h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) c
            hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h _ List.mem_cons_self
      · exact made_paired (b :: rest) (fun c hc => h c (List.mem_cons_of_mem _ hc)) c hc

private theorem made_glyphsOf (cells : List Cell) (h : ∀ c ∈ cells, Made c) :
    ∀ c ∈ Terminal.Vt.Ref.glyphsOf cells, Made c := by
  unfold Terminal.Vt.Ref.glyphsOf
  refine made_paired _ fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact made_glyphOf (h d (List.mem_filter.1 hd).1)

/-- What glyphs put from a column hold: the glyphs, their shadows, blanks in their pens'
backgrounds and blanks. -/
private theorem mem_placeFrom {n : Nat} {c : Cell} :
    ∀ {gs : List Cell} {x : Nat},
      c ∈ Terminal.Vt.Ref.placeFrom n x gs →
        c = {} ∨ ∃ g ∈ gs, c = g ∨ c = Terminal.Vt.Ref.shadowOf g ∨ c = Terminal.Vt.Ref.blank g.pen
  | [], _, h => by
    unfold Terminal.Vt.Ref.placeFrom at h
    exact .inl (List.eq_of_mem_replicate h)
  | g :: rest, _, h => by
    unfold Terminal.Vt.Ref.placeFrom at h
    split at h
    · rcases List.mem_append.1 h with h | h
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨_, List.mem_cons_self, .inl rfl⟩
          · obtain rfl := List.mem_singleton.1 h
            exact .inr ⟨g, List.mem_cons_self, .inr (.inl rfl)⟩
        · obtain rfl := List.mem_singleton.1 h
          exact .inr ⟨_, List.mem_cons_self, .inl rfl⟩
      · rcases mem_placeFrom h with h | ⟨g', hg', h⟩
        · exact .inl h
        · exact .inr ⟨g', List.mem_cons_of_mem _ hg', h⟩
    · exact .inr ⟨g, List.mem_cons_self, .inr (.inr (List.eq_of_mem_replicate h))⟩

private theorem made_input (line : List (String × List (List Nat))) :
    ∀ x ∈ line.flatMap (fun run => run.1.toList.map fun char => (char, stylePen run.2)),
      Plain x.2 := by
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨run, -, ch, -, rfl⟩ := hx
  exact plain_penOf _

/-- **Each cell of a frame line's row is made of the line's characters**: drawn as written, in a
plain pen. -/
private theorem styledRow_made (cols : Nat) (line : List (String × List (List Nat))) :
    ∀ c ∈ (styledRow cols line).toList, Made c := by
  intro c hc
  simp only [styledRow, List.toList_toArray, List.mem_append, List.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · rcases mem_placeFrom hc with rfl | ⟨g, hg, h⟩
    · exact made_empty
    · have hmade :=
        made_glyphsOf _
          (fun d hd =>
            made_styledCells _ [] (made_input line) (fun _ h => absurd h List.not_mem_nil) d
              (List.mem_reverse.1 hd))
          g hg
      rcases h with rfl | rfl | rfl
      · exact hmade
      · exact made_shadowOf hmade
      · exact made_blank hmade.2.2
  · exact made_empty

private theorem fit_of_cellOk {c : Cell} (h : Terminal.Vt.CellOk c) : Fit c := by
  obtain ⟨hb, hw, hl, hm⟩ := h
  refine ⟨hb, fun m hmem => ?_, hl, fun h0 hz => ?_⟩
  · refine ⟨Terminal.Vt.MarksOk.emittable hm m hmem, ?_⟩
    cases hms : c.marks with
    | nil =>
      rw [hms] at hmem
      exact absurd hmem List.not_mem_nil
    | cons m0 rest =>
      rw [hms] at hm hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact hm.2.1.imp_right fun h => h.2
      · exact .inl (hm.2.2 m hmem).1
  · have hz' : Terminal.Vt.Ref.width c.base = 0 := hz
    have hg := hw h0
    unfold Terminal.Vt.Ref.glyphWidth at hg
    rw [ite_eq_right fun h => absurd (h.1.symm.trans hz') (by decide), hz'] at hg
    exact h0 hg.symm

private theorem fit_space {c : Cell} (hb : c.base = ' ') (hm : c.marks = []) : Fit c := by
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  · rw [hb]; simp only [Printable]; decide
  · rw [hm]; exact fun _ h => absurd h List.not_mem_nil
  · rw [hm]; exact Nat.zero_le _
  · rw [hb]; decide

/-- Each cell of a frame line's row is `Fit`: a glyph, a glyph's shadow or a blank. -/
private theorem styledRow_fit (cols : Nat) (line : List (String × List (List Nat))) :
    ∀ c ∈ (styledRow cols line).toList, Fit c := by
  intro c hc
  simp only [styledRow, List.toList_toArray, List.mem_append, List.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · rcases mem_placeFrom hc with rfl | ⟨g, hg, h⟩
    · exact fit_space rfl rfl
    · have hgl := Terminal.Vt.glyphsOf_glyph _ g hg
      rcases h with rfl | rfl | rfl
      · have hok := Terminal.Vt.cellOk_glyphOf c
        rw [hgl] at hok
        exact fit_of_cellOk hok
      · exact fit_space rfl rfl
      · exact fit_space rfl rfl
  · exact fit_space rfl rfl

/-- Glyphs put from column `x` of a row `n` columns wide take its columns from `x` on. -/
private theorem length_placeFrom (n : Nat) :
    ∀ (gs : List Cell) (x : Nat),
      (∀ g ∈ gs, g.width = 1 ∨ g.width = 2) → (Terminal.Vt.Ref.placeFrom n x gs).length = n - x
  | [], x, _ => by
    unfold Terminal.Vt.Ref.placeFrom
    exact List.length_replicate
  | g :: rest, x, h => by
    unfold Terminal.Vt.Ref.placeFrom
    split
    · rename_i hfit
      rw [List.length_append,
        length_placeFrom n rest (x + g.width) fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]
      rcases h g List.mem_cons_self with h1 | h2
      · rw [ite_eq_right (by omega), List.length_singleton]
        omega
      · rw [ite_eq_left h2]
        simp only [List.length_cons, List.length_nil]
        omega
    · exact List.length_replicate

private theorem length_placeGlyphs (n : Nat) (cells : List Cell) :
    (Terminal.Vt.Ref.placeFrom n 0 (Terminal.Vt.Ref.glyphsOf cells)).length = n :=
  length_placeFrom n _ 0 fun g hg => Terminal.Vt.glyph_width (Terminal.Vt.glyphsOf_glyph cells g hg)

/-- A frame line's row is as wide as the terminal. -/
private theorem styledRow_size (cols : Nat) (line : List (String × List (List Nat))) :
    (styledRow cols line).size = cols := by
  simp only [styledRow, List.size_toArray, List.length_append, List.length_replicate,
    length_placeGlyphs]
  omega

/-- A frame line's row is laid out as the emulator's reference lays glyphs out. -/
private theorem styledRow_laid (cols : Nat) (line : List (String × List (List Nat))) :
    Terminal.Vt.Ref.laid (styledRow cols line) = true := by
  simp only [styledRow]
  exact Terminal.Vt.laid_blanks (Terminal.Vt.placeFrom_laid _ _ (Terminal.Vt.glyphsOf_glyph _) 0) _

/-- **A frame line's row is one a repaint reproduces**: as wide as the terminal and laid out. -/
private theorem styledRow_rowOk (cols : Nat) (line : List (String × List (List Nat))) :
    Terminal.Vt.RowOk cols (styledRow cols line) :=
  Terminal.Vt.rowOk_of_laid (styledRow_laid cols line) (styledRow_size cols line)

/-- Glyphs of which none is a regional indicator with no marks before a regional indicator. -/
private def flagsJoined : List Cell → Bool
  | a :: b :: rest =>
    !(Terminal.Vt.Ref.regional a.base && a.marks.isEmpty && Terminal.Vt.Ref.regional b.base) &&
      flagsJoined (b :: rest)
  | _ => true

private theorem flagsJoined_cons (a : Cell) (l : List Cell) :
    flagsJoined (a :: l) =
      ((l.head?.all fun b =>
          !(Terminal.Vt.Ref.regional a.base && a.marks.isEmpty &&
              Terminal.Vt.Ref.regional b.base)) &&
        flagsJoined l) := by
  cases l <;> rfl

/-- **Pairing joins each flag**: no regional indicator with no marks is left before a regional
indicator. -/
private theorem flagsJoined_paired : ∀ l : List Cell, flagsJoined (Terminal.Vt.Ref.paired l) = true
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Terminal.Vt.Ref.paired.eq_1]
    split
    · rename_i hab
      simp only [Bool.and_eq_true] at hab
      rw [flagsJoined_cons, flagsJoined_paired rest, Bool.and_true]
      cases (Terminal.Vt.Ref.paired rest).head? with
      | none => rfl
      | some d => simp [Terminal.Vt.keptMarks_flag hab.1.1 hab.2]
    · rename_i hab
      obtain ⟨h, t, e, hbase, -⟩ := Terminal.Vt.paired_head b rest
      have ih := flagsJoined_paired (b :: rest)
      rw [flagsJoined_cons, ih, Bool.and_true, e, List.head?_cons, Option.all_some, hbase]
      cases hx :
        (Terminal.Vt.Ref.regional a.base && a.marks.isEmpty && Terminal.Vt.Ref.regional b.base)
      · rfl
      · exact absurd hx hab

/-- Whether a repaint holds a cell back for the cell two columns after it
(`Terminal.Render.heldBack`). -/
private def joinsAt (c e : Cell) : Bool :=
  c.width == 2 && Terminal.Vt.Ref.regional c.base && c.marks.isEmpty && e.width != 0 &&
    Terminal.Vt.Ref.regional e.base

private theorem heldBack_eq (row : Terminal.Vt.Row) (x : Nat) :
    Terminal.Render.heldBack row x = joinsAt (row.at x) (row.at (x + 2)) := rfl

private theorem joinsAt_default (c : Cell) : joinsAt c default = false := by
  unfold joinsAt
  rw [show Terminal.Vt.Ref.regional (default : Cell).base = false by decide, Bool.and_false]

private theorem any_false {p : Cell → Bool} (hp : ∀ e, p e = false) (o : Option Cell) :
    o.any p = false := by
  cases o with
  | none => rfl
  | some e => exact hp e

private theorem any_joinsAt (g : Cell) (o : Option Cell)
    (h :
      (Terminal.Vt.Ref.regional g.base && g.marks.isEmpty) = true →
        ∀ e, o = some e → Terminal.Vt.Ref.regional e.base = false) :
    o.any (joinsAt g) = false := by
  cases o with
  | none => rfl
  | some e =>
    show joinsAt g e = false
    unfold joinsAt
    cases hr : Terminal.Vt.Ref.regional g.base <;> cases hm : g.marks.isEmpty
    · simp
    · simp
    · simp
    · rw [h
          (by
            rw [hr, hm]; rfl)
          e rfl]
      simp

/-- Cells of which none is held back: none of two columns, a regional indicator with no marks, two
cells before a cell of columns whose base is a regional indicator. -/
private def holdsNone : List Cell → Bool
  | [] => true
  | c :: rest => !((rest.drop 1).head?.any (joinsAt c)) && holdsNone rest

private theorem holdsNone_narrow_append :
    ∀ (a b : List Cell), (∀ c ∈ a, c.width ≠ 2) → holdsNone (a ++ b) = holdsNone b
  | [], _, _ => rfl
  | c :: a, b, h => by
    have hc : (c.width == 2) = false := by simpa using h c List.mem_cons_self
    have hj : ∀ e, joinsAt c e = false := fun e => by
      unfold joinsAt
      rw [hc]
      rfl
    rw [List.cons_append, holdsNone.eq_2, any_false hj,
      holdsNone_narrow_append a b fun d hd => h d (List.mem_cons_of_mem _ hd)]
    rfl

private theorem holdsNone_replicate (k : Nat) (c : Cell) (hc : c.width ≠ 2) (b : List Cell) :
    holdsNone (List.replicate k c ++ b) = holdsNone b :=
  holdsNone_narrow_append _ b fun d hd => by
    rw [List.eq_of_mem_replicate hd]; exact hc

private theorem holdsNone_blanks (k : Nat) : holdsNone (List.replicate k ({} : Cell)) = true := by
  have h := holdsNone_replicate k ({} : Cell) (by decide) []
  rw [List.append_nil] at h
  rw [h]
  rfl

private theorem head_blanks (b : List Cell)
    (hb : ∀ e, b.head? = some e → Terminal.Vt.Ref.regional e.base = false) (k : Nat) (c : Cell)
    (hc : Terminal.Vt.Ref.regional c.base = false) :
    ∀ e, (List.replicate k c ++ b).head? = some e → Terminal.Vt.Ref.regional e.base = false := by
  intro e he
  cases k with
  | zero => exact hb e he
  | succ
    k =>
    rw [List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq] at he
    rw [← he]
    exact hc

/-- What comes first of glyphs put from a column, then cells, is no regional indicator when
neither the first glyph nor the first of the cells is one. -/
private theorem head_placeFrom (n x : Nat) (gs b : List Cell)
    (hg : ∀ g, gs.head? = some g → Terminal.Vt.Ref.regional g.base = false)
    (hb : ∀ e, b.head? = some e → Terminal.Vt.Ref.regional e.base = false) :
    ∀ e,
      (Terminal.Vt.Ref.placeFrom n x gs ++ b).head? = some e →
        Terminal.Vt.Ref.regional e.base = false := by
  cases gs with
  | nil =>
    unfold Terminal.Vt.Ref.placeFrom
    exact head_blanks b hb _ _ (by decide)
  | cons g rest =>
    unfold Terminal.Vt.Ref.placeFrom
    split
    · intro e he
      rw [List.append_assoc] at he
      split at he <;>
        · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at he
          rw [← he]
          exact hg g rfl
    · exact head_blanks b hb _ _ (show Terminal.Vt.Ref.regional ' ' = false by decide)

/-- Glyphs put from a column, none of them a regional indicator with no marks before a regional
indicator, then cells none of which is held back and the first no regional indicator, hold none
back. -/
private theorem holdsNone_placeFrom (n : Nat) (b : List Cell) (hb : holdsNone b = true)
    (hfirst : ∀ e, b.head? = some e → Terminal.Vt.Ref.regional e.base = false) :
    ∀ (gs : List Cell) (x : Nat),
      flagsJoined gs = true → holdsNone (Terminal.Vt.Ref.placeFrom n x gs ++ b) = true
  | [], x, _ => by
    unfold Terminal.Vt.Ref.placeFrom
    rw [holdsNone_replicate (n - x) ({} : Cell) (by decide) b]
    exact hb
  | g :: rest, x, hu => by
    rw [flagsJoined_cons, Bool.and_eq_true] at hu
    obtain ⟨hnext, hrest⟩ := hu
    have ih := holdsNone_placeFrom n b hb hfirst rest (x + g.width) hrest
    unfold Terminal.Vt.Ref.placeFrom
    split
    · split
      · have hs : ∀ e, joinsAt (Terminal.Vt.Ref.shadowOf g) e = false := fun _ => rfl
        rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append, holdsNone.eq_2,
          holdsNone.eq_2, ih, any_false hs, any_joinsAt g _ ?_]
        · rfl
        · intro hgm e he
          refine head_placeFrom n (x + g.width) rest b (fun r hr => ?_) hfirst e he
          rw [hr, Option.all_some, hgm] at hnext
          simpa using hnext
      · rename_i h2
        have hj : ∀ e, joinsAt g e = false := fun e => by
          unfold joinsAt
          rw [show (g.width == 2) = false by simpa using h2]
          rfl
        rw [List.append_assoc, List.singleton_append, holdsNone.eq_2, ih, any_false hj]
        rfl
    · rw [holdsNone_replicate (n - x) (Terminal.Vt.Ref.blank g.pen)
          (by
            rw [Terminal.Vt.blank_width]; decide)
          b]
      exact hb

private theorem at_list (l : List Cell) (x : Nat) :
    Terminal.Vt.Row.at l.toArray x = l.getD x default := by
  unfold Terminal.Vt.Row.at
  rw [List.getD_eq_getElem?_getD]
  by_cases h : x < l.length <;> simp [Array.getD, h]

/-- Cells none of which is held back make a row that holds none back. -/
private theorem joinless_of_holdsNone :
    ∀ l : List Cell, holdsNone l = true → Terminal.Render.Joinless l.toArray
  | [], _ => by
    intro x
    rw [heldBack_eq, at_list, at_list, List.getD_nil, List.getD_nil]
    exact joinsAt_default _
  | c :: rest, h => by
    intro x
    rw [holdsNone.eq_2, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    cases x with
    | zero =>
      rw [heldBack_eq, at_list, at_list, List.getD_cons_zero, List.getD_cons_succ]
      match rest, hc with
      | [], _ => exact joinsAt_default c
      | [_], _ => exact joinsAt_default c
      | _ :: e :: _, hc =>
        rw [List.getD_cons_succ, List.getD_cons_zero]
        simpa using hc
    | succ
      k =>
      rw [heldBack_eq, at_list, at_list, List.getD_cons_succ, show k + 1 + 2 = k + 2 + 1 from rfl,
        List.getD_cons_succ, ← at_list, ← at_list, ← heldBack_eq]
      exact joinless_of_holdsNone rest hrest k

/-- **A frame line's row holds no cell back**: pairing joins each flag, so no regional indicator of
two columns with no marks stands two columns before a regional indicator. -/
private theorem styledRow_joinless (cols : Nat) (line : List (String × List (List Nat))) :
    Terminal.Render.Joinless (styledRow cols line) := by
  simp only [styledRow]
  refine joinless_of_holdsNone _ (holdsNone_placeFrom _ _ ?_ ?_ _ 0 ?_)
  · exact holdsNone_blanks _
  · intro e he
    exact head_blanks [] (fun _ h => by simp at h) _ ({} : Cell) (by decide) e (by simpa using he)
  · exact flagsJoined_paired _

/-- A frame shows one row for each of the terminal's, at least one. -/
private theorem picture_length (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows).length =
      max 1 rows := by
  have := frameLines_length state snapshot statusOf loaded paint savedTmux remoteAge rows
  simp only [picture, List.length_map, List.length_append, List.length_replicate]
  omega

private theorem safe_printable {c : Char} (h : Printable c) : Terminal.Render.safeChar c = c := by
  simp only [Printable] at h
  exact Terminal.Render.safeChar_eq_self ⟨by omega, by omega, by omega⟩

private theorem drawn_utf8 {c : Char} (h : Drawable c) :
    Drawn (Terminal.Render.utf8 (Terminal.Render.safeChar c)) := by
  rw [safe_printable h.1, Terminal.Render.utf8_eq_utf8EncodeChar]
  exact drawn_piece (p := .text c) ⟨h.1, by simpa [Piece.chars] using h.2⟩

private theorem joinSemi_eq :
    ∀ codes : List Nat,
      Terminal.Render.joinSemi codes = ((codes.map digits).intersperse [0x3B]).flatten
  | [] => rfl
  | [n] => by simp [Terminal.Render.joinSemi, render_digits]
  | n :: m :: rest => by
    rw [Terminal.Render.joinSemi.eq_3 n (m :: rest) (by simp), joinSemi_eq (m :: rest)]
    simp [render_digits, List.intersperse_cons_cons]

private theorem drawn_sgrOf (codes : List Nat) : Drawn (Terminal.Render.sgrOf codes) := by
  have : Terminal.Render.sgrOf codes = (Piece.csi false codes 0x6D).bytes := by
    simp [Terminal.Render.sgrOf, Terminal.Render.csiB, Piece.bytes, joinSemi_eq]
  rw [this]
  exact drawn_piece_ok (by simp [Piece.Ok]) rfl

private theorem drawn_sgrColorSeq (c : Terminal.Vt.Color) (isFg : Bool) :
    Drawn (Terminal.Render.sgrColorSeq c isFg) := by
  unfold Terminal.Render.sgrColorSeq
  split
  · exact drawn_nil
  · exact drawn_sgrOf _

private theorem drawn_penSgr (p : Pen) : Drawn (Terminal.Render.penSgr p) :=
  drawn_append (drawn_append (drawn_sgrOf _) (drawn_sgrColorSeq _ _)) (drawn_sgrColorSeq _ _)

private theorem drawn_rowSlot (acc : List UInt8 × Pen) (c : Cell) (hacc : Drawn acc.1) (hc : Fit c)
    (hd : Bidiless c) : Drawn (Terminal.Render.rowSlot acc c).1 := by
  obtain ⟨s, pen⟩ := acc
  obtain ⟨hb, hm, -, hwid⟩ := hc
  obtain ⟨db, dm⟩ := hd
  have marks : Drawn (Terminal.Render.utf8s c.marks) := drawn_utf8s fun m h => ⟨(hm m h).1, dm m h⟩
  unfold Terminal.Render.rowSlot
  dsimp only
  split
  · exact hacc
  · rename_i h0
    have h0' : c.width ≠ 0 := by simpa using h0
    have body : Drawn (Terminal.Render.cellText c) := by
      show
        Drawn
          (Terminal.Render.utf8 (Terminal.Render.safeChar (Terminal.Render.baseGlyph c.base)) ++
            Terminal.Render.utf8s c.marks)
      rw [Terminal.Render.baseGlyph_of_width (hwid h0')]
      exact drawn_append (drawn_utf8 ⟨hb, db⟩) marks
    refine drawn_append ?_ body
    split
    · exact hacc
    · exact drawn_append hacc (drawn_penSgr _)

/-- A row's paint is drawn as written when its cells are `Fit` and hold no bidirectional
control (`Bidiless`). -/
theorem drawn_rowAnsi (row : Terminal.Vt.Row) (pen : Pen)
    (h : ∀ c ∈ row.toList, Fit c ∧ Bidiless c) : Drawn (Terminal.Render.rowAnsi row pen).1 := by
  have key :
    ∀ (cells : List Cell) (acc : List UInt8 × Pen),
      Drawn acc.1 →
        (∀ c ∈ cells, Fit c ∧ Bidiless c) → Drawn (cells.foldl Terminal.Render.rowSlot acc).1 := by
    intro cells
    induction cells with
    | nil =>
      intro acc hacc _; exact hacc
    | cons c rest ih =>
      intro acc hacc hcells
      have hc := hcells c (by simp)
      exact ih _ (drawn_rowSlot acc c hacc hc.1 hc.2) fun d hd => hcells d (by simp [hd])
  simp only [Terminal.Render.rowAnsi, ← Array.foldl_toList]
  exact key row.toList _ drawn_nil h

private theorem threadRows_mem :
    ∀ (rows : List Terminal.Vt.Row) (pen : Pen),
      ∀ x ∈ threadRows rows pen, ∃ row ∈ rows, ∃ q, x = (Terminal.Render.rowAnsi row q).1
  | [], _, x, hx => by simp [threadRows] at hx
  | row :: rest, pen, x, hx => by
    simp only [threadRows, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨row, by simp, pen, rfl⟩
    · obtain ⟨r, hr, q, rfl⟩ := threadRows_mem rest _ x hx
      exact ⟨r, by simp [hr], q, rfl⟩

private theorem picture_fit (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ row ∈ picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      ∀ c ∈ row.toList, Fit c := by
  intro row hrow
  simp only [picture, List.mem_map] at hrow
  obtain ⟨line, -, rfl⟩ := hrow
  exact styledRow_fit cols line

/-- Each cell of a frame is `Fit` and holds no bidirectional control. -/
private theorem picture_drawn (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ row ∈ picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      ∀ c ∈ row.toList, Fit c ∧ Bidiless c := by
  intro row hrow c hc
  refine
    ⟨picture_fit state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow c hc,
      ?_⟩
  simp only [picture, List.mem_map] at hrow
  obtain ⟨line, -, rfl⟩ := hrow
  obtain ⟨hb, hm, -⟩ := styledRow_made cols line c hc
  exact ⟨hb.2, fun m h => (hm m h).2⟩

/-- **Each cell of a frame is in a plain pen**: a style's, or a blank's. -/
private theorem picture_plain (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ row ∈ picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      ∀ c ∈ row.toList, Plain c.pen := by
  intro row hrow
  simp only [picture, List.mem_map] at hrow
  obtain ⟨line, -, rfl⟩ := hrow
  exact fun c hc => (styledRow_made cols line c hc).2.2

/-- The selector's frame is drawn as written, whatever it shows. -/
theorem frame_drawn (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    Drawn (frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows) := by
  unfold frame
  rw [csiPlain_bytes, csiNum_bytes]
  refine
    drawn_append
      (drawn_append (drawn_piece_ok (by simp [Piece.Ok]) rfl)
        (drawn_piece_ok (by simp [Piece.Ok]) rfl))
      (drawn_intersperse drawn_crlf fun bytes hbytes => ?_)
  obtain ⟨row, hrow, q, rfl⟩ := threadRows_mem _ _ bytes hbytes
  exact
    drawn_rowAnsi row q
      (picture_drawn state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow)

/-- The selector's frame is clean, whatever it shows. -/
theorem frame_clean (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    Clean (frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows) :=
  (frame_drawn state snapshot statusOf loaded paint savedTmux remoteAge cols rows).clean

/-- Each row of the selector's frame, painted on its own, is drawn as written. -/
theorem frameRows_drawn (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ row ∈ frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      Drawn row := by
  intro bytes hbytes
  simp only [frameRows, List.mem_map] at hbytes
  obtain ⟨row, hrow, rfl⟩ := hbytes
  rw [csiNum_bytes]
  exact
    drawn_append (drawn_piece_ok (by simp [Piece.Ok]) rfl)
      (drawn_rowAnsi row {}
        (picture_drawn state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow))

/-- Each row of the selector's frame, painted on its own, is clean. -/
theorem frameRows_clean (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ row ∈ frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      Clean row :=
  fun row hrow =>
  (frameRows_drawn state snapshot statusOf loaded paint savedTmux remoteAge cols rows row
      hrow).clean

/-- `CSI row ; col H`, as the renderer writes it, is the spec's piece. -/
theorem csiNum2_bytes (a b : Nat) (final : UInt8) :
    Terminal.Render.csiNum2 a b final = (Piece.csi false [a, b] final).bytes := by
  simp [Terminal.Render.csiNum2, Terminal.Render.csiB, Piece.bytes, render_digits]

/-- An update between frames whose rows are clean is clean: cursor moves and those rows. -/
theorem update_clean (before after : List (List UInt8)) (h : ∀ row ∈ after, Clean row) :
    Clean (update before after) := by
  suffices
    ∀ (after : List (List UInt8)) (y : Nat) (before : List (List UInt8)),
      (∀ row ∈ after, Clean row) → Clean (updateFrom y before after)
    from this after 0 before h
  intro after
  induction after with
  | nil =>
    intro y before _; exact clean_nil
  | cons row rest ih =>
    intro y before hrows
    simp only [updateFrom]
    refine clean_append ?_ (ih _ _ fun r hr => hrows r (by simp [hr]))
    split
    · exact clean_nil
    · rw [csiNum2_bytes]
      exact clean_append (clean_piece (by simp [Piece.Ok])) (hrows row (by simp))

/-- An update between frames whose rows are drawn as written is drawn as written: cursor moves and
those rows. -/
theorem update_drawn (before after : List (List UInt8)) (h : ∀ row ∈ after, Drawn row) :
    Drawn (update before after) := by
  suffices
    ∀ (after : List (List UInt8)) (y : Nat) (before : List (List UInt8)),
      (∀ row ∈ after, Drawn row) → Drawn (updateFrom y before after)
    from this after 0 before h
  intro after
  induction after with
  | nil =>
    intro y before _; exact drawn_nil
  | cons row rest ih =>
    intro y before hrows
    simp only [updateFrom]
    refine drawn_append ?_ (ih _ _ fun r hr => hrows r (by simp [hr]))
    split
    · exact drawn_nil
    · rw [csiNum2_bytes]
      exact drawn_append (drawn_piece_ok (by simp [Piece.Ok]) rfl) (hrows row (by simp))

/-- What the selector writes when it takes the terminal is clean: mouse and focus reports off, the
keypad's numeric mode, the keyboard quiet, the alternate screen, kitty's keyboard flags popped
there, the left and right margins off, the end of a hyperlink, the whole screen as the scroll
region, ASCII in G0 and G1 with G0 shifted in, the cursor hidden and bracketed paste on. -/
theorem enterAnsi_clean : Clean enterAnsi :=
  ⟨[.csi true [9] 0x6C, .csi true [1000] 0x6C, .csi true [1001] 0x6C, .csi true [1002] 0x6C,
      .csi true [1003] 0x6C, .csi true [1005] 0x6C, .csi true [1006] 0x6C, .csi true [1015] 0x6C,
      .csi true [1016] 0x6C, .csi true [1004] 0x6C, .esc 0x3E, .marked 0x3E [4] 0x6D,
      .marked 0x3C [99] 0x75, .csi true [1049] 0x68, .marked 0x3C [99] 0x75, .csi true [69] 0x6C,
      .unlink, .csi false [] 0x72, .ascii false, .ascii true, .shiftIn, .csi true [25] 0x6C,
      .csi true [2004] 0x68],
    by simp [Piece.Ok], by decide +kernel⟩

/-- What the selector writes when it gives the terminal back is clean. -/
theorem exitAnsi_clean : Clean exitAnsi := by
  unfold exitAnsi
  exact
    clean_append
      (clean_append (clean_append (clean_sgr _) (clean_modeSet _ _ (by decide)))
        (clean_modeSet _ _ (by decide)))
      (clean_modeSet _ _ (by decide))

/-- **What the selector writes when it takes the terminal is the standard sequences that say so**
(`takeover`): input quiet, the alternate screen, the cursor saved, kitty's keyboard flags popped
there, the left and right margins off, the end of a hyperlink, the whole screen as the scroll
region, ASCII in G0 and G1 with G0 shifted in, the cursor hidden and bracketed paste on. -/
theorem enterAnsi_takeover : enterAnsi = takeover.flatMap Terminal.Render.Write.bytes := by
  decide +kernel

/-- **What the selector writes when it gives the terminal back is the standard sequences that say
so** (`handback`): every attribute off, bracketed paste off, the cursor shown and the main
screen. -/
theorem exitAnsi_handback : exitAnsi = handback.flatMap Terminal.Render.Write.bytes := by
  decide +kernel

end Linger.Selector.Picker
