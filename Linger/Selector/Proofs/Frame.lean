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

public section

/-! # The selector's frame is clean

What the selector writes is made of the pieces `Display.Clean` lists: its frame (an SGR reset,
the cursor home, then rows of printable characters in SGR pens joined by CR LF), each row's own
paint, an update (cursor moves and rows' paints) and the sequences that take and give back the
terminal. A row is the cells `styledCells` builds from a frame line, each `Fit`: a printable base
and marks, its width the base's, and marks only on a narrow cell, so a row's paint never parks
the cursor between a wide glyph and its shadow. The cells also come in whole pairs (`Paired`), a
wide glyph followed by its shadow, which the repaint proofs read (`Linger.Selector.Proofs.Repaint`).
-/

namespace Linger.Selector.Picker

open Linger.Display
open Terminal.Vt (Cell Pen charWidth)

/-- A cell as the picker builds it: a printable base whose width is the cell's unless the cell
is a shadow, at most eight printable marks of width zero, and marks only on a narrow cell. -/
def Fit (c : Cell) : Prop :=
  Printable c.base ∧
    (∀ m ∈ c.marks, Printable m ∧ charWidth m = 0) ∧
    c.marks.length ≤ 8 ∧ (c.width ≠ 0 → charWidth c.base = c.width) ∧ (c.width ≠ 1 → c.marks = [])

/-- A colour as the picker sets one: the default, or one of the eight (SGR 30 to 37 and 40 to
47). -/
def PlainColor (c : Terminal.Vt.Color) : Prop :=
  c = .default ∨ ∃ i : UInt8, c = .idx i ∧ i.toNat < 8

/-- A pen as the picker builds one (`penOf`): neither blinking nor struck through, and each of its
colours the default or one of the eight, so that the model states each of its attributes. -/
def Plain (p : Pen) : Prop := p.blink = false ∧ p.strike = false ∧ PlainColor p.fg ∧ PlainColor p.bg

/-- Cells in whole pairs: each narrow, or wide and followed by its shadow, a blank in its pen. -/
inductive Paired : List Cell → Prop where
  /-- No cells. -/
  | nil : Paired []
  /-- A narrow cell, then paired cells. -/
  | narrow {c : Cell} {l : List Cell} (h : c.width = 1) (rest : Paired l) : Paired (c :: l)
  /-- A wide cell and its shadow, then paired cells. -/
  |
  wide {c : Cell} {l : List Cell} (h : c.width = 2) (rest : Paired l) :
    Paired (c :: { base := ' ', marks := [], width := 0, pen := c.pen } :: l)

/-- Cells in whole pairs, last first, as `styledCells` holds them. -/
private inductive RPaired : List Cell → Prop where
  | nil : RPaired []
  | narrow {c : Cell} {l : List Cell} (h : c.width = 1) (rest : RPaired l) : RPaired (c :: l)
  |
  wide {c : Cell} {l : List Cell} (h : c.width = 2) (rest : RPaired l) :
    RPaired ({ base := ' ', marks := [], width := 0, pen := c.pen } :: c :: l)

private theorem rPaired_reverse {r : List Cell} (h : RPaired r) :
    ∀ {l : List Cell}, Paired l → Paired (r.reverse ++ l) := by
  induction h with
  | nil =>
    intro l hl; simpa using hl
  | narrow hw _ ih =>
    intro l hl
    simpa using ih (Paired.narrow hw hl)
  | wide hw _ ih =>
    intro l hl
    simpa using ih (Paired.wide hw hl)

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

private theorem charWidth_cases (c : Char) :
    charWidth c = 0 ∨ charWidth c = 1 ∨ charWidth c = 2 := by
  unfold charWidth Terminal.Vt.Ref.width
  split
  · exact .inr (.inl rfl)
  · split
    · exact .inl rfl
    · split
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)

private theorem fit_blank : Fit ({} : Cell) :=
  ⟨by
    simp only [Printable]; decide, by simp, by simp, fun _ => by decide, fun h => absurd rfl h⟩

/-- What `styledCells` keeps: cells last first, in whole pairs, each `Fit`, as many as the
columns used, which stay within the width. -/
private structure Built (width used : Nat) (cells : List Cell) : Prop where
  paired : RPaired cells
  fit : ∀ c ∈ cells, Fit c
  length : cells.length = used
  within : used ≤ width

private theorem styledCells_built (width : Nat) :
    ∀ (input : List (Char × Pen)) (used : Nat) (cells : List Cell),
      Built width used cells → ∃ n, Built width n (styledCells width used cells input) := by
  intro input
  induction input with
  | nil =>
    intro used cells h; exact ⟨used, by simpa [styledCells] using h⟩
  | cons head rest ih =>
    obtain ⟨raw, pen⟩ := head
    intro used cells h
    unfold styledCells
    have hp := frameChar_printable raw
    by_cases h0 : charWidth (frameChar raw) = 0
    · rw [ite_eq_left (by simpa using h0)]
      split
      · rename_i last before
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          apply ih used
          obtain ⟨paired, fit, length, within⟩ := h
          refine ⟨?_, ?_, by simpa using length, within⟩
          · cases paired with
            | narrow hw rest => exact RPaired.narrow hw rest
            | wide hw rest => simp at hcond
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · obtain ⟨b, m, l, w, n⟩ := fit last (by simp)
              refine
                ⟨b, fun x hx => ?_, by
                  simp; omega, w, fun hne => absurd hcond.1 hne⟩
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact m x hx
              · exact ⟨hp, h0⟩
            · exact fit c (by simp [hc])
        · exact ih used _ h
      · exact ih used _ h
    · rw [ite_eq_right (by simpa using h0)]
      split
      · exact ⟨used, h⟩
      · rename_i hfit
        simp only [gt_iff_lt, Nat.not_lt] at hfit
        split
        · rename_i h2
          have h2 : charWidth (frameChar raw) = 2 := by simpa using h2
          apply ih (used + 2)
          obtain ⟨paired, fit, length, within⟩ := h
          refine
            ⟨RPaired.wide (c := { base := frameChar raw, width := 2, pen }) rfl paired, ?_, by
              simp [length], by omega⟩
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · exact
              ⟨by
                simp only [Printable]; decide, by simp, by simp, fun h => absurd rfl h, fun _ =>
                rfl⟩
          · exact ⟨hp, by simp, by simp, fun _ => h2, fun _ => rfl⟩
          · exact fit c hc
        · rename_i h2
          have h1 : charWidth (frameChar raw) = 1 := by
            rcases charWidth_cases (frameChar raw) with h | h | h
            · exact absurd h h0
            · exact h
            · simp [h] at h2
          apply ih (used + 1)
          obtain ⟨paired, fit, length, within⟩ := h
          refine
            ⟨RPaired.narrow (c := { base := frameChar raw, pen }) rfl paired, ?_, by simp [length],
              by omega⟩
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact ⟨hp, by simp, by simp, fun _ => h1, fun h => absurd rfl h⟩
          · exact fit c hc

/-- A frame line's row: as wide as the terminal, its cells in whole pairs, each `Fit`. -/
private theorem styledRow_ok (cols : Nat) (line : List (String × List (List Nat))) :
    (styledRow cols line).size = cols ∧
      Paired (styledRow cols line).toList ∧ ∀ c ∈ (styledRow cols line).toList, Fit c := by
  obtain ⟨n, ⟨paired, fit, length, within⟩⟩ :=
    styledCells_built (cols - 1)
      (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2)) 0 []
      ⟨RPaired.nil, by simp, rfl, Nat.zero_le _⟩
  have blanks : ∀ k, Paired (List.replicate k ({} : Cell)) := by
    intro k
    induction k with
    | zero => exact Paired.nil
    | succ k ih => exact Paired.narrow rfl ih
  simp only [styledRow, List.size_toArray, List.length_append, List.length_reverse,
    List.length_replicate, List.toList_toArray]
  refine ⟨by omega, rPaired_reverse paired (blanks _), fun c hc => ?_⟩
  simp only [List.mem_append, List.mem_reverse, List.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · exact fit c hc
  · exact fit_blank

/-- A cell as a terminal draws it as written: its base and its marks hold no bidirectional
control. -/
def Bidiless (c : Cell) : Prop :=
  Linger.Target.Name.bidiControl c.base = false ∧
    ∀ m ∈ c.marks, Linger.Target.Name.bidiControl m = false

private theorem styledCells_bidiless (width : Nat) :
    ∀ (input : List (Char × Pen)) (used : Nat) (cells : List Cell),
      (∀ c ∈ cells, Bidiless c) → ∀ c ∈ styledCells width used cells input, Bidiless c := by
  intro input
  induction input with
  | nil =>
    intro used cells h
    simpa [styledCells] using h
  | cons head rest ih =>
    obtain ⟨raw, pen⟩ := head
    intro used cells h
    unfold styledCells
    split
    · split
      · rename_i last before
        split
        · apply ih
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · obtain ⟨hb, hm⟩ := h last (by simp)
            refine ⟨hb, fun m hm' => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hm'
            rcases hm' with hm' | rfl
            · exact hm m hm'
            · exact frameChar_bidi raw
          · exact h c (by simp [hc])
        · exact ih used _ h
      · exact ih used _ h
    · split
      · exact h
      · split
        · apply ih
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · exact ⟨(by decide : Linger.Target.Name.bidiControl ' ' = false), by simp⟩
          · exact ⟨frameChar_bidi raw, by simp⟩
          · exact h c hc
        · apply ih
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact ⟨frameChar_bidi raw, by simp⟩
          · exact h c hc

/-- A frame line's row holds no bidirectional control: each character shows as `frameChar` shows
it, and the blanks are blanks. -/
private theorem styledRow_bidiless (cols : Nat) (line : List (String × List (List Nat))) :
    ∀ c ∈ (styledRow cols line).toList, Bidiless c := by
  intro c hc
  simp only [styledRow, List.toList_toArray, List.mem_append, List.mem_reverse,
    List.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · exact styledCells_bidiless (cols - 1) _ 0 [] (by simp) c hc
  · exact ⟨by decide, by simp⟩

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

/-- The cells `styledCells` adds are in the pens of the characters it reads, and keeps the pens of
the cells it is given. -/
private theorem styledCells_plain (width : Nat) :
    ∀ (input : List (Char × Pen)) (used : Nat) (cells : List Cell),
      (∀ x ∈ input, Plain x.2) →
        (∀ c ∈ cells, Plain c.pen) → ∀ c ∈ styledCells width used cells input, Plain c.pen := by
  intro input
  induction input with
  | nil =>
    intro used cells _ hc; simpa [styledCells] using hc
  | cons head rest ih =>
    obtain ⟨raw, pen⟩ := head
    intro used cells hin hc
    have hp : Plain pen := hin (raw, pen) List.mem_cons_self
    have hin' := fun x (hx : x ∈ rest) => hin x (List.mem_cons_of_mem _ hx)
    unfold styledCells
    split
    · split
      · rename_i last before
        split
        · refine ih used _ hin' fun c hcm => ?_
          simp only [List.mem_cons] at hcm
          rcases hcm with rfl | hcm
          · exact hc last List.mem_cons_self
          · exact hc c (List.mem_cons_of_mem _ hcm)
        · exact ih used _ hin' hc
      · exact ih used _ hin' hc
    · split
      · exact hc
      · split
        · refine ih (used + 2) _ hin' fun c hcm => ?_
          simp only [List.mem_cons] at hcm
          rcases hcm with rfl | rfl | hcm
          · exact hp
          · exact hp
          · exact hc c hcm
        · refine ih (used + 1) _ hin' fun c hcm => ?_
          simp only [List.mem_cons] at hcm
          rcases hcm with rfl | hcm
          · exact hp
          · exact hc c hcm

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

private theorem fit_printable {c : Cell} (h : Fit c) : Printable c.base := h.1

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
  obtain ⟨hb, hm, -, hwid, -⟩ := hc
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
      rw [Terminal.Render.baseGlyph_of_width
          (by
            rw [hwid h0']; exact h0')]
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
  exact (styledRow_ok cols line).2.2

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
  exact styledRow_bidiless cols line c hc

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
  intro c hc
  simp only [styledRow, List.toList_toArray, List.mem_append, List.mem_reverse,
    List.mem_replicate] at hc
  rcases hc with hc | ⟨_, rfl⟩
  · refine styledCells_plain (cols - 1) _ 0 [] (fun x hx => ?_) (by simp) c hc
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨run, -, ch, -, rfl⟩ := hx
    exact plain_penOf _
  · exact plain_empty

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

/-- What the selector writes when it takes the terminal is clean. -/
theorem enterAnsi_clean : Clean enterAnsi := by
  unfold enterAnsi
  have link : Clean Terminal.Render.Write.unlink.bytes := clean_piece (p := .unlink) trivial
  have region : Clean (Terminal.Render.csiPlain 0x72) := by
    rw [csiPlain_bytes]
    exact clean_piece (by simp [Piece.Ok])
  have g0 : Clean (Terminal.Render.escCharset 0x28 0x42) := by
    rw [show Terminal.Render.escCharset 0x28 0x42 = (Piece.ascii false).bytes by decide +kernel]
    exact clean_piece (by simp [Piece.Ok])
  have g1 : Clean (Terminal.Render.escCharset 0x29 0x42) := by
    rw [show Terminal.Render.escCharset 0x29 0x42 = (Piece.ascii true).bytes by decide +kernel]
    exact clean_piece (by simp [Piece.Ok])
  have si : Clean [0x0F] := clean_piece (p := .shiftIn) (by simp [Piece.Ok])
  have alt := clean_modeSet 1049 true (by decide)
  have margins := clean_modeSet 69 false (by decide)
  exact
    clean_append
      (clean_append
        (clean_append
          (clean_append
            (clean_append (clean_append (clean_append (clean_append alt margins) link) region) g0)
            g1)
          si)
        (clean_modeSet _ _ (by decide)))
      (clean_modeSet _ _ (by decide))

/-- What the selector writes when it gives the terminal back is clean. -/
theorem exitAnsi_clean : Clean exitAnsi := by
  unfold exitAnsi
  exact
    clean_append
      (clean_append (clean_append (clean_sgr _) (clean_modeSet _ _ (by decide)))
        (clean_modeSet _ _ (by decide)))
      (clean_modeSet _ _ (by decide))

/-- **What the selector writes when it takes the terminal is the standard sequences that say so**
(`takeover`): the alternate screen, the cursor saved, the left and right margins off, the end of a
hyperlink, the whole screen as the scroll region, ASCII in G0 and G1 with G0 shifted in, the cursor
hidden and bracketed paste on. -/
theorem enterAnsi_takeover : enterAnsi = takeover.flatMap Terminal.Render.Write.bytes := by
  decide +kernel

/-- **What the selector writes when it gives the terminal back is the standard sequences that say
so** (`handback`): every attribute off, bracketed paste off, the cursor shown and the main
screen. -/
theorem exitAnsi_handback : exitAnsi = handback.flatMap Terminal.Render.Write.bytes := by
  decide +kernel

end Linger.Selector.Picker
