module

public import Linger.Selector.CoreCode.Picker
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreCode.Status
public import Terminal.CoreCode.Vt
import all Linger.Selector.CoreCode.Picker
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Frame
-- The repaint's rungs are module-private, hence `import all`.
import all Linger.Selector.Proofs.Repaint
import all Linger.Display.CoreCode.Listing
import all Linger.Display.CoreCode.View
import all Linger.Display.CoreCode.Status
import Linger.Display.Proofs.Listing
import Terminal.Proofs.Vt

public section

/-! # Each frame shows what the chooser's state says

A frame's lines (`frameLines`) hold, piece by piece, the text of the lines of the spec's `lines`:
the header's parts are `headerParts` over linger's statuses, a row's characters are its text in
the listing's (`Display.Listings.rowText`), whatever the query emphasis and the colors, and the
window's summary counts as `Display.Listings.hidden` does. Each line's row, its pens aside, is the
spec's `lineRow` of that text, and a frame written over a ready terminal leaves each row showing
its line's row, as the repaint proofs show (`Linger.Selector.Proofs.Repaint`). -/

namespace Linger.Selector.Picker

/-- The text of a frame line: its pieces' characters, in order. -/
private def text (line : List (String × List (List Nat))) : List Char :=
  line.flatMap fun run => run.1.toList

/-- A cell with its pen forgotten. -/
private def unpen (c : Terminal.Vt.Cell) : Terminal.Vt.Cell := { c with pen := {} }

private theorem shownChar_frameChar (c : Char) : frameChar c = shownChar c := by
  unfold frameChar shownChar
  by_cases h : Linger.Display.Printable c
  · simp [h, (printable_iff_Printable c).mpr h]
  · have : Input.printable c = false := by
      cases taken : Input.printable c
      · rfl
      · exact absurd ((printable_iff_Printable c).mp taken) h
    simp [h, this]

/-- A frame line's styled cells, their pens forgotten, are the cells of its characters. -/
private theorem styledCells_unpen (width : Nat) (pairs : List (Char × Terminal.Vt.Pen)) :
    ∀ (used : Nat) (cells : List Terminal.Vt.Cell),
      (styledCells width used cells pairs).map unpen =
        lineCells Terminal.Vt.charWidth width used (cells.map unpen) (pairs.map Prod.fst) := by
  induction pairs with
  | nil =>
    intro used cells; rfl
  | cons p rest ih =>
    intro used cells
    obtain ⟨raw, pen⟩ := p
    simp only [styledCells, lineCells, List.map_cons, shownChar_frameChar]
    split
    · cases cells with
      | nil =>
        simp only [List.map_nil]
        exact ih used []
      | cons last before =>
        simp only [List.map_cons]
        split
        · rename_i fits
          have fits' : ((unpen last).width == 1 && (unpen last).marks.length < 8) = true := fits
          simp only [fits', ↓reduceIte]
          rw [ih]
          rfl
        · rename_i fits
          have fits' : ¬((unpen last).width == 1 && (unpen last).marks.length < 8) = true := fits
          simp only [fits', Bool.false_eq_true, ↓reduceIte]
          exact ih used (last :: before)
    · split
      · rfl
      · split
        · rw [ih]; rfl
        · rw [ih]; rfl

/-- A frame line's row, its pens forgotten, is the row of its text. -/
private theorem styledRow_unpen (cols : Nat) (line : List (String × List (List Nat))) :
    (styledRow cols line).map unpen = lineRow Terminal.Vt.charWidth cols (text line) := by
  have pairs :
    text line =
      (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2)).map
        Prod.fst := by
    simp [text, List.map_flatMap, List.map_map, Function.comp_def]
  have cells :=
    styledCells_unpen (cols - 1)
      (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2)) 0 []
  simp only [List.map_nil] at cells
  unfold styledRow lineRow
  rw [pairs, ← cells]
  simp only [List.map_toArray, List.map_append, List.map_reverse, List.map_replicate,
    List.length_reverse, List.length_map]
  rfl

private theorem emphasize_chars (l : List HighlightedChar) :
    (emphasizeCells l).map (·.char) = l.map (·.char) := by
  induction l with
  | nil => rfl
  | cons c rest ih => simp only [emphasizeCells, List.map_cons, ih]

private theorem highlighted_chars (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (item : Item) :
    (highlightedPresentation snapshot layout query item).map (·.char) =
      itemText Linger.Display.listing Snapshot.row snapshot layout item := by
  have piece :
    ∀ (marks : Array Bool) (p : Linger.Display.Listing.RowPiece),
      (markPiece marks p).map (·.char) = p.text := by
    intro marks p
    simp only [markPiece, List.map_map]
    exact (List.map_congr_left (fun x _ => rfl)).trans (List.zipIdx_map_fst 0 p.text)
  unfold highlightedPresentation
  rw [List.map_flatMap]
  simp only [piece]
  cases item with
  | existing target => rfl
  | create target => simp [presentation, itemText]

private theorem text_nil : text [] = [] := rfl

private theorem text_cons (a : String) (style : List (List Nat))
    (rest : List (String × List (List Nat))) :
    text ((a, style) :: rest) = a.toList ++ text rest := by simp [text]

private theorem text_chars (chars : List HighlightedChar)
    (style : HighlightedChar → List (List Nat)) :
    text (chars.map fun char => (String.singleton char.char, style char)) = chars.map (·.char) := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, text_cons, String.toList_singleton, ih, List.singleton_append]

private theorem laidOut_eq (snapshot : Snapshot) :
    snapshot.laidOut =
      Linger.Display.Listing.Layout.of Terminal.Vt.charWidth Linger.Display.listing.cells
        (snapshot.candidates.map (Snapshot.row snapshot)) true := by
  unfold Snapshot.laidOut
  rw [Linger.Display.Listing.layoutOf_eq]
  rfl

private theorem append_congr {α : Type} {a b c d : List α} (h₁ : a = c) (h₂ : b = d) :
    a ++ b = c ++ d := h₁ ▸ h₂ ▸ rfl

/-- **A frame's lines hold the spec's text**: the characters of each line of `frameLines`, whatever
its styles, are that line of `lines`, over linger's statuses and listings. -/
private theorem frameLines_text (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded withColor savedTmux : Bool)
    (remoteAge : Option Nat) (rows : Nat) :
    (frameLines state snapshot statusOf loaded withColor savedTmux remoteAge rows).map text =
      lines Linger.Display.status Linger.Display.listing Snapshot.row Terminal.Vt.charWidth state
        snapshot statusOf loaded savedTmux remoteAge rows := by
  have count : matchCount state = (matching state).length := rfl
  have header :
    ∀ (labels : List String) (statuses : List Linger.Display.Status.Status),
      Linger.Display.View.headerParts labels statuses =
        headerParts Linger.Display.status labels statuses :=
    fun _ _ => rfl
  have hidden : Linger.Display.listing.hidden = Linger.Display.View.hidden := rfl
  unfold frameLines lines
  simp only [items_rows, selected_rows, count, List.map_take, List.map_append,
    apply_ite (List.map text), List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    text_nil, text_chars, emphasize_chars, highlighted_chars, header, laidOut_eq, List.length_map,
    apply_ite text, text_cons, List.append_nil, apply_ite List.length, List.length_append,
    List.length_cons, List.length_nil, List.append_assoc, hidden]
  refine congrArg (List.take _) ?_
  refine append_congr rfl (append_congr rfl (append_congr rfl rfl))

/-- Row `y` of a frame's picture is the row of its line `y`, or a blank line's past the last. -/
private theorem picture_getElem (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded withColor savedTmux : Bool)
    (remoteAge : Option Nat) (cols rows y : Nat)
    (hy :
      y < (picture state snapshot statusOf loaded withColor savedTmux remoteAge cols rows).length) :
    (picture state snapshot statusOf loaded withColor savedTmux remoteAge cols rows)[y] =
      styledRow cols
        ((frameLines state snapshot statusOf loaded withColor savedTmux remoteAge rows).getD y
          []) := by
  simp only [picture, List.getElem_map]
  congr 1
  rw [List.getElem_append]
  split
  · exact List.getElem_eq_getD []
  · rw [List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none]

/-- **Each frame shows what the chooser's state says.** At every state, written over a live
receiver at a control-sequence boundary, without insert or origin mode, with autowrap, a whole
scroll region and ASCII character sets, linger's frame leaves each row of the terminal showing,
its pens aside, the row of that line of the spec's `lines` (`lineRow`), over linger's statuses
and listings, or a blank row past the last line. -/
theorem shows_holds :
    Shows Linger.Selector.impl
      (fun v : Terminal.Vt.Vt =>
        Terminal.Vt.Live Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
            Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Terminal.Vt.stick v).top = 0 ∧
          (Terminal.Vt.stick v).bot = v.rowCount - 1 ∧
          (Terminal.Vt.stick v).g0 = false ∧ (Terminal.Vt.stick v).g1 = false)
      Terminal.Vt.Vt.feed Terminal.Vt.Vt.getRow Terminal.Vt.Vt.colCount Terminal.Vt.Vt.rowCount
      Linger.Display.status Linger.Display.listing Terminal.Vt.charWidth := by
  intro s snapshot statusOf loaded withColor savedTmux remoteAge v
    ⟨hv, between, replacing, wraps, absolute, top, bottom, ascii0, ascii1⟩ y hy
  have good := Terminal.Vt.good_of_liveReachable hv
  have hc : Canon v.cols v.rows v := canon_of_live hv between replacing wraps absolute ascii0 ascii1
  have htop : v.top = 0 := top
  have hbot : v.bot = v.rows - 1 := bottom
  have hR : 1 ≤ v.rows := good.rowsPos
  have hlen :
    (picture s snapshot statusOf loaded withColor savedTmux remoteAge v.colCount
          v.rowCount).length =
      v.rows := by
    rw [picture_length]
    show max 1 v.rows = v.rows
    omega
  have hok :=
    picture_rowOk s snapshot statusOf loaded withColor savedTmux remoteAge v.colCount v.rowCount
  obtain ⟨-, hshow⟩ := paint_full good hc htop hbot _ hlen hok
  have hy' : y < v.rows := hy
  show
    ((v.feed
                (frame s snapshot statusOf loaded withColor savedTmux remoteAge v.colCount
                  v.rowCount)).getRow
            y).map
        unpen =
      _
  rw [frame_eq, hshow y hy', picture_getElem, styledRow_unpen]
  show
    _ =
      lineRow Terminal.Vt.charWidth v.colCount
        ((lines Linger.Display.status Linger.Display.listing Snapshot.row Terminal.Vt.charWidth s
              snapshot statusOf loaded savedTmux remoteAge v.rowCount).getD
          y [])
  rw [← frameLines_text s snapshot statusOf loaded withColor savedTmux remoteAge v.rowCount,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (frameLines s snapshot statusOf loaded withColor savedTmux remoteAge v.rowCount)[y]? <;> rfl

end Linger.Selector.Picker
