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

A frame's lines (`frameLines`) hold, piece by piece, the characters and styles of the lines of the
spec's `lines`: the header's parts are `headerParts` over linger's statuses, a row's characters
are its text in the listing's (`Display.Listings.rowText`), its first ones in its badges' styles
when the frame colors, the row under the cursor in reverse video, the chrome faint, and the
window's summary counts as `Display.Listings.hidden` does, whatever the query's emphasis, which
only underlines. Each line's row, its underline aside, is the spec's `lineRow` of those styled
characters, and a frame written over a ready terminal leaves each row showing its line's row, as
the repaint proofs show (`Linger.Selector.Proofs.Repaint`). -/

namespace Linger.Selector.Picker

/-- A frame line as the spec's styled characters: each of its pieces' characters, in order, with
its piece's SGR parameters but the underline's (4), which marks the query's matches. -/
private def styled (line : List (String × List (List Nat))) : List (Char × List Nat) :=
  line.flatMap fun run => run.1.toList.map fun c => (c, run.2.flatten.filter (· != 4))

/-- A pen with its underline forgotten. -/
private def unline (p : Terminal.Vt.Pen) : Terminal.Vt.Pen := { p with underline := false }

/-- A cell with its underline forgotten. -/
private def ununderlined (c : Terminal.Vt.Cell) : Terminal.Vt.Cell := { c with pen := unline c.pen }

private theorem shownChar_frameChar (c : Char) : frameChar c = shownChar c := by
  unfold frameChar shownChar
  by_cases h : Linger.Display.Printable c
  · simp [h, (printable_iff_Printable c).mpr h]
  · have : Input.printable c = false := by
      cases taken : Input.printable c
      · rfl
      · exact absurd ((printable_iff_Printable c).mp taken) h
    simp [h, this]

/-- Only the underline's parameter selects the underline. -/
private theorem attributeOf_underline {n : Nat}
    (h : attributeOf n = some Terminal.Vt.Ref.Sgr.underline) : n = 4 := by
  unfold attributeOf at h
  have found := List.find?_some h
  have same : Terminal.Vt.Ref.Sgr.underline.params = [n] := beq_iff_eq.mp found
  exact (List.cons.inj same).1.symm

/-- The underline, forgotten, is as though it was never selected. -/
private theorem unline_underline (p : Terminal.Vt.Pen) :
    unline (Terminal.Vt.Ref.Sgr.apply p .underline) = unline p := rfl

/-- Forgetting the underline commutes with every other attribute. -/
private theorem unline_apply (p : Terminal.Vt.Pen) (a : Terminal.Vt.Ref.Sgr)
    (ha : a ≠ Terminal.Vt.Ref.Sgr.underline) :
    unline (Terminal.Vt.Ref.Sgr.apply p a) = Terminal.Vt.Ref.Sgr.apply (unline p) a := by
  cases a <;>
    first
    | rfl
    | exact absurd rfl ha

/-- The pen a style puts in effect, its underline forgotten, is the one it puts in effect without
the underline's parameter. -/
private theorem penOf_unline (xs : List Nat) : unline (penOf xs) = penOf (xs.filter (· != 4)) := by
  suffices h :
    ∀ (xs : List Nat) (p : Terminal.Vt.Pen),
      unline ((xs.filterMap attributeOf).foldl Terminal.Vt.Ref.Sgr.apply p) =
        ((xs.filter (· != 4)).filterMap attributeOf).foldl Terminal.Vt.Ref.Sgr.apply (unline p)
    by exact h xs {}
  intro xs
  induction xs with
  | nil =>
    intro p; rfl
  | cons x rest ih =>
    intro p
    by_cases hx : x = 4
    · subst hx
      have four : attributeOf 4 = some Terminal.Vt.Ref.Sgr.underline := rfl
      simp only [List.filterMap_cons, four, List.foldl_cons, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [ih, unline_underline]
    · have keep : (x != 4) = true := by simpa using hx
      simp only [List.filter_cons, keep, ↓reduceIte, List.filterMap_cons]
      cases ha : attributeOf x with
      | none => exact ih p
      | some a =>
        simp only [List.foldl_cons]
        rw [ih, unline_apply p a fun h => hx (attributeOf_underline (h ▸ ha))]

/-- A frame line's styled cells, their underline forgotten, are the cells of its characters in
their styles without the underline. -/
private theorem styledCells_ununderlined (width : Nat) (pairs : List (Char × List Nat)) :
    ∀ (used : Nat) (cells : List Terminal.Vt.Cell),
      (styledCells width used cells (pairs.map fun p => (p.1, penOf p.2))).map ununderlined =
        lineCells Terminal.Vt.charWidth width used (cells.map ununderlined)
          (pairs.map fun p => (p.1, p.2.filter (· != 4))) := by
  induction pairs with
  | nil =>
    intro used cells; rfl
  | cons p rest ih =>
    intro used cells
    obtain ⟨raw, xs⟩ := p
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
          have fits' :
            ((ununderlined last).width == 1 && (ununderlined last).marks.length < 8) = true := fits
          simp only [fits', ↓reduceIte]
          rw [ih]
          rfl
        · rename_i fits
          have fits' :
            ¬((ununderlined last).width == 1 && (ununderlined last).marks.length < 8) = true := fits
          simp only [fits', Bool.false_eq_true, ↓reduceIte]
          exact ih used (last :: before)
    · split
      · rfl
      · split
        · rw [ih]
          simp only [List.map_cons, ununderlined, penOf_unline]
        · rw [ih]
          simp only [List.map_cons, ununderlined, penOf_unline]

/-- A frame line's row, its underline forgotten, is the row of its styled characters. -/
private theorem styledRow_ununderlined (cols : Nat) (line : List (String × List (List Nat))) :
    (styledRow cols line).map ununderlined = lineRow Terminal.Vt.charWidth cols (styled line) := by
  have pens :
    (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2)) =
      (line.flatMap fun run => run.1.toList.map fun char => (char, run.2.flatten)).map fun p =>
        (p.1, penOf p.2) := by
    simp [List.map_flatMap, List.map_map, Function.comp_def, stylePen]
  have params :
    styled line =
      (line.flatMap fun run => run.1.toList.map fun char => (char, run.2.flatten)).map fun p =>
        (p.1, p.2.filter (· != 4)) := by
    simp [styled, List.map_flatMap, List.map_map, Function.comp_def]
  have cells :=
    styledCells_ununderlined (cols - 1)
      (line.flatMap fun run => run.1.toList.map fun char => (char, run.2.flatten)) 0 []
  simp only [List.map_nil] at cells
  unfold styledRow lineRow
  rw [pens, params, ← cells]
  simp only [List.map_toArray, List.map_append, List.map_reverse, List.map_replicate,
    List.length_reverse, List.length_map]
  rfl

private theorem styled_nil : styled [] = [] := rfl

private theorem styled_cons (a : String) (style : List (List Nat))
    (rest : List (String × List (List Nat))) :
    styled ((a, style) :: rest) =
      inStyle (style.flatten.filter (· != 4)) a.toList ++ styled rest := by
  simp [styled, inStyle]

private theorem faint_params : ([[2]] : List (List Nat)).flatten.filter (· != 4) = [2] := rfl

private theorem plain_params : ([] : List (List Nat)).flatten.filter (· != 4) = [] := rfl

private theorem styled_chars (chars : List HighlightedChar)
    (style : HighlightedChar → List (List Nat)) :
    styled (chars.map fun char => (String.singleton char.char, style char)) =
      chars.map fun char => (char.char, (style char).flatten.filter (· != 4)) := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, styled_cons, String.toList_singleton, ih, inStyle, List.map_cons,
      List.map_nil, List.singleton_append]

private theorem emphasize_charStyles (l : List HighlightedChar) :
    (emphasizeCells l).map (fun ch => (ch.char, ch.style)) =
      l.map fun ch => (ch.char, ch.style) := by
  induction l with
  | nil => rfl
  | cons c rest ih => simp only [emphasizeCells, List.map_cons, ih]

private theorem highlighted_charStyles (snapshot : Snapshot)
    (layout : Linger.Display.Listing.Layout) (query : String) (item : Item) :
    (highlightedPresentation snapshot layout query item).map (fun ch => (ch.char, ch.style)) =
      (presentation snapshot layout item).flatMap fun p => p.text.map fun c => (c, p.style) := by
  unfold highlightedPresentation
  rw [List.map_flatMap]
  congr 1
  funext p
  simp only [markPiece, List.map_map]
  calc
    _ = (p.text.zipIdx.map Prod.fst).map fun c => (c, p.style) := by
      rw [List.map_map]
      rfl
    _ = p.text.map fun c => (c, p.style) := by rw [List.zipIdx_map_fst]

/-- A row's badge styles hold no underline. -/
private theorem markStyle_plain (a : Linger.Display.Status.Attention) :
    ((Linger.Display.Status.markStyle a).getD []).filter (· != 4) =
      (Linger.Display.Status.markStyle a).getD [] := by
  cases a <;> rfl

private theorem style_plain (st : Linger.Display.Status.State) :
    (Linger.Display.Status.style st).filter (· != 4) = Linger.Display.Status.style st := by
  cases st <;> rfl

private theorem withStyles_nil (text : List Char) : withStyles [] text = inStyle [] text := by
  induction text with
  | nil => rfl
  | cons c rest ih => simp only [withStyles, ih, inStyle, List.map_cons]

/-- **A window row holds the spec's styled characters**: the cursor's mark, or the blank in its
place, then the row's text, each character in reverse video under the cursor and, when the frame
colors, the first ones in the row's badges' styles, whatever the query underlines. -/
private theorem window_styled (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (withColor chosen : Bool) (item : Item) :
    styled
        ((if chosen then "  ▸ " else "    ", if chosen then [[7]] else []) ::
          (emphasizeCells (highlightedPresentation snapshot layout query item)).map fun char =>
            (String.singleton char.char,
              (if chosen then [[7]] else []) ++ (if withColor then char.style.toList else []) ++
                if char.matched then [[4]] else [])) =
      inStyle (if chosen then [7] else []) (if chosen then "  ▸ " else "    ").toList ++
        (withStyles
              (if withColor then itemStyles Linger.Display.status Snapshot.row snapshot item
              else [])
              (itemText Linger.Display.listing Snapshot.row snapshot layout item)).map
          fun p => (p.1, (if chosen then [7] else []) ++ p.2) := by
  have selected :
    ((if chosen then [[7]] else []) : List (List Nat)).flatten.filter (· != 4) =
      if chosen then [7] else [] := by
    cases chosen <;> rfl
  have each :
    ∀ char : HighlightedChar,
      (((if chosen then [[7]] else []) ++ (if withColor then char.style.toList else []) ++
                if char.matched then [[4]] else []) :
              List (List Nat)).flatten.filter
          (· != 4) =
        (if chosen then [7] else []) ++
          if withColor then (char.style.getD []).filter (· != 4) else [] := by
    intro char
    cases chosen <;> cases withColor <;> cases char.style <;> cases char.matched <;> simp
  rw [styled_cons, selected, styled_chars]
  congr 1
  simp only [each]
  rw [show
      (emphasizeCells (highlightedPresentation snapshot layout query item)).map
          (fun char =>
            (char.char,
              (if chosen then [7] else []) ++
                if withColor then (char.style.getD []).filter (· != 4) else [])) =
        ((emphasizeCells (highlightedPresentation snapshot layout query item)).map fun ch =>
              (ch.char, ch.style)).map
          fun p =>
          (p.1,
            (if chosen then [7] else []) ++ if withColor then (p.2.getD []).filter (· != 4) else [])
      by
      rw [List.map_map]; rfl,
    emphasize_charStyles, highlighted_charStyles]
  cases item with
  | existing
    target =>
    obtain ⟨text, h⟩ := Linger.Display.Listing.rowPieces_eq layout (Snapshot.row snapshot target)
    have shown :
      itemText Linger.Display.listing Snapshot.row snapshot layout (.existing target) =
        (Linger.Display.Listing.rowPieces layout (Snapshot.row snapshot target)).flatMap (·.text) :=
      rfl
    simp only [presentation, shown, h, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.map_map]
    cases withColor with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, withStyles_nil, inStyle, List.map_cons,
        List.map_map, List.append_nil, Function.comp_def]
    | true =>
      simp only [↓reduceIte, itemStyles, Linger.Display.Listing.badges, withStyles, withStyles_nil,
        inStyle, markStyle_plain, style_plain, Option.getD_some, Option.getD_none, List.map_cons,
        List.map_map, List.filter_nil, List.append_nil, Function.comp_def]
      rfl
  | create
    target =>
    simp only [presentation, itemText, itemStyles, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_map]
    cases withColor <;> simp [withStyles_nil, inStyle, Function.comp_def]

private theorem laidOut_eq (snapshot : Snapshot) :
    snapshot.laidOut =
      Linger.Display.Listing.Layout.of Terminal.Vt.charWidth Linger.Display.listing.cells
        (snapshot.candidates.map (Snapshot.row snapshot)) true := by
  unfold Snapshot.laidOut
  rw [Linger.Display.Listing.layoutOf_eq]
  rfl

private theorem append_congr {α : Type} {a b c d : List α} (h₁ : a = c) (h₂ : b = d) :
    a ++ b = c ++ d := h₁ ▸ h₂ ▸ rfl

/-- **A frame's lines hold the spec's styled lines**: the characters of each line of `frameLines`,
each with its style but the query's underline, are that line of `lines`, over linger's statuses
and listings. -/
private theorem frameLines_styled (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded withColor savedTmux : Bool)
    (remoteAge : Option Nat) (rows : Nat) :
    (frameLines state snapshot statusOf loaded withColor savedTmux remoteAge rows).map styled =
      lines Linger.Display.status Linger.Display.listing Snapshot.row Terminal.Vt.charWidth state
        snapshot statusOf loaded withColor savedTmux remoteAge rows := by
  have count : matchCount state = (matching state).length := rfl
  have header :
    ∀ (labels : List String) (statuses : List Linger.Display.Status.Status),
      Linger.Display.View.headerParts labels statuses =
        headerParts Linger.Display.status labels statuses :=
    fun _ _ => rfl
  have hidden : Linger.Display.listing.hidden = Linger.Display.View.hidden := rfl
  unfold frameLines lines
  simp only [items_rows, selected_rows, count, List.map_take, List.map_append,
    apply_ite (List.map styled), List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    header, laidOut_eq, hidden]
  simp only [window_styled]
  simp only [styled_nil, styled_cons, faint_params, plain_params, List.length_map, apply_ite styled,
    List.append_nil, apply_ite List.length, List.length_append, List.length_cons, List.length_nil,
    List.append_assoc, inStyle, List.map_append]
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
its underline aside, the row of that line of the spec's `lines` (`lineRow`), each cell in the pen
of its style, over linger's statuses and listings, or a blank row past the last line. -/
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
        ununderlined =
      _
  rw [frame_eq, hshow y hy', picture_getElem, styledRow_ununderlined]
  show
    _ =
      lineRow Terminal.Vt.charWidth v.colCount
        ((lines Linger.Display.status Linger.Display.listing Snapshot.row Terminal.Vt.charWidth s
              snapshot statusOf loaded withColor savedTmux remoteAge v.rowCount).getD
          y [])
  rw [← frameLines_styled s snapshot statusOf loaded withColor savedTmux remoteAge v.rowCount,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (frameLines s snapshot statusOf loaded withColor savedTmux remoteAge v.rowCount)[y]? <;> rfl

end Linger.Selector.Picker
