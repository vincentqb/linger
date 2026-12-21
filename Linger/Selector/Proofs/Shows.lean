module

public import Linger.Selector.CoreCode.Picker
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreCode.Status
public import Terminal.CoreCode.Vt
public import Terminal.CoreCode.Render
public import Fuzzy.CoreCode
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
import all Terminal.CoreCode.Vt

public section

/-! # Each frame shows what the chooser's state says

A frame's lines (`frameLines`) hold, piece by piece, the characters and styles of the lines of the
spec's `lines`: the header's parts are `headerParts` over linger's statuses, a row's characters
are its text in the listing's (`Display.Listings.rowText`), its first ones in its badges' styles
as the frame's paint keeps them, the characters of its name the query matches underlined, as
`Fuzzy.align` marks them and as `carried` carries a joining character's to its glyph
(`emphasizeCells`), the row under the cursor in reverse video, the chrome faint, and the window's
summary counts as `Display.Listings.hidden` does. Each line's row is the spec's `lineRow` of those
styled characters, and a frame written over a ready terminal leaves each row showing its line's
row, as the repaint proofs show (`Linger.Selector.Proofs.Repaint`). So each row a frame paints is
an SGR 0 and the renderer's paint of its line's row from the default pen (`paints_holds`), and at
every size a frame is those paints after an SGR 0 and the cursor's home, CR LF between them
(`frames_holds`); and an update writes a CUP to each row that changed and the row
(`updates_holds`). -/

namespace Linger.Selector.Picker

/-- A frame line as the spec's styled characters: each of its pieces' characters, in order, with
its piece's SGR parameters. -/
private def styled (line : List (String × List (List Nat))) : List (Char × List Nat) :=
  line.flatMap fun run => run.1.toList.map fun c => (c, run.2.flatten)

private theorem shownChar_frameChar (c : Char) : frameChar c = shownChar c := by
  unfold frameChar shownChar Linger.Display.Drawable
  by_cases h : Linger.Display.Printable c
  · simp [h, (printable_iff_Printable c).mpr h]
  · have : Input.printable c = false := by
      cases taken : Input.printable c
      · rfl
      · exact absurd ((printable_iff_Printable c).mp taken) h
    simp [h, this]

/-- A frame line's styled cells are the cells of its characters in their styles. -/
private theorem styledCells_eq (pairs : List (Char × List Nat)) :
    ∀ cells : List Terminal.Vt.Cell,
      styledCells cells (pairs.map fun p => (p.1, penOf p.2)) = textCells cells pairs := by
  induction pairs with
  | nil =>
    intro cells; rfl
  | cons p rest ih =>
    intro cells
    obtain ⟨raw, xs⟩ := p
    have hw : Terminal.Vt.charWidth (shownChar raw) = Terminal.Vt.Ref.width (shownChar raw) := rfl
    simp only [styledCells, textCells, List.map_cons, shownChar_frameChar, hw]
    by_cases zero : (Terminal.Vt.Ref.width (shownChar raw) == 0) = true
    · simp only [zero, ↓reduceIte]
      cases cells with
      | nil => exact ih []
      | cons last before => exact ih _
    · simp only [zero, Bool.false_eq_true, ↓reduceIte]
      exact ih _

/-- A frame line's row is the row of its styled characters. -/
private theorem styledRow_eq (cols : Nat) (line : List (String × List (List Nat))) :
    styledRow cols line = lineRow cols (styled line) := by
  have pens :
    (line.flatMap fun run => run.1.toList.map fun char => (char, stylePen run.2)) =
      (styled line).map fun p => (p.1, penOf p.2) := by
    simp [styled, List.map_flatMap, List.map_map, Function.comp_def, stylePen]
  unfold styledRow lineRow
  rw [pens, styledCells_eq]

private theorem styled_nil : styled [] = [] := rfl

private theorem styled_cons (a : String) (style : List (List Nat))
    (rest : List (String × List (List Nat))) :
    styled ((a, style) :: rest) = inStyle style.flatten a.toList ++ styled rest := by
  simp [styled, inStyle]

private theorem faint_params : ([[2]] : List (List Nat)).flatten = [2] := rfl

private theorem plain_params : ([] : List (List Nat)).flatten = [] := rfl

private theorem styled_chars (chars : List HighlightedChar)
    (style : HighlightedChar → List (List Nat)) :
    styled (chars.map fun char => (String.singleton char.char, style char)) =
      chars.map fun char => (char.char, (style char).flatten) := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, styled_cons, String.toList_singleton, ih, inStyle, List.map_cons,
      List.map_nil, List.singleton_append]

private theorem emphasize_charStyles (l : List HighlightedChar) :
    (emphasizeCells l).map (fun ch => (ch.char, ch.style)) =
      l.map fun ch => (ch.char, ch.style) := emphasizeCells_projection l

/-- Whether a character after the `i`th of `n` that joins its glyph is matched, of where the text
may be cut (`cut`) and which characters are matched (`hit`): what `carried` underlines a character
for beside its own match. -/
private def runMatched (cut hit : Nat → Bool) (n i : Nat) : Bool :=
  ((List.range' (i + 1) (n - (i + 1))).takeWhile fun j => !cut j).any hit

private theorem runMatched_succ (cut hit : Nat → Bool) (n i : Nat) :
    runMatched cut hit (n + 1) (i + 1) =
      runMatched (fun j => cut (j + 1)) (fun j => hit (j + 1)) n i := by
  unfold runMatched
  rw [show n + 1 - (i + 1 + 1) = n - (i + 1) by omega, List.range'_succ_left, List.takeWhile_map,
    List.any_map]
  rfl

private theorem runMatched_zero (cut hit : Nat → Bool) (n : Nat) :
    runMatched cut hit (n + 2) 0 =
      (!cut 1 &&
        (hit 1 || runMatched (fun j => cut (j + 1)) (fun j => hit (j + 1)) (n + 1) 0)) := by
  rw [← runMatched_succ cut hit (n + 1) 0]
  unfold runMatched
  rw [show n + 2 - (0 + 1) = n + 1 by omega, show n + 1 + 1 - (0 + 1 + 1) = n by omega,
    List.range'_succ, List.takeWhile_cons]
  cases cut (0 + 1) <;> rfl

private theorem runMatched_one (cut hit : Nat → Bool) : runMatched cut hit 1 0 = false := rfl

private theorem takeWhile_congr {p q : Nat → Bool} :
    ∀ {l : List Nat}, (∀ x ∈ l, p x = q x) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.takeWhile_cons, List.takeWhile_cons, h x List.mem_cons_self,
      takeWhile_congr fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem runMatched_congr {cut cut' hit hit' : Nat → Bool} {n i : Nat}
    (hc : ∀ j, i + 1 ≤ j → cut j = cut' j) (ha : ∀ j, hit j = hit' j) :
    runMatched cut hit n i = runMatched cut' hit' n i := by
  unfold runMatched
  rw [takeWhile_congr fun j hj => by
      show (!cut j) = !cut' j
      rw [hc j (List.mem_range'_1.mp hj).1],
    funext ha]

private theorem getD_succ_tail (bs : List Bool) (j : Nat) (d : Bool) :
    bs.getD (j + 1) d = bs.tail.getD j d := by cases bs <;> simp

private theorem headD_tail (bs : List Bool) (d : Bool) : bs.tail.headD d = bs.getD 1 d := by
  cases bs with
  | nil => rfl
  | cons b bs => cases bs <;> rfl

private theorem head?_any_matched (l : List HighlightedChar) :
    l.head?.any (·.matched) = (l.map fun ch => (ch.char, ch.matched)).head?.any (·.2) := by
  cases l <;> rfl

/-- What `carryBack` emphasizes, character by character: a character where it or a character after
it that joins its glyph, as `bs` says each begins one or not, is matched. -/
private theorem carryBack_marks (l : List HighlightedChar) (bs : List Bool) :
    (carryBack l bs).map (fun ch => (ch.char, ch.matched)) =
      l.mapIdx fun i ch =>
        (ch.char,
          ch.matched ||
            runMatched (fun j => bs.getD j true) (fun j => (l.map (·.matched)).getD j false)
              l.length i) := by
  induction l generalizing bs with
  | nil => rfl
  | cons ch rest ih =>
    rw [List.mapIdx_cons]
    simp only [carryBack, List.map_cons, List.length_cons, runMatched_succ, List.getD_cons_succ,
      getD_succ_tail, ← ih bs.tail]
    congr 2
    cases rest with
    | nil => simp [carryBack, runMatched_one]
    | cons r
      rest' =>
      rw [head?_any_matched, ih bs.tail, List.mapIdx_cons, List.length_cons, runMatched_zero,
        headD_tail]
      simp only [List.head?_cons, Option.any_some, List.map_cons, List.getD_cons_succ,
        List.getD_cons_zero, getD_succ_tail]

/-- `carried` as `runMatched` states it. -/
private theorem carried_eq (marked : List (Char × Bool)) :
    carried marked =
      marked.mapIdx fun i cm =>
        (cm.1,
          cm.2 ||
            runMatched (Terminal.Vt.Ref.cuts (marked.map (·.1)))
              (fun j => (marked.getD j (' ', false)).2) marked.length i) := rfl

/-- The picker's emphasis is the spec's `carried` of each character's match: a matched character
that joins a glyph underlines the glyph. -/
private theorem emphasize_carried (l : List HighlightedChar) :
    (emphasizeCells l).map (fun ch => (ch.char, ch.matched)) =
      carried (l.map fun ch => (ch.char, ch.matched)) := by
  rw [emphasizeCells, carryBack_marks, carried_eq]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx, List.getElem_map, List.length_map]
  have ht : (l.map fun ch => (ch.char, ch.matched)).map (·.1) = l.map (·.char) := by
    rw [List.map_map]
    rfl
  rw [runMatched_congr (cut' :=
      Terminal.Vt.Ref.cuts ((l.map fun ch => (ch.char, ch.matched)).map (·.1))) (hit' := fun j =>
      ((l.map fun ch => (ch.char, ch.matched)).getD j (' ', false)).2)
      (fun j hj => by
        rw [ht]
        unfold Terminal.Vt.Ref.cuts
        rw [beq_eq_false_iff_ne.mpr (by omega), Bool.false_or])
      (fun j => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_map]
        cases l[j]? <;> rfl)]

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

/-- **The picker marks what the spec says the query matches**: each character of a row's text is
marked where `itemMarked` says `Fuzzy.align` marks it, a character of a listed target's name from
the fifth on and none of the creation row. -/
private theorem highlighted_marked (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (item : Item) :
    (highlightedPresentation snapshot layout query item).map (fun ch => (ch.char, ch.matched)) =
      (itemText Linger.Display.listing rowOf snapshot layout item).mapIdx fun i c =>
        (c, itemMarked Fuzzy.align rowOf snapshot query item i) := by
  cases item with
  | existing
    target =>
    obtain ⟨text, h⟩ := Linger.Display.Listing.rowPieces_eq layout (rowOf snapshot target)
    have shown :
      itemText Linger.Display.listing rowOf snapshot layout (.existing target) =
        (Linger.Display.Listing.rowPieces layout (rowOf snapshot target)).flatMap (·.text) :=
      rfl
    rw [shown]
    simp only [highlightedPresentation, presentation, h, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, markPiece, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.mapIdx_cons, List.map_map, Function.comp_def, List.cons_append, List.nil_append]
    simp only [itemMarked, List.mapIdx_eq_zipIdx_map]
    refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨rfl, ?_⟩⟩⟩
    refine List.map_congr_left fun ⟨c, i⟩ _ => ?_
    simp only [List.getElem?_toArray, List.getD_eq_getElem?_getD]
    congr 1
  | create target =>
    simp only [highlightedPresentation, presentation, itemText, itemMarked, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, markPiece, List.map_map, Function.comp_def,
      List.mapIdx_eq_zipIdx_map]

private theorem withStyles_nil (text : List Char) : withStyles [] text = inStyle [] text := by
  induction text with
  | nil => rfl
  | cons c rest ih => simp only [withStyles, ih, inStyle, List.map_cons]

/-- **A row's characters in their badges' styles**: each character of a row's text with its
piece's style as the frame's paint keeps it is the spec's `withStyles` of the row's badges. -/
private theorem highlighted_styled (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (paint : Linger.Display.Listing.Paint) (item : Item) :
    (highlightedPresentation snapshot layout query item).map
        (fun ch => (ch.char, (paint.keep ch.style).getD [])) =
      withStyles ((itemStyles Linger.Display.status rowOf snapshot item).map paint.keep)
        (itemText Linger.Display.listing rowOf snapshot layout item) := by
  rw [show
      (highlightedPresentation snapshot layout query item).map
          (fun ch => (ch.char, (paint.keep ch.style).getD [])) =
        ((highlightedPresentation snapshot layout query item).map fun ch => (ch.char, ch.style)).map
          fun p => (p.1, (paint.keep p.2).getD [])
      by
      rw [List.map_map]; rfl,
    highlighted_charStyles]
  cases item with
  | existing
    target =>
    obtain ⟨text, h⟩ := Linger.Display.Listing.rowPieces_eq layout (rowOf snapshot target)
    have shown :
      itemText Linger.Display.listing rowOf snapshot layout (.existing target) =
        (Linger.Display.Listing.rowPieces layout (rowOf snapshot target)).flatMap (·.text) :=
      rfl
    simp only [presentation, shown, h, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.map_map]
    simp only [itemStyles, Linger.Display.Listing.badges, withStyles, withStyles_nil, inStyle,
      Linger.Display.Listing.Paint.keep_none, Option.getD_none, List.map_cons, List.map_nil,
      Function.comp_def]
    rfl
  | create
    target =>
    simp only [presentation, itemText, itemStyles, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_map]
    simp [withStyles_nil, inStyle, Function.comp_def, Linger.Display.Listing.Paint.keep_none]

/-- **A window row holds the spec's styled characters**: the cursor's mark, or the blank in its
place, then the row's text, each character in reverse video under the cursor, the first ones in
the row's badges' styles as the frame's paint keeps them, and those of its name the query matches
underlined, a matched character that joins a glyph underlining the glyph. -/
private theorem window_styled (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout)
    (query : String) (paint : Linger.Display.Listing.Paint) (chosen : Bool) (item : Item) :
    styled
        ((if chosen then "  ▸ " else "    ", if chosen then [[7]] else []) ::
          (emphasizeCells (highlightedPresentation snapshot layout query item)).map fun char =>
            (String.singleton char.char,
              (if chosen then [[7]] else []) ++ (paint.keep char.style).toList ++
                if char.matched then [[4]] else [])) =
      inStyle (if chosen then [7] else []) (if chosen then "  ▸ " else "    ").toList ++
        ((withStyles ((itemStyles Linger.Display.status rowOf snapshot item).map paint.keep)
                  (itemText Linger.Display.listing rowOf snapshot layout item)).zip
              (carried
                ((itemText Linger.Display.listing rowOf snapshot layout item).mapIdx fun i c =>
                  (c, itemMarked Fuzzy.align rowOf snapshot query item i)))).map
          fun p => (p.1.1, (if chosen then [7] else []) ++ p.1.2 ++ if p.2.2 then [4] else []) := by
  have selected :
    ((if chosen then [[7]] else []) : List (List Nat)).flatten = if chosen then [7] else [] := by
    cases chosen <;> rfl
  rw [styled_cons, selected, styled_chars, ← highlighted_styled snapshot layout query paint item, ←
    highlighted_marked, ← emphasize_carried]
  congr 1
  rw [show
      (highlightedPresentation snapshot layout query item).map
          (fun ch => (ch.char, (paint.keep ch.style).getD [])) =
        (emphasizeCells (highlightedPresentation snapshot layout query item)).map
          (fun ch => (ch.char, (paint.keep ch.style).getD []))
      by
      rw [show
          (fun ch : HighlightedChar => (ch.char, (paint.keep ch.style).getD [])) =
            (fun p => (p.1, (paint.keep p.2).getD [])) ∘ fun ch : HighlightedChar =>
              (ch.char, ch.style)
          from rfl,
        ← List.map_map, ← List.map_map, emphasize_charStyles],
    List.zip_map', List.map_map]
  refine List.map_congr_left fun char _ => ?_
  simp only [Function.comp_apply]
  congr 1
  generalize paint.keep char.style = kept
  generalize char.matched = matched
  cases chosen <;> cases kept <;> cases matched <;> simp

private theorem laidOut_eq (snapshot : Snapshot) :
    snapshot.laidOut =
      Linger.Display.Listing.Layout.of Linger.Display.listing.cells
        (snapshot.candidates.map (rowOf snapshot)) true := by
  unfold Snapshot.laidOut
  rw [Linger.Display.Listing.layoutOf_eq]
  rfl

private theorem append_congr {α : Type} {a b c d : List α} (h₁ : a = c) (h₂ : b = d) :
    a ++ b = c ++ d := h₁ ▸ h₂ ▸ rfl

/-- **A frame's lines hold the spec's styled lines**: the characters of each line of `frameLines`,
each with its style, are that line of `lines`, over linger's statuses and listings and
`Fuzzy.align`. -/
private theorem frameLines_styled (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (rows : Nat) :
    (frameLines state snapshot statusOf loaded paint savedTmux remoteAge rows).map styled =
      lines Linger.Display.status Linger.Display.listing rowOf Fuzzy.align state snapshot statusOf
        loaded paint savedTmux remoteAge rows := by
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
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows y : Nat)
    (hy : y < (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows).length) :
    (picture state snapshot statusOf loaded paint savedTmux remoteAge cols rows)[y] =
      styledRow cols
        ((frameLines state snapshot statusOf loaded paint savedTmux remoteAge rows).getD y []) := by
  simp only [picture, List.getElem_map]
  congr 1
  rw [List.getElem_append]
  split
  · exact List.getElem_eq_getD []
  · rw [List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none]

/-- **Each frame shows what the chooser's state says.** At every state, written over a live
receiver without insert mode, with autowrap, at a control-sequence boundary, with a whole scroll
region, in either origin mode, and ASCII character sets, linger's frame leaves each row of the
terminal showing the row of that line of the spec's `lines` (`lineRow`), each cell in the pen of
its style, the characters the query matches as `Fuzzy.align` marks them underlined, over linger's
statuses and listings, or a blank row past the last line. -/
theorem shows_holds :
    Shows Linger.Selector.impl
      (fun v : Terminal.Vt.Vt =>
        (Terminal.Vt.Live Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
              Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable v ∧
            v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
          v.atBoundary = true ∧
          (Terminal.Vt.stick v).top = 0 ∧
          (Terminal.Vt.stick v).bot = v.rowCount - 1 ∧
          (Terminal.Vt.stick v).g0 = false ∧ (Terminal.Vt.stick v).g1 = false)
      Terminal.Vt.Vt.feed Terminal.Vt.Vt.getRow Terminal.Vt.Vt.colCount Terminal.Vt.Vt.rowCount
      Linger.Display.status Linger.Display.listing Fuzzy.align := by
  intro s snapshot statusOf loaded paint savedTmux remoteAge v
    ⟨⟨hv, replacing, wraps⟩, between, top, bottom, ascii0, ascii1⟩ y hy
  have good := Terminal.Vt.good_of_liveReachable hv
  have hc : Canon v.cols v.rows v :=
    canon_of_live hv between replacing wraps top bottom ascii0 ascii1
  have hR : 1 ≤ v.rows := good.rowsPos
  have hlen :
    (picture s snapshot statusOf loaded paint savedTmux remoteAge v.colCount v.rowCount).length =
      v.rows := by
    rw [picture_length]
    show max 1 v.rows = v.rows
    omega
  have hok :=
    picture_rowOk s snapshot statusOf loaded paint savedTmux remoteAge v.colCount v.rowCount
  obtain ⟨-, hshow⟩ := paint_full good hc _ hlen hok
  have hy' : y < v.rows := hy
  show
    (v.feed
            (frame s snapshot statusOf loaded paint savedTmux remoteAge v.colCount
              v.rowCount)).getRow
        y =
      _
  rw [frame_eq, hshow y hy', picture_getElem, styledRow_eq]
  show
    _ =
      lineRow v.colCount
        ((lines Linger.Display.status Linger.Display.listing rowOf Fuzzy.align s snapshot statusOf
              loaded paint savedTmux remoteAge v.rowCount).getD
          y [])
  rw [← frameLines_styled s snapshot statusOf loaded paint savedTmux remoteAge v.rowCount,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (frameLines s snapshot statusOf loaded paint savedTmux remoteAge v.rowCount)[y]? <;> rfl

/-- **Each row a frame paints is the renderer's paint of the row it shows.** At every state, on a
terminal `cols` wide and `rows` tall, linger's frame paints one row for each of the terminal's, at
least one, and row `y` is an SGR 0 and then `Terminal.Render.rowAnsi`'s paint, from the default
pen, of the row of that line of the spec's `lines` (`lineRow`), over linger's statuses and listings
and `Fuzzy.align`, or of a blank row past the last line. -/
theorem paints_holds (s : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    Linger.Selector.impl.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows =
      (List.range (max 1 rows)).map fun y =>
        Terminal.Vt.Ref.csi [0] 0x6D ++
          (Terminal.Render.rowAnsi
              (lineRow cols
                ((lines Linger.Display.status Linger.Display.listing Linger.Selector.impl.row
                      Fuzzy.align s snapshot statusOf loaded paint savedTmux remoteAge rows).getD
                  y []))
              {}).1 := by
  show
    (picture s snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
        (fun row => Terminal.Render.csiNum 0 0x6D ++ (Terminal.Render.rowAnsi row {}).1) =
      _
  rw [reset_eq]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, picture_length]
  · intro y hy _
    rw [List.getElem_map, List.getElem_map, List.getElem_range,
      picture_getElem s snapshot statusOf loaded paint savedTmux remoteAge cols rows y
        (by simpa using hy),
      styledRow_eq]
    show
      _ =
        Terminal.Vt.Ref.csi [0] 0x6D ++
          (Terminal.Render.rowAnsi
              (lineRow cols
                ((lines Linger.Display.status Linger.Display.listing rowOf Fuzzy.align s snapshot
                      statusOf loaded paint savedTmux remoteAge rows).getD
                  y []))
              {}).1
    rw [← frameLines_styled s snapshot statusOf loaded paint savedTmux remoteAge rows,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (frameLines s snapshot statusOf loaded paint savedTmux remoteAge rows)[y]? <;> rfl

/-- Lists of rows that are the same after the same bytes before each row are the same. -/
private theorem map_prepend_inj (pre : List UInt8) :
    ∀ xs ys : List (List UInt8), xs.map (pre ++ ·) = ys.map (pre ++ ·) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.append_cancel_left h.1, map_prepend_inj pre xs ys h.2]

/-- **Each frame is the renderer's paints of the rows it shows, at every size.** At every state, on
a terminal of any size, linger's frame is an SGR 0, the cursor's home and then, CR LF between
them, `Terminal.Render.rowAnsi`'s paint, from the default pen, of the row of each line of the
spec's `lines` (`lineRow`), one for each of the terminal's rows and at least one, over linger's
statuses and listings and `Fuzzy.align`: the paints of `paints_holds`, each without its SGR 0. -/
theorem frames_holds (s : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    Linger.Selector.impl.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows =
      Terminal.Vt.Ref.csi [0] 0x6D ++ Terminal.Vt.Ref.csi [] 0x48 ++
        (((List.range (max 1 rows)).map fun y =>
                (Terminal.Render.rowAnsi
                    (lineRow cols
                      ((lines Linger.Display.status Linger.Display.listing Linger.Selector.impl.row
                            Fuzzy.align s snapshot statusOf loaded paint savedTmux remoteAge
                            rows).getD
                        y []))
                    {}).1).intersperse
            [0x0D, 0x0A]).flatten := by
  obtain ⟨paints, hrows, hframe⟩ :=
    frame_rows s snapshot statusOf loaded paint savedTmux remoteAge cols rows
  show frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows = _
  rw [hframe]
  have hmap :
    paints.map (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) =
      ((List.range (max 1 rows)).map fun y =>
            (Terminal.Render.rowAnsi
                (lineRow cols
                  ((lines Linger.Display.status Linger.Display.listing Linger.Selector.impl.row
                        Fuzzy.align s snapshot statusOf loaded paint savedTmux remoteAge rows).getD
                    y []))
                {}).1).map
        (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) := by
    rw [← hrows, List.map_map]
    exact paints_holds s snapshot statusOf loaded paint savedTmux remoteAge cols rows
  rw [map_prepend_inj _ _ _ hmap]

/-- **An update writes each row that changed after a CUP to it.** linger's update from the rows
`before` to the rows `after` writes, in order, for each row of `after` that is not the same row of
`before`, the reference's CUP to its first column (`CSI y ; 1 H`) and the row, and nothing for a
row that stays, as the repaint proofs show (`Linger.Selector.Proofs.Repaint`). -/
theorem updates_holds (before after : List (List UInt8)) :
    Linger.Selector.impl.update before after =
      ((List.range after.length).map fun y =>
          if before[y]? = after[y]? then []
          else Terminal.Vt.Ref.csi [y + 1, 1] 0x48 ++ after[y]?.getD []).flatten := by
  show updateFrom 0 before after = _
  rw [updateFrom_ref]
  simp only [Nat.zero_add]

end Linger.Selector.Picker
