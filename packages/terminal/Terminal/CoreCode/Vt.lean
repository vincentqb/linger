module

public import Terminal.CoreSpec
import Terminal.CoreCode.Cut

public section

attribute [instance low] UInt8.instDecidableForall

namespace Terminal.Vt

private def Cell.erased (p : Pen) : Cell :=
  { base := ' ', marks := [], width := 1, pen := { bg := p.bg } }

private def isFormatter (c : Nat) : Bool := Ref.inRanges Ref.formatting c

def charWidth (c : Char) : Nat := Ref.width c

private def within (t : Array (Nat × Nat)) (c lo hi : Nat) (h : hi ≤ t.size) : Bool :=
  if hlt : lo < hi then
    let m := (lo + hi) / 2
    have hm : m < t.size := by omega
    if c < t[m].1 then within t c lo m (Nat.le_of_lt hm)
    else if t[m].2 < c then within t c (m + 1) hi h else true
  else false
termination_by hi - lo

private def zeroWidths : Array (Nat × Nat) := Ref.zeroWidth.toArray

private def wides : Array (Nat × Nat) := Ref.wide.toArray

def charWidthFast (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x300 then 1
  else
    if within zeroWidths n 0 zeroWidths.size (Nat.le_refl _) then 0
    else if within wides n 0 wides.size (Nat.le_refl _) then 2 else 1

private abbrev Ordered (t : List (Nat × Nat)) : Prop := t.Pairwise (·.2 < ·.1) ∧ ∀ p ∈ t, p.1 ≤ p.2

private theorem Ordered.lt {t : Array (Nat × Nat)} (ht : Ordered t.toList) {i j : Nat} (hij : i < j)
    (hj : j < t.size) : t[i].2 < t[j].1 :=
  List.pairwise_iff_getElem.mp ht.1 i j (Nat.lt_trans hij hj) hj hij

private theorem Ordered.le {t : Array (Nat × Nat)} (ht : Ordered t.toList) {i : Nat}
    (hi : i < t.size) : t[i].1 ≤ t[i].2 := ht.2 _ (List.getElem_mem hi)

private theorem within_iff (t : Array (Nat × Nat)) (ht : Ordered t.toList) (c lo hi : Nat)
    (h : hi ≤ t.size) :
    within t c lo hi h = true ↔
      ∃ (i : Nat) (hi' : i < t.size), lo ≤ i ∧ i < hi ∧ t[i].1 ≤ c ∧ c ≤ t[i].2 := by
  fun_induction within t c lo hi h with
  | case1 lo hi h hlt m hm hc ih =>
    rw [ih]
    constructor
    · rintro ⟨i, hi', h1, h2, h3⟩
      exact ⟨i, hi', h1, by omega, h3⟩
    · rintro ⟨i, hi', h1, h2, h3, h4⟩
      refine ⟨i, hi', h1, ?_, h3, h4⟩
      rcases Nat.lt_trichotomy i m with hlt' | heq | hgt
      · exact hlt'
      · subst heq; omega
      · have := ht.lt hgt hi'
        have := ht.le hm
        omega
  | case2 lo hi h hlt m hm hc hc' ih =>
    rw [ih]
    constructor
    · rintro ⟨i, hi', h1, h2, h3⟩
      exact ⟨i, hi', by omega, h2, h3⟩
    · rintro ⟨i, hi', h1, h2, h3, h4⟩
      refine ⟨i, hi', ?_, h2, h3, h4⟩
      rcases Nat.lt_trichotomy i m with hlt' | heq | hgt
      · have := ht.lt hlt' hm
        have := ht.le hm
        omega
      · subst heq; omega
      · exact hgt
  | case3 lo hi h hlt m hm hc hc' =>
    simp only [true_iff]
    exact ⟨m, hm, by omega, by omega, by omega, by omega⟩
  | case4 lo hi h hlt =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨i, -, h1, h2, -⟩
    omega

private theorem within_eq (t : List (Nat × Nat)) (ht : Ordered t) (c : Nat) :
    within t.toArray c 0 t.toArray.size (Nat.le_refl _) = Ref.inRanges t c := by
  rw [Bool.eq_iff_iff, within_iff _ (by simpa using ht)]
  simp only [Ref.inRanges, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, -, -, h1, h2⟩
    exact ⟨t[i], List.getElem_mem (by simpa using hi), by simpa using h1, by simpa using h2⟩
  · rintro ⟨p, hp, h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact
      ⟨i, by simpa using hi, Nat.zero_le _, by simpa using hi, by simpa using h1, by simpa using h2⟩

private def climbs (lo : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | p :: t => lo.ble p.1 && p.1.ble p.2 && climbs (p.2 + 1) t

private theorem climbs_ordered :
    ∀ {t : List (Nat × Nat)} {lo : Nat}, climbs lo t = true → (∀ p ∈ t, lo ≤ p.1) ∧ Ordered t
  | [], _, _ => ⟨nofun, .nil, nofun⟩
  | p :: t, lo, h => by
    simp only [climbs, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨first, fits⟩, rest⟩ := h
    obtain ⟨above, apart, whole⟩ := climbs_ordered rest
    exact
      ⟨List.forall_mem_cons.mpr
          ⟨first, fun q hq => by
            have := above q hq; omega⟩,
        List.pairwise_cons.mpr ⟨above, apart⟩, List.forall_mem_cons.mpr ⟨fits, whole⟩⟩

private theorem zeroWidth_ordered : Ordered Ref.zeroWidth :=
  (climbs_ordered (lo := 0) (by decide +kernel)).2

private theorem wide_ordered : Ordered Ref.wide := (climbs_ordered (lo := 0) (by decide +kernel)).2

@[csimp]
theorem charWidth_eq_charWidthFast : @charWidth = @charWidthFast := by
  funext c
  unfold charWidth Ref.width charWidthFast zeroWidths wides
  simp only [within_eq _ zeroWidth_ordered, within_eq _ wide_ordered]

def printableChar (c : Char) : Char := Render.scrub c

private def blankRow (cols : Nat) (p : Pen) : Row := Array.replicate cols (Cell.erased p)

private def Cell.shadow (c : Cell) : Cell := { base := ' ', marks := [], width := 0, pen := c.pen }

@[inline]
def Row.at (row : Row) (x : Nat) : Cell := row.getD x default

@[inline]
private def Row.halfPair (row : Row) (x : Nat) : Bool :=
  let c := row.at x
  (c.width == 2 && (row.at (x + 1)).width != 0) ||
    (c.width == 0 && (x == 0 || (row.at (x - 1)).width != 2))

@[inline]
private def Row.mendAt (row : Row) (x : Nat) : Row :=
  if row.halfPair x then row.setIfInBounds x (Cell.erased (row.at x).pen)
  else if (row.at x).width == 0 then row.setIfInBounds x (Cell.shadow (row.at (x - 1))) else row

def Row.mend (row : Row) : Row := (List.range row.size).foldl (fun r x => r.mendAt x) row

private def Row.keptShadow (row : Row) (x : Nat) (c : Cell) : Bool :=
  let b := row.at (x - 1)
  c.width == 0 && x != 0 && b.width == 2 && c.base == ' ' && c.marks.isEmpty && c.pen == b.pen

@[inline]
private def Row.mendAtFast (r : Row) (x : Nat) : Row :=
  if h : x < r.size then
    let c := r[x]
    if c.width == 1 || r.keptShadow x c then r else r.mendAt x
  else r

def Row.mendFast (row : Row) : Row := Nat.fold row.size (fun x _ r => r.mendAtFast x) row

private def Row.mendNear (row : Row) (x : Nat) : Row :=
  (((row.mendAt (x - 1)).mendAt (x - 1 + 1)).mendAt (x - 1 + 2)).mendAt (x - 1 + 3)

private theorem Row.keptShadow_iff (r : Row) (x : Nat) (c : Cell) :
    r.keptShadow x c = true ↔
      x ≠ 0 ∧ (r.at (x - 1)).width = 2 ∧ c = Cell.shadow (r.at (x - 1)) := by
  unfold Row.keptShadow
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hw, hx⟩, hb⟩, hbase⟩, hmarks⟩, hpen⟩
    refine ⟨hx, hb, ?_⟩
    revert hw hbase hmarks hpen
    cases c
    simp_all [Cell.shadow]
  · rintro ⟨hx, hb, rfl⟩
    simp [Cell.shadow, hx, hb]

private theorem Row.mendAt_eq_mendAtFast (r : Row) (x : Nat) : r.mendAt x = r.mendAtFast x := by
  unfold Row.mendAtFast
  by_cases h : x < r.size
  · simp only [h, ↓reduceDIte]
    split
    · rename_i hskip
      simp only [Bool.or_eq_true, beq_iff_eq] at hskip
      rcases hskip with hw | hk
      · simp [hw, Row.mendAt, Row.halfPair, Row.at, h]
      · obtain ⟨hx, hb, hsh⟩ := (Row.keptShadow_iff r x r[x]).1 hk
        have hw : r[x].width = 0 := by simp [hsh, Cell.shadow]
        have hat : r.at x = r[x] := by simp [Row.at, h]
        simp [Row.mendAt, Row.halfPair, hat, hw, hx, hb, ← hsh, Array.setIfInBounds_def, h]
    · rfl
  · simp [h, Row.mendAt, Row.halfPair, Row.at,
      Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)]

@[csimp]
theorem Row.mend_eq_mendFast : @Row.mend = @Row.mendFast := by
  funext row
  suffices h :
    ∀ len (r : Row),
      (List.range len).foldl (fun r x => r.mendAt x) r =
        Nat.fold len (fun x _ r => r.mendAtFast x) r
    from h row.size row
  intro len
  induction len with
  | zero =>
    intro r; simp
  | succ len ih =>
    intro r
    rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]
    simp [Row.mendAt_eq_mendAtFast]

structure Ring where
  data : Array Row := #[]
  start : Nat := 0
  ends : Array End := #[]
  deriving Repr, Inhabited

@[expose]
def sbCap : Nat := 10000

def Ring.toList (r : Ring) : List Row :=
  (r.data.toList.drop r.start) ++ (r.data.toList.take r.start)

def Ring.endsArr (r : Ring) : Array End :=
  if r.ends.size = r.data.size then r.ends else Array.replicate r.data.size End.hard

def Ring.endsList (r : Ring) : List End :=
  (r.endsArr.toList.drop r.start) ++ (r.endsArr.toList.take r.start)

private def Ring.push (r : Ring) (row : Row) (e : End) : Ring :=
  if r.data.size < sbCap then
    if r.start = 0 then
      { r with
        data := r.data.push row, ends := r.endsArr.push e }
    else { data := r.toList.toArray.push row, start := 0, ends := (r.endsList ++ [e]).toArray }
  else
    let start := if r.start < r.data.size then r.start else 0
    { data := r.data.setIfInBounds start row, start := (start + 1) % sbCap,
      ends := r.endsArr.setIfInBounds start e }

private def Ring.pushFast (r : Ring) (row : Row) (e : End) : Ring :=
  match r with
  | { data, start, ends } =>
    let ends := if ends.size = data.size then ends else Array.replicate data.size End.hard
    if data.size < sbCap then
      if start = 0 then { data := data.push row, start, ends := ends.push e }
      else
        { data := ((data.toList.drop start) ++ (data.toList.take start)).toArray.push row,
          start := 0, ends := ((ends.toList.drop start ++ ends.toList.take start) ++ [e]).toArray }
    else
      let start := if start < data.size then start else 0
      { data := data.setIfInBounds start row, start := (start + 1) % sbCap,
        ends := ends.setIfInBounds start e }

private theorem Ring.push_eq_pushFast : @Ring.push = @Ring.pushFast := by
  funext r row e
  cases r
  rfl

attribute [local csimp] Ring.push_eq_pushFast

private def Ring.pushAll (r : Ring) (rows : List (Row × End)) : Ring :=
  rows.foldl (fun r p => r.push p.1 p.2) r

private def Ring.newestAt (r : Ring) : Nat :=
  if 0 < r.start ∧ r.start < r.data.size then r.start - 1 else r.data.size - 1

private def Ring.hardenNewest (r : Ring) : Ring :=
  { r with ends := r.endsArr.setIfInBounds r.newestAt .hard }

private def Ring.newestPadded (r : Ring) : Bool :=
  r.ends.size == r.data.size && r.ends.getD r.newestAt .hard == .padded

private def Ring.softenNewest (r : Ring) (on : Bool) : Ring :=
  { r with ends := if on then r.ends.setIfInBounds r.newestAt .soft else r.ends }

private def Ring.size (r : Ring) : Nat := r.data.size

structure CsiState where
  priv : UInt8 := 0
  params : Array (Nat × Bool) := #[]
  cur : Nat := 0
  curSub : Bool := false
  haveCur : Bool := false
  inter : UInt8 := 0
  ignore : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive PState where
  | ground
  | esc
  | escInter (b : UInt8)
  | csi (s : CsiState)
  | osc (acc : Array UInt8) (esc : Bool)
  | str (sos : Bool) (esc : Bool)
  | c1 (inner : PState)
  deriving Repr, DecidableEq, Inhabited

def CsiState.fits (s : CsiState) : Bool :=
  decide (s.params.size ≤ 30) && s.params.toList.all (fun p => decide (p.1 ≤ 65535)) &&
    decide (s.cur ≤ 65535) &&
    (s.haveCur || s.cur == 0)

def PState.fits : PState → Bool
  | .csi s => s.fits
  | .osc acc _ =>
    decide (acc.size ≤ 2048) &&
      acc.toList.all fun b => b != 0x07 && b != 0x1B && b != 0x18 && b != 0x1A
  | .c1 inner => inner.fits
  | .ground | .esc | .escInter _ | .str _ _ => true

structure Begun where
  parser : PState := .ground
  need : Nat := 0
  bits : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Begun.fits (b : Begun) : Bool :=
  b.parser.fits && decide (b.need ≤ 3) && (if b.need == 0 then b.bits == 0 else b.parser == .ground)

structure Cursor where
  x : Nat := 0
  y : Nat := 0
  pending : Bool := false
  armed : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Saved where
  cur : Cursor := {}
  pen : Pen := {}
  origin : Bool := false
  g0Line : Bool := false
  g1Line : Bool := false
  shiftOut : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure VtRec where
  private cols : Nat
  private rows : Nat
  private grid : Array Row
  private cursor : Cursor := {}
  private pen : Pen := {}
  private modes : Modes := {}
  private top : Nat := 0
  private bot : Nat
  private tabs : Array Bool
  private sb : Ring := {}
  private altGrid : Option (Array Row × Saved) := none
  private saved : Saved := {}
  private title : String := ""
  private g0Line : Bool := false
  private g1Line : Bool := false
  private shiftOut : Bool := false
  private pstate : PState := .ground
  private u8need : Nat := 0
  private u8acc : Nat := 0
  private bell : Bool := false
  private last : Option Char := none
  private slots : Slots := {}
  private altKept : Array Row := #[]
  private altSaved : Saved := {}
  private ends : Array End := #[]
  private stashEnds : Array End := #[]
  private keptEnds : Array End := #[]
  private pushed : Nat := 0
  private taken : Nat := 0
  private erased : Nat := 0

abbrev Vt : Type := VtRec

private def defaultTabs (cols : Nat) : Array Bool :=
  ((List.range cols).map (fun i => i % 8 == 0 && i != 0)).toArray

def Vt.init (cols rows : Nat) : Vt :=
  let c := clampDim cols
  let r := clampDim rows
  { cols := c, rows := r, grid := Array.replicate r (blankRow c {}), bot := r - 1,
    tabs := defaultTabs c, altKept := Array.replicate r (blankRow c {}) }

def Vt.colCount (v : Vt) : Nat := v.cols

def Vt.rowCount (v : Vt) : Nat := v.rows

def Vt.cursorPos (v : Vt) : Nat × Nat := (v.cursor.x, v.cursor.y)

def Vt.cursorWaits (v : Vt) : Bool := v.cursor.armed

def Vt.cursorHolds (v : Vt) : Bool := v.cursor.pending

def Vt.inAlt (v : Vt) : Bool := v.altGrid.isSome

def Vt.windowTitle (v : Vt) : String := v.title

def Vt.repeats (v : Vt) : Option Char := v.last

def Vt.atBoundary (v : Vt) : Bool := v.pstate == .ground && v.u8need == 0

def Vt.getModes (v : Vt) : Modes := v.modes

def Vt.getSlots (v : Vt) : Slots := v.slots

def Vt.getPen (v : Vt) : Pen := v.pen

def Vt.scrollback (v : Vt) : List Row := v.sb.toList

def endOf (es : Array End) (rows y : Nat) : End := if y + 1 < rows then es.getD y .hard else .hard

def Vt.rowEnd (v : Vt) (y : Nat) : End := endOf v.ends v.rows y

def Vt.historyEnds (v : Vt) : List End := v.sb.endsList

def Vt.pushes (v : Vt) : Nat := v.pushed

def Vt.takes (v : Vt) : Nat := v.taken

def Vt.erases (v : Vt) : Nat := v.erased

def stick (v : Vt) : Sticky :=
  { rows := v.rows, top := v.top, bot := v.bot, g0 := v.g0Line, g1 := v.g1Line, so := v.shiftOut,
    alt := v.altGrid.isSome }

private def Saved.ref (s : Saved) : Ref.Saved :=
  { x := s.cur.x, y := s.cur.y, pending := s.cur.pending, armed := s.cur.armed, pen := s.pen,
    origin := s.origin, g0 := s.g0Line, g1 := s.g1Line, so := s.shiftOut }

def Vt.savedCursor (v : Vt) : Ref.Saved := v.saved.ref

def Vt.stashedCursor (v : Vt) : Option Ref.Saved := v.altGrid.map (·.2.ref)

private def Vt.dimsOk (cols rows : Nat) : Bool := 1 ≤ cols && cols ≤ 1000 && 1 ≤ rows && rows ≤ 1000

private def Vt.tracked (p : Nat) : Bool := p == 0 || p == 9 || p == 1000 || p == 1002 || p == 1003

def Vt.anchors (top bot y : Nat) (s : Saved) : Bool :=
  s.origin && (y < top && s.cur.y < top || bot < y && bot < s.cur.y)

def Vt.otherOf (altGrid : Option (Array Row × Saved)) (altSaved : Saved) : Saved :=
  match altGrid with
  | none => altSaved
  | some (_, s) => s

def Vt.originRow (top bot y : Nat) (s o : Saved) : Bool :=
  top ≤ y && y ≤ bot || Vt.anchors top bot y s || Vt.anchors top bot y o

private def Vt.decodedOk (cols rows : Nat) (cursor : Cursor) (modes : Modes) (top bot : Nat)
    (sb : Ring) (altGrid : Option (Array Row × Saved)) (saved altSaved : Saved) (slots : Slots) :
    Bool :=
  cursor.x < cols && cursor.y < rows && saved.cur.x < cols && saved.cur.y < rows && top ≤ bot &&
    bot < rows &&
    sb.data.toList.all (·.size ≤ 1000) &&
    (!modes.origin || Vt.originRow top bot cursor.y saved (Vt.otherOf altGrid altSaved)) &&
    (!cursor.pending || cursor.x + 1 == cols) &&
    (!saved.cur.pending || saved.cur.x + 1 == cols) &&
    (top < bot || rows == 1) &&
    altSaved.cur.x < cols &&
    altSaved.cur.y < rows &&
    (!altSaved.cur.pending || altSaved.cur.x + 1 == cols) &&
    Vt.tracked modes.mouse &&
    Vt.tracked slots.x10 &&
    Vt.tracked slots.mouse &&
    (match altGrid with
    | none => true
    | some (_, s) =>
      s.cur.x < cols && s.cur.y < rows && (!s.cur.pending || s.cur.x + 1 == cols) && altSaved == {})

private def Vt.decodedWide (cols : Nat) (g : Array Row) : Bool := g.toList.all (·.size == cols)

private def Vt.decodedRenderable (cols : Nat) (grid : Array Row) (tabs : Array Bool)
    (altGrid : Option (Array Row × Saved)) (altKept : Array Row) : Bool :=
  Vt.decodedWide cols grid && tabs.size == cols &&
    (match altGrid with
    | none => Vt.decodedWide cols altKept
    | some (g, _) => Vt.decodedWide cols g && altKept.isEmpty)

def Vt.repeatable (c : Char) : Bool := decide (Render.Printable c) && charWidth c != 0

private def rowsEnded (g : Array Row) (es : Array End) (rows cols : Nat) (p : Pen) :
    List (Row × End) := (List.range rows).map fun y => (g.getD y (blankRow cols p), endOf es rows y)

private def endsLoaded : List (Row × End) → Bool
  | [] => true
  | [(_, e)] => decide (e = .hard)
  | (row, e) :: next :: rest => decide (Ref.loadedEnd row next.1 e = e) && endsLoaded (next :: rest)

private def Vt.endsJudged (v : Vt) : Bool :=
  match v.altGrid with
  | none =>
    endsLoaded (ended v.sb.toList v.sb.endsList ++ rowsEnded v.grid v.ends v.rows v.cols v.pen) &&
      endsLoaded (rowsEnded v.altKept v.keptEnds v.rows v.cols v.pen)
  | some (g, _) =>
    endsLoaded (rowsEnded v.grid v.ends v.rows v.cols v.pen) &&
      endsLoaded (ended v.sb.toList v.sb.endsList ++ rowsEnded g v.stashEnds v.rows v.cols v.pen)

private def Vt.laidOut (v : Vt) : Bool :=
  v.grid.size == v.rows && v.grid.toList.all Ref.laid &&
    (match v.altGrid with
    | none => v.altKept.size == v.rows && v.altKept.toList.all Ref.laid
    | some (g, _) => g.size == v.rows && g.toList.all Ref.laid) &&
    v.sb.data.toList.all Ref.laid &&
    decide (v.sb.data.size ≤ sbCap) &&
    v.endsJudged

private def Ring.ofEnded (h : List (Row × End)) : Ring :=
  { data := (h.map (·.1)).toArray, ends := (h.map (·.2)).toArray }

private def Vt.region (v : Vt) : Nat × Nat := (min v.top v.bot, min (v.top + 999) v.bot)

private def Cursor.settled (c : Cursor) : Cursor := { c with armed := c.armed && c.pending }

private def Vt.stays (v : Vt) (origin : Bool) (c : Cursor) : Bool :=
  c.pending && c.x + 1 != v.cols || decide (v.cols ≤ c.x) ||
    origin && !(decide (v.region.1 ≤ c.y) && decide (c.y ≤ v.region.2))

private def Vt.relaid (v : Vt) (origin : Bool) (H S : List (Row × End)) (c : Cursor) : Cursor :=
  if v.stays origin c then c.settled
  else
    let p := Ref.fitCursor v.cols H S c.x c.y c.pending
    { x := p.2.1, y := if origin then min (max p.1 v.region.1) v.region.2 else p.1,
      pending := p.2.2, armed := p.2.2 && (c.armed || !c.pending) }

private def Vt.clipped (v : Vt) (origin : Bool) (row : Row) (c : Cursor) : Cursor :=
  if v.stays origin c then c.settled
  else
    let p := Ref.clippedAt row c.x c.pending
    { c with
      x := p.1, pending := p.2, armed := p.2 && (c.armed || !c.pending) }

private def Vt.relayout (v : Vt) : Vt :=
  let H := ended v.sb.toList v.sb.endsList
  let least := min 2 v.cols
  match v.altGrid with
  | none =>
    let S := fun (p : Pen) => rowsEnded v.grid v.ends v.rows v.cols p
    let shown := Ref.mainShown least H (S v.pen)
    let kept := Ref.altRelaid (rowsEnded v.altKept v.keptEnds v.rows v.cols v.pen)
    { v with
      grid := (shown.map (·.1)).toArray, ends := (shown.map (·.2)).toArray,
      sb := Ring.ofEnded (Ref.mainKept sbCap least H (S v.pen)),
      cursor := v.relaid v.modes.origin H (S v.pen) v.cursor,
      saved := { v.saved with cur := v.relaid false H (S v.saved.pen) v.saved.cur },
      altKept := (kept.map (·.1)).toArray, keptEnds := (kept.map (·.2)).toArray,
      altSaved :=
        { v.altSaved with
          cur :=
            v.clipped false (v.altKept.getD v.altSaved.cur.y (blankRow v.cols v.altSaved.pen))
              v.altSaved.cur } }
  | some (g, s) =>
    let S := fun (p : Pen) => rowsEnded g v.stashEnds v.rows v.cols p
    let shown := Ref.altRelaid (rowsEnded v.grid v.ends v.rows v.cols v.pen)
    let stash := Ref.mainShown least H (S v.pen)
    { v with
      grid := (shown.map (·.1)).toArray, ends := (shown.map (·.2)).toArray,
      cursor := v.clipped v.modes.origin (v.grid.getD v.cursor.y (blankRow v.cols v.pen)) v.cursor,
      saved :=
        { v.saved with
          cur :=
            v.clipped false (v.grid.getD v.saved.cur.y (blankRow v.cols v.saved.pen)) v.saved.cur },
      altGrid :=
        some ((stash.map (·.1)).toArray, { s with cur := v.relaid false H (S s.pen) s.cur }),
      stashEnds := (stash.map (·.2)).toArray,
      sb := Ring.ofEnded (Ref.mainKept sbCap least H (S v.pen)) }

private def Vt.settleCursors (v : Vt) : Vt :=
  { v with
    cursor := v.cursor.settled, saved := { v.saved with cur := v.saved.cur.settled },
    altSaved := { v.altSaved with cur := v.altSaved.cur.settled },
    altGrid := v.altGrid.map fun gs => (gs.1, { gs.2 with cur := gs.2.cur.settled }) }

def Vt.fit (v : Vt) : Vt := if v.laidOut then v.settleCursors else v.relayout

private def Vt.fitWithin (v : Vt) (_ : Vt.dimsOk v.cols v.rows = true) : Vt := v.fit

private def Vt.titled (t : String) : Bool :=
  decide (t.utf8ByteSize ≤ Ref.titleCap) && t.toList.all fun c => !Ref.titleStop c

private def Vt.confine (v : Vt) : Vt :=
  { v with
    cursor :=
      (if
            v.modes.origin &&
              !Vt.originRow v.top v.bot v.cursor.y v.saved (Vt.otherOf v.altGrid v.altSaved) then
          { v.cursor with y := min (max v.cursor.y v.top) v.bot }
        else v.cursor).settled,
    saved := { v.saved with cur := v.saved.cur.settled },
    altSaved := { v.altSaved with cur := v.altSaved.cur.settled },
    altGrid := v.altGrid.map fun gs => (gs.1, { gs.2 with cur := gs.2.cur.settled }) }

private def Vt.ofDecoded (cols rows : Nat) (grid : Array Row) (cursor : Cursor) (pen : Pen)
    (modes : Modes) (top bot : Nat) (tabs : Array Bool) (sb : Ring)
    (altGrid : Option (Array Row × Saved)) (saved : Saved) (title : String)
    (g0Line g1Line shiftOut bell : Bool) (last : Option Char) (slots : Slots) (altKept : Array Row)
    (altSaved : Saved) (ends stashEnds keptEnds : Array End) (pushed taken erased : Nat) :
    Option Vt :=
  if h : Vt.dimsOk cols rows = true then
    let v :=
      (Vt.fitWithin
          { cols, rows, grid, cursor, pen, modes, top, bot, tabs, sb, altGrid, saved, title, g0Line,
            g1Line, shiftOut, bell, last := last.filter Vt.repeatable, slots, altKept, altSaved,
            pstate := .ground, u8need := 0, u8acc := 0, ends, stashEnds, keptEnds, pushed, taken,
            erased }
          h).confine
    if
        Vt.titled title &&
          (Vt.decodedOk v.cols v.rows v.cursor v.modes v.top v.bot v.sb v.altGrid v.saved v.altSaved
              v.slots &&
            Vt.decodedRenderable v.cols v.grid v.tabs v.altGrid v.altKept) then
      some v
    else none
  else none

def Vt.quiesce (v : Vt) :
    Vt := { v with
    pstate := .ground, u8need := 0, u8acc := 0 }

def Vt.begun (v : Vt) : Begun := { parser := v.pstate, need := v.u8need, bits := v.u8acc }

def Vt.recall (v : Vt) (b : Begun) : Option Vt :=
  if b.fits then
    some
      { v with
        pstate := b.parser, u8need := b.need, u8acc := b.bits }
  else none

def Vt.Decodable (v : Vt) : Prop :=
  Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid v.saved
        v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved v.ends
        v.stashEnds v.keptEnds v.pushed v.taken v.erased =
      some v.quiesce ∧
    v.begun.fits = true

def Vt.getRow (v : Vt) (y : Nat) : Row := v.grid.getD y (blankRow v.cols v.pen)

private def Vt.putCell (v : Vt) (x y : Nat) (c : Cell) : Vt :=
  { v with grid := v.grid.modify y (·.setIfInBounds x c) }

def Vt.getCell (v : Vt) (x y : Nat) : Cell := (v.getRow y).getD x default

private def Vt.mendRow (v : Vt) (x y : Nat) : Vt :=
  { v with grid := v.grid.modify y (·.mendNear x) }

@[noinline]
private def putAt (g : Array Row) (x y : Nat) (c : Cell) : Array Row :=
  g.modify y (·.setIfInBounds x c)

private def Vt.putCellFast (v : Vt) (x y : Nat) (c : Cell) : Vt :=
  { v with grid := putAt v.grid x y c }

private theorem Vt.putCell_eq_fast : @Vt.putCell = @Vt.putCellFast := rfl

attribute [local csimp] Vt.putCell_eq_fast

@[noinline]
private def mendAt (g : Array Row) (x y : Nat) : Array Row := g.modify y (·.mendNear x)

private def Vt.mendRowFast (v : Vt) (x y : Nat) : Vt := { v with grid := mendAt v.grid x y }

private theorem Vt.mendRow_eq_fast : @Vt.mendRow = @Vt.mendRowFast := rfl

attribute [local csimp] Vt.mendRow_eq_fast

private def endsBy (rows : Nat) (f : Nat → End) : Array End :=
  Array.ofFn (n := rows) fun y => f y.val

private def setEndAt (es : Array End) (y : Nat) (e : End) : Array End :=
  if y < es.size then es.setIfInBounds y e
  else (es ++ Array.replicate (y - es.size) End.hard).push e

private def Vt.setEnd (v : Vt) (y : Nat) (e : End) : Vt := { v with ends := setEndAt v.ends y e }

private def Vt.unpadAbove (v : Vt) (y : Nat) (on : Bool := true) : Vt :=
  { v with
    ends :=
      if
          on && y != 0 && v.rowEnd (y - 1) == .padded &&
            !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) then
        setEndAt v.ends (y - 1) .soft
      else v.ends,
    sb :=
      v.sb.softenNewest
        (on && y == 0 && v.altGrid.isNone && v.sb.newestPadded &&
          !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0)) }

private def Vt.unpadAboveFast (v : Vt) (y : Nat) (on : Bool := true) : Vt :=
  if on then
    if y == 0 then
      if
          v.altGrid.isNone && v.sb.newestPadded &&
            !Ref.padsBefore (v.sb.data.getD v.sb.newestAt #[]) (v.getRow 0) then
        { v with sb := v.sb.softenNewest true }
      else v
    else
      if v.rowEnd (y - 1) == .padded && !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) then
        { v with ends := setEndAt v.ends (y - 1) .soft }
      else v
  else v

private theorem Vt.unpadAbove_eq_fast : @Vt.unpadAbove = @Vt.unpadAboveFast := by
  funext v y on
  unfold Vt.unpadAbove Vt.unpadAboveFast
  cases on
  · simp [Ring.softenNewest]
  · by_cases hy : y = 0
    · subst hy
      simp only [Bool.true_and, bne_self_eq_false, Bool.false_and, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true]
      split
      · rename_i h; simp only [h]
      · rename_i h
        simp only [Bool.not_eq_true] at h
        simp only [h, Ring.softenNewest, Bool.false_eq_true, ↓reduceIte]
    · have hb : (y == 0) = false := by simpa using hy
      have hn : (y != 0) = true := by simpa using hy
      simp only [hb, hn, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Ring.softenNewest]
      split <;> rfl

attribute [local csimp] Vt.unpadAbove_eq_fast

private def Vt.scrollUpPush (v : Vt) (top bot : Nat) (allowSb : Bool) (e : End) : Vt :=
  let evicted := v.getRow top
  let g :=
    (List.range (bot - top)).foldl (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
      v.grid
  let g := g.setIfInBounds bot (blankRow v.cols v.pen)
  let w : Vt :=
    { v with
      grid := g,
      ends :=
        endsBy v.rows fun y =>
          if top ≤ y ∧ y < bot then
            if y + 1 < bot then v.rowEnd (y + 1)
            else if allowSb then Ref.unpadded (v.rowEnd bot) else .hard
          else if y = bot then .hard else v.rowEnd y,
      sb := if top == 0 && v.altGrid.isNone && allowSb then v.sb.push evicted e else v.sb,
      pushed := if top == 0 && v.altGrid.isNone && allowSb then v.pushed + 1 else v.pushed }
  w.unpadAbove top (!(top == 0 && allowSb))

@[noinline]
private def Vt.scrolled (v : Vt) (g : Array Row) (ends : Array End) (into : Bool) (evicted : Row)
    (e : End) : Vt :=
  let sb := v.sb
  let w : Vt :=
    { v with
      grid := g, ends, sb := {} }
  { w with
    sb := if into then sb.push evicted e else sb,
    pushed := if into then w.pushed + 1 else w.pushed }

private def Vt.scrollUpPushFast (v : Vt) (top bot : Nat) (allowSb : Bool) (e : End) : Vt :=
  let evicted := v.getRow top
  let g :=
    (List.range (bot - top)).foldl (fun g i => g.setIfInBounds (top + i) (v.getRow (top + i + 1)))
      v.grid
  let g := g.setIfInBounds bot (blankRow v.cols v.pen)
  let ends :=
    endsBy v.rows fun y =>
      if top ≤ y ∧ y < bot then
        if y + 1 < bot then v.rowEnd (y + 1)
        else if allowSb then Ref.unpadded (v.rowEnd bot) else .hard
      else if y = bot then .hard else v.rowEnd y
  (v.scrolled g ends (top == 0 && v.altGrid.isNone && allowSb) evicted e).unpadAbove top
    (!(top == 0 && allowSb))

private theorem Vt.scrollUpPush_eq_fast : @Vt.scrollUpPush = @Vt.scrollUpPushFast := by
  funext v top bot allowSb e
  rfl

attribute [local csimp] Vt.scrollUpPush_eq_fast

private def Vt.scrollUpIn (v : Vt) (top bot : Nat) (allowSb : Bool) : Vt :=
  v.scrollUpPush top bot allowSb (v.rowEnd top)

private def Vt.scrollDownIn (v : Vt) (top bot : Nat) : Vt :=
  let g :=
    (List.range (bot - top)).foldl (fun g i => g.setIfInBounds (bot - i) (v.getRow (bot - i - 1)))
      v.grid
  let g := g.setIfInBounds top (blankRow v.cols v.pen)
  { v with
    grid := g,
    ends :=
      endsBy v.rows fun y =>
        if top < y ∧ y < bot then v.rowEnd (y - 1)
        else
          if top ≤ y ∧ y ≤ bot then .hard
          else if y + 1 = top then Ref.unpadded (v.rowEnd y) else v.rowEnd y,
    sb := v.sb.softenNewest (top == 0 && v.altGrid.isNone && v.sb.newestPadded) }

private def Vt.scrollUp (v : Vt) : Vt := v.scrollUpIn v.top v.bot true

private def Vt.scrollDown (v : Vt) : Vt := v.scrollDownIn v.top v.bot

def Vt.repeatAtMost (v : Vt) (cap count : Nat) (f : Vt → Vt) : Vt :=
  (List.range (min count cap)).foldl (fun w _ => f w) v

private def Vt.clearPending (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        pending := false, armed := false } }

private def Vt.moveTo (v : Vt) (x y : Nat) : Vt :=
  let lo := if v.modes.origin then v.top else 0
  let hi := if v.modes.origin then v.bot else v.rows - 1
  { v with cursor := { x := min x (v.cols - 1), y := min (lo + y) hi, pending := false } }

private def Vt.moveRel (v : Vt) (dx dy : Int) : Vt :=
  let nx := (Int.ofNat v.cursor.x + dx).toNat
  let ny := (Int.ofNat v.cursor.y + dy).toNat
  let lo := if v.cursor.y ≥ v.top then v.top else 0
  let hi := if v.cursor.y ≤ v.bot then v.bot else v.rows - 1
  { v with cursor := { x := min nx (v.cols - 1), y := min (max ny lo) hi, pending := false } }

private def Vt.lineFeed (v : Vt) : Vt :=
  let v := v.clearPending
  if v.cursor.y == v.bot then v.scrollUp
  else
    if v.cursor.y + 1 < v.rows then { v with cursor := { v.cursor with y := v.cursor.y + 1 } }
    else v

@[noinline]
private def Vt.rowDown (v : Vt) : Vt := { v with cursor := { v.cursor with y := v.cursor.y + 1 } }

private def Vt.lineFeedFast (v : Vt) : Vt :=
  let v := v.clearPending
  if v.cursor.y == v.bot then v.scrollUp else if v.cursor.y + 1 < v.rows then v.rowDown else v

private theorem Vt.lineFeed_eq_fast : @Vt.lineFeed = @Vt.lineFeedFast := rfl

attribute [local csimp] Vt.lineFeed_eq_fast

private def Vt.reverseIndex (v : Vt) : Vt :=
  let v := v.clearPending
  if v.cursor.y == v.top then v.scrollDown
  else { v with cursor := { v.cursor with y := v.cursor.y - 1 } }

private def Vt.carriageReturn (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := 0, pending := false, armed := false } }

private def Vt.setCol (v : Vt) (x : Nat) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := min x (v.cols - 1), pending := false, armed := false } }

private def Vt.backspace (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := v.cursor.x - 1, pending := false, armed := false } }

private def nextTabStop (tabs : Array Bool) (cols i : Nat) : Nat :=
  if i + 1 < cols then if tabs.getD i false then i else nextTabStop tabs cols (i + 1) else cols - 1
termination_by cols - i

private def Vt.tab (v : Vt) : Vt :=
  { v with
    cursor := { v.cursor with x := min (nextTabStop v.tabs v.cols (v.cursor.x + 1)) (v.cols - 1) } }

private def prevTabStop (tabs : Array Bool) : Nat → Nat
  | 0 => 0
  | x + 1 => if tabs.getD x false then x else prevTabStop tabs x

private def Vt.backTab (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := min (prevTabStop v.tabs v.cursor.x) (v.cols - 1), pending := false, armed := false } }

private def Vt.cursorSaved (v : Vt) : Saved :=
  { cur := v.cursor, pen := v.pen, origin := v.modes.origin, g0Line := v.g0Line, g1Line := v.g1Line,
    shiftOut := v.shiftOut }

private def Vt.saveCursor (v : Vt) : Vt := { v with saved := v.cursorSaved }

private def Vt.restoreFrom (v : Vt) (s : Saved) : Vt :=
  { v with
    cursor := s.cur, pen := s.pen, modes := { v.modes with origin := s.origin }, g0Line := s.g0Line,
    g1Line := s.g1Line, shiftOut := s.shiftOut }

private def Vt.restoreCursor (v : Vt) : Vt := v.restoreFrom v.saved

private def Vt.wrapEnding (v : Vt) (e : End) : Vt :=
  if v.cursor.y == v.bot then
    if v.top < v.bot then (v.carriageReturn.lineFeed).setEnd (v.bot - 1) e
    else v.carriageReturn.scrollUpPush v.top v.bot true e
  else
    if v.cursor.y + 1 < v.rows then (v.carriageReturn.lineFeed).setEnd v.cursor.y e
    else v.carriageReturn.lineFeed

private def Vt.printWrap (v : Vt) : Vt :=
  if v.cursor.armed then if v.modes.wrap then v.wrapEnding .soft else v else v.clearPending

private def Vt.wrapEarly (v : Vt) (p : Pen) : Vt :=
  (((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y).unpadAbove
        v.cursor.y).wrapEnding
    .padded

private def Vt.printWideWrap (v : Vt) (w : Nat) : Vt :=
  if w == 2 && 2 ≤ v.cols && v.cursor.x + 1 ≥ v.cols && v.modes.wrap then v.wrapEarly v.pen else v

@[inline]
private def Vt.printEnds (v : Vt) (w : Nat) : Vt :=
  { v with
    ends :=
      if (v.modes.insert || v.cursor.x + w ≥ v.cols) && v.rowEnd v.cursor.y == .padded then
        setEndAt v.ends v.cursor.y .soft
      else v.ends }

private def Vt.printShift (v : Vt) (w : Nat) : Vt :=
  if v.modes.insert then
    let x := v.cursor.x
    let row := v.getRow v.cursor.y
    let shifted :=
      (List.range (v.cols - x - w)).foldl
        (fun (r : Row) iRev =>
          let i := v.cols - 1 - iRev
          r.setIfInBounds i (row.getD (i - w) default))
        row
    { v with grid := v.grid.setIfInBounds v.cursor.y shifted.mend }
  else v

private def Vt.printPut (v : Vt) (ch : Char) (w : Nat) : Vt :=
  let x := v.cursor.x
  let y := v.cursor.y
  if w == 2 && x + 1 ≥ v.cols then
    (v.putCell x y { base := ' ', marks := [], width := 1, pen := v.pen }).mendRow x y
  else
    let v' := v.putCell x y { base := ch, marks := [], width := w, pen := v.pen }
    if w == 2 then
      (v'.putCell (x + 1) y { base := ' ', marks := [], width := 0, pen := v.pen }).mendRow x y
    else v'.mendRow x y

private def Vt.printAdvance (v : Vt) (w : Nat) : Vt :=
  let nx := v.cursor.x + w
  if nx ≥ v.cols then
    { v with
      cursor :=
        { v.cursor with
          x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed },
      ends := (v.printEnds w).ends }
  else
    { v with
      cursor :=
        { v.cursor with
          x := nx, pending := false, armed := false },
      ends := (v.printEnds w).ends }

@[noinline]
private def Vt.printEndsFast (v : Vt) (w : Nat) : Vt :=
  if (v.modes.insert || v.cursor.x + w ≥ v.cols) && v.rowEnd v.cursor.y == .padded then
    { v with ends := setEndAt v.ends v.cursor.y .soft }
  else v

private theorem Vt.printEnds_eq_fast (v : Vt) (w : Nat) : v.printEnds w = v.printEndsFast w := by
  unfold Vt.printEnds Vt.printEndsFast
  split <;> rfl

private def Vt.printAdvanceFast (v : Vt) (w : Nat) : Vt :=
  let v := v.printEndsFast w
  if v.cursor.x + w ≥ v.cols then
    { v with
      cursor :=
        { v.cursor with
          x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed } }
  else
    { v with
      cursor :=
        { v.cursor with
          x := v.cursor.x + w, pending := false, armed := false } }

private theorem Vt.printAdvance_eq_fast : @Vt.printAdvance = @Vt.printAdvanceFast := by
  funext v w
  unfold Vt.printAdvance Vt.printAdvanceFast
  rw [← Vt.printEnds_eq_fast]
  rfl

attribute [local csimp] Vt.printAdvance_eq_fast

private def Vt.printChar (v : Vt) (ch : Char) : Char :=
  printableChar
    (if (v.shiftOut && v.g1Line) || (!v.shiftOut && v.g0Line) then Ref.decGraphic ch else ch)

private def Vt.markCol (v : Vt) : Nat :=
  let cx0 := if v.cursor.pending then v.cursor.x else v.cursor.x - 1
  if (v.getCell cx0 v.cursor.y).width == 0 && cx0 != 0 then cx0 - 1 else cx0

private def Vt.joinsFlag (v : Vt) (c : Char) : Bool :=
  let g := v.getCell v.markCol v.cursor.y
  Ref.regional c && (v.cursor.pending || v.cursor.x != 0) && Ref.regional g.base && g.marks.isEmpty

private def Vt.widens (v : Vt) (c : Char) : Bool :=
  let g := v.getCell v.markCol v.cursor.y
  g.marks.length < 8 && g.width == 1 && Ref.glyphWidth g.base (g.marks ++ [c]) == 2

private def Vt.printMark (v : Vt) (ch : Char) : Vt :=
  let cx := v.markCol
  let cell := v.getCell cx v.cursor.y
  if cell.marks.length ≥ 8 then v
  else
    let u :=
      (v.putCell cx v.cursor.y { cell with marks := cell.marks ++ [ch] }).mendRow cx v.cursor.y
    { u with
      ends :=
        if cx + 1 ≥ v.cols && v.rowEnd v.cursor.y == .padded then setEndAt v.ends v.cursor.y .soft
        else v.ends }

private def Vt.layWide (v : Vt) (g : Cell) : Vt :=
  let x := v.cursor.x
  let y := v.cursor.y
  let u := ((v.putCell x y g).putCell (x + 1) y (Cell.shadow g)).mendRow x y
  let u : Vt :=
    if x + 2 ≥ v.cols then
      { u with
        cursor :=
          { u.cursor with
            x := v.cols - 1, pending := true, armed := v.modes.wrap || v.cursor.armed },
        ends := if v.rowEnd y == .padded then setEndAt v.ends y .soft else v.ends }
    else
      { u with
        cursor :=
          { u.cursor with
            x := x + 2, pending := false, armed := false } }
  u.unpadAbove y

private def Vt.printWiden (v : Vt) (c : Char) : Vt :=
  let t := v.markCol
  let cell := v.getCell t v.cursor.y
  let g : Cell :=
    { cell with
      marks := cell.marks ++ [c], width := 2 }
  let w : Vt :=
    { v with
      cursor :=
        { v.cursor with
          x := t, pending := false, armed := false } }
  if t + 1 < v.cols then w.layWide g
  else if 2 ≤ v.cols && v.modes.wrap then (w.wrapEarly g.pen).layWide g else v

private def Vt.print (v : Vt) (ch : Char) : Vt :=
  let c := v.printChar ch
  let w := charWidth c
  if w == 0 || v.joinsFlag c then
    let v := if v.widens c then v.printWiden c else v.printMark c
    if isFormatter c.toNat then { v with last := none } else v
  else
    let r := printableChar ch
    let u := ((((v.printWrap).printWideWrap w).printShift w).printPut c w).printAdvance w
    { u.unpadAbove u.cursor.y with last := if Vt.repeatable r then some r else none }

private def Vt.eraseRowSpan (v : Vt) (y from_ to_ : Nat) : Vt :=
  let blank := Cell.erased v.pen
  let w : Vt :=
    { v with
      grid :=
        v.grid.modify y fun row =>
          ((List.range (to_ - from_)).foldl (fun (r : Row) i => r.setIfInBounds (from_ + i) blank)
              row).mend,
      ends := if from_ ≤ v.cols - 1 ∧ v.cols - 1 < to_ then setEndAt v.ends y .hard else v.ends }
  w.unpadAbove y

private def Vt.eraseLine (v : Vt) (mode : Nat) : Vt :=
  match mode with
  | 0 => v.eraseRowSpan v.cursor.y v.cursor.x v.cols
  | 1 => v.eraseRowSpan v.cursor.y 0 (v.cursor.x + 1)
  | 2 => v.eraseRowSpan v.cursor.y 0 v.cols
  | _ => v

private def Vt.eraseScreen (v : Vt) (mode : Nat) : Vt :=
  match mode with
  | 0 =>
    let v := v.eraseLine 0
    (List.range (v.rows - v.cursor.y - 1)).foldl
      (fun v' i => v'.eraseRowSpan (v.cursor.y + 1 + i) 0 v'.cols) v
  | 1 =>
    let v := v.eraseLine 1
    (List.range v.cursor.y).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) v
  | 2 => (List.range v.rows).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) v
  | 3 =>
    { v with
      sb := {}, erased := v.erased + 1 }
  | _ => v

private def Vt.insertLines (v : Vt) (n : Nat) : Vt :=
  if v.cursor.y < v.top || v.cursor.y > v.bot then v
  else (v.repeatAtMost (v.bot - v.cursor.y + 1) n (·.scrollDownIn v.cursor.y v.bot)).carriageReturn

private def Vt.deleteLines (v : Vt) (n : Nat) : Vt :=
  if v.cursor.y < v.top || v.cursor.y > v.bot then v
  else
    (v.repeatAtMost (v.bot - v.cursor.y + 1) n (·.scrollUpIn v.cursor.y v.bot false)).carriageReturn

private def Vt.deleteChars (v : Vt) (n : Nat) : Vt :=
  let x := v.cursor.x
  let y := v.cursor.y
  let n := min n (v.cols - x)
  let row := v.getRow y
  let row :=
    (List.range (v.cols - x)).foldl
      (fun (r : Row) i =>
        let src := x + i + n
        r.setIfInBounds (x + i) (if src < v.cols then row.getD src default else Cell.erased v.pen))
      row
  let w : Vt :=
    { v with
      grid := v.grid.setIfInBounds y row.mend, ends := setEndAt v.ends y .hard }
  w.unpadAbove y

private def Vt.insertChars (v : Vt) (n : Nat) : Vt :=
  let x := v.cursor.x
  let y := v.cursor.y
  let n := min n (v.cols - x)
  let row := v.getRow y
  let row :=
    (List.range (v.cols - x)).foldl
      (fun (r : Row) iRev =>
        let i := v.cols - 1 - iRev
        r.setIfInBounds i (if i ≥ x + n then row.getD (i - n) default else Cell.erased v.pen))
      row
  let w : Vt :=
    { v with
      grid := v.grid.setIfInBounds y row.mend,
      ends :=
        if v.cols ≤ x + n then setEndAt v.ends y .hard
        else if v.rowEnd y = .padded then setEndAt v.ends y .soft else v.ends }
  w.unpadAbove y

private def Vt.eraseChars (v : Vt) (n : Nat) : Vt :=
  v.eraseRowSpan v.cursor.y v.cursor.x (min (v.cursor.x + n) v.cols)

private def color256 (n : Nat) : Color := .idx (UInt8.ofNat (min n 255))

private def Vt.sgrAttr (p : Pen) (n : Nat) : Pen :=
  if n == 0 then {}
  else
    if n == 1 then { p with bold := true }
    else
      if n == 2 then { p with dim := true }
      else
        if n == 3 then { p with italic := true }
        else
          if n == 4 then { p with underline := true }
          else
            if n == 5 || n == 6 then { p with blink := true }
            else
              if n == 7 then { p with reverse := true }
              else
                if n == 8 then { p with conceal := true }
                else
                  if n == 9 then { p with strike := true }
                  else
                    if n == 21 then { p with doubleUnderline := true }
                    else
                      if n == 22 then
                        { p with
                          bold := false, dim := false }
                      else
                        if n == 23 then { p with italic := false }
                        else
                          if n == 24 then
                            { p with
                              underline := false, doubleUnderline := false }
                          else
                            if n == 25 then { p with blink := false }
                            else
                              if n == 27 then { p with reverse := false }
                              else
                                if n == 28 then { p with conceal := false }
                                else
                                  if n == 29 then { p with strike := false }
                                  else
                                    if 30 ≤ n && n ≤ 37 then
                                      { p with fg := .idx (UInt8.ofNat (n - 30)) }
                                    else
                                      if n == 39 then { p with fg := .default }
                                      else
                                        if 40 ≤ n && n ≤ 47 then
                                          { p with bg := .idx (UInt8.ofNat (n - 40)) }
                                        else
                                          if n == 49 then { p with bg := .default }
                                          else
                                            if 90 ≤ n && n ≤ 97 then
                                              { p with fg := .idx (UInt8.ofNat (n - 90 + 8)) }
                                            else
                                              if 100 ≤ n && n ≤ 107 then
                                                { p with bg := .idx (UInt8.ofNat (n - 100 + 8)) }
                                              else p

private def Vt.sgrSub (p : Pen) (n k : Nat) : Pen :=
  if n == 4 then
    if k == 0 then
      { p with
        underline := false, doubleUnderline := false }
    else
      if k == 2 then
        { p with
          underline := false, doubleUnderline := true }
      else
        if k ≤ 5 then
          { p with
            underline := true, doubleUnderline := false }
        else p
  else p

private def Vt.applySgr (v : Vt) (params : List (Nat × Bool)) : Vt :=
  let rec go (p : Pen) : List (Nat × Bool) → Pen
    | [] => p
    | (_, true) :: rest => go p rest
    | (n, false) :: rest =>
      if n == 38 || n == 48 || n == 58 then
        let set := fun (c : Color) =>
          if n == 38 then { p with fg := c } else if n == 48 then { p with bg := c } else p
        match rest with
        | (5, true) :: (idx, true) :: r | (5, false) :: (idx, _) :: r => go (set (color256 idx)) r
        | (2, _) :: (_, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, false) :: (r1, _) :: (g1, _) :: (b1, _) :: r =>
          let c :=
            Color.rgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
              (UInt8.ofNat (min b1 255))
          go (set c) r
        | r =>
          if n == 58 then go p r
          else
            match r with
            | (2, _) :: r' | (5, true) :: r' => go p r'
            | _ => p
      else
        go
          (match rest with
          | (k, true) :: _ => Vt.sgrSub p n k
          | _ => Vt.sgrAttr p n)
          rest
  let ps := if params.isEmpty then [(0, false)] else params
  { v with pen := go v.pen ps }

private def Vt.toAlt (v : Vt) : Vt :=
  if v.altGrid.isSome then v
  else
    { v with
      altGrid := some (v.grid, v.saved), grid := v.altKept, saved := v.altSaved, altKept := #[],
      altSaved := {}, stashEnds := v.ends, ends := v.keptEnds, keptEnds := #[] }

private def Vt.toMain (v : Vt) : Vt :=
  match v.altGrid with
  | none => v
  | some (g, s) =>
    { v with
      altGrid := none, grid := g, saved := s, altKept := v.grid, altSaved := v.saved,
      ends := v.stashEnds, keptEnds := v.ends, stashEnds := #[] }

private def Vt.cleared (v : Vt) : Vt :=
  { v with
    grid := Array.replicate v.rows (blankRow v.cols v.pen),
    cursor :=
      { v.cursor with
        pending := false, armed := false },
    ends := #[] }

private def Vt.enterAlt (v : Vt) : Vt := v.saveCursor.toAlt.cleared

private def Vt.leaveAltClear (v : Vt) : Vt :=
  if v.altGrid.isSome then v.cleared.toMain else v.toMain

private def Vt.leaveAlt (v : Vt) : Vt := v.toMain.restoreCursor

private def resizeRow (row : Row) (cols : Nat) (p : Pen) : Row :=
  Row.mend
    ((Array.range cols).map (fun i => if i < row.size then row.getD i default else Cell.erased p))

private def cellFit (c : Cell) : Cell :=
  let base := printableChar c.base
  let marks := Ref.keptMarks base c.marks
  { base := base, width := if c.width == 0 then 0 else Ref.glyphWidth base marks, marks,
    pen := c.pen }

private def fitRow (row : Row) (cols : Nat) : Row :=
  Row.mend ((Array.range cols).map (fun i => cellFit (row.at i)))

private def Ring.dropNewest (rg : Ring) (p : Nat) : Ring :=
  if p = 0 then rg
  else
    { data := (rg.toList.take (rg.toList.length - p)).toArray,
      ends := (rg.endsList.take (rg.endsList.length - p)).toArray }

private def topRows (g : Array Row) (es : Array End) (rows0 k : Nat) : List (Row × End) :=
  (g.toList.take k).zip ((List.range k).map fun i => endOf es rows0 i)

private def Ring.resized (r : Ring) (c : Nat) (same taken : Bool) : Ring :=
  { r with
    ends :=
      if !same || (taken && (r.data.getD r.newestAt #[]).size != c) then r.hardenNewest.ends
      else r.ends }

private def reshapeEnds (es : Array End) (rows0 : Nat) (backEnds : List End) (k r : Nat)
    (same : Bool) : Array End :=
  if same then
    endsBy r fun j =>
      if j < backEnds.length then backEnds.getD j .hard
      else endOf es rows0 (j - backEnds.length + k)
  else #[]

private def reshape (g : Array Row) (back : List Row) (k r c : Nat) : Array Row :=
  (Array.range r).map fun j =>
    if j < back.length then back.getD j #[]
    else
      if j - back.length + k < g.size then resizeRow (g.getD (j - back.length + k) #[]) c {}
      else blankRow c {}

private def Cursor.refit (cur : Cursor) (c0 c y : Nat) : Cursor :=
  { x := if cur.pending && decide (c0 < c) then min (cur.x + 1) (c - 1) else min cur.x (c - 1), y,
    pending := cur.pending && decide (c ≤ c0), armed := cur.armed && decide (c ≤ c0) }

def Vt.resize (v : Vt) (cols rows : Nat) : Vt :=
  let c := clampDim cols
  let r := clampDim rows
  if c = v.cols ∧ r = v.rows then v
  else
    let H := v.sb.toList
    let p := min (r - v.rows) H.length
    let back := (H.drop (H.length - p)).map (fitRow · c)
    let HE := v.sb.endsList
    let backEnds := (back.zip (HE.drop (HE.length - p))).map fun re => takenEnd c re.1 re.2
    let same := decide (c = v.cols)
    let saved := { v.saved with cur := v.saved.cur.refit v.cols c (min v.saved.cur.y (r - 1)) }
    let tabs := if c = v.cols then v.tabs else defaultTabs c
    let modes := { v.modes with synchronized := false }
    match v.altGrid with
    | none =>
      let k := v.cursor.y + 1 - r
      { v with
        cols := c, rows := r, grid := reshape v.grid back k r c,
        sb := ((v.sb.dropNewest p).pushAll (topRows v.grid v.ends v.rows k)).resized c same (0 < p),
        pushed := v.pushed + k, taken := v.taken + p,
        cursor := v.cursor.refit v.cols c (min v.cursor.y (r - 1) + p), saved, top := 0,
        bot := r - 1, tabs, altKept := reshape v.altKept [] 0 r c,
        altSaved :=
          { v.altSaved with cur := v.altSaved.cur.refit v.cols c (min v.altSaved.cur.y (r - 1)) },
        ends := reshapeEnds v.ends v.rows backEnds k r same,
        keptEnds := reshapeEnds v.keptEnds v.rows [] 0 r same, modes }
    | some (g, s) =>
      let k := s.cur.y + 1 - r
      { v with
        cols := c, rows := r, grid := reshape v.grid [] (v.cursor.y + 1 - r) r c,
        sb := ((v.sb.dropNewest p).pushAll (topRows g v.stashEnds v.rows k)).resized c same (0 < p),
        pushed := v.pushed + (topRows g v.stashEnds v.rows k).length, taken := v.taken + p,
        altGrid :=
          some
            (reshape g back k r c,
              { s with cur := s.cur.refit v.cols c (min s.cur.y (r - 1) + p) }),
        cursor := v.cursor.refit v.cols c (min v.cursor.y (r - 1)), saved, top := 0, bot := r - 1,
        tabs, ends := reshapeEnds v.ends v.rows [] (v.cursor.y + 1 - r) r same,
        stashEnds := reshapeEnds v.stashEnds v.rows backEnds k r same, modes }

private def CsiState.arg (s : CsiState) (i default_ : Nat) : Nat :=
  match (s.params.getD i (0, false)).1 with
  | 0 => default_
  | n => n

private def encodingAfter (e : Encoding) (on : Bool) (old : Encoding) : Encoding :=
  if on then e else if old = e then .none else old

private def Vt.setMode (v : Vt) (priv : Bool) (n : Nat) (on : Bool) : Vt :=
  if priv then
    match n with
    | 1 => { v with modes := { v.modes with appCursor := on } }
    | 5 => { v with modes := { v.modes with reverseVideo := on } }
    | 6 => let v' : Vt := { v with modes := { v.modes with origin := on } }
           v'.moveTo 0 0
    | 7 => { v with modes := { v.modes with wrap := on } }
    | 9 => { v with modes := { v.modes with mouse := if on then 9 else 0 } }
    | 12 => { v with modes := { v.modes with cursorBlink := on } }
    | 25 => { v with modes := { v.modes with cursorVisible := on } }
    | 47 => if on then v.toAlt else v.toMain
    | 66 => { v with modes := { v.modes with appKeypad := on } }
    | 1000 | 1002 | 1003 =>
      { v with modes := { v.modes with mouse := if on then n else 0 } }
    | 1001 => if on then v else { v with modes := { v.modes with mouse := 0 } }
    | 1004 => { v with modes := { v.modes with focusEvents := on } }
    | 1005 =>
      { v with
        modes := { v.modes with mouseEncoding := encodingAfter .utf8 on v.modes.mouseEncoding } }
    | 1006 =>
      { v with
        modes := { v.modes with mouseEncoding := encodingAfter .sgr on v.modes.mouseEncoding } }
    | 1015 =>
      { v with
        modes := { v.modes with mouseEncoding := encodingAfter .urxvt on v.modes.mouseEncoding } }
    | 1016 =>
      { v with
        modes := { v.modes with mouseEncoding := encodingAfter .pixels on v.modes.mouseEncoding } }
    | 1047 => if on then v.toAlt else v.leaveAltClear
    | 1048 => if on then v.saveCursor else v.restoreCursor
    | 1049 => if on then v.enterAlt else v.leaveAlt
    | 2004 => { v with modes := { v.modes with bracketedPaste := on } }
    | 2026 => { v with modes := { v.modes with synchronized := on } }
    | _ => v
  else
    match n with
    | 4 => { v with modes := { v.modes with insert := on } }
    | _ => v

private def Vt.saveMode (v : Vt) (n : Nat) : Vt :=
  { v with slots := Ref.saveSlot v.modes v.slots n }

private def protocolOf (p : Nat) : Nat := if p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003 then p else 0

private def Vt.restoreMode (v : Vt) (n : Nat) : Vt :=
  match n with
  | 1 => v.setMode true 1 v.slots.appCursor
  | 5 => v.setMode true 5 v.slots.reverseVideo
  | 6 => v.setMode true 6 v.slots.origin
  | 7 => v.setMode true 7 v.slots.wrap
  | 12 => v.setMode true 12 v.slots.cursorBlink
  | 25 => v.setMode true 25 v.slots.cursorVisible
  | 66 => v.setMode true 66 v.slots.appKeypad
  | 1004 => v.setMode true 1004 v.slots.focusEvents
  | 2004 => v.setMode true 2004 v.slots.bracketedPaste
  | 9 => { v with modes := { v.modes with mouse := protocolOf v.slots.x10 } }
  | 1000 | 1001 | 1002 | 1003 =>
    { v with modes := { v.modes with mouse := protocolOf v.slots.mouse } }
  | 1005 | 1006 | 1015 | 1016 =>
    { v with modes := { v.modes with mouseEncoding := v.slots.mouseEncoding } }
  | _ => v

private def Vt.setModes (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) : Vt :=
  ps.foldl (fun w p => w.setMode priv p.1 on) v

private def CsiState.takes (s : CsiState) (final : UInt8) : Bool :=
  s.priv == 0 ||
    s.priv == 0x3F &&
      (final == 0x68 || final == 0x6C || final == 0x4A || final == 0x4B || final == 0x72 ||
        final == 0x73)

private def Vt.csiDispatch (v : Vt) (s : CsiState) (final : UInt8) : Vt :=
  if s.ignore || !s.takes final then v
  else
    let a1 := s.arg 0 1
    match final with
    | 0x40 => (v.insertChars a1).clearPending
    | 0x41 => v.moveRel 0 (-(Int.ofNat a1))
    | 0x42 => v.moveRel 0 (Int.ofNat a1)
    | 0x43 => v.moveRel (Int.ofNat a1) 0
    | 0x44 => v.moveRel (-(Int.ofNat a1)) 0
    | 0x45 => (v.moveRel 0 (Int.ofNat a1)).carriageReturn
    | 0x46 => (v.moveRel 0 (-(Int.ofNat a1))).carriageReturn
    | 0x47 => v.setCol (a1 - 1)
    | 0x48 => v.moveTo (s.arg 1 1 - 1) (a1 - 1)
    | 0x49 => v.repeatAtMost v.cols a1 Vt.tab
    | 0x4A =>
      if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending else v.eraseScreen (s.arg 0 0)
    | 0x4B =>
      if s.arg 0 0 ≤ 2 then (v.eraseLine (s.arg 0 0)).clearPending else v.eraseLine (s.arg 0 0)
    | 0x4C => v.insertLines a1
    | 0x4D => v.deleteLines a1
    | 0x50 => (v.deleteChars a1).clearPending
    | 0x53 => v.repeatAtMost (v.bot - v.top + 1) a1 Vt.scrollUp
    | 0x54 => if s.params.size ≤ 1 then v.repeatAtMost (v.bot - v.top + 1) a1 Vt.scrollDown else v
    | 0x58 => (v.eraseChars a1).clearPending
    | 0x5A => v.repeatAtMost v.cols a1 Vt.backTab
    | 0x60 => v.setCol (a1 - 1)
    | 0x61 => v.moveRel (Int.ofNat a1) 0
    | 0x62 =>
      match v.last with
      | some c => v.repeatAtMost (v.cols * v.rows) a1 (·.print c)
      | none => v
    | 0x64 => v.moveTo v.cursor.x (a1 - 1)
    | 0x65 => v.moveRel 0 (Int.ofNat a1)
    | 0x66 => v.moveTo (s.arg 1 1 - 1) (a1 - 1)
    | 0x67 =>
      match s.arg 0 0 with
      | 0 => { v with tabs := v.tabs.setIfInBounds v.cursor.x false }
      | 3 => { v with tabs := Array.replicate v.cols false }
      | _ => v
    | 0x68 => v.setModes (s.priv == 0x3F) s.params.toList true
    | 0x6C => v.setModes (s.priv == 0x3F) s.params.toList false
    | 0x6D => v.applySgr s.params.toList
    | 0x72 =>
      if s.priv == 0x3F then s.params.toList.foldl (fun w p => w.restoreMode p.1) v
      else
        let t := s.arg 0 1 - 1
        let b := min (s.arg 1 v.rows) v.rows - 1
        if t < b && b < v.rows then
          Vt.moveTo
            { v with
              top := t, bot := b }
            0 0
        else v
    | 0x73 =>
      if s.priv == 0x3F then s.params.toList.foldl (fun w p => w.saveMode p.1) v
      else if s.params.isEmpty then v.saveCursor else v
    | 0x75 => v.restoreCursor
    | _ => v

private def csiPush (s : CsiState) (sub : Bool) : CsiState :=
  if s.params.size ≥ 30 then
    { s with
      ignore := true, cur := 0, haveCur := false }
  else
    { s with
      params := s.params.push (min s.cur 65535, s.curSub), cur := 0, curSub := sub,
      haveCur := false }

private def CsiState.close (s : CsiState) : CsiState :=
  if s.haveCur then
    (if s.params.size ≥ 30 then { s with ignore := true }
    else { s with params := s.params.push (min s.cur 65535, s.curSub) })
  else
    match s.params.toList with
    | [] => s
    | _ :: _ => csiPush s false

private def Vt.csiFinish (v : Vt) (s : CsiState) (final : UInt8) : Vt :=
  let s :=
    if s.haveCur then
      (if s.params.size ≥ 30 then { s with ignore := true }
      else { s with params := s.params.push (min s.cur 65535, s.curSub) })
    else
      match s.params.toList with
      | [] => s
      | _ :: _ => csiPush s false
  let v := v.csiDispatch s final
  { v with pstate := .ground }

private def Vt.oscFinish (v : Vt) (acc : Array UInt8) : Vt :=
  let v := { v with pstate := .ground }
  match acc.toList with
  | [0x30] | [0x32] => { v with title := "" }
  | 0x30 :: 0x3B :: text | 0x32 :: 0x3B :: text =>
    match Cut.title text with
    | some title => { v with title }
    | none => v
  | _ => v

private def Vt.ctl (v : Vt) (b : UInt8) : Vt :=
  match b with
  | 0x07 => { v with bell := true }
  | 0x08 => v.backspace
  | 0x09 => v.tab
  | 0x0A | 0x0B | 0x0C => v.lineFeed
  | 0x0D => v.carriageReturn
  | 0x0E => { v with shiftOut := true }
  | 0x0F => { v with shiftOut := false }
  | 0x1A => v.print '\u2426'
  | _ => v

private def Vt.cancel (v : Vt) (b : UInt8) : Vt := Vt.ctl { v with pstate := .ground } b

private def Vt.high (v : Vt) (p : PState) (b : UInt8) : Vt :=
  { v with pstate := if b < 0xA0 then .c1 p else .ground }

private def Vt.acceptChar (v : Vt) (n : Nat) : Vt :=
  if 0x80 ≤ n ∧ n < 0xA0 then v
  else if n.isValidChar then v.print (Char.ofNat n) else v.print '\uFFFD'

private def Vt.stepGround (v : Vt) (b : UInt8) : Vt :=
  if b == 0x1B then { v with pstate := .esc }
  else
    if b < 0x20 then v.ctl b
    else
      if b == 0x7F then v
      else
        if b < 0x80 then v.acceptChar b.toNat
        else
          if v.u8need != 0 then
            let acc := min (v.u8acc * 64 + (b.toNat - 0x80)) 2097151
            if v.u8need == 1 then
              Vt.acceptChar
                { v with
                  u8need := 0, u8acc := 0 }
                acc
            else
              { v with
                u8need := v.u8need - 1, u8acc := acc }
          else
            if b < 0xC2 then v.print '\uFFFD'
            else
              if b < 0xE0 then
                { v with
                  u8need := 1, u8acc := b.toNat - 0xC0 }
              else
                if b < 0xF0 then
                  { v with
                    u8need := 2, u8acc := b.toNat - 0xE0 }
                else
                  if b < 0xF5 then
                    { v with
                      u8need := 3, u8acc := b.toNat - 0xF0 }
                  else v.print '\uFFFD'

@[noinline]
private def Vt.holdUtf8 (v : Vt) (need acc : Nat) :
    Vt := { v with
    u8need := need, u8acc := acc }

private def Vt.stepGroundFast (v : Vt) (b : UInt8) : Vt :=
  if b == 0x1B then { v with pstate := .esc }
  else
    if b < 0x20 then v.ctl b
    else
      if b == 0x7F then v
      else
        if b < 0x80 then v.acceptChar b.toNat
        else
          if v.u8need != 0 then
            let acc := min (v.u8acc * 64 + (b.toNat - 0x80)) 2097151
            if v.u8need == 1 then Vt.acceptChar (v.holdUtf8 0 0) acc
            else v.holdUtf8 (v.u8need - 1) acc
          else
            if b < 0xC2 then v.print '\uFFFD'
            else
              if b < 0xE0 then v.holdUtf8 1 (b.toNat - 0xC0)
              else
                if b < 0xF0 then v.holdUtf8 2 (b.toNat - 0xE0)
                else if b < 0xF5 then v.holdUtf8 3 (b.toNat - 0xF0) else v.print '\uFFFD'

private theorem Vt.stepGround_eq_fast : @Vt.stepGround = @Vt.stepGroundFast := rfl

attribute [local csimp] Vt.stepGround_eq_fast

private def Vt.stepEsc (v : Vt) (b : UInt8) : Vt :=
  let b := fold b
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if 0x80 ≤ b then v.high .esc b
    else
      match b with
      | 0x5B => { v with pstate := .csi {} }
      | 0x5D => { v with pstate := .osc #[] false }
      | 0x50 | 0x5E | 0x5F => { v with pstate := .str false false }
      | 0x58 => { v with pstate := .str true false }
      | 0x37 => { v.saveCursor with pstate := .ground }
      | 0x38 => { v.restoreCursor with pstate := .ground }
      | 0x44 => { v.lineFeed with pstate := .ground }
      | 0x45 => { (v.carriageReturn).lineFeed with pstate := .ground }
      | 0x48 =>
        { v with
          tabs := v.tabs.setIfInBounds v.cursor.x true, pstate := .ground }
      | 0x4D => { v.reverseIndex with pstate := .ground }
      | 0x63 =>
        { Vt.init v.cols v.rows with
          title := v.title, bell := v.bell, pushed := v.pushed, taken := v.taken,
          erased := v.erased + 1 }
      | 0x3D =>
        { v with
          modes := { v.modes with appKeypad := true }, pstate := .ground }
      | 0x3E =>
        { v with
          modes := { v.modes with appKeypad := false }, pstate := .ground }
      | 0x1B | 0x7F => v
      | _ =>
        if b ≥ 0x20 && b ≤ 0x2F then { v with pstate := .escInter b }
        else if b ≥ 0x30 && b ≤ 0x7E then { v with pstate := .ground } else v.ctl b

private def Vt.stepEscInter (v : Vt) (i b : UInt8) : Vt :=
  let b := fold b
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if 0x80 ≤ b then v.high (.escInter i) b
    else
      if b ≥ 0x30 && b ≤ 0x7E then
        let v := { v with pstate := .ground }
        if i == 0x28 then { v with g0Line := b == 0x30 }
        else if i == 0x29 then { v with g1Line := b == 0x30 } else v
      else
        if b == 0x1B then { v with pstate := .esc }
        else
          if b ≥ 0x20 && b ≤ 0x2F then { v with pstate := .escInter 0 }
          else if b < 0x20 then v.ctl b else { v with pstate := .escInter i }

private def CsiState.first (s : CsiState) : Nat :=
  match s.params.toList with
  | p :: _ => p.1
  | [] => if s.haveCur then min s.cur 65535 else 0

private def CsiState.shape (s : CsiState) (final : UInt8) (old : Fin 7) : Fin 7 :=
  if final == 0x71 && s.inter == 0x20 && s.priv == 0 && !s.ignore then
    if h : s.first < 7 then ⟨s.first, h⟩ else if s.first == 7 then 0 else old
  else old

private def CsiState.blink (s : CsiState) (final : UInt8) (old : Bool) : Bool :=
  if final == 0x71 && s.inter == 0x20 && s.priv == 0 && !s.ignore && s.first < 8 then
    s.first != 7 && (s.first == 0 || s.first % 2 == 1)
  else old

private def CsiState.mark (s : CsiState) (b : UInt8) : CsiState :=
  if s.priv == 0 && s.params.isEmpty && !s.haveCur && s.inter == 0 then { s with priv := b }
  else { s with ignore := true }

private def CsiState.withInter (s : CsiState) (b : UInt8) : CsiState :=
  { s with inter := if s.inter == 0 then b else 0xFF }

private def CsiState.late (s : CsiState) : CsiState :=
  if s.inter != 0 then { s with ignore := true } else s

private def Vt.softReset (v : Vt) : Vt :=
  { v with
    modes :=
      { v.modes with
        cursorVisible := true, insert := false, origin := false, appCursor := false,
        appKeypad := false, cursorShape := 0, cursorBlink := false, wrap := true },
    pen := {}, top := 0, bot := v.rows - 1, saved := {}, g0Line := false, g1Line := false,
    shiftOut := false }

private def CsiState.softResets (s : CsiState) (final : UInt8) : Bool :=
  final == 0x70 && s.inter == 0x21 && s.priv == 0 && !s.ignore

private def Vt.csiInterEnd (v : Vt) (s : CsiState) (final : UInt8) : Vt :=
  let s := s.close
  let w : Vt :=
    { v with
      pstate := .ground,
      modes :=
        { v.modes with
          cursorShape := s.shape final v.modes.cursorShape,
          cursorBlink := s.blink final v.modes.cursorBlink } }
  if s.softResets final then w.softReset else w

private def Vt.stepCsi (v : Vt) (s : CsiState) (b : UInt8) : Vt :=
  let b := fold b
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if 0x80 ≤ b then v.high (.csi s) b
    else
      if b ≥ 0x30 && b ≤ 0x39 then
        { v with
          pstate :=
            .csi
              { s with
                  cur := min (s.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true }.late }
      else
        if b == 0x3B then { v with pstate := .csi (csiPush s false).late }
        else
          if b == 0x3A then { v with pstate := .csi (csiPush s true).late }
          else
            if b ≥ 0x3C && b ≤ 0x3F then { v with pstate := .csi (s.mark b) }
            else
              if b ≥ 0x20 && b ≤ 0x2F then { v with pstate := .csi (s.withInter b) }
              else
                if b ≥ 0x40 && b ≤ 0x7E then
                  if s.inter != 0 then v.csiInterEnd s b else v.csiFinish s b
                else
                  if b == 0x1B then { v with pstate := .esc }
                  else
                    if b == 0x7F then v
                    else if b < 0x20 then (v.ctl b) else { v with pstate := .ground }

private def Vt.oscEscape (v : Vt) (acc : Array UInt8) (b : UInt8) : Vt :=
  if 0x80 ≤ b then v.high (.osc acc true) b
  else
    if b == 0x5C || b == 0x07 then v.oscFinish acc
    else
      if b == 0x1B || b == 0x7F then v
      else if b < 0x20 then v.ctl b else Vt.stepEsc { v with pstate := .esc } b

private def Vt.stepOsc (v : Vt) (acc : Array UInt8) (esc : Bool) (b : UInt8) : Vt :=
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if esc then v.oscEscape acc (fold b)
    else
      if b == 0x07 then v.oscFinish acc
      else
        if b == 0x1B then { v with pstate := .osc acc true }
        else
          if acc.size ≥ 2048 then { v with pstate := .osc acc false }
          else { v with pstate := .osc (acc.push b) false }

private def Vt.strEscape (v : Vt) (sos : Bool) (b : UInt8) : Vt :=
  if 0x80 ≤ b then v.high (.str sos true) b
  else
    if b == 0x5C then { v with pstate := .ground }
    else
      if b == 0x1B || b == 0x7F then v
      else if b < 0x20 then v.ctl b else Vt.stepEsc { v with pstate := .esc } b

private def Vt.stepStr (v : Vt) (sos esc : Bool) (b : UInt8) : Vt :=
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if esc then v.strEscape sos (fold b)
    else
      if b == 0x1B then { v with pstate := .str sos true }
      else if b == 0x07 && !sos then v.ctl b else { v with pstate := .str sos false }

private def Vt.fits (v : Vt) (b : UInt8) : Bool :=
  if v.u8need == 3 && v.u8acc == 0 then 0x90 ≤ b && b < 0xC0
  else
    if v.u8need == 3 && v.u8acc == 4 then 0x80 ≤ b && b < 0x90
    else
      if v.u8need == 2 && v.u8acc == 0 then 0xA0 ≤ b && b < 0xC0
      else if v.u8need == 2 && v.u8acc == 0xD then 0x80 ≤ b && b < 0xA0 else 0x80 ≤ b && b < 0xC0

private def Vt.abortUtf8 (v : Vt) (b : UInt8) : Vt :=
  if v.u8need > 0 && !v.fits b then
    Vt.print
      { v with
        u8need := 0, u8acc := 0 }
      '\uFFFD'
  else v

private def Vt.resume (v : Vt) (b : UInt8) : Vt :=
  match v.pstate with
  | .c1 inner => { v with pstate := if 0x21 ≤ b && b ≤ 0x7F then inner else .ground }
  | _ => v

private def Vt.prints (v : Vt) (b : UInt8) : Bool :=
  ((0x20 ≤ b && b < 0x7F) || (v.u8need == 1 && v.fits b && !(v.u8acc == 2 && b < 0xA0)) ||
      (v.u8need == 0 && ((0x80 ≤ b && b < 0xC2) || 0xF5 ≤ b))) &&
    v.pstate == .ground

private abbrev Vt.settle (prints : Bool) (w : Vt) : Vt :=
  { w with last := if w.pstate == .ground && w.u8need == 0 && !prints then none else w.last }

@[noinline]
private def Vt.forget (w : Vt) : Vt := { w with last := none }

private def Vt.settleFast (prints : Bool) (w : Vt) : Vt :=
  if !prints && w.u8need == 0 && w.pstate == .ground then w.forget else w

private theorem Vt.settle_eq_fast : @Vt.settle = @Vt.settleFast := by
  funext prints w
  have h :
    (w.pstate == .ground && w.u8need == 0 && !prints) =
      (!prints && w.u8need == 0 && w.pstate == .ground) := by
    cases prints <;> cases w.pstate == .ground <;> cases w.u8need == 0 <;> rfl
  unfold Vt.settle Vt.settleFast Vt.forget
  rw [h]
  split <;> rfl

attribute [local csimp] Vt.settle_eq_fast

def Vt.step (v : Vt) (b : UInt8) : Vt :=
  let v := (v.resume b).abortUtf8 b
  Vt.settle (v.prints b)
    (match v.pstate with
    | .ground => v.stepGround b
    | .esc => v.stepEsc b
    | .escInter i => v.stepEscInter i b
    | .csi s => v.stepCsi s b
    | .osc acc esc => v.stepOsc acc esc b
    | .str sos esc => v.stepStr sos esc b
    | .c1 _ => { v with pstate := .ground })

@[inline]
private def plain (b : UInt8) : Bool := 0x20 ≤ b && b < 0x7F

private def plainCell (p : Pen) (b : UInt8) : Cell :=
  { base := Char.ofNat b.toNat, marks := [], width := 1, pen := p }

private def Row.plainRun (row : Row) (x : Nat) : Nat → List UInt8 → Nat
  | room + 1, b :: bs =>
    if plain b && (row.at (x + 3)).width == 1 then row.plainRun (x + 1) room bs + 1 else 0
  | _, _ => 0

private def Vt.plainRun (v : Vt) (bs : List UInt8) : Nat :=
  let x := v.cursor.x
  let y := v.cursor.y
  if h : y < v.grid.size then
    if
        v.pstate == .ground && v.u8need == 0 && !v.modes.insert && !v.cursor.armed &&
          !((v.shiftOut && v.g1Line) || (!v.shiftOut && v.g0Line)) &&
          !(y != 0 && v.rowEnd (y - 1) == .padded) &&
          !(y == 0 && v.altGrid.isNone && v.sb.newestPadded) &&
          (x == 0 || (v.grid[y].at (x - 1)).width == 1) &&
          (v.grid[y].at (x + 1)).width == 1 &&
          (v.grid[y].at (x + 2)).width == 1 then
      v.grid[y].plainRun x (v.cols - 1 - x) bs
    else 0
  else 0

private def Row.layPlain (p : Pen) (row : Row) (x : Nat) : Nat → List UInt8 → Row
  | k + 1, b :: bs => Row.layPlain p (row.setIfInBounds x (plainCell p b)) (x + 1) k bs
  | _, _ => row

private def plainCells : Array Cell := Array.ofFn (n := 256) fun i => plainCell {} (UInt8.ofFin i)

private theorem plainCells_get (b : UInt8) :
    plainCells[b.toNat]'(by simp [plainCells, b.toNat_lt]) = plainCell {} b := by simp [plainCells]

private def Row.layShared (row : Row) (x : Nat) : Nat → List UInt8 → Row
  | k + 1, b :: bs =>
    Row.layShared (row.setIfInBounds x (plainCells[b.toNat]'(by simp [plainCells, b.toNat_lt])))
      (x + 1) k bs
  | _, _ => row

private theorem Row.layShared_eq (row : Row) (x k : Nat) (bs : List UInt8) :
    row.layShared x k bs = Row.layPlain {} row x k bs := by
  induction k generalizing row x bs with
  | zero => cases bs <;> rfl
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [Row.layShared, Row.layPlain, plainCells_get, ih]

@[noinline]
private def layAt (g : Array Row) (x y : Nat) (p : Pen) (bs : List UInt8) (k : Nat) : Array Row :=
  g.modify y fun row => if p = {} then row.layShared x k bs else Row.layPlain p row x k bs

private def Vt.layPlain (v : Vt) (bs : List UInt8) (k : Nat) : Vt :=
  { v with
    grid := layAt v.grid v.cursor.x v.cursor.y v.pen bs k,
    cursor :=
      { v.cursor with
        x := v.cursor.x + k, pending := false, armed := false },
    last := (bs.drop (k - 1)).head?.map fun b => Char.ofNat b.toNat }

private theorem Row.mendAt_narrow (row : Row) (x : Nat) (h : (row.at x).width = 1) :
    row.mendAt x = row := by simp [Row.mendAt, Row.halfPair, h]

private theorem Row.width_set (row : Row) (x j : Nat) (c : Cell) (hc : c.width = 1)
    (h : j ≠ x → (row.at j).width = 1) : (Row.at (row.setIfInBounds x c) j).width = 1 := by
  by_cases hj : j = x
  · subst hj
    by_cases hs : j < row.size
    · simp [Row.at, hs, hc]
    · have hd : (default : Cell).width = 1 := rfl
      simp [Row.at, hs, hd]
  · have := h hj
    simpa [Row.at, Array.getElem?_setIfInBounds_ne (Ne.symm hj)] using this

private theorem Row.mendNear_plain (row : Row) (x : Nat) (c : Cell) (hc : c.width = 1)
    (before : x ≠ 0 → (row.at (x - 1)).width = 1)
    (after : ∀ i, i < 3 → (row.at (x + 1 + i)).width = 1) :
    Row.mendNear (row.setIfInBounds x c) x = row.setIfInBounds x c := by
  have near (j : Nat) (hj : x - 1 ≤ j ∧ j ≤ x - 1 + 3) :
    (Row.at (row.setIfInBounds x c) j).width = 1 := by
    refine Row.width_set row x j c hc fun hne => ?_
    by_cases hlt : j < x
    · obtain rfl : j = x - 1 := by omega
      exact before (by omega)
    · have := after (j - (x + 1)) (by omega)
      rwa [show x + 1 + (j - (x + 1)) = j by omega] at this
  unfold Row.mendNear
  rw [Row.mendAt_narrow _ _ (near _ (by omega)), Row.mendAt_narrow _ _ (near _ (by omega)),
    Row.mendAt_narrow _ _ (near _ (by omega)), Row.mendAt_narrow _ _ (near _ (by omega))]

private structure Vt.TakesPlain (v : Vt) : Prop where
  ground : v.pstate = .ground
  need : v.u8need = 0
  insert : v.modes.insert = false
  armed : v.cursor.armed = false
  ascii : ((v.shiftOut && v.g1Line) || (!v.shiftOut && v.g0Line)) = false
  above : (v.cursor.y != 0 && v.rowEnd (v.cursor.y - 1) == .padded) = false
  newest : (v.cursor.y == 0 && v.altGrid.isNone && v.sb.newestPadded) = false

private theorem plain_char {b : UInt8} (hb : plain b = true) :
    printableChar (Char.ofNat b.toNat) = Char.ofNat b.toNat ∧
      charWidth (Char.ofNat b.toNat) = 1 ∧
      Ref.regional (Char.ofNat b.toNat) = false ∧ Vt.repeatable (Char.ofNat b.toNat) = true := by
  have hb : 0x20 ≤ b.toNat ∧ b.toNat < 0x7F := by
    simpa [plain, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] using hb
  have hn : (Char.ofNat b.toNat).toNat = b.toNat := by
    have : b.toNat.isValidChar := Or.inl (by omega)
    simp [Char.ofNat, this, Char.ofNatAux, Char.toNat]
  have hp : Render.Printable (Char.ofNat b.toNat) := by
    unfold Render.Printable; rw [hn]; omega
  have hw : charWidth (Char.ofNat b.toNat) = 1 := by
    unfold charWidth Ref.width; rw [hn, ite_eq_left (by omega)]
  refine ⟨?_, hw, ?_, ?_⟩
  · unfold printableChar Render.scrub; rw [ite_eq_left hp]
  · unfold Ref.regional; rw [hn]; simp; omega
  · simp [Vt.repeatable, hp, hw]

private theorem Vt.step_plain (v : Vt) (b : UInt8) (bs : List UInt8) (h : v.TakesPlain)
    (hb : plain b = true) (room : v.cursor.x + 1 < v.cols)
    (before : v.cursor.x ≠ 0 → ((v.grid.getD v.cursor.y #[]).at (v.cursor.x - 1)).width = 1)
    (after : ∀ i, i < 3 → ((v.grid.getD v.cursor.y #[]).at (v.cursor.x + 1 + i)).width = 1) :
    v.step b = v.layPlain (b :: bs) 1 := by
  obtain ⟨hchar, hwidth, hreg, hrep⟩ := plain_char hb
  have hn : 0x20 ≤ b.toNat ∧ b.toNat < 0x7F := by
    simpa [plain, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] using hb
  have hres : v.resume b = v := by
    unfold Vt.resume; rw [h.ground]
  have habort : v.abortUtf8 b = v := by simp [Vt.abortUtf8, h.need]
  have hprints : v.prints b = true := by
    unfold plain at hb
    simp [Vt.prints, h.ground, hb]
  have hground : v.stepGround b = v.print (Char.ofNat b.toNat) := by
    unfold Vt.stepGround
    simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    unfold Vt.acceptChar
    rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
  have hpc : v.printChar (Char.ofNat b.toNat) = Char.ofNat b.toNat := by
    unfold Vt.printChar; rw [h.ascii]; simpa using hchar
  have hflag : v.joinsFlag (Char.ofNat b.toNat) = false := by simp [Vt.joinsFlag, hreg]
  have hgrid :
    ((v.grid.modify v.cursor.y fun row => row.setIfInBounds v.cursor.x (plainCell v.pen b)).modify
        v.cursor.y fun row => row.mendNear v.cursor.x) =
      v.grid.modify v.cursor.y fun row => row.setIfInBounds v.cursor.x (plainCell v.pen b) := by
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_modify]
    split
    · rename_i hi
      subst hi
      have hs : v.cursor.y < v.grid.size := by simpa using h2
      refine Row.mendNear_plain _ _ _ rfl ?_ ?_
      · simpa [Array.getD, hs] using before
      · simpa [Array.getD, hs] using after
    · rfl
  have hlay :
    layAt v.grid v.cursor.x v.cursor.y v.pen (b :: bs) 1 =
      v.grid.modify v.cursor.y fun row => row.setIfInBounds v.cursor.x (plainCell v.pen b) := by
    unfold layAt
    congr 1
    funext row
    split
    · rename_i hp
      rw [Row.layShared_eq, hp]; simp [Row.layPlain]
    · simp [Row.layPlain]
  have hwrap : v.printWrap = v.clearPending := by
    unfold Vt.printWrap; rw [ite_eq_right (by simp [h.armed])]
  have hwide (w : Vt) : w.printWideWrap 1 = w := by
    unfold Vt.printWideWrap; rw [ite_eq_right (by simp)]
  have hshift : v.clearPending.printShift 1 = v.clearPending := by
    unfold Vt.printShift; rw [ite_eq_right (by simp [Vt.clearPending, h.insert])]
  let g := v.grid.modify v.cursor.y fun row => row.setIfInBounds v.cursor.x (plainCell v.pen b)
  have hput :
    v.clearPending.printPut (Char.ofNat b.toNat) 1 = { v.clearPending with grid := g } := by
    unfold Vt.printPut
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    exact congrArg (fun g => { v.clearPending with grid := g }) hgrid
  have hadvance :
    Vt.printAdvance { v.clearPending with grid := g } 1 =
      { v with
        grid := g,
        cursor :=
          { v.cursor with
            x := v.cursor.x + 1, pending := false, armed := false } } := by
    unfold Vt.printAdvance Vt.printEnds
    simp only [Vt.clearPending, h.insert]
    rw [ite_eq_right (by omega),
      ite_eq_right
        (by
          simp; omega)]
  unfold Vt.step
  simp only [hres, habort, hprints, h.ground, hground]
  unfold Vt.print
  simp only [hpc, hwidth, hflag, hchar, hrep, hwrap, hwide, hshift, hput, hadvance]
  rw [ite_eq_right (by simp)]
  unfold Vt.unpadAbove Vt.layPlain Vt.settle
  rw [hlay]
  have habove := h.above
  have hnewest := h.newest
  unfold Vt.rowEnd at habove
  simp only [Vt.rowEnd, Bool.true_and, habove, hnewest, Bool.false_and, Ring.softenNewest]
  simp [g]

private theorem Row.plainRun_set (row : Row) (x j : Nat) (c : Cell) (room : Nat) (bs : List UInt8)
    (h : x < j) : Row.plainRun (row.setIfInBounds x c) j room bs = row.plainRun j room bs := by
  induction room generalizing j bs with
  | zero => cases bs <;> rfl
  | succ room ih =>
    cases bs with
    | nil => rfl
    | cons b
      bs =>
      have hat : Row.at (row.setIfInBounds x c) (j + 3) = row.at (j + 3) := by
        simp [Row.at, Array.getElem?_setIfInBounds_ne (show x ≠ j + 3 by omega)]
      simp only [Row.plainRun, hat, ih (j + 1) bs (by omega)]

private theorem Vt.layPlain_succ (v : Vt) (b : UInt8) (bs : List UInt8) (k : Nat) :
    (v.layPlain (b :: bs) 1).layPlain bs (k + 1) = v.layPlain (b :: bs) (k + 2) := by
  have hgrid :
    layAt (layAt v.grid v.cursor.x v.cursor.y v.pen (b :: bs) 1) (v.cursor.x + 1) v.cursor.y v.pen
        bs (k + 1) =
      layAt v.grid v.cursor.x v.cursor.y v.pen (b :: bs) (k + 2) := by
    unfold layAt
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_modify]
    split
    · split
      · rename_i hp
        simp only [Row.layShared_eq, Row.layPlain]
      · simp only [Row.layPlain]
    · rfl
  unfold Vt.layPlain
  simp only [hgrid]
  simp [Nat.add_assoc, Nat.add_comm 1]

private structure Vt.RunsPlain (v : Vt) : Prop extends v.TakesPlain where
  before : v.cursor.x ≠ 0 → ((v.grid.getD v.cursor.y #[]).at (v.cursor.x - 1)).width = 1
  next : ((v.grid.getD v.cursor.y #[]).at (v.cursor.x + 1)).width = 1
  after : ((v.grid.getD v.cursor.y #[]).at (v.cursor.x + 2)).width = 1

private def Vt.line (v : Vt) : Row := v.grid.getD v.cursor.y #[]

private theorem Vt.plainRun_spec (v : Vt) (bs : List UInt8) (h : v.plainRun bs ≠ 0) :
    v.RunsPlain ∧ v.plainRun bs = v.line.plainRun v.cursor.x (v.cols - 1 - v.cursor.x) bs := by
  unfold Vt.plainRun at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hy
    split at h
    · rename_i hc
      simp only [hy, hc, ↓reduceDIte, ↓reduceIte]
      have hline : v.grid.getD v.cursor.y #[] = v.grid[v.cursor.y] := by simp [Array.getD, hy]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc
      refine ⟨⟨⟨c1, c2, c3, c4, c5, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
      · simpa using c6
      · simpa using c7
      · rw [hline]; intro hx; exact c8.resolve_left hx
      · rw [hline]; exact c9
      · rw [hline]; exact c10
      · unfold Vt.line; rw [hline]
    · exact absurd rfl h
  · exact absurd rfl h

private theorem Vt.line_layPlain (v : Vt) (b : UInt8) (bs : List UInt8) :
    (v.layPlain (b :: bs) 1).line = v.line.setIfInBounds v.cursor.x (plainCell v.pen b) := by
  have hgrid :
    (v.layPlain (b :: bs) 1).line =
      (v.grid.modify v.cursor.y fun row =>
            if v.pen = {} then row.layShared v.cursor.x 1 (b :: bs)
            else Row.layPlain v.pen row v.cursor.x 1 (b :: bs)).getD
        v.cursor.y #[] :=
    rfl
  rw [hgrid]
  unfold Vt.line
  by_cases hy : v.cursor.y < v.grid.size
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hy, ↓reduceIte,
      Array.getElem?_eq_getElem, Option.map_some, Option.getD_some]
    split
    · rename_i hp
      simp only [Row.layShared_eq, Row.layPlain, hp]
    · simp only [Row.layPlain]
  · simp [Array.getD, hy]

private theorem Vt.RunsPlain.tail {v : Vt} {b : UInt8} {bs : List UInt8} (h : v.RunsPlain)
    (far : (v.line.at (v.cursor.x + 3)).width = 1) : (v.layPlain (b :: bs) 1).RunsPlain := by
  have hline := v.line_layPlain b bs
  refine ⟨⟨h.ground, h.need, h.insert, rfl, h.ascii, h.above, h.newest⟩, fun _ => ?_, ?_, ?_⟩
  · show ((v.layPlain (b :: bs) 1).line.at (v.cursor.x + 1 - 1)).width = 1
    rw [hline]
    exact Row.width_set _ _ _ _ rfl fun hne => absurd (by omega) hne
  · show ((v.layPlain (b :: bs) 1).line.at (v.cursor.x + 1 + 1)).width = 1
    rw [hline]
    exact Row.width_set _ _ _ _ rfl fun _ => h.after
  · show ((v.layPlain (b :: bs) 1).line.at (v.cursor.x + 1 + 2)).width = 1
    rw [hline]
    exact Row.width_set _ _ _ _ rfl fun _ => far

private theorem Vt.RunsPlain.step {v : Vt} {bs : List UInt8} {k : Nat} (h : v.RunsPlain)
    (hk : k + 1 ≤ v.line.plainRun v.cursor.x (v.cols - 1 - v.cursor.x) bs) :
    ∃ b rest,
      bs = b :: rest ∧
        plain b = true ∧
        v.step b = v.layPlain (b :: rest) 1 ∧
        (v.step b).RunsPlain ∧
        k ≤
          (v.step b).line.plainRun (v.step b).cursor.x ((v.step b).cols - 1 - (v.step b).cursor.x)
            rest := by
  match hr : v.cols - 1 - v.cursor.x, bs with
  | 0, bs =>
    rw [hr] at hk; cases bs <;> simp [Row.plainRun] at hk
  | room + 1, [] =>
    rw [hr] at hk; simp [Row.plainRun] at hk
  | room + 1, b :: rest =>
    rw [hr] at hk
    unfold Row.plainRun at hk
    split at hk
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hb, far⟩ := hc
      have hstep : v.step b = v.layPlain (b :: rest) 1 := by
        refine v.step_plain b rest h.toTakesPlain hb (by omega) h.before fun i hi => ?_
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact h.next
        · exact h.after
        · exact far
      refine
        ⟨b, rest, rfl, hb, hstep, by
          rw [hstep]; exact h.tail far, ?_⟩
      have hcols : (v.layPlain (b :: rest) 1).cols = v.cols := rfl
      have hx : (v.layPlain (b :: rest) 1).cursor.x = v.cursor.x + 1 := rfl
      rw [hstep, v.line_layPlain, hcols, hx, Row.plainRun_set _ _ _ _ _ _ (by omega),
        show v.cols - 1 - (v.cursor.x + 1) = room by omega]
      omega
    · omega

def Vt.feed (v : Vt) (bytes : List UInt8) : Vt := bytes.foldl Vt.step v

def Vt.observe (v : Vt) (bytes : List UInt8) : Vt :=
  bytes.foldl (fun w b => { (w.step b) with sb := {} }) v

def Vt.feedBytes (v : Vt) (bytes : ByteArray) : Vt := v.feed bytes.toList

abbrev LiveReachableVt : Vt → Prop := Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable

end Terminal.Vt
