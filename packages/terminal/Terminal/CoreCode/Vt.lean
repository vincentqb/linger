module

public import Terminal.CoreSpec
import Terminal.CoreCode.Cut

public section

/-! # Terminal.Vt — restore-grade terminal emulation, pure

The daemon feeds every pty byte here (a passive observer: clients get
the program's output as `Terminal.Mediation` releases it; this state exists so a
*re*-attaching client can be shown what it missed, and so `linger capture --history`
can dump it).

Design for the theorems:
* Totality — everything is one byte-at-a-time `step : Vt → UInt8 → Vt`
  built from total operations (`getD`/`setIfInBounds`/`modify`/`min`/clamps);
  `feed = List.foldl step` — no `partial`, no panic path.
* Re-chunking — `feed` over a `foldl` is chunking-invariant by
  `List.foldl_append`, definitionally.
* Bounds — every unbounded-looking thing has a structural cap: parser
  params (≤ 30, each ≤ 65535), OSC accumulator (≤ 2048 bytes), UTF-8
  pending (≤ 3), scrollback ring (≤ `sbCap`), grid (rows·cols from
  resize, clamped to 1000). Nothing grows with uptime.

Deliberate simplifications (restore-grade, not vt520-certified), each
chosen because linger delegates live rendering to the real terminal:
* no reply channel in this model: `Terminal.Mediation` handles the owned
  query profile and supplies replies to the child.
* resize truncates/pads rather than reflowing.
* OSC 8 hyperlinks, sixel, kitty graphics: skipped as strings, not
  stored.
* modes stored but not interpreted beyond the emulator's needs
  (bracketed paste, mouse, focus events, the cursor's shape) — the runtime replays
  them to a re-attaching client so applications keep working.
-/

namespace Terminal.Vt

/-- An erased cell: blank, but keeps the erasing pen's background
(BCE), which is what makes full-screen apps restore correctly. -/
private def Cell.erased (p : Pen) : Cell :=
  { base := ' ', marks := [], width := 1, pen := { bg := p.bg } }

/-! ## Character width

The columns a character takes are the spec's (`Ref.width`), as UAX #11 and UAX #44 give them at
Unicode 18.0: none for a nonspacing or enclosing mark, a format character or a Hangul medial vowel
or final consonant, two for an East Asian wide or fullwidth one or an unassigned one UAX #11 makes
wide, and one for any other. A wrong width mis-aligns a restore but can never crash anything:
totality does not depend on the table. -/

/-- Is the codepoint a format character (`Ref.formatting`), such as ZWJ, U+200E or the BOM, which
linger ignores as xterm ignores those its `CNTRL` class holds, so that after one REP has nothing to
repeat, though linger attaches it as a mark? -/
private def isFormatter (c : Nat) : Bool := Ref.inRanges Ref.formatting c

/-- Columns a glyph occupies: the spec's `Ref.width`. Compiled code runs `charWidthFast`. -/
def charWidth (c : Char) : Nat := Ref.width c

/-- Whether `c` lies in one of the intervals `t[lo]` to `t[hi - 1]`, which are in order and apart
(`Ordered`), found by halves. -/
private def within (t : Array (Nat × Nat)) (c lo hi : Nat) (h : hi ≤ t.size) : Bool :=
  if hlt : lo < hi then
    let m := (lo + hi) / 2
    have hm : m < t.size := by omega
    if c < t[m].1 then within t c lo m (Nat.le_of_lt hm)
    else if t[m].2 < c then within t c (m + 1) hi h else true
  else false
termination_by hi - lo

/-- The intervals of the spec's `Ref.zeroWidth`, which `charWidthFast` searches. -/
private def zeroWidths : Array (Nat × Nat) := Ref.zeroWidth.toArray

/-- The intervals of the spec's `Ref.wide`, which `charWidthFast` searches. -/
private def wides : Array (Nat × Nat) := Ref.wide.toArray

/-- `charWidth` as compiled code runs it: the spec walks each table from its first interval, some
five hundred of them for a character of one column past U+0300, a box's lines among them, where
this halves each table (`within`). Public, with its `@[csimp]` theorem, because a global `@[csimp]`
theorem must be public. -/
def charWidthFast (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x300 then 1
  else
    if within zeroWidths n 0 zeroWidths.size (Nat.le_refl _) then 0
    else if within wides n 0 wides.size (Nat.le_refl _) then 2 else 1

/-- The intervals of `t` are in order and apart, and none is empty. -/
private abbrev Ordered (t : List (Nat × Nat)) : Prop := t.Pairwise (·.2 < ·.1) ∧ ∀ p ∈ t, p.1 ≤ p.2

/-- Of two of a table's intervals in order, the first ends before the second begins. -/
private theorem Ordered.lt {t : Array (Nat × Nat)} (ht : Ordered t.toList) {i j : Nat} (hij : i < j)
    (hj : j < t.size) : t[i].2 < t[j].1 :=
  List.pairwise_iff_getElem.mp ht.1 i j (Nat.lt_trans hij hj) hj hij

/-- None of a table's intervals in order is empty. -/
private theorem Ordered.le {t : Array (Nat × Nat)} (ht : Ordered t.toList) {i : Nat}
    (hi : i < t.size) : t[i].1 ≤ t[i].2 := ht.2 _ (List.getElem_mem hi)

/-- `within` finds exactly the numbers that lie in one of the intervals it is given. -/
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

/-- Searching a whole table by halves is walking it (`Ref.inRanges`), when its intervals are in
order. -/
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

private theorem zeroWidth_ordered : Ordered Ref.zeroWidth := by decide +kernel

private theorem wide_ordered : Ordered Ref.wide := by decide +kernel

/-- `charWidth` and `charWidthFast` are the same function, so compiled code runs the latter.
Global, so callers in other modules run it too; a `@[csimp]` theorem must then be public. -/
@[csimp]
theorem charWidth_eq_charWidthFast : @charWidth = @charWidthFast := by
  funext c
  unfold charWidth Ref.width charWidthFast zeroWidths wides
  simp only [within_eq _ zeroWidth_ordered, within_eq _ wide_ordered]

/-- The codepoint a cell is allowed to store: a C0 or C1 control or DEL becomes U+FFFD
(`Render.scrub`).

A cell holding a control codepoint cannot be repainted — `Render.safeChar`
substitutes U+FFFD on emit, so the replayed screen would differ from the live
one. Substituting **on store** is what makes every stored cell repaintable, so `Renderable` is an
invariant rather than a hypothesis (the same move as `Vt.printPut`'s blank for a wide glyph with
no room for its shadow). `Render.safeChar` stays as the emit-side guard. -/
def printableChar (c : Char) : Char := Render.scrub c

/-! ## Rows and the scrollback ring -/

/-- A row of `cols` erased cells keeping pen `p`'s background. -/
private def blankRow (cols : Nat) (p : Pen) : Row := Array.replicate cols (Cell.erased p)

/-- The continuation cell a width-2 base owns: a blank carrying the base's
pen. Exactly what repainting the base re-creates, which is why a shadow may
hold nothing of its own — see `Row.mendAt`. -/
private def Cell.shadow (c : Cell) : Cell := { base := ' ', marks := [], width := 0, pen := c.pen }

/-- Total cell read; out of range is a default (width-1) cell. -/
@[inline]
def Row.at (row : Row) (x : Nat) : Cell := row.getD x default

/-- Is the cell at `x` half of a wide pair whose other half is gone? A
width-2 base with no shadow on its right, or a shadow with no base on its
left. Out-of-range reads are width 1, so a base in the final column counts
as broken — the rule `Vt.printPut` applies to a wide glyph there, stated once instead of
per operation. -/
@[inline]
private def Row.halfPair (row : Row) (x : Nat) : Bool :=
  let c := row.at x
  (c.width == 2 && (row.at (x + 1)).width != 0) ||
    (c.width == 0 && (x == 0 || (row.at (x - 1)).width != 2))

/-- Blank a half pair, keeping its background (BCE); otherwise canonicalize a
whole pair's shadow, so a shadow carries exactly what a repaint of its base
re-creates and nothing of its own. -/
@[inline]
private def Row.mendAt (row : Row) (x : Nat) : Row :=
  if row.halfPair x then row.setIfInBounds x (Cell.erased (row.at x).pen)
  else if (row.at x).width == 0 then row.setIfInBounds x (Cell.shadow (row.at (x - 1))) else row

/-- Repair every wide pair in a row, left to right.

Half a wide glyph is not displayable and — the reason this exists — not
*expressible* by `Render.rowAnsi`: a lone width-2 base re-wraps on replay and
a lone width-0 shadow paints nothing while still occupying a column, so the
rest of the row lands one column off. A shadow carrying content of its own is
equally inexpressible, since the painter emits the base and nothing else.
Rather than adding side conditions to the replay theorem, the emulator does not
reach those shapes (the principle `Vt.printPut` applies to printing, generalized to every
row mutation).

One pass is enough, in any order: a blank never creates a new half pair.
`mendAt` blanks a column only when its partner is *already* absent — a shadow
whose left neighbour is a width-2 base is left alone, and a base whose right
neighbour is a width-0 shadow is left alone — so the columns it rewrites are
exactly the ones no surviving pair depends on. (Order-independence is measured,
not assumed: sweeping right to left passes every fixture and the whole fuzz
corpus. Left to right is simply the order the proof is stated in.)

Every operation that rewrites a row's cells, other than a print, ends here: erase (`EL`,
`ED`, `ECH`), `ICH`, `DCH`, the insert-mode shift, resize and the scrollback fit. `IL`, `DL`
and scrolling move whole rows and insert blank ones, which needs no repair. A print writes at
most two cells and repairs only the columns beside them (`Row.mendNear`), so its repair is
constant-time. Compiled code runs `mendFast`, one read per narrow cell. -/
def Row.mend (row : Row) : Row := (List.range row.size).foldl (fun r x => r.mendAt x) row

/-- Is `c`, the cell at column `x`, already the shadow of a width-2 base on its left,
which is what `mendAt` writes there? Compared field by field: building the shadow to
compare against would allocate. -/
private def Row.keptShadow (row : Row) (x : Nat) (c : Cell) : Bool :=
  let b := row.at (x - 1)
  c.width == 0 && x != 0 && b.width == 2 && c.base == ' ' && c.marks.isEmpty && c.pen == b.pen

/-- One `mendAt` as compiled code runs it. A column past the end or a width-1 cell is
left after at most one read, and a shadow `mendAt` would write back unchanged after two,
the cell and its base; any other cell goes through `mendAt`. -/
@[inline]
private def Row.mendAtFast (r : Row) (x : Nat) : Row :=
  if h : x < r.size then
    let c := r[x]
    if c.width == 1 || r.keptShadow x c then r else r.mendAt x
  else r

/-- The same sweep as compiled code runs it: no column list, and `mendAtFast` per column.
`Row.at`, `halfPair`, `mendAt` and `mendAtFast` are inlined, so the loop makes no calls
for a narrow row. Public, with its `@[csimp]` theorem, because a global `@[csimp]`
theorem must be public. -/
def Row.mendFast (row : Row) : Row := Nat.fold row.size (fun x _ r => r.mendAtFast x) row

/-- Repair the four columns from one left of a write at `x`. A write of at most two cells
breaks a pair only beside it, so on a row whose pairs were whole this restores every pair
(`rowOk_mendNear`) in constant time. -/
private def Row.mendNear (row : Row) (x : Nat) : Row :=
  (((row.mendAt (x - 1)).mendAt (x - 1 + 1)).mendAt (x - 1 + 2)).mendAt (x - 1 + 3)

/-- The shadow test holds exactly of a cell that already is the shadow of a width-2 base
on its left, which is the cell `mendAt` would write there. -/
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

/-- `Row.mendAt` and `Row.mendAtFast` agree at every column of every row. -/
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

/-- `Row.mend` and `Row.mendFast` are the same function, so compiled code runs the latter.
Global, so callers in other modules run it too; a `@[csimp]` theorem must then be public. -/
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

/-- Scrollback: a ring over an array. `data.size ≤ sbCap` is its structural
bound — `push` either grows toward the cap or overwrites in place; nothing else
adds a row. -/
structure Ring where
  /-- The retained rows, in storage order. -/
  data : Array Row := #[]
  /-- The index of the oldest row, where `toList` starts reading `data`. A loaded checkpoint
  can hold any number here, and `toList` reads one at or past `data.size` as 0. -/
  start : Nat := 0
  /-- How each retained row ends (`End`), in storage order beside `data`. A ring that holds
  another number of them, as a record that kept none loads, reads every row as ending hard
  (`endsArr`). -/
  ends : Array End := #[]
  deriving Repr, Inhabited

/-- Maximum number of rows the scrollback ring retains. -/
@[expose]
def sbCap : Nat := 10000

/-- Oldest-first. -/
def Ring.toList (r : Ring) : List Row :=
  (r.data.toList.drop r.start) ++ (r.data.toList.take r.start)

/-- How the retained rows end, in storage order, one for each row: `ends` when it holds one for
each, and every row hard otherwise. -/
def Ring.endsArr (r : Ring) : Array End :=
  if r.ends.size = r.data.size then r.ends else Array.replicate r.data.size End.hard

/-- How each retained row ends, oldest first, in `toList`'s order. -/
def Ring.endsList (r : Ring) : List End :=
  (r.endsArr.toList.drop r.start) ++ (r.endsArr.toList.take r.start)

/-- Append a row ending `e`, overwriting the oldest once the ring holds `sbCap` rows. A ring
loaded with its oldest row elsewhere than at index 0 while it is not full is first stored oldest
first, and a full one whose `start` is past its rows reads, as `toList` does, from index 0, so
every ring `toList` reads keeps that order when a row is added. The ends follow the rows. -/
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

/-- `Ring.push` in place: the ring is taken apart before a row is added, so that arrays only the
ring holds are updated in place, where `push`, which still reads the ring after adding the row,
copies its rows, a history's `sbCap` of them, for every row it adds. -/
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

/-- `Ring.push` and `Ring.pushFast` are the same function, so compiled code runs the latter: local,
as `push` is private, and before every caller. -/
private theorem Ring.push_eq_pushFast : @Ring.push = @Ring.pushFast := by
  funext r row e
  cases r
  rfl

attribute [local csimp] Ring.push_eq_pushFast

/-- Append rows, each with how it ends, oldest first. -/
private def Ring.pushAll (r : Ring) (rows : List (Row × End)) : Ring :=
  rows.foldl (fun r p => r.push p.1 p.2) r

/-- The storage index of the newest row: the one before `start` when `toList` reads from there,
else the last. -/
private def Ring.newestAt (r : Ring) : Nat :=
  if 0 < r.start ∧ r.start < r.data.size then r.start - 1 else r.data.size - 1

/-- The ring with its newest row ending hard. -/
private def Ring.hardenNewest (r : Ring) : Ring :=
  { r with ends := r.endsArr.setIfInBounds r.newestAt .hard }

/-- Whether the newest row ends padded, every row of a ring whose ends do not match its rows ending
hard. -/
private def Ring.newestPadded (r : Ring) : Bool :=
  r.ends.size == r.data.size && r.ends.getD r.newestAt .hard == .padded

/-- The ring with its newest row ending soft when `on`, its rows as they are. -/
private def Ring.softenNewest (r : Ring) (on : Bool) : Ring :=
  { r with ends := if on then r.ends.setIfInBounds r.newestAt .soft else r.ends }

/-- Number of rows retained. -/
private def Ring.size (r : Ring) : Nat := r.data.size

/-! ## Parser state -/

/-- CSI collection. A parameter and its colon flag share one array entry by construction,
so the two facts cannot drift apart. -/
structure CsiState where
  /-- The private-marker byte `<`, `=`, `>` or `?`, or 0 for none. -/
  priv : UInt8 := 0
  /-- Closed parameters, at most 30: each value, at most 65535, and whether a colon
  introduced it (a sub-parameter, as in SGR 38:2:…). -/
  params : Array (Nat × Bool) := #[]
  /-- The parameter being read, saturating at 65535. -/
  cur : Nat := 0
  /-- A colon introduced the parameter being read. -/
  curSub : Bool := false
  /-- A digit was read since the last separator. -/
  haveCur : Bool := false
  /-- The intermediate byte, 0 for none and 0xFF for more than one. Of the sequences with one,
  only DECSCUSR (`CSI Ps SP q`) has an effect. -/
  inter : UInt8 := 0
  /-- More than 30 parameters arrived, a private marker came after the sequence's first byte, or a
  parameter byte after an intermediate byte; the sequence has no effect. -/
  ignore : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Parser state between bytes: ground, ESC, an ESC intermediate, CSI, OSC, a skipped string, or a
C1 byte inside one of them. -/
inductive PState where
  /-- Between sequences: printing, C0 controls and UTF-8 assembly. -/
  | ground
  /-- After ESC. -/
  | esc
  /-- After ESC and the intermediate byte `b`; 0 marks an unsupported compound sequence. -/
  | escInter (b : UInt8)
  /-- Inside CSI, collecting `s`. -/
  | csi (s : CsiState)
  /-- Collecting an OSC payload of at most 2048 bytes until BEL or ST; `esc` marks a
  preceding ESC. -/
  | osc (acc : Array UInt8) (esc : Bool)
  /-- Skipping a DCS, SOS, PM or APC string until ST; `sos` marks SOS, whose content is data, a
  BEL among it, and `esc` a preceding ESC. -/
  | str (sos : Bool) (esc : Bool)
  /-- After a C1 byte, 80 to 9F, inside the sequence `inner`, held for the byte after it: a byte
  from 21 to 7F continues `inner`, which ignores the C1 byte, as xterm's decoder passes it there
  within one read and ignores it in UTF-8 mode, and any other drops the sequence. -/
  | c1 (inner : PState)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a control sequence's collection is one the parser makes: at most 30 parameters, each at
most 65535, as the one it reads is, which is 0 until its first digit. -/
def CsiState.fits (s : CsiState) : Bool :=
  decide (s.params.size ≤ 30) && s.params.toList.all (fun p => decide (p.1 ≤ 65535)) &&
    decide (s.cur ≤ 65535) &&
    (s.haveCur || s.cur == 0)

/-- Whether a parser's state is one the parser makes, behind a held C1 byte too: a control
sequence's collection within its bounds (`CsiState.fits`), and an OSC's payload at most 2048 bytes,
none of them BEL, ESC, CAN or SUB. -/
def PState.fits : PState → Bool
  | .csi s => s.fits
  | .osc acc _ =>
    decide (acc.size ≤ 2048) &&
      acc.toList.all fun b => b != 0x07 && b != 0x1B && b != 0x18 && b != 0x1A
  | .c1 inner => inner.fits
  | .ground | .esc | .escInter _ | .str _ _ => true

/-- What a terminal holds, between two bytes, of a sequence or a character begun and not ended: its
parser's state, how many continuation bytes a UTF-8 character still expects, and the bits read of
that character so far. A terminal between sequences and characters holds none (`{}`). -/
structure Begun where
  /-- The parser's state. -/
  parser : PState := .ground
  /-- How many continuation bytes a UTF-8 character still expects. -/
  need : Nat := 0
  /-- The bits read of that character so far. -/
  bits : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Whether what a terminal holds of a sequence or a character begun is something a terminal holds:
a parser's state it makes (`PState.fits`), and a character that expects at most three bytes, read in
ground, with no bits when none is begun. -/
def Begun.fits (b : Begun) : Bool :=
  b.parser.fits && decide (b.need ≤ 3) && (if b.need == 0 then b.bits == 0 else b.parser == .ground)

/-! ## The screen -/

/-- Cursor position, its hold and its deferred wrap. -/
structure Cursor where
  /-- Column, from 0. -/
  x : Nat := 0
  /-- Row, from 0. -/
  y : Nat := 0
  /-- Held: a print laid a glyph in the last column and the cursor stands on it. -/
  pending : Bool := false
  /-- The cursor stands past the last column, DEC STD 070's Last Column Flag, so that under
  autowrap the next printable character wraps first. -/
  armed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What DECSC saves and DECRC restores, as the VT510 and xterm do: the cursor, the pen, origin
mode and the character sets. Entering the alternate screen with mode 1049 saves the same with the
main screen, and leaving it restores them. -/
structure Saved where
  /-- The saved cursor, with its hold and its deferred wrap. -/
  cur : Cursor := {}
  /-- The saved pen. -/
  pen : Pen := {}
  /-- Origin mode (DECOM) when saved. -/
  origin : Bool := false
  /-- G0 was DEC Special Graphics when saved. -/
  g0Line : Bool := false
  /-- G1 was DEC Special Graphics when saved. -/
  g1Line : Bool := false
  /-- Shift Out had selected G1 when saved. -/
  shiftOut : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The emulator state. **The representation is sealed**: every field is
`private`, which also makes the constructor private, so an importer can neither
read a field nor write one nor forge a `Vt`. Internal mutators are private too:
`putCell` accepts arbitrary cells, `printPut` and `printMark` expect already
classified glyphs, and parser stages expect bounded parser states. Publishing
those operations would let an ordinary importer bypass the invariants without
ever naming a private field. `Vt.init` is the fresh door in; the complete
transformer list is below. Same move as `Buf`, one layer up, and
for the same reason: with a public constructor an importer could hold a `Vt` with
`cols := 0`, so `Good`/`Renderable`/`LiveReachableVt` would describe a subset of
what a client can actually have and would prove nothing about the rest. The seal
is what turns those predicates from decoration into guarantees.

The friend set is `import all Terminal.Vt`: `Render`/`Mediation`/`Replay`/`Parser` (the toolkit
modules built on this one, except `Title`, which reads only the public surface), `Theorems/**`,
the package's `Solution.lean`, each component's `Proofs/**` and `Tests/**`, and `Checkpoint` —
the last **permanently**, for `wVt`'s field reads and the one validating door below; its
reason is written at that file's import. The compiler accepts `import all` from any module,
so `scripts/gates.sh` enforces that list; a reader without the import fails to build.
Break-verified from a runtime module (a read, a `{ v with … }`, a `Vt.mk`, a bare `⟨…⟩`
and `(default : Vt)` each refuse, against a `v.colCount` control that compiles).

## Every door, and why the list is prose and not a theorem

The toolkit has two ways a `Vt` comes into existence and one public family of ways it
changes:

* `Vt.init` — the fresh session. `Good`, `Renderable` and `TabsOk` all hold of it
  (`Vt.good_init`, `Vt.renderable_init`, `Vt.tabsOk_init`).
* `Vt.ofDecoded` — the restored session, `private`, and it **validates**: a record that
  does not describe a `Good` **and** `Renderable` state, with a ruler the width of the
  screen, decodes to `none` (`Vt.ofDecoded_good`, `Vt.ofDecoded_renderable`,
  `Vt.ofDecoded_tabsOk`, and `Checkpoint.load_good`/`load_renderable`/`load_tabsOk` on
  the real path, for *arbitrary bytes*).
* `Vt.resize`, `Vt.step`, `Vt.feed`, `Vt.feedBytes`, `Vt.quiesce` — the session transformers,
  each of which preserves `Good`, `Renderable`, `U8Ok`, `TabsOk` and `CsiOk`.
  `LiveReachableVt` is that closure written as an inductive (`step` is a singleton
  feed and `feedBytes` converts to a list). The `*_of_liveReachable` lemmas are
  the payoff.
* `Vt.observe` — `Vt.feed`, with the scrollback emptied after every byte. `observe_good` and
  `observe_invariants` preserve those same five invariants, while `observe_dims`
  and `observe_no_history` bound its storage at its initial geometry.
  It is not a session restoration path.

`colCount`, `rowCount`, `cursorPos`, `inAlt`, `getRow`, `getCell`, `windowTitle`, `atBoundary`,
`getModes`, `getPen`, `scrollback`, `rowEnd`, `historyEnds` and `stick` form the public
read-only surface.

There is deliberately **no `Inhabited Vt`**, and its absence is part of this list rather
than an oversight: `deriving Inhabited` would produce `cols = 0, rows = 0, grid = #[]`,
which `(default : Vt)` would hand to *any* importer with no `import all` and no forge —
provably not `Good` and provably not `LiveReachableVt`. It would be a third public door,
admitting a state the emulator cannot reach. `Repr` is absent too, as explained below;
nothing in the tree needs a canonical inhabitant, and a statement that wants an arbitrary
carrier says `Vt.init 1 1`.

**Why this is prose.** `∀ v : Vt, Good v` is not provable and would not mean what it looks
like if it were: this module and its friends can `cases v` and name any twenty field values
they like, so the proposition is false *inside* the seal and the seal is not a statement
about propositions. It is a statement about which modules the compiler will accept — the
same species as `SHIM_CAP` and the toolkit's import-closure gate in `scripts/gates.sh` — and
a theorem shaped like it would be decoration. What the theorems can and do say is the list
above: every door establishes the invariants and every transformer preserves them, so any
*program* holding a `Vt` holds one of those. Extending the friend set, or adding a door,
is what breaks the claim — and only a reader can see that, which is why the list is here
and not in a `Prop`.

**What the door establishes.** It checks the dimensions before it lays a record out (`Vt.fit`),
which bounds the history and lays every row out; `Vt.decodedOk` decides the rest of `Good`'s
content but REP's character, which the door keeps only when REP may repeat it
(`Vt.repeatable`), and the title, which it cuts to one a run sets (`Vt.titleFit`); and
`Vt.decodedRenderable` decides what of `Renderable` the fit leaves, each row's width, plus the
ruler's length, so a decoded checkpoint is `Good`, `Renderable` and `TabsOk` —
`Linger/Session/Proofs/Resume.lean`'s
`resume_grid`/`resume_sb`/`resume_tabs` are reachable from an arbitrary byte string
(`resume_grid_of_load` and its two siblings) and not only stated. The shape-half section
below says what a check that never saw the grid would let through.

The price is a mirror, paid deliberately: `ofDecoded_of_good` is the same predicate seen
from the other side, so `Checkpoint.rt_vt` → `load_save` → `load_save_exact` carry
`Renderable`, `TabsOk` and `HistoryLaid` hypotheses, and so do `resume_quiesced_any` and
`resume_cursor_any`, the `resume_*` claims that never read the grid. Every live session
satisfies them (`renderable_of_liveReachable`, `tabsOk_of_liveReachable`,
`historyLaid_of_liveReachable`), each claim says so in its own docstring, and correctness beats
hypothesis-count: the door refuses a screen the emitter cannot reproduce, and a history row no
terminal holds, so the round trip is false without them.

**Still unreachable from disk:** `Render.restore_sb_exact`'s
`hrok : ∀ r ∈ v.sb.toList, RowOk v.cols r`, and it is unprovable from reachability rather
than merely unchecked — `Vt.resize` reinstalls the grid and the ruler at the new width and
leaves the scrollback rows at their old one, so a resized live session has ring rows wider
than `cols` and a decoder that demanded otherwise would refuse a legitimate checkpoint.
Measured, not argued. -/
structure VtRec where
  private cols : Nat
  private rows : Nat
  private grid : Array Row
  private cursor : Cursor := {}
  private pen : Pen := {}
  private modes : Modes := {}
  private top : Nat := 0 -- scroll region [top, bot], 0-based inclusive
  private bot : Nat
  private tabs : Array Bool -- size cols
  private sb : Ring := {} -- scrollback (main screen only)
  private altGrid : Option (Array Row × Saved) := none -- stashed MAIN grid and cursor while in alt
  private saved : Saved := {}
  private title : String := ""
  private g0Line : Bool := false -- G0 is DEC line-drawing
  private g1Line : Bool := false
  private shiftOut : Bool := false -- SO selected G1
  private pstate : PState := .ground
  private u8need : Nat := 0 -- UTF-8 continuation bytes still expected (≤ 3)
  private u8acc : Nat := 0 -- accumulated codepoint bits
  private bell : Bool := false -- sticky until the runtime clears it (activity signal)
  private last : Option Char := none -- the character REP repeats, xterm's lastchar
  private slots : Slots := {} -- what XTSAVE saved of the modes, for XTRESTORE
  private altKept : Array Row := #[] -- the ALT grid as left while MAIN is shown; #[] while in alt
  private altSaved : Saved := {} -- what DECSC saved for ALT while MAIN is shown; {} while in alt
  private ends : Array End := #[] -- how each row shown ends, by row, read through `rowEnd`
  private stashEnds : Array End := #[] -- how the stashed MAIN grid's rows end while in alt
  private keptEnds : Array End := #[] -- how the kept ALT grid's rows end while MAIN is shown
  private pushed : Nat := 0 -- rows pushed onto the history, read through `Vt.pushes`
  private taken : Nat := 0 -- the history's rows a grow took back, read through `Vt.takes`
  private erased : Nat := 0 -- the history's erasures whole, read through `Vt.erases`

/-- The emulator state, as the headline theorems name it: a definition, because `Challenge.lean`
declares the type as a hole the program fills, over the sealed record `VtRec`. -/
abbrev Vt : Type := VtRec

-- No `Repr`: it would publicly read every private field (`Terminal.Tests.VtApi` pins
-- this).

/-- The default tab ruler: a stop every eight columns after column 0. Built from a list, which the
kernel evaluates (`Terminal/Tests/Keeps.lean`). -/
private def defaultTabs (cols : Nat) : Array Bool :=
  ((List.range cols).map (fun i => i % 8 == 0 && i != 0)).toArray

/-- A fresh screen with each dimension clamped to [1, 1000], on the main screen, the alternate one
blank behind it. -/
def Vt.init (cols rows : Nat) : Vt :=
  let c := clampDim cols
  let r := clampDim rows
  { cols := c, rows := r, grid := Array.replicate r (blankRow c {}), bot := r - 1,
    tabs := defaultTabs c, altKept := Array.replicate r (blankRow c {}) }

/-! ## The read-only window

`Vt.init` is the door in; these are the window out, for consumers *outside* the
toolkit (`Render`/`Mediation`/`Replay` are friends and read the fields directly). They exist
because the seal blocks reads as well as writes, and `Linger/Session/CoreCode.lean` —
the daemon's session model, a client of the emulator and not part of it — needs
geometry, cursor and the alt-screen flag to answer `linger ls NAME --porcelain` and to decide
whether a resize is a no-op.

Read-only is the point: a friend import would have let the daemon *forge* a `Vt`,
which is exactly what the seal exists to prevent, so `Session` gets these instead.
Grow the window on demand and keep it total — every one of these is a projection,
so there is nothing here to get wrong, which is why the claims naming them
(`packages/terminal/Terminal/Proofs/Vt/State.lean`) are equations rather than bounds. -/

/-- Screen width. The public reading of the sealed `cols`. -/
def Vt.colCount (v : Vt) : Nat := v.cols

/-- Screen height. The public reading of the sealed `rows`. -/
def Vt.rowCount (v : Vt) : Nat := v.rows

/-- Cursor column and row, in that order. -/
def Vt.cursorPos (v : Vt) : Nat × Nat := (v.cursor.x, v.cursor.y)

/-- Whether the cursor waits to wrap: it stands past the last column, so the next print under
autowrap wraps first. The public reading of the sealed `cursor.armed`. -/
def Vt.cursorWaits (v : Vt) : Bool := v.cursor.armed

/-- Whether the cursor holds: a print laid a glyph in the last column and the cursor stands on it.
The public reading of the sealed `cursor.pending`. -/
def Vt.cursorHolds (v : Vt) : Bool := v.cursor.pending

/-- Is the alternate screen live? True exactly when MAIN state is stashed, which is
what "a full-screen app is running" means to `linger ls NAME --porcelain`. -/
def Vt.inAlt (v : Vt) : Bool := v.altGrid.isSome

/-- The most recent application window title, as received through OSC 0 or 2. -/
def Vt.windowTitle (v : Vt) : String := v.title

/-- The character REP (`CSI Ps b`) repeats, as the reference model keeps it (`Ref.Seq.rep`): the
last one printed, until a byte that prints nothing leaves the parser between sequences and
characters. -/
def Vt.repeats (v : Vt) : Option Char := v.last

/-- Injected terminal output is safe only between complete control sequences and
UTF-8 characters. Ground parser state alone does not imply the latter. -/
def Vt.atBoundary (v : Vt) : Bool := v.pstate == .ground && v.u8need == 0

/-- The terminal modes in effect. -/
def Vt.getModes (v : Vt) : Modes := v.modes

/-- What XTSAVE (`CSI ? Pm s`) saved of the modes, which XTRESTORE (`CSI ? Pm r`) restores. -/
def Vt.getSlots (v : Vt) : Slots := v.slots

/-- The pen new text is drawn with. -/
def Vt.getPen (v : Vt) : Pen := v.pen

/-- The scrollback rows, oldest first. -/
def Vt.scrollback (v : Vt) : List Row := v.sb.toList

/-- How row `y` of a screen `rows` high ends, from the ends `es` recorded by row: as recorded, but
the last row, below which no row continues its line, and a row past the record end hard. -/
def endOf (es : Array End) (rows y : Nat) : End := if y + 1 < rows then es.getD y .hard else .hard

/-- How row `y`'s line ends (`End`): with the row, or running on into the row below. The last
row ends hard. -/
def Vt.rowEnd (v : Vt) (y : Nat) : End := endOf v.ends v.rows y

/-- How each history row ends, oldest first, as `scrollback` lists the rows. -/
def Vt.historyEnds (v : Vt) : List End := v.sb.endsList

/-- How many rows were pushed onto the history. -/
def Vt.pushes (v : Vt) : Nat := v.pushed

/-- How many of the history's newest rows were taken back onto the screen. -/
def Vt.takes (v : Vt) : Nat := v.taken

/-- How many times the history was erased whole. -/
def Vt.erases (v : Vt) : Nat := v.erased

/-- A terminal's `Sticky` fields. -/
def stick (v : Vt) : Sticky :=
  { rows := v.rows, top := v.top, bot := v.bot, g0 := v.g0Line, g1 := v.g1Line, so := v.shiftOut,
    alt := v.altGrid.isSome }

/-- What DECSC saved, as the reference holds it. -/
private def Saved.ref (s : Saved) : Ref.Saved :=
  { x := s.cur.x, y := s.cur.y, pending := s.cur.pending, armed := s.cur.armed, pen := s.pen,
    origin := s.origin, g0 := s.g0Line, g1 := s.g1Line, so := s.shiftOut }

/-- What DECSC saved for the screen shown, as the reference holds it. -/
def Vt.savedCursor (v : Vt) : Ref.Saved := v.saved.ref

/-- While the alternate screen is shown, what DECSC saved for the main one, as the reference holds
it, and `none` while the main screen is shown. -/
def Vt.stashedCursor (v : Vt) : Option Ref.Saved := v.altGrid.map (·.2.ref)

/-! ## Three field updates -/

/-- The terminal with the cursor's shape `k`. -/
def Vt.withShape (v : Vt) (k : Fin 7) : Vt := { v with modes := { v.modes with cursorShape := k } }

/-- The terminal with both saved cursors, the DECSC slot's and the stashed main screen's, keeping
only their position, hold, deferred wrap and pen, with origin mode `origin` and ASCII in G0 and G1,
G0 shifted in. -/
def Vt.withSavedOrigin (v : Vt) (origin : Bool) : Vt :=
  { v with
    saved := { cur := v.saved.cur, pen := v.saved.pen, origin },
    altGrid := v.altGrid.map fun gs => (gs.1, { cur := gs.2.cur, pen := gs.2.pen, origin }) }

/-- The terminal with the window title `title`, as it stands, uncut. -/
def Vt.withTitle (v : Vt) (title : String) : Vt := { v with title }

/-! ## The decoder's door

`Vt.init` is the door for a *fresh* session; this is the door for a *restored* one,
and it is the only other way a `Vt` comes into existence. It exists because
`Linger/Session/CoreCode/Checkpoint.lean` builds one out of decoded bytes, and every length in that
format is an arbitrary-precision `Nat`, so a corrupt or hostile file can name `cols := 0`,
a cursor outside the screen, or a scroll region inverted — states no
`init`/`resize`/`feed` path can produce, and states `Good` is false of. The seal stops an
*importer* forging one; it does nothing about the file on disk, which is the input an
attacker actually controls.

**Validate, not clamp**, and the reason is the grid. Clamping `cols` to `[1,1000]`
would satisfy `Good` while leaving `grid`'s rows at their decoded width, so the
restored screen would be `Good` and **not** `Renderable` — and `Renderable` is what
every `Render.restore` theorem needs. Establishing it by clamping means rebuilding
the grid, i.e. `Vt.resize`, which the resume path deliberately refuses (it resets the
scroll region, and the tab ruler at a new width — see `Linger/Session/WorldCode/Daemon.lean`).
Rejecting costs nothing new: `load` is already `Option`-valued and a checkpoint that fails to
parse is already refused and kept, never resumed. One rule, uniformly — *a record that does not
describe a `Good` and `Renderable` state once laid out at these widths (`Vt.fit`), which keeps
its dimensions, is not a checkpoint*.

`private`, which is the whole point: `Linger/Session/CoreCode/Checkpoint.lean` reaches it through
the friend import it already has, and no module outside the toolkit gains the power to
build a `Vt` out of parts. A public smart constructor would be a second public door
admitting every `Good` state — including unreachable ones — which is a wider hole than
the forge it replaces.

The check is in **named stages** rather than a conjunction inside the `if` — the
AGENTS.md rule to design code for provability, and it was measured: with the guard
inline, `split at h` in `ofDecoded_good` picks the `match altGrid` nested in the
*condition* instead of the `if`, and the proof falls apart with `hg` bound to nothing
useful. Naming it gives `split` one splittable term. Two stages, `decodedOk` and
`decodedRenderable`, for the same reason one level down. -/

/-- Whether a terminal `cols` columns wide and `rows` high has dimensions linger keeps: each from 1
to 1000, as `clampDim` keeps a requested one. The door checks them before it fits a record
(`Vt.fitWithin`), which keeps them. -/
private def Vt.dimsOk (cols rows : Nat) : Bool := 1 ≤ cols && cols ≤ 1000 && 1 ≤ rows && rows ≤ 1000

/-- Whether `p` is what a terminal tracks of the mouse (`Vt.Ref.Tracking`): no protocol, or X10's,
1000, 1002 or 1003. -/
private def Vt.tracked (p : Nat) : Bool := p == 0 || p == 9 || p == 1000 || p == 1002 || p == 1003

/-- Whether slot `s` keeps a cursor on row `y` outside the scroll region from `top` to `bot`: it
saves origin mode (DECOM) and a row on the side of the region `y` is on, above it or below it. -/
def Vt.anchors (top bot y : Nat) (s : Saved) : Bool :=
  s.origin && (y < top && s.cur.y < top || bot < y && bot < s.cur.y)

/-- The slot DECSC saved for the screen not shown, of a terminal whose stashed main screen is
`altGrid` and whose slot kept for the alternate screen is `altSaved`: that one while the main
screen is shown, and the main screen's, stashed with it, while the alternate one is. -/
def Vt.otherOf (altGrid : Option (Array Row × Saved)) (altSaved : Saved) : Saved :=
  match altGrid with
  | none => altSaved
  | some (_, s) => s

/-- Whether a cursor on row `y` stands where origin mode (DECOM) lets it under the scroll region
from `top` to `bot`, with slots `s` and `o`: inside the region, or outside it where one of the
slots keeps it (`Vt.anchors`). -/
def Vt.originRow (top bot y : Nat) (s o : Saved) : Bool :=
  top ≤ y && y ≤ bot || Vt.anchors top bot y s || Vt.anchors top bot y o

/-- The cursors, the scroll region and the history's rows — `Good`'s decidable content that a fit
leaves, and nothing about the grid: the door checks the dimensions before it fits a record
(`Vt.dimsOk`), and a fit holds at most `sbCap` rows of history. `Vt.decodedRenderable` below is
the other half; the door checks both.

Besides the bounds, it checks what only the emulator's own transitions establish and a repaint
needs: under origin mode the cursor stands where the mode lets it (`Vt.originRow`, with the slot
shown and the other one, `Vt.otherOf`), each cursor holds only at the right margin (the cursor, the
saved cursor, the stashed one and the one saved for the alternate screen), the region is the whole
screen or spans two rows, as `DECSTBM` sets it, and nothing is saved for the alternate screen while
it is shown, where DECSC saves into `saved`, and the mouse protocol tracked, and each XTSAVE saved
of it, is none or one a program sets (`Vt.Ref.Tracking`). A record without them describes a screen
no session reaches and no repaint reproduces. No row of the history is wider than 1000 cells, as no
terminal is (`clampDim`): the history keeps a row at the width it was pushed, so a wider one is
damage no session reaches. The history is read through its list, as `Vt.laidOut` reads its arrays.
-/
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

/-! ### The shape half of the door

`decodedOk` above is `Good`'s content, and `Good` says nothing whatever about the grid. The fit
(`Vt.fit`) lays each screen out at `rows` rows, and every row of them and of the history as these
widths lay glyphs out (`Ref.laid`), so every cell it keeps is one a repaint reproduces and every
wide glyph keeps its shadow; it keeps each row's width, so nothing but this half ties a row to
`cols`. Without it, one flipped byte of a real 4×2 checkpoint — the length of a row's run of four
blanks, 4 → 3 — would decode to a state that is `Good`, is not `Renderable`, and whose replay is
not the screen it was made from, refuting the conclusion of `Linger/Session/Proofs/Resume.lean`'s
`resume_grid` for a state that came off disk.

The history's rows are not held to `cols`: `Vt.resize` reinstalls the grid and the ruler at the
new width and leaves the history's rows at their old one, so a live session that has ever been
resized holds rows wider than `cols`. `Render.restore_sb_exact`'s `hrok` therefore stays
unreachable from disk, a named gap. What `decodedOk` checks of them is the bound every terminal
keeps, 1000 cells. -/

/-- Whether every row of `g` is `cols` cells wide, each read through the array's list, as
`Vt.laidOut` reads its arrays. -/
private def Vt.decodedWide (cols : Nat) (g : Array Row) : Bool := g.toList.all (·.size == cols)

/-- The shape half: every row of the screen shown `cols` cells wide, the tab ruler's length, and
every row of the stashed main screen while the alternate one is shown, or of the alternate screen
kept while the main one is, `cols` cells wide, none kept while the alternate one is shown. What of
`Renderable` ∧ `TabsOk` a fit leaves (`decodedRenderable_iff`, `renderable_of_laidOut`). -/
private def Vt.decodedRenderable (cols : Nat) (grid : Array Row) (tabs : Array Bool)
    (altGrid : Option (Array Row × Saved)) (altKept : Array Row) : Bool :=
  Vt.decodedWide cols grid && tabs.size == cols &&
    (match altGrid with
    | none => Vt.decodedWide cols altKept
    | some (g, _) => Vt.decodedWide cols g && altKept.isEmpty)

/-- A character REP may repeat: a printable one (`Render.Printable`) that takes a cell, which it
does in either character set `Vt.print` draws it in (`charWidth_decGraphic`). `print` keeps only
such a character for REP, and the door keeps a restored one only when it is one (`Vt.ofDecoded`), so
that what an emulator with other widths wrote, or a damaged record, loads with none, as a fresh
terminal holds. -/
def Vt.repeatable (c : Char) : Bool := decide (Render.Printable c) && charWidth c != 0

/-- The rows of grid `g`, `rows` of them, each with how it ends as `es` records it (`endOf`), a
missing row blank in pen `p`, as `Vt.getRow` and `Vt.rowEnd` read them. -/
private def rowsEnded (g : Array Row) (es : Array End) (rows cols : Nat) (p : Pen) :
    List (Row × End) := (List.range rows).map fun y => (g.getD y (blankRow cols p), endOf es rows y)

/-- Whether each of `rows` ends as the decoder's door loads it before the row after it
(`Ref.loadedEnd`), and the last ends hard: rows the door's ends keep as they are
(`Ref.loadedEnds`). -/
private def endsLoaded : List (Row × End) → Bool
  | [] => true
  | [(_, e)] => decide (e = .hard)
  | (row, e) :: next :: rest => decide (Ref.loadedEnd row next.1 e = e) && endsLoaded (next :: rest)

/-- Whether every grid of `v` ends as the decoder's door loads it (`endsLoaded`): the main screen,
shown or stashed behind the alternate one, with the history before it, whose newest row the
screen's first continues, and the alternate screen, shown or kept, alone, each row read as
`Vt.getRow` and `Vt.rowEnd` read it (`rowsEnded`). -/
private def Vt.endsJudged (v : Vt) : Bool :=
  match v.altGrid with
  | none =>
    endsLoaded (ended v.sb.toList v.sb.endsList ++ rowsEnded v.grid v.ends v.rows v.cols v.pen) &&
      endsLoaded (rowsEnded v.altKept v.keptEnds v.rows v.cols v.pen)
  | some (g, _) =>
    endsLoaded (rowsEnded v.grid v.ends v.rows v.cols v.pen) &&
      endsLoaded (ended v.sb.toList v.sb.endsList ++ rowsEnded g v.stashEnds v.rows v.cols v.pen)

/-- Whether `v`'s screens and history are laid out as these widths lay glyphs out (`Ref.laid`): the
screen shown and the other one (the stash, or the alternate screen kept) each of `rows` rows, each
row laid out so, and the history too, of `sbCap` rows at most, every row ending as the decoder's
door loads it (`Vt.endsJudged`): a state `Vt.fit` keeps as it is. Each array is read through its
list (`Array.toList`), which the kernel evaluates where it cannot evaluate `Array.all`'s loop, as
the proofs of the frozen references evaluate the door. -/
private def Vt.laidOut (v : Vt) : Bool :=
  v.grid.size == v.rows && v.grid.toList.all Ref.laid &&
    (match v.altGrid with
    | none => v.altKept.size == v.rows && v.altKept.toList.all Ref.laid
    | some (g, _) => g.size == v.rows && g.toList.all Ref.laid) &&
    v.sb.data.toList.all Ref.laid &&
    decide (v.sb.data.size ≤ sbCap) &&
    v.endsJudged

/-- A history that holds the rows of `h`, oldest first, each ending as `h` says. -/
private def Ring.ofEnded (h : List (Row × End)) : Ring :=
  { data := (h.map (·.1)).toArray, ends := (h.map (·.2)).toArray }

/-- The rows of `v`'s scroll region as CUP tells them under origin mode (`Ref.region`): the row
CUP 1;1 puts the cursor on, its top, and the row CUP 1000;1 does, its bottom, as `Vt.moveTo`
counts them. -/
private def Vt.region (v : Vt) : Nat × Nat := (min v.top v.bot, min (v.top + 999) v.bot)

/-- Cursor `c` with its deferred wrap dropped where it does not hold, as no run leaves one. -/
private def Cursor.settled (c : Cursor) : Cursor := { c with armed := c.armed && c.pending }

/-- Whether a fit of `v` leaves cursor `c` where it is (`Ref.fitPlace`): it holds away from the last
column, stands past it, or, when `origin` says origin mode (DECOM) holds, stands outside
the scroll region (`Vt.region`). -/
private def Vt.stays (v : Vt) (origin : Bool) (c : Cursor) : Bool :=
  c.pending && c.x + 1 != v.cols || decide (v.cols ≤ c.x) ||
    origin && !(decide (v.region.1 ≤ c.y) && decide (c.y ≤ v.region.2))

/-- Where cursor `c` of `v`'s main screen goes once its rows `S`, with the history `H` before them,
are laid out (`Ref.fitCursor`): where it is when it stays (`Vt.stays`), waiting to wrap only where
it holds (`Cursor.settled`), and else where its cell goes, on the row of the scroll region nearest
it when `origin` says origin mode holds, holding where it holds there and waiting to wrap where it
holds but where it held without waiting. -/
private def Vt.relaid (v : Vt) (origin : Bool) (H S : List (Row × End)) (c : Cursor) : Cursor :=
  if v.stays origin c then c.settled
  else
    let p := Ref.fitCursor v.cols H S c.x c.y c.pending
    { x := p.2.1, y := if origin then min (max p.1 v.region.1) v.region.2 else p.1,
      pending := p.2.2, armed := p.2.2 && (c.armed || !c.pending) }

/-- Where cursor `c` of `v`'s alternate screen goes once its row `row` is laid out in place
(`Ref.clippedAt`): where it is when it stays (`Vt.stays`), waiting to wrap as `Vt.relaid` has it. -/
private def Vt.clipped (v : Vt) (origin : Bool) (row : Row) (c : Cursor) : Cursor :=
  if v.stays origin c then c.settled
  else
    let p := Ref.clippedAt row c.x c.pending
    { c with
      x := p.1, pending := p.2, armed := p.2 && (c.armed || !c.pending) }

/-- The state laid out at these widths, every row ending as the decoder's door loads it
(`Ref.loadedEnds`): the main screen's rows laid out with the history before them, at two columns at
least or the terminal's width when that is fewer, the rows it shows (`Ref.mainShown`) and the
newest `sbCap` before them (`Ref.mainKept`), its cursor and what DECSC saved for it going where
their cells go (`Vt.relaid`), each among the rows read in its own pen, as DECRC leaves the pen; and
the alternate screen laid out in place (`Ref.altRelaid`), its cursor and what DECSC saved for it
going where theirs go (`Vt.clipped`), whichever screen is shown. -/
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

/-- The state with each cursor, saved or stashed, waiting to wrap only where it holds
(`Cursor.settled`). -/
private def Vt.settleCursors (v : Vt) : Vt :=
  { v with
    cursor := v.cursor.settled, saved := { v.saved with cur := v.saved.cur.settled },
    altSaved := { v.altSaved with cur := v.altSaved.cur.settled },
    altGrid := v.altGrid.map fun gs => (gs.1, { gs.2 with cur := gs.2.cur.settled }) }

/-- The state with its screens and history laid out at these widths (`Vt.relayout`), unless they are
laid out so already, each row ending as the decoder's door loads it (`Vt.laidOut`), when it is kept
as it is but for each cursor waiting to wrap only where it holds (`Vt.settleCursors`): what a record
an emulator of other widths wrote, or a damaged one, loads as. -/
def Vt.fit (v : Vt) : Vt := if v.laidOut then v.settleCursors else v.relayout

/-- The fit (`Vt.fit`) of a state whose dimensions are ones linger keeps (`Vt.dimsOk`): the door's
gate, since a fit's work grows with the rows and columns a state claims, which a damaged record
may claim past any screen's. -/
private def Vt.fitWithin (v : Vt) (_ : Vt.dimsOk v.cols v.rows = true) : Vt := v.fit

/-- The title `t` as a run sets one (`Ref.Titled`): without the characters that end or cancel an
OSC (`Ref.titleStop`), and cut between glyphs to `Ref.titleCap` bytes (`Cut.glyphs`). -/
private def Vt.titleFit (t : String) : String :=
  String.ofList (Cut.glyphs Char.utf8Size Ref.titleCap (t.toList.filter fun c => !Ref.titleStop c))

/-- The state with the cursor on the scroll region's nearest row when origin mode (DECOM) holds and
no slot keeps it where it stands (`Vt.originRow`), and else as it is, and each cursor, saved or
stashed, waiting to wrap only where it holds (`Cursor.settled`): how the decoder's door repairs a
record that holds a cursor no run leaves there. -/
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

/-- The decoder's door itself: the record laid out at these widths (`Vt.fit`) once its dimensions
are ones linger keeps (`Vt.dimsOk`, through the gate `Vt.fitWithin`), then `Good`'s decidable
content **and** `Renderable`'s checked of what that makes, with REP's character kept only when REP
may repeat it (`Vt.repeatable`), the title cut to one a run sets (`Vt.titleFit`), the cursor
confined to the scroll region under origin mode where no slot keeps it outside and each cursor
waiting to wrap only where it holds (`Vt.confine`), which are `Good`'s clauses the door establishes
rather than checks: a record that holds another character, which only an older width table or a
damaged file writes, loads with none, as a fresh terminal holds, one whose title holds CAN or SUB,
which a linger kept before they cancelled an OSC, loads without them, and one whose cursor stands
outside the region where no slot keeps it, which a fit at other widths leaves when it moves the
slots, loads with the cursor on the region's nearest row, and one whose cursor waits to wrap where
it does not hold, which no linger writes, loads without that wrap, rather than being refused. The
fit keeps the dimensions, holds the history to `sbCap` rows and each screen to `rows`, and lays
every row out as these widths lay glyphs out, so the door checks only what it leaves. Three of
`Good`'s clauses need no check because this constructor *fixes* the fields they are about —
`pstate := .ground` forces `csiLe`/`oscLe` and `u8need := 0` forces `u8Le`. Parser state is
deliberately not persisted (`Checkpoint.wVt`), so there is nothing on disk to validate. How the rows
end is read as written, an array of ends of any length reading every row past it as ending hard
(`endOf`, `Ring.endsArr`), so none is refused, and loads as the fit leaves it: a padded end keeps
its pad only before a glyph of two columns, and a soft or padded one between rows of two widths
loads hard (`Ref.loadedEnds`). The history's counts load as written.

Claimed by `Vt.ofDecoded_good` and `Vt.ofDecoded_renderable`/`Vt.ofDecoded_tabsOk`
(nothing bad comes out), `Vt.ofDecoded_of_good` (nothing good is rejected),
`Vt.ofDecoded_none_of_cols_zero` (a record of no columns is refused) and
`Vt.ofDecoded_rows_mismatch` (a grid of another length loads laid out at the record's row count)
in `packages/terminal/Terminal/Proofs/Vt/`. -/
private def Vt.ofDecoded (cols rows : Nat) (grid : Array Row) (cursor : Cursor) (pen : Pen)
    (modes : Modes) (top bot : Nat) (tabs : Array Bool) (sb : Ring)
    (altGrid : Option (Array Row × Saved)) (saved : Saved) (title : String)
    (g0Line g1Line shiftOut bell : Bool) (last : Option Char) (slots : Slots) (altKept : Array Row)
    (altSaved : Saved) (ends stashEnds keptEnds : Array End) (pushed taken erased : Nat) :
    Option Vt :=
  if h : Vt.dimsOk cols rows = true then
    let v :=
      (Vt.fitWithin
          { cols, rows, grid, cursor, pen, modes, top, bot, tabs, sb, altGrid, saved,
            title := Vt.titleFit title, g0Line, g1Line, shiftOut, bell,
            last := last.filter Vt.repeatable, slots, altKept, altSaved, pstate := .ground,
            u8need := 0, u8acc := 0, ends, stashEnds, keptEnds, pushed, taken, erased }
          h).confine
    if
        Vt.decodedOk v.cols v.rows v.cursor v.modes v.top v.bot v.sb v.altGrid v.saved v.altSaved
            v.slots &&
          Vt.decodedRenderable v.cols v.grid v.tabs v.altGrid v.altKept then
      some v
    else none
  else none

/-- Forget partial parser state (what a checkpoint deliberately does not persist — see
`Linger.Session.Checkpoint`). -/
def Vt.quiesce (v : Vt) :
    Vt := { v with
    pstate := .ground, u8need := 0, u8acc := 0 }

/-- What the terminal holds of a sequence or a character begun and not ended, which `Vt.quiesce`
forgets and `Vt.recall` gives back. -/
def Vt.begun (v : Vt) : Begun := { parser := v.pstate, need := v.u8need, bits := v.u8acc }

/-- The terminal `v` with the sequence or character `b` begun, whatever it held of one: none when no
terminal holds `b` (`Begun.fits`). A terminal quiesced recalls what it held as itself
(`Vt.recall_begun`), and what a terminal a session can hold recalls is another (`Vt.recall_live`).
-/
def Vt.recall (v : Vt) (b : Begun) : Option Vt :=
  if b.fits then
    some
      { v with
        pstate := b.parser, u8need := b.need, u8acc := b.bits }
  else none

/-- `v` is a state the decoder's door admits: `Vt.ofDecoded` of its own record returns it with its
partial parser state forgotten, and what it holds of a sequence or a character begun is something a
terminal holds (`Begun.fits`), as `Vt.recall` checks. Every state the door returns is one
(`Vt.decodable_of_ofDecoded`), and so is every one `Vt.recall` returns of one. -/
def Vt.Decodable (v : Vt) : Prop :=
  Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid v.saved
        v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved v.ends
        v.stashEnds v.keptEnds v.pushed v.taken v.erased =
      some v.quiesce ∧
    v.begun.fits = true

/-! ## Grid primitives (all total) -/

/-- Total row read; out of range is a blank row in the current pen. -/
def Vt.getRow (v : Vt) (y : Nat) : Row := v.grid.getD y (blankRow v.cols v.pen)

/-- Write one cell in place. `Array.modify` moves the row out of the grid before the
write, so a row only the grid holds is not copied, as it would be if read through
`getRow` and written back. `putCell_eq` (`packages/terminal/Terminal/Proofs/Vt/State.lean`) states that
read-then-write form, for every `y`. -/
private def Vt.putCell (v : Vt) (x y : Nat) (c : Cell) : Vt :=
  { v with grid := v.grid.modify y (·.setIfInBounds x c) }

/-- Total cell read; out of range is a default cell. -/
def Vt.getCell (v : Vt) (x y : Nat) : Cell := (v.getRow y).getD x default

/-- Repair the pairs a print or mark at column `x` of row `y` can break. In place, like
`putCell`; `mendRow_eq` states the read-then-write form. -/
private def Vt.mendRow (v : Vt) (x y : Nat) : Vt :=
  { v with grid := v.grid.modify y (·.mendNear x) }

/-- `g` with `c` at column `x` of row `y`. Never inlined, like each function below that says so: a
terminal built from its value is taken apart only as the next one is built, and so in place when
only the caller holds it, where a test between the two has each of its fields counted. -/
@[noinline]
private def putAt (g : Array Row) (x y : Nat) (c : Cell) : Array Row :=
  g.modify y (·.setIfInBounds x c)

/-- `putCell` as compiled code runs it (`putAt`). -/
private def Vt.putCellFast (v : Vt) (x y : Nat) (c : Cell) : Vt :=
  { v with grid := putAt v.grid x y c }

/-- `Vt.putCell` and `Vt.putCellFast` are the same function, so compiled code runs the latter:
local, as `putCell` is private, and before every caller. -/
private theorem Vt.putCell_eq_fast : @Vt.putCell = @Vt.putCellFast := rfl

attribute [local csimp] Vt.putCell_eq_fast

/-- `g` with the pairs at column `x` of row `y` repaired (`putAt`). -/
@[noinline]
private def mendAt (g : Array Row) (x y : Nat) : Array Row := g.modify y (·.mendNear x)

/-- `mendRow` as compiled code runs it (`mendAt`). -/
private def Vt.mendRowFast (v : Vt) (x y : Nat) : Vt := { v with grid := mendAt v.grid x y }

/-- `Vt.mendRow` and `Vt.mendRowFast` are the same function, so compiled code runs the latter:
local, as `mendRow` is private, and before every caller. -/
private theorem Vt.mendRow_eq_fast : @Vt.mendRow = @Vt.mendRowFast := rfl

attribute [local csimp] Vt.mendRow_eq_fast

/-- The ends of a screen `rows` high, row `y` ending `f y`. -/
private def endsBy (rows : Nat) (f : Nat → End) : Array End :=
  Array.ofFn (n := rows) fun y => f y.val

/-- `es` with row `y` ending `e`, grown with rows ending hard to reach it. -/
private def setEndAt (es : Array End) (y : Nat) (e : End) : Array End :=
  if y < es.size then es.setIfInBounds y e
  else (es ++ Array.replicate (y - es.size) End.hard).push e

/-- The state with row `y` ending `e`. -/
private def Vt.setEnd (v : Vt) (y : Nat) (e : End) : Vt := { v with ends := setEndAt v.ends y e }

/-- Once the head of row `y` may have changed, when `on`: the row above it, or, when `y` is the
main screen's row 0, the history's newest row, ending padded, ends soft unless it keeps its pad
before row `y` (`Ref.padsBefore`). -/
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

/-- `unpadAbove` as compiled code runs it: a row whose neighbour above ends otherwise, as almost
every row does, leaves the terminal as it is, and nothing is built. -/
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

/-- `Vt.unpadAbove` and `Vt.unpadAboveFast` are the same function, so compiled code runs the
latter: local, as `unpadAbove` is private, and before every caller. -/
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

/-- Scroll rows [top, bot] up by one, no questions asked about the current region: the grid, how
its rows end and the history, never the cursor (`Ref.Screen.scrollUp`). Rows that move together
keep how they end, and the blank row ends hard. The row the scroll leaves over the blank one keeps
its end, a padded one turning soft (`Ref.unpadded`), but under DL, which ends it hard; the row
above the region keeps its end, as the history's newest does when DL deletes the main screen's row
0, ending padded only before a glyph of two columns (`unpadAbove`). At the main screen's top the
evicted row goes into the history ending `e` when `allowSb` (LF, IND, NEL, a wrap and SU, whatever
the region's bottom); DL (not `allowSb`) drops it. -/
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

/-- The state with the grid `g`, its rows ending as `ends` says, and `evicted`, which ends `e`,
pushed onto its history when `into` (`putAt`): the history is taken out of the state first, so that
one only the caller holds is updated in place. -/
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

/-- `scrollUpPush` in place: what it reads of `v` is read first, so that a state and a history only
the caller holds are updated in place (`scrolled`), where `scrollUpPush`, which still reads `v` as
it pushes, copies the history's arrays for every row it pushes. -/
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

/-- `Vt.scrollUpPush` and `Vt.scrollUpPushFast` are the same function, so compiled code runs the
latter: local, as `scrollUpPush` is private, and before every caller. -/
private theorem Vt.scrollUpPush_eq_fast : @Vt.scrollUpPush = @Vt.scrollUpPushFast := by
  funext v top bot allowSb e
  rfl

attribute [local csimp] Vt.scrollUpPush_eq_fast

/-- `scrollUpPush` with the evicted row ending as it does. -/
private def Vt.scrollUpIn (v : Vt) (top bot : Nat) (allowSb : Bool) : Vt :=
  v.scrollUpPush top bot allowSb (v.rowEnd top)

/-- Scroll rows [top, bot] down by one: the grid and how its rows end (`Ref.Screen.scrollDown`).
Rows that move together keep how they end; the blank row and the row the scroll moves to the
region's bottom end hard, and the row above the region keeps its end, as the history's newest does
when the region's top is the main screen's row 0, a padded one turning soft before the blank row
(`Ref.unpadded`, `Ring.softenNewest`). -/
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

/-- Scroll the active region up; the evicted line goes to scrollback iff the region's top is the
screen's and we're not in alt. -/
private def Vt.scrollUp (v : Vt) : Vt := v.scrollUpIn v.top v.bot true

private def Vt.scrollDown (v : Vt) : Vt := v.scrollDownIn v.top v.bot

/-! ## Input-controlled repeats -/

/-- Apply `f` `count` times, but at most `cap` times (`repeatAtMost_eq_repeat`). A CSI
count is input and reaches 65535, so every caller passes as `cap` a screen measurement, the one
past which further repeats leave the screen as it is, or for REP a screenful, where linger stops
and xterm does not, and the screen's dimensions are clamped to [1, 1000]. -/
def Vt.repeatAtMost (v : Vt) (cap count : Nat) (f : Vt → Vt) : Vt :=
  (List.range (min count cap)).foldl (fun w _ => f w) v

/-! ## Cursor motion -/

/-- The state with the hold and the deferred wrap dropped. -/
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
  let nx := (Int.ofNat v.cursor.x + dx).toNat -- Int.toNat clamps at 0
  let ny := (Int.ofNat v.cursor.y + dy).toNat
  -- upward motion stops at the top margin unless it starts above it, and downward motion at
  -- the bottom margin unless it starts below it (the VT510's CUU and CUD, as xterm does)
  let lo := if v.cursor.y ≥ v.top then v.top else 0
  let hi := if v.cursor.y ≤ v.bot then v.bot else v.rows - 1
  { v with cursor := { x := min nx (v.cols - 1), y := min (max ny lo) hi, pending := false } }

/-- LF / IND: down one; scrolls when at the region bottom. -/
private def Vt.lineFeed (v : Vt) : Vt :=
  let v := v.clearPending
  if v.cursor.y == v.bot then v.scrollUp
  else
    if v.cursor.y + 1 < v.rows then { v with cursor := { v.cursor with y := v.cursor.y + 1 } }
    else v

/-- The state with the cursor a row down (`putAt`). -/
@[noinline]
private def Vt.rowDown (v : Vt) : Vt := { v with cursor := { v.cursor with y := v.cursor.y + 1 } }

/-- `lineFeed` as compiled code runs it (`rowDown`). -/
private def Vt.lineFeedFast (v : Vt) : Vt :=
  let v := v.clearPending
  if v.cursor.y == v.bot then v.scrollUp else if v.cursor.y + 1 < v.rows then v.rowDown else v

/-- `Vt.lineFeed` and `Vt.lineFeedFast` are the same function, so compiled code runs the latter:
local, as `lineFeed` is private, and before every caller. -/
private theorem Vt.lineFeed_eq_fast : @Vt.lineFeed = @Vt.lineFeedFast := rfl

attribute [local csimp] Vt.lineFeed_eq_fast

/-- RI: up one; scrolls down at the region top. -/
private def Vt.reverseIndex (v : Vt) : Vt :=
  let v := v.clearPending
  if v.cursor.y == v.top then v.scrollDown
  else { v with cursor := { v.cursor with y := v.cursor.y - 1 } }

private def Vt.carriageReturn (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := 0, pending := false, armed := false } }

/-- Set the column only (CHA/HPA): clamped, row untouched. -/
private def Vt.setCol (v : Vt) (x : Nat) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := min x (v.cols - 1), pending := false, armed := false } }

/-- BS: back a column, from the last column with the cursor held as from any other, dropping the
hold and the wrap, as DEC STD 070 has it (`Ref.Screen.backspace`); in the first column it stays. -/
private def Vt.backspace (v : Vt) : Vt :=
  { v with
    cursor :=
      { v.cursor with
        x := v.cursor.x - 1, pending := false, armed := false } }

/-- The first tab stop at or after column `i`, capped at the last column. -/
private def nextTabStop (tabs : Array Bool) (cols i : Nat) : Nat :=
  if i + 1 < cols then if tabs.getD i false then i else nextTabStop tabs cols (i + 1) else cols - 1
termination_by cols - i

/-- HT: to the next tab stop, or the last column, keeping the hold and the deferred wrap
(`Ref.Screen.tab`). -/
private def Vt.tab (v : Vt) : Vt :=
  { v with
    cursor := { v.cursor with x := min (nextTabStop v.tabs v.cols (v.cursor.x + 1)) (v.cols - 1) } }

/-- The last tab stop before column `x`, else column 0. -/
private def prevTabStop (tabs : Array Bool) : Nat → Nat
  | 0 => 0
  | x + 1 => if tabs.getD x false then x else prevTabStop tabs x

/-- CBT: to the previous tab stop, or the first column, dropping the hold and the wrap, as VTE does,
where xterm keeps them, its TabToPrevStop setting only the column. -/
private def Vt.backTab (v : Vt) : Vt :=
  -- the found stop is < cursor.x < cols already; the clamp makes the
  -- bound local so preserving `Good` needs no invariant
  { v with
    cursor :=
      { v.cursor with
        x := min (prevTabStop v.tabs v.cursor.x) (v.cols - 1), pending := false, armed := false } }

/-! ## Saving and restoring the cursor -/

/-- What DECSC saves of the state: the cursor with its hold and its deferred wrap, the pen, origin
mode and the character sets. -/
private def Vt.cursorSaved (v : Vt) : Saved :=
  { cur := v.cursor, pen := v.pen, origin := v.modes.origin, g0Line := v.g0Line, g1Line := v.g1Line,
    shiftOut := v.shiftOut }

/-- DECSC (`ESC 7`, `CSI s`, mode 1048 set): save the cursor, the pen, origin mode and the
character sets. -/
private def Vt.saveCursor (v : Vt) : Vt := { v with saved := v.cursorSaved }

/-- Restore a saved cursor, with its hold, deferred wrap, pen, origin mode and character sets. The
row is restored as saved, outside the scroll region under origin mode too (`Ref.Screen.restore`). -/
private def Vt.restoreFrom (v : Vt) (s : Saved) : Vt :=
  { v with
    cursor := s.cur, pen := s.pen, modes := { v.modes with origin := s.origin }, g0Line := s.g0Line,
    g1Line := s.g1Line, shiftOut := s.shiftOut }

/-- DECRC (`ESC 8`, `CSI u`, mode 1048 reset): restore what DECSC saved. -/
private def Vt.restoreCursor (v : Vt) : Vt := v.restoreFrom v.saved

/-! ## Printing -/

/-- A wrap (`Ref.Screen.wrapEnding`): CR and LF, the row the cursor leaves ending `e`, its line
running on into the row the cursor moves to, where the scroll at the region's bottom moves it, or
into the history, where the scroll of a region of one row pushes it; on the last row under the
region, where the cursor stays, no row ends `e`. -/
private def Vt.wrapEnding (v : Vt) (e : End) : Vt :=
  if v.cursor.y == v.bot then
    if v.top < v.bot then (v.carriageReturn.lineFeed).setEnd (v.bot - 1) e
    else v.carriageReturn.scrollUpPush v.top v.bot true e
  else
    if v.cursor.y + 1 < v.rows then (v.carriageReturn.lineFeed).setEnd v.cursor.y e
    else v.carriageReturn.lineFeed

/-- The deferred wrap resolved: a printable character wraps to the next line first where the wrap is
armed under autowrap (DECAWM), the row it leaves ending soft, keeps the hold and the wrap where the
wrap is armed with autowrap off, as the advance after it keeps them, and else drops the hold. -/
private def Vt.printWrap (v : Vt) : Vt :=
  if v.cursor.armed then if v.modes.wrap then v.wrapEnding .soft else v else v.clearPending

/-- An early wrap from the cursor's cell, which becomes a pad blank in pen `p`'s background: the
row is repaired, the row above unpadded (`unpadAbove`) and the wrap ends the row padded
(`Ref.Screen.wrapEarly`). -/
private def Vt.wrapEarly (v : Vt) (p : Pen) : Vt :=
  (((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y).unpadAbove
        v.cursor.y).wrapEnding
    .padded

/-- A wide character that cannot fit in the last column wraps early under autowrap, as Ghostty
1.4.0, kitty 0.51.1 and xterm 414 wrap it: the last cell becomes a pad, blank in the pen's
background, and the row ends padded. On a screen one column wide no row fits it, so it does not
wrap (`Ref.WrapsEarly`). The row above ends padded only before a glyph of two columns
(`unpadAbove`). -/
private def Vt.printWideWrap (v : Vt) (w : Nat) : Vt :=
  if w == 2 && 2 ≤ v.cols && v.cursor.x + 1 ≥ v.cols && v.modes.wrap then v.wrapEarly v.pen else v

/-- A row ending with a pad ends soft once a print takes the pad's place: one that covers the
last column, or one in insert mode, which shifts the pad off the row. Only how the rows end.
Inlined, so that `printAdvance`, which reads only the ends, builds no terminal for them. -/
@[inline]
private def Vt.printEnds (v : Vt) (w : Nat) : Vt :=
  { v with
    ends :=
      if (v.modes.insert || v.cursor.x + w ≥ v.cols) && v.rowEnd v.cursor.y == .padded then
        setEndAt v.ends v.cursor.y .soft
      else v.ends }

/-- IRM: shift the rest of the row right by `w`. Grid only. A pair pushed
off the row end loses its shadow, so the row is mended. -/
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

/-- Write the glyph (and its shadow cell if wide). Grid only.

A wide glyph with no room for its shadow stores a **blank** instead.
Reachable whenever autowrap is off — `printWideWrap` only pre-wraps when wrap
is on — and storing the glyph would leave a width-2 cell in the final column with no
shadow, which `Render.rowAnsi` cannot express: on replay the glyph would wrap to
the next row and the joining CRLF would scroll the whole grid. Half a glyph is not
displayable either, so a blank is what a terminal shows.

The write can equally orphan the *other* half of a pair it partly overwrote: a
narrow glyph over a wide base leaves that base's shadow behind, and any glyph
over a shadow leaves its base behind. Both are reachable by ordinary
redrawing over CJK text — no `ICH`/`DCH` needed, as deep fuzz seeds 24 and 139
(`failingDeep`) show — so the columns beside every print are mended.
Keeping the grid free of shapes the painter cannot express is what makes
`Renderable` an invariant rather than a hypothesis. -/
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

/-- Advance the cursor by `w`, holding on the glyph at the margin, where it arms the wrap under
autowrap and keeps an armed one (`Ref.Screen.print`); a row the print took the pad's place of ends
soft (`printEnds`). -/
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

/-- `printEnds` as compiled code runs it: a print that takes no pad's place, as almost none does,
leaves the terminal as it is. Never inlined: `printAdvanceFast` then takes the terminal apart once
nothing reads it any more, and so in place. -/
@[noinline]
private def Vt.printEndsFast (v : Vt) (w : Nat) : Vt :=
  if (v.modes.insert || v.cursor.x + w ≥ v.cols) && v.rowEnd v.cursor.y == .padded then
    { v with ends := setEndAt v.ends v.cursor.y .soft }
  else v

private theorem Vt.printEnds_eq_fast (v : Vt) (w : Nat) : v.printEnds w = v.printEndsFast w := by
  unfold Vt.printEnds Vt.printEndsFast
  split <;> rfl

/-- `printAdvance` in place: how the rows end is settled first, so that a terminal only the caller
holds is updated in place, where `printAdvance`, which still reads `v` as it builds the next one,
counts each of its fields for every character. -/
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

/-- `Vt.printAdvance` and `Vt.printAdvanceFast` are the same function, so compiled code runs the
latter: local, as `printAdvance` is private, and before every caller. -/
private theorem Vt.printAdvance_eq_fast : @Vt.printAdvance = @Vt.printAdvanceFast := by
  funext v w
  unfold Vt.printAdvance Vt.printAdvanceFast
  rw [← Vt.printEnds_eq_fast]
  rfl

attribute [local csimp] Vt.printAdvance_eq_fast

/-- The codepoint a print actually stores: charset translation, DEC Special Graphics as the
VT100's table has it (`Ref.decGraphic`), then control neutralization. A named stage so a proof
never has to peel these two `if`s out of `print`'s width scrutinee — `split` picks the first
splittable term it finds, which would otherwise be the charset test rather than the width test. -/
private def Vt.printChar (v : Vt) (ch : Char) : Char :=
  printableChar
    (if (v.shiftOut && v.g1Line) || (!v.shiftOut && v.g0Line) then Ref.decGraphic ch else ch)

/-- The column of the glyph a mark joins (`Ref.Screen.target`): the cursor's while it holds there,
else the one before it, or the glyph of two columns left of that when it holds a shadow past the
first column. -/
private def Vt.markCol (v : Vt) : Nat :=
  let cx0 := if v.cursor.pending then v.cursor.x else v.cursor.x - 1
  if (v.getCell cx0 v.cursor.y).width == 0 && cx0 != 0 then cx0 - 1 else cx0

/-- Whether the regional indicator `c` joins the glyph a mark joins (`markCol`) as a flag's second
half: the cursor holds or stands past the first column, and that glyph is a regional
indicator with no marks (`Ref.Screen.type`). -/
private def Vt.joinsFlag (v : Vt) (c : Char) : Bool :=
  let g := v.getCell v.markCol v.cursor.y
  Ref.regional c && (v.cursor.pending || v.cursor.x != 0) && Ref.regional g.base && g.marks.isEmpty

/-- Whether the mark `c` makes the glyph it joins (`markCol`) two columns wide: one column wide
with fewer than eight marks, the glyph takes two with `c` among them (`Ref.glyphWidth`). -/
private def Vt.widens (v : Vt) (c : Char) : Bool :=
  let g := v.getCell v.markCol v.cursor.y
  g.marks.length < 8 && g.width == 1 && Ref.glyphWidth g.base (g.marks ++ [c]) == 2

/-- A combining mark attaches to the cell before the cursor — and to a wide
glyph's **base**, never to its shadow.

Capped at 8: an adversarial mark stream must not grow a cell.

The shadow redirect is what lets a mark on the final column round-trip. A
shadow is a blank continuation cell that a repaint re-creates from its base, so
`Render.rowAnsi` cannot carry marks parked there, `Render.rowText` skips them
outright (so `linger capture --history` would never show them), and at the right margin the
cursor holds on the shadow — the one position no absolute
cursor move can address.

Under `Renderable` (preserved by `renderable_step`) a column-0 shadow cannot occur; `markCol`'s
`cx0 != 0` guard keeps the step-left total without that hypothesis.

A mark on the last cell of a row that ends padded, its pad, ends the row soft (`printEnds`). -/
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

/-- The glyph `g` of two columns laid at the cursor with its shadow, the row repaired, a padded end
it reaches ending soft, the cursor past it or held on it at the last column, where it arms the wrap
under autowrap and keeps an armed one, and the row above unpadded (`Ref.Screen.lay`). -/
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

/-- The glyph the mark `c` joins (`markCol`), with `c` among its marks, laid two columns wide in
its own pen (`layWide`): from its column when a column follows it, after an early wrap from its
column in its pen (`wrapEarly`) under autowrap on a screen two columns wide or more, and else not
at all (`Ref.Screen.widen`). -/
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

/-- Place one printable character at the cursor, handling the deferred wrap, wide characters, insert
mode, a row that ends with a pad (`printAdvance`), the row above, which ends padded only before a
glyph of two columns (`unpadAbove`), and combining marks. A regional indicator after a regional
indicator with no marks joins it as a mark does (`joinsFlag`), and a mark that makes the glyph it
joins two columns wide widens it (`widens`, `printWiden`). A character that takes a cell is then
the one REP repeats, as it came, before its character set draws it, as xterm keeps it, when REP
may repeat it (`Vt.repeatable`), as the door asks of a restored one and as every character that
takes a cell is (`repeatable_print`); a mark leaves the one before it, and a format character
leaves none (`isFormatter`). -/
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

/-! ## Erase / insert / delete -/

/-- Erase columns `[from_, to_)` of row `y` in place, every column sharing one blank
cell, the row ending hard when its last cell is erased (`Ref.Screen.erase`), and the row above
ending padded only before a glyph of two columns (`unpadAbove`). `eraseRowSpan_eq` states the
read-then-write form with a blank per column. -/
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

/-- EL: erase right of the cursor (0), left of it (1) or all of the line (2), with the pen
(ECMA-48 8.3.41); any other mode, which ECMA-48 does not define, erases nothing, as Ghostty,
kitty, VTE, tmux and xterm ignore it. -/
private def Vt.eraseLine (v : Vt) (mode : Nat) : Vt :=
  match mode with
  | 0 => v.eraseRowSpan v.cursor.y v.cursor.x v.cols
  | 1 => v.eraseRowSpan v.cursor.y 0 (v.cursor.x + 1)
  | 2 => v.eraseRowSpan v.cursor.y 0 v.cols
  | _ => v

/-- ED: erase below the cursor (0), above it (1) or all of the screen (2), with the pen
(ECMA-48 8.3.39); 3, xterm's Erase Saved Lines, which `xterm-256color` declares (`E3`), erases
the history and leaves the screen; and any other mode, which neither defines, erases nothing, as
VTE, tmux and xterm ignore it, where Ghostty and kitty read 22 as pushing the screen into the
history, then clearing it. -/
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
      sb := {}, erased := v.erased + 1 } -- the one request that erases history
  | _ => v

/-- IL: insert blank lines at the cursor row, within the region, and move the cursor to the line
home position, column 0 (ECMA-48 8.3.67). Outside the region it does nothing. -/
private def Vt.insertLines (v : Vt) (n : Nat) : Vt :=
  if v.cursor.y < v.top || v.cursor.y > v.bot then v
  else (v.repeatAtMost (v.bot - v.cursor.y + 1) n (·.scrollDownIn v.cursor.y v.bot)).carriageReturn

/-- DL: delete lines at the cursor row, within the region, and move the cursor to the line home
position, column 0 (ECMA-48 8.3.32). Outside the region it does nothing. -/
private def Vt.deleteLines (v : Vt) (n : Nat) : Vt :=
  if v.cursor.y < v.top || v.cursor.y > v.bot then v
  else
    (v.repeatAtMost (v.bot - v.cursor.y + 1) n (·.scrollUpIn v.cursor.y v.bot false)).carriageReturn

/-- DCH: delete `n` characters at the cursor, the rest of the row moving left and blanks coming in
at its end, which ends hard, and the row above ending padded only before a glyph of two columns
(`unpadAbove`). -/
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

/-- ICH: insert `n` blank characters at the cursor, the rest of the row moving right and off its
end: the row ends hard when every cell from the cursor is blank, and soft when it ended with a
pad, which the move pushes off; the row above ends padded only before a glyph of two columns
(`unpadAbove`). -/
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

/-! ## SGR -/

/-- A 256-colour palette index, saturating at 255. -/
private def color256 (n : Nat) : Color := .idx (UInt8.ofNat (min n 255))

/-- One single-number SGR code: a reset, an attribute or a 16-colour index; others are no-ops.
SGR 21 underlines doubly and 22 ends bold and faint, as ECMA-48 says. -/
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

/-- A code given a sub-parameter `k`: `4:k`, kitty's underline style, none for 0, double for 2
and single for 1 and 3 to 5, since linger draws no curled, dotted or dashed underline; any other
code given one has no effect. -/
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

/-- Apply an SGR parameter list; an empty one resets. `38`/`48` take `5;n` or `2;r;g;b`, or
`2:id:r:g:b` with the colour-space id ignored, from their sub-parameters alone when a colon follows
the code, skipped with them when they are too few, and otherwise from the parameters that follow,
either separator; `58`, the underline's colour, which linger does not keep, takes its colour as
they do and changes nothing, and with none is skipped alone, so that no value of its colour reads
as a code of its own; a code with sub-parameters goes to `sgrSub` with the first, and the rest are
skipped, so that no sub-parameter reads as a code of its own; other codes go to `sgrAttr`. -/
private def Vt.applySgr (v : Vt) (params : List (Nat × Bool)) : Vt :=
  -- (value, isSubParam)
  let rec go (p : Pen) : List (Nat × Bool) → Pen
    | [] => p
    | (_, true) :: rest => go p rest
    | (n, false) :: rest =>
      -- extended color: consume its argument chain; 58's colour, the underline's, sets nothing
      if n == 38 || n == 48 || n == 58 then
        let set := fun (c : Color) =>
          if n == 38 then { p with fg := c } else if n == 48 then { p with bg := c } else p
        match rest with
        | (5, true) :: (idx, true) :: r | (5, false) :: (idx, _) :: r => go (set (color256 idx)) r
        -- truecolour; four colon sub-arguments lead with a colour-space id, which is skipped
        | (2, _) :: (_, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, false) :: (r1, _) :: (g1, _) :: (b1, _) :: r =>
          let c :=
            Color.rgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
              (UInt8.ofNat (min b1 255))
          go (set c) r
        -- with no colour, 58 is skipped alone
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

/-! ## Alt screen -/

/-- Show the alternate screen, unless it is shown (mode 47 set, `Ref.Screen.toAlt`): stash the main
grid with how its rows end and what DECSC saved for it, and show the alternate grid as it was
left, with how its rows end and what DECSC saved for it. The cursor, the pen, the modes, the
scroll region and the character sets stay. -/
private def Vt.toAlt (v : Vt) : Vt :=
  if v.altGrid.isSome then v -- already there
  else
    { v with
      altGrid := some (v.grid, v.saved), grid := v.altKept, saved := v.altSaved, altKept := #[],
      altSaved := {}, stashEnds := v.ends, ends := v.keptEnds, keptEnds := #[] }

/-- Show the main screen, if the alternate one is shown (mode 47 reset, `Ref.Screen.toMain`): keep
the alternate grid as it is, with how its rows end and what DECSC saved for it, and show the main
grid as it was stashed, with how its rows end and what DECSC saved for it. The rest stays, as
`toAlt` keeps it. -/
private def Vt.toMain (v : Vt) : Vt :=
  match v.altGrid with
  | none => v
  | some (g, s) =>
    { v with
      altGrid := none, grid := g, saved := s, altKept := v.grid, altSaved := v.saved,
      ends := v.stashEnds, keptEnds := v.ends, stashEnds := #[] }

/-- The screen blank in the pen's background, every row ending hard, the cursor neither holding nor
waiting to wrap, as ED 2 clears it. -/
private def Vt.cleared (v : Vt) : Vt :=
  { v with
    grid := Array.replicate v.rows (blankRow v.cols v.pen),
    cursor :=
      { v.cursor with
        pending := false, armed := false },
    ends := #[] }

/-- Mode 1049 set (`Ref.Screen.enterAlt`): save the cursor as DECSC does, for the screen shown, show
the alternate screen and clear it, whichever screen was shown. -/
private def Vt.enterAlt (v : Vt) : Vt := v.saveCursor.toAlt.cleared

/-- Mode 1047 reset (`Ref.Screen.leaveAltClear`): clear the alternate screen, if it is shown, then
show the main screen. -/
private def Vt.leaveAltClear (v : Vt) : Vt :=
  if v.altGrid.isSome then v.cleared.toMain else v.toMain

/-- Mode 1049 reset (`Ref.Screen.leaveAlt`): show the main screen, then restore what DECSC saved for
it, whichever screen was shown. -/
private def Vt.leaveAlt (v : Vt) : Vt := v.toMain.restoreCursor

/-! ## Resize (truncate/pad; no reflow — see header) -/

/-- Truncate or pad one row, then repair it: truncation can cut a wide pair in
half. Built as a map over the target columns rather than `extract`/`++` so the
result's width and cell contents are one step from the definition — the proofs
(`rowOk_resizeRow`) would otherwise be index arithmetic over two array shapes.
Column `i` keeps its cell when the old row had one, and is a blank otherwise. -/
private def resizeRow (row : Row) (cols : Nat) (p : Pen) : Row :=
  Row.mend
    ((Array.range cols).map (fun i => if i < row.size then row.getD i default else Cell.erased p))

/-- A cell as a repaint can reproduce it. Every clause is one field of
`CellOk` (`packages/terminal/Terminal/Proofs/Vt/Renderable.lean`), so `cellOk_cellFit` needs no
hypothesis — which is the whole point: `sb` rows are the one place in a `Vt` that no stated
invariant covers (`Vt.resize` re-fits the grid and the rows it takes back onto it, and leaves the
rest of the ring alone), and the repaint is stated of every `Vt`, whose ring may hold any cells.

**The width-0 branch is load-bearing.** A shadow must stay a shadow: collapsing
it to `charWidth ' ' = 1` would shift every pair after it one column left. Same
discipline as `Vt.printableChar` on store, one field further out. -/
private def cellFit (c : Cell) : Cell :=
  let base := printableChar c.base
  let marks := Ref.keptMarks base c.marks
  { base := base, width := if c.width == 0 then 0 else Ref.glyphWidth base marks, marks,
    pen := c.pen }

/-- A ring row at the session's width, reproducible unconditionally: the history a repaint
sends, and a row a grow takes back from the history onto the screen.

**Not** `resizeRow`: that copies cells verbatim, so its `RowOk` carries a
`∀ x, CellOk (row.at x)` hypothesis — and the ring is exactly where that
hypothesis is unavailable. `Row.mend` then repairs the pair a truncation can
halve. -/
private def fitRow (row : Row) (cols : Nat) : Row :=
  Row.mend ((Array.range cols).map (fun i => cellFit (row.at i)))

/-- The history without its newest `p` rows, oldest first: the rows a grow takes back onto the
screen leave it. -/
private def Ring.dropNewest (rg : Ring) (p : Nat) : Ring :=
  if p = 0 then rg
  else
    { data := (rg.toList.take (rg.toList.length - p)).toArray,
      ends := (rg.endsList.take (rg.endsList.length - p)).toArray }

/-- The top `k` rows of `g`, each with how it ends, of a screen `rows0` high whose rows end as
`es` records: as it did, at any width. -/
private def topRows (g : Array Row) (es : Array End) (rows0 k : Nat) : List (Row × End) :=
  (g.toList.take k).zip ((List.range k).map fun i => endOf es rows0 i)

/-- The history a resize leaves, `r`, its newest row ending hard at another width (`same` false),
and when a grow took rows back (`taken`) and left there a row not `c` columns wide
(`resizedHistory`). -/
private def Ring.resized (r : Ring) (c : Nat) (same taken : Bool) : Ring :=
  { r with
    ends :=
      if !same || (taken && (r.data.getD r.newestAt #[]).size != c) then r.hardenNewest.ends
      else r.ends }

/-- How the rows of `reshape g back k r c` end, `g`'s ending as `es` records on a screen `rows0`
high and the rows `back` as `backEnds` lists: as they did, each moving with its row, when the width
stays (`same`), and every one hard at another, where the rows are cut or padded. -/
private def reshapeEnds (es : Array End) (rows0 : Nat) (backEnds : List End) (k r : Nat)
    (same : Bool) : Array End :=
  if same then
    endsBy r fun j =>
      if j < backEnds.length then backEnds.getD j .hard
      else endOf es rows0 (j - backEnds.length + k)
  else #[]

/-- A screen's rows at height `r` and width `c`: the rows `back` taken from history first, then
the old rows from row `k` on, cut or padded to the width, then blank rows. A map over the target
rows for the reason `resizeRow` is one: the result's height and each of its rows are one step
from the definition (`getD_reshape`). -/
private def reshape (g : Array Row) (back : List Row) (k r c : Nat) : Array Row :=
  (Array.range r).map fun j =>
    if j < back.length then back.getD j #[]
    else
      if j - back.length + k < g.size then resizeRow (g.getD (j - back.length + k) #[]) c {}
      else blankRow c {}

/-- A cursor moved to row `y` of a screen `c` columns wide from one `c0` wide, its column
clamped. A held cursor stays held, at the last column, with its deferred wrap, unless the screen
widens, as xterm keeps it; on a wider screen the cursor moves past the character it holds on, as
tmux places it, so that the next character lands after that one in both. -/
private def Cursor.refit (cur : Cursor) (c0 c y : Nat) : Cursor :=
  { x := if cur.pending && decide (c0 < c) then min (cur.x + 1) (c - 1) else min cur.x (c - 1), y,
    pending := cur.pending && decide (c ≤ c0), armed := cur.armed && decide (c ≤ c0) }

/-- Resize to clamped dimensions without reflow, keeping what xterm 414's `ScreenResize` and
tmux 3.8's `screen_resize_y` (each in screen.c) keep of the main screen. The same size changes
nothing. A shrink drops the rows below the cursor first, then moves into history, oldest first
and as they were, only as many top rows as keep the cursor's row on the screen, and the cursor
stays on its row. A grow takes back onto the top as many of the history's newest rows as it adds
and the history holds, fitted to the width (`fitRow`); the rows and the cursor move down by as
many, and blank rows fill the rest at the bottom. Cells are cut or padded to the width, and a
wide character cut in half is mended, where tmux reflows the rows; a held cursor moves as
`Cursor.refit` says. The scroll region becomes the whole screen, as xterm resets it, where tmux
keeps it when only the width changes. The tab stops stay at the same width, as in both, and are
reset to every eighth column at another, as tmux resets them, where xterm keeps them. How each row
ends moves with it, into the history and back, while the width stays, but a padded row a grow
takes back whose pad the fit cuts off ends hard (`takenEnd`); at another width every row of the
screens ends hard. The rows a shrink moves into the history keep their ends at any width, and so
do the history's rows, but for its newest, which ends hard at another width and when a grow takes
rows back and leaves there a row not as wide as the screen (`Ring.resized`).

The alternate screen keeps no history, as in tmux: the rows that leave it are dropped, and a
grow takes none back onto it. The main screen behind it is resized at once, by the same rule, at
its saved cursor; tmux resizes it only when the alternate screen is left, and for 1047 and 47,
which leave with the alternate screen's cursor, at that one. xterm 414 guards none of this by
buffer (screen.c 2339): it saves the alternate screen's top rows into the history the screens
share and takes history back onto it, and reallocates the main screen at the alternate cursor's
row without saving any of its rows (2322-2331). The alternate screen kept behind the main one is cut
or padded at its bottom, since no cursor stands on it. The rows DECSC saved for either screen are
clamped here, where both clamp them when they are restored, and origin mode is kept, where xterm
clears it (2461).

A change of size closes an open synchronized update (2026), as the client's terminal, resized
with the session, closes its own (`Render.syncReset`), so that the copy answers DECRQM as that
terminal does; every other mode is kept. -/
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

/-! ## CSI dispatch -/

/-- CSI parameter `i`, reading an omitted or zero value as the given default. -/
private def CsiState.arg (s : CsiState) (i default_ : Nat) : Nat :=
  match (s.params.getD i (0, false)).1 with
  | 0 => default_
  | n => n

/-- The mouse encoding after the mode of encoding `e` is set when `on`, else reset, from `old`:
`e` when set; none when reset and `e` is the one selected; else `old`, as xterm, tmux and VTE keep
the encoding selected through the reset of another (`Ref.Seq.act`). -/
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

/-- XTSAVE of mode `n`: its slot takes what the modes hold of it (`Vt.Ref.saveSlot`). -/
private def Vt.saveMode (v : Vt) (n : Nat) : Vt :=
  { v with slots := Ref.saveSlot v.modes v.slots n }

/-- The mouse protocol a slot restores, `p`, when a program sets it, X10's (9), 1000, 1002 or
1003, and none for any other, which no sequence sets. -/
private def protocolOf (p : Nat) : Nat := if p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003 then p else 0

/-- XTRESTORE of mode `n` (`Stream.restoreSeqs`): the mode set or reset as XTSAVE saved it, the
keypad's (66) among them, origin mode's homing the cursor as its setting does; the mouse
protocol X10's mode (9) or 1000 to 1003 saved, when a program sets it, and none otherwise; the
encoding saved; and nothing for any other mode. -/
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

/-- SM/RM apply collected mode numbers in order, retaining each mode's existing
side effects. Unknown numbers (including omitted zero parameters) are no-ops. -/
private def Vt.setModes (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) : Vt :=
  ps.foldl (fun w p => w.setMode priv p.1 on) v

/-- Whether the final byte takes the collector's private marker: none, or `?` with DECSET and
DECRST (`h`, `l`), with DECSED and DECSEL (`J`, `K`), which erase as ED and EL do, since nothing
is ever protected (DECSCA), and with XTRESTORE and XTSAVE (`r`, `s`). Linger implements no
other marked sequence, so one ends with no effect: XTSMGRAPHICS (`CSI ? Pi ; Pa ; Pv S`) and
XTRMTITLE (`CSI > Pm T`) among them. -/
private def CsiState.takes (s : CsiState) (final : UInt8) : Bool :=
  s.priv == 0 ||
    s.priv == 0x3F &&
      (final == 0x68 || final == 0x6C || final == 0x4A || final == 0x4B || final == 0x72 ||
        final == 0x73)

private def Vt.csiDispatch (v : Vt) (s : CsiState) (final : UInt8) : Vt :=
  if s.ignore || !s.takes final then v
  else
    let a1 := s.arg 0 1 -- first arg, default 1
    -- Repeat counts stop where the screen stops changing (`repeatAtMost`): CHT/CBT reach
    -- a margin within `cols` moves and SU/SD blank the region within its height. Like
    -- tmux, SU therefore pushes at most one region of history. REP stops at a screenful,
    -- where xterm goes on, and SCOSC acts only without a parameter, the VT510's form.
    match final with
    | 0x40 => (v.insertChars a1).clearPending -- @ ICH
    | 0x41 => v.moveRel 0 (-(Int.ofNat a1)) -- A CUU
    | 0x42 => v.moveRel 0 (Int.ofNat a1) -- B CUD
    | 0x43 => v.moveRel (Int.ofNat a1) 0 -- C CUF
    | 0x44 => v.moveRel (-(Int.ofNat a1)) 0 -- D CUB
    | 0x45 => (v.moveRel 0 (Int.ofNat a1)).carriageReturn -- E CNL
    | 0x46 => (v.moveRel 0 (-(Int.ofNat a1))).carriageReturn -- F CPL
    | 0x47 => v.setCol (a1 - 1) -- G CHA
    | 0x48 => v.moveTo (s.arg 1 1 - 1) (a1 - 1) -- H CUP
    | 0x49 => v.repeatAtMost v.cols a1 Vt.tab -- I CHT
    | 0x4A => -- J ED: its modes 0 to 2 drop the hold and the wrap, as DEC STD 070's D.6 has it
      if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending else v.eraseScreen (s.arg 0 0)
    | 0x4B => -- K EL, likewise
      if s.arg 0 0 ≤ 2 then (v.eraseLine (s.arg 0 0)).clearPending else v.eraseLine (s.arg 0 0)
    | 0x4C => v.insertLines a1 -- L IL
    | 0x4D => v.deleteLines a1 -- M DL
    | 0x50 => (v.deleteChars a1).clearPending -- P DCH
    | 0x53 => v.repeatAtMost (v.bot - v.top + 1) a1 Vt.scrollUp -- S SU
    | 0x54 => -- T SD, or with more parameters xterm's XTHIMOUSE, which linger does not implement
      if s.params.size ≤ 1 then v.repeatAtMost (v.bot - v.top + 1) a1 Vt.scrollDown else v
    | 0x58 => (v.eraseChars a1).clearPending -- X ECH
    | 0x5A => v.repeatAtMost v.cols a1 Vt.backTab -- Z CBT
    | 0x60 => v.setCol (a1 - 1) -- ` HPA
    | 0x61 => v.moveRel (Int.ofNat a1) 0 -- a HPR
    | 0x62 => -- b REP: the character before, at most a screenful of times
      match v.last with
      | some c => v.repeatAtMost (v.cols * v.rows) a1 (·.print c)
      | none => v
    | 0x64 => v.moveTo v.cursor.x (a1 - 1) -- d VPA, relative to DECOM's origin
    | 0x65 => v.moveRel 0 (Int.ofNat a1) -- e VPR
    | 0x66 => v.moveTo (s.arg 1 1 - 1) (a1 - 1) -- f HVP
    | 0x67 => -- g TBC
      match s.arg 0 0 with
      | 0 => { v with tabs := v.tabs.setIfInBounds v.cursor.x false }
      | 3 => { v with tabs := Array.replicate v.cols false }
      | _ => v
    | 0x68 => v.setModes (s.priv == 0x3F) s.params.toList true -- h SM
    | 0x6C => v.setModes (s.priv == 0x3F) s.params.toList false -- l RM
    | 0x6D => v.applySgr s.params.toList -- m SGR
    | 0x72 => -- r DECSTBM, or with `?` XTRESTORE
      if s.priv == 0x3F then s.params.toList.foldl (fun w p => w.restoreMode p.1) v
      else
        let t := s.arg 0 1 - 1
        -- a bottom past the screen is its last row, as Ghostty, kitty, VTE, tmux and xterm read it
        let b := min (s.arg 1 v.rows) v.rows - 1
        if t < b && b < v.rows then
          Vt.moveTo
            { v with
              top := t, bot := b }
            0 0
        else v
    | 0x73 => -- s SCOSC, with no parameter, or with `?` XTSAVE
      if s.priv == 0x3F then s.params.toList.foldl (fun w p => w.saveMode p.1) v
      else if s.params.isEmpty then v.saveCursor else v
    | 0x75 => v.restoreCursor -- u SCORC, with any parameters
    | _ => v -- DA/DSR/CPR/… : queries we don't act on

/-! ## Byte-at-a-time parser -/

/-- A separator closes a parameter, including an omitted one. The empty-prefix
case still contributes a slot; otherwise `CSI ;5H` would be read as `CSI 5H`. -/
private def csiPush (s : CsiState) (sub : Bool) : CsiState :=
  if s.params.size ≥ 30 then
    { s with
      ignore := true, cur := 0, haveCur := false }
  else
    { s with
      params := s.params.push (min s.cur 65535, s.curSub), cur := 0, curSub := sub,
      haveCur := false }

/-- The collector as a final byte closes it: its digits, or a trailing omitted parameter, closed
as `csiFinish` closes them. -/
private def CsiState.close (s : CsiState) : CsiState :=
  if s.haveCur then
    (if s.params.size ≥ 30 then { s with ignore := true }
    else { s with params := s.params.push (min s.cur 65535, s.curSub) })
  else
    match s.params.toList with
    | [] => s
    | _ :: _ => csiPush s false

private def Vt.csiFinish (v : Vt) (s : CsiState) (final : UInt8) : Vt :=
  -- A final byte closes digits or a trailing omitted parameter. With no digits
  -- and no separator there is no explicit parameter to close.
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

/-- OSC 0 and OSC 2 set the window title to the payload after the first `;`, cut between glyphs to
the bytes a title holds (`Cut.title`), or to the empty title without one; a payload that is not
UTF-8 sets nothing. The payload is split as bytes, which splits its text the same way since `;`
is ASCII. -/
private def Vt.oscFinish (v : Vt) (acc : Array UInt8) : Vt :=
  let v := { v with pstate := .ground }
  match acc.toList with
  | [0x30] | [0x32] => { v with title := "" }
  | 0x30 :: 0x3B :: text | 0x32 :: 0x3B :: text =>
    match Cut.title text with
    | some title => { v with title }
    | none => v
  | _ => v

/-- Handle a C0 control byte (valid in most parser states). SUB prints `␦` (U+2426), the reversed
question mark DEC's VT220 and VT520 show for it, as VTE and xterm draw it, which REP then does not
repeat (`Vt.settle`). -/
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

/-- CAN and SUB cancel the sequence or string in progress, as DEC's terminals and parser and xterm
read them, where ECMA-48 has CAN mark the data before it as in error and SUB stand for a character
in error: back in ground, where SUB then prints `␦` (`Vt.ctl`). -/
private def Vt.cancel (v : Vt) (b : UInt8) : Vt := Vt.ctl { v with pstate := .ground } b

/-- A byte from 0x80 that a sequence `p` meets and does not fold (`fold`): a C1 byte, 80 to 9F,
which waits for the byte after it (`PState.c1`), or FF, which drops the sequence, as xterm's
decoder reads U+FFFD there. -/
private def Vt.high (v : Vt) (p : PState) (b : UInt8) : Vt :=
  { v with pstate := if b < 0xA0 then .c1 p else .ground }

/-- One decoded codepoint reaches the screen: a C1 control, U+0080 to U+009F, is ignored, as
xterm ignores one in UTF-8 mode, and any other prints. `Char.ofNat` is total;
invalid codepoints (surrogates, > U+10FFFF) print as U+FFFD. -/
private def Vt.acceptChar (v : Vt) (n : Nat) : Vt :=
  if 0x80 ≤ n ∧ n < 0xA0 then v
  else if n.isValidChar then v.print (Char.ofNat n) else v.print '\uFFFD'

/-- Ground state: printables, C0, ESC, and UTF-8 assembly. DEL is ignored, as after
ESC, after an intermediate and inside CSI. A byte that continues the character the decoder holds
reaches here only when it fits (`Vt.abortUtf8` ends one it does not); a byte that begins no
character, from 80 to C1 or from F5, prints U+FFFD, one for each such byte, as Unicode §3.9 has a
decoder replace a maximal subpart. -/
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
            -- the clamp keeps the accumulator's bound trivial; valid sequences never reach it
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

/-- The state with the UTF-8 decoder holding `acc` and awaiting `need` bytes (`putAt`). -/
@[noinline]
private def Vt.holdUtf8 (v : Vt) (need acc : Nat) :
    Vt := { v with
    u8need := need, u8acc := acc }

/-- `stepGround` as compiled code runs it: what a byte of a UTF-8 character leaves is built in
place (`holdUtf8`). -/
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

/-- `Vt.stepGround` and `Vt.stepGroundFast` are the same function, so compiled code runs the
latter: local, as `stepGround` is private, and before `step`. -/
private theorem Vt.stepGround_eq_fast : @Vt.stepGround = @Vt.stepGroundFast := rfl

attribute [local csimp] Vt.stepGround_eq_fast

/-- After ESC, reading the byte folded (`fold`): CAN and SUB cancel it, a C1 byte or FF meets
`Vt.high`, and a C0 control executes with the ESC still pending, as DEC's parser and xterm read
it. -/
private def Vt.stepEsc (v : Vt) (b : UInt8) : Vt :=
  let b := fold b
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if 0x80 ≤ b then v.high .esc b
    else
      match b with
      | 0x5B => { v with pstate := .csi {} } -- [
      | 0x5D => { v with pstate := .osc #[] false } -- ]
      | 0x50 | 0x5E | 0x5F => { v with pstate := .str false false } -- P ^ _
      | 0x58 => { v with pstate := .str true false } -- X SOS
      | 0x37 => { v.saveCursor with pstate := .ground } -- 7 DECSC
      | 0x38 => { v.restoreCursor with pstate := .ground } -- 8 DECRC
      | 0x44 => { v.lineFeed with pstate := .ground } -- D IND
      | 0x45 => { (v.carriageReturn).lineFeed with pstate := .ground } -- E NEL
      | 0x48 =>
        { v with
          tabs := v.tabs.setIfInBounds v.cursor.x true, -- H HTS
          pstate := .ground }
      | 0x4D => { v.reverseIndex with pstate := .ground } -- M RI
      | 0x63 => -- c RIS: resets the terminal and erases its history; keeps the title and the
        -- history's counts, which count the erasure
        { Vt.init v.cols v.rows with
          title := v.title, bell := v.bell, pushed := v.pushed, taken := v.taken,
          erased := v.erased + 1 }
      | 0x3D =>
        { v with
          modes := { v.modes with appKeypad := true }, pstate := .ground }
      | 0x3E =>
        { v with
          modes := { v.modes with appKeypad := false }, pstate := .ground }
      | 0x1B | 0x7F => v -- ESC ESC and DEL: stay
      | _ =>
        if b ≥ 0x20 && b ≤ 0x2F then { v with pstate := .escInter b }
        else if b ≥ 0x30 && b ≤ 0x7E then { v with pstate := .ground } else v.ctl b

/-- Consume ESC intermediates until a final byte, reading each byte folded (`fold`). Only single
'(' / ')' designations are interpreted; a second intermediate marks the sequence unsupported
without accumulating bytes. CAN and SUB cancel it, a C1 byte or FF meets `Vt.high`, a C0 control
executes with the sequence pending, and DEL keeps it pending. -/
private def Vt.stepEscInter (v : Vt) (i b : UInt8) : Vt :=
  let b := fold b
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if 0x80 ≤ b then v.high (.escInter i) b
    else
      if b ≥ 0x30 && b ≤ 0x7E then
        let v := { v with pstate := .ground }
        if i == 0x28 then { v with g0Line := b == 0x30 } -- ESC ( 0 / B
        else
          if i == 0x29 then { v with g1Line := b == 0x30 } -- ESC ) 0 / B
          else v
      else
        if b == 0x1B then { v with pstate := .esc }
        else
          if b ≥ 0x20 && b ≤ 0x2F then { v with pstate := .escInter 0 }
          else if b < 0x20 then v.ctl b else { v with pstate := .escInter i }

/-- A sequence's first parameter, as `csiFinish` would close it at its final byte: the first
closed parameter, or else the one being read, or 0 when there is none. -/
private def CsiState.first (s : CsiState) : Nat :=
  match s.params.toList with
  | p :: _ => p.1
  | [] => if s.haveCur then min s.cur 65535 else 0

/-- The cursor's shape after a sequence with an intermediate byte ends with `final`: DECSCUSR
(`CSI Ps SP q`, no private marker and one intermediate) sets it to `Ps` when that is 0 to 6, as
the VT520 and `ctlseqs` define them (`Ref.Seq.act`), and to 0 when it is 7, xterm's cursor as its
resources set it, a steady block by default, which the model reads as the cursor it starts with,
and leaves it otherwise; every other such sequence leaves it. -/
private def CsiState.shape (s : CsiState) (final : UInt8) (old : Fin 7) : Fin 7 :=
  if final == 0x71 && s.inter == 0x20 && s.priv == 0 && !s.ignore then
    if h : s.first < 7 then ⟨s.first, h⟩ else if s.first == 7 then 0 else old
  else old

/-- Whether the cursor blinks after a sequence with an intermediate byte ends with `final`, from
`old`: DECSCUSR of a shape it sets (`CsiState.shape`) makes it blink for 0 and the odd shapes and
steady for the even ones, as the VT520 and `ctlseqs` define them, and steady for 7, as xterm shows
its cursor under its default resources; every other such sequence leaves it. -/
private def CsiState.blink (s : CsiState) (final : UInt8) (old : Bool) : Bool :=
  if final == 0x71 && s.inter == 0x20 && s.priv == 0 && !s.ignore && s.first < 8 then
    s.first != 7 && (s.first == 0 || s.first % 2 == 1)
  else old

/-- The collector after a private marker: the marker when it is the sequence's first byte, else
one with no effect (`ignore`), as xterm's parser ignores a marker anywhere else. -/
private def CsiState.mark (s : CsiState) (b : UInt8) : CsiState :=
  if s.priv == 0 && s.params.isEmpty && !s.haveCur && s.inter == 0 then { s with priv := b }
  else { s with ignore := true }

/-- The collector after an intermediate byte: the byte itself when it is the first, else 0xFF,
which no sequence with an effect has. -/
private def CsiState.withInter (s : CsiState) (b : UInt8) : CsiState :=
  { s with inter := if s.inter == 0 then b else 0xFF }

/-- The collector after a parameter byte, a digit, `;` or `:`: one with no effect (`ignore`) when
the byte came after an intermediate byte, as DEC's parser and xterm's read it. -/
private def CsiState.late (s : CsiState) : CsiState :=
  if s.inter != 0 then { s with ignore := true } else s

/-- DECSTR, the soft reset (`CSI ! p`), as DEC STD 070 resets the terminal: the cursor shown,
insert, origin, cursor-key and keypad modes off, the pen SGR 0's, the whole screen the region,
the cursor saved for the screen shown DEC's home with nothing saved, the other screen's kept, and
the character sets ASCII, G0 shifted in; autowrap on, as the terminfo entry linger advertises
declares (`am`) and resets it (`rs2`, DECSTR with no DECAWM); the cursor's shape the default,
steady, which DEC STD 070 does not list, as Ghostty, kitty, VTE and xterm reset the cursor to the
one they start with (`Ref.Seq.act`); the cursor and the screen as they are. -/
private def Vt.softReset (v : Vt) : Vt :=
  { v with
    modes :=
      { v.modes with
        cursorVisible := true, insert := false, origin := false, appCursor := false,
        appKeypad := false, cursorShape := 0, cursorBlink := false, wrap := true },
    pen := {}, top := 0, bot := v.rows - 1, saved := {}, g0Line := false, g1Line := false,
    shiftOut := false }

/-- Whether a sequence with an intermediate byte that ends with `final` is DECSTR, `CSI ! p`, with
no private marker. -/
private def CsiState.softResets (s : CsiState) (final : UInt8) : Bool :=
  final == 0x70 && s.inter == 0x21 && s.priv == 0 && !s.ignore

/-- A sequence with an intermediate byte ends with `final`, back in ground, its collector closed as
`csiFinish` closes it (`CsiState.close`), so that one with more than 30 parameters has no effect:
DECSCUSR sets the cursor's shape and blinking (`CsiState.shape`, `CsiState.blink`), DECSTR resets
the terminal softly (`Vt.softReset`), and no other such sequence has an effect. -/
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

/-- Inside CSI, reading each byte folded (`fold`): CAN and SUB cancel it, a C1 byte or FF
meets `Vt.high`, and a parameter byte after an intermediate byte leaves the sequence with no effect
(`CsiState.late`). -/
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
                    if b == 0x7F then v -- DEL is ignored without dropping parameters
                    else
                      if b < 0x20 then (v.ctl b) -- C0 inside CSI executes, sequence continues
                      else { v with pstate := .ground }

/-- An OSC's ESC meets the byte after it, folded (`fold`), as xterm reads it: `\\` ends the
OSC as ST, and so does BEL; a C1 byte or FF meets `Vt.high`; ESC and DEL keep the ESC pending,
and any other control executes with it still pending; and any other byte abandons the OSC and
begins its own escape sequence. -/
private def Vt.oscEscape (v : Vt) (acc : Array UInt8) (b : UInt8) : Vt :=
  if 0x80 ≤ b then v.high (.osc acc true) b
  else
    if b == 0x5C || b == 0x07 then v.oscFinish acc
    else
      if b == 0x1B || b == 0x7F then v
      else if b < 0x20 then v.ctl b else Vt.stepEsc { v with pstate := .esc } b

/-- Inside OSC: accumulate until BEL or ST, with a hard cap; CAN and SUB cancel it, and the byte
after an ESC goes to `Vt.oscEscape`. -/
private def Vt.stepOsc (v : Vt) (acc : Array UInt8) (esc : Bool) (b : UInt8) : Vt :=
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if esc then v.oscEscape acc (fold b)
    else
      if b == 0x07 then v.oscFinish acc -- BEL
      else
        if b == 0x1B then { v with pstate := .osc acc true }
        else
          if acc.size ≥ 2048 then { v with pstate := .osc acc false } -- at the cap: stop growing
          else { v with pstate := .osc (acc.push b) false }

/-- A string's ESC meets the byte after it, folded (`fold`), as xterm reads it: `\\` ends the
string as ST; a C1 byte or FF meets `Vt.high`; ESC and DEL keep the ESC pending, and any other
control executes with it still pending, BEL ringing; and any other byte abandons the string and
begins its own escape sequence. -/
private def Vt.strEscape (v : Vt) (sos : Bool) (b : UInt8) : Vt :=
  if 0x80 ≤ b then v.high (.str sos true) b
  else
    if b == 0x5C then { v with pstate := .ground }
    else
      if b == 0x1B || b == 0x7F then v
      else if b < 0x20 then v.ctl b else Vt.stepEsc { v with pstate := .esc } b

/-- Inside DCS/SOS/PM/APC: skip to ST. CAN and SUB cancel the string, BEL rings in a DCS, PM or
APC string, as xterm reads it, and is data in SOS, whose content ECMA-48 makes a character string,
and the byte after an ESC goes to `Vt.strEscape`. -/
private def Vt.stepStr (v : Vt) (sos esc : Bool) (b : UInt8) : Vt :=
  if b == 0x18 || b == 0x1A then v.cancel b
  else
    if esc then v.strEscape sos (fold b)
    else
      if b == 0x1B then { v with pstate := .str sos true }
      else if b == 0x07 && !sos then v.ctl b else { v with pstate := .str sos false }

/-- Whether `b` continues the character the decoder holds: a byte from 80 to BF, the second
byte after E0 from A0, after ED below A0, after F0 from 90 and after F4 below 90, as Unicode's
Table 3-7 bounds it, so that no overlong form, surrogate or codepoint past U+10FFFF decodes. -/
private def Vt.fits (v : Vt) (b : UInt8) : Bool :=
  if v.u8need == 3 && v.u8acc == 0 then 0x90 ≤ b && b < 0xC0
  else
    if v.u8need == 3 && v.u8acc == 4 then 0x80 ≤ b && b < 0x90
    else
      if v.u8need == 2 && v.u8acc == 0 then 0xA0 ≤ b && b < 0xC0
      else if v.u8need == 2 && v.u8acc == 0xD then 0x80 ≤ b && b < 0xA0 else 0x80 ≤ b && b < 0xC0

/-- A byte that does not continue the character the decoder holds (`Vt.fits`) ends it: the bytes
read so far, a maximal subpart, print one U+FFFD, as Unicode §3.9 has a decoder replace them, and
the byte is then read afresh. Named (not inlined in `step`) so proofs can rewrite `step`'s match
scrutinee: it never touches `pstate` (`ps_abortUtf8`). -/
private def Vt.abortUtf8 (v : Vt) (b : UInt8) : Vt :=
  if v.u8need > 0 && !v.fits b then
    Vt.print
      { v with
        u8need := 0, u8acc := 0 }
      '\uFFFD'
  else v

/-- A held C1 byte (`PState.c1`) meets the byte after it: one from 21 to 7F continues the sequence
the C1 byte was in, which ignores it, and any other drops the sequence, so that the byte is read in
ground; any other state is kept. -/
private def Vt.resume (v : Vt) (b : UInt8) : Vt :=
  match v.pstate with
  | .c1 inner => { v with pstate := if 0x21 ≤ b && b ≤ 0x7F then inner else .ground }
  | _ => v

/-- Whether byte `b` prints from `v`, in ground: printable ASCII, the last byte of a UTF-8
character but a C1 control, or a byte that begins no character and prints U+FFFD. -/
private def Vt.prints (v : Vt) (b : UInt8) : Bool :=
  ((0x20 ≤ b && b < 0x7F) || (v.u8need == 1 && v.fits b && !(v.u8acc == 2 && b < 0xA0)) ||
      (v.u8need == 0 && ((0x80 ≤ b && b < 0xC2) || 0xF5 ≤ b))) &&
    v.pstate == .ground

/-- REP's character after a step to `w`: a byte that printed nothing and left the parser between
sequences and characters, a control, DEL, an orphan UTF-8 byte or a sequence's last, REP's own
among them, leaves it none, as in xterm; any other keeps what the step left. -/
private abbrev Vt.settle (prints : Bool) (w : Vt) : Vt :=
  { w with last := if w.pstate == .ground && w.u8need == 0 && !prints then none else w.last }

/-- `w` with no character for REP to repeat (`putAt`). -/
@[noinline]
private def Vt.forget (w : Vt) : Vt := { w with last := none }

/-- `settle` as compiled code runs it: a step that leaves REP's character as it is, as each that
prints does, leaves the terminal as it is, and nothing is built. -/
private def Vt.settleFast (prints : Bool) (w : Vt) : Vt :=
  if !prints && w.u8need == 0 && w.pstate == .ground then w.forget else w

/-- `Vt.settle` and `Vt.settleFast` are the same function, so compiled code runs the latter:
local, as `settle` is private, and before `step`. -/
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

/-- The single-byte step, the emulator's one transition: `feed` folds it. A held C1 byte meets
the byte first (`Vt.resume`), then the decoder (`Vt.abortUtf8`); a C1 byte held within another
reaches no state the step makes, and drops both. -/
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

/-! ## Runs of plain text

Most of what a program writes is printable ASCII, and while it stays on its row and beside no glyph
of two columns, each byte of it changes that row, the cursor and REP's character alone
(`Vt.step_plain`). `Vt.layPlain` lays a run of such bytes with the terminal taken apart once, where
`Vt.step` takes it apart for each, and `Vt.plainRun` counts the bytes it may lay. -/

/-- Whether `b` is printable ASCII. -/
@[inline]
private def plain (b : UInt8) : Bool := 0x20 ≤ b && b < 0x7F

/-- The cell the printable ASCII byte `b` draws in pen `p`. -/
private def plainCell (p : Pen) (b : UInt8) : Cell :=
  { base := Char.ofNat b.toNat, marks := [], width := 1, pen := p }

/-- How many of the first bytes of `bs`, at most `room`, are printable ASCII that `row` takes from
column `x` on: the column three past each holds no half of a glyph of two columns, as those before
it do not. -/
private def Row.plainRun (row : Row) (x : Nat) : Nat → List UInt8 → Nat
  | room + 1, b :: bs =>
    if plain b && (row.at (x + 3)).width == 1 then row.plainRun (x + 1) room bs + 1 else 0
  | _, _ => 0

/-- How many of the first bytes of `bs` are printable ASCII that changes the cursor's row, short of
its last column, the cursor and REP's character alone: from ground, in ASCII, with no wrap due and
no insert mode, beside no glyph of two columns and under a row that ends without a pad. -/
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

/-- `row` with the first `k` bytes of `bs` drawn in pen `p` from column `x` on. -/
private def Row.layPlain (p : Pen) (row : Row) (x : Nat) : Nat → List UInt8 → Row
  | k + 1, b :: bs => Row.layPlain p (row.setIfInBounds x (plainCell p b)) (x + 1) k bs
  | _, _ => row

/-- The cell each byte draws in the default pen: a row holds these, and so allocates none. -/
private def plainCells : Array Cell := Array.ofFn (n := 256) fun i => plainCell {} (UInt8.ofFin i)

private theorem plainCells_get (b : UInt8) :
    plainCells[b.toNat]'(by simp [plainCells, b.toNat_lt]) = plainCell {} b := by simp [plainCells]

/-- `Row.layPlain` in the default pen, of the cells `plainCells` holds. -/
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

/-- `g` with the first `k` bytes of `bs` drawn in pen `p` on row `y` from column `x` on
(`putAt`). -/
@[noinline]
private def layAt (g : Array Row) (x y : Nat) (p : Pen) (bs : List UInt8) (k : Nat) : Array Row :=
  g.modify y fun row => if p = {} then row.layShared x k bs else Row.layPlain p row x k bs

/-- The terminal once it took the first `k` bytes of `bs`, which `plainRun` counted. -/
private def Vt.layPlain (v : Vt) (bs : List UInt8) (k : Nat) : Vt :=
  { v with
    grid := layAt v.grid v.cursor.x v.cursor.y v.pen bs k,
    cursor :=
      { v.cursor with
        x := v.cursor.x + k, pending := false, armed := false },
    last := (bs.drop (k - 1)).head?.map fun b => Char.ofNat b.toNat }

/-- A column that holds a glyph of one column is mended already. -/
private theorem Row.mendAt_narrow (row : Row) (x : Nat) (h : (row.at x).width = 1) :
    row.mendAt x = row := by simp [Row.mendAt, Row.halfPair, h]

/-- A row holds glyphs of one column where it did, and where one was written. -/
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

/-- A glyph of one column written where the columns beside it hold glyphs of one column breaks no
pair. -/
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

/-- What `Vt.plainRun` asks of the terminal besides the columns by the cursor. -/
private structure Vt.TakesPlain (v : Vt) : Prop where
  ground : v.pstate = .ground
  need : v.u8need = 0
  insert : v.modes.insert = false
  armed : v.cursor.armed = false
  ascii : ((v.shiftOut && v.g1Line) || (!v.shiftOut && v.g0Line)) = false
  above : (v.cursor.y != 0 && v.rowEnd (v.cursor.y - 1) == .padded) = false
  newest : (v.cursor.y == 0 && v.altGrid.isNone && v.sb.newestPadded) = false

/-- The character a printable ASCII byte is: it is drawn as itself in one column, joins no flag and
is one REP repeats. -/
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

/-- A printable ASCII byte that `Vt.plainRun` counts first is stepped as `Vt.layPlain` lays it. -/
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

/-- A run counts the columns after those it wrote as before. -/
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

/-- Laying the first byte of a run and then the others lays the run. -/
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

/-- What `Vt.plainRun` asks of the terminal, the columns by the cursor among it. -/
private structure Vt.RunsPlain (v : Vt) : Prop extends v.TakesPlain where
  before : v.cursor.x ≠ 0 → ((v.grid.getD v.cursor.y #[]).at (v.cursor.x - 1)).width = 1
  next : ((v.grid.getD v.cursor.y #[]).at (v.cursor.x + 1)).width = 1
  after : ((v.grid.getD v.cursor.y #[]).at (v.cursor.x + 2)).width = 1

/-- The row a run is laid on. -/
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

/-- The row a run is laid on, once its first byte is laid. -/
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

/-- Once the first byte of a run is laid the terminal takes the rest of it. -/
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

/-- A run of at least one byte begins with one the terminal steps as it lays it, and the rest of
the run follows on the row it leaves. -/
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

/-- Feed a chunk. Re-chunking invariance holds definitionally: `List.foldl_append`. -/
def Vt.feed (v : Vt) (bytes : List UInt8) : Vt := bytes.foldl Vt.step v

/-- `Vt.feed`, with the scrollback emptied after every byte. -/
def Vt.observe (v : Vt) (bytes : List UInt8) : Vt :=
  bytes.foldl (fun w b => { (w.step b) with sb := {} }) v

/-- Feed a `ByteArray` by converting at the call site.

**Test-facing, and named as such**: the daemon's pty path is
`Mediation.feed s.vt s.scan chunk` on a `List UInt8` (`Linger/Session/CoreCode.lean`), and
this definition has no runtime caller. It is kept because test and suite fixtures use
it, and a convenience with callers is reachable code, not unproved and unreachable code. -/
def Vt.feedBytes (v : Vt) (bytes : ByteArray) : Vt := v.feed bytes.toList

/-- The states a live session can hold: `Live` (`packages/terminal/Terminal/CoreSpec.lean`) over this
emulator's own operations. -/
abbrev LiveReachableVt : Vt → Prop := Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable

end Terminal.Vt
